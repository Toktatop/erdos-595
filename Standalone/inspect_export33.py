#!/usr/bin/env python3
"""Inspect Lean 4's NDJSON 3.x export. Standard Python 3.9+, no Lean import.

Run python inspect_export33.py proof.ndjson [theorem1 theorem2 ...]
This checks references and the axiom policy. It does not type-check proofs.
Use a fresh export and replay it with leanchecker and/or Nanoda as well.

The source and a temporary table of expression offsets are memory mapped.
In RAM we keep names, declarations, levels and a bit per expression per walk.
The temporary offset file needs eight bytes of disk space per expression.
"""
import argparse
import hashlib
import json
import mmap
import struct
import sys
import tempfile
from pathlib import Path

# Canonical types for the Lean 4.36 core axioms. Pi is a dependent function,
# #0 is the innermost bound variable, S0 is Prop and Su is Sort u.
# Binder names, binder visibility and universe parameter spelling are ignored.
STANDARD = {
    ("Classical", "choice"): (1, "(Pi Su (Pi (Nonempty.u #0) #1))"),
    ("propext",): (0, "(Pi S0 (Pi S0 (Pi ((Iff #1) #0) (((Eq.+0 S0) #2) #1))))"),
    ("Quot", "sound"): (1,
        "(Pi Su (Pi (Pi #0 (Pi #1 S0)) (Pi #1 (Pi #2 (Pi ((#2 #1) #0) "
        "(((Eq.u ((Quot.u #4) #3)) (((Quot.mk.u #4) #3) #2)) (((Quot.mk.u #4) #3) #1)))))))"),
}
# Expressions that mention declarations, and fields that refer to child terms.
CHILDREN = {"app": ("fn", "arg"), "lam": ("type", "body"),
            "forallE": ("type", "body"), "letE": ("type", "value", "body"),
            "proj": ("struct",), "const": (), "bvar": (), "sort": (),
            "strVal": (), "natVal": ()}
NAME_REF = {"proj": "typeName", "const": "name"}
OFFSET = struct.Struct("<Q")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def index(i, size):
    check(type(i) is int and 0 <= i < size, "Invalid or missing reference " + repr(i))
    return i


def unique(items):
    d = dict(items)
    check(len(d) == len(items), "Duplicate JSON key")
    return d


def title(parts):
    return ".".join(map(str, parts))


class Export:
    def __init__(self, source):
        self.source = source
        self.names = [None]
        self.levels = [None]
        self.decls = {}
        self.ids = {}
        self.refs = set()
        self.nexpr = 0
        self.axioms = {}

    def parts(self, i):
        parts = []
        while i:
            i, text = self.names[index(i, len(self.names))]
            parts.append(text)
        return tuple(reversed(parts))

    def declaration(self, kind, d):
        num = index(d["name"], len(self.names))
        name = self.parts(num)
        check(name and name not in self.ids, "Duplicate or empty declaration " + repr(name))
        check(not d.get("isUnsafe") and d.get("safety", "safe") == "safe",
              "Unsafe or partial declaration " + repr(name))
        exprs = [d["type"]]
        deps = []
        if kind in ("thm", "def", "opaque"):
            exprs.append(d["value"])
        elif kind == "axiom":
            check(name in STANDARD, "Forbidden axiom " + repr(name))
            self.axioms[num] = d
        elif kind == "recs":
            for rule in d["rules"]:
                exprs.append(rule["rhs"])
                deps.append(rule["ctor"])
        elif kind == "ctors":
            deps.append(d["induct"])
        elif kind == "types":
            deps.extend(d["ctors"])
        elif kind == "quot":
            expected = {"type": ("Quot",), "ctor": ("Quot", "mk"),
                        "lift": ("Quot", "lift"), "ind": ("Quot", "ind")}
            check(name == expected[d["kind"]], "Unexpected quotient primitive")
        else:
            raise ValueError("Unknown declaration kind " + repr(kind))
        for e in exprs:
            index(e, self.nexpr)
        for ref in deps:
            self.refs.add(index(ref, len(self.names)))
        self.ids[name] = num
        self.decls[num] = (kind, exprs, deps)

    def read(self, table):
        digest = hashlib.sha256()
        num = 0
        while True:
            pos = self.source.tell()
            line = self.source.readline()
            if not line:
                break
            digest.update(line)
            num += 1
            r = json.loads(line, object_pairs_hook=unique)
            if num == 1:
                meta = r["meta"]
                check(len(r) == 1 and meta["format"]["version"].startswith("3."),
                      "Expected Lean export format 3.x")
                print("Lean", meta["lean"]["version"], "export", meta["format"]["version"])
                continue
            if "ie" in r:
                check(r.pop("ie") == self.nexpr, "Expression IDs must be consecutive")
                (key, val), = r.items()
                for field in CHILDREN[key]:
                    index(val[field], self.nexpr)
                if key in NAME_REF:
                    self.refs.add(index(val[NAME_REF[key]], len(self.names)))
                table.write(OFFSET.pack(pos))
                self.nexpr += 1
            elif "in" in r:
                check(r.pop("in") == len(self.names), "Nonconsecutive name ID")
                (key, val), = r.items()
                part = val[{"str": "str", "num": "i"}[key]]
                check(type(part) is (str if key == "str" else int), "Invalid name component")
                self.names.append((index(val["pre"], len(self.names)), part))
            elif "il" in r:
                check(r.pop("il") == len(self.levels), "Nonconsecutive level ID")
                (pair,) = r.items()
                self.levels.append(pair)
            elif "inductive" in r:
                block = r["inductive"]
                check(len(r) == 1 and set(block) == {"types", "ctors", "recs"},
                      "Unrecognized inductive block")
                for kind, members in block.items():
                    for d in members:
                        self.declaration(kind, d)
            else:
                (kind, d), = r.items()
                self.declaration(kind, d)
        table.flush()
        check(self.nexpr > 0, "Empty expression table")
        for i in self.refs:
            if i not in self.decls:
                raise ValueError("Undeclared dependency " + repr(self.parts(i)))
        print("SHA256", digest.hexdigest())
        print(len(self.decls), "declarations,", self.nexpr, "expressions")

    def expression(self, i):
        pos, = OFFSET.unpack_from(self.offsets, OFFSET.size * i)
        self.source.seek(pos)
        r = json.loads(self.source.readline())
        check(r.pop("ie") == i, "Export changed during scan")
        (pair,) = r.items()
        return pair

    def signature(self, d):
        # Only the small fragment of Lean terms occurring in the three axioms.
        def level(i, depth=0):
            if i == 0:
                return "0"
            check(depth < 8, "Unexpected axiom universe")
            key, v = self.levels[index(i, len(self.levels))]
            if key == "param" and d["levelParams"] == [v]:
                return "u"
            if key == "succ":
                return "+" + level(v, depth + 1)
            raise ValueError("Unexpected universe in axiom")

        budget = 128

        def term(i):
            nonlocal budget
            budget -= 1
            check(budget >= 0, "Axiom type is larger than expected")
            key, v = self.expression(i)
            if key == "app":
                return "(" + term(v["fn"]) + " " + term(v["arg"]) + ")"
            if key == "forallE":
                return "(Pi " + term(v["type"]) + " " + term(v["body"]) + ")"
            if key == "const":
                name = self.parts(v["name"])
                check(name in (("Nonempty",), ("Eq",), ("Iff",), ("Quot",), ("Quot", "mk")),
                      "Unexpected constant in axiom")
                return title(name) + "".join("." + level(u) for u in v["us"])
            if key == "bvar" and type(v) is int:
                return "#" + str(v)
            if key == "sort":
                return "S" + level(v)
            raise ValueError("Unexpected expression in axiom")

        return len(d["levelParams"]), term(d["type"])

    def walk(self, root):
        rid = self.ids.get(tuple(root.split(".")))
        check(rid is not None, "Missing theorem " + repr(root))
        check(self.decls[rid][0] == "thm", "Expected a theorem " + repr(root))
        visited = bytearray((self.nexpr + 7) // 8)
        seen = set()
        todo = [rid]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            _, exprs, deps = self.decls[name]
            todo.extend(deps)
            stack = exprs.copy()
            while stack:
                i = stack.pop()
                j, bit = i >> 3, 1 << (i & 7)
                if visited[j] & bit:
                    continue
                visited[j] |= bit
                key, val = self.expression(i)
                if key in NAME_REF:
                    todo.append(val[NAME_REF[key]])
                for field in CHILDREN[key]:
                    stack.append(val[field])
        ax = sorted(title(self.parts(a)) for a in self.axioms if a in seen)
        print(root, "reaches", len(seen), "declarations including itself")
        print("  Reachable axioms:", ", ".join(ax) or "none")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("export", type=Path)
    parser.add_argument("theorems", nargs="*", default=["erdos_595", "erdos595_theorem_one"])
    args = parser.parse_args()
    with args.export.open("rb") as f, tempfile.TemporaryFile() as table:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as source:
            x = Export(source)
            x.read(table)
            with mmap.mmap(table.fileno(), 0, access=mmap.ACCESS_READ) as x.offsets:
                for i, d in x.axioms.items():
                    name = x.parts(i)
                    check(x.signature(d) == STANDARD[name], "Wrong type for " + title(name))
                print("Allowed axiom signatures verified:", ", ".join(sorted(
                    title(x.parts(i)) for i in x.axioms)) or "none")
                for root in args.theorems:
                    x.walk(root)
    print("PASS: dependency scan only. Replay the export with a kernel to check the proofs.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, IndexError, AttributeError, OverflowError) as err:
        print("FAIL:", err, file=sys.stderr)
        sys.exit(1)
