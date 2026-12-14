"""Recheck the stand-alone proofs in a clean directory, using only local programs."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--full", action="store_true", help="also export, replay, and run Nanoda")
parser.add_argument("--control", action="store_true", help="also test rejection of a wrong proof in a temporary export")
parser.add_argument("--logs", action="store_true", help="write the accepted export and reports into a new results directory")
args = parser.parse_args()
full = args.full or args.control
allowed = {"Classical.choice","Quot.sound","propext"}

def demand(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def out(s):
    print(s, flush=True)
    records.append(s)

def run(cmd, binary=None, control=False):
    out("$ " + " ".join(cmd))
    proc = subprocess.run(cmd, cwd=wd, env=env, stdin=subprocess.DEVNULL,
        stdout=binary if binary else subprocess.PIPE, stderr=subprocess.PIPE)
    msg = ((proc.stdout or b'') + proc.stderr).decode("utf-8","replace").replace('\r\n','\n').strip()
    if control:
        out("Exit " + str(proc.returncode) + " (rejection required)\n" + msg[:380])
        demand(proc.returncode != 0 and re.search("mismatch|invalid|declaration type|not defeq|definitional|definitionally|type check|assertion|failed to check",msg,re.I),
               "Expected a type error in negative control")
    else:
        if msg:
            out(msg)
        demand(proc.returncode == 0, "Verifier failed: "+str(cmd))
    return msg

def reports(text,names):
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",text,re.M)
    demand(len(rows)==len(names) and set(k for k,_ in rows)==set(names), "Unexpected declarations in axiom report")
    for k,v in rows:
        demand(set(v.split(", "))<=allowed,"Unexpected axiom for "+k)

def inspect_export(path, broken=None):
    """Check that the actual two named declarations are in the export."""
    ids={}
    targets={'erdos_595','erdos595_theorem_one'}
    found=set()
    lines=path.read_bytes().splitlines(keepends=True)
    for i,raw in enumerate(lines):
        x=json.loads(raw)
        if 'str' in x and x['str']['pre']==0:
            ids[x['in']]=x['str']['str']
        if 'thm' in x:
            t=x['thm']
            n=ids.get(t['name'])
            if n in targets:
                found.add(n)
                if broken and n=='erdos_595':
                    # Use the proposition itself in place of its proof.
                    # Only this disposable, never-distributed file is changed.
                    t['value']=t['type']
                    lines[i]=json.dumps(x,separators=(',',':')).encode()+b'\n'
    demand(targets==found,"Target theorem missing in export")
    if broken:
        broken.write_bytes(b''.join(lines))

records=[]
with tempfile.TemporaryDirectory(prefix='e595-') as tmp:
    wd=Path(tmp)
    env=dict(os.environ,LEAN_PATH=str(wd),LEAN_SRC_PATH=str(wd))
    for f in ["Erdos595.lean","AuditUniverse.lean","lean-toolchain","nanoda.json"]:
        shutil.copyfile(base/f,wd/f)
        out(f+' sha256 '+digest(wd/f))
    demand((wd/'Erdos595.lean').read_text(encoding="utf-8").startswith('import Init\n'), "Unexpected imports")
    ver=run(["lean","--version"])
    demand("version 4.36.0," in ver,"Use Lean 4.36.0")
    src=run(["lean","-DwarningAsError=true","-t0","-o","Erdos595.olean","Erdos595.lean"])
    reports(src,["erdos595_arrow","erdos595_theorem_one","erdos_595"])
    audit=run(["lean","-DwarningAsError=true","-t0","-o","AuditUniverse.olean","AuditUniverse.lean"])
    demand("depends on axioms" in audit and "sorryAx" not in audit,"Bridge report missing")
    for s in re.findall(r"depends on axioms: \[([^\]]*)\]",audit):
        demand(set(s.split(", "))<=allowed,"Unexpected bridge axiom")
    out("PASS: standalone Lean proof and graph translation")
    if full:
        run(["leanchecker","--verbose","Erdos595","AuditUniverse"])
        path=wd/'proof.ndjson'
        with path.open('wb') as f:
            run(["leanexport","Erdos595","--","erdos_595","erdos595_theorem_one"],binary=f)
        inspect_export(path,wd/'control.ndjson' if args.control else None)
        out("proof.ndjson sha256 "+digest(path))
        msg=run(["leanchecker","--from-export","proof.ndjson"])
        demand("accepts" in msg,"Missing Lean kernel acceptance")
        conf=json.loads((wd/'nanoda.json').read_text())
        demand(set(conf['permitted_axioms'])==allowed and conf['unpermitted_axiom_hard_error'] and conf['export_file_path']=='proof.ndjson',"Check Nanoda configuration")
        chk=run(["nanoda_bin","nanoda.json"])
        demand('Checked ' in chk and 'no errors' in chk and 'theorem erdos_595' in chk and 'theorem erdos595_theorem_one' in chk, "Missing Nanoda verification")
        out("PASS: both export replays")
        if args.control:
            conf.update(export_file_path='control.ndjson',pp_to_stdout=False,pp_declars=[])
            (wd/'control.json').write_text(json.dumps(conf),encoding='utf-8')
            run(["leanchecker","--from-export","control.ndjson"],control=True)
            run(["nanoda_bin","control.json"],control=True)
            out("PASS: both checkers rejected the wrong proof")
    if args.logs:
        logs=Path(tempfile.mkdtemp(prefix="results-",dir=base))
        (logs/'audit.log').write_text('\n'.join(records)+'\n',encoding='utf-8')
        if full:
            shutil.copyfile(wd/'proof.ndjson',logs/'proof.ndjson')
        print("Saved",logs.name)
