"""Rebuild in an empty directory against the pinned checkout and Mathlib.
Run python Check-Official.py --help for options. This script makes no commits.
"""
import argparse,hashlib,os,re,shutil,subprocess,sys,tempfile,json
from pathlib import Path
src=Path(__file__).resolve().parent
commit="4e127f6ac19a4dab364af1e8d6cb43a23d47067a"
math="d13f23b723b8a846827a245b89c10fc7d3f11612"
blob="f3ba298fc9ad2a2d8d0d1f767e5449d574627ca8"
proof="3f51e6147c5b7288177e6fa312f613fd42276346be76801566db667421326a38"
std={"propext","Classical.choice","Quot.sound"}
target="FormalConjectures/ErdosProblems/595.lean"
def need(ok,message):
    if not ok: raise RuntimeError(message)
def raw(path):
    return path.read_bytes().replace(b'\r\n',b'\n')
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def git(repo,*cmd):
    return subprocess.check_output(['git','-C',str(repo),*cmd])
def log(s):
    print(s,flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkout',type=Path,required=True,help='Formal Conjectures repo with cached Mathlib dependencies')
    parser.add_argument('--lean-bin',type=Path,help='Lean 4.34.1 bin folder, otherwise use PATH')
    parser.add_argument('--control',action='store_true',help='Also require rejection of a deliberately wrong proof')
    parser.add_argument('--replay',action='store_true',help='Run the optional leanchecker module replay, which can be slow on Windows')
    a=parser.parse_args()
    fc=a.checkout.resolve(strict=True)
    env=dict(os.environ)
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    if a.lean_bin: env['PATH']=str(a.lean_bin.resolve(strict=True))+os.pathsep+env['PATH']
    need(git(fc,'rev-parse','HEAD').decode().strip()==commit,'Different Formal Conjectures commit')
    original=git(fc,'show','HEAD:'+target)
    need(hashlib.sha1(b'blob '+str(len(original)).encode()+b'\0'+original).hexdigest()==blob,'Upstream file differs')
    need(raw(fc/target)==original==raw(src/'upstream/595.lean.txt'),'Local upstream copy differs')
    for f in ('lake-manifest.json','lakefile.toml','lean-toolchain'):
        need(raw(fc/f)==git(fc,'show','HEAD:'+f)==raw(src/'upstream'/f),'Wrong settings in '+f)
    packages=fc/'.lake'/'packages'
    manifest=json.loads(raw(fc/'lake-manifest.json'))
    for p in manifest['packages']:
        need(git(packages/p['name'],'rev-parse','HEAD').decode().strip()==p['rev'],'Wrong revision for '+p['name'])
        if p['name']=='mathlib':need(p['rev']==math,'Unexpected Mathlib revision')
    log('Formal Conjectures '+commit+'\nMathlib '+math+'\nSource Git blob '+blob)
    upstream=original.decode()
    bridge=raw(src/'Official595.lean').decode()
    cover=upstream[upstream.index('def IsCountableUnion'):upstream.index('\n\n/-\n## Main open problem')]
    theorem=upstream[upstream.index('theorem erdos_595 :'):upstream.index('\n  sorry')]
    need(bridge.count(cover)==1 and bridge.count(theorem)==1,'Definition or statement changed')
    need('import FormalConjectures' not in bridge,'Unexpected imports')
    log('MATCH. Full definition and theorem signature copied verbatim from the pinned file.')
    log(cover+'\n'+theorem)
    need(digest(src/'Erdos595.lean')==proof,'Standalone proof hash differs')
    with tempfile.TemporaryDirectory(prefix='e595-official-') as name:
        d=Path(name)
        for f in ('lean-toolchain','Erdos595.lean','Official595.lean','CheckStatement.lean'):
            shutil.copyfile(src/f,d/f)
            log(f+' sha256 '+digest(d/f))
            if f.endswith('.lean'):
                need(not re.search(rb'\b(axiom|sorry|sorryAx|admit|unsafe|native_decide|implemented_by)\b',raw(d/f)),'Unexpected token in '+f)
        def run(cmd,wrong=False):
            log('$ '+' '.join(cmd))
            p=subprocess.run(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            s=p.stdout.decode('utf-8','replace').replace('\r\n','\n').strip()
            log(s[:1600] if wrong else s)
            if wrong:
                need(p.returncode!=0 and 'type mismatch' in s.lower() and 'True.intro' in s,'Wrong proof must get a type mismatch')
            else: need(p.returncode==0,'Command failed')
            return s
        def reports(s,names):
            rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
            need(sorted(n for n,v in rows)==sorted(names),'Unexpected list of declarations')
            for n,v in rows:need(set(v.split(', '))==std,'Unexpected axioms at '+n)
        need('version 4.34.1,' in run(['lean','--version']),'Expected Lean 4.34.1')
        flags=['lean','-t0','-DwarningAsError=true']
        env['LEAN_PATH']=str(d)
        core=run(flags+['-o','Erdos595.olean','Erdos595.lean'])
        reports(core,['erdos595_arrow','erdos595_theorem_one','erdos_595'])
        # Use the package search paths from Lake. Deliberately omit the
        # FormalConjectures project's own build directory.
        env.pop('LEAN_PATH')
        paths=subprocess.check_output(['lake','env',sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])'],cwd=fc,env=env).decode('utf-8').strip().split(os.pathsep)
        deps=[str(Path(p).resolve()) for p in paths if p and Path(p).resolve().is_relative_to(packages.resolve())]
        need(len(deps)>0,'Run lake exe cache get first')
        env['LEAN_PATH']=os.pathsep.join([str(d)]+deps)
        result=run(flags+['-o','Official595.olean','Official595.lean'])
        reports(result,['Erdos595.erdos_595'])
        audit=run(flags+['-o','CheckStatement.olean','CheckStatement.lean'])
        reports(audit,['Erdos595.erdos_595','checked_595'])
        log('PASS. Public theorem and expanded definition compiled using only the three standard axioms.')
        if a.control:
            bad=bridge.replace('  exact fromRelation\n','  exact True.intro\n')
            need(bad!=bridge,'No control change')
            (d/'BadProof.lean').write_bytes(bad.encode())
            run(flags+['BadProof.lean'],wrong=True)
            log('PASS. The negative control was rejected as required.')
        if a.replay:
            run(['leanchecker','--verbose','Erdos595','Official595','CheckStatement'])
            log('PASS. Kernel module replay.')
if __name__=='__main__':main()
