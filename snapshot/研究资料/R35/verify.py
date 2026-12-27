"""Rebuild R35 with Lean 4.33.1, audit all public theorems, check examples."""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
src = {p.stem: p for d in [here.parents[1]/'release_bundle'/'lean', here.parent/'R27', here.parent/'R28', here.parent/'R29', here.parent/'R30', here.parent/'R31', here.parent/'R32', here.parent/'R33', here.parent/'R34', here]
       for p in d.glob('H1*.lean')}
lean = Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'lean.exe'
lean = os.environ.get('LEAN', str(lean) if lean.is_file() else shutil.which('lean'))
def check(build):
    done = set()
    names = []
    def run(path, args):
        return subprocess.run([lean,'-j','2',*args,path.name],cwd=path.parent,
            env=dict(os.environ,LEAN_PATH=str(build)),encoding='utf8',stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
    def compile_module(m):
        if m in done: return
        p = src[m]
        s = p.read_text(encoding='utf-8-sig')
        for dep in re.findall(r'^import\s+(H1\w+)',s,re.M):
            compile_module(dep)
        print('Building',m,flush=True)
        if p.parent == here:
            if re.search(r'\b(sorry|admit|axiom|native_decide)\b',s):
                raise ValueError(p)
            ns, = re.findall(r'^namespace (\S+)',s,re.M)
            names.extend(ns+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M))
        r = run(p,['-o',str(build/(m+'.olean'))])
        if r.stdout: print(r.stdout)
        r.check_returncode()
        done.add(m)
    print(subprocess.check_output([lean,'--version'],encoding='utf8').strip())
    if '--deps' in sys.argv:
        compile_module('H1PeriodTest')
        compile_module('H1Excursion')
        compile_module('H1TailResidues')
        compile_module('H1MirrorCount')
        compile_module('H1ResetReadout')
        return
    modules = sorted(p.stem for p in here.glob('H1*.lean'))
    for m in modules: compile_module(m)
    if not names: raise ValueError('No public theorems')
    audit=build/'Audit.lean'
    audit.write_text(''.join(f'import {m}\n' for m in modules)+
                     ''.join(f'#print axioms {n}\n' for n in names), encoding='utf8')
    r=run(audit,[])
    print(r.stdout)
    r.check_returncode()
    log=' '.join(r.stdout.split())
    for n in names:
        match=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
        if not match or not set((match[1] or '').split(', ')) <= {'','propext','Quot.sound','Classical.choice'}:
            raise ValueError(n)
    print('PASS',len(done),'modules,',len(names),'public theorems audited',flush=True)
    subprocess.run([sys.executable, str(here/'check_spikes.py')],check=True)

if __name__ == '__main__':
    if '--deps' in sys.argv:
        build=here/'build'
        build.mkdir(exist_ok=True)
        check(build)
    else:
        with tempfile.TemporaryDirectory(dir=here) as tmp:
            check(Path(tmp))
