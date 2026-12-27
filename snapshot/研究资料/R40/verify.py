"""Rebuild the R40 double group results and their dependencies and audit Lean declarations."""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
lean = Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'lean.exe'
lean = os.environ.get('LEAN', str(lean) if lean.is_file() else shutil.which('lean'))
modules = ['H1PairDebt', 'H1TailLift', 'H1CommonTail', 'H1Four', 'H1Gate', 'H1Double']

def check(build):
    def run(*args):
        r = subprocess.run([lean, '-j', '2', *args], cwd=build,
            env=dict(os.environ, LEAN_PATH=str(build)), encoding='utf8',
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.stdout:
            print(r.stdout, end='')
        r.check_returncode()
        return ' '.join(r.stdout.split())
    names = []
    print(subprocess.check_output([lean, '--version'], encoding='utf8').strip())
    for m in modules:
        print('Building', m)
        source = here.parent/'R37' if m=='H1CommonTail' else (here if m=='H1Double' else here.parent/('R39' if m in modules[3:] else 'R36'))
        p = Path(shutil.copy(source/(m+'.lean'), build))
        s = p.read_text(encoding='utf-8-sig')
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', s):
            raise ValueError(p)
        ns, = re.findall(r'^namespace (\S+)', s, re.M)
        names.extend(ns+'.'+n for n in re.findall(r'^theorem (\w+)', s, re.M))
        run('-o', m+'.olean', p.name)
    if not names:
        raise ValueError('No public theorems')
    (build/'Audit.lean').write_text(''.join(f'import {m}\n' for m in modules)+
                    ''.join(f'#print axioms {n}\n' for n in names), encoding='utf8')
    log = run('Audit.lean')
    for n in names:
        match = re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
        if not match or not set((match[1] or '').split(', ')) <= {'','propext','Quot.sound','Classical.choice'}:
            raise ValueError(n)
    print('PASS', len(modules), 'modules,', len(names), 'public theorems audited',flush=True)

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        check(Path(tmp))
    if '--lean' not in sys.argv: subprocess.run([sys.executable, '-B', '-X', 'utf8', '-u', str(here/'check.py')],check=True)

