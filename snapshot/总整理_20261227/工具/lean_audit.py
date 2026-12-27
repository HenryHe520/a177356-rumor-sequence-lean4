"""Offline inventory and isolated Lean 4.33.1 recheck for the existing H1 sources.
No experiment is run. No .olean, proof or verification file in the source tree is modified.
Usage from the dossier: python -B 工具/lean_audit.py
"""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import datetime, json, os, re, shutil, subprocess, tempfile, time, sys
HOME=Path(__file__).resolve().parents[1]
ROOT=HOME.parent
OUT=HOME/'核查'
def rel(p): return p.relative_to(ROOT).as_posix()
def sha(s): return sha256(s.encode('utf8')).hexdigest()
def norm(b): return b.decode('utf-8-sig').replace('\r\n','\n').replace('\r','\n')
def read_all():
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file() or HOME in p.parents or '.git' in p.parts:continue
        if p.suffix=='.lean':yield rel(p),norm(p.read_bytes())
        elif p.suffix=='.zip':
            with ZipFile(p) as z:
                for n in sorted(z.namelist()):
                    if n.endswith('.lean'): yield rel(p)+'!/'+n,norm(z.read(n))
def scope(p):
    if '!/' in p:return p.split('!/')[0]
    if p.startswith('历史存档/'):return p.rsplit('/',1)[0]
    if p.startswith('release_bundle/'):return '发布'
    if p.startswith('研究资料/全局研究'):return '全局'
    if p.startswith('研究资料/专题调研'):return '专题'
    if re.match(r'研究资料/R(3[6-9]|40)/',p):return 'R36–40'
    if p.startswith('研究资料/R'):return 'R25–35'
    raise ValueError(p)
def clean(s):
    # Keep line/column offsets, remove comments (including nested blocks) and strings.
    t=list(s)
    i=n=0
    string=False
    while i<len(s):
        if n:
            if s.startswith('/-',i): n+=1;t[i:i+2]='  ';i+=2;continue
            if s.startswith('-/',i): n-=1;t[i:i+2]='  ';i+=2;continue
        elif string:
            if s[i]=='\\' and i+1<len(s):t[i:i+2]='  ';i+=2;continue
            if s[i]=='"':string=False
        elif s.startswith('/-',i):n=1;t[i:i+2]='  ';i+=2;continue
        elif s.startswith('--',i):
            end=s.find('\n',i)
            if end<0:end=len(s)
            t[i:end]=' '*(end-i);i=end;continue
        elif s[i]=='"':string=True
        else:i+=1;continue
        if s[i]!='\n':t[i]=' '
        i+=1
    if n or string:raise ValueError('Unclosed block/string in input')
    return ''.join(t)
decl=re.compile(r'^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?P<priv>private[ \t]+)?(?:noncomputable[ \t]+)?(?P<kind>theorem|lemma|def|abbrev|inductive|structure|example|axiom|opaque|instance|class)\b(?:[ \t]+(?P<name>[\w\'.]+))?',re.M)
def declarations(s):
    c=clean(s)
    namespaces=set(re.findall(r'^namespace +(\S+)',c,re.M))
    assert len(namespaces)<=1,namespaces
    ns=next(iter(namespaces),'')
    out=[]
    for m in decl.finditer(c):
        kind=m['kind'];name=m['name'] if kind!='example' else None
        line=c.count('\n',0,m.start())+1
        if not name and kind!='example':raise ValueError(c[m.start():m.end()+30])
        qual=(ns+'.' if ns else '')+name if name else 'example@'+str(line)
        # Match the top-level assignment, not a default argument inside brackets.
        depth=0;end=len(c)
        for j in range(m.end(),len(c)):
            ch=c[j]
            if ch in '([{⦃':depth+=1
            if ch in ')]}⦄':depth-=1
            if depth==0 and (c.startswith(':=',j) or (kind in ('inductive','structure','class') and c.startswith('where',j)) or (ch=='\n' and c[j+1:].lstrip(' \t').startswith('|'))):
                end=j;break
        sig=s[m.start():end].strip()
        if len(sig)>4800:raise ValueError((qual,line,len(sig)))
        out.append(dict(kind=kind,name=qual,line=line,private=bool(m['priv']),sig=sig))
    return out
def inventory():
    sources=dict(read_all())
    groups={};nodes={};mapping={};temp=set()
    for p,s in sources.items():
        d=groups.setdefault(scope(p),{})
        name=Path(p).stem
        if name in d:raise ValueError((name,d[name],p))
        d[name]=p
    def resolve(p):
        if p in mapping:return mapping[p]
        assert p not in temp
        temp.add(p);s=sources[p];c=clean(s)
        sub=scope(p); name=Path(p).stem
        imports=re.findall(r'^import[ \t]+(\S+)',c,re.M)
        assert not any(re.search(r'[^A-Za-z0-9_]',m) for m in imports)
        deps={}
        for m in imports:
            if m=='Std':continue
            q=groups[sub].get(m)
            if q is None and '!/' not in p:q=groups['发布'].get(m)
            if not q:raise ValueError((sub,m,p))
            deps[m]=resolve(q)
        key=sha(name+'|'+sha(s)+'|'+json.dumps(deps,sort_keys=True))[:16]
        if key not in nodes:
            findings=re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|run_cmd|initialize|elab|macro|syntax|opaque|partial)\b|#eval\b',c)
            info=dict(module=name,paths=[],imports=imports,deps=deps,sha=sha(s),decls=declarations(s),findings=findings,lines=len(s.splitlines()))
            nodes[key]=info
        nodes[key]['paths'].append(p)
        mapping[p]=key;temp.remove(p)
        return key
    for p in sources:resolve(p)
    return sources,mapping,nodes
def exe_path():
    v=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'lean.exe'
    return os.environ.get('LEAN') or (str(v) if v.is_file() else shutil.which('lean'))
def write(p,obj):
    tmp=p.with_suffix('.tmp')
    tmp.write_text(json.dumps(obj,ensure_ascii=False,indent=1),encoding='utf-8')
    tmp.replace(p)
def perform():
    sources,mapping,nodes=inventory()
    OUT.mkdir(parents=True,exist_ok=True)
    print('files, normalized sources, builds:',len(sources),len(set(sources.values())),len(nodes),flush=True)
    if '--list' in sys.argv:
        from collections import Counter
        print(Counter((x['kind'],x['private']) for n in nodes.values() for x in n['decls']))
        print([(x['module'],x['findings']) for x in nodes.values() if x['findings']])
        return
    lean=exe_path()
    version=subprocess.check_output([lean,'--version'],encoding='utf8').strip()
    print(version,flush=True)
    assert 'version 4.33.1,' in version
    report=dict(version=version,utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),files=mapping,nodes=nodes)
    dest=OUT/'Lean审计.json'
    logdir=OUT/'Lean日志'
    logdir.mkdir(exist_ok=True)
    allowed={'propext','Classical.choice','Quot.sound'}
    memo={}
    def dependencies(k):
        if k not in memo:
            m={}
            for name,d in nodes[k]['deps'].items():
                for a,b in {name:d,**dependencies(d)}.items():
                    assert m.get(a,b)==b
                    m[a]=b
            memo[k]=m
        return memo[k]
    with tempfile.TemporaryDirectory(prefix='H1Audit_') as tmp:
        dirs={k:Path(tmp)/('v%03d'%i) for i,k in enumerate(nodes)}
        for i,(key,n) in enumerate(nodes.items(),1):
            name=n['module']
            d=dirs[key];d.mkdir()
            s=sources[n['paths'][0]]
            checks=[q for q in n['decls'] if q['kind'] in ('theorem','lemma')]
            extra=''.join('#print axioms '+q['name']+'\n' for q in checks)
            # Preserve all original commands. Add queries only at end of temporary copy.
            p=d/(name+'.lean')
            p.write_text(s+'\n'+extra,encoding='utf8')
            env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+[str(dirs[k]) for k in dependencies(key).values()]))
            start=time.monotonic()
            if n['findings']:
                n['exit']=None;out='Skipped because of source scan: '+str(n['findings'])
            else:
                r=subprocess.run([lean,'-j','2','-o',name+'.olean',p.name],cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
                out=r.stdout;n['exit']=r.returncode
            n['seconds']=round(time.monotonic()-start,3)
            n['warnings']=len(re.findall(r'\bwarning:',out,re.I))
            n['log']='Lean日志/'+key+'_'+name+'.log'
            (OUT/n['log']).write_text(version+'\n'+' | '.join(n['paths'])+'\n'+out,encoding='utf8')
            ax=re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
            n['queries']=len(ax)
            if checks:
                for q,(got,raw) in zip(checks,ax[-len(checks):]):
                    q['observed']=got
                    q['axioms']=[v.strip() for v in raw.split(',') if v.strip()]
                    q['ok']=bool((got==q['name'] or (q['private'] and got.endswith('.'+q['name']))) and set(q['axioms'])<=allowed)
            n['ok']=n['exit']==0 and all(q.get('ok') for q in checks) and all(set(v.strip() for v in a.split(',') if v.strip())<=allowed for _,a in ax)
            print(i,name,'PASS' if n['ok'] else 'CHECK',len(checks),n['warnings'],n['seconds'],flush=True)
            if not n['ok']:print(out[:360],flush=True)
            if i%10==0 or not n['ok']:write(dest,report)
    report['complete']=True
    write(dest,report)
    print('checked:',len(nodes),'failed:',sum(not n['ok'] for n in nodes.values()),flush=True)
    if any(not n['ok'] for n in nodes.values()):raise SystemExit(1)
if __name__=='__main__':perform()
