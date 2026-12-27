"""Build the offline dossier. No browser calls, no remote dependencies."""
from assemble import *
import base64, gzip, html, mimetypes, itertools
from markdown_it import MarkdownIt
from urllib.parse import urlsplit
OUTFILE=HOME/'全库检索.html'
ENTRY=HOME.name+'/'
def get_katex():
    if os.environ.get('KATEX_HOME'):return Path(os.environ['KATEX_HOME'])
    return sorted(Path.home().glob('.vscode/extensions/goessner.mdmath-*/node_modules/katex'))[-1]
def b64(bytestring):return base64.b64encode(bytestring).decode('ascii')
def mathlib():
    d=get_katex()
    version=json.loads((d/'package.json').read_text('utf8'))['version']
    js=(d/'dist/katex.min.js').read_text(encoding='utf8')
    css=(d/'dist/katex.min.css').read_text(encoding='utf8')
    license=(d/'LICENSE').read_text(encoding='utf8')
    def font(m):
        path=d/'dist'/m[1]
        return 'src:url(data:font/woff2;base64,'+b64(path.read_bytes())+') format("woff2")'
    css=re.sub(r'src:url\((fonts/[^()]*?\.woff2)\)[^}]*',font,css)
    assert 'url(fonts/'not in css and '</script'not in js.lower()
    save(HELPER/'KaTeX许可.txt','KaTeX '+version+'\n'+license)
    return js,css,version+'\n'+license
def normpath(s):
    return posixpath.normpath(s.replace('\\','/'))
def read_hub():
    a={}
    for d in [HOME,GROUP,LEAN,OUT]:
        for p in d.glob('*.md'):
            if p.name=='交付核对.md':continue
            a[rel(p)]=norm(p.read_bytes())
    return a
def safe_url(p,u,items,alt):
    if u.startswith(('https://','http://','mailto:')):return u
    if u.startswith('#'):return '#'+docid(p)+'@'+u[1:]
    if u.startswith(('javascript:', 'data:','file:')):return '#'
    h=unquote(u);where=h.partition('#')
    q,how=fullpath(p,where[0]);q=alt.get((p,where[0]),q)
    if q==ENTRY+OUTFILE.name:return '#'+where[2] if where[2] else '#home'
    if q in items:return '#'+docid(q)+('@'+where[2]if where[2] else '')
    if '!/'in q:return url(q,HOME)
    if q.startswith('../') or q.startswith('/'):return '#'
    return url(q,HOME)+('#'+where[2]if where[2] else '')
PL=re.compile(r'(\$\$)([\s\S]+?)\$\$|(?<![\\$])(\$)([^$\r\n]+?)(?<!\\)\$(?!\$)')
md=MarkdownIt('commonmark',{'html':False,'linkify':False,'typographer':False}).enable('table')
def markdown(p,s,items,alt):
    saves=[]
    def sub(m):
        tx=m[2]or m[4]or ''
        x='MXQ'+str(len(saves))+'QXM'
        mode='eq blockmath' if m[1] else 'eq'
        saves.append('<span class="'+mode+'">'+html.escape(tx.strip())+'</span>')
        return x
    # Formulas are stored as inert text and rendered on demand with trust disabled.
    s2=PL.sub(sub,s)
    out=md.render(s2)
    out=re.sub(r'<img [^>]*>',r'<span>插图见原始文件</span>',out)
    def link(m):
        h=safe_url(p,html.unescape(m[1]),items,alt)
        return '<a href="'+html.escape(h,quote=True)+'"'+(' rel="noopener noreferrer" target="_blank"'if not h.startswith('#')else '')
    out=re.sub(r'<a href="([^"]*)"',link,out)
    out=re.sub(r'&lt;a id=&quot;(g\d+)&quot;&gt;&lt;/a&gt;',r'<span id="\1"></span>',out)
    out=re.sub(r'(<h[1-6]>)(G\d{3})　',lambda m:m[1][:-1]+' id="'+m[2].lower()+'">'+m[2]+'　',out)
    out=re.sub(r'<span id="g\d+"></span>','',out)
    out=out.replace('<table>','<div class="gridtable"><table>').replace('</table>','</table></div>')
    out=re.sub(r'MXQ(\d+)QXM',lambda m:saves[int(m[1])],out)
    return out
def produce():
    lib,css,license=mathlib()
    items,texts=tuple(snapshot())[:2]
    # Refresh anchor tables after adding the project README entry.
    refs,stats=reports(items,texts);alt,_=aliases(items,texts)
    audit=json.loads((OUT/'Lean审计.json').read_text('utf8'))
    roles=json.loads((HELPER/'模块提要.json').read_text('utf8'))
    hub=read_hub()
    for p in hub:
        items[p]=dict(path=p,role='本次整理',phase='总整理',id=docid(p),sha='',n=len(hub[p].encode()))
        texts[p]=hub[p]
    for p,b in filelist():
        if p.endswith('.log'):texts[p]=b.decode('utf-8-sig','replace').replace('\r','')
    records=[];bo=[];sources=[];seen={};keys={};pidx={}
    def put(s):
        if not s:return -1
        if s not in seen:seen[s]=len(sources);sources.append(s)
        return seen[s]
    current={};titles={};entry=[rel(HOME/t) for t in ['README.md']+[p.name for p in sorted(HOME.glob('0*.md'))]]
    for p,r in items.items():
        t=texts.get(p,'');e=ext(p)
        cat='files';title=Path(p).name
        h0=re.search(r'^#[ \t]+(.*)$',t,re.M)if e=='.md'else None
        if h0:title=h0[1]
        if p in hub:
            cat='guide' if p in entry else ('volume' if '/专题/' in p else 'card')
            if cat=='guide':title=Path(p).name[:2]+' · '+title if p!=entry[0]else 'H1 研究总整理'
        elif p in GROUPS:cat='notes'
        elif e in ('.md','.tex','.bib','.cff'):cat='paper'
        elif e=='.lean':cat='lean' if isnormal(p)else 'snapshot'
        elif e in ('.h','.c','.py','.log','.txt'):cat='evidence'
        title=title.strip()
        topic=GROUPS.get(p,['',''])[1]
        rnd=research_round(p)
        if rnd:title='R%02d · '%rnd+title
        m=dict(id=docid(p),t=title,p=p,c=cat,k=topic,s=r['phase'],a=put(t),n=r['n'],h=r['sha'],u=url(p,HOME),o=r['role'])
        if cat=='guide':m['rank']=entry.index(p)
        if rnd:m['rnd']=rnd
        if e=='.lean':
            key=audit['files'][p];n=audit['nodes'][key];name=n['module']
            if name not in ('Audit','Check'):
                pref=p.split('/')[1]+'/'+name if p.startswith('研究资料/R')else name
                m['t']=name+' · '+roles.get(pref,roles[name])
            m['ver']=key[:8];m['card']=docid(ENTRY+'Lean/'+name+'_'+key[:8]+'.md')
            m['checks']=[[q['line'],q['name'],q['kind'],int(q['private']),q.get('axioms',[])]for q in n['decls']]
            m['ok']=bool(n['ok'])
        if e=='.md':m['fmt']=put(markdown(p,t,items,alt))
        if p in GROUPS:m['vol']=docid(ENTRY+grpath(topic))
        if not t and '!/'in p:m['o']+=' · 压缩包内'
        records.append(m);pidx[p]=m['id']
    order=['guide','notes','lean','paper','volume','evidence','snapshot','files','card']
    records.sort(key=lambda r:(order.index(r['c']),r.get('rank',0),r.get('rnd',99),r['id'] if r['c']=='notes'else r['p']))
    assert len({r['id'] for r in records})==len(records)
    data=dict(r=records,b=sources,t=TOPICS,e=[pidx[p]for p in entry],v={cat:pidx[ENTRY+grpath(cat)]for cat in TOPICS},license=license)
    content=json.dumps(data,separators=(',',':'),ensure_ascii=False).encode('utf8')
    raw=b64(gzip.compress(content,compresslevel=6,mtime=0))
    template=(HELPER/'reader.html').read_text('utf8')
    for tag,value in [('§CSS§',css),('§LIB§',lib),('§ARCHIVE§',raw)]:
        assert template.count(tag)==1
        template=template.replace(tag,value)
    save(OUTFILE,template)
    print('Indexed',len(records),'records,',len(sources),'text or rendering blocks,',len(content),'raw bytes,',OUTFILE.stat().st_size,'HTML bytes.')
if __name__=='__main__':produce()
