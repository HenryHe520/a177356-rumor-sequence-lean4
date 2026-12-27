"""Build static inventories. Reads only the collection. Does not run experiments or change originals."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from collections import Counter,defaultdict
from zipfile import ZipFile
from urllib.parse import unquote,quote
import sys,os,csv,io,json,re,posixpath,struct,math
from lean_audit import HOME,ROOT,OUT,rel,norm,clean,declarations,scope
ASSETS=HOME/'资料表'
GROUP=HOME/'专题'
LEAN=HOME/'Lean'
HELPER=HOME/'工具'
GL='研究资料/全局研究/'
F=(HELPER/'专题分组.json')
CLASS=json.loads(F.read_text('utf8'))
TOPICS=CLASS['topics']
GROUPS={GL+p:('G%03d'%i,k) for i,(p,k) in enumerate(CLASS['files'],1)}
def save(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(x.rstrip()+'\n',encoding='utf8')
def jsave(p,obj):
    save(p,json.dumps(obj,ensure_ascii=False,indent=1))
def table(name,columns,rows):
    ASSETS.mkdir(parents=True,exist_ok=True)
    with (ASSETS/(name+'.tsv')).open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(columns.split())
        for r in rows:
            assert len(r)==len(columns.split()), (name,r)
            w.writerow([str(t).replace('\r','').replace('\t','  ').replace('\n','\\n') for t in r])
def filelist():
    for p in sorted(ROOT.rglob('*'),key=lambda f:f.as_posix()):
        if not p.is_file() or '.git' in p.parts or HOME in p.parents:continue
        yield rel(p),p.read_bytes()
        if p.suffix.lower()=='.zip':
            with ZipFile(p) as z:
                for e in sorted(z.infolist(),key=lambda e:e.filename):
                    if not e.is_dir():yield rel(p)+'!/'+e.filename,z.read(e)
def ext(p):return Path(p).suffix.lower()
def role(p):
    k=ext(p)
    if k=='.lean':return 'Lean 核查入口' if Path(p).stem in ('Audit','Check') else 'Lean 证明与定义'
    if k=='.md':return '研究笔记或目录'
    if k in ['.tex','.pdf','.bib','.cff']:return '论文及引文'
    if k in ['.c','.h','.py']:return '验证或计算程序'
    if k in ['.olean','.pyc']:return '既有编译产物'
    if k in ['.tsv','.csv','.npz','.json']:return '数据表或记录'
    if k in ['.log']:return '运行记录'
    if k in ['.bin','.flag']:return '二进制数据或暂停标记'
    if k=='.zip':return '历史快照'
    return '说明或其他'
def phase(p):
    if '!/' in p:return '压缩包内'
    if p.startswith('release_bundle/'):return '发布版'
    if p.startswith('preprint/'):return '论文配套'
    if p.startswith('历史存档/'):return '历史存档'
    if p.startswith(GL):return '全局研究'
    if re.match(r'研究资料/R(\d+)/',p):return p.split('/')[1]
    if p.startswith('研究资料/专题调研/'):return '专题调研'
    return '项目及早期汇总'
def at(p):return ROOT/p
def lnk(p,folder=HOME):
    return quote(os.path.relpath(at(p.split('!/')[0]),folder).replace('\\','/'),safe='/._-~!:').replace('%2F','/')
def url(p,folder=HOME):
    return os.path.relpath(at(p.split('!/')[0]),folder).replace('\\','/').replace(' ','%20').replace('(','%28').replace(')','%29')
def rawid(p):return 'X'+sha256(p.encode()).hexdigest()[:12]
def docid(p):return GROUPS.get(p,[rawid(p)])[0]
def viewer(p,line=0,nested=True):
    return ('../' if nested else '')+'全库检索.html#'+docid(p)+(':'+str(line) if line else '')
def grpath(k):return '专题/'+k+'_'+TOPICS[k]+'.md'
def hdrs(s):
    return [(s.count('\n',0,m.start())+1,len(m[1]),m[2].strip()) for m in re.finditer(r'^(#{1,6})[ \t]+(.+)$',s,re.M)]
def paper(s):
    rx=r'\\begin\{(thm|lem|cor|prop|theorem|lemma|proposition|corollary|conjecture|rem|remark)\}([\s\S]+?)\\end\{\1\}'
    for m in re.finditer(rx,s):
        sec=re.findall(r'^\\section\{([^\n]*)\}',s[:m.start()],re.M)
        t=m[2].strip()
        a=re.search(r'\\label\{([^}]+)\}',t)
        yield s.count('\n',0,m.start())+1,m[1],(a[1] if a else ''),len(sec),t
def snapshot():
    items={};texts={};dups=defaultdict(list);schedule={}
    for p,b in filelist():
        assert p not in items
        h=sha256(b).hexdigest()
        d=items[p]=dict(path=p,phase=phase(p),role=role(p),ext=ext(p),n=len(b),sha=h,id=docid(p))
        dups[h].append(p)
        if ext(p) in ['.md','.tex','.lean','.bib','.cff','.py','.c','.h','.txt'] or Path(p).name=='LICENSE':
            try:texts[p]=norm(b)
            except UnicodeDecodeError:pass
        if p in GROUPS:
            s=texts[p];h0=hdrs(s)[0][2]
            d.update(topic=GROUPS[p][1],title=h0)
    assert len(set(r['id'] for r in items.values()))==len(items)
    assert {p for p in items if p.startswith(GL) and p.endswith('.md')}==set(GROUPS)|{GL+'README.md'}
    book=[]
    for n,line in enumerate(at('release_bundle/SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines(),1):
        if not line.strip():continue
        h,k=line.strip().split(maxsplit=1);k=k.lstrip('*')
        real=items.get('release_bundle/'+k,{}).get('sha','')
        book.append([k,h,real,'通过' if h==real else '需核对'])
    table('发布版原清单复核','路径 原值 实测SHA256 比较',book)
    for h,ls in dups.items():
        first=min(ls,key=lambda x:('!'in x,not x.startswith('release_bundle/'),len(x),x))
        for p in ls:items[p].update(first=first,copies=len(ls))
    table('全部文件','编号 来源 用途 路径 字节 SHA256 同字节份数 同内容代表',([r[k]for k in ['id','phase','role','path','n','sha','copies','first']]for r in items.values()))
    table('程序日志数据','编号 来源 用途 路径 大小 SHA256',([r[k]for k in ['id','phase','role','path','n','sha']]for r in items.values() if r['ext'] not in {'.md','.lean','.tex','.pdf','.zip','.bib','.cff'}))
    for p in items:
        if ext(p)=='.zip':
            names=[q for q in items if q.startswith(p+'!/')]
            schedule[p]=dict(files=len(names),bytes=sum(items[q]['n'] for q in names),types=dict(Counter(ext(q)for q in names)))
    t=at(GL+'absolute_center37.tsv').read_text('ascii').splitlines()
    seg=[tuple(map(int,q.split()))for q in t if q.strip()]
    assert all(0<=x<=m+1 and (i==0 or m>seg[i-1][0]) for i,(m,x) in enumerate(seg))
    b=at(GL+'fold_lift_549755813868.bin').read_bytes()
    first,tail=b.split(b'\n',1);t,n,c,digest=first.decode('ascii').split()
    assert sha256(tail).hexdigest()==digest and len(tail)==8*int(c)
    z=struct.unpack('<'+'Q'*int(c),tail)
    assert len(set(z))==len(z)
    st=at(GL+'absolute_center37.log').read_text('utf-8-sig')
    stp=int(re.findall(r'stopped by flag (\d+)',st)[-1])
    checkpoint=dict(absolute_saved=seg[-1],absolute_stopped=stp,replay=stp-seg[-1][0],rows=len(seg),fold_initial=int(t),fold_layer=2*int(n),fold_count=int(c),fold_payload_SHA256=digest,paused=at(GL+'pause_replay.flag').exists())
    data=dict(disk=sum('!/'not in p for p in items),zipentries=sum('!/'in p for p in items),unique=len(dups),release_checked=len(book),release_mismatch=sum(a!=b for _,a,b,_ in book),archives=schedule,checkpoint=checkpoint,disktypes=dict(Counter(ext(p) for p in items if '!/'not in p)),ziptypes=dict(Counter(ext(p) for p in items if '!/'in p)))
    jsave(OUT/'范围与断点.json',data)
    return items,texts,data
def fullpath(p,h):
    dest=unquote(h.strip('<>')).split('#',1)[0]
    if re.match(r'^(?:https?|mailto|file|ftp):',dest,re.I):return '', '外部引用'
    if not dest:return p,'页内'
    if '!/' in p:
        z,g=p.split('!/',1)
        return z+'!/'+posixpath.normpath(posixpath.join(posixpath.dirname(g),dest)),'压缩包内'
    return posixpath.normpath(posixpath.join(posixpath.dirname(p),dest)),'相对链接'
def reports(items,texts):
    idx=[];sections=[];anchors=[];paperlist=[];edges=[];refs=defaultdict(list);missing=[]
    for p,s in texts.items():
        if ext(p) not in ('.md','.tex'):continue
        key=docid(p)
        if p.endswith('.md'):
            heads=hdrs(s)
            title=heads[0][2] if heads else Path(p).stem
            entries=list(enumerate(s.splitlines(),1));flag=False;tag=''
            for j,l in entries:
                if l.lstrip().startswith(('\x60\x60\x60','~~~')):flag=not flag
                if flag:continue
                if re.match(r'^#{1,6}\s+',l):tag=l.strip('# ')
                m=re.search(r'(\\boxed\s*[\{\(]|(?:^|^#+\s*|^\*\*|^[-*]\s+\*\*|^\d+\.\s*\*\*)(?:主定理|命题|定理|计算定理|有限命题|推论|引理|猜想|等价|判据|结论|反例|问题|更正|勘误|修正|限制|注意|局限|例外|未证|边界|证据|还缺|已知|尚未|证明目标)|(?:未能|仍未|没有|尚未|不能|还未)(?:证明|推出|解决|排除|断言)|\*\*(?:Theorem|Corollary|Lemma|Proposition))',l,re.I)
                if m:anchors.append([key,p,j,tag,m[0],l])
                for m in re.finditer(r'\[([^\]]*)\]\(([^)\n]*)\)',l):
                    a,b=fullpath(p,m[2])
                    if b in ['相对链接','压缩包内'] and a not in items:
                        if (ROOT/a).is_dir() or a.startswith(HOME.name+'/'): b='目录或本次整理'
                        else:b='历史路径待定位';missing.append([p,j,m[2],a])
                    if a in items:refs[p].append((a,j,m[1]))
                    edges.append([key,p,j,m[1],m[2],b,a,docid(a)if a in items else ''])
            for num,lev,k in heads:sections.append([key,p,num,lev,k])
        else:
            heads=[(s.count('\n',0,m.start())+1,1+m[1].count('sub'),m[2])for m in re.finditer(r'^\\((?:sub)*section)\*?\{([^\n]*?)\}(?=\\label|$)',s,re.M)]
            title=Path(p).stem
            for num,lev,k in heads:sections.append([key,p,num,lev,k])
            for num,k,label,sec,txt in paper(s):
                paperlist.append([key,p,num,sec,k,label,txt])
                anchors.append([key,p,num,sec,k,txt])
        idx.append([key,p,title,phase(p),items[p].get('topic',''),len(s.splitlines()),len(heads),items[p]['sha']])
    table('全部文稿','编号 路径 文题 来源 分组 总行数 标题数 SHA256',idx)
    table('全书小节','编号 路径 行号 标题级别 标题原文',sections)
    table('命题公式与限制定位','编号 路径 行号 所在小节 匹配内容 原文行或环境',anchors)
    table('论文逐条陈述','编号 路径 行号 章序 环境 原标签 环境原文',paperlist)
    table('文稿交叉引用','源编号 来源 行号 说明 原目标 类别 解析路径 目标编号',edges)
    table('历史链接待核','来源 行号 原目标 解析路径',missing)
    return refs,dict(manuscripts=len(idx),headings=len(sections),locators=len(anchors),paperblocks=len(paperlist),links=len(edges),oldbroken=len(missing))

def aliases(items,texts):
    # Keep original file paths and separate verified title matches from name-only suggestions.
    byname=defaultdict(list);bytitle=defaultdict(list)
    for p in items:
        byname[Path(p).name].append(p)
        if p in GROUPS:bytitle[items[p]['title']].append(p)
    data=[];alt={};summary=Counter()
    with (ASSETS/'历史链接待核.tsv').open(encoding='utf-8-sig') as f:
        for src,j,h,a in list(csv.reader(f,delimiter='\t'))[1:]:
            k=Path(a).name;locs=byname[k]
            if h=='.':how='归档目录本身';locs=[src.split('!/')[0]]
            elif len(bytitle[Path(a).stem])==1 and src.startswith(GL):
                locs=bytitle[Path(a).stem];how='标题逐字相同'
            elif k.endswith('.olean') and not locs:
                how='旧编译产物未保存，列同名源码'
                locs=byname[Path(a).stem+'.lean']
            elif locs:
                how='同名且内容唯一' if len({items[u]['sha'] for u in locs})==1 else '同名多版，待辨'
            else:how='未定位'
            locs=sorted(locs,key=lambda x:(src.split('!')[0]!=x.split('!')[0],'!/'in x,not x.startswith('release_bundle/'),x))
            if how=='同名多版，待辨':
                # If an identical original document exists, its own relative paths settle the choice.
                peers=[u for u,w in texts.items() if u.endswith('.md') and w.strip()==texts[src].strip()]
                same=[v for v in locs if any(v==posixpath.normpath(posixpath.join(posixpath.dirname(u),unquote(h))) for u in peers)]
                if len(same)==1:
                    how='同文归档的精确相对路径'
                    locs=same+[u for u in locs if u!=same[0]]
            if how in ('标题逐字相同','同名且内容唯一','同文归档的精确相对路径'):alt[(src,h)]=locs[0]
            summary[how]+=1
            data.append([src,j,h,how,' | '.join(locs)])
    table('历史链接对照','原文 行号 原目标 对照依据 候选原件',data)
    return alt,dict(summary)
def compact(s):return re.sub(r'\s+',' ',s).strip()
def old_index():
    q=at(GL+'README.md').read_text(encoding='utf-8-sig').splitlines()
    num=0;parts=[];where={};by=defaultdict(list)
    for j,s in enumerate(q,1):
        if s.startswith('## '):
            num+=1;parts.append(['I%03d'%num,j,s[3:],[]])
        if not num:continue
        for m in re.finditer(r'\]\(([^)\n]+?\.md)\)',s):
            p=GL+unquote(m[1])
            if p in GROUPS:
                g=docid(p)
                if g not in parts[-1][3]:parts[-1][3].append(g)
                if j not in by[p]:by[p].append(j)
                where.setdefault(p,(parts[-1][0],j,parts[-1][2]))
    table('原索引栏目','栏目 原行号 原标题 本次编号',([n,j,t,' '.join(v)] for n,j,t,v in parts))
    return where,parts,by
def group_pages(items,texts,refs,alt):
    where,parts,by=old_index()
    incoming=defaultdict(set);indexed=defaultdict(set)
    for x,vs in refs.items():
        for p,j,lbl in vs:
            if x in GROUPS and p in GROUPS:incoming[p].add(x)
    for (x,h),p in alt.items():
        if x in GROUPS and p in GROUPS:incoming[p].add(x)
    for p,(g,cat) in GROUPS.items():
        indexed[cat].add(p)
    oldlines=texts[GL+'README.md'].splitlines()
    def blurb(p,j):
        a=j-1;b=j
        while a>0 and oldlines[a-1].strip() and not oldlines[a-1].startswith('#') and not oldlines[a].startswith('- '):a-=1
        while b<len(oldlines) and oldlines[b].strip() and not oldlines[b].startswith(('#','- ')):b+=1
        val='\n'.join(oldlines[a:b])
        if '$$' in val and val.count('$$')%2:val=oldlines[j-1]
        def sub(m):
            label,name=m[1],m[2];q=GL+name
            if q in GROUPS:return '['+docid(q)+' · '+label+']('+url(q,GROUP)+')'
            return label
        return re.sub(r'\[([^\[\]\n]+)\]\(([^)\n]+)\)',sub,val).strip().removeprefix('- ')
    rows=[];hub=['# 二十个专题与全局文稿总目','',
        '[回到总入口](README.md) · [全文查找](全库检索.html) · [原研究索引](../研究资料/全局研究/README.md) · [原索引栏目表](资料表/原索引栏目.tsv)','',
        '每篇独立文稿只选一个主专题。G 编号按本次快照中原索引第一次链接到该文的先后编排，与发现时间、研究轮次和定理编号无关。跨专题的联系在每篇下方列出。原索引若一个栏目合写多篇，仍分别登记。','',
        '“公式入口”定位带框公式所在行，部分稿件用它记录中间计算或条件。全文和每一节的入口也保留，便于核对没有显式标注的结论。专题不作为证明等级。','',
        '| 专题 | 篇数 | 读法 |','|---|---:|---|']
    guide=json.loads((HELPER/'导读.json').read_text('utf8'))
    for cat in sorted(TOPICS):
        guide0=guide[cat]
        ps=sorted(indexed[cat],key=docid)
        hub.append('| ['+cat+' · '+TOPICS[cat]+']('+grpath(cat)+') | '+str(len(ps))+' | '+guide0[0]+' |')
        body=['# '+cat+'　'+TOPICS[cat],'','[专题总目](../05_专题总目.md) · [回到总入口](../README.md) · [离线检索](../全库检索.html#topic-'+cat+')','',
              guide0[0],'',guide0[1],'',guide0[2],'','本卷收录 '+str(len(ps))+' 篇。标题通往原稿。摘要取自原索引的关联段落，可能合列多篇或保留旧阶段的数值。条件与新进展看本篇及后继稿。小节前的数字是正文行号，打开后可在检索页定位。','']
        for p in ps:
            g=docid(p)
            body.append('- ['+g+'　'+items[p]['title']+'](#'+g.lower()+')')
        for p in ps:
            s=texts[p];g=docid(p);name=items[p]['title'];old,j,oh=where[p];heads=hdrs(s)[1:]
            linked={q for q,_,_ in refs[p] if q in GROUPS}|{u for (x,_),u in alt.items()if x==p and u in GROUPS}
            faces=[docid(q) for q in sorted(linked,key=docid)]
            code=sorted({q for q,_,_ in refs[p] if q in items and ext(q) not in ('.md','.tex')})
            hints=[(i,t)for i,t in enumerate(s.splitlines(),1) if re.search(r'\\boxed\b',t)]
            def subln(n,t):return '['+str(n)+' · '+t.replace('[','［').replace(']','］')+']('+viewer(p,n)+')'
            def local(q):return '['+docid(q)+']('+url(q,GROUP)+')'
            body.extend(['','<a id="'+g.lower()+'"></a>','','## '+g+'　['+name+']('+url(p,GROUP)+')','',
                 '[查全文]('+viewer(p)+') · [原摘要 '+old+']('+viewer(GL+'README.md',j)+') · '+str(len(s.splitlines()))+' 行',''])
            body+=['> **原索引摘录**　'+blurb(p,j).replace('\n','\n> '),'']
            body.append('　'.join(subln(n,t)for n,l,t in heads) or '[不分节的正文]('+viewer(p)+')')
            if hints:body+=['','公式入口　'+' · '.join('['+str(n)+']('+viewer(p,n)+')'for n,t in hints)]
            if linked:body+=['','文内引用　'+' '.join(local(q)for q in sorted(linked,key=docid))]
            if incoming[p]:body+=['','引到本篇　'+' '.join(local(q)for q in sorted(incoming[p],key=docid))]
            if code:body+=['','程序和记录　'+' · '.join('['+Path(q).name+']('+url(q,GROUP)+')'for q in code)]
            rows.append([g,cat,TOPICS[cat],name,p,len(s.splitlines()),old,' '.join(map(str,by[p])),len(heads),' '.join(str(n) for n,t in hints),' '.join(faces),' '.join(sorted(map(docid,incoming[p]))),' | '.join(code)])
        save(HOME/grpath(cat),'\n'.join(body))
    hub+=['','## 按编号查找','','| 编号 | 稿名与原件 | 专题条目 | 原摘要 |','|---|---|---|---|']
    for g,cat,k,name,p,n,old,*_ in sorted(rows):
        hub.append('| ['+g+']('+viewer(p,nested=False)+') | ['+name.replace('|','∣')+']('+url(p)+') | ['+cat+']('+grpath(cat)+'#'+g.lower()+') | ['+old+']('+viewer(GL+'README.md',where[p][1],False)+') |')
    table('全局564篇','编号 专题 主题 主标题 原件 总行数 原索引号 原索引引用行 小节数 框公式行 引用编号 被引编号 程序与记录',sorted(rows))
    save(HOME/'05_专题总目.md','\n'.join(hub))
    return len(parts)
def research_round(p):
    if 'R01-R23.zip!/' in p:
        m=re.match(r'report(?:_round(\d+))?\.md$',Path(p).name)
        if m:return int(m[1] or '1')
    m=re.fullmatch(r'研究资料/(?:R\d+/)?report_round(\d+)\.md',p)
    return int(m[1]) if m else None
def chronology(items,texts):
    src='研究资料/A177356_H1_progress_R01-R23.md'
    old=texts[src];notes=[s[-2].strip() for s in (l.split('|')for l in old.splitlines() if re.match(r'^\| \[\d\d\]',l))]
    assert len(notes)==23
    notes+=json.loads((HELPER/'轮次.json').read_text('utf8'))
    files={research_round(p):p for p in texts if research_round(p)}
    assert len(files)==len(notes)==40
    body=['# 从首篇报告到第 40 轮','','[总入口](README.md) · [前 23 轮总报告]('+url(src)+') · [早期压缩包](../历史存档/归档包/A177356_H1_archive_R01-R23.zip) · [全局研究专题](05_专题总目.md)','',
          '按历史顺序定位原始说法。第 1–23 轮的单行概括取自当时总报告第七节，需连同后来的勘误阅读。前 23 轮的“原文”直接打开离线收录的压缩包内正文，后 17 轮另有工作区原件。这里的 D 在早期报告可能指汇合步数。','',
          '| 阶段 | 主要结果及限制 | 报告 |','|---|---|---|']
    rows=[]
    for n in range(1,41):
        p=files[n];g=docid(p)
        rec='[原文]('+viewer(p,nested=False)+')'
        if n>=24:rec+=' · [文件]('+url(p)+')'
        body.append('| R%02d | '%n+notes[n-1].replace('|','∣')+' | '+rec+' |')
        rows.append([n,g,p,notes[n-1]])
    body+=['','## 早期勘误保留表','',
        '以下表格按早期报告第六节原样保留。第 27 分母例子的证据后来已有更新，见表后说明。','',old.split('## 6. ')[1].split('\n',1)[1].split('## 7. ')[0].strip(),'',
        '修订后发布版还收入了 [H1Coalesce27](../release_bundle/lean/H1Coalesce27.lean) 的机器证明。旧表中的“仅有限验证”描述的是早期快照。与之对应的分母 49 证明见 [H1CoalesceCounterexample](../release_bundle/lean/H1CoalesceCounterexample.lean)。两组都是缩放或有理模型，均不能充当整数 H1 的反例。','',
        '## 报告内的结果与复核位置','',
        '目录提取原稿的小节名。程序名称只来自所在轮目录，旧压缩包中不同实验的归属请用[全部文件表](资料表/全部文件.tsv)和原报告相互核对。']
    for n in range(1,41):
        p=files[n];body+=['','### R%02d'%n,'',' · '.join('['+str(j)+'　'+k.replace('[','［').replace(']','］')+']('+viewer(p,j,False)+')'for j,l,k in hdrs(texts[p])if l==2) or '[原报告]('+viewer(p,nested=False)+')']
        if n>=25:
            ps=[q for q in items if q.startswith('研究资料/R'+str(n)+'/') and ext(q)in ('.lean','.py','.log','.c','.tsv') and '/build/'not in q]
            body+=['',' · '.join('['+Path(q).name+']('+url(q)+')' for q in ps)]
    save(HOME/'03_四十轮沿革与勘误.md','\n'.join(body))
    table('四十轮','轮次 文件号 路径 摘要',rows)

def isnormal(p):return '!/'not in p and Path(p).stem not in ('Audit','Check')
def leanpages(items,texts):
    audit=json.loads((OUT/'Lean审计.json').read_text('utf8'))
    assert audit.get('complete')
    nodes=audit['nodes'];mapping=audit['files']
    assert set(mapping)=={p for p in items if ext(p)=='.lean'}
    roles=json.loads((HELPER/'模块提要.json').read_text('utf8'))
    def group(p):
        if isnormal(p):return scope(p)
        if '!/'not in p:return '核查入口'
        return '压缩包版本'
    def rep(k):
        return min(nodes[k]['paths'],key=lambda p:('!/'in p,len(p),p))
    def ro(p):
        name=Path(p).stem
        if name in ('Audit','Check'):return '公理清单复验' if name=='Audit' else '环境名称检查'
        pref=(p.split('/')[1]+'/' if p.startswith('研究资料/R') else '')+name
        return roles.get(pref,roles[name])
    def filename(k):return nodes[k]['module']+'_'+k[:8]+'.md'
    def findnode(k):return 'Lean/'+filename(k)
    def ref(k):return '['+nodes[k]['module']+' · '+k[:6]+']('+filename(k)+')'
    def check(q):return q['kind']in ('theorem','lemma')
    def nums(n):
        a=[q for q in n['decls'] if check(q)]
        return (sum(not q['private']for q in a),sum(q['private']for q in a),len(n['decls'])-len(a))
    def result(n):return '通过'if n.get('ok')else '待复查'
    def depname(n):return ', '.join(n['imports']) or '内建环境'
    def axlabel(q):
        if not check(q):return '随模块编译'
        if not q.get('ok'):return '待核'
        return ', '.join(q['axioms']) or '无公理依赖'
    aliases=defaultdict(list);affected=defaultdict(list);cross=defaultdict(list)
    for k,n in nodes.items():
        aliases[n['module']].append(k)
        for r in n['deps'].values():affected[r].append(k)
        for p in n['paths']:
            assert sha256(texts[p].encode()).hexdigest()==n['sha']
        for q in n['decls']:
            if isnormal(rep(k)) and check(q):cross[q['name']].append(k)
    assert len({filename(k)for k in nodes})==len(nodes)
    records=[];vers=[];paths=[];graph=[];main=[];axstat=Counter();coverage=defaultdict(Counter)
    groups=['发布','R25–35','R36–40','专题','全局','核查入口','压缩包版本']
    sections={g:[]for g in groups}
    book=['# Lean 证明源码与版本总目','','[总入口](README.md) · [按名称搜索](全库检索.html#mode-lean) · [逐条声明表](资料表/现有Lean声明.tsv) · [全部来源](资料表/Lean全部来源.tsv) · [核查明细](核查/Lean审计.json)','',
        '## 计数与复编口径','',
        '现有证明源码取发布目录、R25–40、专题调研及全局研究的实际 .lean 文件。保留研究版同名模块。含 Audit、Check 的文件在本表中指文件名恰为这两个词的审计或检查入口，单列。早期归档里的源码按快照保留，不与工作区重复累加。','',
        '每个文件名通往一张模块卡。卡上逐条列出声明原签名、行号、公开或私有、编译日志与定理公理依赖。匿名 example 以行号定位，结构体、归纳类型和定义的自动生成辅助常量不另作人工定理统计。','',
        '| 来源 | 源文件数 | 公开 theorem | 私有 theorem | 其他声明或例子 |','|---|---:|---:|---:|---:|']
    for key in nodes:
        n=nodes[key];p=rep(key);g=group(p);a,b,c=nums(n);title=n['module'];d=ro(p);tag='现有' if isnormal(p) else g
        coverage[g].update(dict(files=1,public=a,private=b,other=c))
        src='[打开原稿]('+viewer(p)+') · ['+('压缩包' if '!/'in p else '源码文件')+']('+url(p,LEAN)+')'
        sub=['# '+title+'　'+d,'','[Lean 总目](../04_Lean总目.md) · '+src+' · [原始审计输出](../核查/'+n['log']+')','',
             '本次归组为 '+g+'。'+str(a)+' 条公开定理，'+str(b)+' 条私有定理，另有 '+str(c)+' 条定义、类型或例子。复编'+result(n)+'，警告数 '+str(n.get('warnings','—'))+'。','',
             '版本键 \x60'+key+'\x60。它同时考虑模块名、规范化源码、实际使用的依赖版本。','',
             '**直接导入**　'+(' · '.join(ref(v)for v in n['deps'].values())+(' · 'if n['deps']and'Std'in n['imports']else '')+('Std' if 'Std'in n['imports']else '') or '无显式导入'),'',
             '**直接引用本版**　'+(' · '.join(ref(v)for v in affected[key]) or '本次未发现'),'',
             '**同名其他版本**　'+(' · '.join(ref(v)for v in aliases[title]if v!=key) or '无'),'','## 版本出处','']
        for srcp in n['paths']:
            paths.append([srcp,group(srcp),docid(srcp),key,n['sha'],title,d,a,b,c,n['lines'],depname(n),result(n),n.get('warnings',''),n['log']])
            sub.append('- ['+srcp+']('+viewer(srcp)+')')
        for x,v in n['deps'].items():graph.append([title,key,p,x,v,rep(v)])
        vers.append([key,title,p,g,len(n['paths']),a,b,c,depname(n),n['sha'],result(n),n.get('queries',''),n.get('warnings',''),n['log']])
        if n['decls']:sub+=['','## 声明顺序与原签名','']
        else:sub+=['','本文件是检查入口。见[全部命令]('+viewer(p)+')及[输出](../核查/'+n['log']+')。']
        for q in n['decls']:
            privacy='私有'if q['private']else ('匿名' if q['kind']=='example'else '公开')
            line=q['line'];lab=axlabel(q)
            row=[key,p,phase(p),title,line,q['kind'],privacy,q['name'],q['sig'],lab,n['log']]
            records.append(row)
            if isnormal(p):
                main.append(row)
                if check(q):axstat[lab]+=1
            sub.extend(['','### L'+str(line)+'　\x60'+q['name']+'\x60','',
                '['+privacy+' '+q['kind']+']('+viewer(p,line)+')　'+('公理依赖为 '+lab if check(q) and q.get('axioms') else lab),'',
                '\x60\x60\x60lean',q['sig'],'\x60\x60\x60'])
        save(LEAN/filename(key),'\n'.join(sub))
        srcinfo=phase(p) if g not in ('核查入口','压缩包版本') else Path(p.split('!/')[0]).name
        sections[g].append((p,'| ['+title+']('+findnode(key)+') | '+srcinfo+' | '+d+' | '+str(a)+' / '+str(b)+' | '+result(n)+' |'))
    for g in groups[:5]:
        n=coverage[g];book+=['| '+g+' | '+' | '.join(str(n[i])for i in ('files','public','private','other'))+' |']
    sums=sum((coverage[g]for g in groups[:5]),Counter())
    book+=['| 合计 | '+' | '.join(str(sums[i])for i in ('files','public','private','other'))+' |','',
        '### 同名文件怎样选择','',
        '- [发布版 H1Excursion](../release_bundle/lean/H1Excursion.lean) 承接预定商字。[R28 版](../研究资料/R28/H1Excursion.lean) 处理最大元和混合回返。R29 的 H1Columns 延续 R28 版本。',
        '- [发布版 H1Four](../release_bundle/lean/H1Four.lean) 记录四步分支。[R39 版](../研究资料/R39/H1Four.lean) 处理模 2048 的四前驱。R39 的 H1Gate 和 R40 的 H1Double 延续后一套依赖。','',
        '### 复编与信任边界','',
        '工具链为 \x60'+audit['version']+'\x60。只在临时目录编译，拷贝先规范换行与 BOM，在正文末尾为每条具名 theorem 追加 \x60#print axioms\x60 查询。为核对私有声明，查询与源码处在同一模块。原件、原日志和已有 .olean 均未覆盖。各 ZIP 优先且只用本包依赖，R25–35 与 R36–40 分开处理，早期目录外的 Audit 和 Check 按所导入的发布文件核对。','',
        '逐条检查返回名与声明名，并检查公理集合包含于 propext、Classical.choice、Quot.sound。源码扫描会先去除注释和字符串，再查 sorry、admit、axiom、native_decide 等词。声明数取显式源码，未把自动生成的递归方程算作新定理。编译只证明精确陈述在所列前提下成立，不检查纸笔推导、数学解释、程序运行或 H1 本身。','',
        '工作区和快照合计 '+str(len(mapping))+' 个路径条目，规范化后 '+str(len({n['sha'] for n in nodes.values()}))+' 份不同文本。按源码及整条依赖链共 '+str(len(nodes))+' 个编译单元，其中 '+str(sum(n.get('ok',False) for n in nodes.values()))+' 个通过，共 '+str(sum(n.get('warnings',0)for n in nodes.values()))+' 条编译警告。重复文本在不同依赖环境中可能各编译一次。','',
        '| 本次现有源码定理所用公理 | 条数 |','|---|---:|']
    for v,num in axstat.most_common():book.append('| '+v+' | '+str(num)+' |')
    book+=['','[全部版本及依赖](资料表/Lean版本.tsv) · [直接导入关系](资料表/Lean依赖边.tsv) · [含存档声明表](资料表/Lean各版声明.tsv) · [运行日志](核查/重编译过程.log) · [复核工具](工具/lean_audit.py)','',
           '下表每行按一个编译单元列出。若同一版本出现在多处，进入模块卡查看完整来源。审计入口有 #print 或 #check 查询，相关次数与定理条数分开。历史版功能简介按同名模块定位，具体差异看每版签名与原文。']
    for g in groups:
        book+=['','## '+g,'','| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |','|---|---|---|---:|---|']
        book+=[t for p,t in sorted(sections[g])]
    save(HOME/'04_Lean总目.md','\n'.join(book))
    table('Lean全部来源','原件 类别 文件编号 版本键 规范文本SHA256 模块 用途 公开定理 私有定理 其他 总行 直接导入 复编 警告 日志',sorted(paths))
    table('Lean版本','版本键 模块 一个来源 分组 路径数 公开定理 私有定理 其他 直接导入 规范文本SHA256 状态 公理查询数 警告 日志',sorted(vers))
    table('Lean依赖边','导入者 版本键 原件 被导入模块 依赖键 依赖原件',sorted(graph))
    cols='版本键 代表原件 组别 模块 首行 类别 可见性 声明名 签名原文 定理公理或编译 版本日志'
    table('Lean各版声明',cols,records)
    table('现有Lean声明',cols,main)
    snap=dict(sums=sums,sets=coverage,ax= axstat,public_errors=[q['name'] for n in nodes.values()for q in n['decls']if check(q)and not q.get('ok')],units=len(nodes),files=len(mapping),active_theorems=sum(axstat.values()),all_theorems=sum(nums(n)[0]+nums(n)[1]for n in nodes.values()),warnings=sum(n['warnings']for n in nodes.values()),passed=sum(n['ok']for n in nodes.values()),multinames={a:v for a,v in cross.items()if len(v)>1})
    jsave(OUT/'Lean口径.json',snap)
    return audit,snap

def bridge(texts,audit):
    p='release_bundle/paper/A177356_H1_preprint.tex'
    table0={t[0]:t[1:] for t in json.loads((HELPER/'论文对应.json').read_text('utf8'))}
    reg={}
    for src,k in audit['files'].items():
        if src.startswith('release_bundle/lean/'):
            n=audit['nodes'][k]
            for q in n['decls']:
                if q['kind']=='theorem' and not q['private']:
                    reg[n['module']+'.'+q['name'].split('.')[-1]]=src,k,q
    assert len(reg)==417,len(reg)
    opts={'lem':'引理','cor':'推论','prop':'命题','rem':'说明','thm':'定理'}
    lead=['# 发布论文逐条对照','','[总入口](README.md) · [带标识符的论文](../release_bundle/paper/A177356_H1_preprint.pdf) · [数学叙述版](../release_bundle/paper/A177356_H1_natural_language_v2.pdf) · [TeX 原文](../'+p+') · [按声明查找](04_Lean总目.md)','',
       '以发布版含 Lean 对照的论文为准，按实际章号登记 8 条定理、6 条引理、4 条命题和 4 条推论。另列共用计数器的两则说明。原始数学表述在相应的 TeX 行，术语和前置假设须连同前文阅读。目录中的链接均按实测声明名解析。','',
       '本文中 $u$ 是初始层，$z_i$ 是经过 $i$ 步的状态。论文的 $Q$ 表示允许的分母，$Q=1$ 才是整数情形。$P(v)$ 计长度 $v$ 的不同商字。第七节的 $D(S,h)$ 计反向模像，本次整理其余文稿常用 $D(t,r)$ 表示首次归零的绝对层号。','',
       '## 阅读顺序','','| 章节 | 在 H1 中的用途 |','|---|---|',
       '| 2–3 | 从仿射恒等式排除周期及过长重叠。 |',
       '| 4–6 | 把形式小命中、可构造商字和可能存活轨道的复杂度分开。 |',
       '| 7–8 | 估计候选数，再写成等价归约。候选稀少仍可留下一条路径。 |',
       '| 9–10 | 非整数模型揭示测试的边界。第 10 节另有固定整层消失等价式。 |',
       '| 11 与附录 | 查形式化范围、纸笔补充和主定理对应。 |','']
    nums=Counter();rows=[];entries=[]
    def getref(k):
        src,node,q=reg[k]
        return '[\x60'+q['name']+'\x60]('+viewer(src,q['line'],False)+')'
    for ln,kind,label,sec,t in paper(texts[p]):
        nums[sec]+=1
        no=str(sec)+'.'+str(nums[sec]);head=opts[kind]+' '+no
        if kind=='rem':
            if sec==3:tit,why,scope,ks=('三倍二次幂位移','附带的底数 3 位移情形。','核对附加假设。','H1TripleLag.same_orbit_b3')
            else:tit,why,scope,ks=('精确舍入与二进代价','将整数舍入间隙接到代价计数。','$Q=1$ 的辅助结果。','H1Rounding.no_multiple H1Cutoff.selected_cut H1BinaryCost.price_lower')
        else:tit,why,scope,ks=table0.pop(label)
        if nums[sec]==1:entries+=['','## 第 '+str(sec)+' 节']
        entries+=['','### '+head+'　'+tit,'',why,'',scope,'',
                  '[论文 L'+str(ln)+']('+viewer(p,ln,False)+')　'+' · '.join(getref(k)for k in ks.split())]
        for k in ks.split():
            src,node,q=reg[k]
            rows.append([head,tit,label,ln,scope,src,q['name'],q['line'],node])
    assert not table0
    other=[('第 2 节的仿射回代','H1Bits.run_affine H1Squarefree.scaled_affine'),('分母 49、27 的两组缩放反例','H1CoalesceCounterexample.non_coalescing_coset_49 H1Coalesce27.positive_and_non_coalescing_27'),('固定整层的消失等价式','H1Observe.allDie_iff_cohorts_empty H1Observe.section_10_1')]
    entries+=['','## 其他入口','']
    for a,b in other:entries+=['- '+a+'　'+' · '.join(getref(k) for k in b.split())]
    entries+=['','整份论文、纯数学版、阶段报告、早期存档有重复陈述。[论文环境表](资料表/论文逐条陈述.tsv)按文件和行号列出所有版本中的命题类环境与说明，不能把各版相加当作不同定理数。']
    table('发布论文与Lean','编号 中文题名 标签 TeX行号 形式化范围 模块原件 声明全名 首行 版本键',rows)
    save(HOME/'02_论文逐条对照.md','\n'.join(lead+entries))
    return len(rows)
def catalog():
    items,texts,data=snapshot()
    refs,stats=reports(items,texts)
    alt,summary=aliases(items,texts)
    stats['oldheadings']=group_pages(items,texts,refs,alt)
    chronology(items,texts)
    audit,snap=leanpages(items,texts)
    stats['theoremlinks']=bridge(texts,audit)
    stats['linktypes']=summary
    stats['global']=len(GROUPS)
    stats['globalchars']=sum(len(texts[p]) for p in GROUPS)
    stats['globalmap']=dict(Counter(k for _,k in GROUPS.values()))
    stats['archive_decls']=len([p for p in items if p.endswith('.lean')and '!/' in p])
    jsave(OUT/'编目汇总.json',stats)
    print('Cataloged',len(items),'items,',len(GROUPS),'notes and',snap['active_theorems'],'current theorems.')
    return items,texts,data,audit,alt
if __name__=='__main__':catalog()
