"""Verify the dossier without running the mathematical experiments."""
from assemble import *
import base64,gzip,html
from lean_audit import inventory
def load(name):
    return json.loads((OUT/(name+'.json')).read_text('utf8'))
def rows(path):
    with path.open(encoding='utf-8-sig',newline='') as f:return list(csv.reader(f,delimiter='\t'))
def tsv(n):return rows(ASSETS/(n+'.tsv'))[1:]
def main():
    assert __debug__
    rep=[]
    def add(name,s):rep.append('| '+name+' | '+s+' |')
    index={r[3]:r for r in tsv('全部文件')}
    orig={p:(len(b),sha256(b).hexdigest()) for p,b in filelist()}
    assert len(orig)==len(index)==2629
    assert all(orig[p]==(int(r[4]),r[5])for p,r in index.items())
    assert len({r[0]for r in index.values()})==len(orig)
    packets=[p for p in orig if ext(p)=='.zip']
    assert len(packets)==8
    for p in packets:
        with ZipFile(at(p))as f:assert f.testzip() is None
    assert len(tsv('发布版原清单复核'))==62 and all(t[1]==t[2]for t in tsv('发布版原清单复核'))
    add('原件与历史快照','1,988 个目录内文件和 641 个包内文件全部逐字节复核 SHA-256，8 个 ZIP 的 CRC 校验通过。发布原清单 62 项一致。')
    a=load('Lean审计');s=load('Lean口径')
    sources,mp,nodes=inventory()
    assert mp==a['files']and len(mp)==347 and len(nodes)==172
    groups=Counter();queries=0
    for key,n in nodes.items():
        data=a['nodes'][key]
        assert data['ok'] and data['exit']==0 and data['warnings']==0 and not data['findings']
        assert data['paths']==n['paths']and data['deps']==n['deps']
        assert data['sha']==sha256(sources[n['paths'][0]].encode()).hexdigest()
        assert len(n['decls'])==len(data['decls'])
        log=(OUT/data['log']).read_text('utf8')
        for q,z in zip(n['decls'],data['decls']):
            assert q.items()<=z.items()
            if q['kind']=='theorem':
                queries+=1
                assert z['ok'] and z['observed'] in log and set(z['axioms'])<={'propext','Classical.choice','Quot.sound'}
        if any(isnormal(p)for p in n['paths']):
            groups.update('private'if q['private']else'public'for q in n['decls']if q['kind']=='theorem')
    assert (queries,groups['public'],groups['private'])==(1678,926,296)
    assert len(tsv('现有Lean声明'))==1618
    assert len(tsv('Lean全部来源'))==len(mp)
    assert len(tsv('Lean版本'))==len(list(LEAN.glob('*.md')))==172
    assert len(tsv('Lean各版声明'))==sum(len(q['decls'])for q in nodes.values())
    assert len(set(r[0]for r in tsv('发布论文与Lean')))==24 and len(tsv('发布论文与Lean'))==45
    add('Lean 版本','347 个文件条目与 172 个含依赖的版本键逐一对应。构建日志均存在，全部通过，零警告。')
    add('具名定理','现有源码逐条对齐 926 条公开与 296 条私有定理。连同历史依赖版本检查 1,678 次。全部公理查询均在列明的允许集合中。')
    add('论文','22 条正式陈述和两则说明对应 45 条引用，按发布版声明名检查。')
    notes=tsv('全局564篇')
    assert len(notes)==564 and len({r[4] for r in notes})==564
    assert len(tsv('原索引栏目'))==326 and len(tsv('四十轮'))==40
    assert len(list(GROUP.glob('*.md')))==len(TOPICS)==20
    for g,k,topic,title,p,*tail in notes:
        assert GROUPS[p]==(g,k)
        assert (HOME/grpath(k)).read_text('utf8').count('## '+g+'　[')==1
    assert len(tsv('全部文稿'))==677
    missing=Counter(r[3]for r in tsv('历史链接对照'))
    assert sum(missing.values())==129 and not missing['未定位']
    add('稿件与历史','40 轮报告、326 栏全局索引、564 份独立全局稿逐项定位。129 处旧链接均有类别，十个旧编译产物只列源码线索。')
    cp=load('范围与断点')['checkpoint'];assert cp['paused']and at(GL+'pause_replay.flag').exists()
    t=rows(at(GL+'absolute_center37.tsv'))
    assert len(t)==6466 and list(map(int,t[-1]))==[27865747816448,26280490214786]
    assert cp['absolute_stopped']==27869640130560
    assert cp['fold_count']==59 and cp['fold_layer']==571039795324
    a0,a1=at(GL+'fold_lift_549755813868.bin').read_bytes().split(b'\n',1)
    k,n,c,h=a0.decode().split()
    assert int(k)==549755813868 and 2*int(n)==571039795324 and int(c)==59
    assert len(a1)==8*59 and sha256(a1).hexdigest()==h and len(set(struct.unpack('<59Q',a1)))==59
    tbl=rows(at(GL+'through_V3_38_units.tsv'))
    letter=[dict(zip(tbl[0],map(int,row)))for row in tbl[1:]]
    assert len(letter)==125 and {r['offset']for r in letter}==set(range(125))
    assert all(r['offset']+r['n']==274877906924 and r['D']==r['n']+r['a_n']for r in letter)
    assert max(r['D']for r in letter)==2071605984630
    assert next(r['a_n']for r in letter if r['offset']==33)==1796728077739
    lasts=rows(at(GL+'absolute_ordinary_Q37.tsv'))
    assert len(lasts)==8106 and len(set(map(tuple,lasts)))==8106
    outs=Counter();tot=0
    for row in lasts:
        a0,start,b0,end,before=map(int,row)
        assert a0<b0 and before>0
        assert ((before*2)%(b0-1))*2%b0==end
        if end==0:outs[b0]+=1
        tot+=b0-a0
    assert tot==34786270400208
    assert outs==Counter([8222637803616,9242825947646,19150097643616,19464741184734])
    u=at(GL+'ordinary_Q37.log').read_text('utf8')
    vals=re.findall(r'^a (\d+) (\d+)',u,re.M)
    assert len(vals)==4 and all(int(x)+int(y)==19464741184734 for x,y in vals)
    for x,y in vals:
        txt=(HOME/'06_整层计算和暂停位置.md').read_text('utf8').replace(',','')
        assert x in txt and y in txt
    add('单位表及双向复算','125 个单位起点逐行满足 D=n+a(n)。8,106 段末两步与表中终值一致，按记录核对四条吸收段和四个大起点的等待时间。没有重放整段。')
    add('暂停状态','暂停标记存在。59 个折叠值有各不相同的二进制记录，表头、长度和校验值通过。绝对中心坐标的末条已存记录与停止日志分别列出。')
    from reader import read_hub
    hub=read_hub()
    page=(HOME/'全库检索.html').read_text('utf8')
    assert '@font-face' in page and 'data:font/woff2' in page
    D=json.loads(gzip.decompress(base64.b64decode(page.split('id="payload">')[1].split('</script>')[0])))
    m={r['id']:r for r in D['r']}
    assert len(m)==len(D['r'])==len(index)+len(hub)
    assert set(index)|set(hub)=={r['p']for r in m.values()}
    assert all((m[docid(p)]['n'],m[docid(p)]['h'])==q for p,q in orig.items())
    assert sum(r['c']=='lean'for r in m.values())==121
    assert sum(r['c']=='notes'for r in m.values())==564
    assert sum(r['c']=='card'for r in m.values())==172
    assert len(D['e'])==8 and len(D['v'])==20
    for p in mp:
        r=m[docid(p)]; assert r['ok'] and m[r['card']]['c']=='card'
        assert r['checks']==[[q['line'],q['name'],q['kind'],int(q['private']),q.get('axioms',[])]for q in a['nodes'][mp[p]]['decls']]
    texts=Counter()
    def vtext(p,v):
        r=m[docid(p)]
        assert v==(''if r['a']==-1 else D['b'][r['a']]),p
        texts[ext(p)]+=1
    for p,b in filelist():
        if ext(p) in ('.md','.lean','.tex','.bib','.cff','.py','.c','.h','.txt') or Path(p).name=='LICENSE':
            vtext(p,norm(b))
        elif ext(p)=='.log':
            vtext(p,b.decode('utf-8-sig','replace').replace('\r',''))
    for p,v in hub.items():vtext(p,v)
    assert sum(s.count('> **原索引摘录**')for s in hub.values())==564
    assert texts['.lean']==347 and texts['.md']+texts['.tex']==677+len(hub)
    links=Counter(); bad=[];lines={}
    for r in m.values():
        if 'fmt' not in r or r['fmt']==-1:continue
        for v in re.findall(r'<a href="([^"]*)"',D['b'][r['fmt']]):
            u=unquote(html.unescape(v))
            if u.startswith('#'):
                address=u[1:]
                if address in ('home','mode-lean') or address.startswith('topic-'):
                    links['索引']+=1
                    continue
                key=address.split(':',1)[0].split('@')[0]
                if key not in m:bad.append((r['p'],u));continue
                if ':' in address:
                    target=m[key]
                    if key not in lines:lines[key]=len(D['b'][target['a']].splitlines()) if target['a']>=0 else 0
                    if not 1<=int(address.split(':',1)[1])<=lines[key]:bad.append((r['p'],u))
                    links['行号']+=1
                elif '@' in address:
                    anchor=address.split('@',1)[1];target=m[key]
                    if 'fmt' not in target or 'id="'+anchor+'"' not in D['b'][target['fmt']]:bad.append((r['p'],u))
                    links['标题']+=1
                else:links['文档']+=1
            elif u.startswith(('http://','https://','mailto:')):links['外部']+=1
            else:
                path=(HOME/u.split('#',1)[0]).resolve()
                if not path.exists() and path!=OUT/'交付核对.md':bad.append((r['p'],u))
                links['文件']+=1
    assert not bad,(len(bad),bad[:10])
    add('离线检索',f"{len(m):,} 个条目全部可定位。比对 {sum(texts.values()):,} 个文本条目的内嵌原文，含每份 Lean 源码、Markdown、TeX、程序正文、文本日志和整理分卷。比较时统一换行并识别 UTF-8 BOM。")
    add('阅读页链接',f"核对 {sum(links.values())-links['外部']:,} 个内部链接目标，其中 {links['行号']:,} 个精确到行。外部文献链接保留，未联网检查。")
    save(OUT/'交付核对.md','# 交付范围与核对结果\n\n[总入口](../README.md) · [证据范围](../07_证据范围与复核方法.md) · [核对程序](../工具/validate.py)\n\n本表记录 2026 年 12 月 27 日整理快照的本地核对。研究保持暂停，H1 仍未解决。\n\n| 项目 | 核对结果 |\n|---|---|\n'+'\n'.join(rep)+'\n\n覆盖范围按文件、声明、依赖和已有计算记录统计。相同陈述可能出现在多份稿件或多个版本中。纸笔论证的数学正确性不在自动核对范围内。完整归档包应解压后按相对位置打开。')
    print('PASS',len(m),sum(texts.values()),dict(links))
if __name__=='__main__':main()
