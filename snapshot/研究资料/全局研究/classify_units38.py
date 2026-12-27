"""Exact ordinary image from M and absolute D for all 125 recent unit inputs, when known."""
from collections import Counter, defaultdict
from weight_image38 import here, csv, S,T,M,R,B,Z,V1, units, profile, table, folds
from transport_orientations38 import V2,V3
from unit_blocks38 import best
from extra_units38 import entry
from cover_change38 import signatures
import json
import argparse

X=488142059966
Y=505769452158
E=638506816218


def events(limit):
    data=json.loads((here/"image_events38.json").read_text(encoding="ascii"))
    roots=data["roots"]
    assert data["layer"]>=limit>=E
    cuts={M:roots}
    died={}
    for row in data["changes"]:
        m=row["layer"]
        if m>limit:break
        pre,post=row["before"],row["values"]
        assert [2*(2*z%(m-1))%m for z in pre]==post
        assert len(set(post)-{0})<len(set(pre)-{0})
        for j in range(len(pre)):
            if pre[j] and not post[j]:
                assert roots[j] not in died
                died[roots[j]]=m
        cuts[m-2]=pre
        cuts[m]=post
    for key,row in data["anchors"].items():
        m=int(key)
        if m<=limit:
            if m in cuts:assert cuts[m]==row
            cuts[m]=row
    if data["layer"]==limit:cuts[limit]=data["values"]
    assert limit in cuts
    sig=signatures(roots)
    for m in sorted(cuts):
        v=cuts[m]
        for r,z in zip(roots,v):
            assert (z==0)==(died.get(r,limit+1)<=m)
        if not any(row["layer"]==m for row in data["changes"]):
            assert signatures(v)==sig
        sig=signatures(v)
        if (here/f"fromM38_{m}.tsv").exists():
            signed=table("fromM38",m,M)
            assert v==[signed[r][0] for r in roots]
            for r in roots:
                if signed[r][1]:assert signed[r][1]==died[r]
        if m==V1:assert set(v)-{0}==folds("V1",V1)-{V1}
        if m in (V1,V2) or (m==V3 and V3!=Z):
            assert v[roots.index(2)]==2
    return roots,cuts,died


def read_early():
    ans={}
    with (here/"unit_early38.tsv").open(encoding="ascii") as fp:
        for row in csv.DictReader(fp,delimiter="\t"):
            j,n,x,d,a,u,v=map(int,row.values())
            assert n==T-j and x==entry(j) and a==d-n and 2*u%(d-1)==v and v*2==d
            ans[j]=d
    return ans


def unitM():
    early=read_early()
    s,m=units(S),units(M)
    sm=table("fromS38",M,S)
    result={}
    for j in range(125):
        r,y=s[j]
        assert r==entry(j)
        u,z=sm[y] if y else (0,early[j])
        assert m[j]==(r,u)
        result[j]=(u,z)
    return result


def analyze(limit,stem):
    roots,cuts,died=events(limit)
    a,b,h,losses=profile()
    assert roots==sorted(b)
    v=unitM()
    count0=None
    changes={}
    with (here/(stem+"_image.tsv")).open("w",encoding="ascii",newline="\n") as out:
        print("layer\tvalue\tmass_R\tM_roots\tunit_offsets",file=out)
        for m in sorted(cuts):
            if m<B:continue
            g=dict(zip(roots,cuts[m]))
            unit=defaultdict(list)
            src=defaultdict(list)
            for r,z in g.items():
                if z:src[z].append(r)
            for j,(r,d) in v.items():
                if r and g[r]:unit[g[r]].append(j)
            assert set(unit)==set(src)
            if m==B:assert set(src)==set(h)
            for z in sorted(src):
                w=sum(b[x][1] for x in src[z])
                print(m,z,w,",".join(map(str,src[z])),",".join(map(str,unit[z])),sep="\t",file=out)
            if count0!=len(src) or m in (V1,V2,V3):
                mass=sum(b[x][1] for z in src for x in src[z])
                opt=best(unit,True) if unit else None
                print("layer",m,"groups",len(src),"mass",mass,"best",opt)
                changes[m]=opt
                count0=len(src)
    assert changes[B]==(48,23,70) and changes[V1]==(39,23,61) and changes[E]==(11,23,33)
    print("ordinary deaths after M",sorted(set(died.values())))
    g=dict(zip(roots,cuts[limit]))
    for y in sorted(set(g.values())-{0}):
        print("class",y,"roots",src[y],"recent",[i for i in unit[y] if i<=37],"count",len(unit[y]))
    dist=Counter()
    with (here/(stem+"_units.tsv")).open("w",encoding="ascii",newline="\n") as out:
        print("offset\tn\tT_value\tM_value\tlayer\tvalue\tD\ta_n",file=out)
        for j,(r,d) in v.items():
            y=g[r] if r else 0
            end=d or died.get(r,0)
            if y and y==g[2]:
                assert not end and limit<Z
                end=Z
            if r==2:assert end==Z
            if not end:assert y
            n=T-j
            dist[end]+=1
            print(j,n,entry(j),r,limit,y,end or "",end-n if end else "",sep="\t",file=out)
    print("distribution",sorted(dist.items()))
    print("known",125-dist[0])
    if limit==E:
        assert 125-dist[0]==80 and dist[X]==6 and dist[Z]==20
        assert set(died.values())=={395822775832,X}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=E)
    parser.add_argument("--stem",default="through_E38")
    args=parser.parse_args()
    analyze(args.limit,args.stem)
