"""One witness for every outcome from S to B, using only consecutive unit inputs."""
from weight_image38 import (witnesses, units, T,S,M,B,d1,d2,d3,table,here,Z,Counter)
from extra_units38 import entry


def best(rows,positive):
    out=[]
    for j in range(125):
        k=max(min((x for x in indices if x>=j),default=1000)
              for y,indices in rows.items() if y>0 or not positive)
        if k<125:out.append((k-j+1,j,k))
    return min(out)


def main():
    a,b,e=witnesses()
    sm=table("fromS38",M,S)
    mb=table("fromM38",B,M)
    s,m=units(S),units(M)
    direct=units(B) if (here/f"ordinary_extra38_{B}.tsv").is_file() else None
    assert set(s)==set(m)=={-17,-15,-5,*range(125)}
    q={y:[] for y in [-d1,-d2,-M,-d3,*sorted(e)]}
    for j in sorted(s):
        x,y=s[j]
        assert x==(entry(j) if j>=0 else -j)
        assert not y or y in a
        w,t=sm[y] if y else (0,-1)
        assert (x,w)==m[j] and (not w or w in b)
        h,r=mb[w] if w else (0,t)
        if direct is not None:assert (x,h)==direct[j]
        if j>=0 and y:q[h or -r].append(j)
    print("independent to B",direct is not None)
    print("S/M misses",sorted(set(a)-{y for j,(x,y) in s.items() if j>=0}),
          sorted(set(b)-{y for j,(x,y) in m.items() if j>=0}))
    assert best(q,True)==(48,23,70) and best(q,False)==(57,14,70)
    assert max(min(I) for I in q.values())==70
    print("optimum inside [0,124]",best(q,True),best(q,False))
    with (here/"unit_blocks38.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("outcome\twitness_offset\tunit_start\tT_value\tall_offsets",file=fp)
        for y,I in q.items():
            v=min(j for j in I if j>=(23 if y>0 else 14))
            assert v<=70
            print(y,v,T-v,entry(v),",".join(map(str,I)),sep="\t",file=fp)
            print(y,v,T-v,entry(v),len(I))
    print("covered",sum(len(I) for I in q.values()),"units survive S")
    hit=mb[2][0]
    assert hit in e and 33 in q[hit]
    exact={j:((-y if y<0 else Z)-(T-j)) for y,I in q.items() for j in I if y<0 or y==hit}
    print("known unit values after S",len(exact))
    with (here/"unit_late38.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("offset\tn\tT_value\tD\ta_n",file=fp)
        for j,r in sorted(exact.items()):
            print(j,T-j,entry(j),T-j+r,r,sep="\t",file=fp)


if __name__=="__main__":
    main()
