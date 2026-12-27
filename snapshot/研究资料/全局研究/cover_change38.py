"""Reproduce the switch from incomplete to complete ordinary coverage."""
import json
from weight_image38 import units, profile, M,B,table,here,d3


def signatures(row):
    return [row.index(v) if v else -1 for v in row]


def recovery():
    a,b,e,ls=profile()
    roots=sorted(b)
    data=json.loads((here/"image_events38.json").read_text(encoding="ascii"))
    assert data["roots"]==roots and data["layer"]>=B
    m=units(M)
    def cover(row,lo,hi):
        return set(row)-{0}=={row[roots.index(x)] for j,(r,x) in m.items() if x and lo<=j<=hi}-{0}
    def test(row):
        return [cover(row,*z) for z in [(0,124),(0,70),(14,70),(23,70)]]
    assert not any(test(roots))
    sig=signatures(roots)
    steps=[z for z in data["changes"] if z["layer"]<=B]
    assert [z["layer"] for z in steps]==[374310915336,391127713206,d3]
    for i,z in enumerate(steps):
        r=z["before"]
        val=z["values"]
        k=z["layer"]
        assert signatures(r)==sig
        assert val==[2*(2*x%(k-1))%k for x in r]
        sig=signatures(val)
        assert test(val)==[[False]*4,[True]*3+[False],[True]*4][i]
        print(k,"positive",len(set(val)-{0}),"covered",test(val))
        for t in sorted(set(val)):
            source=[x for x,v in zip(roots,val) if v==t]
            if len({y for y,v in zip(r,val) if v==t})>1 or not t:
                print("target",t,"roots",source)
    direct=table("fromM38",B,M)
    atB=data["anchors"][str(B)]
    assert atB==[direct[r][0] for r in roots] and signatures(atB)==sig
    print("B compared",len(atB))
    with (here/"cover_change38.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("M_value\tbefore1\tafter1\tbefore2\tafter2\tbefore3\tafter3\tB_value",file=fp)
        for i,x in enumerate(roots):
            print(x,*(w[key][i] for w in steps for key in ("before","values")),atB[i],sep="\t",file=fp)


if __name__=="__main__":
    recovery()
