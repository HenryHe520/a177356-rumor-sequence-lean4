"""Compare direct roots, all folds allowed by S, and both maps after S."""
import csv
from collections import defaultdict
from route import here
from transport_orientations38 import T,S37 as S,M,Z,V1
from extra_units38 import B,d1,d2,d3,known,targets
from check_lifted_layer import load_list
import argparse


def table(prefix,m,start):
    tab={}
    with (here/f"{prefix}_{m}.tsv").open(encoding="ascii") as fp:
        for r in csv.DictReader(fp,delimiter="\t"):
            t,x,stop,w=[int(r[k]) for k in ("start","root","layer","signed")]
            assert (t,stop)==(start,m)
            assert 1<=x<=t and abs(w)<=stop
            for z,a,b in [(x,"value","first_zero"),(t+2-x,"reflected_value","reflected_zero")]:
                if z>t:
                    assert r[a]=="None"
                    continue
                y,e=int(r[a]),int(r[b])
                assert (0<y<m and not e and abs(2*y-m-2)==abs(w)) or (
                        not y and t<e<=m and not e%2)
                if z in tab:assert tab[z]==(y,e)
                tab[z]=(y,e)
    return tab


def folds(name,m):
    n,c,a=load_list(here/f"lift38_{name}.bin",T)
    assert 2*n==m and c==len(set(a)) and all(1<=2*x<=(m+2)//2 for x in a)
    return set(x for d in a for x in (2*d,m+2-2*d))


def combined(tab,branch):
    return {x:(branch[y] if y else (0,e)) for x,(y,e) in tab.items()}


def reaching(tab):
    return {y for y,e in tab.values() if y}


def deaths(tab):
    return {e for y,e in tab.values() if not y}


def bound():
    direct=table("unit38",S,T)
    S_to_M=table("fromS38",M,S)
    directM=table("unit38",M,T)
    M_to_B=table("fromM38",B,M)
    assert set(S_to_M)==folds("S",S) and set(M_to_B)==folds("M",M)
    assert set(direct)==set(directM) and combined(direct,S_to_M)==directM
    assert len(direct)==95 and len(S_to_M)==36 and len(M_to_B)==18
    cand=reaching(S_to_M)
    assert cand<=set(M_to_B)
    extra=cand-reaching(directM)
    assert extra=={81308755270,155008732926,272308776218}
    upper=combined(S_to_M,M_to_B)
    actual=combined(directM,M_to_B)
    assert reaching(upper)==reaching(actual)==set(targets.values())
    assert deaths(upper)=={d1,d2,M,d3}==set(known.values())
    assert all(actual[x]==(0,d) for x,d in known.items())
    assert all(actual[x]==(d,0) for x,d in targets.items())
    assert {e for e in deaths(actual) if e>S}==deaths(upper)
    print("starts",len(direct),"S positive lower upper",len(reaching(direct)),len(S_to_M))
    print("M positive lower upper",len(reaching(directM)),len(cand),"extra",sorted(extra))
    print("B exact",B,len(reaching(actual)),"deaths",sorted(deaths(upper)))
    examples={}
    for x,(y,e) in actual.items():
        if y:examples[y]=min(examples.get(y,x),x)
    print("B witnesses",sorted(examples.items()))
    vals={}
    for i in range(38):
        y,e=actual[1<<i]
        if e or y==targets[1<<33]:
            vals[i]=e or Z
    assert len(vals)==22
    with (here/"unit38_first22.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("offset\tn\tT_root\tfirst_zero\ta_n",file=fp)
        for j,e in vals.items():
            print(j,T-j,1<<j,e,e-(T-j),sep="\t",file=fp)
    print("unit offsets known",len(vals),"through B or via (M,2)")
    return actual,upper


if __name__=="__main__":
    bound()
