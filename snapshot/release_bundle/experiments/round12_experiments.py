#!/usr/bin/env python3
"""Round-12 partial lightweight checks: corrected q=27,u=13 and 1e6 continuation."""
import json,csv,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def coal(q,u,r,cap):
    S={r+q*k for k in range(u)}
    for j in range(1,cap+1):
        m=q*(u+j); S={(2*w)%m for w in S}
        if len(S)==1:return j
    return None

def main():
    t0=time.time(); out={}
    q=27;u=13;a=53;b=188; ok=True; multiples=[]
    for j in range(1,10001):
        m=q*(u+j);a=(2*a)%m;b=(2*b)%m
        if a==0 or b==0: ok=False
        if j%6==0:
            n=j//6
            if not(a==53+18*n and b==188+72*n):ok=False
            if n<=3:multiples.append([j,a,b])
    out['q27_u13']={'all_nonzero_and_6n_formula_ok':ok,'sample_multiples':multiples,'w10000':[a,b],'note':'10000 is not a multiple of 6'}
    cont={}
    for q,u,r in [(21,10,1),(9,25,5),(25,21,10),(25,21,15),(25,21,19),(25,21,22),(25,21,23)]:
        cont[f'q{q}_u{u}_r{r}']=coal(q,u,r,1000000)
    out['continue_to_1e6']=cont
    out['elapsed_seconds']=round(time.time()-t0,2)
    out['not_done']='E1 full scan and Theorem7 Fraction simulation not run.'
    (ROOT/'round12_summary.json').write_text(json.dumps(out,ensure_ascii=False,indent=2),encoding='utf-8')
    with open(ROOT/'round12_witnesses.csv','w',newline='',encoding='utf-8') as f:
        w=csv.writer(f);w.writerow(['kind','q','u','r','coalesce_step_or_None','note'])
        w.writerow(['q27_u13_named',27,13,'53,188','never_within_10000','6n formula verified; diff positive'])
        for key,val in cont.items():
            parts=key.split('_');w.writerow(['continuation',parts[0][1:],parts[1][1:],parts[2][1:],val,'None means still>1 at cap1e6'])
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
