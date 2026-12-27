"""Check the two successive moment readings along the same positive orbit."""
import numpy as np
from check_branch_peaks import allwords, gram_step

def exact():
    rows=hits=0
    for i in range(4,48,2):
        for m in range(i,i+10):
            W=allwords(i,m).astype(object)
            A=allwords(i-1,m).astype(object)
            for q in range(1,6):
                t=(W**q).sum(axis=0)
                s=(A**q).sum(axis=0)
                branch=((W[:,0]+W[:,i])**q).sum()
                assert s[0]==t[0]+t[1]
                for v in range(1,i):
                    w=2*v-i*(2*v>i)
                    if 2*v==i:
                        assert s[v]==2*branch
                        assert w==i and t[w]==t[1]
                        hits+=1
                    else:
                        assert s[v]==t[w]+t[w+1]
                    rows+=1
    print('power identities',rows,'positive center transitions',hits)

def gram(m):
    G=np.ones((m+2,m+2))
    gap=10
    centers=[]
    rest=[]
    for i in range(m,16,-1):
        t=G.diagonal().copy()/G[0,0]
        G=gram_step(G,i,float)
        if i%2 or i+3*i.bit_length()>=m:continue
        v=np.arange(1,i)
        w=2*v-i*(2*v>i)
        s=G[v,v]/G[0,0]
        A=s-1-0.5*(t[w]-1)
        b=A[2*v==i][0]
        a=A[2*v!=i].max()
        assert b>a
        gap=min(gap,b-a)
        if i>=m//3:
            centers.append(b)
            rest.append(a)
    print('m rms-square gap, late center min, other max',m,round(gap,7),
          round(min(centers),7),round(max(rest),7))

if __name__=='__main__':
    exact()
    for m in [128,256,512]:
        gram(m)
    print('OK')
