"""Exact common-input cross moments and the one-trajectory telescoping law."""
import numpy as np
import math

def kids(i, e):
    a = 2*np.arange(i+1)+e
    return np.where(a >= i, a-i, a), np.flatnonzero((a == i) | (a == i+1))

def gram_step(G, i, typ):
    ans = 0
    for e in (0, 1):
        low, both = kids(i, e)
        W = G[low,:].copy()
        W[both,:] += G[low[both]+i,:]
        U = W[:,low].copy()
        U[:,both] += W[:,low[both]+i]
        ans += U
    return ans if typ == object else ans*0.5

def allwords(n, m):
    # rows are binary input words; columns are starting states
    W = np.ones((1, m+2), dtype=np.int64)
    for i in range(m,n,-1):
        new = []
        for e in (0,1):
            low, both = kids(i,e)
            R = W[:,low].copy()
            R[:,both] += W[:,low[both]+i]
            new.append(R)
        W = np.concatenate(new)
    return W

def small():
    con = intg = 0
    for m in range(4, 35):
        G = np.ones((m+2,m+2), dtype=object)
        T, M = {}, {}
        for n in range(m, max(2,m-10)-1, -1):
            if n<m: G = gram_step(G,n+1,object)
            W = allwords(n,m)
            assert np.array_equal(G, W.T@W)
            assert np.array_equal(G, G[::-1,::-1])
            con += G.size
            T[n] = G.diagonal()
            M[n] = G[0,0]+G[n,n]+2*G[0,n]
            for v in range(n):
                for s in range(n+1,m+1):
                    freq = {v:1}
                    rhs = 0
                    for i in range(n+1,s+1):
                        nxt = {}
                        for a,ct in freq.items():
                            for y in (2*a,2*a+1):
                                z = y%i
                                nxt[z] = nxt.get(z,0)+ct
                                if y in (i,i+1):
                                    rhs += ct*(M[i]-T[i][z])
                        freq = nxt
                    rhs += sum(ct*T[s][a] for a,ct in freq.items())
                    assert rhs == G[v,v]
                    intg += 1
    print("common-input product entries exactly checked",con)
    print("ordinary-path telescoping equalities exactly checked",intg)

def long(m):
    G = np.ones((m+2,m+2))
    cs = {}
    stats = []
    for n in range(m,m//4-1,-1):
        if n < m: G = gram_step(G,n+1,float)
        T = G.diagonal()
        cs[n] = (G[n,n]+2*G[n,0])/G[0,0]
        if (n+1)%2 or n+math.ceil(3*math.log2(n))>m: continue
        ex = T/T[0]-1
        v = (n+1)//2
        h = n.bit_length()-5
        pred = np.zeros_like(ex)
        for j in range(1,h+1):
            for B in range(1,1<<j,2):
                F = (n+j)*B-sum(k*(B & (1<<k)) for k in range(j))
                for z in (F,F+1): pred[z>>j] += cs[n+j]/(1<<j)
        other = max(ex[:v].max(),ex[v+1:].max())
        stats.append([n,G.min()/T[0],ex[v],other,ex[v]-other,n*abs(pred-ex).max()])
    ar = np.array(stats)
    print("terminal",m,"odd layers",len(ar),
          "min mixed, min center, max elsewhere, min margin, max n*err",
          *(round(float(u),7) for u in
          (ar[:,1].min(),ar[:,2].min(), ar[:,3].max(),ar[:,4].min(),ar[:,5].max())))

if __name__=="__main__":
    small()
    for m in [128,256,512]: long(m)
