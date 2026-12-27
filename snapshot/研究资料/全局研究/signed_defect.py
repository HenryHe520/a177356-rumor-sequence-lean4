def digit(t):
    z=[[] for _ in range(4)]
    for i in (-1,0,1):
        for j in (-1,0,1):
            v=t*i+(2*t-1)*j
            z[v%4].append(v)
    return z

def defects(maxk):
    layers=[{}, {0:{2}}]
    for k in range(2,maxk+1):
        Q=4**k
        L=Q//4
        out={}
        for r,H in layers[-1].items():
            for x in range(r,Q,L):
                t=x+k-1
                D=digit(t)
                test={(4*z+d)%Q for z in H for a in D for d in a}
                prev=[]
                for i in range(1,k):
                    P=4**i
                    if (a:=layers[i].get((x+k-1-i)%P)):
                        prev.append((P,a))
                def missing_before(z):
                    return any(z%P in a for P,a in prev)
                def fail(y):
                    zs=[((y-d)//4)%L for d in D[y%4]]
                    return all(z in H or missing_before(z) for z in zs)
                if (y:={q for q in test if fail(q)}):
                    out[x]=y
        layers.append(out)
        yield k,out

def initial(k,table):
    out=[]
    # k pairs from x through x+k-1. u=x+k and s=2u.
    for x,H in table.items():
        for u in range(x+k,x+k+4**(k+1),4**k):
            # u + (2u-1)a + 4*remaining == 0 mod 4^(k+1)
            a= (-(2*u-1)*u)%4
            if a==2: continue
            if a==3: a=-1
            if (-(u+(2*u-1)*a)//4) % 4**k in H:
                out.append((2*u)%(2*4**(k+1)))
    return sorted(out)

if __name__=="__main__":
    import sys
    for k,d in defects(int(sys.argv[1])):
        new=initial(k,d)
        print(k,2*k+3,len(d),sum(map(len,d.values())),new,flush=True)
