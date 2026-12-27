"""Check low signed digits, exceptional witnesses and unrestricted delayed hits."""
from itertools import product


def low(words):
    total = 0
    for b in range(2, words+1):
        B = 1 << b
        for sig in product((-1,0,1), repeat=b):
            X = sum(x << i for i,x in enumerate(sig))
            W = sum((i*x) << i for i,x in enumerate(sig))
            r = (X+B//2) % B-B//2
            if abs(r) >= B//4:
                continue
            total += 1
            simple = not (min(sig)<0<max(sig))
            p = 0
            if r:
                l = abs(r).bit_length()
                v = (X-sum(sig[i] << i for i in range(l))) >> l
                if abs(v) == 1 and not simple:
                    i = max(j for j in range(l,b) if sig[j])
                    p = (v << (i+1)) % B
            assert abs((W-p+B//2)%B-B//2) <= 4*b*abs(r)
            if 0 <= X < B//4:
                if X == 0:
                    assert W == 0
                    continue
                v = (X-sum(sig[i] << i for i in range(l))) >> l
                assert v in (0,1)
                p0 = (1 << (max(j for j in range(l,b) if sig[j])+1)) if v else 0
                assert abs(W-p0) <= 4*l*X
    return total


def reach(k,stop):
    M = 1 << k
    vals = {1}
    peak = 1
    for i in range(1,stop+1):
        n = M+i-1
        new = set()
        for x in vals:
            y = 2*x
            if y == n:
                return i, peak
            new.add(abs(n-y))
            if y < n:
                new.add(y)
        vals = new
        peak = max(peak,len(vals))
    return None, peak

def witness(k):
    u = (k+1).bit_length()-2
    M = 1 << k
    value = 1
    flips = 0
    for i in range(1,k+1):
        n = M+i-1
        s = 0 if i < k-u else 1 if i == k-u else -1
        old = value
        value = 2*old - n*s
        flips += value*old < 0
        assert abs(value)<n and (value==0)==(i==k)
    assert value==0 and flips==1


if __name__=="__main__":
    print("checked low prefixes", low(11), flush=True)
    for j in range(3,15):
        witness((1<<j)-1)
    print("one-flip paths through k=16383", flush=True)
    for k in [*range(8,49), 51, 55, 62, 63, 64, 71, 85, 96, 127, 128]:
        h = 2*k-(16*k-1).bit_length()
        first, peak = reach(k,h)
        assert first == (k if (k & (k+1)) == 0 else None)
        print("k h first peak", k,h,first,peak, flush=True)
