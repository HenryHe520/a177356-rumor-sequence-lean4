"""Integer checks of the complementary carry constructions. Only finite paths."""
from check_balanced_control import event


def replay(t, xs, c, es, cap, expected):
    # First path is the actual input. The second uses the reflected carry.
    W = [t+2-x-c for x in xs]
    s = t
    for e in es:
        assert e in (-1,0,1,3,4)
        s += 1
        c = 2*c-e
        assert 0 <= c <= 3
        a = 3-c
        xs = [(2*x+e)%s for x in xs]
        W = [a+(2*w-a)%s for w in W]
        assert all(w+c+x == s+2 for w,x in zip(W,xs))
    assert c == cap
    assert W == expected, (s, W, expected)
    return xs


def even_image():
    total = 0
    for t in range(8,513):
        u = (t//2+1)*2
        for second in ([None] if u == t+1 else [0,1]):
            es = [-1] if second is None else [-1,second]
            c = 1 if second is None else 2-second
            xs = [(2*x-1)%(t+1) for x in range(t)]
            if second is not None:
                xs = [(2*x+second)%u for x in xs]
            assert {u+2-c-x for x in xs} == set(range(2,u+1,2))
            total += 1
    print("first even-layer images",total)


def segments():
    count1 = count2 = n_exit = n_top = 0
    example1 = example2 = None
    for s in range(32,6101,2):
        z = event(s,s+4000)
        if z is None or z[0] != 'U':
            continue
        n = z[1]
        # At s-1, c=3, W=0 and W=1. Release W=0 to s, then take U at n.
        points = [s-2,s-3]
        ending = [4,1]+[3]*(n-s-3)+[4,4]
        assert len(ending) == n-s+1
        assert replay(s-1,points,3,ending,0,[n+2,n+2]) == [0,0]
        n_exit += len(ending)
        count1 += 1
        if example1 is None:
            example1 = (s,n)
        second = event(n,n+4000)
        if second is None or second[0] != 'V':
            continue
        j = second[1]
        middle = [4,1]+[3]*(n-s-4)+[4,3,0,1]+[3]*(j-n-1)
        assert len(middle) == j-s+1
        assert replay(s-1,points,3,middle,3,[0,0]) == [j-1,j-1]
        n_top += len(middle)
        count2 += 1
        if example2 is None:
            example2 = (s,n,j)
    print("finish at U",count1,"steps",n_exit,"example",example1)
    print("U followed by V to upper endpoint",count2,"steps",n_top,"example",example2)


def whole():
    for t in (8,11,17,32,48,64,128):
        m = (t//2+1)*2
        active = set(range(2,m+1,2))
        i = m
        while any(active) and i < 50000:
            i += 1
            active = {2*w%i for w in active}
        assert active == {0}
        i = max(i,t+3)
        prefix = [-1,0,1]+[3]*(i-t-3)
        xs = replay(t,list(range(t)),0,prefix,3,[0]*t)
        k = i.bit_length()+1
        q = 2**k-k+1
        es = [3]*(q-i-1)+[4,4]+[0]*(2**k-q-1)
        assert replay(i,xs,3,es,0,[2**k+2]*t) == [0]*t
        acc = 0
        for e in prefix+es:
            acc = 2*acc+e
        assert acc == 0
        print("whole",t,"even",m,"upper",i,"zero",2**k)


if __name__ == '__main__':
    even_image()
    segments()
    whole()
