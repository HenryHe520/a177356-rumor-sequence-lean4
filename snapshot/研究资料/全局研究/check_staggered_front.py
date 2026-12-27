"""Test disjoint intervals from staggered seeds, using integer arithmetic."""
import numpy as np


def all_small():
    checks = 0
    for s in range(10, 41):
        for age in range(1, 12):
            for y in range(2, 5):
                for initial in [y, s+2-y]:
                    for b in range(min(5, age)+1):
                        vals = [initial]
                        x = initial
                        no_jump = True
                        for j in range(1, age+1):
                            t = s + j
                            emax = 1 if j > age-b else 0
                            hi = (x*2 + (1 << max(0, j-age+b))-1)
                            # no changed quotient relative to the zero input up to j
                            no_jump &= hi//t == 2*x//t
                            vals = [(2*z+e) % t for z in vals for e in range(emax+1)]
                            x = 2*x % t
                            if no_jump:
                                assert vals == list(range(x, x + len(vals)))
                            checks += len(vals)
    print('Individual controlled prefixes checked:', checks)


def interval_report(n, y, quota):
    N = 1 << n
    length = 7*n//2
    total = 0
    intervals = 0
    for base in range(N, 2*N, 32768):
        M = np.arange(base, min(base+32768, 2*N), dtype=np.int64)
        members = M.size
        # now holds the value for a fixed age at successive layers.
        t = np.arange(base-2*length, M[-1]+1, dtype=np.int64)
        now = np.full_like(t, y)
        starts = []
        lengths = []
        ok = np.ones(members, dtype=bool)
        for h in range(length+1):
            x = now[-members:]
            size = 1 << min(h, quota)
            starts.extend([x.copy(), M+2-x])
            lengths.extend([size, size])
            for g in range(h+1):
                v = now[-members-h+g: -h+g or None]
                assert len(v) == members
                # age h occurred at M-(h-g), check for the whole control budget
                ok &= (v >= 2+size-int(h == 0)) & (v <= M-(h-g)-size+int(h == 0))
            now = np.concatenate(([0], (2*now[:-1]) % t[1:]))
        left = np.stack(starts)
        order = np.argsort(left, axis=0)
        sorted_left = np.take_along_axis(left, order, axis=0)
        assert np.all((left[:, ok] >= 1) & (left[:, ok] <= M[ok]))
        gaps = sorted_left[1:] - sorted_left[:-1]
        ok &= np.all(gaps >= np.asarray(lengths)[order[:-1]], axis=0)
        intervals += int(ok.sum())
        total += members
    print('n', n, 'y', y, 'max age', length, 'budget', quota,
          'all disjoint and no intermediate wrap', intervals, '/', total)


if __name__ == '__main__':
    all_small()
    for n in [12, 15, 18]:
        for q in [0, n//4]:
            interval_report(n, 2, q)
