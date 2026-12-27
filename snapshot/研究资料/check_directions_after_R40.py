"""Small exact checks for the post-R40 strategy note. No dependencies."""


def snapshot(m, states):
    pairs = {(a, m+2-a) for a in states if a < m+2-a and m+2-a in states}
    folded = {min(a, m+2-a) for a in states}
    assert len(states) == len(folded) + len(pairs)
    return pairs, folded


def advance(m, states):
    return {2*x % (m+1) for x in states} - {0}


def small_checks():
    clean = 0
    for t in range(3, 129):
        s = set(range(1, t))
        avoiding = {x for x in s if x > 2}
        for m in range(t, t+256):
            pairs, folded = snapshot(m, s)
            later = advance(m, s)
            _, next_folded = snapshot(m+1, later)
            assert len(later) <= len(s) and len(next_folded) <= len(folded)
            avoiding = {x for x in advance(m, avoiding) if x > 2}
            if not pairs:
                assert not avoiding
                clean += 1
            if pairs and len(s) == len(later):
                for a, b in pairs:
                    x, y = 2*a % (m+1), 2*b % (m+1)
                    assert x != y and x+y == m+3
            s = later
    print('Small cases passed. Snapshots without a distinct complementary pair:', clean)


def example():
    s = set(range(1, 122))
    expected = {320: {2, 136, 186}, 392: {2, 264}, 510: {136, 376},
                1502: {752}, 12230: set()}
    first = {}
    for m in range(122, 12231):
        pairs, folded = snapshot(m, s)
        if not pairs:
            first.setdefault('no_pair', m)
        if len(s) <= 1:
            first.setdefault('at_most_one', m)
        if not s:
            first.setdefault('empty', m)
        if m in expected:
            assert s == expected[m]
            print('m', m, 'states', sorted(s), 'N', len(s), 'F', len(folded), 'C', len(pairs))
        s = advance(m, s)
    assert first == dict(no_pair=392, at_most_one=1502, empty=12230)
    print('First occurrences', first)


if __name__ == '__main__':
    small_checks()
    example()
