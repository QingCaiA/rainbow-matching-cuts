"""Independent finite cross-checks. Python 3.10+. No results are imported by Lean."""
from itertools import combinations, product
from functools import cache
import argparse


def evaluate(n, graphs=None):
    edges = list(combinations(range(n), 2))
    bit = {e: 1 << i for i, e in enumerate(edges)}
    vertices = (1 << n) - 1
    inside = [sum(bit[e] for e in edges if all(s >> x & 1 for x in e))
              for s in range(vertices + 1)]
    parts = [(inside[s], inside[vertices ^ s]) for s in
             sorted(range(vertices + 1), key=int.bit_count, reverse=True)]
    # Reduction by one for each edge that closes a cycle.
    def rank_defect(mask):
        labels = list(range(n))
        lost = 0
        while mask:
            b = mask & -mask
            x, y = edges[b.bit_length() - 1]
            mask -= b
            sx, sy = labels[x], labels[y]
            if sx == sy:
                lost += 1
            else:
                labels = [sx if v == sy else v for v in labels]
        return lost

    @cache
    def small(mask):
        return rank_defect(mask)

    def need(mask):
        # Cache only masks that miss at least n-1 potential edges.
        return small(mask) if mask.bit_count() <= (n-1)*(n-2)//2 else rank_defect(mask)

    def pick(mask, avoid, r):
        if r == 0:
            yield 0
        elif mask.bit_count() >= r and n - avoid.bit_count() >= 2*r:
            while mask:
                b = mask & -mask
                mask -= b
                x, y = edges[b.bit_length()-1]
                ends = (1 << x) | (1 << y)
                if not avoid & ends:
                    for rest in pick(mask, avoid | ends, r-1):
                        yield b | rest

    @cache
    def test(mask):
        r = need(mask)
        if r <= 1:
            return True
        return any(not need(mask ^ m) for m in pick(mask, 0, r))

    def analyse(g):
        options = [g & right for left, right in parts if not g & left]
        cost = min(need(m) for m in options)
        cut = cost <= 1 or any(test(m) for m in options if need(m) <= n // 2)
        split = any(not need(g & l) and not need(g & r) for l, r in parts)
        return cost, cut, split

    if graphs is not None:
        return [analyse(sum(bit[tuple(sorted(e))] for e in es)) for es in graphs]
    yes = old = lost = 0
    for g in range(1 << len(edges)):
        d, cut, split = analyse(g)
        old += int(d <= 1)
        yes += int(cut)
        lost += int(cut and not split)
    print(n, 1 << len(edges), old, yes, yes-old, lost)
    assert not lost and (n >= 6 or old == yes)


def book(t):
    return [(0, 1)] + [(x, y) for x in (0, 1) for y in range(2, 2+2*t)] + [
        (2+2*i, 3+2*i) for i in range(t)]


def centre_test():
    # Each tuple is a list of oriented colour pairs in one two-endpoint fibre.
    # A forbidden vertex removes one entry. Exhaust all lists of length six.
    h, palette = 1, range(3)
    choices = list(product(palette, repeat=2))
    best = 0
    for data in product(choices, repeat=6):
        pairs = [(x, y) for x, y in data if x != y]
        if len(pairs) <= best:
            continue
        fragile = sum(any(sum(i != f and j != f for i, j in pairs) <= h
                          for f in palette if f != x and f != y) for x, y in pairs)
        best = max(best, fragile)
    print('fragile witnesses, maximum in 9^6 lists at h=1:', best)
    assert best <= h + 2*h*(h+h*h)


if __name__ == '__main__':
    print('n labelled one-edge matching new matching-without-split')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seven', action='store_true', help='include all labelled seven-vertex graphs')
    for n in range(1, 8 if parser.parse_args().seven else 7):
        evaluate(n)
    for t in range(1, 6):
        result, = evaluate(2+2*t, [book(t)])
        print('K4 copies', t, 'minimum, matching, split', result)
        assert result == (t, True, True)
    tips = [(i, j) for i in (0, 1) for j in range(2, 8)]
    triangles = list(combinations(range(2, 5), 2)) + list(combinations(range(5, 8), 2))
    result, = evaluate(8, [tips + triangles])
    print('two apices joined to two triangles', result)
    assert result == (2, True, False)
    centre_test()
