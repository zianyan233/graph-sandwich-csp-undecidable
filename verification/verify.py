#!/usr/bin/env python3
"""Exact obstruction compiler and deterministic finite replay; stdlib only."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, permutations
import json


def graph(n, edges):
    rows = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def adj(g, u, v):
    return (g[u] >> v) & 1


def pd(g):
    return len(set(g)) == len(g)


def induced(g, vertices):
    return graph(len(vertices), ((i, j) for i, j in combinations(range(len(vertices)), 2)
                                if adj(g, vertices[i], vertices[j])))


def quotient(g):
    first = {}
    for i, row in enumerate(g):
        first.setdefault(row, i)
    indices = {row: i for i, row in enumerate(first)}
    return induced(g, tuple(first.values())), tuple(indices[r] for r in g)


def emb(pattern, g):
    if len(pattern) > len(g):
        return False
    pairs = tuple((u, v, adj(pattern, u, v)) for u, v in combinations(range(len(pattern)), 2))
    return any(all(adj(g, im[u], im[v]) == bit for u, v, bit in pairs)
               for im in permutations(range(len(g)), len(pattern)))


@lru_cache(maxsize=None)
def labeled(n):
    pairs = tuple(combinations(range(n), 2))
    return tuple(graph(n, (p for k, p in enumerate(pairs) if (code >> k) & 1))
                 for code in range(1 << len(pairs)))


def compiler(forbidden, cap=None):
    """With no cap this is exactly the finite reduction of the proof."""
    retained = set()
    for a in forbidden:
        n = len(a)
        bound = n + n*n if cap is None else min(cap, n+n*n)
        for size in range(n, bound + 1):
            retained.update(h for h in labeled(size) if pd(h) and emb(a, h))
    # Listing only labelled-minimal obstructions is optional and speeds up replay.
    minimal = []
    for h in sorted(retained, key=lambda h: (len(h), h)):
        if not any(len(a) < len(h) and emb(a, h) for a in minimal):
            minimal.append(h)
    return tuple(minimal)


def witness_replay(a, ambient, im):
    # Deliberately use unordered pairs (a smaller bound than the compiler).
    assert pd(ambient)
    universe = set(im)
    for x, y in combinations(im, 2):
        z = next(z for z in range(len(ambient)) if adj(ambient, x, z) != adj(ambient, y, z))
        universe.add(z)
    u = induced(ambient, tuple(sorted(universe)))
    ext, _ = quotient(u)
    assert pd(ext) and emb(a, ext) and emb(ext, ambient)
    assert len(ext) <= len(a) + len(a)**2


def wheel_decoration(base, rim_sizes):
    assert len(base) == len(rim_sizes) and all(n >= 5 for n in rim_sizes)
    edges = {(u, v) for u, v in combinations(range(len(base)), 2) if adj(base, u, v)}
    start = len(base)
    for hub, n in enumerate(rim_sizes):
        rim = list(range(start, start+n))
        edges.update((hub, v) for v in rim)
        edges.update(tuple(sorted((v, rim[(i+1) % n]))) for i, v in enumerate(rim))
        start += n
    return graph(start, sorted(edges))



def guarded_wheel_control():
    """Independent one-type witness exposing the unguarded tiling-to-wheel step."""
    rim_n = 7
    g, o0, c0, d0, o1 = range(5)
    tiles = tuple(range(5, 5+rim_n))
    anchors = tuple(range(5+rim_n, 5+2*rim_n))
    xs = tuple(range(5+2*rim_n, 5+3*rim_n))
    ys = tuple(range(5+3*rim_n, 5+4*rim_n))
    n = 5+4*rim_n
    edges = [(g, c0), (g, d0), (c0, o0), (d0, o0)]
    for j in range(rim_n):
        edges.extend(((tiles[j], tiles[(j+1) % rim_n]), (anchors[j], tiles[j]),
                      (anchors[j], xs[j]), (xs[j], o1), (anchors[j], ys[j]), (ys[j], o1)))
    old = graph(n, sorted(tuple(sorted(p)) for p in edges))
    assert not any(all(adj(old, u, v) for u, v in combinations(triple, 2))
                   for triple in combinations(range(n), 3))
    associated = tuple(tuple(h for h in anchors if adj(old, t, h)) for t in tiles)
    assert associated == tuple((h,) for h in anchors)
    assert all(adj(old, h, x) and adj(old, x, o1) and adj(old, h, y) and adj(old, y, o1)
               for h, x, y in zip(anchors, xs, ys))
    # The sole tileset at each anchor is full. Origin constraint (8) forces all these edges.
    spokes = [(g, t) for t, hs in zip(tiles, associated) if hs]
    assert len(spokes) == rim_n
    joined = graph(n, sorted(tuple(sorted(p)) for p in edges + spokes))
    assert induced(joined, (g,) + tiles) == wheel_decoration(graph(1, ()), (rim_n,))
    bad = sum(adj(old, a, b) for a, b in combinations(tiles, 2))
    assert bad == rim_n
    print(f'guard control: {len(spokes)} forced spokes create W{rim_n}; {bad} same-type rim edges rejected')

def validate():
    all_graphs = tuple(g for n in range(6) for g in labeled(n))
    cases = 0
    for g in all_graphs:
        q, im = quotient(g)
        assert pd(q) and emb(q, g)
        assert all(adj(g, x, y) == adj(q, im[x], im[y])
                   for x in range(len(g)) for y in range(len(g)))
        qq, _ = quotient(q)
        assert qq == q
        # Every subset of a quotient is tested, not just every embedding found by emb().
        for n in range(len(q) + 1):
            for s in combinations(range(len(q)), n):
                witness_replay(induced(q, s), q, s)
                cases += 1
    print(f'quotient: {len(all_graphs)} graphs through order 5; bounded witnesses: {cases}')
    inputs = tuple(a for n in range(4) for a in labeled(n))
    comparisons = 0
    for a in inputs:
        # Full enumeration for order <=2; for higher orders no graph of order
        # >5 can embed in a test input, so truncation does not change the test.
        out = compiler((a,), None if len(a) <= 2 else 5)
        for g in all_graphs:
            q, _ = quotient(g)
            assert any(emb(h, g) for h in out) == emb(a, q), (a, out, g, q)
            comparisons += 1
    print(f'compiler equivalence: {comparisons} input/obstruction pairs')
    i2 = graph(2, ())
    p3 = graph(3, ((0, 1), (1, 2)))
    assert emb(i2, p3) and not emb(i2, quotient(p3)[0])
    # Nonempty blue-red singleton blocks (unspecified cross pairs) can complete
    # to a blow-up even when the source class forbids independent pairs.
    out = compiler((i2,))
    assert not any(emb(h, p3) for h in out)
    neg = graph(3, ((0, 1),))
    assert any(emb(h, neg) for h in out)
    print('controls: compiler accepts P3 and rejects K2 + K1 for F={I2}')
    for g in all_graphs:
        sizes = tuple(7 + 2*i for i in range(len(g)))
        d = wheel_decoration(g, sizes)
        assert induced(d, tuple(range(len(g)))) == g and pd(d)
    print(f'wheel decoration: {len(all_graphs)} base graphs, consecutive odd rims 7..15')
    # Cofinality cannot be omitted: all graphs of order <=2 need not jointly
    # embed, while all their blow-ups strongly map to the complete graph K2.
    k2 = graph(2, ((0, 1),))
    assert not any(emb(k2, h) and emb(i2, h) for n in range(3) for h in labeled(n))
    tested = 0
    for g in all_graphs:
        q, _ = quotient(g)
        if len(q) <= 2:
            assert emb(q, k2)
            tested += 1
    print(f'cofinality control: no joint witness for I2 and K2 at order <=2; {tested} lift cases checked')
    guarded_wheel_control()
    print('PASS')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--compile', metavar='JSON',
                    help='compile JSON list of objects {"n": n, "edges": [[u,v], ...]} (unbounded/exact)')
    args = ap.parse_args()
    if args.compile:
        with open(args.compile, encoding='utf-8') as stream:
            forbidden = [graph(a['n'], a['edges']) for a in json.load(stream)]
        print(json.dumps([{'n': len(h), 'edges': [p for p in combinations(range(len(h)), 2)
                                                  if adj(h, *p)]}
                          for h in compiler(forbidden)]))
    else:
        validate()


if __name__ == '__main__':
    main()
