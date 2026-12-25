#!/usr/bin/env python3
"""Checks for the paper

    Every graph on 22 vertices has at least six nonpositive eigenvalues

Python 3.8 or later, no other packages, whole numbers and fractions only. Run it with  python3 verify.py . The last line is
CONFIRMED, or the program stops with an error.

k(G) is the number of eigenvalues of the adjacency matrix of a graph G that are zero or negative.

The search for 22 vertices takes many minutes and is done by the C++ programs in the folder programs. This program checks
1. the method on the next smaller problem: it makes the lists of all graphs with k <= 1, 2, 3, and then proves in the same way as in
   the paper that every graph with 16 vertices has k >= 5, and that exactly two graphs with 15 vertices have k = 4;
2. the 28 graphs with 21 vertices and k = 5 in the file graphs.json;
3. the estimates that leave only the smallest degrees 6 to 14 (for 22 vertices) and 5 to 13 (for 21 vertices);
4. the numbers in the proof of the conjecture of Elphick and Wocjan;
5. the example with 51 vertices for the Laplacian eigenvalues.
"""
import json
import os
import time
from fractions import Fraction
from math import factorial

START = time.time()


def check(ok, text):
    if not ok:
        raise SystemExit('ERROR: ' + text)


def say(text):
    print('%5.1f s  %s' % (time.time() - START, text), flush=True)


# ------------------------------------------------------------------ graphs and signs
# A graph is a tuple of whole numbers: bit j of g[i] is 1 if the vertices i and j are adjacent.

BITS = [[j for j in range(16) if b >> j & 1] for b in range(1 << 16)]


def bits(b):
    return BITS[b] if b < 65536 else BITS[b & 65535] + [16 + j for j in bits(b >> 16)]


def with_vertex(g, b):
    """The graph with one more vertex, which has the set b of neighbors."""
    n = len(g)
    return tuple(g[i] | (b >> i & 1) << n for i in range(n)) + (b,)


def signs_of_matrix(rows):
    """(positive, zero, negative) eigenvalues of a symmetric matrix of whole numbers, given as a list of {column: entry}.
    The characteristic polynomial is computed by the method of Faddeev and LeVerrier. All its roots are real, so by Descartes'
    rule the number of positive roots is the number of sign changes of the coefficients."""
    n = len(rows)
    c = [1]
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        T = []
        for r in rows:
            row = [0] * n
            for j, a in r.items():
                row = [x + a * y for x, y in zip(row, M[j])]
            T.append(row)
        c.append(-sum(T[i][i] for i in range(n)) // k)
        for i in range(n):
            T[i][i] += c[k]
        M = T
    rank = max(i for i in range(n + 1) if c[i])
    s = [x > 0 for x in c[:rank + 1] if x]
    positive = sum(a != b for a, b in zip(s, s[1:]))
    return positive, n - rank, rank - positive


def signs(g):
    n = len(g)
    nb = [bits(r) for r in g]
    c = [1]
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    zero = [0] * n
    for k in range(1, n + 1):
        T = [[sum(x) for x in zip(*[M[j] for j in r])] if r else zero[:] for r in nb]
        c.append(-sum(T[i][i] for i in range(n)) // k)
        for i in range(n):
            T[i][i] += c[k]
        M = T
    rank = max(i for i in range(n + 1) if c[i])
    s = [x > 0 for x in c[:rank + 1] if x]
    positive = sum(a != b for a, b in zip(s, s[1:]))
    return positive, n - rank, rank - positive


def k(g):
    p, z, q = signs(g)
    return z + q


def adjugate(g):
    """(determinant, determinant times inverse) of the adjacency matrix; elimination without fractions."""
    n = len(g)
    a = [[g[i] >> j & 1 for j in range(n)] + [int(i == j) for j in range(n)] for i in range(n)]
    before, sign = 1, 1
    for c in range(n):
        p = next((i for i in range(c, n) if a[i][c]), None)
        if p is None:
            return 0, None
        if p != c:
            a[p], a[c] = a[c], a[p]
            sign = -sign
        u, pivot = a[c], a[c][c]
        for i in range(n):
            if i != c:
                f = a[i][c]
                a[i] = [(pivot * x - f * y) // before for x, y in zip(a[i], u)]
        before = pivot
    return sign * before, [[sign * x for x in r[n:]] for r in a]


def canonical(g):
    """(canonical form, number of automorphisms). Colors are refined by the colors of the neighbors; then the vertices of a
    color class are singled out one after the other. The number of times the smallest matrix occurs is the size of the group."""
    n = len(g)
    nb = [bits(r) for r in g]
    best = [None, 0]

    def go(col, classes):
        while classes < n:
            key = [(col[i], sorted([col[j] for j in nb[i]])) for i in range(n)]
            order = sorted(range(n), key=lambda i: key[i])
            new, c = [0] * n, 0
            for a, b in zip(order, order[1:]):
                c += key[a] != key[b]
                new[b] = c
            col = new
            if c + 1 == classes:
                break
            classes = c + 1
        if classes == n:
            m = [0] * n
            for i in range(n):
                m[col[i]] = sum(1 << col[j] for j in nb[i])
            m = tuple(m)
            if best[0] is None or m < best[0]:
                best[:] = [m, 0]
            best[1] += m == best[0]
            return
        size = [col.count(c) for c in range(classes)]
        cell = min((c for c in range(classes) if size[c] > 1), key=lambda c: (size[c], c))
        for v in range(n):
            if col[v] == cell:
                go([c + (c > cell or (c == cell and i != v)) for i, c in enumerate(col)], classes + 1)

    go([0] * n, 1)
    return best[0], best[1]


def from_graph6(s):
    n = ord(s[0]) - 63
    stream = [(ord(c) - 63) >> (5 - i) & 1 for c in s[1:] for i in range(6)]
    g, pos = [0] * n, 0
    for j in range(1, n):
        for i in range(j):
            if stream[pos]:
                g[i] |= 1 << j
                g[j] |= 1 << i
            pos += 1
    return tuple(g)


def degrees(g):
    return [bin(r).count('1') for r in g]


def outside(g, v):
    """The subgraph on the vertices that are different from v and not adjacent to v."""
    keep = [i for i in range(len(g)) if i != v and not g[v] >> i & 1]
    return tuple(sum((g[i] >> j & 1) << a for a, j in enumerate(keep)) for i in keep)


# ------------------------------------------------------------------ 1. the lists, and the search on the next smaller problem

def make_lists(K):
    """All graphs with k <= K up to isomorphism, order by order: {order: {graph: number of automorphisms}}.
    Labeled graphs are counted twice to see that no graph is missing."""
    lists, n = {1: {(0,): 1}}, 1
    while lists[n]:
        new, ways = {}, 0
        for g, aut in lists[n].items():
            deg = degrees(g)
            count = 0
            for b in range(1 << n):
                h = with_vertex(g, b)
                if k(h) > K:
                    continue
                count += 1
                if all(deg[i] + (b >> i & 1) >= len(bits(b)) for i in range(n)):   # the new vertex has the smallest degree
                    form, a = canonical(h)
                    new[form] = a
            ways += factorial(n) // aut * count
        n += 1
        check(sum(factorial(n) // a for a in new.values()) == ways, 'the two counts of labeled graphs differ')
        lists[n] = new
    return lists


def sums(values):
    """The sums of all subsets of a list of numbers: entry c is the sum over the binary digits of c."""
    result = [0]
    for v in values:
        result += [x + v for x in result]
    return result


def positive_schur(S, sets):
    """S is nonsingular. The sets b such that the Schur complement -b' A b / D of S in S + b is positive."""
    D, A = adjugate(S)
    n = len(S)
    if D > 0:
        A = [[-x for x in row] for row in A]
    if len(sets) > 1 << (n - 3):            # many sets: a table of b' A b for all b
        table = [0]
        for i in range(n):
            table += [x + y + A[i][i] for x, y in zip(table, sums([2 * a for a in A[i][:i]]))]
        return [b for b in sets if table[b] > 0]
    return [b for b in sets for m in (bits(b),) if sum([A[i][j] for i in m for j in m]) > 0]


def search(H, N, K):
    """All graphs with N vertices and k <= K with a vertex v of smallest degree d = N-1-h whose non-neighbors span H.
    The rules are those of Section 4 of the paper."""
    h = len(H)
    d = N - 1 - h
    found, nodes = [], [0]

    def go(S, candidates, r, key, regular):
        # r vertices are missing; key: vertices of the first S with k(S) = K, or 0; regular: S nonsingular and k(S) = K
        nodes[0] += 1
        if r == 0:
            check(k(S) <= K, 'a graph with too many nonpositive eigenvalues')
            found.append(S)
            return
        n = len(S)
        need = [0 if x == h else d - len(bits(S[x])) for x in range(n)]
        if max(need) > r:
            return
        must = sum(1 << x for x in range(n) if need[x] == r)
        live = [b for b in candidates if b & must == must and len(bits(b)) + r - 1 >= d]
        if not regular:
            p, z, q = signs(S)
            regular = z == 0 and q == K
            if not key and z + q == K:
                key = (1 << n) - 1
            if not regular and z + q == K:
                live = [b for b in live if k(with_vertex(S, b)) <= K]
        if regular:
            live = positive_schur(S, live)
        if key and len({b & key for b in live}) < r:
            return
        pick, size = None, None
        for x in range(n):
            if need[x] > 0:
                offer = [b for b in live if b >> x & 1]
                offer = len({b & key for b in offer}) if key else len(offer)
                if offer < (need[x] if key else 1):
                    return
                if pick is None or offer < size:
                    pick, size = x, offer
        for b in list(live):
            if pick is None or b >> pick & 1:
                go(with_vertex(S, b), [e for c in live for e in (c, c | 1 << n)], r - 1, key, regular)
                live.remove(b)

    go(with_vertex(H, 0), [c | 1 << h for c in range(1 << h)], d, 0, False)
    return found, nodes[0]


def part1(two):
    orders = {}
    for K in (1, 2, 3):
        lists = make_lists(K)
        orders[K] = max(n for n in lists if lists[n])
        say('k <= %d: %s graphs with 1, 2, ... vertices' % (K, ', '.join(str(len(lists[n])) for n in sorted(lists))))
    check(orders == {1: 2, 2: 5, 3: 9}, 'largest orders')
    # the smallest degree d of a graph with 16 or 15 vertices and k = 4 satisfies d >= N-10 and d <= 9 (see part 3)
    for N in (16, 15):
        times, nodes, graphs = {}, 0, 0
        for h in range(N - 10, 10):
            for H in lists[h]:
                found, m = search(H, N, 4)
                nodes += m
                graphs += 1
                for g in found:
                    form = canonical(g)[0]
                    times[form] = times.get(form, 0) + (k(H) == 3)
        say('%d vertices, k <= 4: %d graphs H, %d nodes, found %d graphs' % (N, graphs, nodes, len(times)))
        if N == 16:
            check(not times, 'a graph with 16 vertices and k = 4')
        else:
            check(set(times) == two, 'graphs with 15 vertices and k = 4')
            for g, t in times.items():   # every graph is found as often as it has to be found
                deg, total = degrees(g), 0
                for v in range(15):
                    H = outside(g, v)
                    if deg[v] == min(deg) and k(H) == 3:
                        total += canonical(H)[1]
                check(total == t * canonical(g)[1], 'number of times')


# ------------------------------------------------------------------ 2. the graphs with 21 vertices

def from_edges(n, edges):
    g = [0] * n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def w_graph(m, blocks):
    """Pairs of an m-set, adjacent if disjoint; the points, adjacent if in the same block; a point is adjacent to its pairs."""
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
    block = [b for b, size in enumerate(blocks) for _ in range(size)]
    edges = [(i, j) for i, j in pairs if block[i] == block[j]]
    edges += [(i, m + a) for a, p in enumerate(pairs) for i in p]
    edges += [(m + a, m + b) for a, p in enumerate(pairs) for b, q in enumerate(pairs) if a < b and not set(p) & set(q)]
    return from_edges(m + len(pairs), edges)


def clebsch_and_k5(g):
    """Do the vertices of degree 12 span K_5 and the others the strongly regular graph with 16 vertices of degree 5, and does
    every vertex of degree 12 have 8 neighbors in it, which span four disjoint edges?"""
    top = sum(1 << i for i in range(21) if len(bits(g[i])) == 12)
    rest = (1 << 21) - 1 - top
    ok = len(bits(top)) == 5
    for i in bits(top):
        near = g[i] & rest
        ok = ok and len(bits(near)) == 8 and all(len(bits(g[j] & near)) == 1 for j in bits(near)) and g[i] | rest | 1 << i == (1 << 21) - 1
    for i in bits(rest):
        ok = ok and len(bits(g[i] & rest)) == 5
        ok = ok and all(len(bits(g[i] & g[j] & rest)) == (0 if g[i] >> j & 1 else 2) for j in bits(rest) if j != i)
    return ok


def part2(data):
    graphs = [from_graph6(e['graph6']) for e in data]
    number = {}
    for i, (e, g) in enumerate(zip(data, graphs), 1):
        check(len(g) == 21 and signs(g) == (16, 0, 5), 'signs of a graph with 21 vertices')
        form, aut = canonical(g)
        check(aut == e['automorphisms'] and sorted(degrees(g)) == e['degrees'], 'data of a graph with 21 vertices')
        number[form] = i
    check(len(number) == len(data) == 28, 'there are not 28 different graphs in the file')
    known = [number.get(canonical(w_graph(6, blocks))[0]) for blocks in ((6,), (5, 1), (4, 2), (3, 3))]
    check(known == [28, 2, 12, 23], 'the graphs similar to W(6)')
    check([i for i, g in enumerate(graphs, 1) if clebsch_and_k5(g)] == [7, 18], 'the graphs with K_5')
    determinants = {i: adjugate(g)[0] for i, g in enumerate(graphs, 1)}
    check(all(D == (-20 if i in (2, 7, 12, 18, 23, 28) else -4) for i, D in determinants.items()), 'determinants')
    least = [min(e['degrees']) for e in data]
    edges = [sum(e['degrees']) // 2 for e in data]
    check(min(least) == 5 and max(least) == 8 and min(edges) == 80 and max(edges) == 94, 'degrees')
    say('28 different graphs with 21 vertices, 16 positive and 5 negative eigenvalues, 80 to 94 edges')
    for m in range(5, 9):
        check(signs(w_graph(m, (m,))) == (m * (m - 1) // 2 + 1, 0, m - 1), 'W(%d)' % m)
    say('the graphs W(5), ..., W(8) have 4, ..., 7 negative eigenvalues and no eigenvalue 0')


# ------------------------------------------------------------------ 3. the largest eigenvalue

def excluded(n, q, low, high, P):
    """No nonsingular graph with n vertices and q negative eigenvalues has its largest eigenvalue in the interval [low, high].
    P is an upper bound for the sum of the other positive eigenvalues. See Section 3 of the paper."""
    c = Fraction(q, n - q - 1)
    low, high, P = Fraction(low), Fraction(high), Fraction(P)
    check(2 * low >= n, 'low >= n/2')
    check((low + P) ** 2 + c * P * P > q * low * (n - low), 'bound for P')
    check(2 * q * low > q * n + 2 * c * P, 'the sum of the positive eigenvalues falls')
    return high * (P / (n - q - 1)) ** (n - q - 1) * ((low + P) / q) ** q < 1


def part3():
    check(excluded(22, 5, 15, 21, '7.53'), '22 vertices')
    check(excluded(21, 5, 14, '14.5', '7.69') and excluded(21, 5, '14.5', 20, '6.85'), '21 vertices')
    check(excluded(16, 4, 10, 15, '5.18') and excluded(15, 4, 10, 14, '3.93'), '16 and 15 vertices')
    say('smallest degree at most 14 (22 vertices), 13 (21 vertices), 9 (16 and 15 vertices)')


# ------------------------------------------------------------------ 4. the conjecture of Elphick and Wocjan

def part4(data):
    first = {}
    for n in range(1, 100000):
        first.setdefault(8 * (n - 1) // (n + 8), n)
    check(first == {0: 1, 1: 3, 2: 4, 3: 7, 4: 10, 5: 16, 6: 28, 7: 64}, 'values of the floor function')
    npo = {1: 1, 2: 3, 3: 6, 4: 10, 5: 16, 6: 22, 7: 63}      # the last number is the upper bound proved in this paper
    check(all(npo[j] <= first[j] for j in npo), 'the conjecture')
    # n = 63: a vertex v with 21 non-neighbors; the graph on them has at most 21*20 - (21*18 - 41*2) as sum of its degrees
    check(21 * 20 - (21 * 18 - 41 * 2) < min(sum(e['degrees']) for e in data), 'n = 63')
    # n = 64, without the list: at most 21*20 - (21*19 - 42), but all degrees are at least 5
    check(21 * 20 - (21 * 19 - 42) < 21 * 5, 'n = 64')
    say('8(n-1)/(n+8) reaches 1, ..., 7 at n = 3, 4, 7, 10, 16, 28, 64')


# ------------------------------------------------------------------ 5. Laplacian eigenvalues

def part5():
    g = w_graph(6, (6,))
    edges = [(i, j) for i in range(21) for j in bits(g[i]) if i < j]
    n = 21
    for i in range(21):
        for _ in range(10 - len(bits(g[i]))):
            edges.append((i, n))
            n += 1
    deg = [0] * n
    for i, j in edges:
        deg[i] += 1
        deg[j] += 1
    check(n == 51 and sorted(deg, reverse=True)[:21] == [10] * 21, 'degrees of the example')
    rows = [{i: deg[i] - 10} for i in range(n)]             # Laplacian matrix minus 10 times the identity
    for i, j in edges:
        rows[i][j] = rows[j][i] = -1
    p, z, q = signs_of_matrix(rows)
    check(p + z == 5, 'Laplacian eigenvalues of the example')
    say('a graph with 51 vertices, 21 of them of degree 10, has only 5 Laplacian eigenvalues >= 10')


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'graphs.json'), encoding='utf-8') as f:
        data = json.load(f)
    part3()
    part1({canonical(from_graph6(e['graph6']))[0] for e in data['order15']})
    part2(data['order21'])
    part4(data['order21'])
    part5()
    print('CONFIRMED')


main()
