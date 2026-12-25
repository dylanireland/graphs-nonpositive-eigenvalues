#!/usr/bin/env python3
"""Second check for the paper

    Every graph on 22 vertices has at least six nonpositive eigenvalues

It shares no code with verify.py. Python 3.8 or later, no other packages, whole numbers and fractions only. Run it with
python3 second_check.py . The last line is CONFIRMED, or the program stops with an error.

A. All 32768 graphs on 6 labeled vertices have at least 3 nonpositive eigenvalues, so NPO(3) <= 6.
B. One of the nine cases of the main theorem, completely: a graph with 22 vertices and 5 nonpositive eigenvalues whose smallest
   degree is 6. The non-neighbors of a vertex v of degree 6 span one of two graphs H with 15 vertices. The program tries all
   ways to add v and its 6 neighbors, and finds nothing. With 21 vertices and smallest degree 5 it finds graphs, and they
   are exactly those graphs of the file graphs.json that have smallest degree 5.
C. None of the 28 graphs with 21 vertices in graphs.json can get one more vertex without a sixth nonpositive eigenvalue. All
   sets of neighbors of the new vertex are tried, 2097152 for each graph.
"""
import json
import operator
import os
import sys
import time
from fractions import Fraction

clock = time.time()


def stop(message):
    sys.exit('ERROR: ' + message)


def note(message):
    print('%5.1f s  %s' % (time.time() - clock, message), flush=True)


def read_graph(code):
    """graph6 code to a list of neighbor sets."""
    n = ord(code[0]) - 63
    word = ''.join(format(ord(c) - 63, '06b') for c in code[1:])
    neighbors = [set() for _ in range(n)]
    place = iter(word)
    for j in range(1, n):
        for i in range(j):
            if next(place) == '1':
                neighbors[i].add(j)
                neighbors[j].add(i)
    return neighbors


def inertia(M):
    """Numbers of positive, zero and negative eigenvalues of a symmetric matrix, by symmetric elimination (Sylvester's law)."""
    M = [[Fraction(x) for x in row] for row in M]
    plus = minus = 0
    while M:
        n = len(M)
        i = next((i for i in range(n) if M[i][i]), None)
        if i is not None:
            p, row = M[i][i], M[i]
            plus, minus = plus + (p > 0), minus + (p < 0)
            rest = [a for a in range(n) if a != i]
            M = [[M[a][b] - row[a] * row[b] / p for b in rest] for a in rest]
            continue
        pair = next(((a, b) for a in range(n) for b in range(a) if M[a][b]), None)
        if pair is None:
            return plus, n, minus
        a, b = pair                      # the block (0 p; p 0) has one positive and one negative eigenvalue
        p, u, v = M[a][b], M[a], M[b]
        plus, minus = plus + 1, minus + 1
        rest = [c for c in range(n) if c not in pair]
        M = [[M[c][e] - (u[c] * v[e] + v[c] * u[e]) / p for e in rest] for c in rest]
    return plus, 0, minus


def matrix(neighbors):
    n = len(neighbors)
    return [[int(j in neighbors[i]) for j in range(n)] for i in range(n)]


def inverse(M):
    """(determinant D, D times the inverse) as whole numbers; Gauss-Jordan elimination with fractions."""
    n = len(M)
    A = [[Fraction(x) for x in M[i]] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = Fraction(1)
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c])
        if p != c:
            A[p], A[c] = A[c], A[p]
            D = -D
        D *= A[c][c]
        top = [x / A[c][c] for x in A[c]]
        A = [top if i == c else [x - A[i][c] * y for x, y in zip(A[i], top)] if A[i][c] else A[i] for i in range(n)]
    result = [[D * x for x in row[n:]] for row in A]
    if any(x.denominator != 1 for row in result for x in row):
        stop('adjugate')
    return int(D), [[int(x) for x in row] for row in result]


def labels(neighbors):
    """For every vertex a number that does not depend on the names of the vertices."""
    n = len(neighbors)
    lab = [len(s) for s in neighbors]
    for _ in range(4):
        lab = [hash((lab[i], tuple(sorted(lab[j] for j in neighbors[i])))) for i in range(n)]
    return lab


def maps(G, H, first_only):
    """Bijections from the vertices of G to those of H that keep adjacency."""
    a, b, n, result = labels(G), labels(H), len(G), []
    if sorted(a) != sorted(b):
        return result

    def extend(image):
        i = len(image)
        if i == n:
            result.append(image)
            return first_only
        for y in range(n):
            if a[i] == b[y] and y not in image and all((j in G[i]) == (image[j] in H[y]) for j in range(i)):
                if extend(image + [y]):
                    return True
        return False

    extend([])
    return result


# ------------------------------------------------------------------ A

def part_a():
    pairs = [(i, j) for i in range(6) for j in range(i)]
    for code in range(1 << 15):
        M = [[0] * 6 for _ in range(6)]
        for bit, (i, j) in enumerate(pairs):
            if code >> bit & 1:
                M[i][j] = M[j][i] = 1
        if inertia(M)[0] > 3:
            stop('a graph with 6 vertices and 4 positive eigenvalues')
    note('all graphs with 6 vertices have at least 3 nonpositive eigenvalues')


# ------------------------------------------------------------------ B

def linear(values):
    """The sums of all subsets: entry c is the sum of values[i] over the binary digits i of c."""
    sums = [0]
    for v in values:
        sums += [x + v for x in sums]
    return sums


def complete(H, degree, base, first, candidates, found, count):
    """Adds the other neighbors of v. base = H + v + w1 with determinant minors[0]; Q is its adjugate."""
    Q, D0 = base
    order = len(H) + 2
    v = len(H)

    def step(adj, minors, cands, left):
        count[0] += 1
        if left == 0:
            found.append(adj)
            return
        n = len(adj)
        need = [degree - len(adj[x]) if x != v else 0 for x in range(n)]
        if max(need) > left:
            return
        forced = [x for x in range(n) if need[x] == left]
        cands = [c for c in cands if len(c[0]) + left - 1 >= degree and all(x in c[0] for x in forced)]
        if len({c[1] for c in cands}) < left:
            return
        options = []
        for x in range(n):
            if need[x] > 0:
                offer = len({c[1] for c in cands if x in c[0]})
                if offer < need[x]:
                    return
                options.append((offer, x))
        target = min(options)[1] if options else None
        while cands:
            pos = next((i for i, c in enumerate(cands) if target is None or target in c[0]), None)
            if pos is None:
                return
            nb, kind, t, w = cands.pop(pos)
            row = [sum(Q[i][j] for i in nb if i < order) for j in range(order)]
            now = minors + [t]
            following = []
            for nb2, kind2, t2, w2 in cands:
                if kind2 == kind:
                    continue
                s0 = sum(row[j] for j in nb2 if j < order)
                for joined in (0, 1):
                    e = D0 * joined - s0       # minors bordered by the two vertices, by Sylvester's identity
                    for s in range(len(w)):
                        e = (now[s + 1] * e - w[s] * w2[s]) // now[s]
                    t3 = (t * t2 - e * e) // minors[-1]
                    if t3 and (t3 > 0) == (t > 0):
                        following.append((nb2 | {n} if joined else nb2, kind2, t3, w2 + [e]))
            grown = [s | {n} if x in nb else s for x, s in enumerate(adj)] + [nb]
            step(grown, now, following, left - 1)

    adj = [set(s) for s in H] + [set()]
    for x in first:
        adj[x].add(v + 1)
    adj[v].add(v + 1)
    adj.append(set(first) | {v})
    step(adj, [D0], candidates, degree - 1)


def part_b(data):
    results = {6: [], 5: []}               # smallest degree 6: 22 vertices, smallest degree 5: 21 vertices
    count = {6: [0], 5: [0]}
    starts = 0
    for entry in data['order15']:
        H = read_graph(entry['graph6'])
        h = len(H)
        if inertia(matrix(H)) != (11, 0, 4):
            stop('signs of a graph with 15 vertices')
        D, A = inverse(matrix(H))
        phi = [0]                          # phi[c] = c' A c for all sets c of vertices
        for b in range(h):
            phi += [x + 2 * y + A[b][b] for x, y in zip(phi, linear(A[b][:b]))]
        group = maps(H, H, False)
        T = 1 << h
        orbit = [None] * T                 # smallest number in the orbit under the automorphisms of H
        for c in range(T):
            if orbit[c] is None:
                members = [i for i in range(h) if c >> i & 1]
                for g in group:
                    orbit[sum(1 << g[i] for i in members)] = c
        for c1 in range(T):                # the type of the first neighbor w1 of v: smallest orbit
            if orbit[c1] != c1:
                continue
            starts += 1
            first = [i for i in range(h) if c1 >> i & 1]
            y = [sum(A[i][j] for j in first) for i in range(h)]
            cross, f1 = linear(y), phi[c1]
            sg = 1 if D > 0 else -1
            live = [c for c, (p, q) in enumerate(zip(phi, cross)) if sg * (2 * q - p - f1) > 0 and orbit[c] >= c1]
            offer = [sum(c >> x & 1 for c in live) for x in range(h)]
            Q = [[-A[i][j] for j in range(h)] + [y[i], 0] for i in range(h)] + [y + [-f1, -D], [0] * h + [-D, 0]]
            for degree in (6, 5):
                need = [degree - len(H[x]) - (c1 >> x & 1) for x in range(h)]
                if max(need) > degree - 1 or any(offer[x] < need[x] for x in range(h)):
                    continue
                cands = []
                for c in live:
                    value = 2 * cross[c] - phi[c] - f1
                    members = {i for i in range(h) if c >> i & 1} | {h}
                    cands.append((members, c, -value, []))
                    if sg * value > 2 * abs(D):
                        cands.append((members | {h + 1}, c, -(value - 2 * D), []))
                complete(H, degree, (Q, -D), first, cands, results[degree], count[degree])
    if results[6]:
        stop('a graph with 22 vertices')
    note('22 vertices, smallest degree 6: %d first neighbors, %d nodes, nothing found' % (starts, count[6][0]))
    listed = [read_graph(e['graph6']) for e in data['order21'] if min(e['degrees']) == 5]
    hit = set()
    for G in results[5]:
        if inertia(matrix(G)) != (16, 0, 5) or min(map(len, G)) != 5:
            stop('a wrong graph with 21 vertices')
        same = [i for i, L in enumerate(listed) if maps(G, L, True)]
        if len(same) != 1:
            stop('a graph with 21 vertices that is not in the file')
        hit.add(same[0])
    if len(hit) != len(listed):
        stop('a graph with smallest degree 5 was not found')
    note('21 vertices, smallest degree 5: %d nodes, found the %d graphs of the file' % (count[5][0], len(listed)))


# ------------------------------------------------------------------ C

def part_c(data):
    for entry in data['order21']:
        M = matrix(read_graph(entry['graph6']))
        D, A = inverse(M)
        if D < 0:
            A = [[-x for x in row] for row in A]
        # a new vertex with the set b of neighbors keeps 5 nonpositive eigenvalues only if b' A b < 0
        low = 11
        quad = [0]
        for i in range(low):
            quad += [x + y + A[i][i] for x, y in zip(quad, linear([2 * a for a in A[i][:i]]))]
        for high in range(1 << (21 - low)):
            top = [low + i for i in range(21 - low) if high >> i & 1]
            constant = sum(A[i][j] for i in top for j in top)
            lin = linear([2 * sum(A[i][j] for j in top) for i in range(low)])
            if min(map(operator.add, quad, lin)) + constant < 0:
                stop('a graph with 22 vertices')
    note('no vertex can be added to any of the %d graphs with 21 vertices' % len(data['order21']))


def main():
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'graphs.json'), encoding='utf-8') as f:
        data = json.load(f)
    part_a()
    part_b(data)
    part_c(data)
    print('CONFIRMED')


if __name__ == '__main__':
    main()
