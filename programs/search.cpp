// search.cpp: all graphs G with N vertices and k(G) <= K that have a vertex v of smallest degree d = N-1-h whose
// non-neighbors span one of the graphs H of order h in the list on standard input.
//   usage: search K N h [part parts [options]] < list.g6     options: c = counting bound everywhere, s = slow root, x = none
// k(G) is the number of nonpositive adjacency eigenvalues. Since v is isolated in the subgraph on v and H, k(H) <= K-1.
//
// The program starts with S = H + v and adds the d neighbors of v one after the other. A candidate is a set b of
// neighbors among the vertices of S that contains v. The list L always contains every b that can still occur.
//   * need(x) = d - (degree of x in S). If need(x) is larger than the number r of missing vertices, or larger than what
//     the candidates offer, S cannot be completed. If need(x) = r, only candidates adjacent to x are left.
//   * Branching: x is a vertex with need(x) > 0 that has the fewest candidates. Some new vertex is adjacent to x. The
//     candidates adjacent to x are tried one after the other, and a candidate that has been tried is dropped.
//   * If k(S) = K, two new vertices never have the same neighbors in S (Lemma 2.4). So candidates that agree on S form a group of which
//     at most one can be used, and the loop ends when fewer than need(x) groups adjacent to x are left.
//   * If S is nonsingular and k(S) = K, the Schur complement of S in G is positive definite. The number q of a candidate
//     is its diagonal entry, and one step of elimination gives the entries for the next S.
// No automorphisms are used and no neighbor of v is distinguished. All arithmetic is exact (graph.h).
#include <climits>
#include <iostream>
#include "graph.h"

struct Cand { u32 b, q; };  // q = 0: dropped

static int K, N, h, d, copies;
static bool counting = false, slow = false;
static u32 types;  // the vertices of H; the type of a candidate is its set of neighbors in H
static long long nodes = 0, general = 0, roots = 0, found = 0;
static int deepest = 0;
static std::vector<Cand> pool[MAXV + 1];

static void report(const Graph& g) {
  int p, z, q;
  inertiaByPolynomial(g, p, z, q);
  bool ok = g.n == N && z + q <= K && g.degree(h) == d;
  for (int i = 0; i < g.n; i++) ok = ok && g.degree(i) >= d;
  if (!ok) { printf("ERROR: wrong graph %s\n", toG6(g).c_str()); exit(1); }
  found++;
  printf("G %d %s\n", h, toG6(g).c_str());
}

// Counting bound. A vertex x of H can be missed by at most r - need(x) of the r new vertices. A new vertex of a type with
// h - t elements misses t vertices of H, and a type occurs at most `copies' times.
static bool room(const Graph& g, const std::vector<Cand>& L, int r) {
  int left = r, sum = 0, missing[MAXV] = {0};
  for (int x = 0; x < h; x++) sum += r - std::max(0, d - g.degree(x));
  u32 last = ~0u;
  for (const Cand& c : L)
    if (c.q && (c.b & types) != last) last = c.b & types, missing[h - __builtin_popcount(last)]++;
  for (int t = 0; t <= h && left > 0; t++) {
    const int use = std::min(left, copies * missing[t]);
    sum -= use * t, left -= use;
  }
  return sum >= 0 && left == 0;
}

// r vertices are missing. Drops useless candidates; false: S cannot be completed. key: the vertex set of the first S on
// this branch with k(S) = K, or 0. pick: the vertex x of the branching rule, or -1 if no vertex needs a neighbor.
// spare: how many groups of the branching may be finished before the loop can stop.
static bool prune(const Graph& g, std::vector<Cand>& L, int r, u32 key, bool count, int& pick, int& spare) {
  int need[MAXV];
  u32 must = 0;
  for (int x = 0; x < g.n; x++) {
    need[x] = x == h ? 0 : d - g.degree(x);
    if (need[x] > r) return false;
    if (need[x] == r) must |= 1u << x;
  }
  size_t m = 0;
  for (size_t i = 0; i < L.size(); i++)
    if ((L[i].b & must) == must && __builtin_popcount(L[i].b) + r - 1 >= d) L[m++] = L[i];
  L.resize(m);
  const u32 mask = key ? key : ~0u;  // the members of a group stand next to each other in the list
  int cover[MAXV] = {0}, groups = 0;
  for (size_t i = 0; i < m; groups++) {
    u32 all = 0;
    const u32 id = L[i].b & mask;
    for (; i < m && (L[i].b & mask) == id; i++) all |= L[i].b;
    for (; all; all &= all - 1) cover[__builtin_ctz(all)]++;
  }
  if (groups < (key ? r : 1)) return false;
  pick = -1;
  for (int x = 0; x < g.n; x++)
    if (need[x] > 0) {
      if (cover[x] < (key ? need[x] : 1)) return false;
      if (pick < 0 || cover[x] < cover[pick] || (cover[x] == cover[pick] && need[x] > need[pick])) pick = x;
    }
  spare = !key ? INT_MAX : pick < 0 ? groups - r : cover[pick] - need[pick];
  return !count || room(g, L, r);
}

// S = g is nonsingular with k(S) = K, inv its inverse modulo P, det its determinant.
static void definite(const Graph& g, const u32 (*inv)[MAXV], i64 det, std::vector<Cand>& L, int r, u32 key) {
  nodes++;
  const int n = g.n;
  deepest = std::max(deepest, n);
  if (r == 0) { report(g); return; }
  int pick, spare, done = -1;
  if (!prune(g, L, r, key, counting, pick, spare)) return;
  std::vector<Cand>& next = pool[n + 1];
  u32 group = 0;
  for (size_t i = 0; i < L.size(); i++) {
    const Cand c = L[i];
    if (pick >= 0 && !(c.b >> pick & 1)) continue;
    if (done < 0 || (c.b & key) != group) {
      if (++done > spare) return;
      group = c.b & key;
    }
    L[i].q = 0;
    u64 u[MAXV];  // S^-1 c
    for (int x = 0; x < n; x++) {
      u64 s = 0;
      for (u32 y = c.b; y; y &= y - 1) s += inv[x][__builtin_ctz(y)];
      u[x] = s % P;
    }
    const u64 f = inverse(c.q), dt = mul(residue(det), c.q);
    const i64 det1 = lift(dt);
    next.clear();
    for (const Cand& y : L) {
      if (!y.q) continue;
      u64 s = 0;
      for (u32 x = y.b; x; x &= x - 1) s += u[__builtin_ctz(x)];
      s %= P;
      for (u32 a = 0; a < 2; a++) {  // a = 1: y is adjacent to the new vertex c
        const u64 e = sub(a, s), q = sub(y.q, mul(mul(e, e), f));
        const i64 D = lift(mul(dt, q));  // the determinant of S + c + y
        if (D != 0 && (D > 0) == (det1 > 0)) next.push_back({y.b | a << n, (u32)q});
      }
    }
    u32 inv1[MAXV][MAXV];
    for (int x = 0; x < n; x++) {
      const u64 w = mul(u[x], f);
      for (int y = 0; y < n; y++) inv1[x][y] = (u32)((inv[x][y] + mul(w, u[y])) % P);
      inv1[x][n] = inv1[n][x] = (u32)sub(0, w);
    }
    inv1[n][n] = (u32)f;
    Graph g1 = g;
    g1.add(c.b);
    definite(g1, inv1, det1, next, r - 1, key);
  }
}

// S = F.g has k(S) <= K and is singular or has k(S) < K.
static void anyForm(const Form& F, std::vector<Cand>& L, int r, u32 key) {
  general++;
  const Graph& g = F.g;
  const int n = g.n;
  deepest = std::max(deepest, n);
  if (r == 0) { report(g); return; }
  int pick, spare, done = -1;
  if (!prune(g, L, r, key, true, pick, spare)) return;
  std::vector<Cand>& next = pool[n + 1];
  u32 group = 0;
  for (size_t i = 0; i < L.size(); i++) {
    const Cand c = L[i];
    if (pick >= 0 && !(c.b >> pick & 1)) continue;
    if (done < 0 || (c.b & key) != group) {
      if (++done > spare) return;
      group = c.b & key;
    }
    if (!room(g, L, r)) return;
    Form F1 = F;
    F1.add(c.b);
    const u32 key1 = key ? key : F1.k() == K ? (1u << (n + 1)) - 1 : 0;
    const bool good = F1.z == 0 && F1.q == K;
    next.clear();
    for (const Cand& y : L) {  // c itself may occur again
      if (!y.q) continue;
      for (u32 a = 0; a < 2; a++) {
        const u32 b = y.b | a << n;
        if (F1.kAfter(F1.test(b)) > K) continue;
        u64 s = 1;
        if (good) {
          s = 0;
          for (u32 x = b; x; x &= x - 1)
            for (u32 t = b; t; t &= t - 1) s += F1.inv[__builtin_ctz(x)][__builtin_ctz(t)];
          s = sub(0, s % P);
        }
        next.push_back({b, (u32)s});
      }
    }
    if (good)
      definite(F1.g, F1.inv, F1.det, next, r - 1, key1);
    else
      anyForm(F1, next, r - 1, key1);
    L[i].q = 0;
  }
}

// H nonsingular with K-1 negative eigenvalues. For the first neighbor w of v, of type c1, the graph S = H + v + w is
// nonsingular with K negative eigenvalues, det S = -det H, and the diagonal entry for a candidate of type c is
//   -(c-c1)' H^-1 (c-c1) - 2 [adjacent to w].   These numbers are computed for all c by integer tables.
static void fastRoot(const Form& F) {
  const Graph& H = F.g;
  const int T = 1 << h, D = (int)F.det, sg = D > 0 ? 1 : -1;
  int adj[MAXV][MAXV], need0[MAXV];
  for (int x = 0; x < h; x++) {
    need0[x] = d - H.degree(x);
    if (H.degree(x) < H.degree(h - 1)) { printf("ERROR: order of H\n"); exit(1); }
    for (int y = 0; y < h; y++) adj[x][y] = (int)lift(mul(residue(F.det), F.inv[x][y]));
  }
  // the last vertex of H has the smallest degree in H (see main); if it needs neighbors, w is adjacent to it
  const bool half = need0[h - 1] > 0;
  std::vector<int> phi(T, 0), W(T, 0), live(T);
  for (int c = 1; c < T; c++) {
    const int b = __builtin_ctz(c), e = c & (c - 1);
    int s = 0;
    for (int x = e; x; x &= x - 1) s += adj[b][__builtin_ctz(x)];
    phi[c] = phi[e] + 2 * s + adj[b][b];
  }
  static u64 spread[256];
  for (int c = 0; c < 256; c++) {
    spread[c] = 0;
    for (int b = 0; b < 8; b++)
      if (c >> b & 1) spread[c] |= 1ULL << (8 * b);
  }
  const u64 invD = inverse(residue(F.det));
  std::vector<Cand>& L = pool[h + 2];
  for (int c1 = half ? T / 2 : 0; c1 < T; c1++) {
    roots++;
    nodes++;
    deepest = std::max(deepest, h + 2);
    int need[MAXV];
    bool ok = true;
    for (int x = 0; x < h; x++) need[x] = need0[x] - (c1 >> x & 1), ok = ok && need[x] <= d - 1;
    if (!ok) continue;
    for (int b = 0; b < h; b++) {  // W[c] = c' adj c1
      int y = 0;
      for (int x = c1; x; x &= x - 1) y += adj[b][__builtin_ctz(x)];
      const int B = 1 << b;
      for (int c = 0; c < B; c++) W[c + B] = W[c] + y;
    }
    int m = 0;
    const int f1 = phi[c1];
    if (half)
      for (int c = 0; c < T / 2; c++) live[m] = c, m += sg * (2 * W[c] - phi[c] - f1) > 0;
    for (int c = c1 + 1; c < T; c++) live[m] = c, m += sg * (2 * W[c] - phi[c] - f1) > 0;
    if (m < d - 1) continue;
    int cover[16] = {0};
    for (int i = 0; i < m;) {
      u64 lo = 0, hi = 0;
      for (int e = std::min(m, i + 255); i < e; i++) lo += spread[live[i] & 255], hi += spread[live[i] >> 8];
      for (int b = 0; b < 8; b++) cover[b] += lo >> (8 * b) & 255, cover[8 + b] += hi >> (8 * b) & 255;
    }
    for (int x = 0; x < h; x++) ok = ok && (need[x] <= 0 || cover[x] >= need[x]);
    if (!ok) continue;
    nodes--;  // it is counted again in definite()
    L.clear();
    const u32 v = 1u << h, w = 1u << (h + 1);
    for (int i = 0; i < m; i++) {
      const int c = live[i], J = 2 * W[c] - phi[c] - f1;
      const u64 q = mul(residue(J), invD);
      L.push_back({(u32)c | v, (u32)q});
      if (sg * J > 2 * sg * D) L.push_back({(u32)c | v | w, (u32)sub(q, 2)});
    }
    Graph S = H;
    S.add(0);
    S.add((u32)c1 | v);
    u32 inv[MAXV][MAXV] = {{0}};
    u64 e = 0;
    for (int x = 0; x < h; x++) {
      u64 s = 0;
      for (int y = c1; y; y &= y - 1) s += F.inv[x][__builtin_ctz(y)];
      s %= P;
      if (c1 >> x & 1) e += s;
      for (int y = 0; y < h; y++) inv[x][y] = F.inv[x][y];
      inv[x][h] = inv[h][x] = (u32)sub(0, s);
    }
    inv[h][h] = (u32)(e % P);
    inv[h][h + 1] = inv[h + 1][h] = 1;
    if ((c1 & 1023) == 1023)  // test of this formula for the inverse
      for (int x = 0; x < h + 2; x++)
        for (int y = 0; y < h + 2; y++) {
          u64 s = 0;
          for (u32 t = S.row[x]; t; t &= t - 1) s += inv[__builtin_ctz(t)][y];
          if (s % P != (u64)(x == y)) { printf("ERROR: inverse\n"); exit(1); }
        }
    definite(S, inv, -F.det, L, d - 1, (v - 1) | v);
  }
}

int main(int argc, char** argv) {
  if (argc < 4) return 1;
  K = atoi(argv[1]), N = atoi(argv[2]), h = atoi(argv[3]), d = N - 1 - h;
  const int part = argc > 5 ? atoi(argv[4]) : 0, parts = argc > 5 ? atoi(argv[5]) : 1;
  if (argc > 6) counting = strchr(argv[6], 'c'), slow = strchr(argv[6], 's');
  const int F[5] = {0, 2, 5, 9, 15};  // F[t]: largest order of a graph with at most t nonpositive eigenvalues (lists.cpp)
  types = (1u << h) - 1;
  long index = 0, used = 0, fast = 0;
  std::string s;
  while (std::getline(std::cin, s)) {
    if (s.empty() || s[0] - 63 != h) continue;
    if (index++ % parts != part) continue;
    Graph H = fromG6(s), R;
    int x0 = 0;  // a vertex of smallest degree is put last
    for (int x = 0; x < h; x++)
      if (H.degree(x) <= H.degree(x0)) x0 = x;
    for (int i = 0; i < h; i++) {
      const int a = i == h - 1 ? x0 : i == x0 ? h - 1 : i;
      u32 b = 0;
      for (int j = 0; j < i; j++)
        if (H.row[a] >> (j == x0 ? h - 1 : j) & 1) b |= 1u << j;
      R.add(b);
    }
    Form f = formOf(R);
    if (f.k() > K - 1) continue;
    used++;
    if (f.z == 0 && f.q == K - 1 && d > 0 && !slow) {
      copies = 1;
      fast++;
      fastRoot(f);
      continue;
    }
    // t neighbors of v of the same type span, with a new vertex adjacent to all of them, a graph of order t+1 with at
    // most K - k(H) nonpositive eigenvalues (Lemma 2.4 of the paper)
    copies = F[K - f.k()] - 1;
    Form f0 = f;
    f0.add(0);
    std::vector<Cand>& L = pool[h + 1];
    L.clear();
    for (int t = 0; t <= h; t++)  // the types with few missing vertices come first
      for (u32 c = 0; c <= types; c++)
        if (h - __builtin_popcount(c) == t) L.push_back({c | 1u << h, 1});
    roots++;
    anyForm(f0, L, d, f0.k() == K ? types | 1u << h : 0);
  }
  printf("K=%d N=%d h=%d d=%d part %d/%d%s%s: %ld graphs H, %ld of them nonsingular with k = %d; %lld roots, %lld general nodes, %lld nodes, "
         "largest order %d, found %lld\n", K, N, h, d, part, parts, counting ? " c" : "", slow ? " s" : "", used, fast, K - 1, roots, general, nodes, deepest, found);
}
