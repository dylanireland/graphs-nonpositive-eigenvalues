// classes.cpp: sorts the graphs found by search.cpp into isomorphism classes and checks that nothing was lost.
//   usage: classes K N [list.g6] < output of search
// Check 1. A solution for a fixed graph H is a set of d new vertices with their edges. If k(H) = K-1, the d vertices have
// different neighbors in H, and the solutions that give the pair (G,v) form one orbit under Aut(H), with |Aut(H)|/|Aut(G)_v|
// elements. So G must be found exactly  sum |Aut(G-N[v])| / |Aut(G)|  times, where the sum is over all vertices v of
// smallest degree with k(G-N[v]) = K-1.
// Check 2 (with a list): the classes are exactly the graphs of order N in the list (made by lists.cpp).
// For every class of nonsingular graphs with k = K the program also counts the ways to add one more vertex with k <= K.
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include "graph.h"

static u64 extensions(const Form& F) {  // F nonsingular
  const int n = F.g.n, lo = n / 2, hi = n - lo;
  std::vector<std::vector<i64>> A(n, std::vector<i64>(n));
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) A[i][j] = lift(mul(residue(F.det), F.inv[i][j]));
  std::vector<i64> ql(1 << lo, 0), t(1 << lo, 0);
  for (u32 c = 1; c < (1u << lo); c++) {
    const int b = __builtin_ctz(c);
    i64 s = 0;
    for (u32 x = c & (c - 1); x; x &= x - 1) s += A[b][__builtin_ctz(x)];
    ql[c] = ql[c & (c - 1)] + 2 * s + A[b][b];
  }
  u64 count = 0;
  const int sg = F.det > 0 ? 1 : -1;
  for (u32 e = 0; e < (1u << hi); e++) {
    i64 qh = 0;
    for (u32 x = e; x; x &= x - 1)
      for (u32 y = e; y; y &= y - 1) qh += A[lo + __builtin_ctz(x)][lo + __builtin_ctz(y)];
    for (int b = 0; b < lo; b++) {
      i64 s = 0;
      for (u32 x = e; x; x &= x - 1) s += A[b][lo + __builtin_ctz(x)];
      for (int c = 0; c < (1 << b); c++) t[c + (1 << b)] = t[c] + s;
    }
    for (int c = 0; c < (1 << lo); c++) count += -sg * (ql[c] + 2 * t[c] + qh) > 0;
  }
  return count;
}

int main(int argc, char** argv) {
  const int K = atoi(argv[1]), N = atoi(argv[2]);
  std::map<std::string, std::map<int, long>> lines;  // class -> h -> number of solutions with k(H) = K-1 (h) or k(H) < K-1 (-h)
  std::map<std::string, u64> aut;
  std::string s;
  long total = 0;
  while (std::getline(std::cin, s)) {
    if (s.compare(0, 2, "G ")) { std::cout << s << "\n"; continue; }
    std::istringstream is(s);
    std::string a, g6;
    int h;
    is >> a >> h >> g6;
    Graph g = fromG6(g6), H;
    for (int i = 0; i < h; i++) H.add(g.row[i] & ((1u << i) - 1));
    int p, z, q;
    inertiaByPolynomial(H, p, z, q);
    Canon C(g);
    std::string c = toG6(C.best);
    lines[c][z + q == K - 1 ? h : -h]++;
    aut[c] = C.aut;
    total++;
  }
  long bad = 0;
  std::map<int, int> byH;
  for (auto& e : lines) {
    Graph g = fromG6(e.first);
    int p, z, q, least = 99;
    inertiaByPolynomial(g, p, z, q);
    for (int i = 0; i < N; i++) least = std::min(least, g.degree(i));
    u64 sum = 0;
    for (int v = 0; v < N; v++) {
      if (g.degree(v) != least) continue;
      Graph H;
      std::vector<int> id;
      for (int i = 0; i < N; i++)
        if (i != v && !(g.row[v] >> i & 1)) id.push_back(i);
      for (size_t i = 0; i < id.size(); i++) {
        u32 b = 0;
        for (size_t j = 0; j < i; j++)
          if (g.row[id[i]] >> id[j] & 1) b |= 1u << j;
        H.add(b);
      }
      int p1, z1, q1;
      inertiaByPolynomial(H, p1, z1, q1);
      if (z1 + q1 == K - 1) sum += Canon(H).aut;
    }
    const int h = N - 1 - least;
    const long have = e.second.count(h) ? e.second[h] : 0;
    const bool ok = sum % aut[e.first] == 0 && (long)(sum / aut[e.first]) == have;
    if (!ok) bad++;
    byH[h]++;
    if (argc <= 3) {
      std::map<int, int> deg;
      for (int i = 0; i < N; i++) deg[g.degree(i)]++;
      printf("%s  h=%d  inertia (%d,%d,%d)  aut %llu  degrees", e.first.c_str(), h, p, z, q, (unsigned long long)aut[e.first]);
      for (auto& x : deg) printf(" %d^%d", x.first, x.second);
      printf("  found %ld times, expected %llu", have, (unsigned long long)(sum / aut[e.first]));
      if (z == 0 && q == K) printf("  extensions %llu", (unsigned long long)extensions(formOf(g)));
      printf("\n");
    }
  }
  printf("K=%d N=%d: %ld solutions, %zu classes; by h:", K, N, total, lines.size());
  for (auto& e : byH) printf(" %d:%d", e.first, e.second);
  printf("; classes found too often or not often enough: %ld\n", bad);
  if (argc > 3) {
    std::ifstream f(argv[3]);
    std::set<std::string> want;
    while (std::getline(f, s))
      if (!s.empty() && s[0] - 63 == N) want.insert(s);
    long missing = 0, extra = 0;
    for (auto& w : want) missing += !lines.count(w);
    for (auto& e : lines) extra += !want.count(e.first);
    printf("list: %zu graphs of order %d, missing %ld, not in the list %ld  %s\n", want.size(), N, missing, extra, missing || extra || bad ? "ERROR" : "EQUAL");
  }
}
