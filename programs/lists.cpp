// lists.cpp: all graphs with at most K nonpositive adjacency eigenvalues, up to isomorphism, order by order.
//   usage: lists K file.g6
// A graph of the class with n+1 vertices, without a vertex of smallest degree, is a graph of the class with n vertices.
// So every graph of order n of the list gets a new vertex in all 2^n ways; the results are kept if they are in the class
// and the new vertex has the smallest degree, and copies are found by their canonical forms.
// Check of completeness: the labeled graphs of the class are counted twice, once as the sum of (n+1)!/|Aut| over the
// new list and once as the sum over the old list of n!/|Aut| times the number of ways to add a vertex.
#include <map>
#include "graph.h"

struct Item { Graph g; u64 aut; int p, z, q; };

int main(int argc, char** argv) {
  if (argc < 3) return 1;
  const int K = atoi(argv[1]);
  FILE* out = fopen(argv[2], "w");
  std::vector<Item> level;
  { Graph g; g.add(0); level.push_back({g, 1, 0, 1, 0}); }
  unsigned __int128 factorial = 1;
  for (int n = 1; !level.empty(); n++) {
    factorial *= n;
    std::map<int, int> byK;
    int singular = 0, full = 0;
    for (const Item& t : level) byK[t.z + t.q]++, singular += t.z > 0, full += t.z == 0 && t.q == K;
    printf("order %2d: %6zu graphs, %5d singular, %6d nonsingular with %d negative eigenvalues; by k:", n, level.size(), singular, full, K);
    for (auto& e : byK) printf(" %d:%d", e.first, e.second);
    printf("\n");
    fflush(stdout);
    for (const Item& t : level) fprintf(out, "%s\n", toG6(t.g).c_str());
    std::map<std::string, Item> next;
    unsigned __int128 ways = 0;
    for (const Item& t : level) {
      Form f;
      f.g = t.g, f.p = t.p, f.z = t.z, f.q = t.q;
      f.setup();
      int least[MAXV];
      for (int i = 0; i < n; i++) least[i] = t.g.degree(i);
      u64 count = 0;
      for (u32 b = 0; b < (1u << n); b++) {
        char c = f.test(b);
        if (f.kAfter(c) > K) continue;
        count++;
        bool ok = true;
        const int db = __builtin_popcount(b);
        for (int i = 0; i < n && ok; i++) ok = least[i] + (int)(b >> i & 1) >= db;
        if (!ok) continue;
        Graph h = t.g;
        h.add(b);
        Canon C(h);
        std::string s = toG6(C.best);
        if (next.count(s)) continue;
        Form e = f;
        e.change(c);
        next[s] = {C.best, C.aut, e.p, e.z, e.q};
      }
      ways += factorial / t.aut * count;
    }
    unsigned __int128 labeled = 0;
    for (auto& e : next) labeled += factorial * (n + 1) / e.second.aut;
    if (labeled != ways) { printf("ERROR: the two counts of labeled graphs of order %d differ\n", n + 1); return 1; }
    printf("          labeled graphs of order %d counted twice: %.0f and %.0f\n", n + 1, (double)labeled, (double)ways);
    level.clear();
    for (auto& e : next) level.push_back(e.second);
  }
  fclose(out);
  printf("no graph of the next order. All lists are complete.\n");
}
