// search2.cpp: the same question as programs/search.cpp, answered in another way and without shared code.
//   usage: search2 N h [part parts] < list.g6
// Given are the graphs H of order h with k(H) <= 4. Wanted are all graphs G with N vertices and k(G) <= 5 that have a vertex v
// of smallest degree d = N-1-h whose non-neighbors span H.
// The type of a neighbor w of v is its set of neighbors in H. A vertex x of H is missed by at most deg_H(x) of the d neighbors
// of v, so the numbers of missed vertices of all types add up to at most the sum of the degrees in H (the budget).
// Types are ordered by the number of missed vertices, then by their binary number. The first neighbor w1 has the smallest type,
// and by the automorphisms of H this type is the first one in its orbit; no other type then has an earlier one in its orbit.
// If H + v + w1 + ... is nonsingular with 5 negative eigenvalues, every further vertex must have a positive Schur complement;
// these are quotients of bordered minors, which are computed in whole numbers with Sylvester's identity.
#include "integers.h"

static int N, h, d, budget;
static vector<U> types, place, orbit;  // types in their order; place of a type; first place in its orbit
static vector<int> missed;
static long long roots = 0, general = 0, nodes = 0, found = 0;
static int largest = 0;

static void report(const Rows& g) {
  const Signs s = signs(g);
  bool ok = (int)g.size() == N && s.zero + s.minus <= 5;
  for (U r : g) ok = ok && __builtin_popcount(r) >= d;
  if (!ok) { puts("ERROR: wrong graph"); exit(1); }
  found++;
  printf("G %d %s\n", h, encode(g).c_str());
}

// ---- a nonsingular graph with 5 negative eigenvalues is given: base matrix with adjugate Q (order m), determinant minors[0]
struct Cand {
  U nb, key;  // neighbors among all present vertices; two candidates with the same key exclude each other
  I t;        // determinant of the present graph with this candidate added
  I w[16];    // w[s]: the minor bordered by this candidate and the vertex chosen in step s, before that step
};
static Matrix Q;
static int m;
static I minors[24];  // minors[s]: determinant of the graph before step s

static void choose(const Rows& G, int step, vector<Cand> cand, int left) {
  nodes++;
  const int n = G.size();
  largest = std::max(largest, n);
  if (left == 0) { report(G); return; }
  U must = 0;
  int need[24];
  for (int x = 0; x < n; x++) {
    need[x] = x == h ? 0 : d - __builtin_popcount(G[x]);
    if (need[x] > left) return;
    if (need[x] == left) must |= 1u << x;
  }
  vector<Cand> keep;
  for (const Cand& c : cand)
    if ((c.nb & must) == must && __builtin_popcount(c.nb) + left - 1 >= d) keep.push_back(c);
  cand.swap(keep);
  int best = 1 << 30, pick = -1, keys = 0;
  for (size_t i = 0; i < cand.size(); i++) keys += i == 0 || cand[i].key != cand[i - 1].key;
  if (keys < left) return;
  for (int x = 0; x < n; x++) {
    if (need[x] <= 0) continue;
    int count = 0;
    U last = ~0u;
    for (const Cand& c : cand)
      if ((c.nb >> x & 1) && c.key != last) count++, last = c.key;
    if (count < need[x]) return;
    if (count < best) best = count, pick = x;
  }
  vector<bool> gone(cand.size(), false);
  for (size_t i = 0; i < cand.size(); i++) {
    if (pick >= 0 && !(cand[i].nb >> pick & 1)) continue;
    gone[i] = true;
    const Cand x = cand[i];
    minors[step + 1] = x.t;
    vector<I> row(m, 0);
    for (U b = x.nb & ((1u << m) - 1); b; b &= b - 1)
      for (int y = 0; y < m; y++) row[y] += Q[__builtin_ctz(b)][y];
    vector<Cand> next;
    for (size_t j = 0; j < cand.size(); j++) {
      if (gone[j] || cand[j].key == x.key) continue;
      const Cand& y = cand[j];
      I s0 = 0;
      for (U b = y.nb & ((1u << m) - 1); b; b &= b - 1) s0 += row[__builtin_ctz(b)];
      for (U a = 0; a < 2; a++) {
        I e = minors[0] * a - s0;
        for (int s = 0; s < step; s++) e = (minors[s + 1] * e - x.w[s] * y.w[s]) / minors[s];
        const I t = (x.t * y.t - e * e) / minors[step];
        if (t == 0 || (t > 0) != (x.t > 0)) continue;
        next.push_back(y);
        next.back().t = t;
        next.back().w[step] = e;
        if (a) next.back().nb |= 1u << n;
      }
    }
    choose(withVertex(G, x.nb), step + 1, next, left - 1);
  }
}

// ---- H nonsingular with 4 negative eigenvalues; A = adjugate, D = determinant of H
static void regular(const Rows& H) {
  vector<int> all(h);
  for (int i = 0; i < h; i++) all[i] = i;
  Matrix A;
  const I D = adjugate(part(H, all), A), sg = D > 0 ? 1 : -1;
  const U T = 1u << h;
  vector<vector<I>> Y(h, vector<I>(T, 0));  // Y[x][c] = (A c)_x
  vector<I> phi(T, 0), S(T);                // phi[c] = c' A c
  for (U c = 1; c < T; c++) {
    const int b = __builtin_ctz(c);
    const U e = c & (c - 1);
    for (int x = 0; x < h; x++) Y[x][c] = Y[x][e] + A[x][b];
    phi[c] = phi[e] + 2 * Y[b][e] + A[b][b];
  }
  for (U k = 0; k < T; k++) {
    const U c1 = types[k];
    if (orbit[c1] != k) continue;
    if (d * missed[c1] > budget) break;
    roots++;
    for (U c = 0; c < T; c++) S[c] = 0;
    for (U x = c1; x; x &= x - 1) {
      const vector<I>& y = Y[__builtin_ctz(x)];
      for (U c = 0; c < T; c++) S[c] += y[c];
    }
    vector<Cand> cand;
    for (U c = 0; c < T; c++) {
      if (place[c] <= k || orbit[c] < k || missed[c] + (d - 1) * missed[c1] > budget) continue;
      const I v = sg * (2 * S[c] - phi[c] - phi[c1]);  // |D| times the diagonal entry
      for (U a = 0; a < 2; a++)
        if (v > 2 * a * sg * D) cand.push_back({c | 1u << h | a << (h + 1), c, -(sg * v - 2 * (I)a * D), {0}});
    }
    if ((int)cand.size() < d - 1) continue;
    m = h + 2;  // the graph H + v + w1: determinant -D, adjugate -D times its inverse
    minors[0] = -D;
    Q.assign(m, vector<I>(m, 0));
    for (int i = 0; i < h; i++) {
      for (int j = 0; j < h; j++) Q[i][j] = -A[i][j];
      Q[i][h] = Q[h][i] = Y[i][c1];
    }
    Q[h][h] = -phi[c1];
    Q[h][h + 1] = Q[h + 1][h] = -D;
    choose(withVertex(withVertex(H, 0), c1 | 1u << h), 0, cand, d - 1);
  }
}

// ---- the other graphs H: neighbors of v are added in the order of their types; s = signs of the graph g built so far
static void grow(const Rows& g, Signs s, U first, U last, int left, int spent, bool full4) {
  general++;
  if (left == 0) { report(g); return; }
  const int n = g.size(), na = n - h - 1;
  for (int x = 0; x < n; x++)
    if (x != h && __builtin_popcount(g[x]) + left < d) return;
  // base: a largest set of independent rows; the principal submatrix on it is nonsingular
  vector<int> base, column;
  Matrix done;
  for (int i = 0; i < n; i++) {
    vector<I> r(n);
    for (int j = 0; j < n; j++) r[j] = g[i] >> j & 1;
    I before = 1;
    for (size_t t = 0; t < done.size(); t++) {
      const I f = r[column[t]], q = done[t][column[t]];
      for (int j = 0; j < n; j++) r[j] = (q * r[j] - f * done[t][j]) / before;
      before = q;
    }
    int c = 0;
    while (c < n && r[c] == 0) c++;
    if (c < n) base.push_back(i), column.push_back(c), done.push_back(r);
  }
  if ((int)base.size() != s.plus + s.minus) { puts("ERROR: rank"); exit(1); }
  Matrix A;
  const I D = adjugate(part(g, base), A);
  Matrix F(n, vector<I>(n, 0));
  for (size_t i = 0; i < base.size(); i++)
    for (size_t j = 0; j < base.size(); j++) F[base[i]][base[j]] = A[i][j];
  vector<int> rest;
  Matrix R;  // for the vertices outside of the base
  for (int k = 0, i = 0; k < n; k++) {
    if (i < (int)base.size() && base[i] == k) { i++; continue; }
    rest.push_back(k);
    R.push_back(vector<I>(n, 0));
    for (int b : base)
      if (g[k] >> b & 1)
        for (int j = 0; j < n; j++) R.back()[j] += F[b][j];
  }
  const bool full = s.zero == 0 && s.minus == 5;
  vector<Cand> cand;
  vector<std::pair<U, Signs>> next;
  for (U k = last; k < types.size(); k++) {
    const U c = types[k];
    if (spent + missed[c] + (left - 1) * missed[types[last]] > budget) break;
    if (!full && spent + left * missed[c] > budget) break;
    if (orbit[c] < first) continue;
    for (U al = 0; al < (1u << na); al++) {
      const U b = c | 1u << h | al << (h + 1);
      I t = 0;  // determinant of the base bordered by b
      for (U x = b; x; x &= x - 1)
        for (U y = b; y; y &= y - 1) t -= F[__builtin_ctz(x)][__builtin_ctz(y)];
      bool outside = false;  // b is not in the row space
      for (size_t i = 0; i < rest.size() && !outside; i++) {
        I e = D * (b >> rest[i] & 1);
        for (U y = b; y; y &= y - 1) e -= R[i][__builtin_ctz(y)];
        outside = e != 0;
      }
      Signs r = s;
      if (outside) r.plus++, r.minus++, r.zero--;
      else if (t == 0) r.zero++;
      else if ((t > 0) == (D > 0)) r.plus++;
      else r.minus++;
      if (r.zero + r.minus > 5) continue;
      if (full) cand.push_back({b, full4 ? c : b, t, {0}});
      else next.push_back({b, r});
    }
  }
  if (full) {
    if (cand.empty()) return;
    Q = F, m = n, minors[0] = D;
    choose(g, 0, cand, left);
    return;
  }
  for (const auto& e : next) {
    const U c = e.first & ((1u << h) - 1);
    grow(withVertex(g, e.first), e.second, first, place[c], left - 1, spent + missed[c], full4);
  }
}

static void automorphisms(const Rows& H, vector<int>& image, vector<vector<int>>& all) {
  const int k = image.size();
  if (k == h) { all.push_back(image); return; }
  for (int y = 0; y < h; y++) {
    bool ok = __builtin_popcount(H[k]) == __builtin_popcount(H[y]);
    for (int i = 0; i < k && ok; i++) ok = image[i] != y && (H[k] >> i & 1) == (H[y] >> image[i] & 1);
    if (!ok) continue;
    image.push_back(y);
    automorphisms(H, image, all);
    image.pop_back();
  }
}

int main(int argc, char** argv) {
  if (argc < 3) return 1;
  N = atoi(argv[1]), h = atoi(argv[2]), d = N - 1 - h;
  const int piece = argc > 4 ? atoi(argv[3]) : 0, pieces = argc > 4 ? atoi(argv[4]) : 1;
  const U T = 1u << h;
  missed.assign(T, 0), place.assign(T, 0);
  for (int l = 0; l <= h; l++)
    for (U c = 0; c < T; c++)
      if (h - __builtin_popcount(c) == l) missed[c] = l, place[c] = types.size(), types.push_back(c);
  long index = 0, used = 0, other = 0;
  std::string s;
  while (std::getline(std::cin, s)) {
    if (s.empty() || s[0] - 63 != h || index++ % pieces != piece) continue;
    const Rows H = decode(s);
    const Signs t = signs(H);
    if (t.zero + t.minus > 4) { puts("ERROR: k(H) > 4"); return 1; }
    used++;
    budget = 0;
    for (U r : H) budget += __builtin_popcount(r);
    vector<vector<int>> all;
    vector<int> image;
    automorphisms(H, image, all);
    orbit = place;
    for (const vector<int>& a : all)
      for (U c = 0; c < T; c++) {
        U e = 0;
        for (U x = c; x; x &= x - 1) e |= 1u << a[__builtin_ctz(x)];
        orbit[c] = std::min(orbit[c], place[e]);
      }
    if (t.zero == 0 && t.minus == 4) { regular(H); continue; }
    other++;
    for (U k = 0; k < T; k++) {
      const U c = types[k];
      if (orbit[c] != k) continue;
      if (d * missed[c] > budget) break;
      roots++;
      const Signs u = {t.plus + 1, t.zero, t.minus + 1};
      grow(withVertex(withVertex(H, 0), c | 1u << h), u, k, k, d - 1, missed[c], t.zero + t.minus == 4);
    }
  }
  printf("N=%d h=%d d=%d part %d/%d: %ld graphs H, %ld of them singular or with k(H) < 4; %lld roots, %lld general nodes, %lld nodes, "
         "largest order %d, found %lld\n", N, h, d, piece, pieces, used, other, roots, general, nodes, largest, found);
}
