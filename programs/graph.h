// graph.h: graphs with at most 24 vertices, graph6, exact signs of determinants, inertia, canonical form.
// Used by lists.cpp, search.cpp and classes.cpp. C++17, no other packages.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;

const int MAXV = 24;

struct Graph {
  int n = 0;
  u32 row[MAXV] = {0};  // bit j of row[i] is set if i and j are adjacent
  void add(u32 b) {     // a new vertex with the set b of neighbors
    for (int i = 0; i < n; i++)
      if (b >> i & 1) row[i] |= 1u << n;
    row[n++] = b;
  }
  int degree(int i) const { return __builtin_popcount(row[i]); }
};

inline std::string toG6(const Graph& g) {
  std::string s(1, char(63 + g.n));
  int bits = 0, len = 0;
  for (int j = 1; j < g.n; j++)
    for (int i = 0; i < j; i++) {
      bits = bits * 2 + (g.row[i] >> j & 1);
      if (++len == 6) s += char(63 + bits), bits = len = 0;
    }
  if (len) s += char(63 + (bits << (6 - len)));
  return s;
}

inline Graph fromG6(const std::string& s) {
  Graph g;
  g.n = s[0] - 63;
  int k = 0;
  for (int j = 1; j < g.n; j++)
    for (int i = 0; i < j; i++, k++)
      if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) g.row[i] |= 1u << j, g.row[j] |= 1u << i;
  return g;
}

// ---------------------------------------------------------------- exact signs
// Every number whose sign is needed is a minor of a 0/1 matrix of order at most 22. By Hadamard's inequality
// its absolute value is at most 23^(23/2) / 2^22 < 1.1e9 < P/2. So its residue modulo the prime P determines it,
// and all computations can be done modulo P.
const u64 P = 4294967291ULL;  // the largest prime below 2^32
inline u64 mul(u64 a, u64 b) { return a * b % P; }
inline u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
inline u64 inverse(u64 a) {
  u64 r = 1;
  for (u64 e = P - 2; e; e >>= 1, a = mul(a, a))
    if (e & 1) r = mul(r, a);
  return r;
}
inline i64 lift(u64 a) { return a > P / 2 ? (i64)a - (i64)P : (i64)a; }
inline u64 residue(i64 a) { return a < 0 ? (u64)(a + (i64)P) : (u64)a; }

// The adjacency matrix A of a graph with its numbers p, z, q of positive, zero and negative eigenvalues.
// base is a set of vertices such that the principal submatrix B of A on base is nonsingular and has the rank of A.
struct Form {
  Graph g;
  int p = 0, z = 0, q = 0;
  u32 base = 0;
  i64 det = 1;                 // det B
  u32 inv[MAXV][MAXV];         // inverse of B modulo P
  int nulls = 0;               // null vectors of A modulo P, one for each vertex outside of base
  u32 null_[MAXV][MAXV];

  int k() const { return q + z; }

  void setup() {
    const int n = g.n;
    base = 0;
    // independent rows; for a symmetric matrix the principal submatrix on them is nonsingular
    static thread_local u64 r[MAXV][MAXV];
    int pc[MAXV], m = 0;
    for (int i = 0; i < n; i++) {
      u64* x = r[m];
      for (int j = 0; j < n; j++) x[j] = g.row[i] >> j & 1;
      for (int s = 0; s < m; s++)
        if (u64 f = x[pc[s]])
          for (int j = 0; j < n; j++) x[j] = sub(x[j], mul(f, r[s][j]));
      int c = 0;
      while (c < n && !x[c]) c++;
      if (c == n) continue;
      u64 f = inverse(x[c]);
      for (int j = 0; j < n; j++) x[j] = mul(x[j], f);
      pc[m++] = c;
      base |= 1u << i;
    }
    if (m != p + q) { printf("ERROR: rank %d, but p + q = %d\n", m, p + q); exit(1); }
    // determinant and inverse of B
    static thread_local u64 a[MAXV][2 * MAXV];
    int id[MAXV], t = 0;
    for (int i = 0; i < n; i++)
      if (base >> i & 1) id[t++] = i;
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) a[i][j] = g.row[id[i]] >> id[j] & 1, a[i][m + j] = i == j;
    u64 dt = 1;
    for (int c = 0; c < m; c++) {
      int s = c;
      while (!a[s][c]) s++;
      if (s != c) { for (int j = 0; j < 2 * m; j++) std::swap(a[s][j], a[c][j]); dt = sub(0, dt); }
      dt = mul(dt, a[c][c]);
      u64 f = inverse(a[c][c]);
      for (int j = 0; j < 2 * m; j++) a[c][j] = mul(a[c][j], f);
      for (int i = 0; i < m; i++)
        if (i != c && a[i][c]) {
          u64 e = a[i][c];
          for (int j = 0; j < 2 * m; j++) a[i][j] = sub(a[i][j], mul(e, a[c][j]));
        }
    }
    det = lift(dt);
    memset(inv, 0, sizeof inv);
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) inv[id[i]][id[j]] = (u32)a[i][m + j];
    nulls = 0;
    for (int k = 0; k < n; k++)
      if (!(base >> k & 1)) {
        u32* v = null_[nulls++];
        for (int i = 0; i < n; i++) {
          u64 s = 0;
          for (u32 x = g.row[k] & base; x; x &= x - 1) s += inv[i][__builtin_ctz(x)];
          v[i] = (u32)sub(0, s % P);
        }
        v[k] = 1;
      }
  }

  // What happens to (p, z, q) if a vertex with the set b of neighbors is added?
  // 'B': p+1, z-1, q+1 (b is not orthogonal to the null space); otherwise one eigenvalue more of the sign of
  // the Schur complement -b' B^-1 b: '+', '0' or '-'.
  char test(u32 b) const {
    for (int k = 0; k < nulls; k++) {
      u64 s = 0;
      for (u32 x = b; x; x &= x - 1) s += null_[k][__builtin_ctz(x)];
      if (s % P) return 'B';
    }
    u64 s = 0;
    for (u32 x = b & base; x; x &= x - 1) {
      const u32* v = inv[__builtin_ctz(x)];
      for (u32 y = b & base; y; y &= y - 1) s += v[__builtin_ctz(y)];
    }
    i64 D = lift(mul(residue(det), sub(0, s % P)));  // the minor of order |base| + 1
    if (D == 0) return '0';
    return (D > 0) == (det > 0) ? '+' : '-';
  }
  void change(char c) {
    if (c == 'B') p++, q++, z--;
    if (c == '+') p++;
    if (c == '0') z++;
    if (c == '-') q++;
  }
  int kAfter(char c) const { return k() + (c == '0' || c == '-'); }

  void add(u32 b) {
    change(test(b));
    g.add(b);
    setup();
  }
};

inline Form formOf(const Graph& g) {  // vertex by vertex
  Form f;
  f.setup();
  for (int i = 0; i < g.n; i++) f.add(g.row[i] & ((1u << i) - 1));
  return f;
}

// A second way to count the signs, used to check what was found: characteristic polynomial in integers
// (Faddeev-LeVerrier), then Descartes' rule of signs, which is exact because all roots are real.
inline void inertiaByPolynomial(const Graph& g, int& p, int& z, int& q) {
  typedef __int128 L;
  const int n = g.n;
  std::vector<std::vector<L>> M(n, std::vector<L>(n, 0));
  std::vector<L> c(n + 1, 0);
  c[0] = 1;
  for (int k = 1; k <= n; k++) {
    std::vector<std::vector<L>> T(n, std::vector<L>(n, 0));
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        for (u32 x = g.row[i]; x; x &= x - 1) T[i][j] += M[__builtin_ctz(x)][j];
        if (i == j) T[i][j] += c[k - 1];
      }
    M.swap(T);
    L tr = 0;
    for (int i = 0; i < n; i++)
      for (u32 x = g.row[i]; x; x &= x - 1) tr += M[__builtin_ctz(x)][i];
    c[k] = -tr / k;
  }
  int top = n;
  while (top > 0 && c[top] == 0) top--;
  z = n - top;
  p = 0;
  for (int k = 1, last = 1; k <= top; k++)
    if (c[k] != 0) {
      int s = c[k] > 0 ? 1 : -1;
      if (s != last) p++;
      last = s;
    }
  q = top - p;
}

// ---------------------------------------------------------------- canonical form
// Colors are refined until all vertices of one color have the same number of neighbors in every color; then the
// vertices of one color class are singled out one after the other. The smallest matrix at the leaves is the
// canonical form, and the number of leaves with this matrix is the number of automorphisms.
struct Canon {
  Graph g, best;
  bool have = false;
  u64 aut = 0;
  explicit Canon(const Graph& x) : g(x) {
    int col[MAXV] = {0};
    go(col);
  }
  void refine(int* col) {
    const int n = g.n;
    typedef unsigned __int128 K;
    while (true) {
      u32 cls[MAXV] = {0};
      int m = 0;
      for (int i = 0; i < n; i++) cls[col[i]] |= 1u << i, m = std::max(m, col[i] + 1);
      std::pair<K, int> key[MAXV];
      for (int i = 0; i < n; i++) {
        K k = col[i];
        for (int c = 0; c < m; c++) k = k * 32 + __builtin_popcount(g.row[i] & cls[c]);
        key[i] = {k, i};
      }
      if (m >= n) return;
      std::sort(key, key + n);
      int c = -1;
      for (int i = 0; i < n; i++) {
        if (i == 0 || key[i].first != key[i - 1].first) c++;
        col[key[i].second] = c;
      }
      if (c + 1 == m) return;
    }
  }
  void go(int* col) {
    const int n = g.n;
    refine(col);
    int size[MAXV] = {0}, cell = -1;
    for (int i = 0; i < n; i++) size[col[i]]++;
    for (int c = 0; c < n; c++)
      if (size[c] > 1 && (cell < 0 || size[c] < size[cell])) cell = c;
    if (cell < 0) {
      Graph h;
      h.n = n;
      for (int i = 0; i < n; i++)
        for (u32 x = g.row[i]; x; x &= x - 1) h.row[col[i]] |= 1u << col[__builtin_ctz(x)];
      int cmp = have ? memcmp(h.row, best.row, sizeof h.row) : -1;
      if (cmp < 0) best = h, aut = 0, have = true;
      if (cmp <= 0) aut++;
      return;
    }
    for (int i = 0; i < n; i++)
      if (col[i] == cell) {
        int next[MAXV];
        for (int j = 0; j < n; j++) next[j] = col[j] + (col[j] > cell || (col[j] == cell && j != i));
        go(next);
      }
  }
};
