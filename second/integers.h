// integers.h: graph6, signs of the eigenvalues, determinants and adjugates in whole numbers. Used by extend.cpp and search2.cpp.
// Shares no code with the programs in the folder programs.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using std::vector;

typedef uint32_t U;
typedef int64_t I;
typedef __int128 W;
typedef vector<U> Rows;            // adjacency matrix: bit j of entry i
typedef vector<vector<I>> Matrix;

inline Rows decode(const std::string& s) {
  const int n = s[0] - 63;
  Rows g(n, 0);
  int bit = 0;
  for (int j = 1; j < n; j++)
    for (int i = 0; i < j; i++, bit++)
      if ((s[1 + bit / 6] - 63) & (32 >> bit % 6)) g[i] |= 1u << j, g[j] |= 1u << i;
  return g;
}

inline std::string encode(const Rows& g) {
  const int n = g.size();
  std::string s(1, char(63 + n));
  int value = 0, count = 0;
  for (int j = 1; j < n; j++)
    for (int i = 0; i < j; i++) {
      value = 2 * value + (g[i] >> j & 1);
      if (++count % 6 == 0) s += char(63 + value), value = 0;
    }
  if (count % 6) s += char(63 + (value << (6 - count % 6)));
  return s;
}

inline Rows withVertex(Rows g, U b) {  // a new vertex with the set b of neighbors
  const int n = g.size();
  for (int i = 0; i < n; i++)
    if (b >> i & 1) g[i] |= 1u << n;
  g.push_back(b);
  return g;
}

struct Signs { int plus, zero, minus; };

// Characteristic polynomial by the method of Faddeev and LeVerrier. All roots are real, so by Descartes' rule the number
// of sign changes of its coefficients is the number of positive roots.
inline Signs signs(const Rows& g) {
  const int n = g.size();
  vector<vector<W>> M(n, vector<W>(n, 0));
  vector<W> c(n + 1, 0);
  c[0] = 1;
  for (int k = 1; k <= n; k++) {
    vector<vector<W>> T(n, vector<W>(n, 0));
    for (int i = 0; i < n; i++) {
      for (U x = g[i]; x; x &= x - 1)
        for (int j = 0; j < n; j++) T[i][j] += M[__builtin_ctz(x)][j];
      T[i][i] += c[k - 1];
    }
    M.swap(T);
    W trace = 0;
    for (int i = 0; i < n; i++)
      for (U x = g[i]; x; x &= x - 1) trace += M[__builtin_ctz(x)][i];
    c[k] = -trace / k;
  }
  int rank = n;
  while (rank > 0 && c[rank] == 0) rank--;
  int changes = 0, last = 1;
  for (int k = 1; k <= rank; k++)
    if (c[k] != 0) {
      const int s = c[k] > 0 ? 1 : -1;
      changes += s != last;
      last = s;
    }
  return {changes, n - rank, rank - changes};
}

// Elimination without fractions (Bareiss, Jordan). Returns det M and the adjugate det(M) M^-1; det M must not be 0,
// otherwise the result is 0. The numbers that occur are minors of M; for 0/1 matrices of order at most 22 they are below 1.1e9.
inline I adjugate(const Matrix& M, Matrix& adj) {
  const int n = M.size();
  vector<vector<W>> a(n, vector<W>(2 * n, 0));
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < n; j++) a[i][j] = M[i][j];
    a[i][n + i] = 1;
  }
  W before = 1;
  int sign = 1;
  for (int c = 0; c < n; c++) {
    int p = c;
    while (p < n && a[p][c] == 0) p++;
    if (p == n) return 0;
    if (p != c) std::swap(a[p], a[c]), sign = -sign;
    for (int i = 0; i < n; i++)
      if (i != c) {
        const W f = a[i][c];
        for (int j = 0; j < 2 * n; j++) a[i][j] = (a[c][c] * a[i][j] - f * a[c][j]) / before;
      }
    before = a[c][c];
  }
  adj.assign(n, vector<I>(n));
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) adj[i][j] = (I)(sign * a[i][n + j]);
  return sign * (I)before;
}

inline Matrix part(const Rows& g, const vector<int>& set) {  // principal submatrix
  Matrix M(set.size(), vector<I>(set.size()));
  for (size_t i = 0; i < set.size(); i++)
    for (size_t j = 0; j < set.size(); j++) M[i][j] = g[set[i]] >> set[j] & 1;
  return M;
}
