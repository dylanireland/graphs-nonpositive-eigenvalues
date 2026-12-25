// extend.cpp: graphs with at most 4 nonpositive eigenvalues, in whole numbers. graph6 from standard input to standard output.
//   extend f : keeps the graphs with k <= 4            extend e : all graphs with one more vertex and k <= 4 (with copies)
#include "integers.h"

int main(int argc, char** argv) {
  const bool more = argc > 1 && argv[1][0] == 'e';
  std::string s;
  while (std::getline(std::cin, s)) {
    const Rows g = decode(s);
    const int n = g.size();
    const Signs t = signs(g);
    const int k = t.zero + t.minus;
    if (!more) {
      if (k <= 4) puts(s.c_str());
      continue;
    }
    if (k > 4) return 1;
    vector<int> all(n);
    for (int i = 0; i < n; i++) all[i] = i;
    Matrix A;
    const I D = t.zero ? 0 : adjugate(part(g, all), A);
    for (U b = 0; b < (1u << n); b++) {
      bool good = k < 4;                  // one vertex raises k by at most 1
      if (!good && D) {                   // the Schur complement -b' A b / D has to be positive
        I v = 0;
        for (U x = b; x; x &= x - 1)
          for (U y = b; y; y &= y - 1) v += A[__builtin_ctz(x)][__builtin_ctz(y)];
        good = v != 0 && (v < 0) == (D > 0);
      } else if (!good) {
        const Signs u = signs(withVertex(g, b));
        good = u.zero + u.minus <= 4;
      }
      if (good) puts(encode(withVertex(g, b)).c_str());
    }
  }
}
