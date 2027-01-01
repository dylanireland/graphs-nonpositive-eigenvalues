# Every graph on 22 vertices has at least six nonpositive eigenvalues

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

In 2013 Z. B. Charles, M. Farber, C. R. Johnson and L. Kennedy-Shaffer asked how large a graph can be if its adjacency matrix has only
a few eigenvalues that are zero or negative [1]. The paper in this repository, [paper.tex](paper.tex), answers the first case that
was open, and proves with it a conjecture of C. Elphick and P. Wocjan [2]. The proof uses a computer search. All programs are here.

The paper is on Hexagon: [hexagon:2612.07599](https://hexagonmath.org/2612.07599).

## The question

Take some points and connect some pairs of them by lines. This is a graph. Write down a square table with a 1 for every connected
pair and a 0 for every other pair. This table is the adjacency matrix of the graph. It has as many eigenvalues as the graph has
points, some of them positive, some negative, some perhaps zero, and their sum is always 0.

An example: five points in a circle, each connected with its two neighbors. The eigenvalues are

    2     0.618     0.618     -1.618     -1.618

Three are positive and two are not. Can a larger graph also have only two eigenvalues that are not positive? No: with six points there
are always at least three. In general, NPO(k) is the smallest number n such that every graph with n or more points has at least k
nonpositive eigenvalues. The authors of [1] found the first five values and wrote about the sixth: "we suspect that the exact value of
NPO(6) is 22".

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| NPO(k) | 1 | 3 | 6 | 10 | 16 | 22 (new) | 29 to 50, 29 by Lee [7] (see below) |

## The results

- NPO(6) = 22. In other words: a graph with five negative eigenvalues has at most 16 positive ones.
- There are exactly 28 graphs with 21 points and five nonpositive eigenvalues. They are in
  [results/order21.g6](results/order21.g6). Five of them were known from [1].
- NPO(7) is at most 63. This is good enough to complete the proof of a conjecture from 2017 [2]: a graph with n points has at most
  n - floor(8(n-1)/(n+8)) positive eigenvalues. A companion paper [6] improves the bound for NPO(7) to 50 with another method.
  After the first version of this paper S. Lee reported a computer proof of NPO(7) = 29 [7], presented there for further scrutiny. We have
  not checked it.
- The sixth largest eigenvalue of the Laplacian matrix of a graph with at least 22 points is at least as large as the 22nd largest
  number of neighbors of a point. The number 22 cannot be replaced by 21.

## The idea of the proof

Suppose that a graph with 22 points has only five nonpositive eigenvalues. Take a point v with the fewest neighbors. The points that are
not connected to v form a smaller graph H, and H has at most four nonpositive eigenvalues, because v contributes one of its own. All
such graphs H can be listed. There are 45750 with 7 to 15 points, and an estimate with mean values shows that H has at least 7
points. For each H the program adds v and then the neighbors of v one after the other. At every step it asks which connections of
the next point leave the number of nonpositive eigenvalues at five or below, and whether every point can still get enough neighbors.
No way leads to 22 points.

All signs are computed exactly. The program calculates modulo a prime number that is larger than twice every determinant that can
occur, so there are no rounding errors.

## Check it

The two Python programs need Python 3.8 or later and no other packages. The last line of each has to be CONFIRMED.

    python3 verify.py          (about half a minute)
    python3 second_check.py    (about half a minute)

The first one uses the method of the paper for the next smaller problem, NPO(5) = 16, from the beginning to the end, and tests the 28
graphs and the numbers in the proofs. The second one shares no code with it. It does one of the nine cases of the real search
completely (smallest number of neighbors 6) and shows that no point can be added to any of the 28 graphs.

The whole search is done by three C++ programs:

    sh programs/run_all.sh build 4

This makes the lists of the graphs H, tests the search program, and then searches the graphs with 22 and with 21 points. It uses 4
processes and needs about an hour of processor time in all. The expected output is in [results/output.txt](results/output.txt).

| Program | What it does |
| --- | --- |
| [programs/lists.cpp](programs/lists.cpp) | all graphs with at most k nonpositive eigenvalues; counts labeled graphs in two ways to see that none is missing |
| [programs/search.cpp](programs/search.cpp) | the search |
| [programs/classes.cpp](programs/classes.cpp) | sorts the graphs that were found into classes and checks that each was found exactly as often as it must be found |

A second set of programs is in the folder [second](second). It shares no code with the first one, makes the lists with the program
nauty by Brendan McKay and Adolfo Piperno, uses other rules in the search, and comes to the same results:

    sh second/run_second.sh build2 results/k4.g6 4

## The folder results

- k4.g6: the 45933 graphs with at most four nonpositive eigenvalues, in graph6 code
- order21.g6: the 28 graphs with 21 points and five nonpositive eigenvalues
- output.txt, output_second.txt: what the two sets of programs print

## Earlier work

- The function NPO, its values up to k = 5, the lower bound 22 and five of the 28 graphs are from Charles, Farber, Johnson and
  Kennedy-Shaffer [1].
- The conjecture on the number of positive eigenvalues is from Elphick and Wocjan [2]. By [1] it was known for graphs with up to 27
  points.
- Acevedo, Blekherman, Debus, Lee and Riener [3] noted in December 2026 that the case k = 6 was open.
- That NPO(k) grows faster than k^2 is due to Elphick, Kumar, Pragada and Spier [4].
- The graphs with four negative eigenvalues were listed before by H. Yorke [5], with the same numbers.

Later work, after the first version of this paper: S. Lee [7] (29 December 2026) also gave a computer proof of NPO(6) = 22, with a separate
program and a different division into cases. Another search there finds 28 graphs with 21 points, according to Lee the same as ours. Lee also gives a
graph with 37 points that shows that NPO(8) is at least 38.

How the work was made is stated in the Acknowledgments of the paper.

1. Z. B. Charles, M. Farber, C. R. Johnson and L. Kennedy-Shaffer, [Nonpositive eigenvalues of the adjacency matrix and lower bounds
   for Laplacian eigenvalues](https://arxiv.org/abs/1108.4810), *Discrete Mathematics* 313 (2013), 1441-1451.
2. C. Elphick and P. Wocjan, [An inertial lower bound for the chromatic number of a graph](https://doi.org/10.37236/6404),
   *Electronic Journal of Combinatorics* 24(1) (2017), P1.58.
3. J. Acevedo, G. Blekherman, S. Debus, S. Lee and C. Riener, [Eigenvalues of locally positive semidefinite matrices: Frames,
   Grassmannians, Graphs, and the GTZ Conjecture](https://arxiv.org/abs/2612.26932), preprint, December 2026.
4. C. Elphick, H. Kumar, S. Pragada and T. J. Spier, [Resolution of a problem of Mohar on non-positive
   inertia](https://arxiv.org/abs/2609.06319), preprint, September 2026.
5. H. Yorke, Reduced graphs with four negative eigenvalues have at most thirty vertices, manuscript, October 2026, in the repository
   [valyuAI/research](https://github.com/valyuAI/research).
6. D. Ireland, Graphs with few negative eigenvalues, companion paper, December 2026, in the repository
   [positive-eigenvalues-inequality](https://github.com/dylanireland/positive-eigenvalues-inequality).
7. S. Lee, [Nonpositive eigenvalues of graphs](https://github.com/TheNitromeFan/npo), notes and programs, 29 December 2026.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
