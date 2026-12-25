#!/bin/sh
# Repeats the computer proof. usage: sh run_all.sh OUTPUT_FOLDER [PROCESSES] [STEPS]
# STEPS is any of: lists test 22 21 (default: all four). Finished parts are kept, so an interrupted run can be started again.
# Needs a C++17 compiler (CXX, default clang++). About an hour of processor time in all, less than a minute for the first two steps.
set -e
D=$(cd "$(dirname "$0")" && pwd); O=$1; PROC=${2:-2}; STEPS=${3:-lists test 22 21}
[ -n "$O" ] || { sed -n '2,4p' "$0"; exit 1; }
mkdir -p "$O"; cd "$O"
for p in lists search classes; do ${CXX:-clang++} -O3 -march=native -std=c++17 -o $p "$D/$p.cpp"; done
for s in $STEPS; do case $s in
lists)  # all graphs with at most 3 and at most 4 nonpositive eigenvalues
  ./lists 3 k3.g6 > lists3.txt; ./lists 4 k4.g6 > lists4.txt; tail -n 1 lists3.txt lists4.txt ;;
test)   # with K = 4 the search must give exactly the lists of k4.g6
  for N in 6 7 8 9 10 11 12 13 14 15 16; do
    h=1; while [ $h -lt $N ] && [ $h -le 9 ]; do ./search 4 $N $h < k3.g6; h=$((h+1)); done > test$N.txt
    ./classes 4 $N k4.g6 < test$N.txt | tail -n 1; rm test$N.txt
  done ;;
*)      # the search with N = $s vertices and K = 5
  N=$s; mkdir -p r$N
  for t in 15:1 14:4 13:8 12:8 11:8 10:8 9:16 8:16 7:8; do h=${t%:*}; m=${t#*:}; i=0; while [ $i -lt $m ]; do echo $h $i $m; i=$((i+1)); done; done |
    xargs -P $PROC -L 1 sh -c 'f=r'$N'/$0_$1; [ -s $f ] || { ./search 5 '$N' $0 $1 $2 < k4.g6 > $f.part && mv $f.part $f; }'
  cat r$N/*_* | grep '^K=' | sed 's/[=:;,]/ /g' | awk '{for (i = 1; i <= NF; i++) {
      if ($i == "h") h = $(i+1); if ($i == "H") g[h] += $(i-2); if ($i == "nonsingular") a[h] += $(i-3); if ($i == "roots") r[h] += $(i-1);
      if ($i == "general") s[h] += $(i-1); if ($i == "nodes" && $(i-1) != "general") n[h] += $(i-1); if ($i == "found") f[h] += $(i+1) } }
    END { for (h = 7; h <= 15; h++) { printf "N='$N' h=%d d=%d: %d graphs H (%d nonsingular with k = 4), %d roots, %d general nodes, %d nodes, found %d\n", h, '$N'-1-h, g[h], a[h], r[h], s[h], n[h], f[h]; t += f[h]; c += g[h] }
      printf "N='$N': %d graphs H, %d solutions\n", c, t }'
  cat r$N/*_* | grep '^G ' > found$N.txt || true
  ./classes 5 $N < found$N.txt > classes$N.txt; tail -n 1 classes$N.txt ;;
esac; done
