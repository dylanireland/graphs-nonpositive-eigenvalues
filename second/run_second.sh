#!/bin/sh
# The second program, without shared code. usage: sh run_second.sh OUTPUT_FOLDER LIST.g6 [PROCESSES] [STEPS]
# LIST.g6 is the list k4.g6 made by programs/lists.cpp. STEPS is any of: lists 22 21 (default: all three).
# The step lists needs the programs geng, shortg and labelg of nauty (https://pallini.di.uniroma1.it/): it makes the list of all
# graphs with 6 to 15 vertices and at most 4 nonpositive eigenvalues again and compares the canonical forms.
set -e
D=$(cd "$(dirname "$0")" && pwd); O=$1; PROC=${3:-2}; STEPS=${4:-lists 22 21}
[ -s "$2" ] || { sed -n '2,5p' "$0"; exit 1; }
LIST=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
mkdir -p "$O"; cd "$O"
for p in extend search2; do ${CXX:-clang++} -O3 -march=native -std=c++17 -o $p "$D/$p.cpp"; done
for s in $STEPS; do case $s in
lists)
  for n in 6 7 8 9; do geng -q $n | ./extend f | labelg -q | sort > l$n.g6; done
  for n in 10 11 12 13 14 15 16; do ./extend e < l$((n-1)).g6 | shortg -q | labelg -q | sort > l$n.g6; done
  wc -l l?.g6 l1?.g6
  cat l?.g6 l1?.g6 | sort > second.g6
  grep '^[E-N]' "$LIST" | labelg -q | sort > first.g6   # E, ..., N: 6 to 15 vertices
  cmp first.g6 second.g6 && echo "the two lists are equal: $(wc -l < second.g6) graphs with 6 to 15 vertices" ;;
*)
  N=$s; mkdir -p s$N
  for t in 15:1 14:4 13:8 12:8 11:8 10:8 9:8 8:4 7:2; do h=${t%:*}; m=${t#*:}; i=0; while [ $i -lt $m ]; do echo $h $i $m; i=$((i+1)); done; done |
    xargs -P $PROC -L 1 sh -c 'f=s'$N'/$0_$1; [ -s $f ] || { ./search2 '$N' $0 $1 $2 < "'"$LIST"'" > $f.part && mv $f.part $f; }'
  cat s$N/*_* | grep '^N=' | sed 's/[=:;,]/ /g' | awk '{for (i = 1; i <= NF; i++) {
      if ($i == "h") h = $(i+1); if ($i == "H" && $(i-1) == "graphs") g[h] += $(i-2); if ($i == "singular") a[h] += $(i-3); if ($i == "roots") r[h] += $(i-1);
      if ($i == "general") s[h] += $(i-1); if ($i == "nodes" && $(i-1) != "general") n[h] += $(i-1); if ($i == "found") f[h] += $(i+1) } }
    END { for (h = 7; h <= 15; h++) { printf "N='$N' h=%d d=%d: %d graphs H (%d singular or with k(H) < 4), %d roots, %d general nodes, %d nodes, found %d\n", h, '$N'-1-h, g[h], a[h], r[h], s[h], n[h], f[h]; t += f[h]; c += g[h] }
      printf "N='$N': %d graphs H, %d solutions\n", c, t }'
  cat s$N/*_* | grep '^G ' | sed 's/.* //' > solutions$N.g6 || true
  : > classes$N.g6; [ -s solutions$N.g6 ] && shortg -q < solutions$N.g6 | labelg -q | sort > classes$N.g6
  echo "N=$N: $(($(wc -l < classes$N.g6))) classes" ;;
esac; done
