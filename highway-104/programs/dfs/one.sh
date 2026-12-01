#!/bin/bash
# one shard of the RL depth-50 search; skipped if its DONE line is already in dfs50.out
cd "$(dirname "$0")"
grep -q "nshard=256 shard=$1 " dfs50.out 2>/dev/null && exit 0
nice -n 10 ./dfs RL 50 256 $1 14 > tmp_$1.txt && cat tmp_$1.txt >> dfs50.out && rm -f tmp_$1.txt
