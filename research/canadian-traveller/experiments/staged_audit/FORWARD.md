# Optional forward replay of the 250 m result

Run from the project root with Python 3.11 or later, g++ with C++17 support, and the validated replacement index from the shared study. Set `SRC` to the directory containing these three source files. The default index is `experiments/local/shared-audit/index.txt`. Both commands also accept `--index PATH`.

```bash
set -e
SRC=experiments/staged_audit
WORK=$(mktemp -d)
nice -n 19 g++ -I. -std=c++17 -O3 -DNDEBUG -Wall -Wextra -Wpedantic \
    "$SRC/forward_prices.cpp" -o "$WORK/forward_prices"
nice -n 19 python3 -OB -m experiments.staged_audit.forward_paths
nice -n 19 python3 -OB -m experiments.staged_audit.forward_check --checker "$WORK/forward_prices"
```

Both scripts check the archived file hashes, then compute with the individual claims or routes. A different input requires a new pinned list. The first script scans every physical segment on the archived routes. It checks the 3,660 baseline paths, the independent plans and the 3,828 overrides in each nested family. The two reported pairs should be (3, 18/17) and (9, 197/188).

The second script rederives the proof arithmetic and checks all needed prices. It checks the 99 directional claims at zero, the seven allowance trees and the constant chain prices that cover allowances 8 through 25. This gives 2,820 claims for the independent minima. It then checks 3,266 claims for the additive obstruction and 1,058 for the joint obstruction, including its first-list restriction. The smallest strictly positive margins should be 44,128 and 687,961.

The C++ program processes forward labels in increasing price. It computes the late suffix directly from arrival time and reversal permissions and greedily packs intervals from the exit. For a compulsory chain it may charge the required minimum depth even on an earlier crossing. This relaxation keeps every legitimate path. For each number of waivers on a crossing, remove that many largest tolls. At a fixed vertex, used waiver count and compulsory-chain mask, an earlier prefix at no greater price can use the same suffix without any larger charge. This justifies retaining only strict arrival improvements as labels are removed from the queue. A cheaper arrival at the destination with all compulsory chains visited rejects a claim.

The alternative check shares the pinned replacement distances, physical segment data, C++ index reader and archived certificates with the main replay. It independently recomputes the path and pricing logic. Use the main raw-map replay to validate the shared input.
