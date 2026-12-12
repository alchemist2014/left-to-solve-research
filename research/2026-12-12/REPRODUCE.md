# Reproducing the checks

From this directory run `sha256sum -c SHA256SUMS`. Run each block in a separate shell with this directory as the working directory. Use Bash with the `pipefail` option enabled.

## Graph results

The main program [cycles.cpp](erdos-graphs/orders/cycles.cpp) supports the default orders through 16 and separate arguments 17 and 18. The prerequisites are in [the proof](erdos-graphs/orders/ORDERS.md), including the incidence lemmas. The [independent instructions](erdos-graphs/orders/independent/README.md) cover the second set of programs. Higher orders use different reductions and intermediate counts in the two implementations. All final unresolved counts are zero. These are finite C++17 checks, using GCC integer bit operations.

~~~sh
cd erdos-graphs/orders
g++ -std=c++17 -O3 rows.cpp -o /tmp/lts-check-rows
g++ -std=c++17 -O3 cycles.cpp -o /tmp/lts-check-cycles
g++ -std=c++17 -O3 eight.cpp -o /tmp/lts-check-eight
nice -n 19 /tmp/lts-check-rows | diff -u rows.log -
nice -n 19 /tmp/lts-check-cycles | diff -u cycles.log -
nice -n 19 /tmp/lts-check-cycles 17 | diff -u seventeen.log -
nice -n 19 /tmp/lts-check-eight | diff -u eight.log -
nice -n 19 /tmp/lts-check-cycles 18 | diff -u eighteen.log -
cd ..
g++ -std=c++17 -O3 verify_642.cpp -o /tmp/lts-small-graphs
/tmp/lts-small-graphs | diff -u verification.txt -
python3 -B check_families.py | diff -u family-checks.txt -
~~~

No conclusion at order 19 has been verified. A continuation would need to handle exterior components of size nine on a ten-cycle, determine whether covers of size eight still suffice, and update both checker implementations. The present programs have fixed array bounds and deliberately stop at eighteen.

## Arithmetic checks

Run these from the root of this update with Python 3.10 or later. The Python programs use the standard library. For the two earlier assertion-based checks leave Python optimization off.

~~~sh
python3 -B oeis/remainders.py | diff -u oeis/remainders.log -
python3 -B oeis/extra/verify.py | diff -u oeis/extra/verify.log -
python3 -B erdos-extra/check.py | diff -u erdos-extra/check.log -
python3 -B erdos-sequences/check.py | diff -u erdos-sequences/check.log -
python3 -B erdos-sequences/averaged.py | diff -u erdos-sequences/averaged.log -
python3 -B erdos-sequences/check_intervals.py | diff -u erdos-sequences/intervals.log -
~~~

[Lean verification](lean/README.md) records the checked theorem names, environment and axiom report.
