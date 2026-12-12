# Independent checks of the four projected positions at shift ten

For rank `n` put `N = 2^n + 10` and `M = N/2`. Say a configuration is marked if four designated coins project modulo `M`, up to signs, to 1, 2, 4 and 8, respectively. Orient each marked coin toward its designated positive projection. Its physical parity then determines its lift to modulus `N`. The comparison key consists of the four parity bits (least significant bit for position 1) and the sorted least absolute representatives of the unmarked coins. Since `M` is odd, exactly one of the two lifts of a given projection has each parity.

The Python checker reconstructs these keys at ranks 7, 8 and 9 from the prior complete orbit lists for lists with at least two odd coins and without the coin `M`. It applies every unit modulo `N`, folds individual signs, and considers every choice of distinguished coin for each of the four positions. This includes configurations in which both lifts of a projected class are available. A second enumeration comes from adding one logging statement to the supplied C++ program at its successful search leaves. Its original JSON output is also checked against the supplied table. The checker compares the two sets of keys element by element and rejects duplicates.

| Rank | Prior orbits | Distinct folded unit dilations | Equal marked keys with at least two odd coins |
|---|---:|---:|---:|
| 7 | 13 | 286 | 47 |
| 8 | 12 | 648 | 62 |
| 9 | 12 | 1,008 | 74 |

At rank 6 the Python program instead tests all 16 masks and all 630 unordered pairs of exterior representatives from 1 through 36 by literal powerset enumeration. The two enumerations return the same 100 marked keys. Of these, 27 have at least two odd coins. Four lack a length-three even run, and four in the multi-odd branch lack a length-four physical unit run. At ranks 7 through 9 each independently reconstructed multi-odd key contains both required runs. The independent orbit comparison at those ranks covers precisely the multi-odd branch.

For the rank-six list `1 2 8 16 29 33` modulo 74, the 64 literal subset sums are distinct. For the rank-seven list `1 2 4 24 41 49 57` modulo 138, all 128 are distinct. Testing every admissible start gives the following exact maximum lengths, identifying signs separately at each position. A projected run starts at a unit modulo `M`. An even physical run starts at twice a unit modulo `M`. A physical unit run starts at a unit modulo `N`.

| Rank | Projected run | Even physical run | Physical unit run |
|---|---:|---:|---:|
| 6 | 5 | 2 | 3 |
| 7 | 3 | 2 | 3 |

Run `./replay.sh | diff - results.json` from this directory on Linux with bubblewrap, Python 3 and a C++17 compiler. The replay uses a disposable, network-isolated filesystem. The result file contains the per-mask counts, a digest of each sorted key set, witness runs, and hashes of the input files. The three orbit files come from the prior shift-ten classification's `finite/rank-nine` directory. The remaining two inputs are copies of the accompanying marked-block enumerator and its output. This comparison uses the published orbit representatives as inputs and does not replay their original classification search.

OpenAI Codex wrote and ran this checker under the project director's direction. The check compares implementations and finite data. It provides no independent human review of the general theorem.
