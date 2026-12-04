# Binary four-state census at representation cap three

For an infinite set of nonnegative integers recognized by a binary DFA with at most four reachable states after the leading one, an eventual bound of three unordered representations forces infinitely many singleton sums. Equal summands count, and membership of zero is free. Among 528 quadratic-growth sets, exactly 117 have eventual cap at most three. Seven of these have early sums with at least four representations. [Proof and scope](census.md) · [Independent verification and full eventual census](audit.md) · [All 528 certificates](results.json)

This computational supplement accompanies the published paper on automatic sets at cap two. The four-state restriction belongs to this supplement. The original research articles, their archives and their release tags remain independently accessible. [Automatic unique pair sums, version 1](https://github.com/alchemist2014/left-to-solve-research/releases/tag/automatic-unique-pair-sums-v1) · [Original paper and data](https://doi.org/10.5281/zenodo.24787346) · [Automatic growth theorem](https://doi.org/10.5281/zenodo.24779915)

To replay the census, use a C++17 compiler and Python 3. The first independent output starts with one row for each DFA size, followed by the 264 binary-language signatures. The second verifier checks that these languages with their two zero choices give exactly the complete list in the discovery program.

~~~sh
python3 -B check.py | cmp - results.json
c++ -O2 -std=c++17 independent_languages.cpp -o /tmp/replay-automatic-four-state
/tmp/replay-automatic-four-state | cmp - independent_languages.txt
python3 -B independent_rays.py | cmp - independent_rays.json
python3 -B forward_eventual.py | cmp - forward_eventual.json
~~~

The author directed the project. OpenAI Codex developed the proofs, census and independent implementations. The two additive transducers operate in opposite digit directions. The mathematical scope is confined to the binary state bound above. [License](../../LICENSE)
