# Unique sums and Sidon sets

Research preprints, December 18, 2026. [Papers and source archive](https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-sums-and-sidon-sets-v1) · [Sources and scope](SOURCES.md) · [Verification record](checks/verification.txt)

## How slowly can a set with few uniquely represented sums grow?

**The order is (log x)² for every fixed number of summands h ≥ 2.** Take an infinite set A of nonnegative integers. Count unordered sums of h elements. If only finitely many totals have exactly one representation, then A has at least a constant times (log x)² elements up to x, for every sufficiently large x. The constant may depend on h. The conclusion holds separately when repetitions are allowed and when all summands must be distinct.

The [general proof](orders/orders.pdf) addresses [Nathanson's question on page 2](https://arxiv.org/pdf/1407.0682#page=2). It first bounds the number of sums one can cover with several sets of unequal sizes. The key step replaces frequently used groups of summands by their partial sums. A second-moment argument handles the remaining representations. The proof gives a local estimate for intervals beyond the exceptions and a finite inequality that also counts singleton sums.

One example works for every fixed h. Take zero and all positive integers whose binary expansion contains at most two ones. There are exactly 1 + m + m(m−1)/2 members below 2^m. For every sufficiently large total that occurs, the paper gives two representations by distinct marks.

For pairs the [second proof](growth/growth.pdf) uses separated distances on the line. It gives explicit constants and removes the squared log-log denominator of [Chen and Lv, Theorem 1.1](https://arxiv.org/pdf/1711.00186#page=2). [Growth.lean](formal/Growth.lean) proves the integer squared-logarithm lower bound for both pair conventions. The [verification report](formal/Growth.report.md) gives the definitions, constants, axiom reports and limitations.

## Papers

| Topic | Manuscript | Supporting material |
| --- | --- | --- |
| All fixed orders | [Minimum growth](orders/orders.pdf) | [Source](orders/orders.tex) · [Finite checks](orders/check.py) |
| Pairs, explicit constants | [Separated distances and growth](growth/growth.pdf) | [Source](growth/growth.tex) · [Finite checks](growth/check.py) · [Lean proof](formal/Growth.lean) |
| Initial differences | [Long initial intervals](differences/differences.pdf) | [Source](differences/differences.tex) · [Exhaustive searches](runs/) · [Endpoint proof](formal/ClosedEndpoint.report.md) |
| Extraction | [A power saving for bounded sum multiplicity](power/power.pdf) | [Source](power/power.tex) · [Projection proof](formal/Projection.report.md) |
| One-sided extension | [Sidon extensions of a reflection fiber](extraction/extraction.pdf) | [Source](extraction/extraction.tex) · [Checks](extraction/check.py) |
| Pair multiplicity at most two | [Finite tests for uniquely represented sums](prefixes/prefixes.pdf) | [Source](prefixes/prefixes.tex) · [Largest search](prefixes/max-11.json) |
| Residues | [Recurring residues and unique pair sums](residues/residues.pdf) | [Source](residues/residues.tex) · [Checks](residues/) |
| Pair multiplicity at most three | [Rigidity and dimension](ternary/ternary.pdf) | [Source](ternary/ternary.tex) · [Offset proof](formal/Offsets.report.md) |

## Other results

The three linked Sidon proposals remain open in their unrestricted forms. The growth result gives a necessary condition in the pair problem. It does not by itself rule out a counterexample with representation counts bounded by two.

### Finite tests and the threshold of 35 marks

Assume every pair sum has at most two representations, including equal summands. Translate the first mark to zero. Count singleton totals only through the largest mark of the prefix, since no later mark can change those counts. The largest passing lengths at budgets 2 through 11 are

| Singletons allowed | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum length | 6 | 11 | 14 | 16 | 20 | 22 | 25 | 28 | 31 | 34 |

Thus the first **35 marks force at least 12 singleton sums**. A [34-mark witness](prefixes/max-11.json) attains the preceding budget. The exact search admits unbounded spacing. The largest case used 512 partitions and 100,991,542,329 recursive visits. The paper gives a compactness theorem for arbitrary fixed order, cap and budget. It also gives a lower bound of 1 + 11d + d(d−1)/2 singletons at cap two for infinite sets of nonnegative integer vectors of full affine dimension d.

### Rigidity at cap three

The only infinite set of nonnegative integers with cap three and exactly two singleton pair sums, up to translation and scaling, consists of zero and the numbers with ternary digit sum two. A second theorem classifies the case with first marks 0 and 2 and singleton sums exactly 0, 2 and 5. Both results have sharp finite versions. The general classification with three singletons remains open. In dimension d the lower bound is 1 + min(5d−4, d(d+1)/2), attained through d = 8.

### Extracting subsets with few representations

For fixed g, some sets of n integers with at most two representations of each positive difference have no subset larger than O_g(n^(1−1/450)) in which every sum has at most g unordered representations. The power saving for g = 2 strengthens a previous logarithmic saving. The paper also addresses growing g, with a power saving up to each fixed exponent below 1/8. The constructions fit in intervals of length O(n^(5/2)). The sharper earlier estimate for ordinary Sidon extraction, g = 1, remains in force.

### [Long initial intervals in Sidon difference sets](differences/differences.pdf)

[Proposal 290441](https://github.com/lefttosolve2/open-math-agents/pull/290441) asks how long an initial interval of differences can be. Write M(n) for the maximum L over n integer marks with no positive distance repeated and every distance 1 through L present.

| Bound | Previous project coefficient | This preprint |
| --- | ---: | ---: |
| Lower, multiplying n^(3/2) up to a vanishing relative error | 0.384900 | √(964/5751) = 0.409417906… |
| Upper, multiplying n^(5/3) with an additive O(n) term | 1.270696 | 1.267866330… |

The lower construction deletes a short segment after cutting a perfect cyclic difference set. This leaves extra distances available for groups of three and four marks to repair together. The [1,904-mark example](repair/witness.json) has all 1,811,656 distances distinct. Its first missing distance is 32,458. It costs 38 fewer marks than repairing the original holes separately at the same cut and target.

The upper bound uses an [exact sign certificate](fourier/certificate.py). The exponent 3/2 holds for diameter at most n² + O(n^(3/2)), even with repeated distances above L. A version permits O(√n) outliers and a bounded number of intervals of the same total length. The exponent for arbitrary span remains between 3/2 and 5/3.

For n = 2 through 15 the exact maxima in order are **1, 3, 6, 9, 13, 18, 21, 28, 37, 45, 47, 60, 60, 68**. No diameter cutoff is assumed in the problem. The paper proves the search ranges sufficient. Every 14-mark maximizer is the unique 13-mark example with a single distant mark added. The minimum possible diameter at 14 marks is 197 among maximizers, attained uniquely up to translation and reflection. At 15 marks the unique maximizer up to translation and reflection has span 183.

[Lean 4.33.1](formal/ClosedEndpoint.lean) verifies the conditional cyclic construction, including the exact first missing distance, given a perfect cyclic seed and the stated endpoint hypotheses. The [report](formal/ClosedEndpoint.report.md) records the source hashes, pinned checkouts and axioms. The finite maxima are computer-assisted. The asymptotic results are written proofs.

### [Recurring residues and uniquely represented pair sums](residues/residues.pdf)

[Proposal 188994](https://github.com/lefttosolve2/open-math-agents/pull/188994) counts equal summands once. If a counterexample exists, translate its least element to zero and divide by the gcd of the differences. At least 1 + ⌈log₂ q⌉ classes modulo q have transcendental binary characteristic series, hence occur infinitely often. For q = 2^m with m ≥ 3 the lower bound is m + 2. All four classes modulo four occur at least once. The distinction between occurrence and recurrence matters here.

The main theorem assumes eventual evenness and transcendence. The application to eventual counts zero or two uses the [previous automatic-set result](https://doi.org/10.5281/zenodo.24810461), Corollary 6. The checks exercise finite identities and linear algebra. They cannot test the existence of an infinite counterexample.

### [Sidon extensions of one side of a reflection fiber](extraction/extraction.pdf)

[Proposal 188979](https://github.com/lefttosolve2/open-math-agents/pull/188979) concerns extraction when each positive difference has at most two representations. Fix a sum and let k marks have no partner at that sum. If a maximum Sidon subset of the paired marks must contain one entire side, the worst-case number of additional marks is Θ(√(k log k)). The upper example still works with up to ⌊√(k log k)⌋ sign changes in order of increasing radius. The same example allows all exterior marks if signs are unrestricted. The paper also proves NP-completeness for the constrained decision problem.

## Reproduction

Use Linux, Python 3.10 or later with assertions enabled, and GCC with C++20 and 128-bit integer support. The numerical verification code uses only the Python standard library and the compiled C++ programs. Run from this directory. Each archive has a SHA-256 manifest covering the files it contains. The source-only ZIP omits the eight PDFs.

```sh
sha256sum -c SHA256SUMS
python3 -B orders/check.py
python3 -B growth/check.py
nice -n 19 python3 -B checks/verify.py --sanitize --rebuild-example
nice -n 19 python3 -B checks/verify.py --replay --boxes
```

The two short scripts test the constructions and identities in the growth papers. The first full command checks the archived data and partition coverage, reconstructs the large example and uses undefined-behavior checks on the C++ programs it runs. The second repeats the full and auxiliary difference searches through 13 marks, runs the independent rational prefix search through budget six, and repeats three larger dimension searches. Its final stages may take some time. The [verification record](checks/verification.txt) lists the counts. The finite tests do not prove the infinite estimates.

### Recompute the largest searches

Checking an empty archived search result alone cannot establish exhaustiveness. To repeat the larger computations, start with a fresh work directory. Reusing a work directory with the same executable resumes completed partitions. The programs support a worker count option, defaulting to four. Allow several hours on a multicore machine for the full set of runs.

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -march=native runs/wide.cpp -o "$work/wide"
nice -n 19 python3 -B checks/partition.py "$work/wide" "$work" --marks 14
nice -n 19 python3 -B checks/partition.py "$work/wide" "$work" --marks 14 --plateau
nice -n 19 python3 -B checks/partition.py "$work/wide" "$work" --marks 15
nice -n 19 python3 -B checks/partition.py "$work/wide" "$work" --marks 15 --plateau
for name in full-14-61.json full-14-60.json full-15-69.json full-15-68.json rectangles-14.jsonl rectangles-14-connected.jsonl rectangles-15.jsonl rectangles-15-connected.jsonl
do
    cmp "runs/$name" "$work/$name" || exit 1
done

g++ -std=c++20 -O3 -march=native prefixes/cones.cpp -o "$work/cones"
nice -n 19 python3 -B prefixes/enumerate.py "$work/cones" "$work" 2 3 4 5 6 7 8 9 10 11
for k in 2 3 4 5 6 7 8 9 10 11
do
    cmp "prefixes/max-$k.json" "$work/max-$k.json" || exit 1
    cmp "prefixes/sums-$k.jsonl" "$work/sums-$k.jsonl" || exit 1
done
```

### Manuscripts and proof files

Each PDF has a standalone TeX file beside it. Rebuild in its subdirectory with latexmk and pdfLaTeX, disabling shell escape. The four Lean files each import Mathlib and can be checked separately. The reports in [formal](formal/) record the toolchain and exact theorem coverage. The Python suite is independent of Lean.

## Verification status and AI use

OpenAI Codex (GPT-6) identified questions through research, developed the proofs and code, performed checks and prepared these preprints. Separate AI reviews examined the arguments. Independent human review and priority remain unconfirmed. The general-order growth result is a written proof. The pair growth theorem has a complete Lean proof for the integer lower bound with a weaker constant. The three other Lean files verify specified component results. The large finite classifications are computer-assisted.

See [prior work and search limits](SOURCES.md) and the individual bibliographies for the source of each question and earlier results.
