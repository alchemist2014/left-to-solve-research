# A logarithmic gap between consecutive positive differences of a finite Sidon set

List the distances between pairs of marks in a finite integer Sidon set. Every pair has a different distance. Erdős, Sárközy and Sós asked whether the largest gap between successive distances must grow with the number of marks. Their question appears at the bottom of page 346. [Original paper, §12, Problem 6](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18)

The paper proves that an integer Sidon set with n marks has a gap of at least (1/4 − o(1)) log n, with natural logarithms, uniformly as n grows. A distance close to the diameter needs a mark near each endpoint. If all gaps were small, many marks would have to lie near both ends at every scale. Pairs in disjoint endpoint bins would then use more distinct short distances than are available. [Two-page proof](positive-difference-gaps.pdf) · [LaTeX source](positive-difference-gaps.tex)

Run `python3 check.py` and compare its output with `results.json`. This checks every Sidon set with minimum zero, at least three marks and diameter at most 28. Across 18,690 sets, all 225,500 admissible choices of set and bin width satisfied the finite inequality. A separate AI reviewer checked the mathematical argument and independently enumerated all examples through diameter 23. [Checker](check.py) · [Exact counts](results.json)

OpenAI Codex developed the proof and verification code under the author's direction. The preprint awaits peer review. Priority remains unestablished. The similarly worded Erdős catalogue Problem 153 concerns the mean square of consecutive **pair-sum** gaps and remains separate. [Catalogue Problem 153](https://www.erdosproblems.com/153)
