# Isolated elements of sumsets with a small collision energy

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Exact results](results.json) · [Independent checker output](audit.json)

For each positive integer d, count the sums s in A+A for which neither s−d nor s+d occurs. If A has n integer elements and the total number of unordered collisions between pair-sum representations is o(n²), then at least (1/16−o(1))n² sums are isolated at step d, uniformly over d. The estimate extends the leading constant of the AlphaProof Nexus solution to Erdős problem 152. It includes sets with bounded sum multiplicity and o(n²) excess representations. [Prior exact-case proof, Appendix B.4](https://arxiv.org/abs/2605.22763)

With at most two representations per sum, a sequence with only o(n²) isolated sums must have excess representations totaling at least (0.0042619472…−o(1))n². A family with zero isolated sums has asymptotic excess n²/8. The optimal threshold between these bounds remains open. The sharp constants in Proposition 3 apply specifically to the bound on the two exceptional differences. Proposition 4 constructs abstract occupancy patterns and bounds their pair correlations uniformly over all lags. Realization by an actual Sidon set is open.

## Reproduce

Use Python 3.10 or later. No dependencies are required for the checkers.

~~~sh
python3 check.py > /tmp/isolated-sums-check.json
diff -u results.json /tmp/isolated-sums-check.json
python3 audit.py > /tmp/isolated-sums-audit.json
diff -u audit.json /tmp/isolated-sums-audit.json
pdflatex -interaction=batchmode -halt-on-error paper.tex
pdflatex -interaction=batchmode -halt-on-error paper.tex
~~~

The main program tests 106,483 set-and-step cases, 3,684 decorated constructions and 8,176 assignments of signs. The second program uses explicit pairs of colliding representations and symbolic sign products. It tests 49,140 set-and-step cases, 270,270 distinct choices of two shifts across those sets and 768 sign-pair moments. The two programs have overlapping ranges and were written independently. [Main checker](check.py) · [Independent checker](audit.py)

The author directed the research project. OpenAI Codex (GPT-6) developed the arguments, programs and manuscript. A separate Codex reviewer audited the arguments and strengthened the two-shift estimate and the abstract example. The paper contains written proofs and finite checks. Human peer review and formalization of the extensions remain outstanding. Package contents are licensed under [CC BY 4.0](LICENSE).
