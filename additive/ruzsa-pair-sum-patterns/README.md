# Isolated sums and local patterns in Ruzsa's modular Sidon sets

The paper determines local frequencies of ordinary integer pair sums, allowing a mark to be used twice. It covers every choice of generator, cyclic translation and invertible dilation in Ruzsa's construction of order \(v=p(p-1)\) for odd primes \(p\). Its ordinary sumset has exactly \(v/2\) represented integers.

* The proportion of represented sums whose two immediate neighbors are absent tends to \(11/24\). AlphaProof Nexus previously settled the universal existence and growth question in Erdős problem 152. The paper gives the exact limiting proportion within this particular classical family.
* The proportion of successive gaps of size \(j\) tends to \(8\int_0^{1/2} u^2(1-u)^{j-1}\,du\). Its mean is four and its second moment diverges. The unrestricted mean-square question in Erdős problem 153 remains open. Yu's earlier result already gives a logarithmic lower bound in this dense regime.
* Every prescribed word of length \(m\to\infty\) occurs with relative frequency \((1+o(1))2^{-m}\) in the central interval of length asymptotic to \(v/m^2\), when \(m\le(1/2-\epsilon)\log_2 p\) for fixed \(\epsilon>0\). These are ordinary integer sums. On the full modular circle the same relative frequency holds for any \(m\) distinct shifts in this range.

The manuscript supplies a written proof using standard character estimates on curves. Separate AI review audited the argument. External peer review and formal verification are pending.

## Reproduction

Use a standard Python 3 installation. In the source directory run these commands. Each exits successfully and prints nothing on a byte-for-byte match.

```sh
python3 -B check.py | cmp - results.json
python3 -B correlations.py | cmp - correlations.json
python3 -B word_examples.py | cmp - word_examples.json
```

The first program generates all modular ordered roots by testing the defining field quadratic, then constructs ordinary sumsets directly. It checks both integer carries for every one of the chosen ordered roots. It uses ten primes through 31, all affine images at \(p=3,5,7\), and a fixed sample of multipliers and translations at each larger prime. Across 760 affine images it verifies 113,312 endpoint-carry equalities, 612,160 word starts and 3,040 gap/word identities. It also checks the exceptional-branch bound at 616 relative shifts.

The second program independently constructs the group pair sums and verifies the exact cyclic two-point formula at all 3,196 shifts over ten primes through 31. The third counts the full five-bit histogram by direct integer pair addition at \(p=53,101,211,503,1009\), covering 2,653,468 word starts. The resulting exact rational differences from the limiting law give finite illustrations.

Build the PDF with `latexmk -pdf paper.tex`. The principal directed the investigation. OpenAI Codex generated the mathematical arguments, implementation and manuscript. The supporting data and code use the license in the package.
