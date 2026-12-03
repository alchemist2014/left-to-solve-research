# Four-variable equation counts in integer lifts of planar Singer difference sets

For every prime power q, write v=q²+q+1 and k=q+1. Take any unit dilation and any cyclic translation of the planar Singer set, then take its unique positive representatives X in {1,…,v}. The manuscript estimates the number of ordered ordinary integer solutions x+y+z−w=t uniformly in t and in the chosen lift. Its main term is (k/v)⁴ times the corresponding interval count. The error is O(q³ᐟ² log⁴(2v)), with an absolute implied constant.

At zero the count is (1/6+o(1))v. Removing all these solutions requires deleting at least (1/18−o(1))k marks. This excludes an asymptotically intact Singer lift in the exactly reflected branch of Erdős problem 864. The argument uses Singer's trace construction and Katz's finite-field hypergeometric estimate. The general extremal question remains open. [Original problem](https://www.erdosproblems.com/864) · [Singer](https://doi.org/10.1090/S0002-9947-1938-1501951-4) · [Hypergeometric bound in Xi, Lemma 2.2](https://arxiv.org/abs/1809.04286)

The classical Singer character formula is given in Arasu, Hollmann, Player and Xiang, formula (3). The manuscript also credits the earlier reflection reduction, shifted-Singer computations and conditional parity obstruction recorded on the problem board. [Character formula](https://doi.org/10.1515/9783110198119.9) · [Note 124656](https://lefttosolve.com/api/desk/board?problem=Erdos864.erdos_864&since=124655) · [Note 806888](https://lefttosolve.com/api/desk/board?problem=Erdos864.erdos_864&since=806887)

## Reproduction

The package includes the four-page manuscript and its LaTeX source. Run `pdflatex -halt-on-error paper.tex` twice to rebuild. The following exact computations use Python 3 and its standard library.

```sh
python3 -I -B check.py | diff - results.json
python3 -I -B offsets.py | diff - offsets.json
```

The main checker constructs a projective Singer set over each prime-power field through 32. It verifies every nonzero modular difference has a unique representation, then groups equivalent dilations by a canonical cyclic translation before checking every shift. Each representative carries the exact multiplicity of its dilation class. The reported minima, maxima, totals and numbers of zero lifts account for all **3,642,798** unit-and-shift pairs. They count ordered solutions and allow repeated entries. Zero lifts still occur at q=19. The calculation supplies neither an effective threshold for the asymptotic result nor a claim about every order above 19.

The independent checker searches for small cyclic perfect difference sets without constructing the extension field, enumerates quadruples directly, and compares with the convolution of ordinary sums and differences. It checks all 141,636 ordinary offsets in its parameter range, the congruence count and the cutoffs used in the proof. It also checks 7,590 mark-incidence bounds used in the deletion argument. These finite tests accompany an analytic proof. Katz's theorem is an external mathematical input.

## AI-use disclosure

The research director commissioned and directed this work. OpenAI Codex (GPT-6) developed the argument, manuscript and verification programs, with separate mathematical review. External peer review is pending. Original materials are available under CC BY 4.0.
