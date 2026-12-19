# Prior work and scope

These references identify the questions and the closest results located by December 18, 2026. Each paper has its own bibliography. The review included publication records, publicly indexed papers, title and full-text searches, and available repository snapshots. Searches can miss recent, unpublished or unindexed work. No claim of priority or independent human verification is made. OpenAI Codex (GPT-6) carried out the search and developed the proofs, programs and articles.

## The number of marks needed to avoid unique sums

* [Balasubramanian and Prakash, Current Science 85, p. 1206](https://www.currentscience.ac.in/Volumes/85/08/1202.pdf#page=5) ask about the smallest possible counting function when only finitely many unordered pair sums have exactly one representation. See the [author-posted text](https://www.researchgate.net/publication/242091725_Addition_of_two_sets_of_integers) for the question before Theorem 13.
* [Nicolas, Ruzsa and Sárközy](https://doi.org/10.1006/jnth.1998.2288) are credited with the squared-logarithm example in [Chen and Lv](https://arxiv.org/pdf/1711.00186#page=2). The latter explicitly allow equal summands. The [2004 bound](https://doi.org/10.1016/j.jnt.2003.09.004) has order (log x / log log x)². [Chen and Lv, Theorem 1.1](https://doi.org/10.5486/PMD.2018.8175) give coefficient 1/2. Their use of a preceding gap motivates the selection of several marks per scale.
* [Nathanson, p. 2 and Theorem 1](https://arxiv.org/pdf/1407.0682#page=2) asks for the higher-order extension and gives a logarithmic lower bound. The [chapter](https://doi.org/10.1007/978-3-319-22240-0_16) concerns sums with repetition. The ordinary upper example follows from the pair construction by replacing two terms of any representation of a large total. The general-order paper includes an explicit argument for the distinct-summand convention.
* Searches covered author and title combinations, the arXiv literature on representation functions, recent work on bounded multiplicities and automatic sets, and available forward citations. The public [OpenAlex record](https://openalex.org/W2401196779) for the higher-order chapter listed no citing works in this search. This may reflect incomplete indexing. The preprint was used for its exact statement. The full 1998 article and the Springer text were not available for direct inspection in the higher-order review.

## Initial intervals of differences

* [Sárközy and Sós, Problem 6.1(a)](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=16) concerns consecutive blocks. [Proposal 290441](https://github.com/lefttosolve2/open-math-agents/pull/290441) asks about the specific block starting at one.
* The [earlier Fourier paper, version 2](https://doi.org/10.5281/zenodo.25173018), Section 5, gives the cut of a cyclic ruler and the repair of individual missing distances. Its lower coefficient was 2/(3√3). The new construction reuses some of the marks in groups. The upper estimate uses new rational data. The reviewer's [examples and clarification](https://github.com/lefttosolve2/open-math-agents/pull/290441#issuecomment-7741399929) motivated the unrestricted finite search.
* Related methods include [Plasma AI's consecutive-difference notes](https://erdosproblems.ai/wiki/research/small_maximal_sidon_attack/consecutive_differences) and the [s66lem Singer ruler argument](https://github.com/s66lem/conjectures/tree/b0cf7487380c27632a1c03f71c3429f956d37306/results/notik-singer-golomb) on cutting at a gap. [OEIS A036501](https://oeis.org/A036501) concerns shortest rulers, a different extremum.

## Extraction and bounded multiplicity

* [Sárközy and Sós, Problem 6.3](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=16) and [proposal 188979](https://github.com/lefttosolve2/open-math-agents/pull/188979) concern subset extraction under a bound on differences. This hypothesis permits 0 + 4 = 1 + 3 in {0, 1, 3, 4}, unlike the condition that unequal terms have distinct sums.
* [Lewko and Lewko](https://arxiv.org/abs/1003.4561), Corollary 10 and the proof of Theorem 22, provide the signed construction behind the power-saving paper. The [earlier project preprint](https://doi.org/10.5281/zenodo.24765948) gives a logarithmic saving for bounded sum multiplicity and a separate, stronger estimate for ordinary Sidon subsets. The new power estimate matters especially at multiplicity two. The extension paper places an additional one-sided constraint on a reflection fiber.

## Finite prefixes, residues and rigidity

* [Sárközy, Section 4](https://doi.org/10.1007/978-3-540-32439-3_15) and [proposal 188994](https://github.com/lefttosolve2/open-math-agents/pull/188994) ask about infinitely many unique pair sums at cap two. The [finite singleton study](https://doi.org/10.5281/zenodo.24773660) gives earlier bounds and cone arguments. The prefix computations test settled targets through the current maximum, while imposing the cap at every target.
* The [automatic-set result](https://doi.org/10.5281/zenodo.24810461), Corollary 6, is an input to the application of the residue theorem. The conditional algebraic argument and this application are distinguished in the manuscript.
* [Sándor](https://doi.org/10.1023/A:1015261010544) established that cap three permits finitely many singletons. The ternary paper deals with uniqueness, quantitative stability and dimension under additional assumptions. It makes no priority claim for the basic example.

The GitHub proposals are sources of mathematical questions. Their review status concerns catalogue inclusion and does not establish any of the conclusions here.
