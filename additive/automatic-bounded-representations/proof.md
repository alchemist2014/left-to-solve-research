# How many elements can an automatic set with bounded additive representations have?

Alternative proof via cumulative cycle lengths, 3 December 2026.

Let $b,h\ge2$ and $g\ge1$ be integers. A set of nonnegative integers is base-$b$ automatic if its canonical base-$b$ expansions form a regular language. Let $r_h(n)$ count multisets of exactly $h$ elements of the set summing to $n$, allowing repetitions. Write $A(X)=|A\cap[0,X]|$.

**Theorem.** Every infinite base-$b$ automatic set with $r_h(n)\le g$ for all $n$ has $A(X)=\Theta((\log X)^d)$ for some integer $1\le d\le 1+\lfloor\log_{h!}g\rfloor$. More precisely, growth of degree $d$ forces at least $(h!)^{d-1}$ representations at arbitrarily large sums. For every $b,h,d$ an infinite example of degree $d$ attains this exact maximum. The implied growth constants may depend on the set and the base.

### Finite automata and additive grids

Use a deterministic automaton accepting the canonical expansions, read most significant digit first. Removing the word for zero affects neither growth nor the upper-bound proof. Retain states that are reachable from the start and can reach acceptance. If some strongly connected component has a vertex with two different internal outgoing edges, choose a closed walk beginning with each edge. Repeating the walks makes two different words $u,v$ of the same length that return to this vertex. Between a fixed access word and a fixed accepting suffix insert $m$ blocks, independently choosing $u$ or $v$ at each position. Pair each word with its blockwise complement. Concatenation in fixed-width positions makes every pair have the same numerical sum. Canonical expansions distinguish the $2^m$ words and give $2^{m-1}$ different unordered pairs. Adjoining the same $h-2$ elements, with repetitions allowed, injects these pairs into representations of one $h$-term sum. Thus bounded multiplicity excludes every such component.

Every remaining cyclic component is a directed simple cycle. A path through the acyclic graph of components chooses its entry, exit and intercomponent edges in finitely many ways. Fix these choices and the final state. All its words have the form

$$
 u_0 v_1^{k_1}u_1\cdots v_d^{k_d}u_d,\qquad k_i\ge0,
$$

where $v_i$ is one traversal of the $i$th cycle and the fixed words include the partial traversals. The accepting path recovers every traversal count, so the parameterization is injective. The number of tuples producing words of length at most $n$ is of order $n^d$, since their lengths are a fixed constant plus $\sum_i |v_i|k_i$. The maximum $d$ among the finitely many templates therefore gives the asserted order for $A(X)$, using $b^{n-1}\le X<b^n$ and comparing lengths at most $n-1$ and at most $n$. An infinite set has $d\ge1$.

For a template of this maximum degree put $y_j=\sum_{i=j}^d |v_i|k_i$ and $y_{d+1}=0$. The numerical value of its word has the form

$$
 c_0+\sum_{j=1}^{d}c_j b^{y_j}
$$

with fixed rational constants. This expansion is the standard sparse-set form in [Albayrak and Bell, Propositions 2.1 and 2.2](https://arxiv.org/abs/2304.09223), which they trace to Ginsburg and Spanier. Indeed the value of $v^k$ is $[v]_b(b^{k|v|}-1)/(b^{|v|}-1)$, and each fixed or variable block is shifted by the length of its suffix. For $M$ divisible by every $|v_i|$, choose $h$ distinct positive multiples of $M$ for each $y_j$, with every choice for $y_j$ greater than every choice for $y_{j+1}$. All combinations correspond to nonnegative integral traversal counts. They give distinct integers by the template's injectivity.

Form $h$ words by using each of the $h$ choices once in each column $j$. Fix the first column in increasing order and permute each of the other columns independently. All these choices have the same total numerical value by the displayed sum. Each multiset recovers the ordering from its distinct first-column entries, and then recovers every column permutation. There are $(h!)^{d-1}$ multisets. The first-column exponents can increase without bound and the canonical word lengths then tend to infinity.

### Examples attaining the bound

Choose an integer $L\ge1$ with $B=b^L>h$. Take every number

$$
 \sum_{i=0}^{d-1} B^{e_i}, \qquad e_i\ge0,\quad e_i\equiv i\pmod d.
$$

The canonical base-$b$ language is regular. A least-significant-digit-first automaton records position modulo $Ld$, permits a digit one once in each prescribed class $Li\pmod{Ld}$, and permits zero elsewhere. Reversing this regular language and imposing canonical formatting gives the required language. The independent position choices show $A(X)=\Theta((\log X)^d)$.

Adding $h$ elements in base $B$ produces no carries. Each sum therefore fixes the multiset of $h$ positions in each of the $d$ classes. Order the first class in one fixed way. Every representation can then be produced by ordering the other $d-1$ multisets, with at most $h!$ choices each, even when some positions repeat. Distinct positions in every class attain $(h!)^{d-1}$ exactly.

### Application to the question of Sárközy

For unordered two-term sums of multiplicity at most two the only infinite automatic growth rates are $\Theta(\log X)$ and $\Theta((\log X)^2)$. The Chen and Lv lower bound for a set with finitely many uniquely represented unordered sums excludes the first rate. Any automatic counterexample must therefore have the second rate. The examples establishing optimal growth also have infinitely many unique sums, for instance by choosing an $h$-fold sum with identical positions within every digit class. They do not answer the unrestricted question.

### Prior work and credits

The polynomial-growth structure of regular languages is classical. Albayrak’s Theorem 74 uses complementary equal-length blocks to force unbounded representation counts in nonsparse automatic sets. The upper bound here concerns the remaining polynomial-growth languages. Nešetřil and Serra used complementary corners of Hilbert cubes to produce multiple two-term representations. The arbitrary-order argument above counts independent permutations of columns and gives a matching family for every base. The main manuscript also gives a direct proof using equal-length boundary words and derives the upper bound on translated intervals. OpenAI Codex developed the argument and examples under the research director's direction. Neither a referee report from outside the project nor a formal proof is claimed. [Albayrak](https://uwspace.uwaterloo.ca/items/11948f69-5970-4551-b092-0a52928d3c84) · [Nešetřil and Serra, Section 4](https://iti.mff.cuni.cz/series/2008/409.pdf) · [Chen and Lv](https://arxiv.org/abs/1711.00186)
