# Ternary offset obstructions and the sharp endpoint

## What the proof verifies

The source `Offsets.lean` verifies three finite parts of the ternary argument. The results apply to every choice of the binary offset indicators. They cover the translated convolution through 72, the five exceptional starting values in the forced-offset lemma, and the endpoint calculation through 38 using the cap through 40.

Let $P$ consist of the nonnegative integral powers of three and $S=\{0\}\cup\{p+q:p,q\in P\}$. Write $s(t)=1$ if $t\in S$ and zero otherwise, including negative arguments. For a nonnegative integer $n$, let $L$ be a subset of $\{0,2,\ldots,2n\}$ containing zero. Define

$$
 T_u(L,z)=\sum_{j\in L}s(z-j)+
 \begin{cases}
 2\mathbf1_{z+1\in P} & u=0,\\
 \displaystyle\sum_{p\in P,\,p<u}s(u+z-p) & u>0.
 \end{cases}
$$

The basic test is $T_u(L,2i)\in\{0,2,3\}$ for each $0\le i\le n$. A positive $u$ denotes the first extra coordinate, and the tested argument is $u+2i$. When $u=0$ the argument is $2i$.

In namespace `TernaryOffsets`, `powers_spec` identifies the available powers through 129. The kernel checks the lookup mask against zero and all pairings of these powers in `mask_check`. The theorem `hit_spec` identifies the mask with the unbounded mathematical definition of $S$ for every target from 0 through 129. This covers every nonnegative argument tested here. The guard in `count` excludes negative differences before doing natural subtraction.

The lemmas `picks_mem` and `picks_nodup` show that `picks b n` lists exactly zero and the positive even offsets at most $2n$ with bit $b$ set, with no duplicates. The search starts with the formal or prescribed zero. At each step it keeps both the unchanged list and the list with the new offset inserted whenever their respective counts pass. A later offset cannot change an earlier count. The implications `sound` and `complete` prove respectively that every returned list passes and every passing bit assignment occurs in the search. The code writes each list in descending order.

## First empty levels

The theorems `kernel_table` and `mixed_table` certify a nonempty previous level and an empty next level in each row. The theorems `kernel_obstruction` and `mixed_obstruction` exclude every bit assignment through the indicated argument.

| Starting value $u$ | Previous argument | First empty argument |
|---:|---:|---:|
| 0 | 70 | 72 |
| 5 | 127 | 129 |
| 7 | 41 | 43 |
| 19 | 35 | 37 |
| 21 | 37 | 39 |
| 55 | 83 | 85 |

## Sharp endpoint

Here $u=0$ and zero in $L$ represents the old contribution. The two extra conditions are $18,24\notin L$ and $T_0(L,2i)\le3$ for each $0\le i\le20$. The theorem `sharp_spec` proves equivalence between the filtered search and these conditions together with the basic test. The cap applies to the chosen partial list through offset 40, including offsets beyond the current step. The theorem `sharp_table` verifies the entire output.

| Through offset | Possible positive offsets |
|---:|---|
| 32 and 34 | $\{4,12,22\}$, $\{4,12,22,32\}$, $\{4,10,16,30\}$ |
| 36 | $\{4,12,22,32\}$, $\{4,10,16,30\}$ |
| 38 | None |

The theorem `sharp_obstruction` rules out every assignment at 38. The theorem `sharp_mark` proves that if the endpoint is selected at 32, 34 or 36, it must be 32 and the selected positive offsets must be exactly $\{4,12,22,32\}$.

## Scope

These finite statements assume the indicated convolution and, at the sharp endpoint, the two exclusions and the cap through 40. The manuscript supplies the reductions to these tests. The file does not establish the initial-prefix and small-token enumerations, the reductions from arbitrary real or integer sets, sharpness at every scale, or the full classification.

## Verification details

The header file fixes twelve definitions and eighteen proof statements. The checker compared all thirty headers and the complete definition block against the source. It used `sanitize`, `frozen_statements`, `lint` and `compile_lean` from `scripts/leanloop.py`. The checker inserted one `#print axioms` command after each proof in a temporary copy to avoid a thread-creation failure encountered with all the queries at the end. The temporary copy compiled in bubblewrap with two Lean workers sharing one CPU set by OS affinity at nice level 19, using Lean 4.33.1, platform revision `9097e2f90e66`, and Mathlib revision `0df444a360ea`. The closed table computations use `decide +kernel`. No native evaluation is trusted.

All eighteen proofs passed with no errors or warnings. All reported dependencies belong to the standard set of propositional extensionality, classical choice and quotient soundness.

### SHA-256

```text
79d1c4d401bc9d3c3b821ff99d2e140068a6fb05fa52787718cb8fd93885a97f  Offsets.headers.txt
8b2adf4be513568e9eab647416bbcb8b9a5848a2fb10060e93313f1b8e67a1de  Offsets.lean
```

### Compiler output

```text
'TernaryOffsets.powers_spec' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.mask_check' does not depend on any axioms
'TernaryOffsets.hit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryOffsets.picks_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryOffsets.picks_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryOffsets.ok_spec' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.unchanged' depends on axioms: [propext]
'TernaryOffsets.truncate' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.sound' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.complete' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.sharp_spec' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.kernel_table' does not depend on any axioms
'TernaryOffsets.kernel_obstruction' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.sharp_table' does not depend on any axioms
'TernaryOffsets.sharp_obstruction' depends on axioms: [propext, Quot.sound]
'TernaryOffsets.sharp_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryOffsets.mixed_table' does not depend on any axioms
'TernaryOffsets.mixed_obstruction' depends on axioms: [propext, Quot.sound]
```

## Independent cross-check

A separate enumeration used ternary digit sums directly, with no lookup mask. It produced the same six first-empty levels and four sharp rows. Reproduction uses Python 3 and no external packages.

```python
"""Direct counts by digit sums, using only the standard library."""
def digit_sum(n):
    if n<0: return -1
    total=0
    while n: n,t=divmod(n,3); total+=t
    return total

def mark(n):
    return n==0 or digit_sum(n)==2

def total(u,t,z):
    if u:
        old=sum(mark(u+z-p) for p in range(1,u) if digit_sum(p)==1)
    else:
        old=2*int(digit_sum(z+1)==1)
    return old+sum(mark(z-j) for j in t)

expected={
 32:[(0,4,12,22),(0,4,12,22,32),(0,4,10,16,30)],
 34:[(0,4,12,22),(0,4,12,22,32),(0,4,10,16,30)],
 36:[(0,4,12,22,32),(0,4,10,16,30)],38:[]}
for u,death in [(0,72),(5,129),(7,43),(19,37),(21,39),(55,85)]:
    rows=[(0,)]
    assert total(u,(0,),0) in {0,2,3}
    visits=1
    for z in range(2,death-u+1,2):
        previous=rows
        assert previous
        rows=[q for p in previous for q in (p,p+(z,)) if total(u,q,z) in {0,2,3}]
        visits+=len(rows)
        if not u and z in expected:
            choices=[p for p in rows if 18 not in p and 24 not in p and
                     all(total(0,p,w)<=3 for w in range(0,41,2))]
            assert choices==expected[z]
            print('sharp',z,choices)
    assert not rows
    print('start',u,'last nonempty targets',death-2,'previous lists',len(previous),
          'first empty',death,'nonempty prefixes',visits)
```
