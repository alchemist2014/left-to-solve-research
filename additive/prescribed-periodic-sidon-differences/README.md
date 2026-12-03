# Prescribed periodic supports for the positive differences of a Sidon sequence

This manuscript addresses Sárközy and Sós’s Problem 6.2. It characterizes infinite periodic targets, finite modifications, subsets which agree with a periodic pattern on arbitrarily long intervals and have finitely many additions outside it, and narrow bands sampled by an irrational rotation. The last three hypotheses and constructions are stated separately in the proof. [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Original question, p. 144](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=16)

For a periodic support, the residue classes must be exactly the differences of some set of residues. A finite set of exceptional positive distances can be included precisely when its witnesses form a compatible finite Sidon set. For an ultimately periodic input the proof supplies a polynomial-size certificate and a realizing sequence with a subsequence density bound of 1/√(2m), where m is the period. The irrational result uses open bands of radius strictly less than 1/(3m).

## Verification

All programs use standard-library Python 3. Run the following commands from the extracted source directory.

```sh
python3 check.py > reproduced.json
cmp reproduced.json results.json
python3 residue_enumeration.py > reproduced-residues.json
cmp reproduced-residues.json residue_enumeration.json
python3 rotation.py > reproduced-rotations.json
cmp reproduced-rotations.json rotation.json
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

- The seed checker exhausts all 3,550 Sidon seeds starting at zero, of sizes two to five and span at most 22. It tests 42,600 gap-compression instances and 2,071 dense-block insertions. [Checker](check.py) · [Results](results.json)
- An independent calculation compares exhaustive residue-set enumeration and clique search for every modulus from 1 through 16. Eighty constructions check 112,850 ordinary differences, including finite edits and a target with infinitely many deletions. [Checker](residue_enumeration.py) · [Results](residue_enumeration.json)
- For α=√2 an exact integer-square-root program tests eight masks with radius 1/(5m), every required and forbidden distance through 150, and all 23,650 positive differences in the constructed prefixes. [Checker](rotation.py) · [Results](rotation.json)

The infinite constructions, limit estimate and input-size bound have written proofs. The director commissioned and directed the work. OpenAI Codex (GPT-6) developed the mathematical arguments, programs and manuscript. External peer review is pending. [License](LICENSE)
