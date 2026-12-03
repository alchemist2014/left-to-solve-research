# Weighted four-variable counts in three classical cyclic Sidon constructions

For the positive ordinary representatives \(T\) of every affine planar Singer, quadratic Bose-Chowla or Ruzsa Sidon set, the paper counts ordered solutions of \(Ax+By+z-w=t\). The weights \(A,B\) are fixed positive integers. The error estimate holds simultaneously at every integer offset and over translations and unit multipliers.

* At zero the number of solutions is asymptotic to \(v/(6AB)\), where \(v\) is the cyclic modulus. The same leading term holds for pairwise distinct entries.
* At unit weights, asymptotically \(v/12\) different positive differences also belong to the ordinary sumset. Any subset avoiding \(x+y+z=w\) must omit at least \((1/18-o(1))|T|\) marks.
* The leading term at every offset is the exact count on the full interval \([1,v]\), multiplied by \((|T|/v)^4\). The error is \(O_{A,B}(v^{3/4}\log^3(2v))\).

The unit-weight planar Singer count and the corresponding deletion consequence have a previous proof. This manuscript credits that result, work on triple representations and deletion in cyclic Sidon sets, and the original problem discussion. The unrestricted extremal question in Erdős problem 864 remains open. [Previous Singer result](https://doi.org/10.5281/zenodo.24764975) · [Related difference statistics](https://doi.org/10.5281/zenodo.24765309) · [Related Ruzsa pair-sum statistics](https://doi.org/10.5281/zenodo.24765563)

## Reproduction

Use a standard Python 3 installation from the package directory. Each command exits successfully with no output on exact agreement.

```sh
python3 -B field-checks/weighted.py | cmp - field-checks/weighted.json
python3 -B field-checks/check.py | cmp - field-checks/results.json
python3 -B ruzsa_check.py | cmp - ruzsa_results.json
```

The weighted checker tests \((1,1),(1,2),(2,2),(3,1),(2,3),(4,6),(7,3)\). Across 1,092 lift/weight combinations it directly enumerated 3,732,393 ordered quadruples and compared 355,212 integer offsets. It checked 5,333 possible exceptional zero fibers in its eligible field orders. It covers characteristic two and cases where powers are divisible by the characteristic.

The dedicated Bose unit-weight checker evaluated 2,015,908 field endpoints across thirteen prime-power orders through 32. The independently implemented Ruzsa unit-weight checker compared the field-root/carry decomposition against 3,109,312 explicitly assigned quadruples at all 139,276 offsets across 724 affine lifts through prime 19, and verified the exact diagonal correction for the intersection statistic.

Compile the manuscript with `latexmk -pdf paper.tex`. The principal directed this investigation. OpenAI Codex developed the proofs, implementation and manuscript. Separate AI reviewers checked the arguments. The proof has not undergone external peer review or formal verification.
