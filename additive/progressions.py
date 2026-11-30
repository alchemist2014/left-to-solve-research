"""Check small exceptions and exhibit a fourth-power shift for each large residue class."""
from forms import F,nat,scale
from check import coverage

for abc,modulus,good,wm,classes in [
    ((1,2,12),10,(1,9),range(6),{0,1,2,4}),
    ((2,3,5),15,(5,10),range(6),{0,1}),
]:
    choices={r:next(w for w in wm if (r-w**4)%modulus in good) for r in range(modulus) if r%5 in classes}
    cutoff=max(w**4 for w in choices.values())+modulus
    assert not coverage(F(nat(4),*(scale(nat(2),k) for k in abc)),cutoff)
    print(abc, 'modulus',modulus,'residue to shift-base',choices,'small check 0..',cutoff)
