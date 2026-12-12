# Six candidate pairs for A302706

For [A302706](https://oeis.org/A302706) let $a(n)$ be the largest remainder of $x^2+y^2$ modulo $x+y$ over $1\le x\le y\le n$. Put $u=\sqrt{2n}$ and $D=2n-a(n)$. For $n\ge32$ the following procedure computes $a(n)$ from six pairs. The [sharp inequality](SHARP.md) is independent of this procedure.

## Eight possible parameters

Put $s=x+y$, $d=y-x$, $k=2n-s$ and let $r$ be the remainder. The nonnegative integers $d\le k$ have the same parity as $s$. Since $2(x^2+y^2)=s^2+d^2$, the integer $q=2(1+\lfloor(x^2+y^2)/s\rfloor)-s$ has that same parity and
$$0<qs-d^2=2(s-r)\le2s.$$
Conversely these conditions give the remainder whenever the recovered pair $((s-d)/2,(s+d)/2)$ is in range. Its deficit is
$$D'=k+(q(u^2-k)-d^2)/2.$$

Necessarily $d^2+qd<qu^2$. Let $t_q=(\sqrt{q^2+4qu^2}-q)/2$ and let $d_q$ be the largest nonnegative integer of parity $q$ strictly less than $t_q$. Write $D_q$ for the smallest possible deficit at $q$. For $q=1$ take $d=k=d_1$. This gives a valid pair since $d_1<u$, $u\ge8$ and $0<s-d_1^2\le s$. This is optimal since the coefficient of $k$ is positive and $d^2-d$ increases for positive odd $d$. Substitution of $d_1\ge t_1-2$ gives
$$ D_1=(u^2-d_1^2+d_1)/2\le3t_1-3<t_9,$$
where the last step follows from $\sqrt{1+4u^2}<\sqrt{9+4u^2}$.

For a maximizer $k\le D$ and $D\ge2$ since $k=0$ forces remainder zero. By convexity on $0\le k\le D$,
$$q(u^2-D)\le qs=d^2+2(D-k)\le k^2+2(D-k)\le D^2.$$
Thus $D\ge t_q$. As $t_q$ increases with $q$, this excludes $q\ge9$.

For $2\le q\le8$ let $h(d)=u^2-d^2/q$. The deficit is
$$D'=h(d)+(q/2-1)(h(d)-k),\qquad k<h(d).$$
Use $d=d_q$ and the largest $k<h(d_q)$ of parity $q$. Then $k\ge d_q$ and $0<h(d_q)-k\le2$. The bounds $\sqrt q\,u-q/2-2<d_q<\sqrt q\,u$ give $h(d_q)<(\sqrt q+4/\sqrt q)u$. Hence
$$s-d_q>u^2-(2\sqrt q+4/\sqrt q)u>7.$$
We have $s>q$ and $0<qs-d_q^2\le2q\le2s$, so the pair is valid. Its deficit is at most $h(d_q)+q-2$. For any smaller eligible $d$,
$$h(d)-h(d_q)\ge(4d_q-4)/q>q-2.$$
Indeed $d_q>8\sqrt q-q/2-2>1+q(q-2)/4$ by concavity of the difference and positivity at both endpoints. This proves optimality at each parameter.

## Reducing eight to six

Keep the following values of $q$ and choose the largest remainder among their pairs.

1. Always use $q=3,5,6,7$.
2. Put $t=\lfloor u\rfloor-1,\ H=2n-t^2$. Use 4 if $t$ is even and $H<3t-6$, otherwise 1.
3. Use 8 if $n=l(l+1)$ for a positive integer $l$, otherwise 2.

For $q=4$ we have $d_4=2t$ since $(t+1)^2\le2n\le(t+2)^2-1$ and $d^2+4d<8n$ is strict. Thus $D_4=H+1$ for odd $t$ and $H+2$ for even $t$. When $t$ is odd, $d_1=t$ and $D_1=(H+t)/2<D_4$. When $t$ is even, $d_1=t+1$ if $H>3t+2$, giving $D_1=(H-t)/2$. Otherwise $d_1=t-1$, giving $D_1=(H+3t-2)/2$. Comparing gives rule 2.

If $4\mid d_8$, then $d_8/2$ is admissible for $q=2$ and gives the same $h$ as $d_8$ for $q=8$, so $D_2\le D_8$. Otherwise write $d_8=4l-2$. Then $h(d_8)-d_8=2(n-l(l+1))+3/2>0$, so $n\ge l(l+1)$. If the inequality is strict, $d=2l$ is admissible at $q=2$ and gives a smaller $h$. At $n=l(l+1)$ the optimal parameters are $d_8=4l-2$ and $d_2=2l-2$, giving $D_8=4l+4<6l-2=D_2$ in this range. This proves rule 3.

The [implementation](remainders.py) uses integer square roots and checks the six-pair answer against direct enumeration through $10000$ and against all eight candidates from $32$ through $300000$. At $n=11772=108\cdot109$, $q=8$ uniquely wins with deficit 436. [Results](remainders.log)

**AI disclosure.** OpenAI GPT-6 Codex agents developed the argument and checks. This algorithm has not been formalized in Lean. Historical priority is unverified.
