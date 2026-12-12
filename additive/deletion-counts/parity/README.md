# Three noncentral rows cannot have a common omission

Use the hypotheses of the [one-deletion theorem](https://doi.org/10.5281/zenodo.25132459). Suppose one deletion fails and exactly three sums besides the designated sum are excessive. Then **no mark is absent from all three noncentral supports**.

Normalize the gcd of the differences to one and center by x−s/2, writing A for the transformed set. Reflect if necessary so that the three nonzero excessive sums in these coordinates are p<q<r with q>0. Denote the support at t by E_t=A∩(t−A), the core E₀ by F, and the remaining marks by O. Define C_t=A∖E_t for nonzero excessive t. We use the following facts from the one-deletion theorem.

* The three C_t cover F, have size k+1 and meet pairwise in at most one mark. Every exterior point is used in all three rows. Hence a mark used in all three is exterior. For any mark x, if x+t is also a mark for t in {p,q,r}, then x is core.
* If C_i and C_j intersect, then **every** pair of marks y,y+(j−i) has i−y in A. Indeed the b common support points x give the b pairs i−x,j−x, exhausting the difference cap.
* No two nonzero labels are opposite. There is no central midpoint. The noncentral rows each have a diagonal.

Write −R for the minimum. It is a core mark absent at q,r. Indeed, if the minimum x had a partner at q or r then that partner would exceed the largest core mark, so it would be exterior and would have a partner at p, below x. Thus C_q∩C_r={−R}, and R is the largest core mark.

The designated sum s in the original primitive pair is odd. For completeness, form the graph joining partners in all four rows, with a loop for a diagonal. In each component let x,y be its minimum and maximum. If x+y>0 then y has no central partner, so it has a partner at p and x+y≤p. In either case x+y<q, so x belongs to C_q∩C_r. Thus the graph is connected. All original noncentral sums are even by their diagonals. If s were also even, every edge would preserve parity, contrary to the gcd normalization. Hence p,q,r are odd integers and all marks are strict half-integers. A reflection at any noncentral sum preserves the parity of the original integer mark. The central reflection switches it.

## Two parity classes

Suppose C_p,C_q,C_r share a mark. It is −R. No other core mark misses two noncentral rows, so every core mark other than −R uses exactly two of them. Also R is the maximum. A larger maximum would be exterior, and its partner at p would miss both q and r, forcing that partner to be −R despite −R being absent at p.

Delete −R temporarily from consideration of the noncentral rows. Every remaining mark has at least two partners in its own original parity class, counting a diagonal as one. In each nonempty class its endpoints m,M satisfy m+M=q, since m can use only labels at most m+M and M only labels at least m+M. The minimum uses p,q and the maximum q,r, so both endpoints are core.

Let X denote the class of R and Y the opposite class among these remaining marks. The minimum in X is q−R. It is strictly below R, since r≤2R and q<r. Its central mate R−q belongs to Y. Conversely the mate of the maximum of Y is in X and at least q−R. Thus the maximum of Y is R−q and its minimum is 2q−R. In particular **after restoring −R, the only mark of its parity below 2q−R is −R itself**.

Put c=q−p and d=r−q, positive even integers. For integer j and even v write

    K_j(v)=R−jq−v,     L_j(v)=−R+(j+1)q+v.

When j=0,1 these are respectively downward and upward offsets from the maximum and minimum in X,Y. We also use j=2 as algebraic notation only. We call an expression present if its value lies in A. In these coordinates the central mate of K_j(v) is L_{j−1}(v), and the p,q,r partners respectively are

    K_j(v) → L_j(v−c), L_j(v), L_j(v+d),
    L_j(v) → K_j(v+c), K_j(v), K_j(v−d).

Two elementary restrictions will be used repeatedly.

1. L₁(−v) for positive even v is absent unless v=2q. Indeed it has the parity of −R and lies below the active minimum of Y.
2. If 0<v<2q is even and K₀(v) is present, it is exterior. Its central mate −R+v is absent by the same parity restriction. Thus it must use p and its p-partner L₀(v−c) must lie in X, where the minimum is L₀(0). Consequently v≥c. In particular **no even offset 0<v<min(c,2q) is possible**. We will prove c<q before using this on the entire interval (0,c). The restriction is only on even offsets.

## Forced marks at the endpoints

For j=0,1 the endpoint partners force K_j(c) and L_j(d) to be present. The mark K₀(c) is exterior, since its opposite −R+c would start from −R at difference c=q−p, which is saturated by the common omission. Such a start must lie in E_p.

Its r-partner L₀(c+d) is therefore present. We have

    L₀(c+d)+p = L₀(d)+q = L₁(d).

Hence L₀(c+d) and L₀(d) are core, so K₁(c+d) and K₁(d) are present. Now L₁(d) has all three partners K₁(c+d), K₁(d), K₁(0). Thus it is exterior and its translate L₂(d)=L₁(d)+q is absent.

The marks K₁(c+d),K₁(c) are separated by d=r−q. Saturation at this gap gives the anchor q−K₁(c+d)=L₁(c+d). Also K₁(c) is core because K₁(c)+q=K₀(c) is present. Its p,r partners L₁(0),L₁(c+d) are both present, excluding the q-partner L₁(c). In particular c≠d. Saturation at gap c now excludes K₁(2c), since the pair K₁(2c),K₁(c) would force p−K₁(2c)=L₁(c).

## Excluding negative p

The mark K₂(0) is core as the opposite of L₁(0). It cannot equal −R since that would give R=q, impossible for a strict half-integer R. Its r-partner L₂(d) is absent, so L₂(−c) and L₂(0) are both present.

The putative K₂(−c) has translate by p equal to K₁(0). Thus if present it must be core. Its opposite L₁(−c) is absent by restriction 1, since c=2q would give p=−q. Hence K₂(−c) is absent. The mark L₂(−c) is not −R, since c=3q is impossible by parity. It needs at least two partners. Its missing q-partner K₂(−c) forces the r-partner

    K₂(−c−d) = K₀(u),     u=2q−c−d.

Thus u≥0 by maximality of R. If u=0 the difference r−p=c+d would run from −R to L₁(0)=−R+2q, contrary to saturation and the omission of −R at p. Therefore 0<u<2q. Restriction 2 gives u≥c, that is, 2c+d≤2q. In particular c<q and p>0.

## Excluding positive p

Now L₀(c) is core as the opposite of K₁(c). Its r-partner K₀(c−d) is absent, since c≠d and any positive offset below c is forbidden by restriction 2. Hence its p-partner K₀(2c) is present. Since 2c<2q, this is exterior. Its q-partner L₀(2c) is present and in turn exterior since K₁(2c) is absent. Therefore K₀(2c−d) is present by its r-edge.

If d>c then 2c−d<c, which forces 2c−d=0. This would make the exterior L₀(2c) equal to the core L₀(d). Thus d<c. Then c<2c−d<2q, so K₀(2c−d) is exterior. Its p-partner L₀(c−d) is present. This belongs to X and so differs from −R. Its q-partner K₀(c−d) is absent. Hence its r-partner K₀(c−2d) is present, forcing c=2d by restriction 2 and maximality of R.

Finally L₂(0) belongs to X. Its p-partner K₂(c) is impossible, since K₂(c)+q=K₁(c) is present but its opposite L₁(c) is absent. Therefore its r-partner K₂(−d) is present. Since

    K₂(−d)+p = K₁(c−d) = K₁(d)

is present, K₂(−d) must be core. Its opposite L₁(−d) is absent by restriction 1 because d<q. This is the final contradiction.

The argument rules out a single common omission for all k. It leaves open the three-row patterns with one, two or three distinct pairwise omissions and no common omission. This is a written proof. A separate bounded check in this directory tests 9,520 relaxed configurations through doubled radius 31. Run the top-level replay script to repeat it. The [local contradiction](../lean/NoCommon.lean) is verified in Lean after translating by R and writing n=2R. The deduction of its input conditions is written. OpenAI Codex supplied the proof and checks under the research director’s direction.
