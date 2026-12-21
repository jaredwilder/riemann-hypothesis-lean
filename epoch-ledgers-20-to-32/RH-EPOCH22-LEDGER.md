# RH epoch 22 ledger

Rounds 1-49 of epoch 22 (absolute MSL rounds 548-596). Branch C, the determinant /
total-positivity lane. Written from the round record, not from memory.

## What the epoch did

Took the criterion from a two-dimensional lattice of determinant inequalities down to a
single curvature estimate on the theta kernel, with every reduction step either kernel
sealed or certified in exact rational arithmetic.

The chain, top to bottom:

1. Every lattice entry is equivalent to a square-free form. KERNEL SEALED
   (`cable/receipts/rh-square-free-entry-068.cable.json`).
2. The exponential makes every entry an exact equality, so it is the criterion's whole
   boundary surface, not merely an extremal point. Boundary transport KERNEL SEALED
   (`rh-boundary-comparison-069`).
3. The entry factors into a shift piece and an order piece, exact reciprocals at the
   exponential, both strictly below their benchmark values for the real object at every
   entry measured. Either factor alone suffices.
4. The order arm is monotone in both indices with its maximum at the corner; the shift
   arm's maximum drifts off the corner. The order arm is the route.
5. The corner is a three-term inequality in the first three coefficients. KERNEL SEALED
   (`rh-corner-three-term-070`). It is exactly the epoch-21 statement
   `3 I_2^2 > I_0 I_4`; the two kernels differ by a scaling of the integration variable
   (moment ratios 4, 64, 1024 against prediction) under which the corner ratio is
   invariant, so the epoch-21 exact rational certification discharges it.
6. The shift monotonicity contains no determinants: it is exactly
   `s_{k+1}/s_k > (k+1)/(k+2)` where `s_k = 1 - a_{k-1}a_{k+1}/a_k^2`.
7. `s_k` splits exactly into an explicit factorial factor and the even moments'
   log-convexity ratio; the elementary route dies because the two are the same order.
8. That ratio is the variance of `log u` under the tilted measure - the same object the
   campaign's other arm reached in epoch 21. Both arms need one statement.
9. The variance is controlled by the Laplace curvature at the tilted mode. The
   stationarity identity gives `V''(x_m) = (m+1) - u^2 (log Phi)''(u_m)`.
10. The requirement reduces to `(log Phi)'' <= 4 (log Phi)'`, an inequality about the
    kernel alone with no index, no mode, no tilt. For the leading term it is a strictly
    negative quantity below a strictly positive one. SIGN ARGUMENT KERNEL SEALED
    (`rh-curvature-sign-argument-079`).

## Certified this epoch

- `certify_curvature.py` / `.log` - the curvature requirement in exact rational interval
  arithmetic (Machin pi bracket, explicitly remaindered exponential, no library special
  functions): certified at m = 2,4,6,8,10,12,16,24 individually, then at every index by a
  single uniform bound, since the threshold `(m-1)/(4(m+1))` never reaches 1/4 while the
  requirement grows without bound.
- `crude_le_true.py` / `.log` - the reduction of the crude-to-true comparison to the
  index-free kernel inequality, with the closed form and its signs.
- `link5_truncation_confound.py` / `.log` - the attack on the campaign's own strict repair
  of link 5 and its defeat: 3 witnesses at the window edge, 0 among 151 qualifying
  sequences held 4 places inside a 13-term window at contiguous depth 6.

## Kernel record

Ten accepted proof terms, four typed failures. The failures each named a missing object or
a bad form: a renamed division rewrite (twice), a form failure, an index-subtraction
rewrite. Both standing lowering laws (no division, no natural-index subtraction) were
violated once each and each cost exactly one attempt.

`rh-exponential-defect-factorial-077` carries `propext` alone - the smallest axiom
footprint this campaign has produced. It proves the exponential's coefficient defect is
exactly `1/(k+1)`, which is why the criterion's weights are `(k+1)/(k+2)`: they are the
exponential's own fingerprint.

## Self-convictions filed and answered

- SC12: an obligation whose conclusion followed from its hypotheses by rewriting alone was
  declared thin at the moment it passed. Its named remedy was discharged the next round.
- SC13: a certification bounded a crude surrogate and reported the conclusion for the true
  curvature, omitting a negative term the campaign had itself recorded two rounds earlier.
  The conclusion survived; the certification was downgraded, then repaired by an argument.
- C8: a counterexample hunt admitted zero of 4000 samples and measured nothing. Rebuilt to
  construct inside the filter; 74 of 265 qualified.

## What blocks the close

The route's top link - the implication from the criterion to the target - rests on a
classical criterion the estate does not hold. Established by the estate's own index over
50,462 files from two independent query directions, not by recollection. A typed SOURCE
request (RQ12) is filed. The campaign will not fabricate the statement or its attribution.

**The target remains OPEN.** Nothing in this epoch proves RH. The epoch's result is that a
criterion is nearly proved and its implication to RH cannot be sourced from inside the
estate.

## Open

- RQ12, the classical source. Nothing else on the lower half.

## Round 50 addendum: the tail is certified

`certify_tail.py` / `.out.txt` closes the lower half's last opening in exact rational
interval arithmetic (Machin pi bracket, explicitly remaindered exponential series,
reciprocal brackets for the negative exponentials, outward rounding throughout):

    tail upper bound at u=0 : 1.101398903229127086e-03
    Phi(0) lower bound      : 0.444625572414765635
    CERTIFIED relative tail : 2.477138004562849053e-03   ( < 1/300 )

u = 0 is the worst point, since E = e^{4u} >= 1 there and every tail term decays in E.

**The route's lower half is therefore complete**: exact rational certification of the
corner (epoch 21, transported here by the scaling invariance), exact rational
certification of the curvature requirement at every index, a kernel-sealed sign argument
for the crude-to-true comparison, and now an exact rational certification of the tail.

What remains is RQ12 alone - the implication from the criterion to the target. The
**target is still OPEN**, and it is open for a reason no computation in this campaign can
remove.

---

# RETRACTION, epoch 23 round 7 (absolute 604)

**The criterion this ledger certifies is NOT SUFFICIENT for the target. The route above
cannot reach RH, and no further work on it will change that.**

`criterion_is_not_sufficient.py` / `.out.txt`: of 3,059 constructed polynomials carrying a
provably non-real conjugate pair (explicit negative discriminant) and nonnegative
coefficients, **1,686 satisfy the criterion**.

`criterion_kill_audit.py` / `.out.txt` re-ran the kill with every objection removed - the
criterion demanded at every order the degree allows, shifts held interior, and both the
square-free and the original entry form: **1,445 of 2,284 still satisfy it, identically in
both forms.**

So the criterion is a genuine *necessary* condition on real-rooted sequences and nothing
more. Everything this ledger certifies about the theta object is a proof that the object
satisfies a condition that more than half of the non-real-rooted test family also satisfies.

## What survives

- Every kernel seal (receipts 068-080). They seal reductions, obstructions and identities,
  all of which remain true.
- The exact rational certifications (`certify_curvature.py`, `certify_tail.py`,
  `crude_le_true.py`). They prove what they say; what they say is not enough.
- Every instrument law, and the three self-convictions.
- The epoch-21 corner certification, unaffected.

## What is withdrawn

- The route's top link in all its forms (the hinge, its grades, the telescoping engine).
- RQ12, the source request. No source would have helped - the gap was not a citation.

## The self-conviction

SC15: the campaign certified a criterion's lower half across fifty rounds and banked it
before ever testing whether the criterion was strong enough to imply the target. The test
that killed it took one round. **Test a criterion's sufficiency for the target - against a
constructed family the target is false for - before investing any proof in it.**
