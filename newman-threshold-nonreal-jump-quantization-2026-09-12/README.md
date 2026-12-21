# Quantization of the final nonreal-zero jump at a hypothetical positive Newman threshold

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** conditional zeta-specific structural theorem; **not an RH proof**  
**Novelty:** targeted searches did not locate this exact collision-census formula; historical priority is **unverified**.

## 1. Executive statement

Assume hypothetically that the de Bruijn–Newman constant satisfies

\[
\Lambda>0.
\]

Published positive-time results imply that only finitely many zeros can remain nonreal near the threshold, and every nonreal zero approaching the threshold must land at a finite multiple real zero of `H_Lambda`.

The local Hermite collision law then quantizes the final number of nonreal zeros.

If the positive threshold collision sites are

\[
a_1,\dots,a_J>0
\]

with multiplicities

\[
m_1,\dots,m_J,
\]

then for all `t<Lambda` sufficiently close to `Lambda`, the total number `N_*(t)` of nonreal zeros of `H_t`, counted with multiplicity over the whole complex plane, is

\[
\boxed{
N_*(t)
=4\sum_{j=1}^J
\left\lfloor\frac{m_j}{2}\right\rfloor.
}
\tag{1}
\]

In particular,

\[
\boxed{N_*(t)\equiv0\pmod4}
\tag{2}
\]

near a hypothetical positive threshold.

A unique positive double-collision site is exactly the minimal final-jump geometry:

\[
\boxed{N_*(t)=4.}
\tag{3}
\]

---

## 2. Published global inputs

The theorem uses the following external facts about the Riemann heat family.

1. **Threshold property.** `H_t` has only real zeros exactly for `t>=Lambda`.
2. **Positive-time finiteness.** Ki–Kim–Lee prove that for every fixed positive time all but finitely many zeros are real and simple.
3. **Uniform high-zero control near a positive threshold.** Polymath-style positive-time estimates prevent nonreal zeros from escaping to arbitrarily large real part on a compact time interval bounded away from zero.
4. **Strip control.** The de Bruijn strip theorem bounds imaginary parts on the same compact time range.
5. **Finite attainment.** These facts plus compactness and the implicit-function theorem imply that if `Lambda>0`, at least one finite real multiple zero occurs at `t=Lambda`.

Together they imply more: the complete set of threshold multiple zeros is finite, and every nonreal zero at times sufficiently close below `Lambda` lies in a small neighborhood of one of them.

---

## 3. There is no collision at the origin

For the Riemann kernel,

\[
H_t(0)
=
\int_0^\infty e^{tu^2}\Phi(u)\,du.
\]

The classical theta kernel `Phi` is positive, hence

\[
\boxed{H_t(0)>0.}
\tag{4}
\]

Therefore `x=0` is never a zero and every threshold collision site occurs in an even pair

\[
+a_j,-a_j.
\]

Evenness also forces the two sites in each pair to have the same multiplicity.

---

## 4. Local Hermite census at one real collision site

Let `a` be a threshold zero of multiplicity `m`.

The standard local heat-collision scaling gives, for

\[
\delta=\Lambda-t>0,
\]

the `m` local zero branches

\[
\boxed{
x_\xi(\Lambda-\delta)
=a+2i\xi\sqrt\delta+O(\delta),
}
\tag{5}
\]

where `xi` ranges over the `m` real simple zeros of the relevant Hermite polynomial.

Hermite zeros are symmetric about zero.

- If `m` is even, none of the Hermite zeros is zero, so **all `m` local branches are nonreal** just below the threshold.
- If `m` is odd, exactly one Hermite zero equals zero; that one branch remains real to leading order, while the remaining `m-1` branches occur in nonreal conjugate pairs.

Hence one real threshold site of multiplicity `m` contributes exactly

\[
\boxed{
2\left\lfloor\frac m2\right\rfloor
}
\tag{6}
\]

nonreal zeros immediately below the threshold.

---

## 5. Evenness doubles the local census

The positive site `+a_j` and its negative partner `-a_j` have the same multiplicity `m_j`.

Thus the pair contributes

\[
2\times
2\left\lfloor\frac{m_j}{2}\right\rfloor
=
\boxed{
4\left\lfloor\frac{m_j}{2}\right\rfloor
}
\tag{7}
\]

nonreal zeros.

Summing over the finitely many positive threshold sites yields (1).

---

## 6. Why there are no uncounted nonreal zeros

Choose pairwise disjoint small neighborhoods of every threshold multiple zero.

Outside those neighborhoods, every threshold zero is simple. On any fixed compact region, the implicit-function theorem keeps those simple branches real for nearby real times.

The positive-time high-zero theorem supplies a uniform real-zero region outside a sufficiently large compact set, while strip control prevents an escaping imaginary direction.

Therefore, for `t<Lambda` sufficiently close to `Lambda`, **every** nonreal zero lies in one of the local multiple-zero neighborhoods already counted by the Hermite expansions.

So the local census is the global census near the threshold.

---

## 7. Collision dictionary

Formula (1) gives an immediate threshold dictionary.

| positive collision geometry at `t=Lambda` | final `N_*(t)` just below |
|---|---:|
| one double site (`m=2`) | 4 |
| one triple site (`m=3`) | 4 |
| two double sites | 8 |
| one quadruple site (`m=4`) | 8 |
| double + triple | 8 |
| one quintuple site (`m=5`) | 8 |

Thus `N_*=4` does not by itself distinguish multiplicity two from three, but it **does** force exactly one positive collision site and multiplicity `m in {2,3}`.

If one separately excludes odd multiplicity at the threshold, then

\[
N_*=4
\quad\Longleftrightarrow\quad
\text{one positive double-collision site}.
\]

---

## 8. Connection to the Hausdorff minimax geometry

The multi-site Hausdorff theorem separates:

- `J=1`, where a characteristic slope can cancel first-order phase;
- `J>=2`, where the optimal minimax sensitivity is strictly positive.

The present theorem provides a discrete observable for that distinction.

In particular,

\[
\boxed{
N_*(t)=4
\Longrightarrow
J=1
}
\tag{8}
\]

for all sufficiently near-threshold `t<Lambda`.

Therefore a certified final nonreal-zero count of four would collapse the **site-count** side of the Hausdorff minimax dichotomy to the unique-site branch, even before resolving whether the unique multiplicity is two or three.

This turns an abstract geometric question into an argument-principle counting target.

---

## 9. New executable target

The theorem suggests a concrete program:

1. make the Ki–Kim–Lee / Polymath positive-time high-zero cutoff effective at selected `t>0`;
2. use a rigorous argument principle below that cutoff to count every nonreal zero;
3. build the integer-valued staircase `N_*(t)`;
4. if a positive threshold exists, resolve its final plateau / jump;
5. feed the resulting integer directly into the collision/Hausdorff geometry.

An independent 2026 public research plan located during the literature search also proposes an effective Ki–Kim–Lee nonreal-zero census. That is adjacent external evidence that this computational target is natural; it is not used in the proof above.

---

## 10. Literature boundary

The following ingredients are external/classical:

- de Bruijn–Newman threshold theory;
- Ki–Kim–Lee positive-time finiteness and eventual simplicity;
- Polymath positive-time high-zero localization;
- local Hermite scaling at finite-multiplicity heat collisions;
- symmetry of Hermite zeros.

Polymath discussions explicitly introduce the finite nonreal-zero count `N_*(t)` and use its final disappearance at `Lambda` to infer a multiple threshold zero when `Lambda>0`.

The exact multiplicity census (1), its mod-4 consequence, and its use as a switch for the Hausdorff site-count dichotomy were not located in the targeted search. Historical priority remains unverified.

---

## 11. Non-claims

This note does **not** claim:

- that `Lambda>0`;
- a computed value of `N_*(t)` for the Riemann family;
- uniqueness of the threshold collision site;
- that the threshold multiplicity is two;
- RH or its negation;
- settled historical novelty.

It converts hypothetical threshold geometry into an exact integer census that can be targeted computationally and analytically.