# Generic-center unique Cayley-dominant quartet

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact corollary to Epoch 38. **RH remains open.**

## 1. Escape in a rational coordinate

For an off-line right-half zero representative

\[
u=a+i\gamma,
\qquad a>0,
\]

and Euler center `c>1/2`, Epoch 38 defines

\[
g_c(u)
=\frac12\log
\frac{(c+a)^2+\gamma^2}{(c-a)^2+\gamma^2}.
\]

Set `r^2=|u|^2=a^2+gamma^2`. A direct calculation gives

\[
\boxed{
\tanh g_c(u)
=\frac{2ac}{c^2+r^2}.
}
\tag{1}
\]

Because `tanh` is strictly increasing on the positive real axis, equality of two Cayley escapes is equivalent to equality of the rational quantities in (1).

---

## 2. Two distinct quartets can tie at at most one center

Let

\[
u_1=a_1+i\gamma_1,
\qquad
u_2=a_2+i\gamma_2
\]

represent two distinct symmetric quartets. Put `r_j^2=|u_j|^2`.

Then

\[
g_c(u_1)=g_c(u_2)
\]

if and only if

\[
\frac{a_1}{c^2+r_1^2}
=
\frac{a_2}{c^2+r_2^2}.
\]

Equivalently,

\[
\boxed{
(a_1-a_2)c^2
=a_2r_1^2-a_1r_2^2.
}
\tag{2}
\]

If `a_1 != a_2`, equation (2) determines at most one real value of `c^2`, hence at most one admissible positive center.

If `a_1=a_2`, equation (2) can hold only when `r_1=r_2`, hence `|gamma_1|=|gamma_2|`. With the conjugation and functional-equation symmetries already grouped into one quartet, this is the same quartet rather than a distinct one.

Therefore:

\[
\boxed{
\text{two distinct off-line quartets tie in Cayley escape at at most one Euler center.}
}
\tag{3}
\]

---

## 3. Countable exceptional set

The nontrivial zeros of zeta form a countable set, hence the set of unordered pairs of distinct off-line quartets is countable.

For each pair, (3) contributes at most one exceptional center. Thus there exists a countable set

\[
\boxed{\mathcal E\subset(1/2,\infty)}
\tag{4}
\]

such that for every

\[
c\in(1/2,\infty)\setminus\mathcal E,
\]

all distinct off-line quartets have distinct Cayley escapes.

In particular, if RH is false, Epoch 38 guarantees that the positive maximum escape is attained. At every generic center `c notin E`, that maximizer is unique.

Hence

\[
\boxed{
RH\text{ false}
\Longrightarrow
\text{for every generic center }c,
\text{ the Cayley-dominant cluster consists of exactly one quartet.}
}
\tag{5}
\]

Because a countable set has empty interior, every nonempty interval of admissible centers contains generic centers.

---

## 4. Consequence

Epoch 38 reduced the full infinite zero spectrum to a finite exponentially dominant off-line cluster plus a strict subdominant remainder.

The present corollary sharpens that reduction: after choosing a generic center, the dominant object is an **isolated rank-four quartet** with exact inertia `(2+,2-)`.

Thus competing-off-line cluster masking is not intrinsically part of the global dominant-radius problem. It is needed only if one insists on a center lying in the countable tie set.

The remaining obstruction is arithmetic: exclude the isolated dominant quartet's negative Toeplitz signature using the Euler/Laguerre/archimedean representation.

---

## 5. Scope

This theorem does not prove RH and gives no quantitative lower bound on the escape gap between the dominant and second quartet as the center varies. Such a quantitative gap would be needed to combine the fixed-center dominance theorem uniformly with a center-dependent finite-order arithmetic construction.

The exact conclusion is qualitative but strong: **generic choice of Euler center removes all ties at the dominant Cayley radius.**