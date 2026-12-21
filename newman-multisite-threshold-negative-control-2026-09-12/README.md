# Multi-site Newman-threshold collisions are possible in polynomial heat flow

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact negative-control theorem for finite polynomial backward heat flow; **not an RH result**  
**Novelty:** not asserted. Real-root preservation of backward polynomial heat flow is classical (Pólya–Benz). The purpose of this note is to falsify a tempting generic uniqueness lemma for the Xi threshold program.

## 1. Statement

Fix distinct positive real numbers `a != b` and define the even real-rooted polynomial

\[
P_0(x)=(x^2-a^2)^2(x^2-b^2)^2.
\]

Evolve it by the same backward heat equation convention used in the de Bruijn–Newman program:

\[
\partial_tP_t=-\partial_x^2P_t,
\qquad
P_t=e^{-tD^2}P_0.
\]

Then:

1. at `t=0`, `P_0` has simultaneous double zeros at `+/-a` and `+/-b`;
2. for every `t>0`, `P_t` is real-rooted by the classical Pólya–Benz hyperbolicity-preserver theorem;
3. for all sufficiently small `t<0`, each of the four double zeros splits into a nonreal conjugate pair;
4. hence `t=0` is a genuine first real-rootedness threshold with **multiple distinct simultaneous collision sites**.

Therefore:

> **Heat-flow structure, evenness, and first-threshold real-rootedness do not imply uniqueness of the collision site.**

Any proof that the Riemann Xi heat flow has a unique threshold collision site would need genuinely Xi-specific input.

## 2. Exact local split

Let `r` be one of the four roots `+/-a,+/-b`. Write

\[
P_0(x)=(x-r)^2G_r(x),
\qquad G_r(r)\ne0.
\]

For small `t`,

\[
P_t=P_0-tP_0''+O(t^2).
\]

Set `x=r+u`. Since

\[
P_0(r+u)=G_r(r)u^2+O(u^3),
\qquad
P_0''(r)=2G_r(r),
\]

we obtain

\[
P_t(r+u)
=G_r(r)(u^2-2t)+O(u^3)+O(tu)+O(t^2).
\]

The two local branches therefore satisfy

\[
\boxed{u_\pm(t)=\pm\sqrt{2t}+O(t)}
\qquad(t\downarrow0),
\]

while for `t=-s<0`,

\[
\boxed{u_\pm(-s)=\pm i\sqrt{2s}+O(s)}.
\]

Thus every double root splits along the real axis on the real-rooted side and off the real axis on the opposite side.

Because the four collision sites are distinct, the local neighborhoods may be chosen disjoint, so all four splits occur simultaneously.

## 3. Global real-rooted side

The classical Pólya–Benz theorem states that if a polynomial has only real zeros, then its backward heat evolution

\[
e^{-tD^2}p
\]

remains real-rooted for `t>0` (up to harmless normalization conventions in the heat parameter).

Since `P_0` is real-rooted, every `P_t` with `t>0` is real-rooted.

Combined with the local nonreal splitting for `t<0`, this makes `t=0` a genuine threshold for this control family.

## 4. Why this matters to the RH estate

The current Xi/Newman mining produced two different Hausdorff-conditioning regimes near a hypothetical positive threshold:

- one collision site can support a characteristic ridge with cubic phase delay, giving a `delta^(-3/2)` safe scale;
- multiple distinct collision sites cannot share one neutral Hausdorff slope, and the minimax barrier returns to the generic `delta^(-1/2)` scale.

A natural next hope was to prove that a first heat-flow threshold can have only one collision site.

This control kills that hope at the generic level.

The finite polynomial class already admits simultaneous distinct collision sites at the first threshold. Therefore any uniqueness theorem for the actual Riemann Xi heat flow must use information absent from generic heat-flow geometry—for example Xi-specific kernel structure, arithmetic, or global zero interaction.

## 5. What is not claimed

This note does **not** claim:

- that the Riemann Xi threshold has more than one collision site;
- that `Lambda>0`;
- RH or its negation;
- novelty of the Pólya–Benz preservation theorem;
- that every multi-site collision has the exact polynomial form above.

It is a negative control: it removes a false generic lemma from the live proof architecture.
