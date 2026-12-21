# Arithmetic leakage bound for the fixed-radius Jensen tomograph

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact geometric transfer plus classical zero-density input. **Not an RH proof.**

## 1. Fixed-radius field

For the finite positive-ordinate zero divisor

\[
\mathcal D_T=\sum_{0<\gamma\le T}m_\rho\delta_\rho
\]

in the complex plane, fix `r>0` and define

\[
k_r(z)=\log\frac r{|z|}\,\mathbf1_{0<|z|<r},
\qquad
J_{r,T}=k_r*\mathcal D_T.
\]

The post-export tomography packet proved the exact kernel mass

\[
\boxed{\int_{\mathbb C}k_r(z)\,dA(z)=\frac{\pi r^2}{2}.}
\tag{1}
\]

Hence

\[
\boxed{
\int_{\mathbb C}J_{r,T}(c)\,dA(c)
=\frac{\pi r^2}{2}Z(T).
}
\tag{2}
\]

## 2. Which zeros can leak outside a widened critical tube?

For `delta>=0`, define

\[
\Omega_{r,\delta}
=\{c:\ |\Re c-1/2|\ge r+\delta\}.
\]

A zero with horizontal displacement

\[
|\beta-1/2|\le\delta
\]

cannot contribute positive kernel mass anywhere in `Omega_(r,delta)`: every such center is at horizontal distance at least `r` from the zero, and the logarithmic kernel is supported strictly inside the radius-`r` disc.

Therefore only zeros satisfying

\[
|\beta-1/2|>\delta
\]

can contribute to the outer leakage. By functional-equation symmetry their multiplicity-counted number is

\[
2N(1/2+\delta,T).
\]

## 3. Exact `L^1` leakage inequality

Each contributing zero carries at most its full kernel mass `(pi r^2)/2` into the outer region. Therefore

\[
\boxed{
\int_{\Omega_{r,\delta}}J_{r,T}(c)\,dA(c)
\le
\pi r^2 N(1/2+\delta,T).
}
\tag{3}
\]

Dividing by (2),

\[
\boxed{
\frac{\int_{\Omega_{r,\delta}}J_{r,T}\,dA}
{\int_{\mathbb C}J_{r,T}\,dA}
\le
\frac{2N(1/2+\delta,T)}{Z(T)}.
}
\tag{4}
\]

Thus the **fraction of detector mass outside a widened critical tube is bounded by exactly the same tail fraction as the horizontal zero measure**.

## 4. Feed in Selberg/Jutila

Under

\[
N(\sigma,T)\ll_c T\log T\,T^{-c(\sigma-1/2)},
\]

and `Z(T) asymp T log T`, (4) gives

\[
\boxed{
\frac{\int_{\Omega_{r,\delta}}J_{r,T}\,dA}
{\int J_{r,T}\,dA}
\ll_c T^{-c\delta}.
}
\tag{5}
\]

At the natural scale `delta=u/log T`,

\[
\boxed{
\text{relative Jensen leakage beyond }r+u/\log T
\ll_c e^{-cu}.
}
\tag{6}
\]

This is a direct arithmetic constraint on the **actual detector field**, not merely on a moment extracted afterward.

## 5. Positivity-set area

Because

\[
\{J_{r,T}>0\}=\bigcup_\rho B(\rho,r),
\]

its part outside `Omega_(r,delta)` can only come from the same far-off zeros. A union bound gives

\[
\boxed{
\operatorname{Area}
\bigl(\{J_{r,T}>0\}\cap\Omega_{r,\delta}\bigr)
\le2\pi r^2N(1/2+\delta,T).
}
\tag{7}
\]

Thus zero density also limits the geometric area of distant detector islands.

## 6. What it does not do

The inequality controls **mass and area**, not the outermost support point. One exceptional off-line zero may create a tiny but distant radius-`r` island while contributing a vanishing fraction of total mass.

That is why (5) can be very strong and RH can still remain open: RH is the statement that there are **no such islands at all**.
