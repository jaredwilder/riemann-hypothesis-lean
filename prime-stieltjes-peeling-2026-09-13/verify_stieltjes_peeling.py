from __future__ import annotations
import mpmath as mp

mp.mp.dps = 80

def tau_from(gamma, d):
    gamma=mp.mpf(gamma); d=mp.mpf(d)
    return mp.mpc(gamma*gamma+mp.mpf('0.25')-d*d, 2*d*gamma)

def first_negative_phase_index(x, gamma, d):
    tau=tau_from(gamma,d)
    theta=mp.arg(mp.mpf(x)+tau)
    n=0
    while mp.cos((n+1)*theta) >= 0:
        n += 1
        if n > 2_000_000:
            raise RuntimeError("phase search failed")
    approx=mp.pi*mp.mpf(gamma)/(4*mp.mpf(d))
    return theta,n,approx

def forward_difference(vals):
    vals=list(vals)
    while len(vals)>1:
        vals=[vals[i+1]-vals[i] for i in range(len(vals)-1)]
    return vals[0]

def main():
    print("PRIME-SIDE STIELTJES PEELING VERIFIER")
    ok=True
    for gamma,d in [('14.134725','.25'),('14.134725','.10'),('100','.10'),('1000','.10')]:
        theta,n,approx=first_negative_phase_index('2',gamma,d)
        ratio=mp.mpf(n)/approx
        print(f"gamma={gamma} d={d} theta={mp.nstr(theta,14)} first_negative_n={n} asymptotic={mp.nstr(approx,14)} ratio={mp.nstr(ratio,12)}")

    # Exact finite-difference identity for a mixed real/nonreal synthetic divisor.
    x=mp.mpf('2'); eta=mp.mpf('0.125')
    t=tau_from('12','.2')
    taus=[mp.mpf('5.5'),mp.mpf('20.25'),t,mp.conj(t)]
    maxerr=mp.mpf('0')
    for n in [1,2,3,6,10]:
        def h(xx):
            return sum(1/(xx+tau) for tau in taus)
        fd=forward_difference([h(x+j*eta) for j in range(n+1)])
        q=(-1)**n*fd/(mp.factorial(n)*eta**n)
        rhs=sum(1/mp.fprod([x+tau+j*eta for j in range(n+1)]) for tau in taus)
        err=abs(q-rhs)
        maxerr=max(maxerr,err)
    print("finite_difference_identity_max_error", mp.nstr(maxerr,8))
    ok &= maxerr < mp.mpf('1e-70')

    # Demonstrate why peeling is load-bearing.
    gamma=mp.mpf('14.134725'); d=mp.mpf('.1')
    tau=tau_from(gamma,d); theta=mp.arg(x+tau); r=abs(x+tau)
    n=0
    while mp.cos((n+1)*theta)>=0: n+=1
    pair_scaled=2*mp.cos((n+1)*theta)
    low=mp.mpf('5.5')
    lower_to_pair=(r/(x+low))**(n+1)/2
    print("peeled_pair_first_negative_n", n)
    print("peeled_pair_scaled_value", mp.nstr(pair_scaled,15))
    print("unpeeled_lower_pole_to_pair_log10_ratio", mp.nstr(mp.log10(lower_to_pair),15))
    ok &= pair_scaled < 0

    print("VERDICT", "PASS" if ok else "FAIL")
    if not ok:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
