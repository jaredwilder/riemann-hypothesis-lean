#!/usr/bin/env python3
"""Exact rational 23-node closed Newton-Cotes, degree-23, 24th derivative signed Peano-kernel bound.
The sign is checked exactly using rational Bernstein coefficients.
"""
from fractions import Fraction as F
from math import factorial,comb
import json,time,argparse,multiprocessing
from rational_core import S,PI_LO,PI_HI,exp_pos_br,mul_lo,mul_hi,down,up,damp_br
from theta_kernel import kernel_interval
from rational_core import exp_neg_point
def tail_upper(j):
    """Exact rational tails for integral over [0,5] and omitted n>=7 on [0,infinity).

    For x=5+t>=5: pi*exp(5)>466, exp(t)>=1+t,
    2*pi*pi<20 and exp(45/4)<100000. Thus, for n<=6,
    K_n(x) <= 2_000_000*n^4*exp(-466*n*n)*exp(-(466*n*n-9/4)*t).
    For n>=7, the old global omitted-series bound remains valid.
    """
    n=TERMS+1
    assert n>=7 and F(n+1,n)**4*F(3,8)**(2*n+1)<F(1,21)
    assert PI_LO*exp_pos_br(F(5))[0]>466*S*S
    assert 2*PI_HI*PI_HI<20*S*S
    assert exp_pos_br(F(45,8))[1] < 300*S
    far_n=F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
    far_x=F(0)
    for n in range(1,TERMS+1):
        a=F(466*n*n)-F(9,4)
        integ=sum(F(comb(j,k)*5**(j-k)*factorial(k),1)/a**(k+1) for k in range(j+1))
        far_x+=F(2_000_000*n**4)*F(exp_neg_point(466*n*n*S,False),S)*integ
    return far_n+far_x

RANK=8
JMAX=4*RANK
TERMS=6
D=24
WEIGHTS=(396760150748100749, 4054224577185990856, -9769952350703592201, 52814372030858086000, -185725956712873196125, 564962631092201617704, -1398255260672818346799, 2909418482487944311104, -5088634047161265768750, 7561792833605138282000, -9566662755974308156106, 10348773534693654143136, -9566662755974308156106, 7561792833605138282000, -5088634047161265768750, 2909418482487944311104, -1398255260672818346799, 564962631092201617704, -185725956712873196125, 52814372030858086000, -9769952350703592201, 4054224577185990856, 396760150748100749)
WEIGHT_DEN=37556196837868800000
NODES=23
for k in range(D):
    assert sum(F(w,WEIGHT_DEN)*F(q,NODES-1)**k for q,w in enumerate(WEIGHTS))==F(1,k+1),k
def peano_constant_exact():
    """Exact sign certificate of order-D Peano kernel via Bernstein positivity.
    This is the mathematical quadrature error theorem, not a sample check.
    """
    nodes=[F(q,NODES-1) for q in range(NODES)]
    for k in range(NODES-1):
        a=nodes[k]; h=nodes[k+1]-a
        co=[F(0) for _ in range(D+1)]
        for j in range(D+1):
            co[j]+=F(comb(D,j),D)*((1-a)**(D-j))*((-h)**j)
            if j<=D-1:
                for i in range(k+1,NODES):
                    co[j]-=F(WEIGHTS[i],WEIGHT_DEN)*comb(D-1,j)*(nodes[i]-a)**(D-1-j)*(-h)**j
            co[j]/=factorial(D-1)
        # Exact dyadic subdivision of the Bernstein sign certificate.
        # Some high-order Newton–Cotes kernels need local Bernstein patches.
        certified=False
        for splits in (1,2,4,8,16,32,64):
            all_negative=True
            for patch in range(splits):
                u=F(patch,splits); step=F(1,splits)
                local=[sum(co[i]*comb(i,j)*u**(i-j)*step**j for i in range(j,D+1)) for j in range(D+1)]
                bern=[sum(local[j]*F(comb(i,j),comb(D,j)) for j in range(i+1)) for i in range(D+1)]
                if not all(b<=0 for b in bern):
                    all_negative=False;break
            if all_negative:
                certified=True;break
        assert certified,('Peano kernel sign unproved',k)
    integral_error=F(1,D+1)-sum(F(WEIGHTS[i],WEIGHT_DEN)*nodes[i]**D for i in range(NODES))
    assert integral_error<0
    return -integral_error/factorial(D)
ERR_C=peano_constant_exact()
assert ERR_C>0

def powers(xlo,xhi,jmax):
    lo=[S];hi=[S]
    for _ in range(jmax):
        lo.append(mul_lo(lo[-1],xlo));hi.append(mul_hi(hi[-1],xhi))
    return lo,hi

def bell_upper(t,z):
    q=[S]
    for n in range(1,D+1):
        val=0
        for k in range(1,n+1):
            val+=comb(n-1,k-1)*mul_hi(t if k==1 else z,q[n-k])
        q.append(val)
    return q

def compute_segment(left,right,cells):
    N=cells;h=(right-left)/N
    steps={p:[exp_pos_br(p*h*F(q,NODES-1)) for q in range(NODES)] for p in (F(1),F(5,4),F(9,4))}
    if left:
        def exp_start(p):
            half=exp_pos_br(p*left/2)
            return (mul_lo(half[0],half[0]),mul_hi(half[1],half[1]))
        e,e5,e9=exp_start(F(1)),exp_start(F(5,4)),exp_start(F(9,4))
    else:e=e5=e9=(S,S)
    count=JMAX//2+1
    vals_lo=[0]*count;vals_hi=[0]*count;deriv=[0]*count
    err_factor=h**(D+1)*ERR_C
    for idx in range(N):
        a=left+idx*h;b=a+h
        nodes=[]
        for q in range(NODES):
            E=(mul_lo(e[0],steps[F(1)][q][0]),mul_hi(e[1],steps[F(1)][q][1]))
            E5=(mul_lo(e5[0],steps[F(5,4)][q][0]),mul_hi(e5[1],steps[F(5,4)][q][1]))
            E9=(mul_lo(e9[0],steps[F(9,4)][q][0]),mul_hi(e9[1],steps[F(9,4)][q][1]))
            klo=khi=0
            for n in range(1,TERMS+1):
                l,r=kernel_interval(n,E,E5,E9)
                klo+=l;khi+=r
            klo=max(0,klo)
            x=a+h*F(q,NODES-1)
            pl,ph=powers(down(x),up(x),JMAX)
            nodes.append((pl,ph,klo,khi))
        eb=(mul_lo(e[0],steps[F(1)][NODES-1][0]),mul_hi(e[1],steps[F(1)][NODES-1][1]))
        e5b=(mul_lo(e5[0],steps[F(5,4)][NODES-1][0]),mul_hi(e5[1],steps[F(5,4)][NODES-1][1]))
        e9b=(mul_lo(e9[0],steps[F(9,4)][NODES-1][0]),mul_hi(e9[1],steps[F(9,4)][NODES-1][1]))
        b_powers=powers(down(b),up(b),JMAX)[1]
        bell_terms=[]
        for n in range(1,TERMS+1):
            dlo,dhi=damp_br(n,e[0],e[1]);z=mul_hi(n*n*PI_HI,eb[1])
            pos=mul_hi(mul_hi(2*n**4*PI_HI,PI_HI),mul_hi(e9b[1],dhi))
            neg=mul_hi(3*n*n*PI_HI,mul_hi(e5b[1],dhi))
            bell_terms.append((pos,bell_upper(up(F(9,4))+z,z)))
            bell_terms.append((neg,bell_upper(up(F(5,4))+z,z)))
        for ki,j in enumerate(range(0,JMAX+1,2)):
            lo=hi=0
            for (pl,ph,klo,khi),w in zip(nodes,WEIGHTS):
                if w>=0:
                    lo+=w*mul_lo(pl[j],klo)
                    hi+=w*mul_hi(ph[j],khi)
                else:
                    lo+=w*mul_hi(ph[j],khi)
                    hi+=w*mul_lo(pl[j],klo)
            vals_lo[ki]+=lo;vals_hi[ki]+=hi
            bd=0
            for amp,B in bell_terms:
                bracket=0
                for k in range(min(D,j)+1):
                    bracket+=comb(D,k)*factorial(j)//factorial(j-k)*mul_hi(b_powers[j-k],B[D-k])
                bd+=mul_hi(amp,bracket)
            deriv[ki]+=bd
        e,e5,e9=eb,e5b,e9b

    return {'left':str(left),'right':str(right),'cells':N,
            'clo':[F(v,S)*h/WEIGHT_DEN for v in vals_lo],
            'chi':[F(v,S)*h/WEIGHT_DEN for v in vals_hi],
            'err':[F(v,S)*h**(D+1)*ERR_C for v in deriv]}

def compute_adaptive(cells,workers,rank=8,terms=6):
    global RANK,JMAX,TERMS
    RANK=rank;JMAX=4*rank;TERMS=terms
    assert 3<=TERMS<=12 and 3<=RANK<=22
    from math import exp,log,pi,factorial,comb
    def rough_bound(x,j=28):
        total=0.0
        for n in range(1,TERMS+1):
            z=pi*n*n*exp(x)
            for amp,alpha in ((2*pi*pi*n**4,2.25),(3*pi*n*n,1.25)):
                A=amp*exp(alpha*x-z)
                B=[1.0]
                for k in range(1,D+1):
                    B.append(sum(comb(k-1,m-1)*(alpha+z if m==1 else z)*B[k-m] for m in range(1,k+1)))
                total+=A*sum(comb(D,k)*factorial(j)//factorial(j-k)*x**(j-k)*B[D-k] for k in range(D+1))
        return total
    segments=[(F(i,4),F(i+1,4)) for i in range(20)]
    # Candidate allocation uses floats, but certificate correctness is independent of allocation.
    weight=[max(rough_bound(float((a+b)/2)),1e-100)**(1/(D+1)) for a,b in segments]
    floor=6
    remaining=cells-floor*len(segments)
    assert remaining>0
    counts=[floor+int(remaining*v/sum(weight)) for v in weight]
    for i in range(cells-sum(counts)):counts[i%len(counts)]+=1
    assert sum(counts)==cells
    jobs=[(a,b,n) for (a,b),n in zip(segments,counts)]
    with multiprocessing.Pool(workers) as pool:
        parts=pool.starmap(compute_segment,jobs)
    output=[]
    for ki,j in enumerate(range(0,JMAX+1,2)):
        clo=sum((part['clo'][ki] for part in parts),F(0))
        chi=sum((part['chi'][ki] for part in parts),F(0))
        err=sum((part['err'][ki] for part in parts),F(0))
        tail=tail_upper(j)
        lo=clo-err;hi=chi+err+tail
        assert lo>0,(j,float(lo))
        output.append({'j':j,'lo_scaled_1e90':str(down(lo)),'hi_scaled_1e90':str(up(hi)),
                       'lo_float':float(lo),'hi_float':float(hi),'relative_width':float((hi-lo)/((hi+lo)/2)),
                       'quadrature_error':float(err),'tail_upper':float(tail)})
    return {'method':'adaptive outward rational 23-node Newton-Cotes X=5 with exact signed Peano kernel, 24th derivative',
            'N':cells,'rank':RANK,'n_terms':TERMS,'moment_bounds':output,'quadrature_error_coefficient':str(ERR_C),
            'segments':[{'left':str(a),'right':str(b),'cells':n} for a,b,n in jobs]}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--cells',type=int,default=6000);p.add_argument('--rank',type=int,default=8);p.add_argument('--terms',type=int,default=6);p.add_argument('--workers',type=int,default=4);p.add_argument('--output',default='moments_adaptive.json');args=p.parse_args()
    st=time.monotonic();r=compute_adaptive(args.cells,args.workers,args.rank,args.terms)
    r['elapsed_seconds']=round(time.monotonic()-st,3)
    with open(args.output,'w') as f:json.dump(r,f,indent=2)
    for x in r['moment_bounds']:print(x['j'],x['relative_width'],'quadrature',x['quadrature_error'])
    print('segments',r['segments'])
    print('elapsed',r['elapsed_seconds'])
