"""25-node exact quadrature with outward fixed-point Taylor exponential bounds.
The faster exponential bounds are valid for all rational z in [0,7]; no floats
participate in any acceptance decision. Standalone standard-library program.
"""
import rational_core as rc
from fractions import Fraction as F

def exp_pos_br_fixed(z):
    assert isinstance(z,F) and 0<=z<=7
    S=rc.S
    zlo=rc.down(z); zhi=rc.up(z)
    tl=th=S
    sl=sh=S
    for k in range(1,120):
        tl=(tl*zlo)//(S*k)
        th=rc.ceil_div(th*zhi,S*k)
        sl+=tl;sh+=th
    nxt=rc.ceil_div(th*zhi,S*120)
    rem=rc.ceil_div(nxt*121*S,121*S-zhi)
    return sl,sh+rem

# Each fixed-point lower/upper term encloses z**k/k! for the true rational z.
# The positive series tail is bounded by the geometric ratio z/(T+2).
rc.exp_pos_br=exp_pos_br_fixed
import theta_certificate_25node_low9 as quad
quad.exp_pos_br=exp_pos_br_fixed

if __name__=='__main__':
    import argparse,time,json
    p=argparse.ArgumentParser();p.add_argument('--cells',type=int,default=3600)
    p.add_argument('--workers',type=int,default=4);p.add_argument('--output',default='rank18_low9_25n_fast_raw.json')
    a=p.parse_args();t=time.monotonic()
    data=quad.compute_adaptive(a.cells,a.workers,rank=18,terms=6)
    data['method']='25-node (26th derivative) with outward fixed-point exp Taylor; first 9 moments; '+data['method']
    data['elapsed_seconds']=round(time.monotonic()-t,3)
    json.dump(data,open(a.output,'w'),indent=2)
    for x in data['moment_bounds']:
        print(x['j'],'interval_width_1e90',int(x['hi_scaled_1e90'])-int(x['lo_scaled_1e90']),'quad',x['quadrature_error'],flush=True)
    print('elapsed',data['elapsed_seconds'],flush=True)
