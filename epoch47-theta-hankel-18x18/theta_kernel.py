"""Rigorous fixed-point interval enclosure for the positive Riemann theta kernel."""
from rational_core import PI_LO,PI_HI,mul_lo,mul_hi,damp_br

def kernel_interval(n,e,e5,e9):
    dlo,dhi=damp_br(n,e[0],e[1])
    poslo=mul_lo(mul_lo(2*n**4*PI_LO,PI_LO),mul_lo(e9[0],dlo))
    poshi=mul_hi(mul_hi(2*n**4*PI_HI,PI_HI),mul_hi(e9[1],dhi))
    neglo=mul_lo(3*n*n*PI_LO,mul_lo(e5[0],dlo))
    neghi=mul_hi(3*n*n*PI_HI,mul_hi(e5[1],dhi))
    return poslo-neghi,poshi-neglo

