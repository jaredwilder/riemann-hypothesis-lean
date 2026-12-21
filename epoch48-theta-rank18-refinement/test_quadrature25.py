import unittest
from fractions import Fraction as F
from math import factorial
import theta_certificate_25node_low9 as q
from theta25_fast_driver import exp_pos_br_fixed
from rational_core import exp_pos_br as wrapped

class CertifiedRuleTests(unittest.TestCase):
    def test_26th_derivative_sign(self):
        self.assertGreater(q.ERR_C,0)
        self.assertEqual(q.D,26)
        self.assertEqual(q.NODES,25)
    def test_polynomial_exactness(self):
        for k in range(26):
            lhs=sum(F(w,q.WEIGHT_DEN)*F(i,24)**k for i,w in enumerate(q.WEIGHTS))
            self.assertEqual(lhs,F(1,k+1))
    def test_exponential_outward(self):
        # Exact rational Taylor oracle with 120 terms; no machine floats.
        for x in (F(0),F(1,1000),F(1,8),F(2),F(23,7),F(5)):
            lo,hi=exp_pos_br_fixed(x)
            partial=F(0);term=F(1)
            for n in range(120):
                if n>0:term*=x/n
                partial+=term
            tail=term*x/120/(1-x/F(121))
            self.assertLessEqual(F(lo,q.S),partial)
            self.assertGreaterEqual(F(hi,q.S),partial+tail)
if __name__=='__main__':unittest.main()
