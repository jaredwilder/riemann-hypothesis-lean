from fractions import Fraction as F
from math import lcm
from pathlib import Path
N=25
nodes=[F(i,N-1) for i in range(N)]
w=[]
for i,t in enumerate(nodes):
  poly=[F(1)];den=F(1)
  for j,x in enumerate(nodes):
    if i==j:continue
    den*=t-x
    new=[F(0)]*(len(poly)+1)
    for k,a in enumerate(poly):
      new[k]-=a*x;new[k+1]+=a
    poly=new
  w.append(sum(a/F(k+1) for k,a in enumerate(poly))/den)
q=1
for a in w:q=lcm(q,a.denominator)
ints=[int(a*q) for a in w]
assert all(sum(F(ints[i],q)*nodes[i]**k for i in range(N))==F(1,k+1) for k in range(N+1))
s=Path('theta_certificate_23node_low9.py').read_text()
import re
s=s.replace('"""Exact rational 23-node closed Newton-Cotes, degree-23, 24th derivative signed Peano-kernel bound.', '"""Exact rational 25-node closed Newton-Cotes, degree-25, 26th derivative signed Peano-kernel bound.')
s=s.replace('D=24','D=26')
s=re.sub(r'WEIGHTS=\(.*?\)\nWEIGHT_DEN=\d+\nNODES=23',f'WEIGHTS={tuple(ints)}\nWEIGHT_DEN={q}\nNODES=25',s,flags=re.S)
s=s.replace('23-node Newton-Cotes','25-node Newton-Cotes')
Path('theta_certificate_25node_low9.py').write_text(s)
print('25-node weight denominator digits',len(str(q)),'weight numerator max digits',max(len(str(abs(i))) for i in ints))
print('Coefficient count',len(ints));print('Peano sign proof starting',flush=True)
