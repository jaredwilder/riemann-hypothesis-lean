"""Pure-stdlib, proof-deciding exact integer congruence/Gershgorin certificate.
Numerical preprocessing plays NO role in proof decisions. A fixed integer B is
loaded as arbitrary data and only exact interval congruence accepts a theorem.
"""
import json,sys
from certify_hankel_fast import coefficient_intervals,P

def verify(data_path,B_path):
 data=json.load(open(data_path))
 claim=json.load(open(B_path))
 n=int(claim['rank']);Q=10**int(claim['qdigits'])
 assert n==17 and len(data['moment_bounds'])==35 and Q>0
 mu=coefficient_intervals(data['moment_bounds'])
 result={}
 for shift in (0,1):
  B=[[int(x) for x in row] for row in claim['matrices'][str(shift)]]
  assert len(B)==n and all(len(row)==n for row in B)
  H=[[mu[i+j+shift] for j in range(n)] for i in range(n)]
  mid=[[lo+hi for lo,hi in row] for row in H]
  rad=[[hi-lo for lo,hi in row] for row in H]
  C=[[sum(B[i][k]*mid[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
  E=[[sum(abs(B[i][k])*rad[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
  D=[[sum(C[i][k]*B[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
  R=[[sum(E[i][k]*abs(B[j][k]) for k in range(n)) for j in range(n)] for i in range(n)]
  assert all(D[i][j]==D[j][i] for i in range(n) for j in range(n))
  gap=[D[i][i]-R[i][i]-sum(abs(D[i][j])+R[i][j] for j in range(n) if j!=i) for i in range(n)]
  result[str(shift)]={'certified':all(v>0 for v in gap),'strict_rows':sum(v>0 for v in gap),
   'min_gap_scaled_integer':str(min(gap)),'denominator':str(2*P*Q*Q)}
 return result

if __name__=='__main__':
 r=verify(sys.argv[1],sys.argv[2]);print(json.dumps({s:{'certified':x['certified'],'strict_rows':x['strict_rows']} for s,x in r.items()}))
 if len(sys.argv)>3:open(sys.argv[3],'w').write(json.dumps(r,indent=2)+'\n')
 assert all(x['certified'] for x in r.values())
