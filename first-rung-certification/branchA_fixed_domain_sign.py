"""K732: is the pair energy's wrong sign CONSISTENT across configurations?

E(t) = sum_{i!=j} 1/(z_i - z_j)^2 over the roots. Build finite root sets EXACTLY (no zeta, no
truncation - the controls the epoch-23 ledger already validated), and move ONE conjugate pair
off the line by a controlled amount d. Read E as a function of d.

If E falls monotonically with d across MANY base configurations, the anti-correlation is a
structural fact and -E is a candidate detector. If the direction varies with the configuration,
the epoch-23 observation was one configuration and the sign is unusable.

PRICED FIRST (SC30): pure arithmetic on <=40 roots, no zeta. Milliseconds.
"""
from mpmath import mp, mpf, mpc, nstr
import itertools, random
mp.dps=30
def E(roots):
    s=mpf(0)
    for a,b in itertools.permutations(roots,2):
        s+=1/(a-b)**2
    return mp.re(s)
def base(n,seed):
    random.seed(seed)
    return [mpc(0,mpf(random.uniform(1,30))) for _ in range(n)]+[mpc(0,-mpf(random.uniform(1,30))) for _ in range(n)]
print("   E as ONE conjugate pair moves off the line by d, over many base configurations")
print("      cfg  n    E(0)            E(.05)          E(.2)           E(.5)          direction")
fall=0; rise=0; mixed=0
for seed in range(12):
    n=4
    rt=base(n,seed)
    row=[]
    for d in (mpf(0),mpf('0.05'),mpf('0.2'),mpf('0.5')):
        r=list(rt)
        y=mp.im(r[0])
        r[0]=mpc(d,y); r[n]=mpc(d,-y)
        row.append(E(r))
    diffs=[row[i+1]-row[i] for i in range(3)]
    if all(x<0 for x in diffs): dirn="FALL"; fall+=1
    elif all(x>0 for x in diffs): dirn="RISE"; rise+=1
    else: dirn="MIXED"; mixed+=1
    print("      %-4d %-4d %-15s %-15s %-15s %-14s %s"%(seed,2*n,nstr(row[0],8),nstr(row[1],8),nstr(row[2],8),nstr(row[3],8),dirn),flush=True)
print()
print("   FALL %d   RISE %d   MIXED %d  of 12"%(fall,rise,mixed),flush=True)
print()
print("   READING: a consistent FALL makes -E a candidate detector; MIXED makes the sign unusable.")
print()
print("DONE",flush=True)
