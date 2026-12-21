"""Exact-rational coverage check for generated CERT4 rectangle layout."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

base=Path(sys.argv[1])
pattern=re.compile(r'theorem rcbox_(\d+)_(\d+)\s*:\s*CERT4\s+(\d+)\s+' + r'\((-?[\d/]+)\)\s*'*7)
bands=defaultdict(list)
for f in base.glob('rc_bx_*.lean'):
    for x in pattern.finditer(f.read_text(encoding='utf-8')):
        band,cell,m=map(int,x.group(1,2,3))
        alpha,beta,ell,a,b,t0,t1=[Q(y) for y in x.group(4,5,6,7,8,9,10)]
        bands[band].append((cell,a,b,t0,t1,f.name))


def covers(intervals,lo,hi):
    right=lo
    for a,b in sorted(intervals):
        if a>right:
            return False,(right,a)
        if b>right:
            right=b
        if right>=hi:
            return True,None
    return False,(right,hi)


errors=[]
band_ranges=[]
for band in sorted(bands):
    cells=bands[band]
    boundaries=sorted({z for c,a,b,t0,t1,f in cells for z in (t0,t1)})
    band_ranges.append((band,boundaries[0],boundaries[-1]))
    for left,right in zip(boundaries,boundaries[1:]):
        mid=(left+right)/2
        active=[(a,b) for c,a,b,t0,t1,f in cells if t0<=mid<=t1]
        okay,gap=covers(active,Q(1,2),Q(1))
        if not okay:
            errors.append((band,str(mid),tuple(map(str,gap))))

for (_,a,b),(_,c,d) in zip(band_ranges,band_ranges[1:]):
    if b!=c:
        errors.append(('band_join',str(b),str(c)))
if band_ranges[0][1]!=0 or band_ranges[-1][2]!=14:
    errors.append(('endpoints',str(band_ranges[0]),str(band_ranges[-1])))

print('BANDS',len(band_ranges),'BOXES',sum(map(len,bands.values())))
print('COVERAGE_ERRORS',errors[:30],'COUNT',len(errors))
print('BAND_RANGES',[(i,float(a),float(b)) for i,a,b in band_ranges])
