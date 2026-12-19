"""Independent diagnostic by minimum over each orbit, not the byte clock."""
from itertools import combinations
from pathlib import Path
import re

text = Path(__file__).with_name('Instance.lean').read_text()
rows = [int(x,16) for x in re.findall(r'0x[0-9a-f]+',text.split('def dualRows')[0])]

def check():
    assert len(rows)==24
    def col(i,f):
        x = sum(((r>>(256+i))&1)<<j for j,r in enumerate(rows))
        z = sum(((r>>i)&1)<<j for j,r in enumerate(rows))
        return (0,x,z,x^z)[f]
    def orbit(i,f):
        return [col((i//85)*85+(i+t)%85,f) if i<255 else col(255,f) for t in range(85)]
    labels = {(i,f):orbit(i,f) for i in range(256) for f in (1,2,3)}
    seen = {0}
    def record(v,moving):
        assert len(set(v)) == (85 if moving else 1)
        if moving: assert all(s & 65535 for s in v)
        assert min(v) not in seen
        seen.add(min(v))
    for i in (0,85,170,255):
        for f in (1,2,3):
            v=labels[i,f]
            record(v,i<255)
            if i==255: continue
            for j in range(i+1,256):
                if i+42<j<i+85: continue
                for g in (1,2,3):
                    record([x^y for x,y in zip(v,labels[j,g])],True)
    assert len(seen)==3469
    # Absolute-position cross-check without the quotient.
    raw = {0} | {v[0] for v in labels.values()}
    for ((i,_),v),((j,_),w) in combinations(labels.items(),2):
        if i!=j: raw.add(v[0]^w[0])
    assert len(raw)==294529
    print('PASS orbit count',len(seen),'absolute count',len(raw))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    check()
