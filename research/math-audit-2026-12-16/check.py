"""Adversarial probes for the three trajectories and a strict-contraction extension."""
from fractions import Fraction as F
from itertools import combinations,product

def gate(x,seq):
    for v in seq:
        if v*v<=10 and v*v<=x*x:
            x=v
    return x

assert gate(2,[1,-1])==-1 and gate(2,[-1,1])==1
# U is identity, Safe iff zero. Noise 1 at every step.
for t in range(1,65):
    assert abs(t-(t-1))==1 and abs(t-0)==t
    assert not (t==0) and abs(t)>abs(0)

# K4, mod 2, enumerate all 64 cochains and all 16 vertex labels.
edges=list(combinations(range(4),2))
cuts={sum((labels[u]^labels[v])<<i for i,(u,v) in enumerate(edges))
      for labels in product(range(2),repeat=4)}
faces=[sum(1<<i for i,(u,v) in enumerate(edges) if u in tri and v in tri)
       for tri in combinations(range(4),3)]
for word in range(64):
    violations=sum((word&m).bit_count()%2 for m in faces)
    distance=min((word^b).bit_count() for b in cuts)
    assert violations==2*distance
assert len(cuts)==8

# For the code's rho=0.98, equality holds for aligned scalar noises.
r=F(49,50)
eps=F(1,1000)
x=y=F(0)
for t in range(1,65):
    x,y=r*x,r*y+eps
    assert y-x==eps*(1-r**t)/(1-r)<=t*eps
print("K4 exact: 64, ties forward/reverse: -1/1, drift caps",float(y-x),float(64*eps))
