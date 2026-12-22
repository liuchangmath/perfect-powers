"""Check the fourth-power certificates without using the generator
or the local residue tables. Python 3.9 or later, no third-party packages."""
if not __debug__:
 raise RuntimeError("Python assertions required")
from math import prod,isqrt
def cs(p):
 roots=[r for r in range(2,p) if pow(r,7,p)==1]
 assert len(roots)==6
 pairs=[(r,pow(r,-1,p)) for r in roots if r<pow(r,-1,p)]
 m=(p-1)//4
 C=[pow(a,m,p) for a in range(p)]*2
 result={}
 for e in [0,1]:
  f=(-1)**(e*m)
  S=([p] if f==1 else [])+[s for s in range(p) if all(not C[s+t] or not C[s+u] or C[s+t]==f*C[s+u]%p for t,u in pairs)]
  for s in S:
   x=s if s!=p else 1;y=1 if s!=p else 0
   F=prod(x+t*y for t in roots)
   assert pow(F*7**e,(p-1)//2,p) in (0,1)
  result[e]=S
 return result
def shifted(p,S,c):
 if -c%p in S:return None
 return sorted([0 if t==p else pow(t+c,-1,p) for t in S])
from pathlib import Path
import re
P=[[113,281,337,449,757,1429],[29,113,197,337,421,449,757]]
H=[[617,701,421,197],[1429,617,701,281]]
src=(Path(__file__).resolve().parent/'CyclotomicForms'/'Section8'/'FourthBlocks.lean').read_text()
for e,tag in enumerate(['zero','one']):
 D={p:shifted(p,cs(p)[e],2) for p in P[e]+H[e]}
 m=prod(P[e])
 W=[m//p*pow(m//p,-1,p) for p in P[e]]
 L=[0]
 for p,c in zip(P[e],W):
  assert c%p==1 and c*p%m==0
  L=[(s+c*t)%m for t in D[p] for s in L]
 assert len(L)==[220320,19440][e]
 assert str(list(zip(P[e],W))) in src
 j=0
 for lo,n,z in re.findall(r'Sieve.checked \(c := '+tag+r'Sieve\) \(i := (\d+)\) \(len := (\d+)\) \(s := (0x[0-9a-fA-F]+)\)',src):
  assert int(lo)==j
  bits=int(z,16)
  for i in range(j,j+int(n)):
   d=bits%(1<<32)
   d=-(d//2) if d%2 else d//2
   assert d
   r=d*L[i]%m
   assert (abs(d)+3*r)*25000000<m
   if r and d not in (r,2*r,3*r):
    assert any(all((d*s-r)%p for s in D[p]) for p in H[e]),i
   bits>>=32
  j+=int(n)
 assert j==len(L)
 print(tag,j,'all 32-bit certificates verified against recomputed residues')
