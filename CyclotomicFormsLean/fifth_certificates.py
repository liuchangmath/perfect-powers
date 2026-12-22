"""Reproduce the fifth-power CRT data. Lean checks the tables and all witnesses."""
from pathlib import Path
from math import prod
from ast import literal_eval
import re, sys
if not __debug__: raise RuntimeError("Python assertions required")
src=Path(__file__).resolve().parent/'CyclotomicForms'/'Section10'
D={int(p):literal_eval(l) for p,l in re.findall(r'\| (\d+) => (\[[^\n]+\])',(src/'PureResidues.lean').read_text())}
P=list(D)[:-4];tests=list(D)[-4:]
M=prod(P); A=50000000000000; B=4550000000000
def w(p):return M//p*pow(M//p,-1,p)
def pack(ps):
    S=[0]
    for p in ps:S=[s+w(p)*r for r in D[p] for s in S]
    assert max(S)<2**104
    return S
X=pack(P[:10]);Y=pack(P[10:])
assert len(X)==1500 and len(Y)==1350 and M>2*A*B
head='namespace CyclotomicForms.Section10.PureCRT\nset_option maxRecDepth 24000\nset_option maxHeartbeats 6000000\n'
end='end CyclotomicForms.Section10.PureCRT\n'
def tables(dst):
    data='import CyclotomicForms.Section10.PureIndex\n\n/-! The two arrays of partial CRT sums. -/\n'+head
    for side,ps,arr in [('left',P[:10],X),('right',P[10:],Y)]:
        data+=f'def {side}Weights : List (ℕ × ℕ) := {[(p,w(p)) for p in ps]}\n'
        data+=f'def {side}Data : ℕ := {hex(sum(t<<(104*i) for i,t in enumerate(arr)))}\n'
    (dst/'PurePacked.lean').write_text(data+end)
if __name__=='__main__':
    dst=Path(sys.argv[1]);dst.mkdir(exist_ok=True,parents=True)
    tables(dst)

def join(terms):
    if len(terms)==1:return terms[0]
    i=len(terms)//2
    return '('+join(terms[:i])+'.join '+join(terms[i:])+')'

def blocks(dst,limit=2025000):
    counts=[0]*(len(tests)+1)
    terms=[]
    imports=[]
    for lo in range(0,limit,37500):
        hi=min(lo+37500,limit)
        lines=['import CyclotomicForms.Section10.PureScan\n',head]
        labels=[]
        for i in range(lo,hi,125):
            s=0
            for j in range(i,min(hi,i+125)):
                t=(X[j%1500]+Y[j//1500])%M
                x,y,c,d=M,t,0,1
                while abs(d)*B+y*A>=M:
                    q,r=divmod(x,y);x,y,c,d=y,r,d,c-q*d
                assert d and y==(t*d)%M
                if y:
                    counts[0]+=1
                    for k,p in enumerate(tests):
                        if all((d*v-y)%p for v in D[p]):break
                        counts[k+1]+=1
                    else: raise ValueError((j,d,y,t))
                a=2*abs(d)+int(d<0)
                assert 0<a<2**48
                s+=a<<(48*(j-i))
            labels.append('p'+str(i))
            lines.append(f'private theorem p{i} : Clear {i} {j+1} :=\n  checked (i := {i}) (len := {j-i+1}) (s := {hex(s)}) (by decide +kernel)')
        lines+=[f'\ntheorem region{lo} : Clear {lo} {hi} :=\n  '+join(labels)+'\n',end]
        terms.append('region'+str(lo))
        imports.append('import CyclotomicForms.Section10.PureBlock'+str(lo))
        (dst/('PureBlock'+str(lo)+'.lean')).write_text('\n'.join(lines))
    (dst/'PureAll.lean').write_text('\n'.join(imports)+'\n\n'+head+f'\ntheorem all_clear : Clear 0 {limit} :=\n  '+join(terms)+'\n\n'+end)
    print(M,limit,counts)
if __name__=='__main__':blocks(dst,2025000)
