"""Rebuild the three p=7 cubic certificates into a new directory."""
import sys, ast, re
from pathlib import Path
from math import prod
if not __debug__:
    raise RuntimeError('Enable Python assertions')
root=Path(__file__).resolve().parent/'CyclotomicForms'/'Section8'
text=(root/'CubeSplitResidues.lean').read_text()
cases=[
 ('twist',600000000000000000000,[63,43,127,211,337,421,463,547,631,883,967,1009,1051,1093,1303,2689]),
 ('plus',400000000000000000,[43,127,211,379,421,631,1009,1051,1093,1303,1471,1933,2017]),
 ('axis',185000000000000000,[43,127,211,379,421,547,631,967,1009,1093,1303,1471,1597])]
def join(a):
    if len(a)==1:return a[0]
    k=len(a)//2
    return '(Sieve.join '+join(a[:k])+' '+join(a[k:])+')'
def gen(dst,name,B,ps):
    D={int(p):ast.literal_eval(v) for p,v in re.findall(r'\| \.'+name+r', (\d+) => (\[[^\n]+\])',text)}
    aux=sorted([p for p in D if p not in ps],key=lambda p:len(D[p])/p)
    D[63]=[1]
    M=prod(ps)
    A=3*B
    assert M>2*A*B and M<2**166
    def weights(pl):
        return [(p,M//p*pow(M//p,-1,p)) for p in pl]
    def sums(W):
        v=[0]
        for p,w in W:v=[s+w*r for r in D[p] for s in v]
        assert max(v)<2**192
        return v
    k=min(range(1,len(ps)),key=lambda k: max(prod(len(D[p]) for p in pl) for pl in [ps[:k],ps[k:]]))
    L=weights(ps[:k]);R=weights(ps[k:])
    X,Y=sums(L),sums(R)
    n=len(X)*len(Y)
    assert n==prod(len(D[p]) for p in ps)
    def packed(vals):
        return '0x'+''.join(f'{v:048x}' for v in reversed(vals))
    tag='Cube'+name.capitalize()
    start='namespace CyclotomicForms.Section8.CubeSplit.'+name.capitalize()+'\nset_option maxRecDepth 24000\nset_option maxHeartbeats 6000000\n'
    end='end CyclotomicForms.Section8.CubeSplit.'+name.capitalize()+'\n'
    (dst/(tag+'Data.lean')).write_text(f'''import CyclotomicForms.Section8.CubeSplitCheck

{start}
def leftWeights : List (ℕ × ℕ) := {L}
def rightWeights : List (ℕ × ℕ) := {R}
def c : Sieve :=
  ⟨.{name},{M},{B},{aux},{len(X)},
    {packed(X)},
    {packed(Y)}⟩

theorem left_ok : Sieve.validate c.mode leftWeights c.leftData {len(X)} = true := by decide +kernel
theorem right_ok : Sieve.validate c.mode rightWeights c.rightData {len(Y)} = true := by decide +kernel

{end}''')
    counts=[0]*(len(aux)+1)
    imports=[]
    terms=[]
    for lo in range(0,n,32768):
        hi=min(lo+32768,n)
        lines=['import CyclotomicForms.Section8.'+tag+'Data\n',start]
        labels=[]
        for pos in range(lo,hi,128):
            s=0
            for j in range(pos,min(hi,pos+128)):
                t=(X[j%len(X)]+Y[j//len(X)])%M
                x,y,c,d=M,t,0,1
                while abs(d)*B+y*A>=M:
                    q,r=divmod(x,y);x,y,c,d=y,r,d,c-q*d
                assert d and y==(t*d)%M and abs(d)*B+y*A<M
                if y and d not in (y,2*y,3*y):
                    counts[0]+=1
                    for i,p in enumerate(aux):
                        if all((d*w-y)%p for w in D[p]):break
                        counts[i+1]+=1
                    else:raise ValueError((name,j,d,y))
                w=2*abs(d)+int(d<0)
                assert 0<w<2**88
                s+=w<<(88*(j-pos))
            labels.append('r'+str(pos))
            lines.append(f'private theorem r{pos} : c.Clear {pos} {j+1} :=\n  Sieve.checked (i := {pos}) (len := {j-pos+1}) (s := {hex(s)}) (by decide +kernel)')
        lines+=[f'\ntheorem part{lo} : c.Clear {lo} {hi} :=\n  '+join(labels)+'\n',end]
        terms.append('part'+str(lo))
        imports.append('import CyclotomicForms.Section8.'+tag+'Block'+str(lo))
        (dst/(tag+'Block'+str(lo)+'.lean')).write_text('\n'.join(lines))
    (dst/(tag+'All.lean')).write_text('\n'.join(imports)+'\n\n'+start+f'\ntheorem all_clear : c.Clear 0 {n} :=\n  '+join(terms)+'\n\n'+end)
    print(name,'N',n,'left',len(X),'right',len(Y),'aux',aux,'survivors',counts,flush=True)
if __name__=='__main__':
    dst=Path(sys.argv[1])
    dst.mkdir(exist_ok=True,parents=True)
    for case in cases:gen(dst,*case)
