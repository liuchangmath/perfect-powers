"""Independent check of the packed Lean witnesses, using the residue
calculation from the manuscript's anc/check_fifth.py. Run with Python 3.9+."""
import ast, re, pathlib
from math import prod, isqrt
if not __debug__:
    raise RuntimeError("Python assertions required")
M = (3,19,29,59,5,751,79,199,271,251,239,109,101,499)
extra = (661,421,401,349)
root = pathlib.Path(__file__).resolve().parent / 'CyclotomicForms' / 'Section10'

def mul(v,w,l):
    # In the group ring of C_5, quotient by 1+g+...+g^4.
    u = [0]*5
    for i,x in enumerate(v):
        for j,y in enumerate(w):
            u[(i+j)%5] += x*y
    return tuple((h-u[4])%l for h in u[:4])

def pw(v,n,l):
    if n == 1:
        return v
    s = pw(mul(v,v,l),n//2,l)
    return s if n%2 == 0 else mul(s,v,l)

def slopes(l):
    assert l > 1 and all(l%d for d in range(2,isqrt(l)+1))
    if l == 5:
        return {0}
    # [x:y]=[1:0] is always possible. Split primes tested by direct fifth-power set.
    values = {0}
    def ratio(a,b):
        return b*pow(a,-1,l)%l if a%l else l
    if l%5 == 1:
        roots = [u for u in range(2,l) if pow(u,5,l) == 1]
        assert len(roots) == 4
        fifths = {pow(k,5,l) for k in range(l)}
        def check(x):
            y = next((r+x)%l for r in roots if (r+x)%l)
            return all((r+x)*pow(y,-1,l)%l in fifths for r in roots)
    else:
        f = next(f for f in range(1,5) if pow(l,f,5)==1)
        def check(x):
            return pw((x,1,0,0),(l**f-1)//5,l)==(1,0,0,0)
    for x in range(l):
        if check(x):
            values.add(ratio(2*x*x+2-x,x))
    ans = set()
    for t in range(l+1):
        a,b = (1,t) if t<l else (0,1)
        # Repeated multiplication in F_l[sqrt(5)].
        u,v = 1,0
        for _ in range(5):
            u,v = (a*u+5*b*v)%l,(a*v+b*u)%l
        assert u or v
        if ratio(u,v) in values:
            ans.add(t)
    return ans

src=(root/'PurePacked.lean').read_text()
tab={p:sorted(slopes(p)) for p in M+extra}
A=50000000000000; B=4550000000000; P=514167124744576676312776965
def table(key,n):
 w=ast.literal_eval(re.search(fr'def {key}Weights .* := (\[.*\])',src).group(1))
 data=int(re.search(fr'def {key}Data .* := (0x[0-9a-fA-F]+)',src).group(1),16)
 assert prod(len(tab[p]) for p,c in w)==n
 for p,c in w:assert c%p==1 and c*p%P==0
 ans=[]
 for i in range(n):
  idx=i;s=0
  for p,c in w:
   row=tab[p]
   idx,j=divmod(idx,len(row));s+=c*row[j]
  assert idx==0 and s==data%(1<<104),(key,i)
  data>>=104;ans.append(s)
 return ans,prod(p for p,c in w)
left,p=table("left",1500)
right,q=table("right",1350)
assert p*q==P==prod(M) and P>2*A*B
checks=[661,421,401,349]
hits={p:0 for p in checks}
seen=0;zer=0
for lo in range(0,2025000,37500):
 body=(root/f"PureBlock{lo}.lean").read_text()
 for start,num,hexstr in re.findall(r'checked \(i := (\d+)\) \(len := (\d+)\) \(s := (0x[0-9a-fA-F]+)\)',body):
  assert seen==int(start)
  row=int(hexstr,16)
  for i in range(seen,seen+int(num)):
   w=row%(1<<48);row>>=48
   ds=w//2;d=ds if w%2==0 else -ds
   r=d*(left[i%1500]+right[i//1500])%P
   assert ds>0 and ds*B+r*A<P,i
   if r==0: zer+=1;continue
   for p in checks:
    if all((r-d*t)%p!=0 for t in tab[p]):hits[p]+=1;break
   else:raise ValueError(i)
  seen+=int(num)
 assert seen==lo+37500
assert seen==2025000 and seen==zer+sum(hits.values())
print('Files read 54, constants and weights verified, n=',seen,'zeros=',zer,'excluded=',hits,'failures=',seen-zer-sum(hits.values()))
