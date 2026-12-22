\\ Six independent cubic characters at the split prime 43.
{
  p=43; z=znprimroot(p)^((p-1)/21); t=z^7;
  r=select(i->gcd(i,21)==1,[1..20]);
  M=matrix(12,6,i,j,my(y=z^r[i],e=y^3,w=y^7);
    znlog([w,1-e*w,1-e^2*w,1-e^3*w,e+e^6,1+e+e^6][j]^((p-1)/3),t,3));
  rows=matindexrank(M*Mod(1,3))[1];
  if(#rows!=6,error("rank"));
  for(i=1,6,print(lift(z^r[rows[i]])));
  print(lift(t));
  N=lift((matrix(6,6,i,j,M[rows[i],j])*Mod(1,3))^(-1));
  for(i=1,6,for(j=1,6,print(N[i,j])));
}
\\ Compute inverses modulo 3 after reduction to the relative basis 1,w.
{
  X='y; W='x; F=polcyclo(7,X); G=W^2+W+1;
  for(i=0,2,for(j=0,2,for(k=0,2,for(l=0,2,
    if(i+j+k+l==0,next);
    E=W^i*(1-X*W)^j*(1-X^2*W)^k*(1-X^3*W)^l;
    D=E-subst(E,W,-1-W);
    a=divrem(D,G); B=polcoef(a[2],0,W);
    if(a[2]!=(1+2*W)*B,error("reduction"));
    V=centerlift(lift(Mod(B*Mod(1,3),F)^(-1)));
    c=divrem(B*V-1,F);
    if(c[2]%3!=0,error("inverse"));
    for(h=0,5,print(polcoef(V,h,X)));
    for(h=0,11,print(polcoef(c[1],h,X)));
    for(h=0,5,print(polcoef(c[2]/3,h,X)));
    for(m=0,6,for(h=0,12,print(polcoef(polcoef(a[1],m,W),h,X))));
  ))));
}
