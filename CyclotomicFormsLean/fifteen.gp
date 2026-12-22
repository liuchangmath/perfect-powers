\\ Look for four split evaluations giving independent cubic characters.
{
  p=31; z=znprimroot(p)^((p-1)/15); t=z^5;
  r=select(i->gcd(i,15)==1,[1..14]);
  M=matrix(8,4,i,j,my(y=z^r[i],e=y^3,w=y^5);
    znlog([w,1-e*w,1-e^2*w,e+e^4][j]^((p-1)/3),t,3));
  rows=matindexrank(M*Mod(1,3))[1];
  if(#rows!=4,error("rank"));
  for(i=1,4,print(lift(z^r[rows[i]])));
}
\\ Divide the difference at w and -1-w by w^2+w+1. Find an inverse
\\ for its remaining coefficient in F_3[x]/Phi_5(x).
{
  X='y; W='x; F=polcyclo(5,X); G=W^2+W+1;
  for(i=0,2,for(j=0,2,for(k=0,2,
    if(i+j+k==0,next);
    E=W^i*(1-X*W)^j*(1-X^2*W)^k;
    D=E-subst(E,W,-1-W);
    a=divrem(D,G);
    B=polcoef(a[2],0,W);
    if(a[2]!=(1+2*W)*B,error("reduction"));
    V=centerlift(lift(Mod(B*Mod(1,3),F)^(-1)));
    c=divrem(B*V-1,F);
    if(c[2]%3!=0,error("inverse"));
    for(h=0,3,print(polcoef(V,h,X)));
    for(h=0,5,print(polcoef(c[1],h,X)));
    for(h=0,3,print(polcoef(c[2]/3,h,X)));
    for(m=0,4,for(h=0,6,print(polcoef(polcoef(a[1],m,W),h,X))));
  )));
}
