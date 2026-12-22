\\ Generate all 18 reductions in the power basis by Euclidean division.
\\ Each step emits 9 coefficients of the remainder, then 27 of the quotient.
{
  t='t;
  f=t^9+t^8-8*t^7-7*t^6+21*t^5+15*t^4-20*t^3-10*t^2+5*t+1;
  for(j=1,2,
    a=2; b=t; v=1;
    for(i=1,9,
      g=if(j==1,b^3-4*b-1,b^2-b-3);
      h=divrem(v*g,f);
      v=h[2];
      if(poldegree(v,t)>8 || poldegree(h[1],t)>26,error("degree"));
      for(k=0,8,print(polcoef(v,k,t)));
      for(k=0,26,print(polcoef(h[1],k,t)));
      c=t*b-a; a=b; b=c
    );
    if(v!=if(j==1,37,113),error("product"))
  )
}
