print("PARI/GP version ", version());
P=x^24 + 3*x^23 - 2*x^22 - 43*x^21 + 81*x^20 + 1579*x^19 + 2434*x^18 - 5192*x^17 + 4678*x^16 - 41425*x^15 + 423527*x^14 + 1352722*x^13 + 5199537*x^12 - 13364304*x^11 - 138065100*x^10 + 228783352*x^9 + 1254448448*x^8 - 3179566016*x^7 + 4205123840*x^6 + 139822208*x^5 - 31439415040*x^4 + 28607489536*x^3 + 330701977600*x^2 - 807251576832*x + 635017424896;
print("irreducible=",polisirreducible(P));
print("signature=",polsturm(P));
N=nfinit(P); print("field disc=",N.disc," factored=",factor(N.disc));
forprime(p=2,3,print(p," (e,f)=",apply(a->[a.e,a.f],idealprimedec(N,p))));
print("163 (e,f)=",apply(a->[a.e,a.f],idealprimedec(N,163)));
G=galoisinit(N); print("groupid=",galoisidentify(G));
if(!polisirreducible(P) || polsturm(P) != 0 || N.disc != 163^16 || galoisidentify(G) != [24,3], error("field check failed"));
forprime(p=2,3, if(apply(a->[a.e,a.f],idealprimedec(N,p)) != vector(8,i,[1,3]),error("split type check failed")));
if(apply(a->[a.e,a.f],idealprimedec(N,163)) != vector(4,i,[3,2]),error("inertia check failed"));
print("All field checks passed");
pmul(a,b)=Vecsmall(vector(#a,k,a[b[k]]));
pword(a,b,c,l,m,n)={my(w=Vecsmall(vector(#a,k,k)));for(k=1,l,w=pmul(w,a));for(k=1,m,w=pmul(w,b));for(k=1,n,w=pmul(w,c));w};
q8ext(A)={my(e=Vecsmall(vector(#A[1],k,k)),w);for(i=1,#A,for(j=1,#A,for(k=1,#A,
  my(a=A[i],b=A[j],c=A[k],z=pmul(a,a));
  if(z!=e && pmul(z,z)==e && pmul(b,b)==z && pmul(b,a)==pmul(z,pmul(a,b)) &&
    c!=e && pmul(pmul(c,c),c)==e && pmul(c,a)==pmul(b,c) && pmul(c,b)==pmul(pmul(a,b),c),
    w=Set(vector(24,h,pword(a,b,c,(h-1)%4,((h-1)\4)%2,(h-1)\8)));
    if(#w==24,return([i,j,k]))))));[]};
cert=q8ext(G.group);
if(#cert!=3,error("no Q8 semidirect C3 certificate"));
print("Generating automorphisms (Q8 semidirect C3): ",cert);

\\ An independent local-order calculation for p = 2 and p = 3.
c = x^3 - 11*x^2 - 14*x - 1;
h = x^8 + 9*x^6 + 23*x^4 + 14*x^2 + 1;
g = x^8 - 4*x^7 + 16*x^6 - 34*x^5 + 54*x^4 - 56*x^3 + 36*x^2 - 13*x + 2;
a = Mod(nfisincl(c, P, 1), P);
b = Mod(nfisincl(h, P, 1), P);
t = (b^7 + 1)/2 + 4*b^5 + 8*b^3 + b;
if(subst(c,x,a) != 0 || subst(h,x,b) != 0 || subst(g,x,t) != 0, error("inclusion check failed"));
if(poldisc(c) != 163^2 || poldisc(g) != 3^2*163^4 || poldisc(h) != 2^8*163^4, error("polynomial discriminant check failed"));
order_index(u) = abs(matdet(Mat(vector(24,j,nfalgtobasis(N,a^((j-1)%3)*u^((j-1)\3))))));
i2 = order_index(t);
i3 = order_index(b);
if(i2 != 3^3*163^6 || i3 != 2^12*163^6, error("product order index check failed"));
check_reduction(p, H, j) = {
  my(fc = factor(Mod(1,p)*c), fh = factor(Mod(1,p)*H));
  if(fc[,2] != [1]~ || poldegree(fc[1,1]) != 3, error("cubic is not inert"));
  if(fh[,2] != [1,1,1,1]~ || vecsort(apply(poldegree,Vec(fh[,1]))) != [1,1,3,3], error("wrong octic reduction"));
  if(j % p == 0, error("order is not maximal at p"));
  print("p=",p,"  order index=",j,"  cubic=",fc[,1]~,"  octic=",fh[,1]~);
};
check_reduction(2,g,i2);
check_reduction(3,h,i3);
print("Local product-order checks passed");


\\ Fixed fields for the cyclic quartic Hecke factor.
a4 = G.group[cert[1]];
a2 = pmul(a4,a4);
M = galoisfixedfield(G,a4,1);
T = galoisfixedfield(G,a2,1);
if(poldegree(M)!=6 || polsturm(M)!=6 || nfdisc(M)!=163^4, error("degree-six fixed-field check failed"));
if(poldegree(T)!=12 || polsturm(T)!=12 || nfdisc(T)!=163^8, error("degree-twelve fixed-field check failed"));
M163 = apply(a->[a.e,a.f],idealprimedec(nfinit(M),163));
T163 = apply(a->[a.e,a.f],idealprimedec(nfinit(T),163));
if(M163 != vector(2,i,[3,1]) || T163 != vector(4,i,[3,1]), error("fixed-field decomposition check failed"));
print("Hecke fixed-field checks passed  (163 in M: ",M163,", 163 in T: ",T163,")");


\\ A divisibility bound from three full-rank orders.
DP = poldisc(P);
Dg = poldisc(c)^8*poldisc(g)^3;
Dh = poldisc(c)^8*poldisc(h)^3;
if(gcd(DP,gcd(Dg,Dh)) != 163^16, error("wrong gcd of order discriminants"));
print("Order discriminant gcd = ", gcd(DP,gcd(Dg,Dh)));

B=bnfinit(M); if(!bnfcertify(B) || B.cyc != [2], error("ordinary class group check failed")); BN=bnrinit(B,[1,vector(6,i,1)]); if(BN.cyc != [4], error("narrow class group check failed")); print("Certified class data of M: ordinary ",B.cyc,", narrow ",BN.cyc);
