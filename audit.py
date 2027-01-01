import negpoly,negF,xyharm,simpleV
for mod in [simpleV,xyharm,negpoly,negF]:
 x,y,z,w,h,A,lo,hi,r=[getattr(mod,n) for n in 'x y z w h A lo hi r'.split()]
 b=1+r; u=lo+r*hi; e=u-b*A; l=b*h*h-u; c=A*u; K=h*h-A
 assert x*x+y*y+z*z+w*w==4*K and 2*(lo-A)==x*x+y*y
 assert hi==K-((w-h) if mod in [negpoly,negF] else (h-x))**2
 D=x*y*z*w; T=x+y+z+w; Z=x*y*z+x*y*w+x*z*w+y*z*w
 S=(T*T-4*K)//2
 N=4*D*((l-b*A)**2-b*h*h*l)+A*b*((h*Z-2*D)*b*(h*T+2*A)+2*h*u*Z-2*h*h*u*S)
 U=b*(x*x+x*w+w*w)-e; V=x*w*(e+b*x*w)
 if mod==simpleV: U=1;V=x*y
 if mod==xyharm: U=2*b*w*w-u+b*lo;V=2*b*w*w*x*y
 for p,q in ([(x*y,z*w)] if mod in [xyharm,negF] else [(x*y,z*w),(x*z,y*w),(y*z,x*w)]):
  M=p+q
  if mod!=negF:
   target=N*M*M*V+2*h*h*(4*(l*e-b*c)*D*M*V+b*q*(p-q)**2*c*(V-p*U))
   assert target==mod.poly(p,q)
  else:
   R=b*b*D-e*e; W=b*b*D-u*u
   raw=b*p*V*N+2*h*h*(2*p*V*(l*e-b*c)*u+p*W*(l*V-c*U)-(l*p-c)*(b*p-u)**2*V)
   endpoint=K*(e*e+b*b*D-(b*p-e)**2)-2*b*D*e
   assert raw*K*R-2*h*h*V*(l*p-c)*W*endpoint==A*mod.poly(p,q)
 print(mod.__name__,'exact identities OK')

