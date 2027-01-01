from flint import fmpz_mpoly_ctx
ctx=fmpz_mpoly_ctx.get(('i','j','a','t','r'))
i,j,a,t,r=ctx.gens()
J=i+j
d=i+i*i+J+J*J
B=1+t
x=4*B;y=x*(1+2*i);z=x*(1+2*J)
w=x+8*B*B*(a+d)+8*t+6*t*t
h=(w+4)//2
A=x*x*a
lo=A+x*x*(1+2*i*(1+i))
hi=A+x*x*(1+2*d)+8*t*(2+t)
def poly(p,q):
 # F=(lo+r*hi)/(1+r)
 b=1+r;F=lo+r*hi;E=F-b*A
 L=b*h*h-F;C=A*F
 D=p*q;M=p+q;T=x+y+z+w;Z=x*y*(z+w)+z*w*(x+y);S=x*y+z*w+(x+y)*(z+w)
 N=-4*(F+2*A*b)*D*L+A*b*(h*h*(T*Z*b-2*F*S)+2*h*((F+b*A)*Z-b*T*D))
 U=b*(x*x+x*w+w*w)-E;V=x*w*(E+b*x*w)
 return N*V*M**2+2*h*h*(-b*(L*p-C)*M**3*V+4*(L*(E+b*p)-2*C*b)*D*M*V+b*p*(p-q)**2*(L*V*M-C*(V+q*U)))
def report(f):
 neg=[(m,int(c)) for m,c in f.terms() if c<0];print(len(f),len(neg),neg[:2],neg[-2:])
if __name__=='__main__':
 for p,q in [(x*y,z*w),(x*z,y*w),(y*z,x*w)]:report(poly(p,q))
