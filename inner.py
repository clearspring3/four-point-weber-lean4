from xyharm import *
from verifypos import verify_co,basis
import json
cs=basis()
order=w-z
slack=cs[0]
def gen(g):return cs[:6]+[order**2,order*slack,slack*order**2,g]+cs[6:]
def coeff(f,k):return ctx.from_dict({e[:4]+(0,):c for e,c in f.terms() if e[4]==k})
denom=(1+r)*y*w*B**6
f,rem=divmod(poly(x*y,z*w),denom)
assert not rem and max(e[4] for e,c in f.terms())==2
fac=w*(x*y+z*w)//2
f0,rem=divmod(coeff(f,0),fac)
assert not rem
T=i+j+t+a
assert slack+t*order==B*(j+j*j-2*t*t)
verify_co(f0*(1+T),0,'out0.json',gen(T-1))
for l in [1,2]:verify_co(f*(1+T),l,'p2xy%d.json'%l,gen(T-1)[:9]+gen(T-1)[10:])

b=1+r;F=lo+r*hi;E=F-b*A;L=b*h*h-F;C=A*F
cut=(r*L*(E-b*x*x)-(x*x+A)*b*(b*(z*z-y*y)-2*r*(hi-lo)))//B

extras=[(i-t)**2,(i+a-2*t)**2,(2*a-t)**2]
cc=gen(coeff(cut,0)//B)+extras
cc=cc[:4]+[order**2,(order-2*i)**2,(order-4*i)**2,(order-i)**2,(order-2*a)**2,cc[9]]+cc[4:9]+cc[10:]+[(i-a)**2,(order-a)**2,(order-i-a)**2,(order-2*i-2*a)**2]
import json

den,ws=json.load(open('geosos.json'))
m=ctx.from_dict({tuple(e[:5]):e[5] for e in ws[9]})

v=f*(1+T)*den*B*(1+r)-cut*m*fac
from verifypos import verify_co,basis as independent
assert B*cut==r*L*(E-b*x*x)-(x*x+A)*b*(b*(z*z-y*y)-2*r*(hi-lo))
assert cc[9]*B==coeff(cut,0)
assert 2*B*slack==hi-lo and order==w-z

assert 2*fac==w*(x*y+z*w)
assert max(e[4] for e,c in v.terms())<=3
verify_co(f0*(1+T),0,'geosos.json',cc)
assert min(m.coeffs())>=0
assert coeff(v,0)==B*fac*(den*f0*(1+T)-m*cc[9])
cc[9]=1-T
for l in [3,2,1]:verify_co(v,l,'sostail%d.json'%l,cc)

