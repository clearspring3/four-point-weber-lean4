from certneg import *
import negpoly
from greedy import greedy,f as harmonic
def verify():
 for P,Q in [(x*z,y*w),(y*z,x*w)]:
  m=negpoly.poly(P,Q)
  assert min(m.coeffs())>=0
  print('direct',len(m))
 residual,mult=greedy(harmonic,g)
 assert min(residual.coeffs())>=0 and min(mult.coeffs())>=0
 for k,den in enumerate([8,2,8,8]):
  assert not shifted(harmonic,k,den)
 mult=r**5*j**4*2**32*(1+2*j)**10+a**7*2**32
 combined=f+mult*g+64*(a*a+j*j)*(1+r)**3*(1+t)**3*harmonic
 assert min(combined.coeffs())>=0
 print('combined certificate',len(combined))
 assert not lower(f+mult*g,[(2,8),(1,2),(0,8),(3,8)]*2)
 print('All certificates passed for x+w>=2')
if __name__=='__main__':verify()
