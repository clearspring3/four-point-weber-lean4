from negF import *
from greedy import g
p=x*y;q=z*w
f=poly(p,q)
def lower(f,orders):
 d={m:int(c) for m,c in f.terms()}
 for k,den in orders:
  for m in sorted(list(d),key=lambda m:-m[k]):
   if d[m]<0 and m[k]:
    n=list(m);n[k]-=1;n=tuple(n)
    d[n]=d.get(n,0)+d[m]//den
    d[m]=0
 return [(m,c) for m,c in d.items() if c<0]
def shifted(f,k,den):
 from math import comb
 from collections import defaultdict
 lines=defaultdict(dict)
 for m,c in f.terms():lines[m[:k]+m[k+1:]][m[k]]=int(c)
 bad=[]
 for m,d in lines.items():
  if min(d.values())>=0:continue
  N=max(d)
  for l in range(N+1):
   if sum(c*den**(N-n)*comb(n,l) for n,c in d.items() if n>=l)<0:bad.append((m,l))
 return bad
if __name__=='__main__':
 from greedy import f as harmonic
 for k,den in enumerate([8,2,8,8]):
  b=shifted(harmonic,k,den);print(k,len(b),b[:3])
 mult=r**5*j**4*2**32*(1+2*j)**10+a**7*2**32
 print(lower(f+mult*g,[(2,8),(1,2),(0,8),(3,8)]*2)[:10])
