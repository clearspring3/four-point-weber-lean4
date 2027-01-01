from berndisc import *
def check():
 p=transform(disc(1-a,1-b,1+c),A+B,B,2*C,1+A+B,1+A+B,1+C)
 assert all(t>=0 for m,t in p.terms())
 print('z<=1',len(p.terms()))
 q=transform(disc(1-a,1+b,1+c),A,3*B,2*C,1+A,4+4*B,1+C)
 # exact squares plus a nonnegative polynomial
 r=q-16*(24*B-160*C**2)**2-128*B**2*C*(24-23*C)**2
 print('z>=1',len(q.terms()),len(r.terms()))
 assert all(t>=0 for m,t in r.terms())
 for f in [transform(disc(1-a,1-b,3+c),A+B,B,C,1+A+B,1+A+B,1+C),
           transform(disc(1-a,1+b,3+c),A,3*B,C,1+A,4+4*B,1+C)]:
  assert all(t>=0 for m,t in f.terms())
  print('w>=3',len(f.terms()))
if __name__=='__main__':check()
