from negpoly import *
p=x*y;q=z*w
f=poly(p,q)
g=((p+q)*(lo+r*hi)-2*p*q*(1+r))
def greedy(f,g):
 s=0*i
 for turn in range(15):
  minus=[(m,-int(c)) for m,c in f.terms() if c<0]
  if not minus:break
  print(turn,len(minus),minus[:1],minus[-1:])
  step=0*i
  for m,c in minus:
   if m[1]<1 or m[2]!=1:continue
   step+=i**m[0]*j**(m[1]-1)*a*t**m[3]*r**m[4]*((c+1023)//1024)
  if not step:break
  f-=step*g;s+=step
 return f,s
if __name__=='__main__':
 h,m=greedy(f,g);print(len(m),str(m)[:600])
