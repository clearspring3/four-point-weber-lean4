from simpleV import *
import json
def basis():
 s=(hi-lo)//(2*B)
 base=[s,w-z,j+t-i,j+j*j-2*t*t]
 return base+[s**2,s**3]+[v*u for k,v in enumerate(base) for u in base[k:]]+[(i-j-t)**2,(i-j)**2,(j-t)**2,(a-t)**2,(i-2*t)**2,(a-2*t)**2]
def verify_co(f,l,path,cons):
 den,weights=json.load(open(path))
 assert den>0 and len(cons)==len(weights)
 target=ctx.from_dict({m[:4]+(0,):int(c)*den for m,c in f.terms() if m[4]==l})
 for entries,g in zip(weights,cons):
  assert all(len(e)==6 and min(e)>=0 for e in entries)
  target-=ctx.from_dict({tuple(e[:-1]):e[-1] for e in entries})*g
 assert min(target.coeffs())>=0
 print(path,len(target))
if __name__=='__main__':
 for P,Q,name in [(x*z,y*w,'xz'),(y*z,x*w,'yz')]:
  f=poly(P,Q)
  den=(1+2*i)*(1+2*t)**7
  assert f%den==0 and max(m[4] for m,c in f.terms())==2
  for l in range(3):verify_co((f//den)*(1+i+j+t+a),l,name+str(l)+'.json',basis())
