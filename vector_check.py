# Exact independent check of the vector expansion with square roots in SymPy.
import sympy as s
def check():
 I=s.eye(3)
 for mat in [[I[:,0],-I[:,0],I[:,1],I[:,2]],
             [I[:,0],I[:,1],s.Matrix([-3,-4,0])/5,s.Matrix([2,-2,1])/3],
             [I[:,0],I[:,1],I[:,2],s.Matrix([-2,-2,-1])/3],
             [I[:,0],I[:,0],-I[:,0],s.Matrix([3,4,0])/5]]:
  W=sum(mat,s.zeros(3,1))/2
  for t in [s.Rational(1,3),s.Rational(4,5)]:
   h=s.Integer(3)
   y=[X-W for X in mat]
   a=[1/(X-t*W).norm() for X in mat]
   d=[h/u for u in a]
   D=s.prod(d)
   L=h**2*t*W.dot(W);A=(1-t)*L;F=h*h-L
   S=sum(a);T=sum(1/u for u in a)
   J=D*(4*t**3*W.dot(W)-4+(1-t)*((S-2)*(T-F*S/h**2+2*A/h**2)+F*sum(u*u for u in a)/h**2))/2
   v=sum((u*(X-t*W) for u,X in zip(a,mat)),s.zeros(3,1))-2*(1-t)*W
   direct=t*D*(4*t*t*W.dot(W)-v.dot(v))/2
   reduced=J-sum(t*h*h*y[0].dot(y[k])*(d[0]*d[k]+D/(d[0]*d[k])) for k in [1,2,3])
   assert s.expand(direct-reduced)==0
 print('8 exact vector expansion checks passed')
if __name__=='__main__':check()
