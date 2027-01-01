import sympy as s
a,b,c=s.symbols('a b c')
def disc(x,z,w):
 K=(x*x+z*z+1+w*w)/4
 return s.Poly(16*(4*K*x*x*z*w+2*(w-x*z)*K*K-z*w*(w+x-K*(1-x))**2),a,b,c)
def transform(poly,X,Y,Z,U,V,W):
 i,j,k=poly.degree_list()
 return sum(n*(X**l*Y**m*Z**r*U**(i-l)*V**(j-m)*W**(k-r)) for (l,m,r),n in poly.terms())
P=s.Poly
A,B,C=[P(v,a,b,c) for v in (a,b,c)]
def report(p):
 n=[(m,t) for m,t in p.terms() if t<0];print(len(p.terms()),len(n),n[:5])
if __name__=='__main__':
 report(transform(disc(1-a,1-b,1+c),A+B,B,2*C,1+A+B,1+A+B,1+C))
 report(transform(disc(1-a,1+b,1+c),A,B,2*C,1+A,1+B,1+C))
