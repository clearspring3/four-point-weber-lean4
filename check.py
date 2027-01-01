if not __debug__: raise RuntimeError('Assertions required')
import os,runpy
os.chdir(os.path.dirname(os.path.abspath(__file__)))
import audit
import verify_disc,verifyneg
verify_disc.check()
verifyneg.verify()
import greedy,certneg,negpoly,negF
assert greedy.f==negpoly.poly(negpoly.x*negpoly.y,negpoly.z*negpoly.w)
assert certneg.f==negF.poly(negF.x*negF.y,negF.z*negF.w)
assert greedy.g==(greedy.p+greedy.q)*(greedy.lo+greedy.r*greedy.hi)-2*greedy.p*greedy.q*(1+greedy.r)
runpy.run_path('verifypos.py',run_name='__main__')
import inner
import vector_check
vector_check.check()
assert greedy.greedy(greedy.f,greedy.g)[1].degrees()[4] <= 2
assert greedy.f.degrees()[4] == 3

print('All exact polynomial checks passed')
