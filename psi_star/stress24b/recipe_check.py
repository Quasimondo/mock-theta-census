"""Round 24b: checks of my recipe.py against values stated in v190, v213, v215 (N' = 1, 2), and (R_2) against (R_4)."""
import mpmath as mp, recipe as R, time
t0=time.time()
print("== 24b.0 recipe.py self-checks ==")
mp.mp.dps=60
I=mp.mpc(0,1)
# N'=1 checks: w0 = 1/phi (alpha), w0 = e^{i pi/3} (beta)
phi=(1+mp.sqrt(5))/2
r=R.recipe_RN(mp.mpf(1),1,1/phi, I*mp.log(phi),4)
print("N'=1 phi: E", r['E'], "pi^2/20", mp.pi**2/20, "c", r['c'], mp.sqrt(2/mp.sqrt(5)), "c1", r['coef'][1], -mp.sqrt(5)/40, "c2", r['coef'][2], "removed X/tau", r['removed'][(1,-1)])
r=R.recipe_RN(mp.mpf(1),1,mp.expjpi(mp.mpf(1)/3), -mp.pi/6,3)
print("N'=1 e^{i pi/3}: E", r['E'], "c", r['c'], "c1", r['coef'][1], -17*mp.sqrt(3)*I/216, "removed X/tau", r['removed'][(1,-1)])
for s in (1,-1):
  w0=s*mp.expjpi(mp.mpf(1)/6)
  a=R.recipe_RN(mp.mpf(-1),2,w0,-mp.pi/12,4); b=R.recipe_R4(w0,4)
  print("N'=2 w0=%+d e^{i pi/6}: E"%s, a['E'], "b1", a['coef'][1], b['coef'][1], "b2", a['coef'][2], b['coef'][2], "|diff b3,b4|", abs(a['coef'][3]-b['coef'][3]), abs(a['coef'][4]-b['coef'][4]), "X/tau", abs(a['removed'][(1,-1)]))
print("  [%.0f s]" % (time.time()-t0))
