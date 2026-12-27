from mpmath import mp, mpc, polylog, im, arg, log, fabs, polyroots, mpf, nstr
mp.dps=40
D=lambda z: im(polylog(2,z))+arg(1-z)*log(fabs(z))
M=[[1,2,-2],[2,8,-7],[-2,-7,8]]
Mi14=[[30,-4,4],[-4,8,6],[4,6,8]]   # 14*M^-1
ws=polyroots([1,0,2,0,1,0,0,0,-1],maxsteps=200,extraprec=100)  # w^8+2w^6+w^4-1
for w in ws:
    P=w**3*(w**2+1)**2; z2=1/(w*(P+1)); z3=w*z2; z1=z3**2/(z2**2+z3**2); z=[z1,z2,z3]
    res=max(abs((1-z[i]) - z[0]**M[i][0]*z[1]**M[i][1]*z[2]**M[i][2]) for i in range(3))
    zs=[1-x for x in z]
    resd=max(abs((1-zs[i])**14 - zs[0]**Mi14[i][0]*zs[1]**Mi14[i][1]*zs[2]**Mi14[i][2]) for i in range(3))
    print('w^2=',nstr(w**2,8),' res M:',nstr(res,3),' res M^-1 (14th powers):',nstr(resd,3),' sum D(z)=',nstr(sum(D(x) for x in z),12),' sum D(1-z)=',nstr(sum(D(x) for x in zs),12))
print('v3 =', nstr(D(mpc(0.5, mpf(3).sqrt()/2)),12))
