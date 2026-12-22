"""SymPy checks of the arithmetic printed in Section 14 (waves 54-64) of the 2026-12-17 edition.
Exit 0 iff every real check passes and every planted false variant is rejected."""
import sys, sympy as sp
fails=[]
def check(name, cond, expect=True):
    ok = (bool(cond)==expect)
    print(("PASS " if ok else "FAIL ")+name+("" if expect else " [plant: must be false]"))
    if not ok: fails.append(name)
t,w,de0,f3,ga3,f2,ga2=sp.symbols('t w de0 f3 ga3 f2 ga2')
# TOPO cyclotomic product (wave 55)
lhs=(t-1)*(t**2+1)*(t**4+1)*(t**4-t**2+1)
check("Delta_inf(F0) = (t-1)Phi4 Phi8 Phi12", sp.expand(lhs-(t-1)*sp.cyclotomic_poly(4,t)*sp.cyclotomic_poly(8,t)*sp.cyclotomic_poly(12,t))==0)
check("plant: Phi6 in place of Phi12", sp.expand(lhs-(t-1)*sp.cyclotomic_poly(4,t)*sp.cyclotomic_poly(8,t)*sp.cyclotomic_poly(6,t))==0, False)
# c7 two lines (wave 58)
c7=-(3*f2-5)*(36*f2-27*ga2-40)/378
check("c7 vanishes on f2=5/3", sp.simplify(c7.subs(f2,sp.Rational(5,3)))==0)
check("c7 vanishes on 36f2-27ga2=40", sp.simplify(c7.subs(ga2,(36*f2-40)/27))==0)
check("intersection stratum (5/3,20/27) on both lines", 36*sp.Rational(5,3)-27*sp.Rational(20,27)==40)
check("plant: c7 irreducible quadric", len(sp.factor_list(sp.expand(c7))[1])==1, False)
# [w^6]N8 on stratum (wave 64, verifier-3)
N86=sp.Rational(2,3)*de0**2+sp.Rational(16,27)*f3*de0-sp.Rational(2,5)*ga3*de0+sp.Rational(175,1944)*f3**2-sp.Rational(23,180)*f3*ga3+sp.Rational(9,200)*ga3**2
fac=(180*de0+35*f3-27*ga3)*(180*de0+125*f3-81*ga3)/48600
check("[w^6]N8 factorisation", sp.expand(N86-fac)==0)
onA=sp.expand(fac.subs(ga3,sp.Rational(5,3)*f3))
check("[w^6]N8 on A = (f3-18de0)^2/486", sp.expand(onA-(f3-18*de0)**2/486)==0)
check("plant: on A = (f3-18de0)^2/468", sp.expand(onA-(f3-18*de0)**2/468)==0, False)
eq=sp.expand(486*onA+486)  # header: onA = -1
check("discriminant -629856", sp.discriminant(eq,de0)==-629856)
sols=sp.solve(eq,de0)
check("complex roots f3/18 +- i sqrt6/2", set(sp.simplify(s-f3/18) for s in sols)=={sp.I*sp.sqrt(6)/2,-sp.I*sp.sqrt(6)/2})
sols2=sp.solve(sp.expand(486*onA-486),de0)
check("opposite sign: real roots f3/18 +- sqrt6/2", set(sp.simplify(s-f3/18) for s in sols2)=={sp.sqrt(6)/2,-sp.sqrt(6)/2})
for d in (sp.Rational(-157,36),sp.Rational(-67,36)):
    check(f"off-A point (7,0,{d}) satisfies [w^6]N8=-1", fac.subs({f3:7,ga3:0,de0:d})==-1)
check("plant: off-A point (7,0,-1) satisfies row", fac.subs({f3:7,ga3:0,de0:-1})==-1, False)
# drop-9 hand correction
B0=w**4; B1=sp.Rational(4,3)*w**3
check("-6 B0 B1 (1/3) w^-2 = -8/3 w^5", sp.simplify(-6*B0*B1*sp.Rational(1,3)*w**-2+sp.Rational(8,3)*w**5)==0)
check("net drop-9 shift -8/3 + 2 = -2/3", sp.Rational(-8,3)+2==sp.Rational(-2,3))
check("S first enters at drop ab-M = 8", 3*4-4==8)
# kappa values printed (wave 55): denominators are powers of 3
check("kappa denominators 6561=3^8, 729=3^6", 6561==3**8 and 729==3**6)
# dependency counts
check("58 rows = 24+11+23; 55 = 23+10+22", 24+11+23==58 and 23+10+22==55)
print("FAILS:",fails); sys.exit(1 if fails else 0)
