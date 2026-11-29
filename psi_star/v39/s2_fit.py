"""Addendum v39, exploratory: are there solutions of the continued law below the axis that are power series in R = e^(-pi i tau)?
   Ansatz G = (g_0(R), g_1(R)), polynomials of degree d with unknown coefficients; the law G(tau) = N(tau) + M(tau) G(-1/tau) at 14 points
   tau = x - 0.9i gives 28 linear equations (|R| and |Rt| are below 0.07 there).  Least squares in double precision; N, M at 16 digits.
   Printed: the largest residual and the three smallest singular values (columns scaled to maximum 1).
Usage: python3 s2_fit.py"""
import numpy as np
from mpmath import mp, mpc, nstr
from twist import NM
mp.dps = 16
xs = ("-0.56", "-0.47", "-0.39", "-0.3", "-0.22", "-0.13", "-0.05", "0.04", "0.12", "0.21", "0.29", "0.38", "0.46", "0.55")
data = []
for x in xs:
    tau = mpc(x, "-0.9"); N, M = NM(tau)
    data.append((complex(tau), [complex(N[0]), complex(N[1])], np.array([[complex(M[i, j]) for j in range(2)] for i in range(2)])))
for d in (4, 6, 8):
    rows = []; rhs = []
    for tau, N, M in data:
        R = np.exp(-1j*np.pi*tau); Rt = np.exp(1j*np.pi/tau)
        for i in range(2):
            row = np.zeros(2*(d + 1), complex)
            for comp in range(2):
                for m in range(d + 1): row[comp*(d + 1) + m] = (R**m if comp == i else 0) - M[i, comp]*Rt**m
            rows.append(row); rhs.append(N[i])
    A = np.array(rows); b = np.array(rhs); sc = np.abs(A).max(axis=0)
    sol, _, _, sv = np.linalg.lstsq(A/sc, b, rcond=None); sol = sol/sc
    print(f"degree {d}: {2*(d + 1)} unknowns, 28 equations: largest residual {np.abs(A @ sol - b).max():.1e};  smallest singular values " + ", ".join(f"{v:.1e}" for v in sv[-3:]) + f";  |R|^(d+1) = {0.0592**(d + 1):.1e}")
