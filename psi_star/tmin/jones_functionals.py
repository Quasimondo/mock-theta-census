# T9 of docs/related-tmin.md: is psi_1* a weighted sum of the coloured Jones polynomials of the figure-eight knot?
# r odd, h of order r, t = h^2, J_N = J_N(4_1; t) = sum_n prod_{k<=n} (t^N + t^-N - t^k - t^-k), N = 1..r-1 (J_N = J_{r-N}).
# 1. the phase of S_r = 3 psi_1*(h) against TV_r of the Gieseking manifold for all odd r;  2. the profile of J_N;
# 3. scan of weighted sums against the family on Galois orbits;  4. a bilinear relation (Parseval) at even order.
import numpy as np
from mpmath import *
from gieseking_tv import tv_gies, Speriod
mp.dps = 40
np.seterr(all='ignore')
def JN(h, r):
    out = [mpf(0)]
    for N in range(1, r):
        x = h**(2*N) + h**(-2*N); p = mpc(1); s = mpc(1)
        for k in range(1, min(N, r - N)):
            p *= x - h**(2*k) - h**(-2*k); s += p
        out.append(s.real)
    return out
if __name__ == "__main__":
    print("1. w = S_r e^{-2 pi i (4 - r)/12}/TV_r at h = e^{2 pi i/r}:  (1 - Re w) r  and  -(Im w) r   [pi/2 = 1.5708]")
    for r in (31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 101, 201):
        h = exp(2j*pi/r); w = Speriod(-1, h, r)*exp(-2j*pi*mpf(4 - r)/12)/tv_gies(h, r).real
        print(f"   r = {r:3d}: {nstr((1 - w.real)*r, 5):>8s}   {nstr(-w.imag*r, 6):>8s}", flush=True)
    print("2. J_{(r-1)/2 - l}/(r TV_r), l = 0..7, at h = e^{2 pi i/r}")
    for r in (41, 81, 161):
        h = exp(2j*pi/r); J = JN(h, r); T = tv_gies(h, r).real; m = (r - 1)//2
        print(f"   r = {r}: " + ", ".join(nstr(J[m - l]/(r*T), 4) for l in range(8)), flush=True)
    print("3. scan, r = 17, 19, 23: L = sum_N w_N J_N, w_N = h^(a N^2 + b N/2) [a = k/d, d in 1, 2, 3, 4, 5, 15, |k| <= 4, or a = 0; |b| <= 12],")
    print("   over all N, over odd N, or with the sign (-1)^N;  targets S(z; Q), Q = h^(+-1), h^(+-2), z = +-h^(k/2), |k| <= 8;  relation T = c h^(s/2) L, |s| <= 16")
    mp.dps = 30
    RS = (17, 19, 23); S = np.arange(-16, 17); data = {}
    for r in RS:
        hs = [exp(2j*pi*j/r) for j in range(1, r)]
        J = np.array([[float(x) for x in JN(h, r)] for h in hs])
        hh = np.array([complex(h**((r + 1)//2)) for h in hs]); hc = hh**2; Ns = np.arange(r); L = {}
        for (num, den) in [(0, 1)] + [(n, d) for d in (1, 2, 3, 4, 5, 15) for n in (-4, -3, -2, -1, 1, 2, 3, 4) if np.gcd(abs(n), d) == 1]:
            e = (num*pow(den, -1, r)) % r
            for b in range(-12, 13):
                for par in ("all", "odd", "alt"):
                    wpar = np.ones(r) if par == "all" else ((Ns % 2 == 1).astype(float) if par == "odd" else (-1.0)**Ns)
                    L[(num, den, b, par)] = ((hc[:, None]**((e*Ns*Ns) % r))*(hh[:, None]**(b*Ns))*wpar[None, :]*J).sum(axis=1)
        Tg = {(e2, sig, k2): np.array([complex(Speriod(sig*mpmathify(x)**k2, mpmathify(x)**e2, r)) for x in hh]) for e2 in (2, -2, 4, -4) for sig in (1, -1) for k2 in range(-8, 9)}
        data[r] = (L, Tg, hh)
    corr = None; spread = None
    for r in RS:
        L, Tg, hh = data[r]; Lk = list(L); Tk = list(Tg)
        LM = np.array([L[k] for k in Lk]); TM = np.array([Tg[k] for k in Tk])
        nL2 = (np.abs(LM)**2).sum(axis=1); nT2 = (np.abs(TM)**2).sum(axis=1)
        C = np.zeros((len(S), len(Lk), len(Tk))); Sp = np.zeros((len(S), len(Lk), len(Tk)))
        for si, s in enumerate(S):
            Hs = hh**s
            C[si] = np.abs(np.conj(LM*Hs[None, :]) @ TM.T)**2/(nL2[:, None]*nT2[None, :] + 1e-300)
            for j in range(len(Tk)):
                R = LM/TM[j][None, :]/Hs[None, :]; mn = R.mean(axis=1)
                Sp[si, :, j] = np.abs(R - mn[:, None]).max(axis=1)/(np.abs(mn) + 1e-300)
        corr = C if corr is None else np.minimum(corr, C); spread = Sp if spread is None else np.maximum(spread, Sp)
    i = np.unravel_index(np.argmax(corr), corr.shape); j = np.unravel_index(np.argmin(spread), spread.shape)
    print(f"   {len(Lk)} sums, {len(Tk)} targets.  Largest correlation^2 holding at all three r: {corr[i]:.3f}  [a = {Lk[i[1]][0]}/{Lk[i[1]][1]}, b = {Lk[i[1]][2]}, {Lk[i[1]][3]}; Q = h^{Tk[i[2]][0]//2}, z = {'-' if Tk[i[2]][1] < 0 else ''}h^({Tk[i[2]][2]}/2); s = {S[i[0]]}]")
    print(f"   smallest spread of the ratio L/(h^(s/2) T) over the orbits (relative to its mean), holding at all three r: {spread[j]:.2f}")
    mp.dps = 30
    print("4. even order X, zeta = e^{2 pi i j/X}: J_{X/2}(4_1; zeta) = sum_n (-1)^n |(-zeta;zeta)_n|^2 against (1/X) sum_k F(zeta^k; zeta) conj F(-zeta^k; zeta)")
    def F(z, q, N):
        s = mpc(0); poch = mpc(1)
        for n in range(N):
            s += z**n*q**(n*(n + 1)//2)*poch; poch *= 1 + q**(n + 1)
        return s
    for X, j in ((8, 1), (10, 3), (14, 1), (20, 1), (20, 7), (40, 1), (80, 1)):
        z = exp(2j*pi*j/X); N = X//2; x = z**N + z**(-N); p = mpc(1); lhs = mpc(1)
        for k in range(1, N): p *= x - z**k - z**(-k); lhs += p
        rhs = sum(F(z**k, z, N)*conj(F(-z**k, z, N)) for k in range(X))/X
        print(f"   X = {X}, j = {j}: J = {nstr(lhs.real, 12)},  difference {nstr(abs(lhs - rhs), 3)}", flush=True)
