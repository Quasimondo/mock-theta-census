# Test of the formula of v103 §3 item 1, which v103 left unverified (Claude Opus, 6 Dec 2026):
#   H(x) = A* + B* x + phi(x) - Q^-2 x (x - Q) phi(x/Q),   C* = phi(1),
# for the kernel H(x) = sum_k h_k x^k of R_{2,l} (coefficient h_k of u_{-k}), k = 2, F1, l = 1, 2.
# Coefficientwise: h_0 = A* + phi_0, h_1 = B* + phi_1 + Q^-1 phi_0, h_n = phi_n - Q^-n (phi_{n-2} - phi_{n-1}) (n >= 2),
# so phi is determined by H, A*, B*. The content is that sum_n phi_n converges in Q((Q)) and equals C* = sum_k h_k c_k.
# Inputs, all from the text: h_k from Theorem 111 of v104 (R_{2,1} = z00 u+ - z01 u-, R_{2,2} = z10 u- - Q z11 u+),
# A*, B* from Observation M14 (theorem since v106), c_k from the three-term relation (v103 §1).
# Controls: A* or B* changed by Q^5.
# Result (run_log_check_phi.txt, Q^400): with the M14 values val phi_n grows (val phi_{2m} = (m+1)(m+2) as far as reliable)
# and phi(1) = C* to Q^147 for l = 1, 2; with either control phi_n diverges (valuations to -infinity).
import sys
P = int(sys.argv[1]) if len(sys.argv) > 1 else 120     # precision: Q^P
NK = 2*int((P + 2)**0.5) + 12                           # number of kernel terms; h_k has valuation about k^2/4
LOW = -3*P                                              # lowest exponent kept

class L:                                                # truncated Laurent series {exp: coeff}, exp <= P
    def __init__(s, d=None): s.d = {e: c for e, c in (d or {}).items() if c and e <= P}
    def __add__(s, o):
        d = dict(s.d)
        for e, c in o.d.items(): d[e] = d.get(e, 0) + c
        return L(d)
    def __neg__(s): return L({e: -c for e, c in s.d.items()})
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        d = {}
        for e1, c1 in s.d.items():
            for e2, c2 in o.d.items():
                if e1 + e2 <= P: d[e1 + e2] = d.get(e1 + e2, 0) + c1*c2
        return L(d)
    def sh(s, k): return L({e + k: c for e, c in s.d.items()})
    def val(s): return min(s.d) if s.d else None
mono = lambda e, c=1: L({e: c})
ONE = mono(0)
def trunc(x, m): return L({e: v for e, v in x.d.items() if e <= m})

def series(f):                                          # power series from a coefficient function list
    return L({e: c for e, c in enumerate(f)})
def ipoch(n):                                           # 1/(Q)_n to Q^P
    r = [1] + [0]*P
    for m in range(1, n + 1):
        for i in range(m, P + 1): r[i] += r[i - m]
    return series(r)
qinf = [1] + [0]*P
for m in range(1, P + 1):
    for i in range(P, m - 1, -1): qinf[i] -= qinf[i - m]
iqinf = ipoch(P)
def zser(f, g):                                         # sum_j Q^f(j)/(Q)_g(j)
    r = L()
    for j in range(P):
        if f(j) > P: break
        r = r + ipoch(g(j)).sh(f(j))
    return r
z00 = zser(lambda j: j*j, lambda j: 2*j); z01 = zser(lambda j: j*j + j, lambda j: 2*j + 1)
z10 = zser(lambda j: j*j + j, lambda j: 2*j); z11 = zser(lambda j: j*j + 2*j, lambda j: 2*j + 1)
def fa(a):                                              # f(a) = sum_s (-1)^s Q^((35 s^2 + a s)/2)
    d = {}
    for s in range(-20, 21):
        e2 = 35*s*s + a*s
        if e2 % 2 == 0 and 0 <= e2//2 <= P: d[e2//2] = d.get(e2//2, 0) + (-1)**(s % 2)
    return L(d)
def kernel(l):                                          # h_k, k = 0 .. NK-1
    h = []
    for k in range(NK):
        i = k//2
        if l == 1: t = z00*ipoch(2*i).sh(i*i - i) if k % 2 == 0 else -(z01*ipoch(2*i + 1).sh(i*i))
        else:      t = -(z11*ipoch(2*i).sh(i*i - i + 1)) if k % 2 == 0 else z10*ipoch(2*i + 1).sh(i*i)
        h.append(t)
    return h
AB = {1: (iqinf*(fa(1) + fa(29).sh(3)), -(iqinf*fa(15))),
      2: (-(iqinf*fa(15).sh(1)), iqinf*(fa(13) - fa(27).sh(2)))}
# c_k
c = [L(), L()]
for n in range(NK):
    c.append(c[n].sh(n + 2) - mono(n + 2) + c[n + 1].sh(1))

def phi_of(h, A, B):                                    # phi_n, each cut at its reliable bound R_n (inputs are exact to Q^P)
    R = [P, P - 1]
    ph = [trunc(h[0] - A, R[0])]
    ph.append(trunc(h[1] - B - ph[0].sh(-1), R[1]))
    for n in range(2, NK):
        R.append(min(R[n - 2], R[n - 1]) - n)
        ph.append(trunc(h[n] + (ph[n - 2] - ph[n - 1]).sh(-n), R[n]))
    return ph, R

print(f'precision Q^{P}, {NK} kernel terms')
WIN = None
for l in (1, 2):
    h = kernel(l); A, B = AB[l]
    Cstar = L()
    for k in range(NK): Cstar = Cstar + h[k]*c[k]
    for name, (A_, B_) in (('M14 values', (A, B)), ('control A* + Q^5', (A + mono(5), B)), ('control B* + Q^5', (A, B + mono(5)))):
        ph, R = phi_of(h, A_, B_)
        nn = [n for n in range(NK) if R[n] >= 0]
        vals = [(n, ph[n].val(), R[n]) for n in nn]
        # window: n1 = first n whose reliable part is empty (val phi_n1 > R_n1); sum n < n1 and compare to Q^R_n1.
        # This assumes that the omitted phi_n, n > n1, also have valuation > R_n1 (true if the valuations keep
        # growing as printed; for the controls n1 does not exist below the cut and the window is that of the M14 run).
        n1 = next((n for n in nn if ph[n].val() is None), None)
        if n1 is None: n1 = WIN
        else: WIN = n1
        m = R[n1]
        S = L()
        for n in range(n1): S = S + ph[n]
        d = trunc(S - Cstar, m)
        print(f'  l = {l}, {name}: (n, val phi_n, reliable to) = {vals[::2]}')
        print(f'      phi(1) - C* to Q^{m}: ' + ('0' if not d.d else f'lowest term Q^{d.val()}, coefficient {d.d[d.val()]}'))
