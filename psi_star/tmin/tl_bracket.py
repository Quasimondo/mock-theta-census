# Kauffman bracket of (cabled) braid closures through the Temperley-Lieb representation on (C^2)^{(x) n}; used by wrt_whitehead.py.
import numpy as np, itertools
from functools import reduce
def tl_mats(A):
    c = np.zeros(4, dtype=complex); c[1] = 1j*A; c[2] = -1j/A          # cup = iA e1(x)e2 - i/A e2(x)e1
    E = np.outer(c, c)                                                  # cup o cap
    K = np.diag([-A*A, -1/(A*A)])
    return E, K
def bracket(word, n, A):
    """<closure of the braid word> ; generator +i -> A + E/A on strands i, i+1 ; -i -> 1/A + A E"""
    if n == 0: return 1.0
    E, K = tl_mats(A); I2 = np.eye(2)
    def gen(i, eps):
        ops = [I2]*(i - 1) + [(A*np.eye(4) + E/A) if eps > 0 else (np.eye(4)/A + A*E)] + [I2]*(n - i - 1)
        return reduce(np.kron, ops)
    X = np.eye(2**n, dtype=complex)
    for g in word: X = gen(abs(g), 1 if g > 0 else -1) @ X
    Kn = reduce(np.kron, [K]*n)
    return np.trace(X @ Kn)
def components(word, n):
    """labels of the strand positions at the top, by component"""
    perm = list(range(n))
    for g in word:
        i = abs(g) - 1; perm[i], perm[i + 1] = perm[i + 1], perm[i]
    lab = [-1]*n; c = 0
    for s in range(n):
        if lab[s] < 0:
            t = s
            while lab[t] < 0: lab[t] = c; t = perm[t]
            c += 1
    return lab, c
def cable(word, n, mult):
    """mult[c] parallel copies of component c (blackboard framing). returns (word, number of strands)"""
    lab, nc = components(word, n)
    cur = list(lab)                                  # component at each position, changes along the braid
    out = []
    for g in word:
        i = abs(g) - 1; eps = 1 if g > 0 else -1
        k1 = mult[cur[i]]; k2 = mult[cur[i + 1]]
        off = sum(mult[cur[j]] for j in range(i))
        for a in range(k1, 0, -1):
            for b in range(1, k2 + 1):
                out.append(eps*(off + a + b - 1))
        cur[i], cur[i + 1] = cur[i + 1], cur[i]
    return out, sum(mult[c] for c in cur)
def self_writhe(word, n):
    lab, nc = components(word, n); cur = list(lab); w = [0]*nc; lk = 0
    for g in word:
        i = abs(g) - 1
        if cur[i] == cur[i + 1]: w[cur[i]] += 1 if g > 0 else -1
        else: lk += 1 if g > 0 else -1
        cur[i], cur[i + 1] = cur[i + 1], cur[i]
    return w, lk/2
CHEB = {0: {0: 1}, 1: {1: 1}, 2: {2: 1, 0: -1}, 3: {3: 1, 1: -2}, 4: {4: 1, 2: -3, 0: 1}}
def colored_bracket(word, n, colors, A):
    """<D(S_{colors[0]}, S_{colors[1]}, ...)> with blackboard framing"""
    lab, nc = components(word, n); tot = 0
    for combo in itertools.product(*[CHEB[c].items() for c in colors]):
        mult = [k for k, _ in combo]; coef = 1
        for _, v in combo: coef *= v
        w2, n2 = cable(word, n, mult)
        tot += coef*bracket(w2, n2, A)
    return tot
if __name__ == "__main__":
    A = np.exp(0.37j)*1.1; d = -A*A - 1/(A*A)
    print("unknot:", bracket([], 1, A)/d, " kink sigma_1:", bracket([1], 2, A)/d, " -A^3 =", -A**3, " -A^-3 =", -A**-3)
    t = A**-4
    for w, nm in (([1, 1, 1], "sigma_1^3"), ([-1, -1, -1], "sigma_1^-3")):
        V = (-A**3)**(-sum(1 if g > 0 else -1 for g in w))*bracket(w, 2, A)/d
        print(nm, "V(t = A^-4) =", V, "  t + t^3 - t^4 =", t + t**3 - t**4, "  mirror:", 1/t + t**-3 - t**-4)
    W = [1, -2, 1, -2, -2]
    print("Whitehead word: components", components(W, 3), "self writhes, lk", self_writhe(W, 3))
