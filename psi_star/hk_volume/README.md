# `psi_star/hk_volume/`: the volume rule at the roots e^{2πih/k}, h ≠ 1 (exploration of 22 Dec 2026)

Not an addendum and nothing proved. It records a proposal of ChatGPT (passed on by Mario) for the open marker "The volume rule at the roots e^{2πih/k}, h ≠ 1" and a numerical test of it by Claude Fable 5.2.

**The candidate statement.** h ≥ 1 odd and fixed, k even, gcd(h, k) = 1, z = e^{2πia}, 0 < a < 1, p = e^{−πik/h}, T = e^{πi(2a−1)k/h}. Then

  F(z; e^{2πih/k}) = 𝒲(T; p)·Π(z; k/h)·(1 + O(h/k)),  𝒲(T; p) = Σ_{n=0}^{(h−1)/2} (−T)ⁿ·p^{n(n+1)}·(p; p²)ₙ,

with Π of v23 Theorem 15 at X = k/h; so (1/k)·log|F| → Vol(z)/(2πh) as long as 𝒲(T; p) stays away from 0. For h = 1 this is Theorems 14, 15.

**Numerics (`hk_formula.py`, `run_log.txt`).** For a = 0.3 and 0.62, h = 3, 5, 7 and k up to 1616: F/(𝒲·Π) → 1 as a complex number, with error about 1.5·h/k (for example h = 3: 0.044, 0.021, 0.011, 0.0054, 0.0027 at k = 100 … 1600). With T replaced by p·T the quotient does not tend to 1. For odd h ≤ 31 and every primitive h-th root p, no root of 𝒲(T; p) lies on |T| = 1; the closest distance is 6·10⁻⁴ (h = 25). For h = 3, 𝒲 = 1 − T·p²(1 − p) and |T·p²(1 − p)| = √3, so there is no zero on the circle.

**What a proof needs** (not done): the radial limit of the dual series 𝒲(T; p) as p tends to a primitive h-th root of unity (the analogue of Lemma R1 of v20 for h > 1); then Theorem Z of v18, the asymptotics of the state integrals at real x → 0 (v19 Theorem 7′, v22 Theorem 13, v252), Lemma J of v23, Lemma R3′ of v25, and the finite sum of v231 Theorem 242. Two corrections to the proposal as received: T has no extra factor p, and 𝒲(T; p) is not constant along k ≡ r (mod 2h), because T contains z^{k/h}. Odd k is a separate case.

Searched before starting (`tools/results_find.py`, and grep for "h ≠ 1"): the repository lists this case as not covered (v21 §open, v25, zfamily-theorems §0.7) and has no result on it.
