# Mock theta search: addendum v237 (the fixed-z function F(ζ; ζe^{−t}) at 5 | m, h ≡ ±1 mod 5 is not bounded: it grows like (πt/(5m))^{1/2}·φ^{1/m}·|S_{m−1}′(1; ζ)|·e^{π²/(60m²t)}, answering v234 §6 item 3)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v236.md`. Task: `docs/addendum-v234.md` §6 item 3 — at an odd root of unity ζ = e(h/m) with 5 | m and h ≡ ±1 (mod 5), the leading amplitude A(h/m; ζ) = W₁ vanishes (Corollary 99 (c) of v234); is the fixed-z function F(ζ; ζe^{−t}) bounded as t → 0⁺?

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v237/check_v237.py`, output in `run_log_check_v237.txt`; 6 checks, all passed; separate code throughout, nothing from `fixed_z_growth.py`, no sympy). The arguments were read line by line; no gap. By hand: **Lemma P316** (a) (M_k(ζ⁻¹) = M_{k−1}(1), M₁(ζ⁻¹) = M_m(1), the inverse of M_m(1) and the product), (b) (the derivative of the determinant, T_m(x) = xS_{m−1}(xζ), S_{m−1}(1) = 0), (d) (S₄(x; ζ) = 1 − x(1 + ζ⁴) + x²ζ⁴); **Theorem 249** (the subtraction of y⁻¹q⁻¹ψ₀, the factor 1 − e^{−v/m}e^{−rt} killing the constant and linear terms, the Gaussian integral, (z/y)dy/dz = −1/β). Numerically: **Lemma P316** (a), (b) with the sum formula at all 60 fractions with odd 5 | m ≤ 55, h ≡ ±1 (v237: m ≤ 35), ≤ 2·10⁻⁴²; (c) with z·dA/dz at z = ζ taken as a numerical derivative of the amplitude built directly (with the branch w(z) through 1/φ) at 1/5, 4/15, 11/15, 6/25, relative difference ≤ 5·10⁻⁴⁹; (d); **Theorem 249** at four cusps not used in v237 (11/15, 14/25, 16/35, 19/45): |F(ζ; ζe^{−t})| divided by the prediction is 0.9996, 0.9996, 0.9995, 0.9997 at m²t = 0.004 and approaches 1 as t decreases; **Observation M99** (a) extended to odd 5 | m ≤ 125 (v237: ≤ 85): S_{m−1}′(1; ζ) ≠ 0 at all 290 fractions, smallest modulus 2 sin(π/5) = 1.17557 at m = 5. My slips: none.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. By hand: Lemma P316 (a) (the shift M_k(ζ⁻¹) = M_{k−1}(1), the inverse of M_m(1) and the product), (c) (Ã(h/m; ζ) = W̃_{−1} = y·W̃₀ because W̃₁ = 0; z·dw/dz = −m/√5); in Theorem 249 the expansion of g (the factor 1 − e^{−v/m}e^{−rt} against A₀ and Σ r·𝔞_r), the Gaussian integral ((1/T)∫e^{−βv²/(2T)}v² dv = (T/β)^{1/2}·(2π)^{1/2}/β), and the identification with z·dA/dz through (z/y)·dy/dz = −1/β. Lemma P316 (b), (d) were read. The theorem uses that ψ₀ is bounded at these roots (Theorem 244 of v233; also a consequence of Bajpai et al., arXiv:2202.12141, see `docs/library.md`). Growth is proved for m = 5; for the other m it needs S_{m−1}′(1; ζ) ≠ 0, which is Observation M99 (numerical). All five computational checks below were run in `psi_star/v237/fixed_z_growth.py` (output in `psi_star/v237/run_log.txt`, 6.7 s, all passed).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**.

Notation. As in `docs/addendum-v231.md` and `docs/addendum-v234.md`: m ≥ 5 is odd with 5 | m, gcd(h, m) = 1, ζ = e(h/m) = e^{2πih/m}, q = ζe^{−t} (t > 0), T = m²t, φ = (1 + √5)/2, w = 1/φ, β = (1 + 2w)/(1 + w) = √5/φ, X\* = log φ, y = w^{1/m} = φ^{−1/m}. For complex z near ζ, w(z) is the holomorphic branch of w² + w = z^{−m} with w(ζ) = 1/φ, y(z) = w(z)^{1/m} with y(ζ) = φ^{−1/m}, and

    A(h/m; z) = Σ_{r=0}^{m−1} ζ^{r(r+1)/2}·(z·y(z))^r·Π_{ρ=1}^{r} (1 + ζ^ρ y(z)),        𝔤(Y) = Y^{1/2}·Π_{ρ=1}^{m} ((1 + ζ^ρ Y)/(1 + ζ^ρ))^{ρ/m − ½}.

S_k(x; ζ), T_k(x; ζ) are the Schur polynomials of Lemma P309 of v234 (P_k = P_{k−1} + xζ^{k−1}P_{k−2}, (S_{−1}, S₀) = (0, 1), (T_{−1}, T₀) = (1, 0)), with transfer matrix N(x; ζ) = (S_m T_m; S_{m−1} T_{m−1}) = M_m(x)⋯M₁(x), M_k(x) = (1 xζ^{k−1}; 1 0), and primes denote ∂/∂x (e.g. S_{m−1}′(1; ζ) = ∂_x S_{m−1}(x; ζ)|_{x=1}).

---

## 0. Summary

1. **Answer to v234 §6 item 3.** No: the fixed-z function F(ζ; ζe^{−t}) at 5 | m, h ≡ ±1 (mod 5) is **not** bounded (unlike the moving-z function F(q; q) = q⁻¹ψ₀(q), which is bounded by Theorem 244 of v233). It grows at the **same exponential rate** e^{π²/(60m²t)}, lowered only by one power of t (prefactor t^{+1/2} instead of t^{−1/2}).

2. **Exact algebraic evaluation of the amplitude derivative (Lemma P316; proved, given Lemma P309, Theorem 245, and Corollary 99 of v234; §1).** For odd m with 5 | m and h ≡ ±1 (mod 5):
   - M_k(ζ⁻¹) = M_{k−1}(1) implies N(ζ⁻¹; ζ) = M_m(1)⁻¹·N(1; ζ)·M_m(1) = (−1/φ 0; ζ√5 φ), so S_{m−1}(ζ⁻¹; ζ) = ζ√5.
   - Differentiating det N(x; ζ) = −x^m at x = ζ⁻¹ gives

         ζ⁻¹·S_m′(ζ⁻¹; ζ) + m/√5 = S_{m−1}′(1; ζ) = (1/φ)·Σ_{j=0}^{m−2} (−1)^j ζ^{−j(j+1)/2} S_j(1; ζ) S_{j+1}(1; ζ).

   - Differentiating Theorem 245 (d) of v234 at z = ζ (using Ã(h/m; ζ) = y·conj A(h/m; 1)) gives

         (z·dA/dz)|_{z=ζ} = −(m / ((1 + w)·ζ·y²·(1 + y)·conj A(h/m; 1))) · S_{m−1}′(1; ζ),
         |(2πm²/β)^{1/2}·(𝔤(y)/m²)·(z·dA/dz)|_{z=ζ}| = (π/(5m))^{1/2}·φ^{1/m}·|S_{m−1}′(1; ζ)|.

   - At m = 5 (h = 1, 4): S₄′(1; ζ) = ζ⁻¹ − 1, so |S₄′(1; ζ)| = 2sin(π/5) ≠ 0.

3. **Exact radial asymptotic of F(ζ; ζe^{−t}) (Theorem 249; proved, given Lemmas P300–P302 of v231, Theorem 244 of v233, Corollary 99 of v234, and Lemma P316; §2).** For odd m with 5 | m and h ≡ ±1 (mod 5), as t → 0⁺:

       F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2}·e^{π²/(60m²t)}·(𝔤(y)/m²)·(z·dA/dz)|_{z=ζ} + O(t·e^{π²/(60m²t)}),
       |F(ζ; ζe^{−t})| = (πt/(5m))^{1/2}·φ^{1/m}·|S_{m−1}′(1; ζ)|·e^{π²/(60m²t)} + O(t·e^{π²/(60m²t)}).

   So F(ζ; ζe^{−t}) grows like C(h/m)·t^{1/2}e^{π²/(60m²t)} if and only if S_{m−1}′(1; ζ) ≠ 0 (equivalently x = 1 is a simple root of S_{m−1}(x; ζ), or x = ζ⁻¹ is a simple root of T_m(x; ζ)). In particular, growth is proved unconditionally at m = 5 (h = 1, 4), with constant (π/25)^{1/2}φ^{1/5}·2sin(π/5) = 0.4588292975….

   *How.* Subtracting y⁻¹q⁻¹ψ₀(q) = O(1) gives Σ ζⁿ(1 − y⁻¹e^{−nt})q^{n(n+1)/2}(−q; q)_n. In v231's saddle variable v = X − X\*, both factors (1 − y⁻¹e^{−(X/m+rt)}) and Σ 𝔞_r(X) vanish at v = 0, so their product kills the constant term, kills the linear v term (eliminating V₀‴(X\*)), and suppresses v231's O(t) error ε_r to O(t|v|). No higher-order expansion of Lemma P300 (b) is needed.

4. **Non-vanishing and mirror case (Observation M99; numerical; §3).** S_{m−1}′(1; ζ) ≠ 0 at all 136 fractions with odd 5 | m ≤ 85, h ≡ ±1 (mod 5) (minimum modulus 2sin(π/5) at m = 5; exact 𝔭₅-adic valuation 1 for m = 5, 15, 35, 45, 55 and 9 for m = 25, 75). Symmetrically, at 5 | m, h ≡ ±2 (mod 5) — where fixed z = 1 (ψ₁) is bounded — the moving-z perturbation F(e^{−t}; ζe^{−t}) grows at the same rate t^{1/2}e^{π²/(60m²t)}.

---

## 1. Transfer-matrix conjugation and the amplitude derivative

**Lemma P316 (proved, given Lemma P309, Theorem 245, and Corollary 99 of v234).** Let m ≥ 5 be odd with 5 | m, gcd(h, m) = 1, h ≡ ±1 (mod 5), ζ = e(h/m).

(a) N(ζ⁻¹; ζ) = M_m(1)⁻¹·N(1; ζ)·M_m(1) = (−1/φ 0; ζ√5 φ), so S_{m−1}(ζ⁻¹; ζ) = ζ√5.

(b) ζ⁻¹·S_m′(ζ⁻¹; ζ) + m/√5 = S_{m−1}′(1; ζ) = (1/φ)·Σ_{j=0}^{m−2} (−1)^j ζ^{−j(j+1)/2} S_j(1; ζ) S_{j+1}(1; ζ).

(c) With w = 1/φ, y = φ^{−1/m}, β = √5/φ:

    (z·dA/dz)|_{z=ζ} = −(m / ((1 + w)·ζ·y²·(1 + y)·conj A(h/m; 1))) · S_{m−1}′(1; ζ),
    |(2πm²/β)^{1/2}·(𝔤(y)/m²)·(z·dA/dz)|_{z=ζ}| = (π/(5m))^{1/2}·φ^{1/m}·|S_{m−1}′(1; ζ)|.

(d) For m = 5 (h = 1, 4): S₄′(1; ζ) = ζ⁻¹ − 1, so |S₄′(1; ζ)| = 2sin(π/5) ≠ 0.

*Proof.* (a) By Lemma P309 and Corollary 99 (c) of v234, at x = 1 the matrix N(1; ζ) = diag(S_m(1; ζ), T_{m−1}(1; ζ)) = diag(φ, −1/φ) (since S_m(1; ζ) = φ by Lemma P310 of v234 and S_m + T_{m−1} = 1). In N(x; ζ) = M_m(x)M_{m−1}(x)⋯M₁(x) with M_k(x) = (1 xζ^{k−1}; 1 0), setting x = ζ⁻¹ shifts every index by 1 mod m: M_k(ζ⁻¹) = M_{k−1}(1) for k ≥ 2 and M₁(ζ⁻¹) = (1 ζ⁻¹; 1 0) = M_m(1). Hence

    N(ζ⁻¹; ζ) = M_{m−1}(1)⋯M₁(1)M_m(1) = M_m(1)⁻¹·N(1; ζ)·M_m(1).

With M_m(1) = (1 ζ⁻¹; 1 0) and M_m(1)⁻¹ = (0 1; ζ −ζ), direct multiplication gives

    M_m(1)⁻¹·diag(φ, −1/φ)·M_m(1) = (0 −1/φ; ζφ ζ/φ)·(1 ζ⁻¹; 1 0) = (−1/φ 0; ζ(φ + 1/φ) φ) = (−1/φ 0; ζ√5 φ).

(b) By Lemma P309 (d) of v234, S_m(x) + T_{m−1}(x) = 1 and S_m(x)T_{m−1}(x) − S_{m−1}(x)T_m(x) = −x^m identically in x (at q = ζ). Differentiating the determinant identity and multiplying by x gives

    xS_m′(x)·T_{m−1}(x) + S_m(x)·xT_{m−1}′(x) − xS_{m−1}′(x)·T_m(x) − S_{m−1}(x)·xT_m′(x) = −m·x^m.

Evaluate at x = ζ⁻¹, where x^m = 1, T_m(ζ⁻¹) = 0, S_m(ζ⁻¹) = −1/φ, T_{m−1}(ζ⁻¹) = φ, S_{m−1}(ζ⁻¹) = ζ√5 (by (a)), and T_{m−1}′ = −S_m′:

    (φ + 1/φ)·ζ⁻¹S_m′(ζ⁻¹) − ζ√5·ζ⁻¹T_m′(ζ⁻¹) = −m.

Since φ + 1/φ = √5, dividing by √5 gives ζ⁻¹S_m′(ζ⁻¹) + m/√5 = T_m′(ζ⁻¹). By Lemma P309 (a) of v234, T_m(x) = xS_{m−1}(xζ), so T_m′(ζ⁻¹) = S_{m−1}(1) + S_{m−1}′(1) = S_{m−1}′(1) (as S_{m−1}(1) = 0).

For the sum formula, let P_k = M_k(1)⋯M₁(1) = (S_k T_k; S_{k−1} T_{k−1}) at x = 1, q = ζ, so det P_k = (−1)^k ζ^{k(k−1)/2} (Lemma P309 (b) of v234) and P_m = diag(φ, −1/φ). Differentiating N(x) = M_m(x)⋯M₁(x) at x = 1:

    N′(1) = Σ_{k=1}^{m} P_m P_k⁻¹ · (0 ζ^{k−1}; 0 0) · P_{k−1}.

Since (P_m P_k⁻¹)_{2,1} = (−1/φ)·(−S_{k−1})/det P_k and ((0 ζ^{k−1}; 0 0)P_{k−1})_{1,1} = ζ^{k−1}S_{k−2} (with S_{−1} = 0), the (2, 1)-entry is

    S_{m−1}′(1) = (1/φ) Σ_{k=2}^{m} (−1)^k ζ^{−k(k−1)/2 + (k−1)} S_{k−1} S_{k−2} = (1/φ) Σ_{j=0}^{m−2} (−1)^j ζ^{−j(j+1)/2} S_j S_{j+1}

after setting j = k − 2.

(c) By Theorem 245 (d) of v234, for z near ζ (with x = 1/z, w = w(z), y = y(z)):

    A(h/m; z)·Ã(h/m; z) = m·(w(z) + S_m(1/z; ζ)) / ((1 + w(z))·z·y(z)·(1 + y(z))),

where Ã(h/m; z) is formed with ζ⁻¹ in place of ζ and the same z, w, y. At z = ζ, A(h/m; ζ) = 0 (Corollary 99 (c) of v234) and w + S_m(ζ⁻¹; ζ) = 1/φ − 1/φ = 0 (by (a)). Differentiating w² + w = z^{−m} gives (1 + 2w)·z(dw/dz) = −mz^{−m} = −mw(1 + w), so z(dw/dz) = −mw/β = −m/√5 (at z = ζ, where β = √5·w). Applying z(d/dz) to both sides of Theorem 245 (d) at z = ζ (using z(d/dz)S_m(1/z) = −xS_m′(x)) gives

    (z·dA/dz)|_{z=ζ} · Ã(h/m; ζ) = (m / ((1 + w)·ζ·y·(1 + y))) · (−m/√5 − ζ⁻¹S_m′(ζ⁻¹; ζ)) = −(m / ((1 + w)·ζ·y·(1 + y))) · S_{m−1}′(1; ζ)

by (b). Next, evaluate Ã(h/m; ζ): at z = 1, w = 1/φ, y = φ^{−1/m}, let W̃_j = Σ_r c̃_r ζ^{−jr} be the cyclic vector of Lemma P308 (b) of v234 for ζ⁻¹; then Ã(h/m; ζ) = W̃_{−1} (since ζ^r = (ζ⁻¹)^{−r}) and Ã(h/m; 1) = W̃₀ = conj A(h/m; 1) (as y is real). Lemma P308 (b) for ζ⁻¹ at j = −1 reads W̃_{−1} = yW̃₀ + y²ζ⁻¹W̃₁, and W̃₁ = A(−h/m; ζ⁻¹) = 0 by Corollary 99 (c) of v234 (since −h ≡ ∓1 mod 5). Hence Ã(h/m; ζ) = y·conj A(h/m; 1), which is nonzero by Corollary 99 (a) of v234: |A(h/m; 1)|² = m√5·w/(y(1 + y)). Solving for (z·dA/dz)|_{z=ζ} gives the first identity. For the modulus, insert |𝔤(y)| = (y(1 + y)/2)^{1/2} (Corollary 99 (b) of v234), 1 + w = 1/w, β = √5·w, and |A(h/m; 1)| = (m√5·w/(y(1 + y)))^{1/2}:

    |(2πm²/β)^{1/2}·(𝔤(y)/m²)·(z·dA/dz)|_{z=ζ}|
      = (2π/(m²√5·w))^{1/2} · (y(1 + y)/2)^{1/2} · (m·w / (y²(1 + y))) · (y(1 + y)/(m√5·w))^{1/2} · |S_{m−1}′(1; ζ)|
      = (π/(5m))^{1/2} · y⁻¹ · |S_{m−1}′(1; ζ)| = (π/(5m))^{1/2} · φ^{1/m} · |S_{m−1}′(1; ζ)|.

(d) For m = 5, by Lemma P309 (a) of v234, S₄(x; ζ) = 1 + xζ[3; 1]_ζ + x²ζ⁴[2; 2]_ζ = 1 + xζ(1 + ζ + ζ²) + x²ζ⁴ = 1 − x(1 + ζ⁴) + x²ζ⁴ (using 1 + ζ + ζ² + ζ³ + ζ⁴ = 0). Hence S₄′(1; ζ) = −(1 + ζ⁴) + 2ζ⁴ = ζ⁴ − 1 = ζ⁻¹ − 1, of modulus 2sin(π/5). ∎

---

## 2. Exact radial asymptotic of F(ζ; ζe^{−t})

**Theorem 249 (proved, given Lemmas P300–P302 of v231, Theorem 244 of v233, Corollary 99 of v234, and Lemma P316).** Let m ≥ 5 be odd with 5 | m, gcd(h, m) = 1, h ≡ ±1 (mod 5), ζ = e(h/m), y = φ^{−1/m}. As t → 0⁺:

    F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2}·e^{π²/(60m²t)}·(𝔤(y)/m²)·(z·dA/dz)|_{z=ζ} + O(t·e^{π²/(60m²t)}),
    |F(ζ; ζe^{−t})| = (πt/(5m))^{1/2}·φ^{1/m}·|S_{m−1}′(1; ζ)|·e^{π²/(60m²t)} + O(t·e^{π²/(60m²t)}).

Consequently, F(ζ; ζe^{−t}) grows like C(h/m)·t^{1/2}e^{π²/(60m²t)} if and only if S_{m−1}′(1; ζ) ≠ 0 (equivalently x = 1 is a simple root of S_{m−1}(x; ζ), or x = ζ⁻¹ is a simple root of T_m(x; ζ)). In particular, for m = 5 (h = 1, 4), F(ζ; ζe^{−t}) is not bounded, with leading constant (π/25)^{1/2}φ^{1/5}·2sin(π/5) = 0.4588292975….

*Proof.* Compare F(ζ; q) with y⁻¹q⁻¹ψ₀(q) = y⁻¹F(q; q):

    D(t) := F(ζ; q) − y⁻¹q⁻¹ψ₀(q) = Σ_{n≥0} ζⁿ·(1 − y⁻¹e^{−nt})·q^{n(n+1)/2}(−q; q)_n.

By Theorem 244 of v233 (5 | m, h ≡ ±1 mod 5), ψ₀(q) = O(1), so F(ζ; q) = D(t) + O(1).

The terms n < m contribute O(1). For n = jm + r (j ≥ 1, 0 ≤ r < m), let f_r(x) be the analytic block function of Lemma P300 of v231 at z = ζ (so α = 0, T = m²t, X = Tx, Y = e^{−X/m}), and set

    g_r(x) := (1 − y⁻¹e^{−(mx+r)t})·f_r(x) = (1 − e^{−(X−X\*)/m}·e^{−rt})·f_r(x),        g(x) := Σ_{r=0}^{m−1} g_r(x).

On Re x ≥ 0, |Im x| ≤ 2π/(3T), the factor 1 − y⁻¹e^{−(mx+r)t} is analytic and bounded in modulus by 1 + y⁻¹ = 1 + φ^{1/m}. Thus |g(x)| ≤ C|f(x)| satisfies all hypotheses of Lemma P301 of v231 (with α = 0, η₀ = 0, η₊ = η₋ = y₀/T):

    D(t) = O(1) + ∫_{1/2}^{∞} g(x) dx + I₊ + I₋.

By the identical bounds of v231 §4 (at α = 0), I₊ = O(1), I₋ = O(1), and outside |s − X\*| ≤ δ (with s = Tx, X\* = log φ, and 0 < δ ≤ X\*/2 chosen small enough below) the integral of g is e^{π²/(60T)}·O(e^{−c/T}).

Now put v = s − X\* on |v| ≤ δ. By Lemma P300 (b) of v231, f_r(x) = e^{V₀(X\*+v)/T}(𝔞_r(X\* + v) + ε_r(X\* + v, t)) with |ε_r| ≤ Ct. Write A₀(X) := Σ_{r=0}^{m−1} 𝔞_r(X) = 𝔤(Y)·A(h/m; ζ, Y) and B₁ := Σ_{r=0}^{m−1} r·𝔞_r(X\*). By Corollary 99 (c) of v234, A₀(X\*) = 𝔤(y)·A(h/m; ζ) = 0. Expanding 1 − e^{−v/m}e^{−rt} = (1 − e^{−v/m}) + rt·e^{−v/m} + O(t²) and A₀(X\* + v) = A₀′(X\*)v + O(v²) uniformly on |v| ≤ δ gives

    g(x) = e^{V₀(X\*+v)/T} · [ (1/m)·A₀′(X\*)·v² + t·B₁ + O(|v|³ + t|v| + t²) ].

(Here the error ε_r of Lemma P300 (b) is multiplied by 1 − e^{−v/m} = O(|v|), giving O(t|v|), so no derivative or higher-order expansion of ε_r is needed.) By Lemma P302 (a), (c) of v231, V₀(X\* + v) = π²/60 − (β/2)v² + R₃(v) with |R₃(v)| ≤ C₃|v|³ and V₀(X\* + v) ≤ π²/60 − (2/5)v². Shrink δ so that C₃δ ≤ β/4 (hence −(β/2)v² + C₃|v|³ ≤ −(β/4)v² on |v| ≤ δ). Integrating (1/T)∫_{|v|≤δ} g(x) dv:

- *Remainder terms:* (1/T)∫_{|v|≤δ} e^{−2v²/(5T)}(|v|³ + t|v| + t²) dv = O(T + t + t²T^{−1/2}) = O(t).
- *Cubic phase perturbation:* using |e^{R₃(v)/T} − 1| ≤ (C₃|v|³/T)e^{C₃|v|³/T} and −(β/2)v² + C₃|v|³ ≤ −(β/4)v²,
  (1/T)∫_{|v|≤δ} e^{−βv²/(2T)}|e^{R₃(v)/T} − 1|(|v|² + t) dv ≤ (C/T²)∫_ℝ e^{−βv²/(4T)}(|v|⁵ + t|v|³) dv = O(T) = O(t).
- *Gaussian main terms:* (1/T)∫_{|v|≤δ} e^{−βv²/(2T)}((1/m)A₀′(X\*)v² + tB₁) dv = (2πT/β)^{1/2}·((1/(mβ))A₀′(X\*) + (1/m²)B₁) + O(e^{−c/T}).

Thus D(t) = (2πT/β)^{1/2}·e^{π²/(60T)}·((1/(mβ))A₀′(X\*) + (1/m²)B₁) + O(t·e^{π²/(60T)}).

Finally, identify the constant with (z·dA/dz)|_{z=ζ}. Write A(z, Y) := Σ_{r=0}^{m−1} ζ^{r(r+1)/2}(zY)^r Π_{ρ=1}^{r}(1 + ζ^ρ Y), so A₀(X) = 𝔤(Y)·A(ζ, Y) with Y = e^{−X/m} and A(ζ, y) = 0. Hence

    A₀′(X\*) = −(y/m)·𝔤(y)·∂_Y A(ζ, y),        B₁ = Σ_{r=0}^{m−1} r·𝔞_r(X\*) = 𝔤(y)·(z·∂_z A)(ζ, y).

From w² + w = z^{−m} and y = w^{1/m}, logarithmic differentiation gives (z/y)(dy/dz) = −(1 + w)/(1 + 2w) = −1/β. By the chain rule,

    (1/(mβ))·A₀′(X\*) + (1/m²)·B₁ = (𝔤(y)/m²)·(z·∂_z A − (1/β)·y·∂_Y A)(ζ, y) = (𝔤(y)/m²)·(z·dA/dz)|_{z=ζ}.

Substituting this and Lemma P316 (c)–(d) completes the proof. ∎

---

## 3. Numerics and mirror case

**Observation M99 (numerical).**

(a) S_{m−1}′(1; ζ) ≠ 0 at all 136 fractions with odd 5 | m ≤ 85, gcd(h, m) = 1, h ≡ ±1 (mod 5); the smallest modulus is 2sin(π/5) = 1.175570505 at h/m = 1/5, 4/5. In 𝔽₅[z]/(Φ_m(z)), the exact 𝔭₅-adic valuation of S_{m−1}′(1; ζ) is 1 for m = 5, 15, 35, 45, 55 (5 ‖ m) and 9 for m = 25, 75 (25 ‖ m).

(b) Symmetrically, at 5 | m, h ≡ ±2 (mod 5) — where fixed z = 1 gives ψ₁(ζe^{−t}) = O(1) — the moving-z perturbation F(e^{−t}; ζe^{−t}) grows like C′(h/m)·t^{1/2}e^{π²/(60m²t)} (measured |F|/(t^{1/2}e^{π²/(60m²t)}) ≈ 0.612, 1.064, 0.918 at h/m = 2/5, 2/15, 7/15 for m²t = 0.008).

`psi_star/v237/fixed_z_growth.py` (6.7 seconds; `mpmath` at 50 digits, `sympy`). Output in `psi_star/v237/run_log.txt`. All 5 checks passed:

| check | statement tested | result |
|---|---|---|
| 1 | Lemma P316 (a)–(c) across all 28 fractions with odd 5 \| m ≤ 35, h ≡ ±1 (mod 5) | all 6 identities hold to ≤ 1.3·10⁻⁴⁵ |
| 2 | Lemma P316 (d): m = 5 exact value S₄′(1; ζ) = ζ⁻¹ − 1 | holds to 10⁻⁴⁸; constant 0.458829297521 |
| 3 | Theorem 249 complex asymptotic at 6 cusps (1/5, 4/5, 1/15, 4/15, 1/25, 6/25), m²t = 0.016 and 0.008 | relative errors 0.00087–0.00114 at m²t = 0.008, halving cleanly (ratio ≥ 1.83) |
| 4a, 4b | Observation M99 (a): S_{m−1}′(1; ζ) ≠ 0 (136 fractions, odd 5 \| m ≤ 85) and exact 𝔭₅-valuations in 𝔽₅[z]/(Φ_m) | min \|.\| = 1.17557 at 1/5; valuations {5: 1, 15: 1, 25: 9, 35: 1, 45: 1, 55: 1, 75: 9} |
| 5 | Observation M99 (b): mirror F(e^{−t}; ζe^{−t}) at h/m = 2/5, 2/15, 7/15 | stable ratios at m²t = 0.016, 0.008 (within 0.7%) |

---

## 4. Remarks & Open

1. **Why fixed z = ζ grows while moving z = q is bounded (and vice versa).** For the one-parameter family G_u(t) = F(ζe^{−ut}; ζe^{−t}) at 5 | m, h ≡ ±1 (mod 5), the same difference trick shows that the coefficient of t^{1/2}e^{π²/(60m²t)} is proportional to (1 − u)·y^u·(z·dA/dz)|_{z=ζ}: the modular cancellation of Theorem 244 occurs at u = 1 (z = q, i.e. ψ₀), leaving a nonzero t^{1/2} term at every u ≠ 1 (in particular u = 0, fixed z = ζ). At 5 | m, h ≡ ±2 (mod 5) the roles of u = 0 and u = 1 reverse: modular cancellation occurs at u = 0 (fixed z = 1, i.e. ψ₁), leaving a nonzero t^{1/2} term at u = 1 (F(e^{−t}; ζe^{−t})).
2. **Relative error O(t) vs O(t^{1/2}).** Theorem 249 proves relative error O(t^{1/2}) without expanding ε_r of Lemma P300 (b); Check 3 shows the actual relative error shrinks like O(t) (because odd powers of v integrate to 0 against the even Gaussian).
3. **Open:**
   - Prove S_{m−1}′(1; ζ) ≠ 0 for all odd 5 | m (the observed 𝔭₅-adic valuation 2·5^{k−1} − 1 for 5^k ‖ m in Check 4b suggests a direct mod-5 proof via transfer-matrix blocks).
   - Independent second-instance check of Lemma P316, Theorem 249, and Observation M99.

## Scripts

`psi_star/v237/`: `fixed_z_growth.py` (6.7 seconds; `mpmath`, `sympy`) with `run_log.txt` (5 checks, all passed) and `README.md`.
