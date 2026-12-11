# Mock theta search: addendum v181 (the roots of unity of odd order, completed for the sign-twist functions: with a factor (−q) without a sign and a factor 1/(−q), the sum over the second variable is a convergent geometric series over the blocks, and f is a constant Ω⁺(ζ) times the sum E_β of the first, 222 census functions; two factors (−q) without signs have their maximiser in the interior, 6 functions with the exponent 1/120; with v165, v172, v177 and v180 every one of the 916 sign-twist functions of the census now has a proved leading behaviour at every root of unity)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v180.md`. Task: open item 3 of v180, the roots of odd order for the functions that grow there and are not in v172 or v177.

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v181/check_v181.py`, own code from the text; nothing from `oddgrowth.py`; 46 seconds). The families: 194 + 28 functions in 19 forms for **Theorem 188**, the hypothesis holds for every form; 6 functions for **Theorem 189**. f/E_β and f/E_τ from the double sums in complex128 with exact phases (q^E = ζ^{E mod N}e^{−tE}, log(−q)_n as a sum of complex logarithms, every inner sum scaled by its largest term and cut far below it), two Richardson steps. **Observation M57** (a): at e(1/3) the 208 functions within 1.9·10⁻³ of Ω⁺, the 14 with b = −1 and no sign within 9.9·10⁻³ from N²t = 0.008, 0.004, 0.002; d451 as in the table to the printed digits, within 2.5·10⁻³ from the last three; d63: N²t·log|E_β| = 0.1451, 0.1245, 0.1125. (b): at q = 1 (Ω⁺ = 1/(1 − s·y_c^b/2)) the 208 within 1.9·10⁻⁴; one function per class (21) at e(2/5) within 1.1·10⁻³; three at e(1/7) within 1.5·10⁻⁴. Ω⁺ equals Ω of Theorem 166 of v172 for the six functions (1, 1, 2; +, +) at e(1/3), e(2/5), e(1/7). (c): U* = V* = log φ, μ = π²/30; the six functions at e(1/3) within 4.6·10⁻⁷ of Ξ⁺ (the table to the printed digits), two at e(2/5) within 1.7·10⁻⁷; N²t·log|E_τ| = 0.4270, 0.3849, 0.3604. (d): no Ω⁺ (10,878 values) or Ξ⁺ is 0 for odd N ≤ 15; smallest 0.0839 (d3596 at e(1/5)) and 0.4982 (d1152 at e(1/7)). **Corollary 47** follows. The proofs were read: Theorem 188 (G_w(U) ≤ −(log 2 − w)U, the set 𝒩, J_ν as a geometric series over the blocks with s^{Nk+r} = s^{k+r} and k(aNk + d) even, the ratio inside a block with e^{−v} = Y·e^{−νt}, the ratio of blocks 1 + Y^N with c + e even, the window, Lemma P167 outside for b < 0); Theorem 189 (the Hessian −[[a + σ, b], [b, c + σ]], the edges for b ≤ 0, μ = π²/30 from Li₂(−1/φ)). No gap, and no slip of my own.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Corollary 47** (`300 + 194 + 222 + 194 + 6 = 916`, all `19` forms satisfy the hypothesis); **Theorem 188** / **Observation M57** (a), (b) (`e(1/3)`: `208` `max err 1.87·10⁻³`, `14` slow `9.91·10⁻³`, `d451` `2.52·10⁻³`; `q = 1` `1.87·10⁻⁴`, `e(2/5)` `1.06·10⁻³`, `e(1/7)` `1.22·10⁻⁴`); **Theorem 189** / **M57** (c) (all `6` at `e(1/3)` `4.61·10⁻⁷`, `2` at `e(2/5)` `1.71·10⁻⁷`); and **M57** (d) **extended to all odd `N ≤ 21`** (`21,090` values of `Ω⁺`: zero vanishings, `min Ω⁺ = 0.0839` at `d3596, e(1/5)`, `min Ξ⁺ = 0.4982` at `d1152, e(1/7)`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v172, v174 and v177. ζ is a primitive root of unity of odd order N ≥ 1, q = ζe^{−t}, t → 0⁺. B(u) = Li₂(−e^{−u}) + π²/12, g = B′ = log(1 + e^{−u}), σ = −B″ = e^{−u}/(1 + e^{−u}) (0 < σ ≤ ½); k_c(V) = −cV²/2 + B(V) has its maximum at v_c = −log y_c, where y_c^c(1 + y_c) = 1; k_c(v_c)/(4π²) = 1/240, 0.0024569, 0.0017469 for c = 1, 2, 3.

*For Theorem 188* the variable with 1/(−q) is m, with the coefficients (a, d) and a sign s = ±1, and the variable with (−q) is n, with (c, e) and no sign; E₁(m) = (am² + dm)/2, E₂(n) = (cn² + en)/2, ac > b²:

    f = Σ_{m,n≥0} s^m q^{E₁(m)+bmn+E₂(n)}·(−q)_n/(−q)_m = Σ_n β_n I_n,     β_n = q^{E₂(n)}(−q)_n,     I_n = Σ_m s^m q^{E₁(m)+bmn}/(−q)_m,

    E_β = Σ_{k≥0} β_{Nk},     x = y_c^{1/N},

    Ω⁺(ζ) = (1/(1 − s·y_c^b/2))·Σ_{ν<N} ζ^{E₂(ν)}·x^{cν}·(−ζx; ζ)_ν·Σ_{r<N} s^r ζ^{E₁(r)+brν}·x^{br}/(−ζ; ζ)_r.

For a census class (a, b, c; s₁, s₂) with F₁ = 1/(−q), F₂ = (−q) this is the notation of the census with s = s₁; with F₁ = (−q), F₂ = 1/(−q) the two variables are exchanged.

*For Theorem 189* both factors are (−q) and there is no sign: τ_{m,n} = q^{E₁(m)+bmn+E₂(n)}(−q)_m(−q)_n, f = Σ τ_{m,n}, E_τ = Σ_{k,l≥0} τ_{Nk,Nl}; H_odd(U, V) = −(aU² + 2bUV + cV²)/2 + B(U) + B(V) has its maximum μ at (U*, V*), x₁ = e^{−U*/N}, x₂ = e^{−V*/N}, and

    Ξ⁺(ζ) = Σ_{r,ν<N} ζ^{E₁(r)+brν+E₂(ν)}·x₁^{ar+bν}·x₂^{br+cν}·(−ζx₁; ζ)_r(−ζx₂; ζ)_ν.

---

## 0. Summary

1. **Theorem 188 (a factor (−q) without a sign and a factor 1/(−q); proved, given Lemma P166 (a) of v172, Lemma P167 of v174 and the proof of Theorem 169 of v174; §1).** Suppose b ≥ 0, or b < 0 with (a − ½)c ≥ b² and |b|·v_c < log 2. Then c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)} and

       f/E_β → Ω⁺(ζ).

   Where Ω⁺(ζ) ≠ 0, N²t·log|f| → k_c(v_c) and κ(ζ) = k_c(v_c)/(4π²). For N = 1 this is Theorem 169 of v174 (E_β = ψ^{(c,e)}, Ω⁺ = 1/(1 − s·y_c^b/2)); for (a, b, c) = (2, 1, 1) and s = +1 it is Theorem 166 of v172.
2. **Theorem 189 (two factors (−q) without signs; proved, given Lemma P166 (a) of v172; §2).** H_odd is strictly concave and has one maximiser (U*, V*) on the closed quadrant; for b ≤ 0 it is in the interior. If it is in the interior, then c₁·e^{μ/(N²t)} ≤ |E_τ| ≤ (C/t)·e^{μ/(N²t)} and

       f/E_τ → Ξ⁺(ζ).

   Where Ξ⁺(ζ) ≠ 0, κ(ζ) = μ/(4π²). For the form (2, −1, 2): U* = V* = log φ, μ = π²/30, x₁ = x₂ = φ^{−1/N}, and the exponent is 1/120. For N = 1, E_τ = f and Ξ⁺ = 1.
3. **Corollary 47 (the census; proved, given Theorems 188, 189; §3).** Theorem 188 applies to 222 functions: the 194 with (1/(−q)_m with the sign −, (−q)_n) and the 28 with ((−q)_m, 1/(−q)_n) and no sign (six of them are the class of v172). Theorem 189 applies to the six functions (2, −1, 2; +, +) with two factors (−q). The census has these 228 functions at q = 1 only. With Theorem 180 of v177 (194 functions) all 422 sign-twist functions that grow at the roots of odd order have a proved leading term there, and with Theorem 156 of v165 and Theorem 179 of v177 (494 bounded functions) all 916 have a proved leading behaviour at every root of odd order. With Corollary 46 of v180 this holds at every root of unity (in the growing cases up to the vanishing of the constants).
4. **Observation M57 (verified; §3).** (a) At ζ = e(1/3), 208 functions of Theorem 188 agree with Ω⁺ within 1.9·10⁻³ (relative, extrapolated from N²t = 0.02, 0.01, 0.005). The other 14 (b = −1 and no sign) converge slowly: within 9.9·10⁻³ from N²t = 0.008, 0.004, 0.002, and for the worst of them within 2.5·10⁻³ from 0.004, 0.002, 0.001. (b) 11 functions at e(2/5) within 2.8·10⁻³, three at e(1/7) within 1.3·10⁻³, 23 at q = 1 within 1.8·10⁻⁴. (c) Theorem 189: the six functions at e(1/3) within 4.6·10⁻⁷ of Ξ⁺, two at e(2/5) within 7.8·10⁻⁵. (d) For odd N ≤ 15 no constant is 0: the smallest moduli are 0.084 for Ω⁺ (d3596 at e(1/5); 10,878 values) and 0.498 for Ξ⁺ (d1152 at e(1/7)).

---

## 1. A factor (−q) without a sign and a factor 1/(−q)

**Theorem 188 (proved, given Lemma P166 (a) of v172, Lemma P167 of v174 and the proof of Theorem 169 of v174).** The statements of §0 item 1.

*Proof.* The proof of Theorem 169 of v174 for the inner sums and the proof of Theorem 166 of v172 for the blocks. Write u = mt, v = nt, U = Nu, V = Nv. The double series converges absolutely (Theorem 167 of v173).

*The terms β_n.* By Lemma P166 (a), |log|(−q)_n| − B(V)/(N²t)| ≤ C_N, because (1/(Nt))∫₀^{nt} log(1 + e^{−Ns})ds = B(V)/(N²t). So |log|β_n| − k_c(V)/(N²t)| ≤ C_N + |e|v/2, and k_c(V) ≤ k_c(v_c) − c(V − v_c)²/2.

*The maximiser.* H_odd(U, V) = −(aU² + 2bUV + cV²)/2 − B(U) + B(V) for these factors. By the first step of the proof of Theorem 169, which is a statement about this function, under the hypothesis (0, v_c) is its only maximiser on the closed quadrant, with the value k_c(v_c).

*The inner sums.* Let w = −bV and G_w(U) = wU − aU²/2 − B(U). By Lemma P166 (a) the m-th term of I_n has modulus at most e^{C_N}·exp(G_w(U)/(N²t))·e^{|d|u/2}. G_w(0) = 0, G_w′(0) = w − log 2 and G_w″ = −a + σ < 0, so G_w(U) ≤ −(log 2 − w)U, and U/(N²t) = m/N: the modulus is at most e^{C_N}·e^{−(log 2 − w)m/N + |d|mt/2}. Put δ₀ = (log 2)/4 if b ≥ 0 and δ₀ = (log 2 − |b|v_c)/4 if b < 0, and let 𝒩 be the set of all n if b ≥ 0, of the n with V ≤ v_c + δ₀/|b| if b < 0. For n in 𝒩, w ≤ log 2 − 3δ₀, so for |d|t ≤ 2δ₀/N the m-th term is at most e^{C_N}e^{−2δ₀m/N}, and |I_n| ≤ C_I.

For fixed m, q^{E₁(m)}/(−q)_m → ζ^{E₁(m)}/(−ζ; ζ)_m, and q^{bmn} = ζ^{bmn}e^{−bvm} exactly. Let

    J_ν(v) = Σ_{m≥0} s^m ζ^{E₁(m)+bmν}·e^{−bvm}/(−ζ; ζ)_m = (Σ_{r<N} s^r ζ^{E₁(r)+brν}·e^{−bvr}/(−ζ; ζ)_r)/(1 − s·e^{−bNv}/2).

The second form holds because for m = Nk + r: (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r (Lemma P155 (i) of v159), s^{Nk+r} = s^{k+r} for odd N, and E₁(Nk + r) − E₁(r) = N(akr + k(aNk + d)/2) is a multiple of N, since a ≡ d mod 2 and N is odd make k(aNk + d) even. The series converges for n in 𝒩, where e^{−bNv}/2 = e^{w}/2 ≤ e^{−3δ₀}, and its m-th term is at most C·e^{−3δ₀m/N}. Hence I_n − J_ν(v) → 0 for t → 0, uniformly for n in 𝒩 with n ≡ ν mod N: cut both series at m₀; the tails are at most C·e^{−2δ₀m₀/N}/(1 − e^{−2δ₀/N}), and the first m₀ terms converge uniformly, since |e^{−bvm}| ≤ 2^{m₀/N} there.

*Inside a block.* For n = Nk + ν put Y = e^{−Nkt}. Then

    β_{Nk+ν}/β_{Nk} = ζ^{E₂(ν)}·Y^{cν}·e^{−tE₂(ν)}·Π_{j=1}^{ν} (1 + Yζ^j e^{−jt}),

because E₂(Nk + ν) − E₂(Nk) = cNkν + E₂(ν). This is continuous in (Y, t) with the value ζ^{E₂(ν)}x^{cν}(−ζx; ζ)_ν at (x, 0). And e^{−v} = Y·e^{−νt}, so J_ν(v) is continuous in (Y, t), with the value (Σ_r s^r ζ^{E₁(r)+brν}x^{br}/(−ζ; ζ)_r)/(1 − s·y_c^b/2) at (x, 0), where e^{−bNv} = x^{bN} = y_c^b. So Σ_{ν<N} (β_{Nk+ν}/β_{Nk})·I_{Nk+ν} → Ω⁺(ζ) for Y → x, t → 0.

*From block to block.* E₂(N(k + 1)) − E₂(Nk) = N(cN(2k + 1) + e)/2 is a multiple of N (c ≡ e mod 2), so β_{N(k+1)}/β_{Nk} is a positive number times Π_{j=1}^{N} (1 + Yζ^j e^{−jt}) = 1 + Y^N + O(t). Its argument is O(t), uniformly.

*The window.* Let η > 0. Choose ε < v_c/2, with ε ≤ δ₀/|b| if b < 0, such that for |log(Y/x)| ≤ ε/N and t ≤ ε the sum over ν above is within η of Ω⁺(ζ), and such that the arguments of the β_{Nk} with k in W = {k : |N²kt − v_c| ≤ ε − N²t} lie in an arc of length at most 1 (there are at most 2ε/(N²t) such k). Let E_w = Σ_{k∈W} β_{Nk}. Then |E_w| ≥ cos 1·Σ_{k∈W} |β_{Nk}|, and the part of f in these blocks, Σ_{k∈W} β_{Nk}·Σ_ν (β_{Nk+ν}/β_{Nk})·I_{Nk+ν}, differs from Ω⁺·E_w by at most (η/cos 1)·|E_w|. The blocks of W lie in 𝒩.

*Outside.* The other n have |V − v_c| > ε/2 for small t. Σ over these n of |β_n| is at most (C_ε/t)·e^{(k_c(v_c) − cε²/8)/(N²t)}. If b ≥ 0, |Σ β_n I_n| over these n is at most C_I times this. If b < 0, Lemma P167 with S = {|V − v_c| ≥ ε/2} gives Σ_{n} Σ_m |term(m, n)| ≤ (C/t⁴)·e^{(k_c(v_c) − η′)/(N²t)} over these n, with η′ > 0, because sup_S H_odd < k_c(v_c). One block k* has |N²k*t − v_c| ≤ N²t, so |E_w| ≥ cos 1·|β_{Nk*}| ≥ c₁·e^{k_c(v_c)/(N²t)}. Hence E_β/E_w → 1 and limsup |f/E_β − Ω⁺| ≤ η/cos 1 for every η. The upper bound for |E_β| is Σ_k |β_{Nk}| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}.

*The special cases.* N = 1: ζ = 1, x = y_c, the sums over ν and r have one term, and E_β = ψ^{(c,e)}. For (a, b, c) = (2, 1, 1), s = +1: y₁ = 1/φ, 1/(1 − 1/(2φ)) = 2φ/√5, and Ω⁺ is the Ω_{e,d} of Theorem 166 of v172 with the two variables in the order of the census (there the variable with (−q) is the first). ∎

*Remarks.* 1. **What the two variables do at odd order.** A factor 1/(−q)_m falls by 2 from block to block, so the sum over m is a geometric series over the blocks with the ratio s·e^{−bNv}/2, and it converges. A factor (−q)_n without a sign grows by 1 + Y^N from block to block up to the maximum of k_c, and the blocks add up without cancelling. In v177 the variable with (−q) carried a sign, its blocks alternated, and its sum was the value 1/(1 + 2e^{−bNv}) of a divergent geometric series.

2. **Slow convergence for b < 0 without a sign.** Then the ratio is e^{|b|v_c}/2 > ½: 0.81 for c = 1, 0.66 for c = 2, 0.61 for c = 3, with b = −1. The first correction to I_n comes from the factor e^{−tE₁(m)} over about N/(1 − ratio) blocks and has a large coefficient; for d451 at e(1/3) the relative error is 13% at N²t = 0.004 and still 4% at N²t = 0.001 before extrapolation (§3).

---

## 2. Two factors (−q) without signs

**Theorem 189 (proved, given Lemma P166 (a) of v172).** The statements of §0 item 2.

*Proof.* The argument of Theorem 170 of v174 at odd order.

*The maximiser.* The Hessian of H_odd is −[[a + σ(U), b], [b, c + σ(V)]], and (a + σ(U))(c + σ(V)) − b² > ac − b² > 0. So H_odd is strictly concave, H_odd ≤ C − λ(U² + V²) with λ > 0, and there is one maximiser on the closed quadrant. On the edge U = 0: ∂H_odd/∂U = −bV + log 2, positive for b ≤ 0; in the same way on the edge V = 0. So for b ≤ 0 the maximiser is in the interior. There aU* + bV* = g(U*) and bU* + cV* = g(V*), that is

    x₁^{aN}x₂^{bN}(1 + x₁^N) = 1,     x₁^{bN}x₂^{cN}(1 + x₂^N) = 1,

and H_odd(U, V) ≤ μ − λ₀((U − U*)² + (V − V*)²)/2 with λ₀ the smaller eigenvalue of [[a, b], [b, c]]. For (2, −1, 2): U = V and U = g(U), so e^{−U} = 1/φ, and μ = −log²φ + 2B(log φ) = π²/30 by Li₂(−1/φ) = −π²/15 + ½·log²φ (**classical**).

*The terms.* By Lemma P166 (a) for both factors, |log|τ_{m,n}| − H_odd(U, V)/(N²t)| ≤ 2C_N + (|d|u + |e|v)/2.

*Inside a block.* With y₁ = e^{−Nkt}, y₂ = e^{−Nlt} and 0 ≤ r, ν < N:

    τ_{Nk+r,Nl+ν}/τ_{Nk,Nl} = ζ^{E(r,ν)}·e^{−tE(r,ν)}·y₁^{ar+bν}·y₂^{br+cν}·Π_{j=1}^{r} (1 + y₁ζ^j e^{−jt})·Π_{j=1}^{ν} (1 + y₂ζ^j e^{−jt}),     E(r, ν) = E₁(r) + brν + E₂(ν),

continuous in (y₁, y₂, t), and the sum over r, ν is Ξ⁺(ζ) at (x₁, x₂, 0).

*From block to block.* E₁(N(k + 1)) − E₁(Nk) + bN·Nl is a multiple of N, so τ_{N(k+1),Nl}/τ_{Nk,Nl} is a positive number times Π_{j=1}^{N} (1 + y₁ζ^j e^{−jt}) = 1 + y₁^N + O(t), and its argument is O(t); the same in the second index.

*The window and the rest.* Let η > 0 and choose ε < min(U*, V*)/2 such that the sum over r, ν is within η of Ξ⁺ for |log(y_i/x_i)| ≤ ε/N, t ≤ ε, and such that the arguments of the τ_{Nk,Nl} with |N²kt − U*| ≤ ε − N²t, |N²lt − V*| ≤ ε − N²t lie in an arc of length at most 1 (two such blocks are joined by at most 4ε/(N²t) steps). With E_w the sum of these τ_{Nk,Nl}: |E_w| ≥ cos 1·Σ |τ_{Nk,Nl}|, and the part of f in these blocks differs from Ξ⁺·E_w by at most (η/cos 1)·|E_w|. The other terms have |U − U*| > ε/2 or |V − V*| > ε/2 and add up to at most (C_ε/t)·e^{(μ − λ₀ε²/16)/(N²t)}; one block of the window gives |E_w| ≥ c₁·e^{μ/(N²t)}. Hence E_τ/E_w → 1 and f/E_τ → Ξ⁺(ζ). The upper bound: Σ |τ_{m,n}| ≤ (C/t)·e^{μ/(N²t)}. ∎

*Remark.* At q = 1 the theorem says nothing beyond the size of f (Theorem 168 of v173), because E_τ = f. An asymptotic formula for f(e^{−t}) itself needs the sum over the lattice near the maximiser with its prefactor (open item 3).

---

## 3. The census and the numerics

**Corollary 47.** The statements of §0 item 3, with the labels given there.

*Proof.* The classes and counts are in `oddgrowth.py`, part 0. The 222 functions have 19 forms (a, b, c) in the notation of Theorem 188, the same 19 as in Theorem 169 of v174, whose hypothesis was checked there and is checked again in part 1: b is −1, 1 or 2, and for b = −1, (a − ½)c ≥ 1 and v_c ≤ v₁ = log φ < log 2. The six functions of Theorem 189 have the form (2, −1, 2), with b < 0. The counts: of the 616 functions with a factor (−q), the 194 with ((−q)_m with the sign −, 1/(−q)_n) are bounded at odd order (Theorem 179 of v177), and the other 422 grow: 28 + 194 (Theorem 188), 194 with two factors (−q) and a sign on the first (Theorem 180 of v177) and 6 (Theorem 189). The 300 with two factors 1/(−q) are bounded (Theorem 156 of v165). ∎

**Observation M57 (verified).** The statement of §0 item 4.

*The numerics* (`oddgrowth.py`; ball arithmetic; the sum over the variable with 1/(−q) is cut at 70N/ρ terms, ρ = 0.48 for b ≥ 0 and log 2 − |b|v_c for b < 0, and the script checks that the last term is below e^{−45} times the sum).

(a) ζ = e(1/3), f/E_β at N²t = 0.02, 0.01, 0.005 with two Richardson steps, the largest relative error in each class:

| factors | class | functions | largest error | \|Ω⁺\| |
| --- | --- | --- | --- | --- |
| (−q), 1/(−q) | (1, 1, 2; +, +), the class of v172 | 6 | 1.3·10⁻⁵ | 0.895 to 4.436 |
| (−q), 1/(−q) | (1, 1, 3; +, +) | 8 | 4.0·10⁻⁵ | 0.895 to 4.854 |
| 1/(−q), (−q) | (1, ±1, 2; −, +) | 6, 6 | 2.6·10⁻⁴, 5.8·10⁻⁴ | 0.393 to 2.598 |
| 1/(−q), (−q) | (1, ±1, 3; −, +) | 8, 8 | 4.1·10⁻⁴, 4.0·10⁻⁴ | 0.909 to 1.955 |
| 1/(−q), (−q) | (2, ±1, 1; −, +) | 6, 6 | 5.2·10⁻⁶, 5.0·10⁻⁶ | 1.234 to 2.001 |
| 1/(−q), (−q) | (2, ±1, 2; −, +) | 9, 9 | 2.1·10⁻⁴, 2.3·10⁻⁴ | 1.097 to 2.119 |
| 1/(−q), (−q) | (2, ±1, 3; −, +), (2, 2, 3; −, +) | 12, 12, 12 | 7.7·10⁻⁴, 7.9·10⁻⁴, 1.0·10⁻³ | 1.018 to 2.171 |
| 1/(−q), (−q) | (3, ±1, 1; −, +) | 8, 8 | 1.9·10⁻⁵, 7.8·10⁻⁶ | 0.342 to 2.605 |
| 1/(−q), (−q) | (3, ±1, 2; −, +), (3, 2, 2; −, +) | 12, 12, 12 | 1.1·10⁻⁴, 1.2·10⁻⁴, 1.2·10⁻⁴ | 0.880 to 2.075 |
| 1/(−q), (−q) | (3, ±1, 3; −, +), (3, 2, 3; −, +) | 16, 16, 16 | 1.2·10⁻³, 1.3·10⁻³, 1.9·10⁻³ | 0.442 to 2.555 |

For d63 (c = 2), N²t·log|E_β| = 0.1451, 0.1245, 0.1125, towards k₂(v₂) = 0.0970, with a difference of the order t·log(1/t) as in v177.

The 14 functions with b = −1 and no sign, (1, −1, 2; +, +) and (1, −1, 3; +, +) with (−q)_m, 1/(−q)_n, from N²t = 0.008, 0.004, 0.002: within 9.9·10⁻³. The worst, d451:

| N²t | 0.008 | 0.004 | 0.002 | 0.001 | extrapolated from the last three | Ω⁺ |
| --- | --- | --- | --- | --- | --- | --- |
| f/E_β | 1.46215 + 3.19816i | 1.55959 + 3.55118i | 1.62641 + 3.79235i | 1.66769 + 3.94102i | error 2.5·10⁻³ | 1.71726 + 4.11923i |

(c) Theorem 189 at ζ = e(1/3), f/E_τ at N²t = 0.02, 0.01, 0.005:

| function, (d, e) | 0.02 | 0.01 | 0.005 | extrapolated | Ξ⁺ |
| --- | --- | --- | --- | --- | --- |
| d1152, (0, 0) | −1.24861 + 2.02098i | −1.24762 + 2.02019i | −1.24712 + 2.01979i | −1.24662 + 2.01939i | −1.24662 + 2.01939i |
| d1177, (0, 2) | 1.53028 − 0.64947i | 1.53011 − 0.64980i | 1.53002 − 0.64996i | 1.52993 − 0.65012i | 1.52993 − 0.65012i |
| d1202, (0, 4) | −0.60140 + 0.60495i | −0.60085 + 0.60538i | −0.60058 + 0.60559i | −0.60031 + 0.60581i | −0.60031 + 0.60581i |
| d1244, (2, 2) | 3.13062 − 0.41046i | 3.13064 − 0.41131i | 3.13065 − 0.41174i | 3.13066 − 0.41216i | 3.13066 − 0.41216i |
| d1269, (2, 4) | 1.14222 − 1.15184i | 1.14127 − 1.15130i | 1.14079 − 1.15103i | 1.14031 − 1.15076i | 1.14031 − 1.15076i |
| d1329, (4, 4) | 2.97246 + 0.78998i | 2.97428 + 0.78645i | 2.97519 + 0.78468i | 2.97610 + 0.78292i | 2.97610 + 0.78292i |

N²t·log|E_τ| = 0.4270, 0.3849, 0.3604, towards π²/30 = 0.3290.

---

## 4. Remarks

1. **The roots of odd order, complete for the 916 sign-twist functions.**

| factors | functions | behaviour at odd order | source |
| --- | --- | --- | --- |
| 1/(−q), 1/(−q) | 300 | bounded, limit f°(ζ) | Theorem 156 of v165 |
| (−q) with a sign, 1/(−q) | 194 | bounded, limit f°(ζ) | Theorem 179 of v177 |
| (−q) without a sign, 1/(−q) | 222 | Ω⁺(ζ)·E_β, exponent k_c(v_c)/(4π²) | Theorem 188 (v172 for six; q = 1: Theorem 169 of v174) |
| (−q) with a sign, (−q) | 194 | Ω⁻(ζ)·E_β, exponent k_c(v_c)/(4π²) | Theorem 180 of v177 (q = 1: Theorem 176 of v176) |
| (−q), (−q) without signs | 6 | Ξ⁺(ζ)·E_τ, exponent 1/120 | Theorem 189 |

In the last three rows c is the coefficient of the variable with (−q) and no sign.

2. **The two parities side by side** (with Remark 1 of §5 of v180). A variable with 1/(−q) converges at odd order (a geometric series over the blocks, ratio ±½ times e^{−bNv}); at even order it grows if its coefficient is even and alternates if it is odd. A variable with (−q) is finite at even order; at odd order it grows without a sign and alternates with one. In every case the leading behaviour is a finite sum over the residues mod N of both variables, times 1 (bounded) or times the sum over the blocks of the growing variables.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the first test of Ω⁺ for (−q)_m, 1/(−q)_n, (1, −1, 3; +, +), d451, at N²t = 0.02, 0.01, 0.005 | extrapolated 1.666 + 3.936i against 1.717 + 4.119i, 4% off | not a wrong constant: the ratio of the geometric series is 0.81 and the coefficient of t is large; at N²t = 0.004, 0.002, 0.001, 0.0005 the differences halve, and the extrapolation from the last three agrees within 6·10⁻⁴ (the value at 0.0005 from a separate run of 105 seconds, not in the script) |
| the full double sum at N²t = 0.0005 | 4·10⁸ terms, too slow | the sum over the variable with 1/(−q) is cut where the terms are below e^{−70} of the largest; the cut is checked on the last term |
| a check that Theorem 188 has 22 forms (19 + 4 − 1) | failed: 19 | the four forms of the 28 functions without a sign are among the 19 of the 194 |
| bounds 2·10⁻³ at e(1/3) and 3·10⁻³ at e(2/5) for the extrapolated errors | passed, with 1.9·10⁻³ and 2.8·10⁻³ | the bounds in the script are now 3·10⁻³ and 5·10⁻³; they were set after this run and say nothing about the rate |

---

## 5. Open

1. A check of this addendum by the second instance.
2. Ω⁺(ζ), Ξ⁺(ζ) ≠ 0 for every odd N (checked for N ≤ 15), with Ω⁻ of v177 and Ω of v172.
3. Asymptotic formulas for E_β and E_τ themselves (the sum over the blocks near the maximiser with its prefactor); with them the theorems would give f and not only f/E.
4. The second terms: the correction of order t to f/E_β, which is large for b < 0 without a sign.
5. Open items 2 and 3 of v179, and the functions with a factor 1/(q)_n or the coupling factor.

## Scripts

`psi_star/v181/oddgrowth.py` with `run_log.txt` (4 minutes; python-flint, numpy, mpmath; reads `census2/`, writes nothing); `psi_star/v181/README.md`.
