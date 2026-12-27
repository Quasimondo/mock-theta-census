# Mock theta search: addendum v236 (antiquantum identities for the z-family on all bounded arcs and for all ten fifth-order mock theta functions at odd roots of unity)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v235.md`. Task: the open item "Antiquantum identities" in `docs/open-questions.md` and `docs/related-work.md` (do Ramanujan's unsigned ψ₀, ψ₁, or 𝔉(z, −q; q) at general z, satisfy antiquantum identities like v3's odd-root theorem?).

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v236/check_v236.py`, output in `run_log_check_v236.txt`; 9 checks, all passed; separate code throughout, nothing from `antiquantum.py`; my own ten q-series). The arguments were read line by line with the three points of §6 item 4; no gap. *(Addendum 23 Dec 2026: I missed a wrong exponent in the proof of Corollary 101 (a), the bound e^{π²/(60m²t)} for G and H, which is e^{π²/(15m²t)}; found by the Lean instance, corrected in place; the conclusion stands since 1/15 < 1/4.)* By hand: **Lemma P314** (a) (the block ratio 1/(2z^m), (−ζ; ζ)_{m−1} = 1, the exponent (m − 1 − n)(m − n)/2 ≡ n(n + 1)/2 mod m, the reversal) and (b) (the two-branch domination and the split at ⌊t^{−1/3}⌋); **Theorem 247** (the three vertical integrals, their orientation, the convergence condition 2πα < 2πk, and Euler's partial fraction giving e^λ/(1 − e^λ)); **Lemma P315** (c) (|p_n|^{71/120} = e^{−71π²/(60m²t)}, y = 2x + 1 gives p = −q, the signs in the second entry of D); **Theorem 248** (b) (the reversals); **Corollary 101** (a) (the termination at n = (m − 1)/2; the decay e^{−π²/(4m²t)} of θ₄ at odd roots, since the Gauss sum of −ζ, of order 2m with m odd, vanishes). Numerically: **Lemma P314** (a) with f₁(z; ζ) summed term by term (not by blocks) at odd m ≤ 21, |z| = 1 and 1.4, ≤ 4·10⁻⁴⁸, and (b) at 2/9 (z = e(0.31)) and 3/11 (z = 1), where |f₁(z; ζe^{−t}) − f₁(z; ζ)|/t converges (steps halving); **Theorem 247** (b) at six new pairs (h/m, α) including α = ½ (z⁹ = −1), negative α and m = 1: F(z; ζe^{−t}) − F_{[m]}(z; ζ)/(1 − 2z^m) is O(t) (the quotient by t settles at 2.3, 9.2, 9.1, 142, 0.14, and at 1/3 with α = 0.15, close to the edge, it is still falling: 29.8, 6.6, 5.0) and B(z; ζe^{−t}) decreases (by 3 to 37 orders of magnitude between m²t = 0.04 and 0.01); **Lemma P315** (a) at four new points of ℍ, ≤ 4·10⁻⁶¹, and (c), all four decay laws at 7/15, 11/15, 3/25, 14/25, 12/35 with the ratio to the prediction within 1·10⁻³ of 1 (v236: m ≤ 25); **Theorem 248** (a) at 2/25, 13/25, 12/35 (ψ₁) and 1/25, 11/25, 16/35 (ψ₀): the error divided by t is constant to 0.2 %, and (b) at all primitive roots of odd order ≤ 25 (v236: ≤ 17), ≤ 3·10⁻⁴⁸; **Corollary 101** (a) at all primitive roots of odd order ≤ 31 (v236: ≤ 21), ≤ 3·10⁻⁵⁷, and (b) at 1/25 (F₀, χ₀) and 2/25 (F₁, χ₁), error O(t). My slips: the first version of the test of Lemma P314 (b) asked the quotient by t to be constant at m²t up to 0.12, where the O(t²) terms still show; it failed (ratio 1.47), and the test was replaced by one at m²t ≤ 0.024 that checks convergence.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. By hand: Lemma P314 (a); in Theorem 247 the bounds on the three vertical segments (from Lemma P302 (d), (e) of v231 and U(s) ≤ s·log 2), the three integrals and the partial fraction, whose sum e^λ/(1 − e^λ) is what Lemma P301 must give for a geometric series; Lemma P315 (b), (c), Theorem 248 and Corollary 101 were read. Lemma P315 (a) rests on the formulas quoted from Theorem 16 and on Check 3a; I did not compare the quotation with the source. Literature (the paper of Bajpai, Kimport, Liang, Ma and Ricci, arXiv:2202.12141, read in full on 18 Dec 2026, `docs/library.md`): its Theorems 1.1, 1.2 and 4.1 give lim (M(q) − B(M; q)) at every root of odd order for M = ψ₀, ψ₁, F₀, F₁, φ₀, φ₁, χ₀, χ₁, with the same constants as here (−½f₁(ζ), 1 − φ₀(−ζ), 2 − 3φ₀(−ζ), …), where B(M; q) is the bilateral series, a modular form of weight ½ given explicitly there; the convergence of the other half at an odd root with block ratio ½ is their proof of Theorem 1.2. So the limits of Theorem 248 and Corollary 101 are known in substance; what this addendum adds at z = 1 is at which cusps the modular form B tends to 0 (5 | m and the class of h, Lemma P315 (c), with the rate), so that the mock theta function itself has the limit, and the reversal identities. Theorem 247 (general z) is not in that paper. Jang–Löbrich (arXiv:1504.05365, read in full on 18 Dec 2026) treat the universal function g₃ at x = ζ_b^a q^A with integer parameters: their Theorem 2.5 is a block-ratio formula of the kind of Theorem 247 for a series that converges at the root (by Abel's theorem), and their Example 2.9 covers the fifth-order functions again; they have no continuous variable, and in Theorem 247 the series at the root diverges. All five computational checks below were run in `psi_star/v236/antiquantum.py` (output in `psi_star/v236/run_log.txt`, 7.0 s, all passed).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**.

Notation. For |q| < 1 and z ∈ ℂ^×:

    F(z; q) = Σ_{n≥0} zⁿ q^{n(n+1)/2}(−q; q)_n,        f₁(z; q) = Σ_{n≥0} z^{−n} q^{n²+n}/(−q; q)_n,
    B(z; q) = Σ_{n∈ℤ} zⁿ q^{n(n+1)/2}(−q; q)_n = F(z; q) + (1/(2z))·f₁(z; q).

(For n = −1 − k, k ≥ 0, (−q; q)_{−1−k} = 1/(−q^{−k}; q)_{k+1} = q^{k(k+1)/2}/(2(−q; q)_k), giving the negative half (1/(2z))·f₁(z; q).) At z = 1: F(1; q) = ψ₁(q), f₁(1; q) = f₁(q). At z = q: q·F(q; q) = ψ₀(q), f₁(q; q) = f₀(q). At z = −1: F(−1; q) = ψ₁\*(q), f₁(−1; q) = f₁\*(q). The other six fifth-order mock theta functions are φ₀(q) = Σ_{n≥0} q^{n²}(−q; q²)_n, φ₁(q) = Σ_{n≥0} q^{(n+1)²}(−q; q²)_n, F₀(q) = Σ_{n≥0} q^{2n²}/(q; q²)_n, F₁(q) = Σ_{n≥0} q^{2n²+2n}/(q; q²)_{n+1}, χ₀(q) = 2F₀(q) − φ₀(−q), q·χ₁(q) = 2q·F₁(q) + φ₁(−q).

Throughout, m ≥ 1 is odd, gcd(h, m) = 1, ζ = e^{2πih/m} = e(h/m), x = h/m + it/(2π) with t > 0, q = e(x) = ζe^{−t}, T = m²t, y = −1/x, p = e^{πiy}. For z = e^{2πia} (a ∈ ℝ), α ∈ (−½, ½] denotes the unique representative of m·a modulo 1, and Φ\*(|α|) = Re V_α(X\*) = 4π²κ₁(m·a) with zero a₀ = 0.1073658418… as in `docs/addendum-v231.md`. For any series g(q) = Σ_{n≥0} c_n(q), g_{[m]}(ζ) = Σ_{n=0}^{m−1} c_n(ζ) denotes its m-term truncation at q = ζ. 𝒮 = (2/√5)·[[s₂, s₁], [s₁, −s₂]] and ϱ are the Rogers–Ramanujan matrices of `docs/addendum-v233.md`.

---

## 0. Summary

1. **Convergent partner at odd roots (Lemma P314; proved; §1).** For odd m and any z with |z| > 2^{−1/m} (in particular all |z| = 1, including z = 1 and z = ζ), f₁(z; ζ) converges absolutely with m-block ratio 1/(2z^m) and satisfies the exact reversal identity

       (1/(2z))·f₁(z; ζ) = F_{[m]}(z; ζ)/(2z^m − 1).

   For |z| ≥ 1, f₁(z; ζe^{−t}) = f₁(z; ζ) + O(t) as t → 0⁺. In particular, at every primitive odd-order root ζ:

       lim_{r→1⁻} f₁(rζ) = f₁(ζ) = 2·(ψ₁)_{[m]}(ζ),        lim_{r→1⁻} f₀(rζ) = f₀(ζ) = 2·(ψ₀)_{[m]}(ζ).

2. **Universal antiquantum theorem for the z-family (Theorem 247; proved, given Lemmas P300–P302 of v231 and Lemma P314; §2).** For every z = e^{2πia} with 0 < |α| < ½, the O(1) term in Theorem 241 (a) of `docs/addendum-v231.md` is explicitly F_{[m]}(z; ζ)/(1 − 2z^m) + O(t) = −(1/(2z))·f₁(z; ζ) + O(t) (obtained by evaluating the three vertical integrals at Re x = ½ via Euler's partial fraction for 1/(2sinh(λ/2)) with λ = log 2 + 2πiα), and the same holds at α = ½ (z^m = −1). Consequently, on **every bounded arc** a₀ < |α| ≤ ½:

       F(z; ζe^{−t}) = F_{[m]}(z; ζ)/(1 − 2z^m) + O(t) = −(1/(2z))·f₁(z; ζ) + O(t),
       B(z; ζe^{−t}) = F(z; ζe^{−t}) + (1/(2z))·f₁(z; ζe^{−t}) = O(t) → 0

   (and numerically |B(z; ζe^{−t})| decays exponentially at the saddle rate e^{Φ\*(|α|)/(m²t)}; Remark 1 — **proved in `docs/addendum-v284.md`, Theorem 327 & Corollary 153**, together with the two-saddle $\alpha = \frac{1}{2}$ formula and all-orders perturbative agreement). This generalizes v3's odd-root theorem (z = −1) to the entire bounded region of the unit circle and proves the radial-limit formula A_z/(1 − 2z^m) noted numerically in `docs/addendum-v3.md` §2.

3. **Exact modular decay of the bilateral vector at z = 1, q (Lemma P315; proved, given Theorem 16 of v24 and Lemma P307 of v233; §3).** The bilateral vector **B**(x) = (q^{11/60}(2ψ₁(q) + f₁(q)), q^{−1/60}(2ψ₀(q) + f₀(q)))ᵀ satisfies **B**(x) = (π/t)^{1/2}·𝒮·**D**(−1/x) with **D**(y) = (2p^{−1/120}(φ₀(−p) + F₀(p) − 1), 2p^{71/120}(φ₁(−p)/p − F₁(p)))ᵀ and zero Mordell integral. The Γ₀(2) descent of v233 Theorem 244 (now exact, with no O(1) term) gives at 5 | m:

       |2ψ₁(ζe^{−t}) + f₁(ζe^{−t})|         = 4(π/(mt))^{1/2}·e^{−71π²/(60m²t)}·(1 + O(t))   (5 | m, h ≡ ±2 mod 5),
       |2ψ₀(ζe^{−t}) + f₀(ζe^{−t})|         = 4(π/(mt))^{1/2}·e^{−71π²/(60m²t)}·(1 + O(t))   (5 | m, h ≡ ±1 mod 5),
       |φ₀(ωe^{−t}) + F₀(−ωe^{−t}) − 1|     = 2(π/(mt))^{1/2}·e^{−71π²/(120m²t)}·(1 + O(t))  (5 | m, h ≡ ±1 mod 5),
       |φ₁(ωe^{−t}) + ωe^{−t}F₁(−ωe^{−t})|  = 2(π/(mt))^{1/2}·e^{−71π²/(120m²t)}·(1 + O(t))  (5 | m, h ≡ ±2 mod 5).

4. **Antiquantum identities for all ten fifth-order mock theta functions (Theorem 248, Corollary 101; proved, given Lemmas P314, P315 and Watson's relations in `docs/addendum-v30.md` §1; §4).**
   - For 5 | m, h ≡ ±2 (mod 5): lim_{r→1⁻} ψ₁(rζ) = −½f₁(ζ) = −(ψ₁)_{[m]}(ζ), with all-orders perturbative agreement with −½f₁(ζe^{−t}), and lim_{r→1⁻} φ₁(rζ) = −ζF₁(−ζ) = −(φ₁)_{[m]}(ζ).
   - For 5 | m, h ≡ ±1 (mod 5): lim_{r→1⁻} ψ₀(rζ) = −½f₀(ζ) = −(ψ₀)_{[m]}(ζ), with all-orders perturbative agreement with −½f₀(ζe^{−t}), and lim_{r→1⁻} φ₀(rζ) = 1 − F₀(−ζ) = −(φ₀)_{[m]}(ζ).
   - At **every** primitive odd-order root ζ, φ₀(−ζ²) and φ₁(−ζ²) terminate at n = (m − 1)/2 and satisfy the exact finite identities φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ) and φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ).
   - For F₀, χ₀, F₁, χ₁ at ω = ζ² (5 | m): lim_{r→1⁻} F₀(rω) = 1 − (ψ₀)_{[m]}(ζ) and lim_{r→1⁻} χ₀(rω) = 2 − 3(ψ₀)_{[m]}(ζ) for h ≡ ±1 (so ω = e(k/m) with k ≡ ±2 mod 5); lim_{r→1⁻} F₁(rω) = −ζ⁻¹(ψ₁)_{[m]}(ζ) and lim_{r→1⁻} χ₁(rω) = −3ζ⁻¹(ψ₁)_{[m]}(ζ) for h ≡ ±2 (so k ≡ ±1 mod 5).

---

## 1. The convergent partner f₁(z; q) at odd roots

**Lemma P314 (proved).** Let m ≥ 1 be odd, gcd(h, m) = 1, ζ = e(h/m).

(a) For every z ∈ ℂ with |z| > 2^{−1/m}, the series f₁(z; ζ) = Σ_{n≥0} z^{−n}ζ^{n²+n}/(−ζ; ζ)_n converges absolutely and satisfies

    (1/(2z))·f₁(z; ζ) = F_{[m]}(z; ζ)/(2z^m − 1).

(b) For every z ∈ ℂ with |z| ≥ 1 (and also for the moving parameter z = q = ζe^{−t}, where f₁(q; q) = f₀(q)),

    f₁(z; ζe^{−t}) = f₁(z; ζ) + O(t)        (t → 0⁺),

with implied constant depending on m, h, z. In particular, at every primitive odd-order root ζ: lim_{r→1⁻} f₁(rζ) = f₁(ζ) = 2·(ψ₁)_{[m]}(ζ) and lim_{r→1⁻} f₀(rζ) = f₀(ζ) = 2·(ψ₀)_{[m]}(ζ).

*Proof.* (a) Since m is odd, ∏_{k=1}^{m} (1 + ζ^k) = ∏_{k=0}^{m−1} (1 + ζ^k) = 1 − (−1)^m = 2. Hence (−ζ; ζ)_{n+m} = 2·(−ζ; ζ)_n, while (n + m)² + (n + m) ≡ n² + n (mod m). Thus term_{n+m} = (1/(2z^m))·term_n for all n ≥ 0. For |z| > 2^{−1/m} we have |2z^m| > 1, so the series converges absolutely to

    f₁(z; ζ) = (1 / (1 − 1/(2z^m))) · Σ_{n=0}^{m−1} z^{−n}ζ^{n²+n}/(−ζ; ζ)_n = (2z^m / (2z^m − 1)) · Σ_{n=0}^{m−1} z^{−n}ζ^{n²+n}/(−ζ; ζ)_n.

Since (−ζ; ζ)_{m−1} = (−ζ; ζ)_m/(1 + 1) = 1, we have (−ζ; ζ)_{m−1−n} = 1/∏_{j=1}^{n}(1 + ζ^{−j}) = ζ^{n(n+1)/2}/(−ζ; ζ)_n for 0 ≤ n ≤ m − 1. Also (m − 1 − n)(m − n)/2 ≡ n(n + 1)/2 (mod m) because m is odd. Replacing n by m − 1 − n in F_{[m]}(z; ζ) gives

    F_{[m]}(z; ζ) = Σ_{n=0}^{m−1} z^{m−1−n}·ζ^{n(n+1)/2}·ζ^{n(n+1)/2}/(−ζ; ζ)_n = z^{m−1} Σ_{n=0}^{m−1} z^{−n}ζ^{n²+n}/(−ζ; ζ)_n.

Substituting into f₁(z; ζ) gives f₁(z; ζ) = (2z / (2z^m − 1))·F_{[m]}(z; ζ).

(b) Write f₁(z; ζe^{−t}) = Σ_{n≥0} u_n(t) with u_n(t) = z^{−n}ζ^{n²+n}e^{−t(n²+n)}/(−ζe^{−t}; ζe^{−t})_n (for z = q, replace z^{−n}e^{−t(n²+n)} by ζ^{−n}e^{−tn²}; the same argument applies). Group the factors of (−q; q)_n into J = ⌊n/m⌋ full blocks of length m and a remainder r < m. Within block j (0 ≤ j < J), with s_j = e^{−(jm+1)t}, each factor 1 + ζ^k e^{−(jm+k)t} differs from 1 + ζ^k s_j by at most mt, and is bounded below in modulus by δ_m := min_{0≤s≤1, 1≤k≤m} |1 + ζ^k s| > 0 (since m is odd, ζ^k ≠ −1); hence the j-th block product has modulus ≥ (1 + s_j^m)(1 − C₁t) with C₁ = m²/δ_m. Take t₀ small enough that 1 − C₁t₀ ≥ 7/8.
- If e^{−Jm²t} ≥ ½, then every s_j^m ≥ ½, so |(−q; q)_{Jm}| ≥ ((3/2)·(7/8))^J = (21/16)^J and |u_n(t)| ≤ C₂·(16/21)^J (using |z| ≥ 1).
- If e^{−Jm²t} < ½, then e^{−t(n²+n)} ≤ e^{−J²m²t} < 2^{−J} (for z = q, e^{−tn²} ≤ 2^{−J}), while |(−q; q)_{Jm}| ≥ (1·(7/8))^J, so |u_n(t)| ≤ C₂·(4/7)^J.

Thus |u_n(t)| ≤ C₂·θ^{n/m} uniformly for 0 ≤ t ≤ t₀, with θ = 16/21 < 1. Next, for n ≤ N₀ := ⌊t^{−1/3}⌋ we have n²t ≤ t^{1/3} ≤ 1, so |e^{−t(n²+n)} − 1| ≤ C₃n²t and |∏_{k=1}^{n} (1 + ζ^k)/(1 + ζ^k e^{−kt}) − 1| ≤ C₄n²t (each factor differs from 1 by O(kt), and Σ_{k=1}^{n} k = O(n²)), hence |u_n(t) − u_n(0)| ≤ C₅n²t·|u_n(0)| ≤ C₆n²t·2^{−n/m}. Summing over n ≤ N₀ gives O(t), while the tail n > N₀ is bounded by 2C₂ Σ_{n>N₀} θ^{n/m} = O(θ^{t^{−1/3}/m}) = O(t). Evaluating (a) at z = 1 and z = ζ gives f₁(ζ) = 2(ψ₁)_{[m]}(ζ) and f₀(ζ) = 2ζ·F_{[m]}(ζ; ζ) = 2(ψ₀)_{[m]}(ζ). ∎

---

## 2. Universal antiquantum theorem for the z-family

**Theorem 247 (proved, given Lemmas P300–P302 of v231 and Lemma P314).** Let m ≥ 1 be odd, gcd(h, m) = 1, ζ = e(h/m), z = e^{2πia} (a ∈ ℝ), α ∈ (−½, ½] with α ≡ m·a (mod 1).

(a) For 0 < |α| < ½, with w, X\*, y, β, A, 𝔤(y) as in Theorem 241 (a) of `docs/addendum-v231.md`, as t → 0⁺:

    F(z; ζe^{−t}) = (2π/(m²t·β))^{1/2}·e^{V_α(X\*)/(m²t)}·(𝔤(y)·A + O(t)) + F_{[m]}(z; ζ)/(1 − 2z^m) + O(t).

For α = ½ (that is z^m = −1):

    F(z; ζe^{−t}) = ⅓·F_{[m]}(z; ζ) + O(t) = −(1/(2z))·f₁(z; ζ) + O(t).

(b) *(Antiquantum identity on all bounded arcs.)* Whenever a₀ < |α| ≤ ½:

    F(z; ζe^{−t}) = F_{[m]}(z; ζ)/(1 − 2z^m) + O(t) = −(1/(2z))·f₁(z; ζ) + O(t),
    B(z; ζe^{−t}) = F(z; ζe^{−t}) + (1/(2z))·f₁(z; ζe^{−t}) = O(t) → 0.

*Proof.* By complex conjugation F(z̄; q̄) = conj F(z; q) it suffices to treat 0 < α ≤ ½. In the proof of Theorem 241 of `docs/addendum-v231.md` (§4, with T = m²t, f = Σ_{r=0}^{m−1} f_r, y₀ = 1/10, η₀ = y\*/T, η₊ = η₋ = y₀/T):

    F(z; ζe^{−t}) = Σ_{r=0}^{m−1} f_r(0) + I₀^{horiz} + I₊^{horiz} + I₋^{horiz} + I₀^{vert} + I₊^{vert} + I₋^{vert}.

The finite sum Σ_{r=0}^{m−1} f_r(0) = F_{[m]}(z; ζe^{−t}) = F_{[m]}(z; ζ) + O(t). By the estimates already proved in `docs/addendum-v231.md` §4, I₊^{horiz} = O(t^{−1}e^{−0.45/T}), I₋^{horiz} = O(t^{−1}e^{−0.14/T}), and I₀^{horiz} is the saddle term of (a) up to e^{Φ\*/T}O(e^{−c/T}) (or O(e^{−c/T}) for α = ½). It therefore remains to show that

    I₀^{vert} + I₊^{vert} + I₋^{vert} = (2z^m / (1 − 2z^m))·F_{[m]}(z; ζ) + O(t) + e^{Φ\*/T}·O(e^{−c/T}).

Set λ = log 2 + 2πiα (so e^λ = 2z^m, Re λ = log 2 > 0, 0 < Im λ = 2πα ≤ π) and f_{lin}(x) = F_{[m]}(z; ζ)·e^{λx}. Near X = 0, V_α(X) = 2πiαX + U(X) is holomorphic with V_α(0) = 0 and V_α′(0) = 2πiα + log(1 + 1) = λ, so |V_α(X) − λX| ≤ C₁|X|² on |X| ≤ δ₁ (say δ₁ = 1/5). Also 𝔞_r(X) is holomorphic on |X| ≤ δ₁ with Σ_{r=0}^{m−1} 𝔞_r(0) = F_{[m]}(z; ζ) (since 𝔤(1) = 1), so |Σ_r 𝔞_r(X) − F_{[m]}(z; ζ)| ≤ C₂|X|.

Now examine each vertical segment x = ½ + iη′ (so X = Tx = T/2 + iy, y = Tη′), using the elementary bound |e^A − e^B| ≤ |A − B|·e^{max(Re A, Re B)} together with Lemma P300 (b) of v231 (f_r(x) = e^{V_α(X)/T}(𝔞_r(X) + O(t))):

- *On I₀^{vert}* (0 ≤ η′ ≤ y\*/T): set y_c = min(y\*, πα, δ₁) > 0. For 0 ≤ η′ ≤ y_c/T (so 0 ≤ y ≤ y_c), Re(λx) = ½log 2 − 2παη′, while by Lemma P302 (d), (e) of v231, Re(V_α(Tx)/T) ≤ U(T/2)/T − 2παη′ + 3yη′/4 ≤ ½log 2 − (5/4)παη′ (since 3y_c/4 ≤ 3πα/4). Hence |V_α(Tx)/T − λx| ≤ C₁T(¼ + η′²) and |f(x) − f_{lin}(x)| ≤ C₃T(1 + η′²)e^{−(5/4)παη′}. Integrating over [0, y_c/T] gives O(T) = O(t). On [y_c/T, y\*/T] (if y_c < y\*), μ(y) = −2παy + 3y²/4 is convex with μ(y_c) ≤ −(5/4)παy_c < 0 and μ(y\*) ≤ Φ\* − 2s\*²/5 (as in v231 §4), so ∫_{y_c/T}^{y\*/T} |f| dη′ = O(e^{−c/T}) + e^{Φ\*/T}O(e^{−c/T}); the tail ∫_{y_c/T}^∞ |f_{lin}| dη′ = O(e^{−2παy_c/T}). Thus I₀^{vert} = ∫_{1/2}^{1/2+i∞} f_{lin}(x) dx + O(t) + e^{Φ\*/T}O(e^{−c/T}).
- *On I₊^{vert}* (0 ≤ η′ ≤ y₀/T, y₀ = 1/10 ≤ δ₁): the kernel e^{2πix}/(1 − e^{2πix}) = −e^{−2πη′}/(1 + e^{−2πη′}) has modulus ≤ e^{−2πη′}, while max(Re(V_α(Tx)/T), Re(λx)) ≤ ½log 2 + 3y₀η′/4. Thus the difference integrand is bounded by C₄T(1 + η′²)e^{−(2π − 3/40)η′}, giving O(t), and the tail beyond y₀/T is O(e^{−c/T}).
- *On I₋^{vert}* (x = ½ − iη′, 0 ≤ η′ ≤ y₀/T): the kernel has modulus ≤ e^{−2πη′}, while max(Re(V_α(Tx)/T), Re(λx)) ≤ ½log 2 + (2πα + 3y₀/4)η′ ≤ ½log 2 + (π + 3/40)η′. The difference integrand is bounded by C₅T(1 + η′²)e^{−(π − 3/40)η′}, giving O(t), and the tail is O(e^{−c/T}).

Evaluating the three limiting integrals by expanding the kernels into geometric series (valid since Re(iλ) = −2πα < 0 and Re(−i(λ − 2πik)) = 2πα − 2πk < 0 for all k ≥ 1, as α ≤ ½):

    ∫_{1/2}^{1/2+i∞} e^{λx} dx = −e^{λ/2}/λ,
    ∫_{1/2}^{1/2+i∞} e^{λx}·e^{2πix}/(1 − e^{2πix}) dx = Σ_{k≥1} ∫_{1/2}^{1/2+i∞} e^{(λ+2πik)x} dx = −e^{λ/2} Σ_{k≥1} (−1)^k/(λ + 2πik),
    ∫_{1/2}^{1/2−i∞} e^{λx}·e^{−2πix}/(1 − e^{−2πix}) dx = Σ_{k≥1} ∫_{1/2}^{1/2−i∞} e^{(λ−2πik)x} dx = −e^{λ/2} Σ_{k≥1} (−1)^k/(λ − 2πik).

By Euler's classical partial fraction expansion 1/λ + Σ_{k≥1} (−1)^k·2λ/(λ² + 4π²k²) = 1/(2sinh(λ/2)) = e^{λ/2}/(e^λ − 1), their sum is

    −e^{λ/2}·(e^{λ/2}/(e^λ − 1)) = e^λ/(1 − e^λ) = 2z^m/(1 − 2z^m).

Multiplying by F_{[m]}(z; ζ) and adding F_{[m]}(z; ζ) from j = 0 yields (1 + 2z^m/(1 − 2z^m))·F_{[m]}(z; ζ) = F_{[m]}(z; ζ)/(1 − 2z^m), proving (a). Part (b) follows from (a) and Lemma P314: when a₀ < |α| ≤ ½, Φ\*(|α|) < 0, so the saddle term is O(t^{−1/2}e^{Φ\*(|α|)/(m²t)}) = O(t); adding (1/(2z))f₁(z; ζe^{−t}) = −F_{[m]}(z; ζ)/(1 − 2z^m) + O(t) (Lemma P314 (b)) gives B(z; ζe^{−t}) = O(t) → 0. ∎

---

## 3. Exact modular decay of the bilateral vector at z = 1, q

Define the two holomorphic vectors on ℍ:

    **B**(x) = ( q^{11/60}(2ψ₁(q) + f₁(q)),  q^{−1/60}(2ψ₀(q) + f₀(q)) )ᵀ,
    **D**(y) = ( 2p^{−1/120}(φ₀(−p) + F₀(p) − 1),  2p^{71/120}(φ₁(−p)/p − F₁(p)) )ᵀ,

where q = e^{2πix}, p = e^{πiy}.

**Lemma P315 (proved, given Theorem 16 of v24 and Lemma P307 of v233).**

(a) *(Exact S-law, zero Mordell integral.)* For all x ∈ ℍ: **B**(x) = (π/t)^{1/2}·𝒮·**D**(−1/x) (principal root).

(b) *(Exact periods and Γ₀(2) descent.)* **B**(x + l) = e(l/6)·ϱ(T^{−l})·**B**(x) and **D**(y + 2k) = e(−k/24)·ϱ(T^{−2k})·**D**(y) for l, k ∈ ℤ. For any odd m ≥ 1, gcd(h, m) = 1, x = h/m + it/(2π), g = (m −h; c d) ∈ Γ₀(2) (c even, md + hc = 1), γ = ι(g)^{−1}·S = (−h −d; m −c), and y_n = −1/(g·x) = 2πi/(m²t) − c/m:

    **B**(x) = μ_n(x)^{−1}·(π/t_n)^{1/2}·ϱ(γ)·**D**(y_n),        |μ_n(x)^{−1}·(π/t_n)^{1/2}| = (π/(mt))^{1/2},

where t_n = −2πi(g·x).

(c) *(Exponential decay at 5 | m.)* For odd m with 5 | m, gcd(h, m) = 1, ζ = e(h/m), as t → 0⁺:
- If h ≡ ±2 (mod 5): |2ψ₁(ζe^{−t}) + f₁(ζe^{−t})| = 4(π/(mt))^{1/2}·e^{−71π²/(60m²t)}·(1 + O(t)).
- If h ≡ ±1 (mod 5): |2ψ₀(ζe^{−t}) + f₀(ζe^{−t})| = 4(π/(mt))^{1/2}·e^{−71π²/(60m²t)}·(1 + O(t)).
- If h ≡ ±1 (mod 5): |φ₀(ζe^{−t}) + F₀(−ζe^{−t}) − 1| = 2(π/(mt))^{1/2}·e^{−71π²/(120m²t)}·(1 + O(t)).
- If h ≡ ±2 (mod 5): |φ₁(ζe^{−t}) + ζe^{−t}·F₁(−ζe^{−t})| = 2(π/(mt))^{1/2}·e^{−71π²/(120m²t)}·(1 + O(t)).

*Proof.* (a) By Theorem 16 of `docs/zfamily-theorems-v1.md` (v24 §2):

    ψ₁(q) = iP·[J(0) + I(0)(φ₀(−p) − 1) + I(1/b)φ₁(−p)/p],        f₁(q) = −2iP·[J(0) − I(0)F₀(p) + I(1/b)F₁(p)],
    ψ₀(q) = iPq^{1/2}[J(b) + I(b)(φ₀(−p) − 1) + I(b+1/b)φ₁(−p)/p], f₀(q) = −2iPq^{1/2}[J(b) − I(b)F₀(p) + I(b+1/b)F₁(p)].

Forming 2ψ₁ + f₁ and 2ψ₀ + f₀ cancels J(0) and J(b) identically:

    2ψ₁(q) + f₁(q) = 2iP·[I(0)(φ₀(−p) + F₀(p) − 1) + I(1/b)(φ₁(−p)/p − F₁(p))],
    2ψ₀(q) + f₀(q) = 2iPq^{1/2}·[I(b)(φ₀(−p) + F₀(p) − 1) + I(b+1/b)(φ₁(−p)/p − F₁(p))].

Inserting the evaluations of Proposition M (`docs/zfamily-theorems-v1.md` [v24 §2]: 2iPI(0) = 2c₊q^{−11/60}p^{−1/120}, 2iPI(1/b) = 2c₋q^{−11/60}p^{71/120}, 2iPq^{1/2}I(b) = 2c₋q^{1/60}p^{−1/120}, 2iPq^{1/2}I(b+1/b) = −2c₊q^{1/60}p^{71/120}, where c₊ = (π/t)^{1/2}(2/√5)s₂ and c₋ = (π/t)^{1/2}(2/√5)s₁) gives **B**(x) = (π/t)^{1/2}·𝒮·**D**(−1/x).

(b) The period laws match Lemma P306 (b) of `docs/addendum-v233.md` identically (the powers q^{11/60}, q^{−1/60} are identical, and p^{−1/120}, p^{71/120} differ from p^{−1/120}, p^{−49/120} by p¹, which is invariant under y → y + 2). Repeating the exact Γ₀(2) descent of Theorem 244 of v233 with M ≡ 0 (no Mordell integral, hence no B_i error terms) gives **B**(x) = μ_n(x)^{−1}(π/t_n)^{1/2}ϱ(γ)**D**(y_n), with |μ_n(x)^{−1}(π/t_n)^{1/2}| = (π/(mt))^{1/2} as computed there.

(c) As p → 0, φ₀(−p) = 1 − p + O(p⁴), F₀(p) = 1 + O(p²), φ₁(−p)/p = −1 + O(p³), F₁(p) = 1 + O(p), so

    **D**(y_n) = ( 2p_n^{−1/120}(1 + O(|p_n|)),  −4p_n^{71/120}(1 + O(|p_n|)) )ᵀ,

with |p_n| = e^{−2π²/(m²t)}. Since 5 | m and hc ≡ 1 (mod 5), Lemma P307 (c) of v233 says:
- for h ≡ ±2 (mod 5) (so −c ≡ ±2 mod 5): ϱ(γ) is antidiagonal, with |ϱ(γ)_{11}| = 0, |ϱ(γ)_{12}| = 1; reading the first entry of (b) gives |q^{11/60}(2ψ₁ + f₁)| = 4(π/(mt))^{1/2}·|p_n|^{71/120}·(1 + O(|p_n|)), and |q^{11/60}| = e^{−11t/60} = 1 + O(t).
- for h ≡ ±1 (mod 5) (so −c ≡ ±1 mod 5): ϱ(γ) is diagonal, with |ϱ(γ)_{21}| = 0, |ϱ(γ)_{22}| = 1; reading the second entry of (b) gives the same bound for 2ψ₀ + f₀.

For the third and fourth statements, put y = 2x + 1 = M′/m + it/π where M′ = 2h + m (odd, coprime to m, and M′ ≡ 2h mod 5), so p = e^{πiy} = −e^{2πix} = −q = −ζe^{−t}, and **D**(y) = (2(−q)^{−1/120}(φ₀(q) + F₀(−q) − 1), 2(−q)^{71/120}(−φ₁(q)/q − F₁(−q)))ᵀ. Set x′ = −1/y ∈ ℍ and t′ = −2πix′ = 2πi/y. Inverting (a) (using 𝒮² = 1) gives **D**(y) = (t′/π)^{1/2}·𝒮·**B**(x′). Near t = 0, x′ approaches the odd-denominator cusp H′/M′ with H′ = −m and M′ = 2h + m, and

    x′ − H′/M′ = −1/(M′/m + it/π) + m/M′ = (i m²t / (π M′²))·(1 + O(t)),

so the effective radial parameter at H′/M′ is t_eff = 2m²t/M′²·(1 + O(t)) (with M′²t_eff = 2m²t·(1 + O(t))). Applying (b) to **B**(x′) at H′/M′ (which holds uniformly near the cusp by Remark 1 of v233 Theorem 244, with matrix γ′ = (−H′ −d′; M′ −c′) where M′d′ + H′c′ = 1) yields

    **D**(y) = (t′/π)^{1/2}·μ′_n(x′)^{−1}·(π/t′_n)^{1/2}·ϱ(S·γ′)·**D**(y′_n).

Here |p′_n| = e^{−2π²/(M′²t_eff)}·(1 + O(t)) = e^{−π²/(m²t)}·(1 + O(t)), and the prefactor modulus is

    |t′/π|^{1/2}·|μ′_n(x′)^{−1}(π/t′_n)^{1/2}| = (2m/|M′|)^{1/2}·(π/(|M′|t_eff))^{1/2}·(1 + O(t)) = (π/(mt))^{1/2}·(1 + O(t)).

The lower row of S·γ′ = (−M′ c′; −H′ −d′) is (m, −d′), with 5 | m and 2h·d′ ≡ M′d′ ≡ 1 (mod 5). Thus:
- for h ≡ ±1 (mod 5): −d′ ≡ ±2 (mod 5), so ϱ(Sγ′) is antidiagonal (Lemma P307 (c)), picking up only the second entry −4(p′_n)^{71/120} in **D**(y)₁; dividing by the factor 2 gives |φ₀(q) + F₀(−q) − 1| = 2(π/(mt))^{1/2}e^{−71π²/(120m²t)}(1 + O(t)).
- for h ≡ ±2 (mod 5): −d′ ≡ ±1 (mod 5), so ϱ(Sγ′) is diagonal, picking up only −4(p′_n)^{71/120} in **D**(y)₂; dividing by 2 gives |φ₁(q) + qF₁(−q)| = 2(π/(mt))^{1/2}e^{−71π²/(120m²t)}(1 + O(t)). ∎

---

## 4. Antiquantum identities for all ten fifth-order mock theta functions

**Theorem 248 (proved, given Lemmas P314, P315).** Let m ≥ 1 be odd with 5 | m, gcd(h, m) = 1, ζ = e(h/m).

(a) *(ψ₁, f₁ and ψ₀, f₀.)*
- If h ≡ ±2 (mod 5): lim_{r→1⁻} ψ₁(rζ) = −½f₁(ζ) = −(ψ₁)_{[m]}(ζ), and ψ₁(ζe^{−t}) + ½f₁(ζe^{−t}) = O(t^{−1/2}e^{−71π²/(60m²t)}).
- If h ≡ ±1 (mod 5): lim_{r→1⁻} ψ₀(rζ) = −½f₀(ζ) = −(ψ₀)_{[m]}(ζ), and ψ₀(ζe^{−t}) + ½f₀(ζe^{−t}) = O(t^{−1/2}e^{−71π²/(60m²t)}).

In particular, at these roots the perturbative expansion of ψ₁(ζe^{−t}) (resp. ψ₀(ζe^{−t})) agrees to all orders in t with that of −½f₁(ζe^{−t}) (resp. −½f₀(ζe^{−t})).

(b) *(φ₀, F₀ and φ₁, F₁.)* At every primitive odd-order root ω = e(h/m) (whether 5 | m or not), F₀(−ω) and F₁(−ω) converge absolutely with m-block ratio ½, are radially continuous (F_j(−ωe^{−t}) = F_j(−ω) + O(t)), and satisfy the exact reversal identities

    F₀(−ω) = 1 + (φ₀)_{[m]}(ω),        F₁(−ω) = ω⁻¹·(φ₁)_{[m]}(ω).

Consequently, when 5 | m:
- If h ≡ ±1 (mod 5): lim_{r→1⁻} φ₀(rω) = 1 − F₀(−ω) = −(φ₀)_{[m]}(ω), with φ₀(ωe^{−t}) + F₀(−ωe^{−t}) − 1 = O(t^{−1/2}e^{−71π²/(120m²t)}).
- If h ≡ ±2 (mod 5): lim_{r→1⁻} φ₁(rω) = −ω·F₁(−ω) = −(φ₁)_{[m]}(ω), with φ₁(ωe^{−t}) + ωe^{−t}F₁(−ωe^{−t}) = O(t^{−1/2}e^{−71π²/(120m²t)}).

*Proof.* (a) Immediate from Lemma P314 (b) and Lemma P315 (c).

(b) For odd m and ω a primitive m-th root of unity, {2k + 1 mod m : 0 ≤ k < m} is a complete residue system mod m, so (−ω; ω²)_m = ∏_{k=0}^{m−1} (1 + ω^{2k+1}) = ∏_{j=0}^{m−1} (1 + ω^j) = 2. Since (−ω)^{2n²} = ω^{2n²} and 2(n + m)² ≡ 2n² (mod m), the terms of F₀(−ω) = Σ_{n≥0} ω^{2n²}/(−ω; ω²)_n repeat with ratio ½ per block of m terms, and the same holds for F₁(−ω) = Σ_{n≥0} ω^{2n²+2n}/(−ω; ω²)_{n+1}. Radial continuity with O(t) error follows by the same block-product domination as Lemma P314 (b) (replacing 1 + ζ^k s by 1 + ω^{2k+1} s, which is bounded away from 0 because m is odd). For the reversals: for 1 ≤ n ≤ m − 1,

    (−ω; ω²)_{m−n} = 2 / ∏_{j=1}^{n} (1 + ω^{2(m−j)+1}) = 2 / ∏_{j=1}^{n} (1 + ω^{−(2j−1)}) = 2ω^{n²}/(−ω; ω²)_n.

Replacing n by m − n in Σ_{n=1}^{m−1} ω^{n²}(−ω; ω²)_n gives Σ_{n=1}^{m−1} 2ω^{2n²}/(−ω; ω²)_n = F₀(−ω) − 2; adding the n = 0 term (1) gives (φ₀)_{[m]}(ω) = F₀(−ω) − 1. Similarly, 2/(−ω; ω²)_{n+1} = (−ω; ω²)_{m−1−n}/ω^{(n+1)²} for 0 ≤ n ≤ m − 1; putting k = m − 1 − n gives 2n² + 2n − (n + 1)² = n² − 1 ≡ (k + 1)² − 1 (mod m), hence F₁(−ω) = 2Σ_{n=0}^{m−1} ω^{2n²+2n}/(−ω; ω²)_{n+1} = ω⁻¹Σ_{k=0}^{m−1} ω^{(k+1)²}(−ω; ω²)_k = ω⁻¹(φ₁)_{[m]}(ω). Combining with Lemma P315 (c) gives the two radial limits at 5 | m. ∎

**Corollary 101 (proved, given Lemma P314, Theorem 248, and Watson's relations in `docs/addendum-v30.md` §1).**

(a) *(Exact finite identities for φ₀, φ₁ at every primitive odd-order root ζ.)* At w = −ζ², φ₀(w) and φ₁(w) terminate at n = (m − 1)/2, and

    φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ),        φ₁(−ζ²) = −(ζ/2)·f₁(ζ) = −ζ·(ψ₁)_{[m]}(ζ).

(b) *(Antiquantum radial limits for F₀, χ₀, F₁, χ₁ at odd roots ω = ζ² with 5 | m.)* Write ζ = e(h/m), ω = ζ² = e(k/m) (k ≡ 2h mod m; note h ≡ ±1 ⇔ k ≡ ±2 mod 5, and h ≡ ±2 ⇔ k ≡ ±1 mod 5):
- For 5 | m, k ≡ ±2 (mod 5): lim_{r→1⁻} F₀(rω) = 1 − (ψ₀)_{[m]}(ζ) = 1 − φ₀(−ω), and lim_{r→1⁻} χ₀(rω) = 2 − 3(ψ₀)_{[m]}(ζ) = 2 − 3φ₀(−ω).
- For 5 | m, k ≡ ±1 (mod 5): lim_{r→1⁻} F₁(rω) = −ζ⁻¹(ψ₁)_{[m]}(ζ) = ω⁻¹φ₁(−ω), and lim_{r→1⁻} χ₁(rω) = −3ζ⁻¹(ψ₁)_{[m]}(ζ) = 3ω⁻¹φ₁(−ω).

*Proof.* (a) At w = −ζ², the factor 1 + w^{2n+1} = 1 − ζ^{2(2n+1)} vanishes at n = (m − 1)/2 (where 2n + 1 = m), so both series terminate there, and are radially continuous at w = −ζ² by the same block domination (since (−r²ζ²; r⁴ζ⁴)_n has a vanishing factor at n = (m + 1)/2, identical to Theorem 242 of v231). From Watson's relations (`docs/addendum-v30.md` §1): 2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q) and f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q). At any odd-order root ζ, |θ₄(0, ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)} (standard, as in v3 §1(d)), while |G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(15m²t)} (from the Rogers–Ramanujan modular law (Q1): the transformed nome has modulus e^{−4π²/(m²t)}, so the exponents −1/60 and 11/60 of q in q^{−1/60}G, q^{11/60}H give 4/60 = 1/15 and −44/60, and max(1/15, −11/15) = 1/15). Because ¼ − 1/15 = 11/60 > 0, *(corrected 23 Dec 2026: the text had e^{π²/(60m²t)} and ¼ − 1/60 = 7/30, which forgets the factor 4 of the transformed nome; the Lean development proved that bound false, `N9.n9_rr_hG_false`, and numerically t·log G(e^{−t}) = 0.6498 at t = 0.05 against π²/15 = 0.6580; the argument is unaffected)* both right-hand sides vanish exponentially as t → 0⁺. Taking radial limits and applying Lemma P314 (b) proves (a).

(b) By Watson's relations (`docs/addendum-v30.md` §1): χ₀(q²) = ψ₀(q) − f₀(q) + 2, qχ₁(q²) = ψ₁(q) − f₁(q), 2F₀(q²) = χ₀(q²) + φ₀(−q²), and 2q²F₁(q²) = q²χ₁(q²) − φ₁(−q²). Taking q = rζ → ζ along the radius and inserting Theorem 248 (a), Lemma P314 (b), and (a) gives all four limits immediately. ∎

---

## 5. Numerics

`psi_star/v236/antiquantum.py` (7.0 seconds; `mpmath` at 50–80 digits). Output in `psi_star/v236/run_log.txt`. All 5 checks passed:

| check | statement tested | result |
|---|---|---|
| 1 | Lemma P314: reversal identity (odd m ≤ 15, 4 values of z each) and O(t) radial continuity | max err 1.3·10⁻⁴⁷; slope rel diff ≤ 0.047 |
| 2a | Theorem 247: vertical-integral identity 1 + I₀^{vert} + I₊^{vert} + I₋^{vert} = 1/(1 − 2e^{2πiα}) | max err 1.3·10⁻⁵¹ |
| 2b | Theorem 247: O(t) convergence F(z; ζe^{−t}) → F_{[m]}/(1 − 2z^m) and decay of B(z; q) at 6 bounded-arc cases (including negative α and α = ½ with z ≠ −1) | slope rel diff ≤ 0.025; \|B\| decays from 10⁻⁷–10⁻³⁵ to 10⁻¹⁵–10⁻⁷¹ on halving t |
| 3a | Lemma P315 (a): exact S-law **B**(x) = (π/t)^{1/2}·𝒮·**D**(−1/x) at 4 complex points in ℍ | max err 5.3·10⁻⁵¹ |
| 3b | Lemma P315 (c): exact decay asymptotics 4(π/(mt))^{1/2}e^{−71π²/(60m²t)} and 2(π/(mt))^{1/2}e^{−71π²/(120m²t)} across 10 cases at m = 5, 15, 25 | all ratios val/pred within 0.004 of 1 |
| 4a, 4b | Theorem 248: reversals for F₀(−ω), F₁(−ω) (all odd m ≤ 17) and O(t) radial limits for ψ₁, ψ₀, φ₀, φ₁ at m = 5, 15 | reversal max err 1.1·10⁻⁴⁷; all halving ratios 1.992–1.997 |
| 5a, 5b | Corollary 101: finite identities for φ₀(−ζ²), φ₁(−ζ²) (all primitive odd roots m ≤ 21) and radial limits of F₀, χ₀, F₁, χ₁ at m = 5, 15 | finite max err 7.9·10⁻⁴⁸; radial errors ≤ 1.4·10⁻³ at m²t = 0.01 |

---

## 6. Remarks

1. **Exponential decay of B(z; q) on bounded arcs (*Update 27 Dec 2026: proved in `docs/addendum-v284.md`, Lemmas P399–P400, Theorem 327, Corollary 153*).** Theorem 247 (b) proves B(z; ζe^{−t}) = O(t) → 0 on a₀ < |α| ≤ ½. Numerically (Check 2b), |B(z; ζe^{−t})| actually decays exponentially at the saddle rate e^{Φ\*(|α|)/(m²t)} (e.g. at h/m = 1/3, a = 0.10, |B| drops from 3.4·10⁻¹² to 4.3·10⁻²⁴ when t halves; at α = ½, z³ = −1, from 2.7·10⁻³⁵ to 7.2·10⁻⁷¹). Proving this exponential bound for general z requires extending Lemma P300 (b) of v231 to Re x < 0 so Lemma P301 can be applied bilaterally with no vertical segments — carried out in `docs/addendum-v284.md`.
2. **Same universal formula at z = 1, ζ.** Notice that 1/(1 − 2z^m) evaluated at z^m = 1 is −1, which matches −(ψ₁)_{[m]}(ζ) and −(ψ₀)_{[m]}(ζ) in Theorem 248 (a). Thus the antiquantum constant 1/(1 − 2z^m) unifies the bounded arcs a₀ < |α| ≤ ½ (Theorem 247) and the zero-amplitude cusps at z = 1, q (Theorem 248).
3. **Literature.** Folsom and Metacarpa (*Antiquantum q-series identities and mock theta functions*, arXiv:2507.03824v2) establish antiquantum truncation identities for Ramanujan's third-order mock theta functions only. Radial limits of mock-minus-modular combinations for all of Ramanujan's fifth-order functions are in Bajpai–Kimport–Liang–Ma–Ricci (*Bilateral series and Ramanujan's radial limits*, Proc. Amer. Math. Soc. 143 (2015), arXiv:2202.12141; read on 18 Dec 2026 by Claude Fable 5.2, see line 5 and `docs/library.md`): Theorem 248 and Corollary 101 are their limits at the cusps where the bilateral modular form vanishes, whereas the one-parameter continuum of antiquantum identities on every bounded arc of |z| = 1 (Theorem 247) is specific to the z-family of this repository.
4. **For a second-instance check.** Points worth checking by hand: (i) in Lemma P314 (b), the two-branch domination with |z| ≥ 1 and threshold e^{−Jm²t} = ½, plus the split at N₀ = ⌊t^{−1/3}⌋ for the O(t) error; (ii) in Theorem 247, the orientation of the vertical segment of Γ(−η₋) (downwards from ½ to ½ − i∞, giving −e^{λ/2}/(λ − 2πik)) and the convergence condition α ≤ ½ < 1 ≤ k; (iii) in Lemma P315 (c), the effective parameter M′²t_eff = 2m²t at x′ = −1/(2x + 1), the cancellation of 2 and |M′| in the prefactor (π/(mt))^{1/2}, and the congruence 2h·d′ ≡ 1 (mod 5) for the lower row of Sγ′.

---

## 7. Open

1. ~~Prove the observed exponential bound B(z; ζe^{−t}) = O(t^{−1/2}e^{Φ\*(|α|)/(m²t)}) on bounded arcs a₀ < |α| ≤ ½ (Remark 1)~~ *(proved in `docs/addendum-v284.md`, Theorem 327 & Corollary 153)*, and ~~check whether the fixed-z function F(ζ; ζe^{−t}) at 5 | m, h ≡ ±1 (mod 5) (v234 §6 item 3) is bounded or grows subleadingly~~ *(proved in `docs/addendum-v237.md` Theorem 249 & `docs/addendum-v241.md` Theorem 258)*.
2. Independent second-instance check of Lemmas P314, P315, Theorems 247, 248, and Corollary 101.

## Scripts

`psi_star/v236/`: `antiquantum.py` (7.0 seconds; `mpmath`) with `run_log.txt` (5 checks, all passed) and `README.md`.
