# Mock theta search: addendum v71 (how fast the known solutions grow at R = +1 and R = −1: exact rates on the radii)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the two numerical observations of stress test round 7 (its items 1.9 and 1.15; report `docs/psi-star-stress-test-v7.md`, on the branch `stress-test-v7` at the time of writing) and open item 2 of `addendum-v67.md` §5. Result: for W, 𝔪(−R), ω(−R), φ₀ and φ₁ the exponential rate of growth on both radii is determined and proved (Theorem 62). In particular W grows like e^{(π²/20)/ε} at R = −1 and like ¼|ρ₊| at R = +1, as measured. Scripts and output are in `psi_star/v71/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v71/check_v70_71.py`, own code: Rogers–Ramanujan, η, E₂, the pair of Theorem 59, the series of Theorem 62 implemented from the text; nothing from `psi_star/v57`–`v71`; a spot check, 30 digits). Theorem 62: 𝔪(−R)/(−¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}) = 0.99999698 at ε = 0.1 (the stated error e^{−π²/(8ε)} = 4·10⁻⁶) and 1 to 10 digits at ε = 0.05; s₀(−e^{−ε})/e^{π²/(20ε)} = 0.5744, 0.5794 at ε = 0.05, 0.025, approaching the stated √2·ϕ/5^{1/4} = 0.5845 (s₀ from its definition in v57). Not checked: the rates for ω and φ₀, Lemma P34, part (f); the proofs not read.

**Independent check, complete** (Claude Opus, 14 Dec 2026, `psi_star/v71/check_v71_full.py`, 30 digits, own code from the notation section; N₂ by quadrature; s^h and Z as in my check of v67; nothing from `radial_rates.py`). This time the proofs were read line by line; no gap. **Lemma P34**: the three dilogarithm values (10⁻³¹); the maxima of Φ in the cases (i), (ii), (iii) found numerically at the stated ξ\* with the values π²/20, π²/12, π²/120; for the sums of (a), (d), (e) at ε = 0.1 … 0.0125, log(Σ/e^{Φ\*/ε})/log(1/ε) stays near −0.02, 0.47, 0.6 and Σ/max term grows like a power of 1/ε, as the lemma says. **Lemma P35**: (i) |N₂| ≤ 1 at four u (0.54 to 0.96); (ii) with c(u) = (−iu)^{−1/2} and (iii) at three u (≤ 2.4·10⁻³¹). **Theorem 62**, the parts left out on 30 Nov: (a) the second form of s₀(−p) agrees with the definition, 1 − p^{M−1} ≤ c_M ≤ 1 for M < 80, 0 < W − s₀ < 1; (c) 0 < 𝔪(q) < 1; (d) ω(e^{−ε}) against ½e^{2ε/3}(π/ε)^{1/2}e^{π²/(12ε)}: 0.99991, 0.99999998, 1, and 0 < ω(−e^{−ε}) ≈ 0.34 below the bound; (e) φ₀, φ₁ against the leading terms of Remark 1: 0.944 … 0.9965 and 0.852 … 0.984 at ε = 0.1 … 0.025; (f) [W + (3 − 2Z + Z²)s^h]/ρ₊ = 3.24954, 3.25005, 3.24999999 at ε = 0.4, 0.2, 0.1, as in the table. No slips of mine in the mathematics.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **derivation** (an argument that is not made rigorous), **classical**.

Notation of v57, v64, v66, v67. ε > 0 and R = e^{−ε} or R = −e^{−ε}; so ε = log(1/|R|). ϕ = (√5 − 1)/2 = 0.618…: the reciprocal of the golden ratio (1 + √5)/2, not the golden ratio itself. For R = e^{−ε}: u = iε/π, P = e^{−π²/ε}, c(u) = (π/ε)^{1/2}, ρ₊ = −(π/ε)^{1/2}·e^{−ε/6}·e^{π²/(6ε)}. s₀(R) = −Σ_{n≥0} ε_n·R^{−n(n+1)/2}·Σ_{m>n} R^{m²}/(R²;R²)_m with the signs ε = (+, +, −, −) of period 4; 𝔪(q) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4(−q;q)²∞(q;q)∞); W = s₀ + (−R;R²)∞·𝔪(−R) (v67); ω(q) = Σ q^{2n(n+1)}/(q;q²)²_{n+1}; φ₀(r) = Σ r^{n²}(−r;r²)ₙ, φ₁(r) = Σ r^{(n+1)²}(−r;r²)ₙ. N₂(u) = √2·∫_ℝ e^{2πiux²}·cosh(πx)/cosh(2πx) dx (v66). Li₂ is the dilogarithm. c, C, κ are positive constants, not the same at each place.

---

## 0. Summary

1. **Theorem 62 (proved; parts (b), (c), (f) given Theorem 51 of v66, (f) also Theorem 53 of v67).** As ε → 0:

   | function | at R = e^{−ε} (R → +1) | at R = −e^{−ε} (R → −1) | threshold of v67–v69 (at R = −1) |
   |---|---|---|---|
   | W | ¼ρ₊·(1 + O(e^{−1.1/ε})): rate π²/6 | s₀ + θ, 0 < θ < 1, and s₀ = e^{π²/(20ε)} up to powers of ε: rate π²/20 | 5π²/12 |
   | 𝔪(−R) | −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}·(1 + O(e^{−π²/(8ε)})): rate π²/8 | between 0 and 1: rate 0 | π²/2 |
   | ω(−R) | between 0 and 1 + (π/(8ε))^{1/2}: rate 0 | e^{π²/(12ε)} up to powers of ε: rate π²/12 | 25π²/12 |
   | φ₀(R), φ₁(R) | e^{π²/(120ε)} up to powers of ε: rate π²/120 | limits 1 and −1 (Theorem 61): rate 0 | π²/30 |

   "Up to powers of ε" means between c·ε^κ and C·ε^{−κ} times the exponential.
2. **The observations of round 7.** Its item 1.9, |W(e^{−ε})| = ¼|ρ₊| to 12 digits, is part (b). Its item 1.15, W ≈ 0.58·e^{π/(20y)} at R = −e^{−πy}, is part (a) for the rate; the constant is √2·ϕ/5^{1/4} = 0.584500 with ϕ = (√5 − 1)/2 (derivation by the saddle point; verified: the quotient is 0.9956 at ε = 0.0125; proved in v74, Theorem 69 (a)). Its rates 1.27 for 𝔪(−R) and 0.13 for φ₀, measured at finite ε, belong to the exact rates π²/8 = 1.234 and π²/120 = 0.082; its guess π²/12 for ω is right.
3. **At R = +1 all solutions grow alike.** For every solution W₁ = W + E(Z)s^h of Theorem 53: W₁(e^{−ε})/ρ₊ → ¼ + E(0) (part (f)). The growth at +1 is the multiplier of the law and does not select W; only the cusp R = −1 does.
4. **How.** At R = +1 the law itself gives the growth (Theorem 51 for 𝔪, and a decomposition of W that follows from it). At R = −1, and for ω and φ₀ at the point where they grow, all terms of the series are positive, and the rate is the maximum of a function built from the dilogarithm (Lemma P34): π²/20, π²/12, π²/120 are the values for the matrices A = ½, 1 and for (−r;r²)ₙ.

---

## 1. Sums of positive terms

**Lemma P34 (proved).** Let a > 0, b real, β > 0, 0 < α ≤ β, m ∈ {0, 1}, and let g: (0, ∞) → (0, ∞) be decreasing with ∫₀^∞ g < ∞ and g(s) ≤ C₀(1 + log(1/s)) for s ≤ 1. Put G(ξ) = ∫₀^ξ g, Φ(ξ) = −aξ² + G(βξ)/β, and let Φ\* = Φ(ξ\*) be the maximum of Φ on ξ ≥ 0. For 0 < ε ≤ ε₀ and n ≥ 0 let

  T_n = exp(−aεn² − bεn + Σ_{k=0}^{n−1+m} g((α + kβ)ε)).

Then c·ε^κ·e^{Φ\*/ε} ≤ T_{n\*} ≤ Σ_n T_n ≤ C·ε^{−κ}·e^{Φ\*/ε}, where n\* = ⌊ξ\*/ε⌋.

*Proof.* g decreases, so for N ≥ 1: Σ_{k=0}^{N−1} g((α + kβ)ε) ≤ g(αε) + (βε)^{−1}∫_{αε}^{(α+(N−1)β)ε} g ≤ g(αε) + G(Nβε)/(βε), and ≥ (βε)^{−1}∫_{αε}^{(α+Nβ)ε} g ≥ [G(Nβε) − G(αε)]/(βε). Also 0 ≤ G((n + 1)βε) − G(nβε) ≤ G(βε), and G(s) ≤ C₀s(2 + log(1/s)) for s ≤ 1. So for all n

  |log T_n − Φ(nε)/ε| ≤ |b|nε + C₁(1 + log(1/ε)).

Upper bound: Φ ≤ Φ\* and Φ(ξ) ≤ G(∞)/β − aξ². Choose ξ₁ ≥ 4|b|/a with aξ₁²/2 ≥ G(∞)/β. For nε ≥ ξ₁: aεn² − |b|εn ≥ ¾aεn² ≥ aξ₁²/(2ε) + aξ₁n/4, so T_n ≤ C·ε^{−C₁}e^{−aξ₁n/4}; these add up to at most C·ε^{−C₁}. For nε < ξ₁ there are at most ξ₁/ε + 1 terms, each at most C·ε^{−C₁}e^{Φ\*/ε}. And Φ\* ≥ Φ(0) = 0. Lower bound: ξ\* − ε < n\*ε ≤ ξ\*, and Φ(ξ\*) − Φ(n\*ε) ≤ ∫_{n\*ε}^{ξ\*} g(βξ) dξ ≤ G(βε)/β ≤ C·ε(1 + log(1/ε)). ∎

**The three cases (classical values of the dilogarithm: Li₂(ϕ²) = π²/15 − log²ϕ, Li₂(−ϕ) = −π²/15 + ½log²ϕ, Li₂(½) = π²/12 − ½log²2).**

- (i) g(s) = −log(1 − e^{−s}), G(ξ) = π²/6 − Li₂(e^{−ξ}); a = ½, α = β = 2: Φ(ξ) = −ξ²/2 + [π²/6 − Li₂(e^{−2ξ})]/2. Φ′ = −ξ − log(1 − e^{−2ξ}) vanishes at e^{−ξ} = ϕ, and Φ\* = −½log²ϕ + ½[π²/6 − π²/15 + log²ϕ] = π²/20.
- (ii) g(s) = −2log(1 − e^{−s}); a = 2, α = 1, β = 2: Φ(ξ) = −2ξ² + π²/6 − Li₂(e^{−2ξ}), maximal at e^{−2ξ} = ½, Φ\* = π²/12.
- (iii) g(s) = log(1 + e^{−s}), G(ξ) = π²/12 + Li₂(−e^{−ξ}); a = 1, α = 1, β = 2: Φ(ξ) = −ξ² + [π²/12 + Li₂(−e^{−2ξ})]/2. Φ′ = −2ξ + log(1 + e^{−2ξ}) vanishes at e^{−2ξ} = ϕ, and Φ\* = −¼log²ϕ + ½[π²/12 − π²/15 + ½log²ϕ] = π²/120.

In (i) and (ii), g(s) ≤ 2log(2/s) for s ≤ 1, since 1 − e^{−s} ≥ s/2.

## 2. The law at R = +1

**Lemma P35 (proved, given Theorem 51 of v66 and Weber's 𝔣(−1/u) = 𝔣(u)).** For Im u > 0, R = e^{πiu}, P = e^{−πi/u}:

- (i) |N₂(u)| ≤ 1.
- (ii) 𝔪(−R) = R^{1/8}·N₂(u) − c(u)·(R/P)^{1/8}·𝔪(−P).
- (iii) W(R) = ρ₊·(−P;P²)∞·𝔪(−P) + s₀(R) + (−R;R²)∞·R^{1/8}·N₂(u).

*Proof.* (i) |e^{2πiux²}| ≤ 1 and ∫_ℝ cosh(πx)/cosh(2πx) dx = 1/√2. (ii) is Theorem 51. (iii) (−R;R²)∞ = R^{1/24}𝔣(u) = R^{1/24}𝔣(−1/u) = (R/P)^{1/24}(−P;P²)∞. Multiply (ii) with it: the last term becomes −c(u)(R/P)^{1/6}(−P;P²)∞𝔪(−P), and ρ₊ = −c(u)(R/P)^{1/6}. ∎

## 3. The rates

**Theorem 62.** Let 0 < ε ≤ ε₀.

- (a) (proved) At R = −e^{−ε}: s₀(R) > 0, W(R) = s₀(R) + θ with 0 < θ < 1, and c·ε^κ·e^{π²/(20ε)} ≤ s₀(R) ≤ C·ε^{−κ}·e^{π²/(20ε)}.
- (b) (proved, given Theorem 51) At R = e^{−ε}: W(R) = ¼ρ₊·(1 + δ) with |δ| ≤ C·e^{−1.1/ε}.
- (c) (proved; the first part given Theorem 51) 𝔪(−e^{−ε}) = −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}·(1 + δ) with |δ| ≤ C·e^{−π²/(8ε)}; and 0 < 𝔪(q) < 1 for 0 < q < 1.
- (d) (proved) c·ε^κ·e^{π²/(12ε)} ≤ ω(e^{−ε}) ≤ C·ε^{−κ}·e^{π²/(12ε)}; and 0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}.
- (e) (proved) φ₀(e^{−ε}) and φ₁(e^{−ε}) lie between c·ε^κ·e^{π²/(120ε)} and C·ε^{−κ}·e^{π²/(120ε)}.
- (f) (proved, given Theorem 51 and Theorem 53 of v67) For W₁ = W + E(Z)·s^h with E entire: W₁(e^{−ε})/ρ₊ → ¼ + E(0).

*Proof.* (c), second part. (−q;q)²∞(q;q)∞ = (q²;q²)∞/(q;q²)∞ = ψ(q) = Σ_{n≥0} q^{n(n+1)/2} (Gauss). So 4ψ(q)𝔪(q) = 1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ), which for 0 < q < 1 is positive and smaller than 1 + 4(ψ(q) − 1).

(a) Put p = e^{−ε}, so R = −p. The signs combine to (−1)ⁿ: s₀(−p) = −Σ_{M≥1} (−1)^M p^{M²}σ_M/(p²;p²)_M with σ_M = Σ_{n<M} (−1)ⁿp^{−n(n+1)/2}. With n = M − 1 − j:

  s₀(−p) = Σ_{M≥1} c_M·p^{M(M+1)/2}/(p²;p²)_M,  c_M = Σ_{j=0}^{M−1} (−1)^j·p^{jM − j(j+1)/2}.

The exponents jM − j(j+1)/2 increase with j (by M − j − 1 ≥ 1), so c_M is an alternating sum of decreasing terms: 1 − p^{M−1} ≤ c_M ≤ 1. The terms T_M = p^{M(M+1)/2}/(p²;p²)_M are those of Lemma P34, case (i), with b = ½, m = 0 (the factors are 1 − e^{−2kε}, k = 1 … M). So s₀(−p) ≤ Σ T_M ≤ C·ε^{−κ}e^{π²/(20ε)}, and s₀(−p) ≥ c_{n\*}T_{n\*} with c_{n\*} ≥ 1 − e^{−(n\*−1)ε} ≥ 1 − ϕ·e^{2ε} ≥ 1/5 for ε ≤ 1/10 (e^{−ξ\*} = ϕ). Finally W(−p) − s₀(−p) = (p;p²)∞·𝔪(p), between 0 and 1 by (c).

(b) Lemma P35 (iii) at u = iε/π. (−P;P²)∞𝔪(−P) is a power series in P with the value ¼ at P = 0, and P = e^{−π²/ε}. |σ_M| ≤ M·R^{−M(M−1)/2} and M ≤ ε^{−1}e^{εM}, so |s₀(R)| ≤ ε^{−1}Σ_M e^{εM}R^{M(M+1)/2}/(R²;R²)_M ≤ C·ε^{−κ}e^{π²/(20ε)} by Lemma P34, case (i), with b = −½. (−R;R²)∞ ≤ exp(Σ_k R^{2k+1}) = exp(1/(2 sinh ε)) ≤ e^{1/(2ε)}, and |R^{1/8}N₂| ≤ 1. And |ρ₊| ≥ c·e^{π²/(6ε)}; π²/6 − max(π²/20, ½) > 1.1.

(c), first part. Lemma P35 (ii), (i) at u = iε/π: c(u)(R/P)^{1/8} = (π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}, 𝔪(−P) = ¼ + O(P).

(d) The terms q^{2n(n+1)}/(q;q²)²_{n+1} at q = e^{−ε} are those of Lemma P34, case (ii), with b = 2, m = 1 (the factors are 1 − e^{−(2k+1)ε}, k = 0 … n, squared). At q = −e^{−ε} the terms are e^{−2εn(n+1)}/(−e^{−ε};e^{−2ε})²_{n+1}, positive and at most e^{−2εn²}; Σ_{n≥0} e^{−2εn²} ≤ 1 + ½(π/(2ε))^{1/2}.

(e) The terms r^{n²}(−r;r²)ₙ of φ₀ at r = e^{−ε} are those of Lemma P34, case (iii), with b = 0, m = 0; those of φ₁/r have b = 2.

(f) Z(R) = Z(P) and s^h(R) = ρ₊·s^h(P) (Lemmas P25, P26 of v67). As ε → 0, P → 0, Z(P) → 0, s^h(P) → 1. With (b). ∎

*Remarks.*

1. **Constants (verified; the first is a derivation here and is proved in v74, Theorem 69 (a), given the theorems on the integrals).** W(−e^{−ε})·e^{−π²/(20ε)} → √2·ϕ/5^{1/4} = ((3 − √5)/√5)^{1/2} = 0.584500…. This limit is proved in v74 (Theorem 69 (a) there, given the theorems on the integrals), together with the complete asymptotic series W(−e^{−ε}) ~ (√2ϕ/5^{1/4})e^{π²/(20ε)}(1 + (3/5 − 17√5/40)ε + …), whose coefficients lie in ℚ(√5) (added 1 Dec 2026). Derivation: at the saddle x = p^{2M} = ϕ², the term T_M is (ε/π)^{1/2}(1 − x)^{−1/2}x^{1/4}e^{Φ/ε} to leading order, c_M → 1/(1 + x^{1/2}), and the Gaussian sum over M gives x^{1/4}/((1 + x^{1/2})·((1 + x)/2)^{1/2}). Also ω(e^{−ε}) = ½e^{2ε/3}(π/ε)^{1/2}e^{π²/(12ε)}·(1 + o(1)) (10 digits at ε = 0.025; this is what (W3) gives), φ₀(e^{−ε}) ≈ (2s₂/√5)(π/ε)^{1/2}e^{π²/(120ε)} and φ₁(e^{−ε}) ≈ (2s₁/√5)(π/ε)^{1/2}e^{π²/(120ε)} (what Theorem 28 of v36 gives; quotients 0.9998 and 0.9948 at ε = 0.0125). Seen: 𝔪(e^{−ε}) → ½, ω(−e^{−ε}) → ⅓.
2. **The cusp 1.** With R = −e^{−ε} we have u = 1 − 1/w, w = iπ/ε, q_w = e^{2πiw} = e^{−2π²/ε}. So W is of the size |q_w|^{−1/40} there, against |q_w|^{−5/24} for s^h (Lemma P28 of v67). W is not q_w^{−1/40} times a power series in q_w: the quotient W·e^{−π²/(20ε)} has an expansion in powers of ε, 1 − 0.350ε + … times the constant (v72). The law at this cusp is treated in v72 (Observations S3, E there; verified, not proved): the cusp 1 is the point Q = 0 of the law of ψ₁\*, ψ₀\* below the axis, and W(−P) = (2/κ₊)·[X(Q) − n₊(x)] with an explicit power series X and a component n₊ of two kernel integrals (added 1 Dec 2026).
3. **The bound of Theorem 58 (a)** of v69 has the rate (log 2)²/4 = 0.120; the exact rate of φ₀, φ₁ at r → +1 is π²/120 = 0.082, and at r → −1 it is 0 (Theorem 61).
4. **(f).** A solution with E(0) = −¼ grows more slowly at R = +1 than W. So W is not the solution of slowest growth everywhere; it is the one of slowest growth at R = −1 (Theorem 54).

*The exponent in (b)* (added 1 Dec 2026, after round 8 of the stress test). Theorem 62 (b) holds, but its exponent 1.1 is not sharp (`docs/psi-star-stress-test-v8.md`, item 2.2: δ decays like e^{−c/ε} with c ≈ π²/6). Reproduced here (`psi_star/v71/sharp_b.py`, 60 digits; **verified**, not proved): in Lemma P35 (iii) the two terms s₀(R) and (−R;R²)∞R^{1/8}N₂(u) are each of size e^{π²/(24ε)} (s₀(e^{−ε}) ≈ −e^{π²/(24ε)}, N₂ → 1), and their sum c(ε) stays bounded and oscillates: c = −0.767, 0.487, −0.481, 0.805, −0.091, 0.765, −0.780 at ε = 0.2, 0.1, 0.05, 0.04, 0.03, 0.02, 0.015. So W(e^{−ε}) = ¼ρ₊ + c(ε) + O(ρ₊P) and δ = c(ε)/(¼ρ₊) is of the size ε^{1/2}e^{−π²/(6ε)}: 4.7·10⁻³⁷ at ε = 0.02, as in round 8. The proof of (b) bounds the two terms separately, which is where 1.1 comes from. With W(P) = ¼ + O(P), c(ε) is 2n₊ of v59 §0 item 3 up to O(ρ₊P): the statement that the free component of the kernel integrals stays bounded on the positive imaginary axis. A proof, and the frequency of the oscillation, are open.

## 4. Numerics

`psi_star/v71/radial_rates.py`, 30 digits.

| statement | result |
|---|---|
| the three dilogarithm values; the maxima of Φ in the cases (i), (ii), (iii) | below 10⁻³¹; π²/20, π²/12, π²/120 to 30 digits |
| (a): ε·log W(−e^{−ε}) at ε = 0.4 … 0.0125 | 0.226, 0.373, 0.436, 0.466, 0.480, 0.487 (π²/20 = 0.4935) |
| W(−e^{−ε})/(√2ϕ5^{−1/4}e^{π²/(20ε)}), ϕ = (√5 − 1)/2 | 0.876, 0.934, 0.966, 0.983, 0.9913, 0.9956 |
| W − s₀ at R = −e^{−ε}; the two forms of s₀(−p) | 0.081 … 2·10⁻²⁹, in (0, 1); agree to 5·10⁻³¹ |
| Theorem 51 and Lemma P35 (iii) at three u; \|N₂\| | below 6·10⁻³¹; 0.60 … 0.79 |
| (b): \|W(e^{−ε})\|/(¼\|ρ₊\|) − 1 at ε = 0.4, 0.2, 0.1, 0.05 | −1.8·10⁻³, 2.1·10⁻⁴, −2.5·10⁻⁸, 1.3·10⁻¹⁵ |
| (c): \|𝔪(−e^{−ε})\| against the leading term; 𝔪(p) at p = 0.5 … 0.999 | −5.8·10⁻², −2.0·10⁻³, −3.0·10⁻⁶, −9.5·10⁻¹²; 0.425 … 0.49987 |
| (d): ε·log ω(e^{−ε}) at ε = 0.2 … 0.0125; ω against ½e^{2ε/3}(π/ε)^{1/2}e^{π²/(12ε)} | 0.984 … 0.848 (π²/12 = 0.822); 0.9926, 0.99991, 0.99999998, 1, 1 |
| (d): ω(−e^{−ε}) | 0.365 … 0.335, below the bound |
| (e): ε·log φ₀, ε·log φ₁ at ε = 0.2 … 0.0125; against the leading terms | 0.307 … 0.115, 0.166 … 0.109 (π²/120 = 0.082); 0.910 … 0.9998, 0.730 … 0.9948 |
| (f): [W + (3 − 2Z + Z²)s^h]/ρ₊ at ε = 0.4, 0.2, 0.1 | 3.24954, 3.25005, 3.24999999 (¼ + E(0) = 3.25) |

The slow approach of ε·log to the rates is the power of ε and the constant; the quotients against the leading terms show the rates directly.

## 5. Open items

1. An independent check of v70, v71.
2. The constant √2ϕ/5^{1/4} of W at R = −1 rigorously, and the expansion of W at the cusp 1 (Remark 2). The constant: done in v74 (Theorem 69 (a), given the theorems on the integrals), with the complete asymptotic series (Remark 1 of §3). The expansion at the cusp 1: treated in v72 (Observations S3, E; verified, not proved); W is not q_w^{−1/40} times a power series in q_w (Remark 2 of §3).
3. The growth off the radii and at other roots of unity (round 7 sampled eight boundary points and found nothing larger than at ±1).
4. Unchanged: seventh and tenth order; ψ₁\*.

Also open (added 1 Dec 2026): a proof of the sharper exponent in Theorem 62 (b), and the frequency of the oscillation; see the paragraph on the exponent in (b) at the end of §3.

## Scripts

`psi_star/v71/radial_rates.py`, `run_log.txt` (complete output), `README.md`.
