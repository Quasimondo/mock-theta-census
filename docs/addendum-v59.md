# Mock theta search: addendum v59 (Observations S1, S2 of v57 reduced to five power-series identities in one variable)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v58.md` §4: prove Observations S1, S2 of v57 (the rigid and the free half of the sign-twist law below the axis). Result: not a proof, a reduction. The two observations follow from Theorem 38, three transformation formulas from the literature, and five identities between power series in one variable, which hold to order 600. Scripts and output are in `psi_star/v59/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v59/check_v59.py`, own code: integer power series, own series for 𝔑, θ_j, ψ_j, S[·], the tails 𝔱, s₀ and McIntosh's μ, A, B, own quadrature; nothing from `psi_star/v57`–`v59`; a spot check). Exact as power series to t³⁰⁰: all five identities of §0 item 2, (P), (I1) (both), (I2) (both components), (I3), (I4); (I4) needs B to order 2N + 1 for B_o to order N, which explains the order 299 of §4 line a. The first terms of the bracket in H₀ (Lemma P13), 1 − 8R − 21R² − 56R³ − 119R⁴, agree. Lemma P12 by quadrature for j = 0, 1, 2 at τ = 0.3 − 0.8i (4·10⁻⁴²) and τ = −1.1 − 0.5i (10⁻²⁴, cancellation at j = 2), with R^α = e^{−πiατ} as in the notation; with the principal power of R instead the lemma fails for |Re τ| > 1, so the convention matters there. (Correction, 30 Nov 2026: the same holds for powers of P = e^{πi/τ} as soon as |Re(1/τ)| > 1, e.g. at τ = 0.5 − 0.05i; round 6b found the eigen-relation off by 1.0 or 1.73 at such points with principal powers. So the convention matters for |Re τ| > 1 or |Re(1/τ)| > 1, which includes points near 0 with small Re τ.) Not checked here: Theorems 40, 41, Proposition T′, Lemma P13 beyond its first terms, and the reduction of §3 itself.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v59/check_further_v57_59.py`, N and M from my `psi_star/v39/check_v39.py`; 20 digits):* at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.3 − 0.6i, 0.15 − 0.35i: **Proposition T′** M·V₋(P) = ρ₋·V₋(R) (≤ 6·10⁻²⁰); **Theorem 40**, N against ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P;P²)∞ + i·R^{1/4}·C(P)·𝐪₁(R)} with μ(½;τ) by quadrature and all sums typed in from §1 (≤ 6·10⁻²¹ relative); **Theorem 41**, the components n₋ = ½[𝔱(R) − ρ₋𝔱(P)] and n₊ = ½[W(R) − ρ₊W(P)] of N, with W = s₀ + (−t;t²)∞·m(1, −t, −1) and Zwegers' m in its defining form (≤ 6·10⁻²¹). The proofs of Proposition T′ (steps 3–5), Theorem 40 (the insertion into Theorem 38) and Theorem 41 (the bookkeeping of both components) were read; no gap. My slip: a helper of mine named pinf shadowed the pinf of check_v34_36.py (a product Π(1 + aq^k) used inside Φ_b), so the first run had a wrong N, M and failed everywhere, including Proposition T of v39; renamed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named statements, which have their own labels), **verified** (exact power series to the stated order, or numerics to the stated precision; no proof), **literature (as read)**: the three formulas quoted in McIntosh's paper, read through an automatic extraction of the PDF and checked numerically in v58 (§3 line b there).

Notation of v57, v58. Im τ < 0; R = e^{−πiτ}, P = e^{πi/τ} (the R̃ of v57), fractional powers R^α = e^{−πiατ}, P^α = e^{πiα/τ}; c = c(τ) = e^{πi/4}·τ^{−1/2}, so (iτ)^{−1/2} = −i·c; ν·b = i·R^{−1/24}·P^{1/24}; ρ₊ = i·c·(R/P)^{1/6}, ρ₋ = c·(R/P)^{1/6}. u = −τ, 𝔣(u) = R^{−1/24}(−R;R²)∞ = P^{−1/24}(−P;P²)∞ (Weber's function, invariant under u → −1/u). ε = (+, +, −, −), ε′ = (+, −, −, +); for a variable t:

- A₁, B₁ = Σ ε_m, ε′_m·t^{m(m+1)/2}/(t²;t²)_m; A₀, B₀ = Σ ε′_m, ε_m·t^{m(m−1)/2}/(t²;t²)_m; V₊ = (A₁, t·A₀)ᵀ, V₋ = (B₁, −t·B₀)ᵀ;
- 𝔑(v) = Σ_j (−1)ʲ t^{2j²} vʲ/(t²;t²)ⱼ (so 𝔑(t), 𝔑(t³) are the N_Q(−R), N_Q(−R³) of v57 at t = R); φ = Σ_{n∈ℤ} t^{n²};
- partial sums: θ_j = Σ_{|n|≤j} t^{−n²}, ψ_j = Σ_{n=0}^{j} (−1)ⁿ t^{−n(n+1)} (ψ₋₁ = 0);
- for a sequence g: S[g] = Σ_{k≥0} (−1)ᵏ t^{2k²+3k+1}·g_k/((t²;t²)ₖ(1 + t^{2k+1})). With the ρₖ = ρₖ(−1) of Theorem 38: S[g] = (t²;t²)∞·Σ_k ρₖ·t^{k²}·g_k;
- the tails 𝔱 = 𝔗_{ε′} and s₀ = 𝔗_ε of v57 §2 (the function t(R) of v57 is 𝔱(R); the letter t is the variable here); μ, A, B McIntosh's second-order functions (v58), B(x) = B_e(x²) + x·B_o(x²); y = ¼μ(−t) − A(t), W = s₀ + (−t;t²)∞·y.

The Mordell integral of v55: μ(c) = μ(c; τ) = ∫_ℝ e^{−πiτs²+2πcs}/(1 + e^{2πs}) ds; μ(½; τ) = ∫₀^∞ e^{−πiτs²}/cosh(πs) ds.

---

## 0. Summary

1. **The kernel integrals at the fixed point in closed form (Theorem 40; proved, given Theorem 38).** N = ν·b·{ Λ·𝐧(R) − i·𝐪₀(R)/(−P;P²)∞ + i·R^{1/4}·C(P)·𝐪₁(R) } with three explicit vectors of single sums in R (𝔑-type sums weighted by 1, by ψ_j and by θ_j), the P-series C(P) = −i·P^{−1/4}·S_P[1]/(P²;P²)∞, and a scalar Λ that contains the only transcendental piece, μ(½; τ). The second Mordell integral of v57, μ(τ/2), is elementary (Lemma P12).
2. **The five identities (verified as exact power series to t⁶⁰⁰; (I4) to t²⁹⁹; proved since in v60, v61, v64, the last with three formulas of the literature).**
   - (P) A₁ = (−t;t²)∞·𝔑(t), A₀ = −t·(−t;t²)∞·𝔑(t³) (the two product formulas of v57);
   - (I1) Σ_j (−1)ʲ t^{2j²+j}·θ_j/(t²;t²)ⱼ = φ·B₁/(−t;t²)∞ and Σ_j (−1)ʲ t^{2j²+3j+1}·θ_{j+1}/(t²;t²)ⱼ = φ·B₀/(−t;t²)∞;
   - (I2) (−Σ_j (−1)ʲ t^{2j²+j}·ψ_{j−1}/(t²;t²)ⱼ, t²·Σ_j (−1)ʲ t^{2j²+3j}·ψ_j/(t²;t²)ⱼ)ᵀ = ½·[S[θ]/(t²;t²)∞]·V₊ + ½·𝔱(t)·(−t;t²)∞·V₋;
   - (I3) Σ_k (−1)ᵏ t^{2k²+3k+1}/((t²;t²)ₖ(1 + t^{2k+1})) = −𝔱(t)/(−t;t²)∞;
   - (I4) 4·(−t;t²)²∞·Ω = μ(t²) − 4A(−t²) − 4t·B_o(t), where Ω = W − S[θ]/((−t;t²)∞(t²;t²)∞).

   All five are proved later, in v60, v61 and v64 (see §5 item 1).
3. **Theorem 41 (proved, given Theorem 38, the identities of item 2 (proved since in v60, v61, v64, the last with three formulas of the literature), and the formulas (L), (L1), (L3) quoted by McIntosh).** For Im τ < 0

     n₋ = ½·[𝔱(R) − ρ₋·𝔱(P)],  n₊ = ½·[W(R) − ρ₊·W(P)],

   that is N = G(R) − M·G(P) with the q-series vector G of v58. Observations S1 and S2 of v57 follow (S1 with the second eigen-relation, item 4).
4. **The second eigen-relation is proved (Proposition T′; given Theorem 20 of v30, as Proposition T).** M·V₋(P) = ρ₋·V₋(R).
5. **A second mock theta function is behind the Mordell integral μ(½; τ) (Lemma P13; proved, given (L1), (L3)).** μ(½; τ) = H₀(τ) − i·c·H₀(−1/τ) with H₀ = ⅛·R^{−1/4}·[μ(R²) − 4A(−R²) − 4R·B_o(R)] = ⅛R^{−1/4}(1 − 8R − 21R² − 56R³ − 119R⁴ − …). (I4) says that this combination of second-order functions is 4(−R;R²)²∞·Ω(R).
6. **What the reduction shows.** Each side of N = G(R) − M·G(P) is made of the same four kinds of sums, once in R and once in P: the tails 𝔱 and s₀, the ρ-sums S[1] and S[θ], and second-order mock theta functions. (I3) identifies the tail series 𝔱 with a ρ-sum; (I1), (I2) do the same for the sums that Theorem 38 produces on the R-side. The evidence for S1, S2 is now exact arithmetic to order 600 instead of three points to 23 digits; a proof needs proofs of (P), (I1)–(I4). These proofs are in v60, v61 and v64 (§5 item 1).

---

## 1. Elementary pieces

**Lemma P12 (proved).** For j ≥ 0 and Im τ < 0: μ((j + ½)τ) = ½·R^{(j+½)²}·[(iτ)^{−1/2} + i·θ_j(R)].

Proof. With α = j + ½: −πiτs² + 2πατs = −πiτ(s + iα)² − πiτα², and e^{−2πiα} = −1. So μ(ατ) = R^{α²}·∫_{ℝ+iα} g(s)/(1 − e^{2πs}) ds with g(s) = e^{−πiτs²}. Between the lines ℝ − iα and ℝ + iα the integrand has the poles s = in, |n| ≤ j, with residue −R^{−n²}/(2π); so ∫_{ℝ+iα} = ∫_{ℝ−iα} + i·θ_j. The map s → −s turns ∫_{ℝ−iα} g/(1 − e^{2πs}) into ∫_{ℝ+iα} g/(1 − e^{−2πs}), and 1/(1 − e^{2πs}) + 1/(1 − e^{−2πs}) = 1; so ∫_{ℝ+iα} + ∫_{ℝ−iα} = ∫_{ℝ+iα} g = (iτ)^{−1/2}. ∎

In particular μ(τ/2) = ½R^{1/4}·[(iτ)^{−1/2} + i]: the Mordell integral μ(τ/2) of v57 §3 is elementary. (Check: §4 line b.)

**The values at the fixed point.** (a, c₀) = (½, −τ/2) and (½ + τ, −τ/2), w̃ = −1, a₁ = (1 + τ)/2 and a₁ + τ. From the definitions of v55, v56:

- r̂₀ = −i·R^{1/4}/(−P;P²)∞ at a₁ and R times this at a₁ + τ; N_Q(1/z₁) = 𝔑(R) and 𝔑(R³);
- e^{−2πia₁(k+½)/τ} = −i·(−1)ᵏ·P^{−(k+½)}, so C(a₁) = −i·P^{−1/4}·Σ_k ρₖP^{k²} =: C(P), and C(a₁ + τ) = −C(P);
- γ(a₁ − ½ − i) = γ(τ/2 − i) = −i·c·R^{1/4}·(−1)ⁱ·P^{−i²}, so E(a₁) = −c·R^{1/4}·P^{−1/4}·Σ_{k≥1} ρₖP^{k²}·Σ_{i=1}^{k} P^{−i²}, and E(a₁ + τ) = −R²·E(a₁);
- the shift rule (M2): μ(½ + τ) = −R·μ(½) + R^{3/4}, μ(3τ/2) = R²·μ(τ/2) + i·R^{5/4};
- 𝒬₀(½), 𝒬₀(½ + τ), 𝒬₁(a₁), 𝒬₁(a₁ + τ) are double sums Σ_{j>m≥0}; summing over m first gives single sums with the weights ψ and θ: for example R^{1/4}𝒬₀(½) = Σ_j (−1)ʲR^{2j²+j}·(−ψ_{j−1})/(R²;R²)ⱼ and −i·R^{−1/4}𝒬₁(a₁) = ½·Σ_j (−1)ʲR^{2j²+j}·(θ_j − 1)/(R²;R²)ⱼ.

**Theorem 40 (proved, given Theorem 38).** For Im τ < 0

  N = ν·b·{ Λ·𝐧(R) − i·𝐪₀(R)/(−P;P²)∞ + i·R^{1/4}·C(P)·𝐪₁(R) },

- 𝐧 = (𝔑(R), −R²·𝔑(R³))ᵀ,
- 𝐪₀ = (−Σ_j (−1)ʲR^{2j²+j}ψ_{j−1}/(R²;R²)ⱼ, R²·Σ_j (−1)ʲR^{2j²+3j}ψ_j/(R²;R²)ⱼ)ᵀ,
- 𝐪₁ = ½·(Σ_j (−1)ʲR^{2j²+j}(θ_j − 1)/(R²;R²)ⱼ, −R²·Σ_j (−1)ʲR^{2j²+3j}(θ_{j+1} − 1)/(R²;R²)ⱼ)ᵀ,
- Λ = −i·R^{1/4}·μ(½; τ)/(−P;P²)∞ + ½·R^{1/4}P^{−1/4}·[S_P[1] − c·S_P[θ]]/(P²;P²)∞.

Proof. Insert the values above into Theorem 38 at the two points. The terms with μ(½), μ(τ/2) and E are multiples of 𝐧, except for the constants of the shift rule in the second component, which go into 𝐪₀ and 𝐪₁. With Lemma P12, C(P)·μ(τ/2) + E(a₁) = ½R^{1/4}P^{−1/4}·[Σ_k ρₖP^{k²} − c·Σ_k ρₖP^{k²}θ_k(P)], because ½ + Σ_{i=1}^{k} P^{−i²} = ½θ_k(P). ∎

Check: against N from Theorem 38 as coded in v57, §4 line b.

---

## 2. The second eigen-relation and the Mordell integral μ(½)

**Proposition T′ (proved, given Theorem 20 of v30).** For Im τ < 0: M(τ)·V₋(P) = ρ₋·V₋(R), ρ₋ = c(τ)·(R/P)^{1/6}.

Proof. As Proposition T of v39 §4, whose notation is used (R̃ = P): M = c₁δ·Π·M̃·𝐡·σ.

- *Step 3 for V₋.* B₁(P) = ½[(1 + i)h₋ + (1 − i)h₊], B₀(P) = ½[(1 − i)g₋ + (1 + i)g₊]. The two entries of 𝐡·σ·V₋(P) are g₊B₁ + i·h₊B₀ = ½(1 + i)(g₊h₋ + g₋h₊) = 1 + i and g₋B₁ − i·h₋B₀ = ½(1 − i)(g₊h₋ + g₋h₊) = 1 − i. So 𝐡·σ·V₋(P) = (1 + i)·(1, −i)ᵀ.
- *Step 4.* M̃·(1, −i)ᵀ = (e₁ + i·o₁, −(e₂ − i·o₂)/R)ᵀ, and term by term e₁ + i·o₁ = B₀(R), e₂ − i·o₂ = B₁(R). So Π·M̃·(1, −i)ᵀ = −V₋(R)/R.
- *Step 5.* M·V₋(P) = −(1 + i)·c₁δ·R⁻¹·V₋(R), and (1 − i)·c₁δ/R = ρ₊ (Proposition T). So the multiplier is −[(1 + i)/(1 − i)]·ρ₊ = −i·ρ₊ = ρ₋. ∎

The same computation gives A₁B₀ + A₀B₁ = g₊h₋ + g₋h₊ = 2 (Lemma W of v30), so det(V₊, V₋) = −2t.

**The formulas used (literature (as read); checked to 30 digits in v58).** For q = e^{−α}, q₁ = e^{−β}, αβ = π², with J(α) = ∫₀^∞ e^{−αx²}/cosh(αx) dx:

  (L1) q^{−1/8}μ(q) = √(8π/α)·q₁^{1/2}B(q₁) + √(2α/π)·J(α/2),  (L3) q^{−1/8}A(−q) = √(π/(2α))·q₁^{1/2}B(−q₁) − √(α/(8π))·J(α/2).

**Lemma P13 (proved, given (L1), (L3)).** For Im τ < 0:

  μ(½; τ) = H₀(τ) − i·c(τ)·H₀(−1/τ),  H₀(τ) = ⅛·R^{−1/4}·[μ(R²) − 4A(−R²) − 4R·B_o(R)].

Proof. (L1) − 4·(L3), with B(q₁) − B(−q₁) = 2q₁B_o(q₁²) and ϰ = α/2: J(ϰ) = ¼·√(π/ϰ)·e^{ϰ/4}·[μ(e^{−2ϰ}) − 4A(−e^{−2ϰ})] − (π/ϰ)·e^{−3π²/(4ϰ)}·B_o(e^{−π²/ϰ}). Both sides are holomorphic in Re ϰ > 0. At ϰ = πiτ: e^{−2ϰ} = R², e^{−π²/ϰ} = P, and J(πiτ) = (iτ)⁻¹·μ(½; −1/τ) (substitute x = πs/ϰ and turn the ray, as in Lemma P11). With X(t) = ¼t^{−1/4}[μ(t²) − 4A(−t²)] and Y(t) = t^{3/4}B_o(t) this reads μ(½; −1/τ) = (iτ)^{1/2}·X(R) − Y(P). The same at −1/τ: μ(½; τ) = −i·c·X(P) − Y(R). Mordell's reciprocity μ(½; τ) = (iτ)^{−1/2}·μ(½; −1/τ) (classical; it is Lemma P2 of v51 at c = 0 with the argument of Lemma P11 (ii)) turns the first form into μ(½; τ) = X(R) + i·c·Y(P). Half the sum of the two expressions for μ(½; τ) is the claim, with H₀ = ½[X − Y]. ∎

Check: §4 line b (the final formula, by quadrature of μ(½; τ)).

---

## 3. The reduction

**Theorem 41 (proved, given Theorem 38, (P), (I1)–(I4) (proved since in v60, v61, v64), (L1), (L3)).** For Im τ < 0, N = n₊·V₊(R) + n₋·V₋(R) with

  n₋ = ½·[𝔱(R) − ρ₋·𝔱(P)],  n₊ = ½·[W(R) − ρ₊·W(P)].

Proof. In Theorem 40 use (P): 𝐧 = V₊/(−R;R²)∞; (I1) with (P): 𝐪₁ = [φ·V₋ − V₊]/(2(−R;R²)∞); (I2) for 𝐪₀; (I3) at P: C(P) = i·P^{−1/4}·𝔱(P)/((P²;P²)∞(−P;P²)∞).

*The V₋-component.* n₋ = ν·b·{ −(i/2)·𝔱(R)·(−R;R²)∞/(−P;P²)∞ + (i/2)·R^{1/4}·C(P)·φ(R)/(−R;R²)∞ }. The first term is ½𝔱(R), because ν·b·(−R;R²)∞/(−P;P²)∞ = i·𝔣(u)/𝔣(−1/u) = i. In the second, φ(R)/(−R;R²)∞ = (R²;R²)∞(−R;R²)∞ = R^{−1/24}·η(u)·𝔣(u) and (P²;P²)∞(−P;P²)∞ = P^{−1/24}·η(−1/u)·𝔣(−1/u); η(u) = (−i/τ)^{1/2}·η(−1/u) = −i·c·η(−1/u). So the second term is −(i/2)·R^{5/24}P^{−5/24}·(R/P)^{−1/24}·(−i·c)·𝔱(P) = −½·c·(R/P)^{1/6}·𝔱(P).

*The V₊-component.* The terms with S_P[1] cancel (the one in Λ against the V₊-part of 𝐪₁). What is left is

  n₊ = R^{1/6}·𝔣(u)^{−2}·μ(½; τ) + ½·Δ(R) − ½·ρ₊·Δ(P),  Δ(t) = S[θ]/((−t;t²)∞(t²;t²)∞),

by the same bookkeeping of the powers of R and P. By (I4), H₀(τ) = ½·R^{−1/4}(−R;R²)²∞·Ω(R) = ½·R^{−1/6}·𝔣(u)²·Ω(R); with Lemma P13, R^{1/6}𝔣^{−2}·μ(½; τ) = ½Ω(R) − ½ρ₊·Ω(P). And Ω + Δ = W. ∎

**Corollary (proved, given the same and Theorem 39, Proposition T′).**

- N = G(R) − M·G(P) with G = ½𝔱·V₋ + ½W·V₊ (the vector of v58 item 3).
- S1: N + M·N′ = G − M·M′·G = (1 − E)·G = 𝔱(R)·V₋(R), since E·V_± = ±V_±.
- S2: by Theorem 39 and v57 Corollary (i), (−R;R²)∞y(R) − ρ₊·(−P;P²)∞y(P) = R^{1/8}(−R;R²)∞·k₂Π₂(τ); so n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R;R²)∞·k₂Π₂(τ).

Remarks.

- **The identities in words.** 𝔑(t) = Σ (−1)ʲt^{2j²+j}/(t²;t²)ⱼ is a Rogers–Ramanujan-type sum Σ Q^{j²}vʲ/(Q;Q)ⱼ at the half-step v = −Q^{1/2}, Q = t². (P) says it is A₁/(−t;t²)∞. Weighting its terms with the partial sums θ_j of the theta series Σ t^{−n²} gives the second solution, φ·B₁/(−t;t²)∞ (I1); weighting with the partial sums ψ_j of Σ (−1)ⁿt^{−n(n+1)} gives a mixture whose V₋-part is the tail series 𝔱 (I2). (I3) is the same statement on the other side: the ρ-sum with weight 1 is the tail series 𝔱. So 𝔱 has three descriptions: tails of Euler's series against the theta series Σ ε′_n t^{−n(n+1)/2} (its definition), a ρ-sum (I3), and the V₋-part of a ψ-weighted sum (I2).
- **(I4) has no free parameter.** Ω is built from s₀, the ρ-sum S[θ] and y; the right side from μ, A, B at t², −t², and the odd part of B. Both sides start 1 − 8t − 21t² − 56t³ − 119t⁴.
- **Two levels.** μ(½; τ) is the period integral of η(w)³ at −τ, and N₂ of v58 is that of η((w+1)/2)³. (I4) is where the two meet: y (functions of t and −t) inside Ω on the left, functions of t² and the odd part of B on the right.
- **A route to (P), (I1) that was not carried out.** Theorem 37 and Theorem 20 are two proved formulas for the entries of M. Applying both to V₋(P) and V₊(P) and projecting on V_∓(R) gives relations of the form "series in R = c·(series in P)", from which (I1) should follow once (P) is known; (P) itself has to be proved separately.

---

## 4. Numerics (`psi_star/v59/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | (P), A₁B₀ + A₀B₁ = 2, (I1) (both), (I2) (both components), (I3) as exact power series | true to t⁶⁰⁰ |
| a | (I4) (limited by the odd part of B) | true to t²⁹⁹ |
| b | Lemma P12 for j = 0, 1, 2 | ≤ 8·10⁻²⁴ |
| b | Theorem 40 against N of Theorem 38 (v57 `NM_formula`) | ≤ 1.2·10⁻²³ |
| b | Lemma P13 | ≤ 2.4·10⁻²³ |
| b | n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ = ½[W(R) − ρ₊W(P)] (components of N in the basis V₊(R), V₋(R)) | ≤ 10⁻²³ |

Line b at τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i, 22 digits.

How the identities were found: the five parts of Theorem 38 were projected numerically on V₊(R), V₋(R) (the projection of the E-part on V₋ is 10⁻³², the Mordell parts are not along V₊ because of the constants of the shift rule); then the R-series in front of 1/(−P;P²)∞ and of C(P) were computed exactly; after dividing or multiplying by (−t;t²)∞ they were −𝔱, −φ, −1 and a series that matched S[θ]/(t²;t²)∞. The right side of (I4) came from (L1), (L3).

---

## 5. Open

1. **Proofs of (P), (I1)–(I4).** They are identities of the partial-theta type (sums of Rogers–Ramanujan type weighted with partial sums of theta series; sums with the denominators 1 + t^{2k+1}). With them S1, S2 and N = G(R) − M·G(P) are theorems, given Theorem 38 and the three formulas of the literature. Done in later addenda. v60 proves (P) and (I3) by a transform to Gaussian binomial sums, and (I1) from Theorems 20 and 37; v61 proves (I2). With these, Theorem 41 rests on (I4), Theorems 20, 37, 38 and the three formulas of the literature; S1 and Observation T are theorems without (I4) and without the literature (Theorem 45 of v61), and N = G\*(R) − M·G\*(P) holds with W\* = Ω + Δ computed from the right side of (I4) (Theorem 46 of v61). v64 proves (I4) (Theorems 47, 48; given the Lambert series of μ, Andrews' relation and (K5) of v63). All five identities are proved.
2. **(L), (L1), (L3) without the literature** (v58 §4 item 3).
3. **The same reduction for ψ₁\*** and for the classical point of (φ₀, φ₁), where Theorem 33 is already proved by another route: there the reduction would give identities of the same type as consequences of a theorem.
4. Unchanged: v58 §4 items 1, 4, 5.

---

## 6. Scripts (`psi_star/v59/`)

- `r1_reduce.py [a b] [order]`: (a) the identities as exact power series (default order 600; 15 seconds); (b) Lemma P12, Theorem 40, Lemma P13 and the closed forms of n₋, n₊ at three τ (9 seconds). Uses `../v57/w1_twist.py`.
- `run_log.txt`: the complete output. `README.md`: requirements.
