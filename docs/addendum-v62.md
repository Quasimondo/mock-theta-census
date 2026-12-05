# Mock theta search: addendum v62 (the identity (I4): not proved here, proved in v64; a simpler form of it, and a simpler form of the proved solution)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v61.md` §5: the identity (I4) of v59, the last of the five. Result: no proof here; v64 proves it. What is here: the proved solution G\* of Theorem 46 in a form without Wronskians; (I4) with the function B removed, as a relation between two of our series and the single mock theta function μ at two arguments; and a record of what was tried. Scripts and output are in `psi_star/v62/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v64/check_v62_64.py`, own code: the series s₀, S[θ], μ, A, B in the original variable t and definitions of v57, v59 from my own `psi_star/v59/check_v59.py`, B to order 601; eta quotients, U₀, U₁, the Lambert series, j, m and a(ζ) implemented here from the text; nothing from `psi_star/v57`–`v64`; a spot check). Exact to t³⁰⁰: (I4′) and (B) (with B_o to order 300). Not checked separately: the Proposition of §1 (it is algebra on the Corollary of Theorem 44, checked in v61) and §3 line b.

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order, or numerics; no proof), **derivation** (a short argument from verified statements), **literature (as read)**.

Notation of v59–v61: variable t; Π = (−t;t²)∞; 𝔱, s₀ the tail series; S[θ]; Δ = S[θ]/(Π·(t²;t²)∞); V_±; 𝐪₀ (the ψ-weighted vector of Theorem 40); Ω₀ = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4Π²); W\* = Ω₀ + Δ; W = s₀ + Π·(¼μ(−t) − A(t)); μ, A, B McIntosh's second-order functions.

---

## 0. Summary

1. **The proved solution is simple (proved, given Theorem 46).** G\* = 𝐪₀/(−t;t²)∞ + ½·Ω₀·V₊. So below the axis

     N(τ) = G\*(R) − M(τ)·G\*(R̃),  G\*(R) = 𝐪₀(R)/(−R;R²)∞ + ½·Ω₀(R)·V₊(R):

   the vector of Rogers–Ramanujan-type sums weighted with the partial sums ψ_j, plus a combination of second-order mock theta functions times the free direction. The tail series 𝔱 and the sum S[θ] do not appear in it; they appear when G\* is split along V₋ and V₊.
2. **(I4) without B (verified to t⁴⁰⁰ here; proved in v64: Theorem 47 there).** Given the identity (B) below and the classical relation μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞, (I4) is equivalent to

     (I4′)  s₀ − Δ = μ(t²)/Π² − ½·Π·μ(−t) − ½·(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π².

   The left side is made of the tail series s₀ and the sum S[θ]; the right side is the one function μ at t² and at −t, with theta-function coefficients. (I4′) is proved in v64 (Theorem 47 there); see §4 item 1.
3. **An identity for the odd part of B (verified to t¹⁹⁹; derivation of its modular half).** (B): 4t·B_o(t) = (−t;t²)⁸∞(t²;t²)∞ − μ(t²) + 4A(−t²). From the proof of Lemma P13 of v59 (given (L1), (L3)) the combination f = ¼R^{−1/4}[μ(R²) − 4A(−R²) + 4R·B_o(R)] satisfies f(τ) = −i·c·f(−1/τ), as ¼R^{−1/4}(−R;R²)⁸∞(R²;R²)∞ = ¼η·𝔣⁸ does; the identification of the two was checked as power series only. (B) is proved in v63 (Proposition B there), given a published relation of Gordon and McIntosh.
4. **Why the methods of v60, v61 stop here (assessment).** They prove identities inside one family: sums over (p²;p²)_m and their Gaussian-binomial transforms (v60), sequences with the Rogers–Ramanujan-type recurrence (v61), two formulas for the same state integral (v60). (I4) connects that family to μ, which is defined by a different kind of series. In modular terms: s₀ − Δ is a mixed mock modular form with two shadows, η(w)³ (from μ(t²)) and η((w+1)/2)³ (from μ(−t)), with the coefficients 𝔣^{−2} and 𝔣; no step in this addendum produces a mock theta function from our sums. v64 does (Theorem 47 there): the partial sums in s₀ and S[θ] are values of Appell–Lerch sums at shifted arguments. And the uniqueness trick does not apply: the relation e(R) = ρ₊·e(R̃) for e = W\* − W is the free direction, it does not force e = 0.
5. **Status of the sign twist below the axis.** Proved: the rigid half, the solvability, the explicit solution G\* (Theorems 45, 46). Not proved: that G\* equals the G of v58, that is, that the free component of G\* is s₀ + (−R;R²)∞·(¼μ(−R) − A(R)); equivalently Observation S2 in the form of v57. Numerically they agree to 10⁻²³, as power series to order 400. (I4′) is proved in v64 (Theorem 47); see §4 item 1.

---

## 1. The solution G\*

**Proposition (proved, given Theorems 44, 46).** G\* = ½𝔱·V₋ + ½W\*·V₊ = 𝐪₀/Π + ½·Ω₀·V₊.

Proof. By the Corollary of Theorem 44, 𝐪₀ = ½[S[θ]/(t²;t²)∞]·V₊ + ½𝔱·Π·V₋, so 𝐪₀/Π = ½Δ·V₊ + ½𝔱·V₋. ∎

This is also what Theorem 40 shows directly: in N = ν·b·{Λ·𝐧 − i·𝐪₀(R)/(−P;P²)∞ + …} the middle term is 𝐪₀(R)/(−R;R²)∞, because −i·ν·b/(−P;P²)∞ = 1/(−R;R²)∞.

In components, in the base p = −R of v60, v61: G\*₁ = ½Ω₀·A₁ − Ψ₀/Π and G\*₂ = −(p/2)·Ω₀·A₀ + p²·Ψ₁/Π with Ψ₀ = Σ_j p^{2j²+j}ψ_{j−1}/(p²;p²)ⱼ, Ψ₁ = Σ_j p^{2j²+3j}ψ_j/(p²;p²)ⱼ.

Check: §3 line b.

---

## 2. (I4) without B

**The identity (B) (verified to t¹⁹⁹).** 4t·B_o(t) = (−t;t²)⁸∞(t²;t²)∞ − μ(t²) + 4A(−t²), where B(x) = B_e(x²) + x·B_o(x²).

Derivation of the modular half. In the proof of Lemma P13: μ(½; τ) = −i·c·X(P) − Y(R) and μ(½; τ) = X(R) + i·c·Y(P), with X(t) = ¼t^{−1/4}[μ(t²) − 4A(−t²)], Y(t) = t^{3/4}B_o(t). Subtracting: f = X + Y satisfies f(R) = −i·c·f(P). The function ¼R^{−1/4}(−R;R²)⁸∞(R²;R²)∞ = ¼η(u)𝔣(u)⁸ satisfies the same law and has the same leading term. A proof that they are equal needs the behaviour at the other cusp (or a second transformation formula); not done here. v63 proves (B) in another way (Proposition B there; proved, given that relation): it follows from a published relation of Gordon and McIntosh and two classical theta identities. So the equivalence of (I4) and (I4′) no longer rests on a power-series check (added 30 Nov 2026).

**(I4′) (derivation, given (B) and the relation of μ and A).** With (B): 4Π²·Ω₀ = 2[μ(t²) − 4A(−t²)] − Π⁸(t²;t²)∞ = 4μ(t²) − 2(t²;t⁴)⁵∞(t⁴;t⁴)∞ − Π⁸(t²;t²)∞. And ¼μ(−t) − A(t) = ½μ(−t) − ¼Π⁵(t²;t²)∞. In Ω₀ − Π·(¼μ(−t) − A(t)) the two terms ¼Π⁶(t²;t²)∞ cancel, and (I4) in the form s₀ − Δ = Ω₀ − Π·(¼μ(−t) − A(t)) becomes (I4′).

**Material on the left side (verified to p⁴⁰⁰ and proved in v60, v61 as stated there).** In the base p = −t:

- s₀ = (p;p²)∞·Σ_{N≥0} p^{(N+1)(N+2)/2}·H_N/((p;p)_N·(1 − p^{N+1})) with the Galois numbers H_N = Σ_m [N; m]_p (the method of Theorem 42 with w̃_{m+1} = p^m·w̃_m + (−1)^m);
- −S[θ] = Σ_{I≥1} pᴵ·Υ_I, and Δ·Π = −(p·B₁·Ψ₁ + B₀·Ψ₀) (Theorem 44 with Theorem 43);
- all the series of v59–v61 are values or moments of one symmetric function 𝔉(u, v) = Σ_{a,b≥0} p^{(a+b)(a+b+1)/2}·uᵃvᵇ/((p;p)_a(p;p)_b): A₁/Π = 𝔉(−1, 1), B₁/Π = 𝔉(1, 1), n_I = 𝔉(−pᴵ, pᴵ), 𝔱/Π = Σ_{I≥1} pᴵ·𝔉(−pᴵ, pᴵ), s₀/Π = Σ_{I≥1} pᴵ·𝔉(pᴵ, pᴵ) (derivation from Lemma P14; the last two checked through the formulas for 𝔱 and s₀).

**What was tried for (I4′) (no result).**

- Lemma P14 and the Wronskian with sources: they need the right side in the same kind of series; no such form of μ was found.
- Writing s₀ through the sums n_I (s₀/Π = Σ_I C_I·n_I with explicit C_I): correct, but the right side is not of this form.
- Splitting (I4′) into an identity for s₀ and one for Δ: U = 2s₀ + Π·μ(−t) = 1 + 2t² − 4t³ − 3t⁴ + 2t⁵ + 6t⁶ − … (in p: 1 + 2p² + 4p³ − 3p⁴ − 2p⁵ + …) is neither side's natural object; no closed form recognised.
- The modular route (prove the transformation law of s₀ − Δ and compare finitely many coefficients): the law is equivalent to S2, for which there is no independent proof.

---

## 3. Numerics (`psi_star/v62/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | (B) | true to t¹⁹⁹ |
| a | (I4′) | true to t⁴⁰⁰ |
| a | the form of s₀ with Galois numbers | true to p⁴⁰⁰ |
| b | G\* = 𝐪₀/(−R;R²)∞ + ½Ω₀V₊ against ½𝔱V₋ + ½W\*V₊, τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i | ≤ 4·10⁻²⁴ |
| b | the law G\* = N + M·G\*′ in this form | ≤ 3·10⁻²³ |

---

## 4. Open

1. **(I4′)**, and **(B)**. Ideas not tried: Hecke-type double sums (the sums with θ_k are of the shape Σ_k Σ_{|n|≤k} (−1)ⁿp^{2k²+3k−n²}…, as in the Hecke-type forms of mock theta functions, but with the extra factor 1/((p²;p²)ₖ(1 − p^{2k+1}))); the Appell–Lerch forms of μ and the calculus of Hickerson and Mortenson; a search of the literature for (B) and for sums with Galois numbers. The literature search is reported in v63: (B) follows from a published relation of Gordon and McIntosh and two classical theta identities (Proposition B there; proved, given that relation). No source was found for (I4′). With the eighth-order function U₀ it reads s₀ − Δ = 2U₀(t²)/Π² − Π·U₀(−t) − (t;t)²∞(t⁴;t⁴)¹⁰∞/((t²;t²)⁷∞(t⁸;t⁸)⁴∞). (I4′) is proved in v64: Theorem 47 there gives s₀ − Δ = −Π·𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞ with 𝔪(q) = m(1, q, −1), by classical identities only, and 𝔪(q) = ½μ(q) − (q;q)⁵∞/(4(q²;q²)⁴∞) given the Lambert series of μ.
2. The literature formulas (L), (L1), (L3) from the integral (v58 §4 item 3).
3. A canonical solution: with G\* there is now a second natural candidate besides the G of v58; (I4) says they are the same.

---

## 5. Scripts (`psi_star/v62/`)

- `i4_notes.py [a b] [order]`: the checks of §3. `run_log.txt`: the complete output. `README.md`: requirements.
