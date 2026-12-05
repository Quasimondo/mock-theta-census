# Mock theta search: addendum v60 (three of the five identities of v59 proved: the product formulas, (I3) and (I1))

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v59.md` §5: proofs of the identities (P), (I1)–(I4) to which v59 reduced Observations S1, S2 of v57. Done here: (P), (I3), (I1). Open here: (I2), proved in v61, and (I4), proved in v64. Scripts and output are in `psi_star/v60/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v60/check_v60.py`, own code: integer power series and polynomials in p, Gaussian binomials by the Pascal rule; nothing from `psi_star/v57`–`v60`; a spot check). Exact: the four sign rules (m < 100); Gauss's identity and its companion, w_{m+1} = 1 + p^m·w_m and the finite identity of Theorem 42 (N < 30); Lemma P14 with random integer c_m ∈ [−5, 5]; (P) in the base p, Theorem 42, the remark after it (𝔱/(p;p²)∞ = Σ_{i≥1} pⁱn_i and the recurrence of the n_i), and the open identity (I2−), all to p³⁰⁰ (I2− to p²⁹⁹). Numerically (30 digits, four τ, two with |Re τ| > 1): the modular facts of Step C, c·φ(P) = i·φ(R), c(τ)c(−1/τ) = −1, 𝔣(u) = 𝔣(−1/u). Read: the proofs of Lemma P14, Theorem 42 and the uniqueness step of Theorem 43; no gap found. Not checked here: Steps A and B of §3 (they rest on Theorems 20 and 37) and the constant identity of Step C beyond the three facts above.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named statements, which have their own labels), **verified** (exact power series or polynomials to the stated order, or numerics; no proof), **classical** (a standard identity, named).

Notation of v59 (variable t; A₁, B₁, A₀, B₀, V_±, 𝔑, φ, θ_j, ψ_j, S[·], the tail series 𝔱; for the modular part τ, R, P, c, ν·b, 𝔣, u = −τ). In addition

  p = −t,  h(z) = Σ_{m≥0} z^m·p^{m(m+1)/2}/(p²;p²)_m,  n_i = Σ_{j≥0} p^{2j²+(2i+1)j}/(p²;p²)ⱼ,  Π = (−t;t²)∞ = (p;p²)∞ = 1/(−p;p)∞,

[N; m] = [N; m]_p the Gaussian binomial coefficient, and Θ₁(t) = Σ_j (−1)ʲt^{2j²+j}θ_j/(t²;t²)ⱼ, Θ₂(t) = Σ_j (−1)ʲt^{2j²+3j+1}θ_{j+1}/(t²;t²)ⱼ (the left sides of (I1)).

---

## 0. Summary

1. **In the base p = −t the signs of period 4 disappear (proved, a check of signs).** A₁(t) = h(−1), B₁(t) = h(1), A₀(t) = h(−1/p), B₀(t) = h(1/p); 𝔑(t) = n₀, 𝔑(t³) = n₁; and the tail series is 𝔱(t) = −Σ_{n≥0} p^{−n(n+1)/2}·Σ_{m>n} (−1)^m p^{m²}/(p²;p²)_m. So the sign twist is the pair z = −1, z = +1 of one series in the base −t.
2. **Lemma P14 (proved).** For bounded-growth coefficients c_m: (−p;p)∞·Σ_m c_m·p^{m(m+1)/2}/(p²;p²)_m = Σ_N p^{N(N+1)/2}·G_N/(p;p)_N with G_N = Σ_m [N; m]·c_m. An identity for a sum over (p²;p²)_m becomes a finite identity for Gaussian binomial sums.
3. **(P) is proved.** With Lemma P14 it is Gauss's identity Σ_m [N; m](−1)^m = (p;p²)_{N/2} or 0, and its companion for z = −1/p.
4. **(I3) is proved.** With Lemma P14 it is the finite identity Σ_m [N; m](−1)^{m−1}w_m = (p;p²)_j for N = 2j + 1 and 0 for even N, where w_m = p^{m(m−1)/2}·Σ_{n<m} p^{−n(n+1)/2}; this follows from w_{m+1} = 1 + p^m·w_m and Gauss's identity. So the tail series of v57 is a sum with the denominators 1 − p^{2k+1}:

     𝔱(t) = (p;p²)∞·Σ_{k≥0} p^{2k²+3k+1}/((p²;p²)_k·(1 − p^{2k+1})),  p = −t.

5. **(I1) is proved, given Theorems 20 and 37.** The two theorems give two formulas for the state integrals in the first row of M; their difference is n₀(P)·Ξ(R) − c·n₀(R)·Ξ(P) with Ξ = Θ₁ − φB₁/Π, and a function g with g(τ) = c(τ)·g(−1/τ) below the axis vanishes, because c(τ)c(−1/τ) = −1 there. The second identity of (I1) then follows from the other entry of the row. A proof among q-series, without Theorems 20 and 37, is Theorem 73 of v76 (see the end of §3).
6. **Where S1, S2 stand.** Theorem 41 of v59 now needs only (I2) and (I4) (and Theorem 38 and the three formulas of the literature). The formula for the rigid component, n₋ = ½[𝔱(R) − ρ₋𝔱(P)], needs only the V₋-part of (I2), which in the base p reads

     (I2−)  n₀·Σ_j p^{2j²+3j}ψ_j/(p²;p²)ⱼ − n₁·Σ_j p^{2j²+j}ψ_{j−1}/(p²;p²)ⱼ = 𝔱/p,  ψ_j = Σ_{n=0}^{j} (−1)ⁿp^{−n(n+1)}

   (true to p⁵⁹⁹; not proved here). S1 itself (N + M·N′ = 𝔱·V₋) also needs the V₊-part of (I2). v61 proves (I2), both parts (Theorem 44 there); with it S1 of v57 and T of v39 are theorems (Theorem 45), and the law has a proved q-series solution (Theorem 46). Open: (I4) only.

---

## 1. The base p = −t, and the transform

**The signs (proved).** For all m: ε_m·(−1)^{m(m+1)/2} = (−1)^m, ε′_m·(−1)^{m(m+1)/2} = 1, ε′_m·(−1)^{m(m−1)/2} = (−1)^m, ε_m·(−1)^{m(m−1)/2} = 1 (all four sequences have period 4; check m = 0, 1, 2, 3). Since t^k = (−1)^k p^k and (t²;t²)_m = (p²;p²)_m, this gives item 1 of the summary; for 𝔱 also t^{m²} = (−1)^m p^{m²}. Likewise (−1)ʲt^{2j²+j} = p^{2j²+j} and (−1)ʲt^{2j²+3j} = p^{2j²+3j}.

**Lemma P14 (proved).** Let |p| < 1 and |c_m| ≤ C·K^m. Then

  (−p;p)∞·Σ_{m≥0} c_m·p^{m(m+1)/2}/(p²;p²)_m = Σ_{N≥0} p^{N(N+1)/2}·G_N/(p;p)_N,  G_N = Σ_{m=0}^{N} [N; m]·c_m.

Proof. (p²;p²)_m = (p;p)_m(−p;p)_m and (−p;p)∞/(−p;p)_m = (−p^{m+1};p)∞ = Σ_k p^{k(k+1)/2+km}/(p;p)_k (Euler). The exponents add up to (m + k)(m + k + 1)/2, and 1/((p;p)_m(p;p)_k) = [N; m]/(p;p)_N with N = m + k. The double series converges absolutely. ∎

**Gauss's identity and a companion (classical).** Σ_N xᴺ·Σ_m [N; m]z^m/(p;p)_N = 1/((x;p)∞(xz;p)∞). For z = −1 this is 1/(x²;p²)∞, so Σ_m [N; m](−1)^m = (p;p²)_j for N = 2j and 0 for odd N. For z = −p it is (1 + x)/(x²;p²)∞, so Σ_m [N; m](−p)^m = (p;p)_N/(p²;p²)_j for N = 2j and for N = 2j + 1.

**The product formulas (P) (proved).**

- A₁ = h(−1): Lemma P14 with c_m = (−1)^m gives (−p;p)∞·h(−1) = Σ_j p^{j(2j+1)}·(p;p²)_j/(p;p)_{2j} = Σ_j p^{2j²+j}/(p²;p²)ⱼ = n₀. So A₁ = Π·n₀ = (−t;t²)∞·𝔑(t).
- A₀ = h(−1/p) = Σ_m (−1)^m p^{m(m−1)/2}/(p²;p²)_m. As in the proof of the lemma, with the exponents written as (m + k)(m + k − 1)/2 + k: (−p;p)∞·A₀ = Σ_N (−1)ᴺp^{N(N−1)/2}·[Σ_k [N; k](−p)^k]/(p;p)_N = Σ_j [p^{j(2j−1)} − p^{j(2j+1)}]/(p²;p²)ⱼ = Σ_{j≥1} p^{2j²−j}/(p²;p²)_{j−1} = p·n₁. So A₀ = p·Π·n₁ = −t·(−t;t²)∞·𝔑(t³). ∎

(For B₁ = h(1) the lemma gives the Galois numbers Σ_m [N; m], which have no product form; that is why B₁, B₀ have no product formula.)

---

## 2. (I3): the tail series as a sum with the denominators 1 − p^{2k+1}

**Theorem 42 (proved).** For |p| < 1

  −Σ_{n≥0} p^{−n(n+1)/2}·Σ_{m>n} (−1)^m p^{m²}/(p²;p²)_m = (p;p²)∞·Σ_{k≥0} p^{2k²+3k+1}/((p²;p²)_k·(1 − p^{2k+1})).

With p = −t the left side is 𝔱(t) and the right side is −(−t;t²)∞·S[1]: this is (I3) of v59.

Proof. The double series on the left converges absolutely (m² − n(n+1)/2 ≥ m(m+1)/2 for n < m). Summing over n first:

  𝔱 = −Σ_{m≥1} (−1)^m·p^{m(m+1)/2}·w_m/(p²;p²)_m,  w_m = p^{m(m−1)/2}·Σ_{n=0}^{m−1} p^{−n(n+1)/2}  (w₀ = 0),

and w_m is a polynomial in p with w_m(p) = O(m) for |p| ≤ 1. From the definition, w_{m+1} = p^{m(m+1)/2}·[Σ_{n<m} p^{−n(n+1)/2} + p^{−m(m+1)/2}] = p^m·w_m + 1.

*The finite identity.* Let G_N = Σ_{m=0}^{N} [N; m]·(−1)^{m−1}·w_m. With [N+1; m] = [N; m−1] + p^m·[N; m]:

  G_{N+1} = Σ_m [N; m]·(−1)^m·w_{m+1} − Σ_m [N; m]·(−1)^m·p^m·w_m = Σ_m [N; m]·(−1)^m,

so by Gauss's identity G_{2j+1} = (p;p²)_j and G_N = 0 for even N.

*Lemma P14* with c_m = (−1)^{m−1}w_m: (−p;p)∞·𝔱 = Σ_j p^{(2j+1)(j+1)}·(p;p²)_j/(p;p)_{2j+1}, and (p;p)_{2j+1} = (p;p²)_j·(1 − p^{2j+1})·(p²;p²)_j. ∎

Remark. So 𝔱/(p;p²)∞ = Σ_{i≥1} pⁱ·n_i (expand 1/(1 − p^{2k+1})): the tail series is a combination of the Rogers–Ramanujan-type sums n_i, which satisfy n_i = n_{i+1} + p^{2i+3}·n_{i+2}.

---

## 3. (I1): from two formulas for the same state integrals

Here Im τ < 0 and R, P, c, ν·b, 𝔣 are as in v59; a₁ = (1 + τ)/2; M is the matrix of v39 §1, M₁₂ = −ν·P⁻¹·I(a₁/b), M₁₁ = ν·I((a₁ − 1)/b).

**Step A: Theorem 37 at the two points (proved, given Theorem 37 and Lemma P12).**

  I(a₁/b) = (b/2)·R^{1/4}P^{−1/4}·[ n₀(P)·Θ₁(R) − c·n₀(R)·Θ₁(P) ]/(P²;P²)∞,
  I((a₁ − 1)/b) = (b/2)·R^{1/4}P^{−1/4}·[ c·n₀(R)·Θ₂(P) − P·n₁(P)·Θ₁(R) ]/(P²;P²)∞,

where n₀ = 𝔑(t), n₁ = 𝔑(t³) at t = R or P.

Proof. The values of v59 §1, now for C″, E″ (ρ″ₖ in place of ρₖ): C″(a₁) = −i·P^{−1/4}·n₀(P)/(P²;P²)∞; E″(a₁) = −½c·R^{1/4}P^{−1/4}·[Θ₁(P) − n₀(P)]/(P²;P²)∞; μ(τ/2) = (i/2)R^{1/4}(1 − c); N_Q(1/z₁) = n₀(R); 𝒬₁(a₁) = (i/2)R^{1/4}·[Θ₁(R) − n₀(R)]. In I/b = N_Q·[C″μ + E″] + C″·𝒬₁ the products n₀(R)n₀(P) cancel. At a₁ − 1: C″ = −i·P^{3/4}·n₁(P)/(P²;P²)∞; γ(τ/2 − i − 1) = i·c·R^{1/4}(−1)ⁱP^{−(i+1)²}, so E″ = c·R^{1/4}P^{3/4}·[½P^{−1}Θ₂(P) − (½ + P^{−1})·n₁(P)]/(P²;P²)∞; μ(τ/2 − 1) = γ(τ/2 − 1) − μ(τ/2) = i·c·R^{1/4}P^{−1} + (i/2)R^{1/4}(c − 1) by (M1); 𝒬₁(a₁ − 1) = −𝒬₁(a₁); the products n₀(R)n₁(P) cancel again. ∎

**Step B: Theorem 20 for the same entries (proved, given Theorem 20; the form of Proposition T of v39).** With K = c₁δ·(1 + i)/(2RP) = −(c/2)·R^{1/6}·P^{−7/6}:

  M₁₂ = K·[ A₁(P)·B₁(R) − i·A₁(R)·B₁(P) ],  M₁₁ = −i·K·P·[ A₁(R)·B₀(P) − i·B₁(R)·A₀(P) ].

Proof. M = c₁δ·Π′·M̃·𝐡·σ with Π′ = [0, 1; 1, 0] (the matrix called Π in v39), M̃ = [e₁, −o₁; i·o₂/R, −i·e₂/R], 𝐡·σ = [g₊, −μh₊; g₋, μh₋], μ = i/P. So M₁₂ = (c₁δ/(RP))·[o₂h₊ + e₂h₋] and M₁₁ = (i·c₁δ/R)·[o₂g₊ − e₂g₋]. Insert e₂ = (A₁ + B₁)/2, o₂ = (A₁ − B₁)/(2i) at R (v59, proof of Proposition T′) and, at P, h₊ = ½[(1 − i)A₁ + (1 + i)B₁], h₋ = ½[(1 + i)A₁ + (1 − i)B₁], g₊ = ½[(1 + i)A₀ + (1 − i)B₀], g₋ = ½[(1 − i)A₀ + (1 + i)B₀]. The products A₁(R)A₁(P), B₁(R)B₁(P) cancel in the first, A₁(R)A₀(P), B₁(R)B₀(P) in the second. The constant: (1 − i)·c₁δ/R = ρ₊ = i·c·(R/P)^{1/6} (Proposition T). ∎

**Step C: the modular constants (classical).** With u = −τ: φ(R) = η(u)𝔣(u)², (R²;R²)∞ = R^{−1/12}η(u), Π(R) = R^{1/24}𝔣(u), the same at P with −1/u, 𝔣(−1/u) = 𝔣(u), η(u) = −i·c·η(−1/u), hence c·φ(P) = i·φ(R). With these,

  −(ν·b/2)·R^{1/4}P^{−5/4}·φ(R)/((P²;P²)∞·Π(R)·Π(P)) = K.

(Both sides are −(c/2)·R^{5/24}·P^{−27/24}·𝔣(u)² divided by Π(R)Π(P).)

**Theorem 43 (proved here with Theorems 20, 37 as inputs; proved without them in v76: Theorem 73 there).** Θ₁ = φ·B₁/(−t;t²)∞ and Θ₂ = φ·B₀/(−t;t²)∞: the identities (I1) of v59.

Proof. Put Ξ(t) = Θ₁(t) − φ(t)B₁(t)/Π(t), a power series convergent in |t| < 1. In M₁₂ = −ν·P⁻¹·I(a₁/b) insert Step A and write Θ₁ = φB₁/Π + Ξ, n₀ = A₁/Π (the product formula). By Step C the terms with φ are K·[A₁(P)B₁(R) − (c·φ(P)/φ(R))·A₁(R)B₁(P)] = K·[A₁(P)B₁(R) − i·A₁(R)B₁(P)], which is Step B. So

  n₀(P)·Ξ(R) − c(τ)·n₀(R)·Ξ(P) = 0  for all τ with Im τ < 0.

Let g(τ) = Ξ(R)/n₀(R) on the open dense set where n₀(R) ≠ 0. Then g(τ) = c(τ)·g(−1/τ) wherever both sides are defined, and applying this twice, g(τ) = c(τ)c(−1/τ)·g(τ) = −g(τ) (c(τ)c(−1/τ) = −1 below the axis, Proposition X (i) of v38). So Ξ(R) = 0 on a non-empty open set, and Ξ = 0.

For Θ₂: in M₁₁ = ν·I((a₁ − 1)/b) insert Step A, Θ₁ = φB₁/Π, n₀ = A₁/Π, n₁ = −A₀/(tΠ). The term with B₁(R)A₀(P) is (ν·b/2)·R^{1/4}P^{−1/4}·φ(R)/((P²;P²)∞Π(R)Π(P))·B₁(R)A₀(P) = −K·P·B₁(R)A₀(P), as in Step B. The rest gives (ν·b/2)·c·R^{1/4}P^{−1/4}·A₁(R)·Θ₂(P)/((P²;P²)∞Π(R)) = −i·K·P·A₁(R)·B₀(P), that is Θ₂(P) = (P²;P²)∞·Π(P)·B₀(P) = φ(P)B₀(P)/Π(P), for all P = e^{πi/τ}, Im τ < 0; these P fill the punctured unit disc. ∎

Checks: both forms of Step A against Theorem 37 as coded in v55, and both forms of Step B against M, §4 line b.

Remark. The argument "g = c·g′ implies g = 0" is the uniqueness argument of Proposition X; here it turns the equality of two proved formulas for one function of τ into an identity of power series in one variable.

(Added 1 Dec 2026.) (I1), that is Theorem 43, has a proof among q-series in v76 (Theorem 73 there): the generating function of the θ-weighted sums over the lattice index is an Appell–Lerch sum that is a theta quotient. Theorems 20 and 37 are no longer needed for it. The same theorem contains (P) and gives both for all indices I ∈ ℤ.

---

## 4. Numerics (`psi_star/v60/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | the four sign rules (m < 40); w_m; Gauss's identity; the finite identity of Theorem 42 (as polynomials in p, N ≤ 40) | true |
| a | (P) in the base p; 𝔱 = −Σ (−1)^m p^{m(m+1)/2}w_m/(p²;p²)_m; Theorem 42 | true to p⁶⁰⁰ |
| a | (I2−) | true to p⁵⁹⁹ (not proved) |
| b | Step A: the two forms against `I_formula` of v55 (relative) | ≤ 1.2·10⁻²² |
| b | Step B: the two forms against M (v57 `NM_formula`) | ≤ 1.4·10⁻²⁰ |

Line b at τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i, 22 digits.

---

## 5. Open

1. **(I2).** Its V₋-part is (I2−) above: a "Wronskian with weights" of n₀ and n₁. Since ψ_j is a partial sum, the left side is Σ_n (−1)ⁿp^{−n(n+1)}·D_n with D_n = n₁·(partial sum of n₀ up to n) − n₀·(partial sum of n₁ up to n − 1); so it is a statement about the convergents of the Rogers–Ramanujan-type recurrence, with the right side known in closed form by Theorem 42. Not tried further here. Its V₊-part identifies the ρ-sum S[θ]. Done in v61: (I2), both parts, is Theorem 44 there, proved by a Wronskian of sequences that satisfy the recurrence n_i = n_{i+1} + p^{2i+3}n_{i+2} with sources. With it S1 of v57 and T of v39 are theorems (Theorem 45), and the law has a proved q-series solution (Theorem 46). Open: (I4) only.
2. **(I4).** After Theorem 42 and (I1) nothing in it is new notation except s₀ and S[θ]; the rest are second-order mock theta functions.
3. For the two-formula method of §3 one needs a second proved formula for the same quantity. For the kernel integrals N there is only Theorem 38, so (I2), (I4) need another idea or a direct proof.

---

## 6. Scripts (`psi_star/v60/`)

- `p1_proofs.py [a b] [order]`: (a) the exact checks of §4 (default order 600; 20 seconds); (b) Steps A, B numerically (10 seconds). Uses `../v57/w1_twist.py`.
- `run_log.txt`: the complete output. `README.md`: requirements.
