# Mock theta search: addendum v61 (the identity (I2) proved; Observation S1 of v57 and Observation T of v39 are theorems; a proved q-series solution of the sign-twist law below the axis)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v60.md` §5: the identity (I2) of v59. Done: (I2) is proved, both parts. Consequences: the rigid half S1 of v57 and the solvability statement T of v39 are proved; the continued law has an explicit solution that is a vector of q-series. Open here: (I4), the only unproved step in Observation S2 as it was stated in v57; it is proved in v64. Scripts and output are in `psi_star/v61/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v61/check_v61.py`, own code: Laurent series in p with integer coefficients, own quadrature; the series μ, A, B_o from my own `psi_star/v59/check_v59.py`; nothing from `psi_star/v57`–`v61`; a spot check). Exact to p²⁵⁰: Lemma P15 (i)–(iii) for i < 6; Theorem 44, (I2−) and (I2+) in the base p; Z = 0; N₁[θ_{j+1}] = Υ₁ − 2p⁻¹(Q;Q)∞. Numerically (30 digits, four τ, two with |Re τ| > 1): Mordell's reciprocity μ(½; τ) = −i·c·μ(½; −1/τ) (≤ 6·10⁻³²) and Lemma P13 of v59 (≤ 10⁻³¹; 3·10⁻¹⁹ at τ = 1.7 − 0.5i, where |P| ≈ 0.61 and my series has 150 terms), the two inputs of Theorem 45 (ii) and Theorem 46 beyond Theorem 41. Read: the recursion and the bound of Lemma P16, the regrouping and the q-binomial step behind Z = 0; no gap found. Not checked here: Theorems 45, 46 against an independent N and M (they rest on Theorems 20, 37, 38, which I spot-checked only in v56), Lemma P16 numerically.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named statements, which have their own labels), **verified** (exact power series to the stated order, or numerics; no proof), **classical**, **literature (as read)** (the formulas (L), (L1), (L3) quoted by McIntosh, checked numerically in v58).

Notation of v59, v60. In §1–§2 the base is p = −t, Q = p², Π = (p;p²)∞ = (−t;t²)∞, [s; j] = [s; j]_Q; in the base p

  θ_j = Σ_{|n|≤j} (−1)ⁿp^{−n²},  ψ_j = Σ_{n=0}^{j} (−1)ⁿp^{−n(n+1)} (ψ₋₁ = 0),  n_i = Σ_{j≥0} p^{2j²+(2i+1)j}/(Q;Q)ⱼ,  N_i[g] = Σ_{j≥0} p^{2j²+(2i+1)j}·g_j/(Q;Q)ⱼ.

Three sequences, i ≥ 0: n_i, Υ_i = N_i[θ_j], Ψ_i = N_i[ψ_{j+i−1}]. For a sequence Y put L(Y)_i = Y_i − Y_{i+1} − p^{2i+3}·Y_{i+2}. In §3: τ, R, P, c, ρ_±, 𝔣, V_±, 𝔱, s₀, W, S[·], Δ = S[θ]/((−t;t²)∞(t²;t²)∞) as in v59.

---

## 0. Summary

1. **(I2) is proved (Theorem 44; its V₊-part uses Theorem 43, its V₋-part Theorem 42).** Both parts are Wronskians W₀ = Y₀Ψ₁ − Y₁Ψ₀ of the ψ-weighted sequence Ψ with a second sequence Y (Y = n for the V₋-part, Y = Υ for the V₊-part). All three sequences satisfy the recurrence Y_i = Y_{i+1} + p^{2i+3}Y_{i+2} of the Rogers–Ramanujan-type sums, n exactly and Υ, Ψ with explicit sources (Lemma P15). A Wronskian of such sequences is a sum over the sources (Lemma P16). What is left over in the V₊-part is a series that vanishes term by term by the q-binomial theorem.
2. **Observation S1 of v57 is a theorem (Theorem 45; proved, given Theorems 20, 37, 38).** For Im τ < 0: n₋ = ½[𝔱(R) − ρ₋·𝔱(P)] and n₊ + ρ₊·n₊′ = 0, hence N + M·N′ = 𝔱(R)·V₋(R). The second statement is Observation T of v39: the continued law is solvable. No formula from the literature is used; the classical inputs are the transformation of η, θ₃ and Weber's 𝔣, and Mordell's reciprocity for ∫ e^{−πiτs²}/cosh(πs) ds.
3. **A proved solution (Theorem 46; proved, given the same and the formulas (L1), (L3) of the literature).** With

     W\*(t) = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4·(−t;t²)²∞) + S[θ]/((−t;t²)∞(t²;t²)∞),  G\* = ½·𝔱·V₋ + ½·W\*·V₊:

   N(τ) = G\*(R) − M(τ)·G\*(P) for Im τ < 0. So the two kernel integrals of the sign twist are, below the axis, the coboundary of an explicit vector of q-series, and all solutions of the continued law are G\* + s·V₊(R) with s(τ) = ρ₊(τ)·s(−1/τ). A form that needs no literature is Theorem 50 of v65 (see §5 item 2).
4. **What is left of S2.** Observation S2 of v57, and the form G of v58 with s₀ and ¼μ(−R) − A(R), are the statement W\* = W, which is the identity (I4) of v59 (true to t²⁹⁹, and to 10⁻²³ numerically). It is a relation between the tail series s₀, the sum S[θ] and second-order mock theta functions at t, −t, t², −t². Not proved here; proved in v64 (Theorem 48 there, given three formulas from the literature), so W\* = W and G\* = G, the solution of v58.
5. **The count.** Of the five identities of v59, four are proved: (P), (I3) (v60, elementary), (I1) (v60, from Theorems 20, 37), (I2) (here).

---

## 1. Three sequences and their recurrences

**Lemma P15 (proved).** For i ≥ 0:

- (i) L(n)_i = 0;
- (ii) L(Υ)_i = τ̂_i := −2·p^{2i+2}·(Q;Q)∞/(Q;Q)_{i+1};
- (iii) L(Ψ)_i = σ_i := −(−1)ⁱ·p^{−i(i+1)}·Π.

Proof. For any weights g: N_i[g_j] − N_{i+1}[g_j] = Σ_{j≥1} p^{2j²+(2i+1)j}·g_j/(Q;Q)_{j−1} = p^{2i+3}·N_{i+2}[g_{j+1}]. (i) is g = 1. (ii) L(Υ)_i = p^{2i+3}·N_{i+2}[θ_{j+1} − θ_j] with θ_{j+1} − θ_j = −2(−1)ʲp^{−(j+1)²}; the exponents combine to j² + (2i+3)j − 1, and Σ_j (−1)ʲp^{j²−j}·(p^{2i+4})ʲ/(Q;Q)ⱼ = (p^{2i+4};Q)∞ (Euler). (iii) Ψ_i − N_{i+1}[ψ_{j+i−1}] = p^{2i+3}·N_{i+2}[ψ_{j+i}], so L(Ψ)_i = −N_{i+1}[d_{j+i}] − p^{2i+3}·N_{i+2}[d_{j+i+1}] with d_n = ψ_n − ψ_{n−1} = (−1)ⁿp^{−n(n+1)}. In both sums the exponent of p is j² + 2j plus a constant, −i(i+1) in the first and −i(i+1) + 1 in the second, with opposite signs; Σ_j (−1)ʲp^{j²+2j}/(Q;Q)ⱼ = (p³;Q)∞. So L(Ψ)_i = −(−1)ⁱp^{−i(i+1)}·(1 − p)·(p³;Q)∞, and (1 − p)(p³;Q)∞ = Π. ∎

(A check of (ii): the sequence N_i[θ_{j+i}], with the shifted weights, satisfies the recurrence without a source; by Theorem 43 it is (−1)ⁱp^{−i(i+1)/2}·(p;p)∞·h(p^{−i}) (a derivation from the recurrence of h; not checked numerically for i ≥ 2). The unshifted Υ is used here because it stays bounded.)

**Lemma P16 (proved).** Let L(Y)_i = r_i and W_i = Y_i·Ψ_{i+1} − Y_{i+1}·Ψ_i. Then W_i = −p^{2i+3}·W_{i+1} + r_i·Ψ_{i+1} − σ_i·Y_{i+1}, and for every I ≥ 0

  W₀ = Σ_{i=0}^{I−1} (−1)ⁱ·p^{i²+2i}·[ r_i·Ψ_{i+1} − σ_i·Y_{i+1} ] + (−1)ᴵ·p^{I²+2I}·W_I.

If Y is bounded, the last term tends to 0 as I → ∞, and since −(−1)ⁱp^{i²+2i}·σ_i = pⁱ·Π:

  W₀ = Π·Σ_{i≥0} pⁱ·Y_{i+1} + Σ_{i≥0} (−1)ⁱ·p^{i²+2i}·r_i·Ψ_{i+1}.

Proof. Insert Y_i = Y_{i+1} + p^{2i+3}Y_{i+2} + r_i and Ψ_i = Ψ_{i+1} + p^{2i+3}Ψ_{i+2} + σ_i into W_i; iterate, with Π_{k<i} (−p^{2k+3}) = (−1)ⁱp^{i²+2i}. The bound: |ψ_m| ≤ (m + 1)·|p|^{−m(m+1)}, so |Ψ_I| ≤ C·I·|p|^{−I(I−1)} and |W_I| ≤ C′·I·|p|^{−I(I+1)}; then |p|^{I²+2I}·|W_I| ≤ C′·I·|p|ᴵ. ∎

---

## 2. The identity (I2)

**Theorem 44 (proved).** For |p| < 1:

- (I2−)  n₀·Ψ₁ − n₁·Ψ₀ = Π·Σ_{k≥0} p^{2k²+3k}/((Q;Q)ₖ·(1 − p^{2k+1})),
- (I2+)  N₀[θ_j]·Ψ₁ − N₁[θ_{j+1}]·Ψ₀ = Π·Σ_{k≥0} p^{2k²+3k}·θ_k/((Q;Q)ₖ·(1 − p^{2k+1})).

Proof. (I2−): Lemma P16 with Y = n, r = 0: W₀ = Π·Σ_i pⁱ·n_{i+1}; expand n_{i+1} and sum the geometric series in i.

(I2+): Lemma P16 with Y = Υ, r = τ̂ (Υ is bounded: |θ_j| ≤ (2j+1)|p|^{−j²}). The first sum is Π·Σ_i pⁱ·N_{i+1}[θ_j], which is the right side of (I2+). So

  Υ₀·Ψ₁ − Υ₁·Ψ₀ = (right side of (I2+)) − 2(Q;Q)∞·Σ_{i≥0} (−1)ⁱ·p^{i²+4i+2}·Ψ_{i+1}/(Q;Q)_{i+1}.

The left side of (I2+) has N₁[θ_{j+1}] = Υ₁ + N₁[θ_{j+1} − θ_j] = Υ₁ − 2p^{−1}·(Q;Q)∞ in place of Υ₁. So (left side) − (right side) = 2p^{−1}(Q;Q)∞·Z with

  Z = Σ_{k≥0} (−1)ᵏ·p^{k²+2k}·Ψ_k/(Q;Q)ₖ = Σ_{k,j≥0} (−1)ᵏ·p^{k²+2k+2j²+(2k+1)j}·ψ_{j+k−1}/((Q;Q)ₖ(Q;Q)ⱼ).

The double series converges absolutely (with s = j + k the exponent is s² + 2s + j² − j, and |ψ_{s−1}| ≤ s·|p|^{−s(s−1)}). Grouped by s:

  Z = Σ_{s≥0} (−1)ˢ·p^{s²+2s}·ψ_{s−1}/(Q;Q)ₛ · Σ_{j=0}^{s} [s; j]·(−1)ʲ·Q^{j(j−1)/2},

and the inner sum is (1;Q)ₛ = 0 for s ≥ 1 (q-binomial theorem), while ψ₋₁ = 0. So Z = 0. ∎

**Corollary (the identity (I2) of v59; proved, given Theorems 42, 43).** In the variable t: 𝐪₀ = ½·[S[θ]/(t²;t²)∞]·V₊ + ½·𝔱·(−t;t²)∞·V₋.

Proof. 𝐪₀ = (−Ψ₀, p²·Ψ₁)ᵀ in the base p (by the sign rules of v60 §1). Since det(V₊, V₋) = −2t, the claim is equivalent to its two projections. The first is A₁·(𝐪₀)₂ − t·A₀·(𝐪₀)₁ = −t·𝔱·Π; with A₁ = Π·n₀, A₀ = p·Π·n₁ (v60) and t = −p this is p²Π·[n₀Ψ₁ − n₁Ψ₀] = p·𝔱·Π, which is (I2−) by Theorem 42. The second is t·B₀·(𝐪₀)₁ + B₁·(𝐪₀)₂ = t·S[θ]/(t²;t²)∞, which after multiplication by φ/Π and Theorem 43 (φB₁/Π = N₀[θ_j], φB₀/Π = −p·N₁[θ_{j+1}], φ = (t²;t²)∞Π²) is p²·(I2+), because S[θ] = −p·Σ_k p^{2k²+3k}θ_k/((Q;Q)ₖ(1 − p^{2k+1})). ∎

Remark. (I2−) has a second proof without recurrences: the Wronskian of a full and a truncated Rogers–Ramanujan-type sum is n₁·n₀^{≤k} − n₀·n₁^{<k} = [p^{2k²+3k}/(Q;Q)ₖ]·Σ_{l=0}^{k} [k; l]·p^{2l²+l}·n_{k+1+l} (by induction with the q-Pascal rule), and summing over k against (−1)ᵏp^{−k(k+1)} gives the same right side. It is not needed.

---

## 3. Consequences for the sign twist

Im τ < 0. N = n₊·V₊(R) + n₋·V₋(R) is the pair of kernel integrals of v39 §1 as evaluated in Theorem 38, M the matrix of state integrals; a prime means "at −1/τ".

**Theorem 45 (proved, given Theorems 20, 37, 38).**

- (i) n₋ = ½·[𝔱(R) − ρ₋·𝔱(P)].
- (ii) n₊ = R^{1/6}·𝔣(u)^{−2}·μ(½; τ) + ½·Δ(R) − ½·ρ₊·Δ(P), and n₊ + ρ₊·n₊′ = 0.
- (iii) N + M·N′ = 𝔱(R)·V₋(R) (Observation S1 of v57), and (1 + E)(N + M·N′) = 0 with E = M·M′ (Observation T of v39).

Proof. (i) and the first formula of (ii) are the two halves of the proof of Theorem 41 of v59, which used Theorem 40 (from Theorem 38) and the identities (P), (I1), (I2), (I3); these are now Theorems of v60 and Theorem 44 ((I1) uses Theorems 20, 37). For the second statement of (ii): ρ₊·P^{1/6} = i·c·R^{1/6}, 𝔣(−1/u) = 𝔣(u) and ρ₊ρ₊′ = 1 give

  n₊ + ρ₊n₊′ = R^{1/6}𝔣^{−2}·[μ(½; τ) + i·c·μ(½; −1/τ)] + ½Δ(R) − ½ρ₊Δ(P) + ½ρ₊Δ(P) − ½Δ(R),

and μ(½; τ) = (iτ)^{−1/2}·μ(½; −1/τ) = −i·c·μ(½; −1/τ) (Mordell's reciprocity; classical). (iii) M·V_±(P) = ρ_±·V_±(R) (Proposition T of v39, Proposition T′ of v59), so N + M·N′ = (n₊ + ρ₊n₊′)·V₊ + (n₋ + ρ₋n₋′)·V₋, and n₋ + ρ₋n₋′ = ½𝔱(R)(1 − ρ₋ρ₋′) = 𝔱(R) by (i), since ρ₋ρ₋′ = −1. E·V₋ = −V₋. ∎

So every solution of the continued law has the V₋-component ½·𝔱(R), with 𝔱 the tail series of v57, for which Theorem 42 gives the closed form (p;p²)∞·Σ p^{2k²+3k+1}/((p²;p²)ₖ(1 − p^{2k+1})), p = −R.

**Theorem 46 (proved, given Theorems 20, 37, 38 and (L1), (L3)).** Let Ω₀(t) = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4(−t;t²)²∞) and W\* = Ω₀ + Δ. Then

  n₊ = ½·[W\*(R) − ρ₊·W\*(P)],  N = G\*(R) − M·G\*(P),  G\* = ½·𝔱·V₋ + ½·W\*·V₊.

The solutions of the continued law G = N + M·G′ are exactly G\*(R) + s(τ)·V₊(R) with s(τ) = ρ₊(τ)·s(−1/τ).

Proof. Lemma P13 of v59: μ(½; τ) = H₀(τ) − i·c·H₀(−1/τ) with H₀ = ½·R^{−1/6}·𝔣(u)²·Ω₀(R) (the definition of Ω₀; (I4) is not used). So R^{1/6}𝔣^{−2}·μ(½; τ) = ½Ω₀(R) − ½ρ₊Ω₀(P); add Theorem 45 (ii). The formula for N follows with Theorem 45 (i) and the two eigen-relations. The last statement is the splitting of v57 §1: the V₋-component of a solution is unique, the V₊-component is determined up to solutions of s = ρ₊s′. ∎

**What S2 says now.** With Theorem 39 (given (L)): Observation S2 of v57, n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R;R²)∞·k₂Π₂(τ), holds if W\* = W = s₀ + (−t;t²)∞·(¼μ(−t) − A(t)), which is (I4). By Theorem 46, S2 is equivalent to e(R) = ρ₊·e(P) for e = W\* − W; (I4) says e = 0. (The relation e(R) = ρ₊e(P) alone does not force e = 0: ρ₊ρ₊′ = +1, this is the free direction.) v64 proves (I4) (Theorem 48 there, given three formulas from the literature): W\* = W and G\* = G, the solution of v58 (added 30 Nov 2026).

Checks: §4 line c.

---

## 4. Numerics (`psi_star/v61/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | (I2−), p·(I2+) as exact power series | true to p⁶⁰⁰ |
| a | Σ_j [s; j](−1)ʲQ^{j(j−1)/2} = 0 as polynomials, 1 ≤ s ≤ 30 | true |
| b | Lemma P15 for i ≤ 5 (relative), at p = 0.3, −0.2 + 0.35i, 0.45 − 0.3i | ≤ 3·10⁻²⁶ |
| b | Lemma P16 with I = 7 for Y = n and Y = Υ (the boundary term is 2·10⁻⁴ to 10⁻²) | ≤ 9·10⁻³¹ |
| b | Z = 0 (25 terms) | ≤ 10⁻²⁰ |
| c | n₊ + ρ₊n₊′ = 0 at τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i | ≤ 2.1·10⁻²³ |
| c | G\* = N + M·G\*′ at the same τ | ≤ 3·10⁻²³ |
| c | W\* − W at R and at P ((I4), open) | ≤ 1.5·10⁻²³ |

---

## 5. Open

1. **(I4)**: W\* = W, that is

     s₀ − S[θ]/((−t;t²)∞(t²;t²)∞) = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4(−t;t²)²∞) − (−t;t²)∞·(¼μ(−t) − A(t)).

   Material from v60, v61 for the left side, in the base p: s₀ = Π·Σ_{N≥0} p^{(N+1)(N+2)/2}·H_N/((p;p)_N(1 − p^{N+1})) with the Galois numbers H_N = Σ_m [N; m]_p (as Theorem 42, with w̃_{m+1} = p^m·w̃_m + (−1)^m; checked as power series to p¹¹⁹), and S[θ] = −Σ_{I≥1} pᴵ·Υ_I. The right side needs the definitions of μ, A, B; a route through their Appell–Lerch forms was not tried. Tried in v62 without success: v62 does not prove (I4); it gives the solution of Theorem 46 in the form G\* = 𝐪₀/(−t;t²)∞ + ½Ω₀V₊ and (I4) in a form without B: s₀ − Δ = μ(t²)/Π² − ½Πμ(−t) − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π² (true to t⁴⁰⁰). Done in v64 (Theorem 48 there, given three formulas from the literature): W\* = W and G\* = G, the solution of v58.
2. Theorems 45, 46 rest on Theorem 38 (v56), Theorem 37 (v55) and Theorem 20 (v30). Theorem 46 also on (L1), (L3), which were read through an automatic extraction and checked numerically; a proof of these in the style of v51 would remove the literature. v65 gives Theorem 46 a form that needs no literature (Theorem 50 there): the Mordell law of Lemma P13 is proved directly for the Lambert series 𝔪 (Theorem 49), and G = ½𝔱V₋ + ½[s₀ + (−R;R²)∞𝔪(−R)]V₊ solves the law given Theorems 20, 37, 38 only.
3. Unchanged: a canonical choice of the solution (v58 §4 item 1); ψ₁\*.

---

## 6. Scripts (`psi_star/v61/`)

- `w1_wronskian.py [a b c] [order]`: the checks of §4 (a: 5 seconds at order 600; b: 35 seconds; c: 8 seconds). Uses `../v57/w1_twist.py` for part c.
- `run_log.txt`: the complete output. `README.md`: requirements.
