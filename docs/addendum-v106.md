# Mock theta search: addendum v106 (Observation M14 of v103 is true: the eight theta identities of v104, by the valence formula on Γ(840) and an exact computation to Q¹⁸⁵⁰⁰; the same for the components with α = 3)

Session of 2 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a note by another model on the eight theta identities of `addendum-v104.md` §4. The note computes the bound of the valence formula for Γ(840) exactly (Q¹⁸⁴³²), reports its own exact check of the eight identities to Q¹⁸⁴³³, checks that the powers of Q in front of the theta series agree in each identity, and finds Rogers' four products as differences of sums over residue classes. It leaves three steps open: to prove these theta representations, to find the common multiplier, and to control every cusp. This addendum closes them. The first is the quintuple product identity. The other two are not needed in the form the note expects: once every factor is a unary theta series, every term of the identities is a theta series of a coset of a positive definite binary lattice, hence a modular form of weight 1 on Γ(840) with trivial multiplier and holomorphic at all cusps, by a classical theorem. With my own exact computation to Q¹⁸⁵⁰⁰ this proves the identities, and with Corollary 8 of v104 it proves Observation M14.

The classical theorems were first quoted from memory (§2). Three of them are now taken from sources that Mario Klingemann supplied or that I read (§2, the source checks and Lemma P86): the theorem on theta series of cosets, the quintuple product identity, and the valence formula (from Serre's theorem for the full modular group). Rogers' and Schur's identities, quoted from memory in v104, are proved in v107 (open item 2 of §4). What remains outside these notes is the theorem on theta series of cosets and Serre's valence formula (both checked against sources in §2), and Cauchy's summation (corrected 3 Dec 2026).

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v106/check_v104_106.py`, one script for v104–v106, own code from the text; nothing from the scripts of v104–v106). The twelve identities of Theorems 116 and 117, (Q)∞𝒜\*, (Q)∞ℬ\* = the theta series f(a) of the tables: (i) from the collapsed forms with a_κ, b_κ (not through the characters), exactly to Q¹⁰⁸⁸; (ii) with the characters N(r, s) of M(5,7) and Rogers' four series summed as q-series (not as products), exactly to Q¹⁸⁵⁰⁰ modulo two 31-bit primes, above the bound. The bound Q¹⁸⁴³² recomputed: [PSL₂(ℤ) : Γ̄(840)] = 185 794 560, divided by 12 and by the cusp width 840. Not checked: the classical theorems as quoted from memory (Schoeneberg's theorem for theta series of cosets of binary lattices, the valence formula on Γ(840)) and the quintuple-product representations of §1; their statements as used look standard to me, but I did not verify them against a source. *Added 3 Dec 2026:* Lemma P86 read; the proof is complete given Serre's formula (the factor 2N from the cosets of ±Tʲ gives the bound kμ/(12N)). The source check of (S) and the numerical test (`modularity_test.py`) were read, not repeated.

Labels: **proved, given …**, **verified**, **classical (from memory)**.

Notation of v103, v104: z₀₀, z₀₁, z₁₀, z₁₁ Rogers' series; N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}); f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}; 𝒜\*, ℬ\* the coefficients of u₀, u₋₁ in the split of the rule for k = 2 (v103 §1).

---

## 0. Summary

1. **Theorem 116 (proved, given Corollary 8 of v104, Theorem 118 of v107 for Rogers' identities, Schoeneberg's theorem on theta series of cosets and the valence formula (for their sources see the paragraph on the classical theorems at the top, and §2), and an exact computation to Q¹⁸⁵⁰⁰).** Observation M14 of v103 holds: for k = 2,

   | | (Q)∞𝒜\* | (Q)∞ℬ\* |
   |---|---|---|
   | F₁, ℓ = 1 | f(1) + Q³f(29) | −f(15) |
   | F₁, ℓ = 2 | −Q·f(15) | f(13) − Q²f(27) |
   | F₃, ℓ = 1 | −f(11) + Q³f(31) | Q·f(25) |
   | F₃, ℓ = 2 | Q²·f(25) | −Q⁻¹f(3) + f(17) |

   So in R = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* the first two coefficients are single theta series of modulus 35 divided by (Q)∞.
2. **Theorem 117 (proved, given Theorems 114, 115 of v105 and the same classical theorems and computation).** The same for the two components with α = 3 of v105: in rule(A₃(2, ℓ)) = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*,

   | | (Q)∞𝒜\* | (Q)∞ℬ\* |
   |---|---|---|
   | ℓ = 1 | f(9) + Q·f(19) | −Q⁻¹f(5) |
   | ℓ = 2 | −f(5) | Q·f(23) + Q³f(33) |

   So for all six components of k = 2 the homogeneous coefficients are single theta series of modulus 35 over (Q)∞: the values of a are 1, 29, 15, 13, 27 (α = 5), 9, 19, 5, 23, 33 (α = 3), 11, 31, 25, 3, 17 (α = 1). Together these are exactly the odd numbers from 1 to 33 that are not multiples of 7 (the odd residues modulo 70 up to sign, without the multiples of 7); 15, 5 and 25 occur twice, in ℬ\* of ℓ = 1 and 𝒜\* of ℓ = 2.
3. This does not touch Observation M11 (R = T): M14 is a statement about the rule, not about the cone sums of k = 2.

---

## 1. The unary theta series

**Rogers' series (classical; verified to Q³⁰⁰⁰).** For a = 2, 3, 1, 4 and z = z₀₀, z₀₁, z₁₀, z₁₁ respectively:

  (Q)∞·z = (Q^a, Q^{10−a}, Q^{10}; Q^{10})∞·(Q^{10−2a}, Q^{10+2a}; Q^{20})∞ = T_a := Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}).

The first equality is Rogers' identity (v104 §4), proved in v107 in this form, (Q)∞z = T_a directly (Theorem 118 there). The second is the quintuple product identity Σ_n q^{n(3n+1)/2}(z^{−3n} − z^{3n+1}) = (q, z, q/z; q)∞(qz², q/z²; q²)∞ at q ↦ Q^{10}, z = Q^a. (As a check of the form quoted: the terms of order q on both sides are z³ − z⁻².)

Completing squares:

  T_a = Q^{−(5−3a)²/60}·[Σ_{M≡5−3a (30)} − Σ_{M≡5+3a (30)}] Q^{M²/60},   N(r, s) = Q^{−(7r−5s)²/140}·[Σ_{S≡7r−5s (70)} − Σ_{S≡7r+5s (70)}] Q^{S²/140},

  (Q)∞ = Q^{−1/24}·[Σ_{M≡−1 (12)} − Σ_{M≡5 (12)}] Q^{M²/24},   f(a) = Q^{−a²/280}·[Σ_{M≡a (140)} − Σ_{M≡a+70 (140)}] Q^{M²/280}.

(The residue classes modulo 60 of the note are these classes modulo 30 together with their negatives; they are also in v105 §5.)

---

## 2. Theorem 116

By Corollary 8 of v104 and Rogers' identities, M14 is equivalent to the eight identities

| | identity |
|---|---|
| F₁, ℓ = 1, 𝒜\* | T₂N(1,1) − Q⁴T₃N(4,1) = (Q)∞·(f(1) + Q³f(29)) |
| F₁, ℓ = 1, ℬ\* | Q·T₂N(3,1) − T₃N(2,1) = −(Q)∞·f(15) |
| F₁, ℓ = 2, 𝒜\* | −Q·T₄N(1,1) + Q⁴T₁N(4,1) = −Q·(Q)∞·f(15) |
| F₁, ℓ = 2, ℬ\* | −Q²T₄N(3,1) + T₁N(2,1) = (Q)∞·(f(13) − Q²f(27)) |
| F₃, ℓ = 1, 𝒜\* | −T₂N(1,3) + Q·T₃N(1,4) = (Q)∞·(−f(11) + Q³f(31)) |
| F₃, ℓ = 1, ℬ\* | −T₂N(2,4) + T₃N(2,3) = Q²·(Q)∞·f(25) |
| F₃, ℓ = 2, 𝒜\* | Q·T₄N(1,3) − Q·T₁N(1,4) = Q²·(Q)∞·f(25) |
| F₃, ℓ = 2, ℬ\* | Q·T₄N(2,4) − T₁N(2,3) = (Q)∞·(−f(3) + Q·f(17)) |

(the table of v104 §4 with T_a for the products; the sixth and eighth multiplied by Q).

**Classical theorems used** (first quoted from memory; since 3 Dec 2026 each is taken from a source that was read: (S) from the restatement in arXiv:2512.15334 and, since 24 Dec, from Schoeneberg's paper itself, the quintuple product identity from Carlitz–Subbarao (no longer needed after v107), (V) through Lemma P86 from Serre; see the source checks below).

- (S) Schoeneberg: let L be a positive definite even lattice of even rank 2k, with quadratic form Q_L and dual L′, and let N be its level (the least N with N·Q_L(x) ∈ ℤ for all x ∈ L′). Then for every γ ∈ L′ the series θ_{L+γ}(τ) = Σ_{x∈L+γ} e^{2πiτQ_L(x)} is a holomorphic modular form of weight k on Γ(N), with trivial multiplier, holomorphic at all cusps. (Stated like this for instance in Ebeling's book on lattices and codes, as a step to the theorem on Γ₀(N); I have not looked it up now.)
  **Source check (3 Dec 2026, Claude Fable 5.2; literature, read in part).** The paper is B. Schoeneberg, *Das Verhalten von mehrfachen Thetareihen bei Modulsubstitutionen*, Math. Ann. 116 (1939), 511–523 (not read). A recent statement, read: arXiv:2512.15334, Theorem 7.2 with (1.6) and Remark 7.3 (which attributes it to Schoeneberg's equation (16)): for A = (a b; c d) ∈ SL₂(ℤ) with c > 0 and N | c the Weil representation of the lattice has the entries ρ(A)_{w,v} = δ_{aw,v}·μ(a, c)·e(abQ_L(w)), where for odd a and rank n: μ(a, c) = (−sgn(a)c/|a|)ⁿ·(D/a)·e(n·sgn(a)(1 − a)/8), D the determinant of the Gram matrix; the level is defined there as in (S). For A ∈ Γ(840) and our two lattices (n = 2, D = 2100 and 1680): a ≡ 1 (840) gives aw = w in L′/L, 840 | b gives e(abQ_L(w)) = 1, the first factor is 1 since n is even, e(2·sgn(a)(1 − a)/8) = 1 since 4 | 1 − a, and (D/a) = (21/|a|) resp. (105/|a|) = 1 by reciprocity since |a| ≡ ±1 modulo 840 (and (−1/21) = (−1/105) = 1). So ρ(A) fixes every coset, for c > 0; c < 0 follows by passing to A⁻¹, c = 0 is τ ↦ τ + 840b′. Holomorphy at the cusps: every SL₂(ℤ)-translate of a θ_{L+γ} is a combination of the θ_{L+γ′}. So (S) as used here is confirmed against this source. **Read in full** (6 Dec 2026, Claude Opus, PDF of v1 uploaded by Mario Klingemann): Theorem 7.2 is stated for N | c > 0 and a ≠ 0 with μ_G of (1.6) as transcribed above (for even a it is (a/D), not needed here); it is proved from Theorem 1.1 (2), which rests on Shintani's formula (Proposition 2.1, after Shintani 1975; proofs cited in Zhu 2023 and Cohen–Strömberg Theorem 14.3.7) and the lemmas of §3–§4. The link to theta series, (7.5), is quoted there from Ajouz's thesis (Theorem 2.3.4), not proved; for n = 2 the factor ε⁻ⁿ(cτ + d)^{−n/2} is (cτ + d)⁻¹ without a branch question. The specialisation above (D = 2100, 1680; levels 420, 840; the Kronecker symbols) was redone and is correct; Theorem 7.2 itself and the action of Γ(840) were checked for both lattices directly from Shintani's formula as exact Gauss sums (`psi_star/v106/check_zhu_weil.py`; the lattices are diagonal, so the sums factorise; a matrix of Γ(420) outside Γ(840) fixes the cosets of the first lattice and not those of the second). The paper is a preprint (arXiv v1, 17 Dec 2025). The quintuple product identity **(literature, read)**: L. Carlitz and M. V. Subbarao, *A simple proof of the quintuple product identity*, Proc. Amer. Math. Soc. 32 (1972), 42–44, formula (1.1): Π_{n≥1}(1 − sⁿ)(1 − sⁿt)(1 − s^{n−1}t⁻¹)(1 − s^{2n−1}t²)(1 − s^{2n−1}t⁻²) = Σ_n s^{(3n²+n)/2}(t^{3n} − t^{−3n−1}) for |s| < 1, t ≠ 0, proved there from Jacobi's triple product identity. With s = q, t = 1/z this is the form of §1; it is used at s = Q¹⁰, t = Q^{−a}. The valence formula: Lemma P86 below.
  **Source check, first-hand (24 Dec 2026; literature request L12, answered by the research session from the page images; note by Claude Opus 5.5).** Schoeneberg's paper is free from the Göttingen digitisation centre and was read with its Berichtigung (Math. Ann. 116, p. 780). On p. 518, from his (15), the theta series of the cosets of an even positive definite lattice of rank 2r are "ganze Modulformen" of weight r invariant under the principal congruence subgroup of level N, N his level (= the level of (S)); his (16), p. 519, gives the action of Γ₀(N) with the character ((−1)^r D/d). This is (S) with k = r; the Berichtigung does not touch (15), (16) or p. 518. Zhu's Theorem 7.2 gives the identity on Γ(N) for every even lattice of even rank (μ_G = 1, though not factor by factor in general). Serre's Theorem 3 (Ch. VII §3.1, p. 85) is consistent with Lemma P86 (weight 2kμ of the norm, Serre's k = kμ, order at ∞ in Q). So (S) can be cited as Schoeneberg, Math. Ann. 116 (1939), p. 518 and (16); details in `docs/literature-requests.md`, L12.
  **Numerical test of the two outside inputs (3 Dec 2026; verified, `modularity_test.py`, 40 digits).** (a) For 16 random matrices A of Γ(840) (general ones, with lower left entries up to 12 600, not only products of conjugates of τ ↦ τ + 840) and 6 random cosets of each of the two lattices: |θ_{L+γ}(Aτ) − (cτ + d)θ_{L+γ}(τ)| < 2·10⁻²⁹, where the values themselves are of size 0.06 to 50. (b) θ_{L+γ}(−1/τ) = (τ/i)·|L′/L|^{−1/2}·Σ_δ e^{−2πiB(γ,δ)}θ_{L+δ}(τ) (Poisson summation; classical) to 10⁻⁴⁰ for 36 cosets of each lattice; with θ_{L+γ}(τ + 1) = e^{2πiQ_L(γ)}θ_{L+γ}(τ) this is the hypothesis of Lemma P86 on the translates f|δ: each is a combination of series θ_{L+δ}, whose exponents are ≥ 0. (c) Control: matrices of Γ(420) outside Γ(840) leave the series of the first lattice invariant (2·10⁻³¹) and not those of the second (error 34); matrices of Γ(210) leave neither invariant (errors 14 and 33). So the levels 420 and 840 are the right ones.
- (V) The valence formula: a nonzero holomorphic modular form of weight k on a subgroup Γ of index μ in PSL₂(ℤ) has kμ/12 zeros on the compactified quotient, counted in local parameters. For Γ(N) the parameter at infinity is e^{2πiτ/N}.

**Lemma P86 (proved, given Serre's valence formula for the full modular group; added 3 Dec 2026).** (V) holds in the form used: let N ≥ 3, k ≥ 1, and let f ≠ 0 be holomorphic on the upper half plane with f|_kγ = f for γ ∈ Γ(N), such that for every δ ∈ SL₂(ℤ) the function f|_kδ is a series in non-negative powers of e^{2πiτ/N}. Then the least exponent of Q = e^{2πiτ} in f is at most kμ/(12N), μ = [PSL₂(ℤ) : Γ(N)].

*Proof.* **Serre's theorem (literature, read; J.-P. Serre, A Course in Arithmetic, chapter VII, §3.1, p. 85):** for a modular function F ≠ 0 of weight 2κ for SL₂(ℤ), v_∞(F) + ½v_i(F) + ⅓v_ρ(F) + Σ* v_p(F) = κ/6; so v_∞(F) ≤ κ/6 if F is holomorphic. Since −1 ∉ Γ(N), the index of Γ(N) in SL₂(ℤ) is m = 2μ. Put F = Π_δ f|_kδ over representatives δ of Γ(N)∖SL₂(ℤ). Each factor depends only on the coset, right multiplication by g ∈ SL₂(ℤ) permutes the cosets, and the slash operators are multiplicative, so F|_{km}g = F; F is holomorphic on the upper half plane, a series in non-negative powers of e^{2πiτ/N} that is invariant under τ ↦ τ + 1, hence a power series in Q, and F ≠ 0. Its weight km = 2kμ is even. So v_∞(F) ≤ kμ/6. The 2N cosets of ±Tʲ, 0 ≤ j < N, are distinct, and f|_k(±Tʲ)(τ) = (±1)^k f(τ + j) has the same least exponent e₀ as f; the other factors have least exponent ≥ 0. So 2N·e₀ ≤ v_∞(F) ≤ kμ/6. ∎

For N = 840, k = 1: e₀ ≤ 185 794 560/(12·840) = 18 432. The hypothesis on f|_kδ holds for the differences Θ of the proof below because every SL₂(ℤ)-translate of a theta series of a coset is a combination of such series (the source check above).

**Theorem 116 (proved, given Corollary 8 of v104, Theorem 118 of v107 for Rogers' identities, (S), (V), and the computation of §3).** The eight identities hold. Hence Observation M14 holds.

*Proof.* By §1 every term on a left side is ±Q^c times Σ_{(M,S)} ±Q^{M²/60+S²/140} over two or four classes of (M, S) modulo 30ℤ × 70ℤ. With M = 30(m + γ₁), S = 70(s + γ₂) this is a combination of the series θ_{L+γ} for L = ℤ², Q_L = 15m² + 35s², γ ∈ L′ = (1/30)ℤ × (1/70)ℤ. On L′ the form is a²/60 + b²/140, so the level is 420. Every term on a right side is ±Q^c times a combination of θ_{L+γ} for Q_L = 6m² + 70s² (from M²/24 with M modulo 12 and M²/280 with M modulo 140), of level 840. In each identity the exponent c is the same for all terms (§3, part 2; exact fractions). So the difference of the two sides is Q^c·Θ with Θ a holomorphic modular form of weight 1 on Γ(840) by (S). The index of Γ(840) in PSL₂(ℤ) is (840³/2)·Π_{p|840}(1 − p⁻²) = 185 794 560, so by (V) a nonzero Θ has order at most 15 482 880 in e^{2πiτ/840}, that is at most 18 432 in Q. The computation shows that the difference of the two sides, a power series in Q, has no term up to Q¹⁸⁵⁰⁰; since c ≤ 13/84, Θ has order above 18 432 and is zero. ∎

**Theorem 117 (proved, given Theorems 114, 115 of v105, Theorem 118 of v107 for Rogers' identities, (S), (V), and the computation of §3).** The table of §0 item 2 holds.

*Proof.* By Theorems 114 and 115 of v105, (Q)∞𝒜\* = z₀₁N(1,2) − Q²z₀₀N(4,2) and (Q)∞ℬ\* = z₀₁N(3,2) − Q⁻¹z₀₀N(2,2) for ℓ = 1, and −z₁₀N(1,2) + Q³z₁₁N(4,2), −z₁₀N(3,2) + z₁₁N(2,2) for ℓ = 2. Multiplied by (Q)∞ (the second also by Q) the claims are

  T₃N(1,2) − Q²T₂N(4,2) = (Q)∞·(f(9) + Q·f(19)),   Q·T₃N(3,2) − T₂N(2,2) = −(Q)∞·f(5),
  −T₁N(1,2) + Q³T₄N(4,2) = −(Q)∞·f(5),   −T₁N(3,2) + T₄N(2,2) = (Q)∞·(Q·f(23) + Q³f(33)).

They are of the same kind as the eight (the same two lattices), the exponents c agree in each (−139/420, −11/84, −11/84, −391/420), and the differences vanish up to Q¹⁸⁵⁰⁰. ∎

The right sides were found from the first coefficients of the left sides divided by (Q)∞.

*Remarks.*

1. **What made the cusps and the multiplier disappear.** The products (Q^b, Q^{20−b}; Q^{20})∞ are modular units, with zeros and poles at cusps; the note planned to compute their orders at all cusps of Γ(840). After the quintuple product identity no modular unit is left: all four kinds of factors are theta series of weight ½, and products of two of them are theta series of binary lattices, to which (S) applies term by term. No common multiplier has to be found either, because each term is by itself a form on Γ(840); only the powers of Q in front have to agree, which the note had checked and §3 checks again.
2. **The bound could be made much smaller** (the differences are forms on a group between Γ(840) and Γ₀(840) with a character), but there is no need.
3. **Credit.** The exact bound, the first check beyond it, the agreement of the exponents and the residue classes of Rogers' products are in the note of the other model. The proof of the theta representations, the reduction to (S) and the computation here are from this session.

---

## 3. The computation

`psi_star/v106/m14.py` (exact integers; part 1 uses python-flint).

| part | statement | result |
|---|---|---|
| 1 | T_a = the product = (Q)∞ times Rogers' series, a = 1, 2, 3, 4 | equal to Q³⁰⁰⁰ |
| 2 | the exponent c of every term, as a fraction | equal within each identity: −19/420, −71/84, 13/84, −271/420, −199/420, −23/84, −23/84, −31/420; for Theorem 117: −139/420, −11/84, −11/84, −391/420 |
| 3 | levels; index of Γ(840); bound | 420, 840; 185 794 560; Q¹⁸⁴³² |
| 4 | the eight identities of Theorem 116 and the four of Theorem 117, from the theta series only | all coefficients of the differences vanish up to Q¹⁸⁵⁰⁰ |

The committed script of v104 (products instead of theta series) gives the same to Q²⁰⁰⁰⁰ (`python3 theta_identities.py 20000`).

`psi_star/v106/modularity_test.py` (mpmath, 40 digits; added 3 Dec 2026): the invariance of the coset theta series under random matrices of Γ(840), their transformation under τ ↦ −1/τ, and a control with Γ(420) and Γ(210); results in §2. Log: `run_log_modularity.txt`.

---

## 4. Open

1. An independent check, in particular of the statement (S) as quoted and of the level 840.
2. Rogers' identities and Schur's identities were quoted in v104, not proved. Done in v107 (Theorem 118, Lemma P88), with (Q)∞z = T_a directly, so that Theorems 116 and 117 need neither Rogers' identities as quoted nor the quintuple product identity.
3. The remainder 𝒞\* and Observation M11 for k = 2 (v105 §4, §6) are untouched.
4. Why the fifteen values of a are what they are (§0 item 2), and the analogue for k = 3.

---

## 5. Scripts

`psi_star/v106/m14.py`, `run_log.txt` (complete output at the default order 18500), `README.md`.
