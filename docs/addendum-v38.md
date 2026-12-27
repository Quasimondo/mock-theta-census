# Mock theta search: addendum v38 (the other side of the real axis: the kernel integrals turn mock theta functions into false theta functions)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the open questions of `docs/related-dual-false-theta.md` (Claude Opus 5.5), which compares the project with Jagadale (arXiv:2610.00516) and Costin–Dunne–Saraeb (arXiv:2609.40276). I did not read the two papers; what I use of them is what that note reports. Scripts and output are in `psi_star/v38/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v38/check_v38.py`, own code: the kernel integrals and the line choice of my v34–v36 check; a spot check). Below the axis I take Φ_b from the product formula at 1/b (Φ_b = Φ_{1/b}), a different continuation route from the unitarity used here.

*Results named for the map (Claude Opus, 9 Dec 2026; no new script):* Observation F2 is Theorem 34 of v52, as the label says; my check of v51, v52 (`psi_star/v52/check_v51_52.py`) tested Theorem 34 below the axis at three x against the continuation by quadrature (2·10⁻³¹).
- (i) Above the axis N(i) agrees with v36 to the 12 digits shown.
- (ii) Observation F1 at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.1 − 0.5i: |G₀ − Θ₁/2| and |G₁ + Θ₇/2| ≤ 1.3·10⁻²¹. My own characters and series were used for Θ₁ and Θ₇.
- (iii) Observation W: the level-60 sine matrix maps span(u₁, u₇) to itself to 8·10⁻¹⁵, and is −𝒮 there to 2·10⁻¹⁵.

Proposition X was read, not re-derived; it is a two-line argument. Observation F2 (ψ₀, ψ₁) was not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **from memory**.

Notation of v36. r = e^{πiτ}, R = 1/r = e^{−πiτ}; Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ; 𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]; N(τ) the pair of kernel integrals of Theorem 28 (i). For the type y = −q: q = e^{2πix}, Q = 1/q.

The false theta functions. Let A, B be the two functions of Lawrence–Zagier type for the Poincaré sphere (from memory; defined here by their series):

  A(q) = Σ_{n>0} χ_A(n)·q^{(n²−1)/120} = 1 + q + q³ + q⁷ − q⁸ − q¹⁴ − q²⁰ − q²⁹ + q³¹ + …,  χ_A = +1 on n ≡ 1, 11, 19, 29, −1 on n ≡ 31, 41, 49, 59 (mod 60),
  B(q) = Σ_{n>0} χ_B(n)·q^{(n²−49)/120} = 1 + q + q² + q⁴ − q¹¹ − q¹⁵ − q¹⁸ − q²³ + q³⁷ + …,  χ_B = +1 on n ≡ 7, 13, 17, 23, −1 on n ≡ 37, 43, 47, 53 (mod 60).

---

## 0. Summary

1. **The crossing (Proposition X, proved).** N(τ) is holomorphic on the cut plane ℂ \ (−∞, 0] (v35). On the upper half-plane the law Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ) does not determine Φ̃. Continued to the lower half-plane, the same law has exactly one solution, and it is explicit:

     G(τ) = ½·[ N(τ) + (−iτ)^{−1/2}·𝒮·N(−1/τ) ].

   (This is the argument of Costin–Dunne–Saraeb, as the note describes it: 𝒮² = 1 and a sign of the square roots.)
2. **The solution is a pair of false theta functions (verified to 10⁻²¹ at five points).**

     G(τ) = ( ½·R^{1/120}·A(−R), −½·R^{49/120}·B(−R) ).

   So on the other side φ₀(r) becomes ½·A(−1/r) and φ₁(r) becomes −½·B(−1/r).
3. **The same for ψ₀, ψ₁ (verified to 10⁻²⁰ at four points).** With the formula of Theorem Z at z = 1 continued below the axis, ψ₀(q) becomes −½·A(Q²) and ψ₁(q) becomes −½·Q·B(Q²): the false theta functions of the Poincaré sphere at the nome Q² = q⁻².
4. **What this says about the state integrals.** One holomorphic function, the kernel integral, is the period function of the mock theta pair above the real axis and of the false theta pair below it. The matrix of state integrals realises the mock ↔ false correspondence of q → 1/q for the fifth-order functions, with a factor ½.
5. **The S-matrix (verified).** 𝒮 is minus the sine matrix √(2/60)·sin(πab/60) of level 60 restricted to two 8-term combinations u₁, −u₇; the false theta functions of item 2 are exactly these combinations. So Theorem 28 is a law of level p = 60 in the variable r², not p = 30 with a = 1, 7.
6. **Not done.** A proof of items 2 and 3 (done later: v51, v52; see open item 1 of §7). The other side for general z, and for the sign twists.

---

## 1. The crossing

**The continued law.** By the Corollary of v35 §1 the kernel integrals of the fixed point are holomorphic in τ on ℂ \ (−∞, 0], so N is. Let c(τ) = e^{πi/4}·τ^{−1/2} with the principal root; it is holomorphic on the cut plane and equals (−iτ)^{−1/2} on the upper half-plane. The map τ ↦ −1/τ preserves each half-plane.

**Proposition X (proved).**

- (i) c(τ)·c(−1/τ) = +1 for Im τ > 0 and −1 for Im τ < 0.
- (ii) For Im τ > 0: N(τ) + c(τ)·𝒮·N(−1/τ) = 0 (v36), and the law G = c·𝒮·G∘(−1/τ) + N does not determine G: with one solution Φ̃, any Φ̃ + D with D(τ) = c(τ)·𝒮·D(−1/τ) is another.
- (iii) For Im τ < 0 the law G(τ) = c(τ)·𝒮·G(−1/τ) + N(τ) has exactly one solution among all functions on the lower half-plane, G = ½·[N + c·𝒮·N∘(−1/τ)]; it is holomorphic.

Proof. (i) τ = |τ|·e^{iθ}. For 0 < θ < π the principal argument of −1/τ is π − θ, so c(τ)·c(−1/τ) = e^{πi/2}·e^{−iθ/2}·e^{−i(π−θ)/2} = 1. For −π < θ < 0 it is −π − θ, and the product is e^{πi/2}·e^{−iθ/2}·e^{i(π+θ)/2} = −1. (ii), (iii) Insert the law at −1/τ into the law at τ, with 𝒮² = 1: G(τ) = c(τ)·c(−1/τ)·G(τ) + c(τ)·𝒮·N(−1/τ) + N(τ). Above the axis this is the relation for N and no condition on G. Below it reads 2G = N + c·𝒮·N∘(−1/τ). Conversely this G satisfies the law: c(τ)·𝒮·G(−1/τ) + N(τ) = ½·c·𝒮·N(−1/τ) + ½·c(τ)·c(−1/τ)·N(τ) + N(τ) = G(τ). ∎

So the homogeneous solutions, which make the law weak inside the disc, do not exist outside: the same asymmetry as in Lemma U (v31), by a different mechanism. Proposition X is the case E = −1 of Proposition H of v39.

---

## 2. The solution is a false theta pair

Put Θ₁(τ) = Σ_{n≥1} χ₁(n)·R^{n²/120} and Θ₇(τ) = Σ_{n≥1} χ₇(n)·R^{n²/120}, with the odd characters modulo 120 (χ(120 − n) = −χ(n))

  χ₁ = +1 on 1, 59; −1 on 11, 19, 29, 31, 41, 49;  χ₇ = +1 on 7, 17, 23, 37, 43, 53; −1 on 13, 47.

Since χ₁(n) = χ_A(n)·(−1)^{(n²−1)/120} and χ₇(n) = χ_B(n)·(−1)^{(n²−49)/120}: Θ₁ = R^{1/120}·A(−R), Θ₇ = R^{49/120}·B(−R).

**Observation F1 (verified here, 20 digits, five τ with Im τ < 0, real parts from −0.3 to 2.3; proved, given Theorem 33 of v51: Corollary A there is this statement).** G = ½·(Θ₁, −Θ₇), to 2·10⁻²¹.

Equivalent forms, for Im τ < 0:

- N(τ) + c(τ)·𝒮·N(−1/τ) = (Θ₁, −Θ₇)(τ). (Above the axis the left side is 0.)
- N(τ) = ½·[Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ)] with Θ̂ = (Θ₁, −Θ₇): below the axis the kernel integrals are half the period function of the false theta pair, as above the axis they are the period function of the mock theta pair.
- In the original functions: the other side of φ₀(r) is ½·A(−1/r) = ½·(1 − R − R³ − R⁷ − R⁸ − …), the other side of φ₁(r) is −½·B(−1/r).

Remarks.

- **The continuation is the analytic one.** Below the axis the 20-digit code uses Φ_b(s) = 1/conj Φ_{b̄}(s̄) (unitarity, continued) and the product formula at the conjugate modulus. The double-precision code uses Faddeev's integral for Φ_b, which is analytic across the positive real axis. The two agree below the axis to 7·10⁻¹⁵.
- **The factor ½.** The unique solution starts with ½, not 1. In Proposition X it is the ½ of an average. v51 explains it (Corollary A there, given Theorem 28 (ii); added 30 Nov 2026): N is the period integral of a weight-3/2 theta pair, and ½(Θ₁, −Θ₇) is its Eichler integral. This proves Observation F1 and also makes Observation W exact.
- **Not Σ(2,3,5) in R itself.** The combination with all signs + on 1, 11, 19, 29 would be A(R). What appears is A(−R): the sign (−1)^{(n²−1)/120} is the action of T (r → −r), which exchanges the types y = −q^{1/2} and y = q^{1/2}. So the other side of φ₀(−q) is ½·A(1/q).
- **A consistency with the literature as reported.** The note quotes Ẑ(−Σ(2,3,5)) = χ₀(q) − 2 from Jagadale. With Ramanujan's χ₀(q) = 2F₀(q) − φ₀(−q) and the other side ½·A(1/q) of φ₀(−q), the other sides of χ₀ and F₀ are tied together. v53 computes them: (χ₀ − 2)° = −(3/2)A(1/q) and (F₀ − 1)° = −½A(1/q). This replaces a guess (−A and −¼A) that the first version of this remark made (updated 30 Nov 2026).

---

## 3. ψ₀ and ψ₁

For the type y = −q there is no law of a pair into itself; the other side is defined through the exact formula. Theorem Z at a = 1 and a = 1 + x (z = 1 and z = q, T = 1/p) reads, for Im x > 0,

  ψ₁(q) = −i·P·[ J(1/b) − I(0)·φ₀(−p) − p⁻¹·I(1/b)·φ₁(−p) ],  ψ₀(q)/q = −i·P·q^{−1/2}·[ J(b + 1/b) − I(b)·φ₀(−p) − p⁻¹·I(b + 1/b)·φ₁(−p) ],

with the kernel integral J of the type y = −q and the four values of I of Proposition M (v24), which are pure powers. Below the axis all terms continue: J and P are holomorphic on the cut plane, the powers too, and φ₀(−p), φ₁(−p) are replaced by their other sides ½·A(1/p), −½·B(1/p) (§2 with r = −p; below the axis |p| > 1). Call the results ψ₁°, ψ₀°.

**Observation F2 (verified here, 20 digits; proved, given Theorem 34 of v52, which is this statement).** For Im x < 0:

  ψ₀°(x) = −½·A(Q²),  ψ₁°(x) = −½·Q·B(Q²),  Q = e^{−2πix}.

- Found from eight points on the line Im x = −0.5: the coefficients of Q⁰, …, Q⁷ are −½ at Q⁰, Q², Q⁶ for ψ₀° and at Q¹, Q³, Q⁵ for ψ₁°, and 0 otherwise, to 10⁻¹¹.
- Checked directly at four points, real parts from −0.4 to 1.2: 7·10⁻²¹.
- The same code above the axis, with φ₀(−p), φ₁(−p) in place of their other sides, reproduces the series ψ₁(q), ψ₀(q) (two points, in the log).

So, below the axis, the kernel integral of v12 at z = 1 is a bilinear expression in false theta functions,

  J(1/b) = −(i/(2P))·Q·B(Q²) + ½·I(0)·A(1/p) − (1/(2p))·I(1/b)·B(1/p),

the formula of Theorem Z with every series replaced by its other side. Observation F2 is proved in v52 (Theorem 34, given Theorems 16, 17 of v24): below the axis the kernel integral is the period integral on its second sheet.

Remarks.

- In the normalised form: q^{−1/60}·ψ₀(q) ↦ −½·Σ χ_A(m)·Q^{m²/60}, q^{11/60}·ψ₁(q) ↦ −½·Σ χ_B(m)·Q^{m²/60}: the Poincaré-sphere combinations in the variable Q², exponents m²/120 in Q².
- **General z.** Below the axis the trivial entry 𝒥(a) is not a function of z = e^{2πia} (it is not 1-periodic; Proposition U of v31). The false theta functions appear at the points where the dual series are φ₀, φ₁. What 𝒥(a) is for general a below the axis is open here; v55 answers it (Theorem 37).

---

## 4. The S-matrix and the level

Let e_a, 1 ≤ a ≤ 59, be the standard basis and M = (√(2/60)·sin(πab/60)) the sine matrix of level 60. Put

  u₁ = e₁ − e₁₁ − e₁₉ − e₂₉ − e₃₁ − e₄₁ − e₄₉ + e₅₉,  u₇ = e₇ − e₁₃ + e₁₇ + e₂₃ + e₃₇ + e₄₃ − e₄₇ + e₅₃.

**Observation W (verified here to 10⁻¹⁴; a finite identity, proved by exact arithmetic in v51: identity (F0) there).** M maps span(u₁, u₇) to itself, and in the basis (u₁, −u₇) it is −𝒮.

The coefficients of u₁, u₇ are the characters χ₁, χ₇ of §2 on 1 ≤ a ≤ 59, so Θ₁ and Θ₇ are the false theta functions Σ_a (u_j)_a·ψ_{60,a} in the variable r⁻² (exponents n²/240 there). Among sign patterns on the eight classes with a² ≡ 1 (mod 120), u₁ is the only one, up to sign, whose image is again of this form (a search over the 128 patterns, in the log).

This answers the point "not checked" in the note (§"Where it meets the project", item 1): 𝒮 is the restriction of a Weil-type S-matrix, at level 60 in the variable r² = e^{2πiτ}, and not at level 30 with a = 1, 7. In r the exponents are n²/120, but S acts as τ → −1/τ with r = e^{πiτ}, which is the S of the variable r². In this normalisation the pairs are 2Φ̃₀ ↔ Θ₁ and −2Φ̃₁ ↔ Θ₇.

---

## 5. The questions of the note

0. **The crossing for (φ₀, φ₁).** Yes: the unique solution is a pair of false theta series in r⁻¹ with exponents n²/120 (§1, §2); it is A(−R), B(−R), the T-twist of the Poincaré-sphere pair. It agrees with the continuation of the state integrals by construction: it is computed from them.
1. **The other side of ψ₁.** Yes at z = 1 (§3): −½·Q·B(Q²), and −½·A(Q²) for ψ₀; Poincaré-sphere type in Q². The state-integral matrix realises the correspondence at these points; for general z see the remark in §3.
2. **Normalisation.** The structure is that of a level-60 law (§4). Whether Theorem 28 is literally their (14) needs their normalisation of ψ∨, which I do not have; in ours the mock side is 2Φ̃₀, −2Φ̃₁ against Θ₁, Θ₇.
3. **Uniqueness.** Below the axis there is nothing to select (Proposition X). Above, the law alone leaves the homogeneous solutions, but Theorem Y′ is an identity for φ₀, φ₁ themselves, with the same N; so the pair is singled out by having the continued kernel integral as its remainder on both sides. Whether this is the dual with minimal c_eff was not checked.
4. **Fourier transform of the kernel.** Not attempted.

---

## 6. Numerical checks (`psi_star/v38/run_log.txt`, 20 digits)

| check | result |
|---|---|
| N(i) from the kernel integrals against v36 | 12 digits shown agree; imaginary parts 10⁻²² |
| Observation F1: \|G₀ − Θ₁/2\|, \|G₁ + Θ₇/2\| at τ = 0.6 − 0.7i, 1.1 − 0.5i, −0.3 − 0.9i, 0.2 − 0.4i, 2.3 − 0.8i | ≤ 1.9·10⁻²¹ |
| N(τ), double precision (Faddeev's integral) against 20 digits, at two points above and three below the axis | ≤ 7·10⁻¹⁵ |
| N at the real points 0.9 and 1.4 (double precision): second difference across the axis with step 0.02i | 1.2·10⁻⁴, 4·10⁻⁵ (the size of 4·10⁻⁴·N″; no jump) |
| Observation F2: coefficients of Q⁰ … Q⁷ from 8 points | −½ at the predicted places, others ≤ 2·10⁻¹¹ |
| the formula of §3 above the axis against the series ψ₁, ψ₀, two points | ≤ 5·10⁻²¹ |
| Observation F2 directly at x = 0.3 − 0.5i, −0.4 − 0.35i, 1.2 − 0.6i, 0.7 − 0.25i | ≤ 8·10⁻²¹ |
| Observation W: residual of the invariant subspace; the matrix against −𝒮 | 8·10⁻¹⁵; 12 digits shown agree |

---

## 7. Open, and what the note suggests

1. **A proof of F1 and F2.** By Proposition X it suffices to show that ½·(Θ₁, −Θ₇) satisfies the continued law, that is, that the period function of the false theta pair is the continuation of N. Two routes: the classical transformation of false theta functions with its Mordell-type integral, compared with the Mordell form of N (Theorem 28 (ii)), which continues across the positive real axis; or the evaluation of the kernel integral for |q| > 1 by residues. Done (added 30 Nov 2026): F1 is proved in v51 (Corollary A there, given Theorem 28 (ii)): N is the period integral of a weight-3/2 theta pair, and ½(Θ₁, −Θ₇) is its Eichler integral. F2 is proved in v52 (Theorem 34, given Theorems 16, 17 of v24): below the axis the kernel integral is the period integral on its second sheet.
2. **The other side for general z.** 𝒥(a) below the axis is entire in a, satisfies the two difference equations of Proposition U, and is a false theta function at a = 1. Is it a "false" Appell-type function of two variables? Answered in v55 (Theorem 37).
3. **The sign twists.** ψ₁\* (z = −1) is not mock modular (Theorem 19). What is its other side? The trivial row is available there too, but the dual series are not known functions. Treated in v39: there the continued law does not select an other side. Its double is a reflection, with one rigid and one free direction on each side of the axis.
4. **F₀ and χ₀.** Their other sides (§2, last remark), which would connect with Ẑ(±Σ(2,3,5)) as quoted in the note. Done in v53: (χ₀ − 2)° = −(3/2)A(1/q) and (F₀ − 1)° = −½A(1/q).
5. **Orders 7 and 11.** Costin–Dunne–Saraeb treat them; the project has no state-integral family for them. **Resolved in `docs/addendum-v287.md`** (Lemma P406 and Theorem 333 via `v53` Proposition P7 for all primes $p \ge 5$, plus self-contained $q$-reversal Bailey-pair proofs of $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$ in Lemma P407, Theorem 334, and Corollary 156).
6. Unchanged: the items of v37 §6.

---

## 8. Scripts (`psi_star/v38/`)

- `o1_other.py [a b c d] [digits]`: the checks of §6 (about 10 minutes).
- `other.py`: N from the kernel integrals at moduli in either half-plane, the solution G, the characters and the false theta series, A and B, the other side of ψ₁, ψ₀.
- `fad.py`, `common.py`, `a1_formula.py` (v30): unchanged. `run_log.txt`, `README.md`.
