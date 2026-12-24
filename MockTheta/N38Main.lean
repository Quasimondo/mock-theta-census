module

public import MockTheta.N38HLaw
public import MockTheta.N25Main2
public import MockTheta.N25EBase
public import QSeries.Arithmetic.BinQuadHecke
public import QSeries.Arithmetic.BinQuadGenus
import Mathlib.Tactic

/-!
# v235 Theorem 246, Corollary 100 and v244 Corollary 106 given only v244 Lemma P330

The class number input `n25_kHypH` of `MockTheta.N25Main2` (`H(D)` modulo `4` for
`D ≡ 11, 59 (mod 60)`) is proved here (`n38_kHypH`), from

* the recursion `H(Nℓ²) = (ℓ + 1 − (−N/ℓ))H(N) − ℓH(N/ℓ²)` (`BQF.card_red_mul_sq`, by counting
  the sublattices of index `ℓ`),
* Gauss's genus theory, `4 ∣ h(−D)` for squarefree `D` with `ω(D) ≥ 3`
  (`BQF.four_dvd_card_red`), and Rédei's `h(−pq) ≡ 2` or `0 (mod 4)` as `(p/q) = −1` or `+1`
  (`BQF.card_red_mul_mod_four`), both by genus characters and the bijections of the classes
  given by the sublattices of index `ℓ` for split primes `ℓ` (Dirichlet's theorem),

through the induction `n38_law` (`MockTheta.N38HLaw`). Hence v235 Theorem 246, Corollary 100 and
v244 Corollary 106 rest on the single hypothesis `n25_HypP330` (v244 Lemma P330).
-/

@[expose] public section

open Finset PowerSeries
open scoped NumberTheorySymbols

namespace MockTheta.N38

open MockTheta.N25 MockTheta.Z4 QSeries.Arithmetic

lemma n38_red_eq (D : ℕ) : BQF.red D = z4_red D := rfl

lemma n38_heckeHyp : n38_HeckeHyp := by
  intro N l hl hN4 hN3 hl2 hl3
  have := Fact.mk hl
  refine ⟨legendreSym l (-(N : ℤ)), fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [legendreSym.eq_zero_iff]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Dvd.dvd.neg_right (by exact_mod_cast h)
  · refine legendreSym.eq_one_or_neg_one l ?_
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    exact fun h' ↦ h (by exact_mod_cast h')
  · exact BQF.card_red_mul_sq hN4 hN3 hl2 hl3

lemma n38_genusHyp3 : n38_GenusHyp3 := fun D h4 hsq hω ↦ by
  have := BQF.four_dvd_card_red h4 hsq hω
  unfold n38_K
  exact_mod_cast this

lemma n38_genusHyp2 : n38_GenusHyp2 := fun p q hp hq hpq h4 ↦ by
  have := Fact.mk hp
  have := Fact.mk hq
  have := BQF.card_red_mul_mod_four hpq h4
  unfold n38_K
  rw [this, jacobiSym.legendreSym.to_jacobiSym]

open Classical in
/-- `H(D)` modulo `4` for `D ≡ 3 (mod 4)`, `3 ∤ D`, outside the case `D₀ = p`,
`v_p(D) ≡ 1 (mod 4)`, as the number of reduced forms. -/
theorem n38_K_mod_four {D : ℕ} (h4 : D % 4 = 3) (h3 : D % 3 ≠ 0) (h1 : ¬ n25_kOne D) :
    n38_K D % 4 = if n25_kHCase D then 2 else 0 :=
  n38_law n38_heckeHyp n38_genusHyp2 n38_genusHyp3 D h4 h3 h1

/-- **The Hurwitz class number modulo 4** (the hypothesis `n25_kHypH` of `MockTheta.N25T246`):
for `D ≡ 11, 59 (mod 60)` not of the form `p^{4a+1}m²`, `H(D)` is an integer, `≡ 2 (mod 4)` if
`D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and `(p/q) = −1`, and `≡ 0 (mod 4)` otherwise. -/
theorem n38_kHypH : n25_kHypH := by
  intro D hD h1
  have h4 : D % 4 = 3 := by omega
  have h5 : D % 5 = 1 ∨ D % 5 = 4 := by omega
  refine ⟨((z4_red D).card : ℤ), n25_e_H_eq h4 h5, fun hH ↦ ?_, fun hH ↦ ?_⟩
  all_goals
    have := n38_K_mod_four h4 (by omega) h1
    unfold n38_K at this
    rw [n38_red_eq] at this
    unfold Int.ModEq
  · rw [ite_eq_left hH] at this
    rw [this]; rfl
  · rw [ite_eq_right hH] at this
    rw [this]; rfl

/-! ## The tagged theorems -/

/-- **v235 Theorem 246**, given v244 Lemma P330: for `D = 60n − 1`, `c(n) = c(ψ₀; n)`
(`n ≥ 1`; also `c(f₀; n)` for odd `n`), and for `D = 60n + 11`, `c(n) = c(ψ₁; n)` (`n ≥ 0`;
also `c(f₁; n)` for even `n`), with `D = D₀f²`, `D₀` squarefree: (1) `c(n)` is odd iff
`D₀ = p` is prime (necessarily `p ≡ 11, 59 (mod 60)`) and `v_p(D) ≡ 1 (mod 4)`; (2) in every
other case `c(n)` is even, `c(n) ≡ 2 (mod 4)` iff `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`
and either `p, q ≡ ±7, ±17 (mod 60)`, `(p/q) = +1`, or `p, q ≢ ±7, ±17 (mod 60)`,
`(p/q) = −1`, and `c(n) ≡ 0 (mod 4)` otherwise.

Scope: both parts for the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)`, as `n25_Law246 c D` (encodings as at `n25_theorem246`: `n25_kOne`, `n25_kLaw246`,
`n25_kTwo`, `n25_kNP`, the Jacobi symbol `J(p | q)`). `H(D)` modulo `4`, which the text takes
from Hurwitz's formula, Gauss's genus theory and Rédei's theorem, is proved (`n38_kHypH`:
reduction theory, the recursion in `ℓ²`, genus characters; see the module docstring); the only
hypothesis is `hP : n25_HypP330` (v244 Lemma P330, through v244 Theorem 263).

[formalises: v235 Theorem 246 (given Lemma P330)] -/
theorem n38_theorem246 (hP : n25_HypP330) :
    (∀ n : ℕ, 1 ≤ n → n25_Law246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_Law246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_Law246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_Law246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_theorem246 hP n38_kHypH

/-- **v235 Corollary 100**, given v244 Lemma P330: with `D(n) = 60n − 1` (for `ψ₀`, and `f₀` at
odd `n`) or `60n + 11` (for `ψ₁`, and `f₁` at even `n`) and a prime `p ≥ 7` with `p ∥ D(n)`:
`c(n) ≡ 0 (mod 4)` if (a) `p ≡ ±7, ±17 (mod 60)` and `(D(n)/p | p) = −1`; (b)
`p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60)` and `(D(n)/p | p) = +1`; (c)
`p ≡ 11, 59 (mod 60)`, `D(n)/p` not a square and `(D(n)/p | p) = +1`; and (d) if
`ω(D₀) ≥ 3` or `v_p(D(n)) ≡ 3 (mod 4)` for some prime `p`.

Scope: `n25_kLaw100 c D` for the four sequences, with the encodings of `n25_corollary100`.
Theorem 246, which the text takes as given, is proved from the single hypothesis
`hP : n25_HypP330` (v244 Lemma P330); `H(D)` modulo `4` is `n38_kHypH`.

[formalises: v235 Corollary 100 (given Lemma P330)] -/
theorem n38_corollary100 (hP : n25_HypP330) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_corollary100 hP n38_kHypH

/-- **v244 Corollary 106**, given Lemma P330: Theorem 246 and Corollary 100 of v235 hold without
the numerical Observation M98; for each of `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; n)`
(`n` odd), `c(f₁; n)` (`n` even), with `D = 60n − 1`, resp. `60n + 11`: (1) `c(n)` is odd iff
`D₀ = p` is prime and `v_p(D) ≡ 1 (mod 4)`; (2) the law of Theorem 246 (2) modulo `4`; and
Corollary 100.

Scope: items 1, 2 and Corollary 100 for the four sequences in the encodings of
`n25_corollary106`. Observation M98 is not used: v244 Theorem 263 replaces it, given
`hP : n25_HypP330` (v244 Lemma P330, not formalised); the class number input (`H(D)` modulo
`4`: Hurwitz's formula, genus theory, Rédei's theorem in the text) is proved (`n38_kHypH`), so
"unconditionally" means given Lemma P330 only.

[formalises: v244 Corollary 106 (given Lemma P330)] -/
theorem n38_corollary106 (hP : n25_HypP330) :
    (∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)) ∧
      n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) ∧ n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, (Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) ∧
      n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) ∧ n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, (Odd (coeff (2 * m + 1) n25_gf0) ↔ n25_kOne (60 * (2 * m + 1) - 1)) ∧
      n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1) ∧
      n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, (Odd (coeff (2 * m) n25_gf1) ↔ n25_kOne (60 * (2 * m) + 11)) ∧
      n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) ∧
      n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_corollary106 hP n38_kHypH

end MockTheta.N38
