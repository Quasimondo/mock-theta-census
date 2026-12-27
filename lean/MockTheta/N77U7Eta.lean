module

public import MockTheta.N77U5Cusp
public import QSeries.Analytic.QPochhammerDissect
import Mathlib.Tactic

/-!
# v282 Lemma P393: the η-quotient forms of the six summands

On `ℍ`, `q = e^{2πiτ}`, with the one-dimensional theta series of `docs/addendum-v282.md` §2
`Θ_{5,r}(τ) = Σ_{n∈ℤ} (−1)ⁿ q^{(10n+5−2r)²/40}` (`n77_u7_Th5`) and
`Θ_{10,r}(τ) = Σ_{n∈ℤ} (−1)ⁿ q^{(5n+(5−r)/2)²/5}` (`n77_u7_Th10`, written with the exponent
`(10n+5−r)²/20`), and the η-quotients
`E₁ = η(τ)⁵η(5τ)/η(2τ)²`, `E₂ = η(τ)³η(4τ)²η(20τ)/η(2τ)²`, `E₃ = η(τ)η(2τ)³/(η(4τ)²η(20τ))`
(`ModularForm.eta`), the six functions of `MockTheta/N77U5Defs.lean` satisfy
`W₁,₁ = E₃Θ_{10,1}(τ)Θ_{5,2}(4τ)`, `W₁,₂ = 2E₂/Θ_{5,2}(4τ)`, `W₃,₁ = E₃Θ_{10,3}(τ)Θ_{5,1}(4τ)`,
`W₃,₂ = 2E₂/Θ_{5,1}(4τ)`, `T₁,₁ = E₁/Θ_{5,1}(τ)`, `T₃,₁ = −E₁/Θ_{5,2}(τ)`.

Route: `Θ_{5,2}(Mτ) = q^{M/40}(q^M; q^M)_∞G(q^M)` and `Θ_{5,1}(Mτ) = q^{9M/40}(q^M; q^M)_∞H(q^M)`
(`n77_u4_AG`, `n77_u4_AH`), `Θ_{10,1} = q^{4/5}(q, q⁹, q^{10}; q^{10})_∞`,
`Θ_{10,3} = q^{1/5}(q³, q⁷, q^{10}; q^{10})_∞` (Jacobi's triple product), and the product identities
`(p; p)_∞G(p)H(p) = (p⁵; p⁵)_∞`, `(q, q⁹, q^{10}; q^{10})_∞(q⁴; q⁴)_∞G(q⁴) =
(q²; q²)_∞(q^{20}; q^{20})_∞G(−q)` and its `H` analogue (residue classes modulo `20`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Identities QSeries.Modular

/-- `Θ_{5,r}(τ) = Σ_{n∈ℤ} (−1)ⁿ q^{(10n+5−2r)²/40}`. -/
def n77_u7_Th5 (r : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ * ((10 * n + 5 - 2 * r : ℤ) : ℂ) ^ 2 / 40)

/-- `Θ_{10,r}(τ) = Σ_{n∈ℤ} (−1)ⁿ q^{(5n+(5−r)/2)²/5} = Σ_{n∈ℤ} (−1)ⁿ q^{(10n+5−r)²/20}`. -/
def n77_u7_Th10 (r : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * τ * ((10 * n + 5 - r : ℤ) : ℂ) ^ 2 / 20)

/-- `E₁(τ) = η(τ)⁵η(5τ)/η(2τ)²`. -/
def n77_u7_E1 (τ : ℂ) : ℂ :=
  ModularForm.eta τ ^ 5 * ModularForm.eta (5 * τ) / ModularForm.eta (2 * τ) ^ 2

/-- `E₂(τ) = η(τ)³η(4τ)²η(20τ)/η(2τ)²`. -/
def n77_u7_E2 (τ : ℂ) : ℂ :=
  ModularForm.eta τ ^ 3 * ModularForm.eta (4 * τ) ^ 2 * ModularForm.eta (20 * τ) /
    ModularForm.eta (2 * τ) ^ 2

/-- `E₃(τ) = η(τ)η(2τ)³/(η(4τ)²η(20τ))`. -/
def n77_u7_E3 (τ : ℂ) : ℂ :=
  ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 3 /
    (ModularForm.eta (4 * τ) ^ 2 * ModularForm.eta (20 * τ))

variable {q τ : ℂ}

/-! ### Product identities -/

lemma n77_u7_ne {a p : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) : (a; p)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero_of_norm_lt ha hp

lemma n77_u7_G_ne (hq : ‖q‖ < 1) : n77_u1_G q ≠ 0 := by
  have h5 := norm_pow_five_lt_one hq
  exact inv_ne_zero (mul_ne_zero (n77_u7_ne hq h5)
    (n77_u7_ne (n77_u4_norm_pow_lt hq 4 (by norm_num)) h5))

lemma n77_u7_H_ne (hq : ‖q‖ < 1) : n77_u1_H q ≠ 0 := by
  have h5 := norm_pow_five_lt_one hq
  exact inv_ne_zero (mul_ne_zero (n77_u7_ne (n77_u4_norm_pow_lt hq 2 (by norm_num)) h5)
    (n77_u7_ne (n77_u4_norm_pow_lt hq 3 (by norm_num)) h5))

/-- `(q; q)_∞G(q)H(q) = (q⁵; q⁵)_∞`. -/
lemma n77_u7_GH (hq : ‖q‖ < 1) : (q; q)_∞ * n77_u1_G q * n77_u1_H q = (q ^ 5; q ^ 5)_∞ := by
  have h5 := norm_pow_five_lt_one hq
  have n1 := n77_u7_ne hq h5
  have n2 := n77_u7_ne (n77_u4_norm_pow_lt hq 2 (by norm_num)) h5
  have n3 := n77_u7_ne (n77_u4_norm_pow_lt hq 3 (by norm_num)) h5
  have n4 := n77_u7_ne (n77_u4_norm_pow_lt hq 4 (by norm_num)) h5
  rw [qPochhammerInf_split_five q hq, n77_u1_G, n77_u1_H]
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring]
  field_simp

/-- The residue classes modulo `20` used for `G(−q)` and `H(−q)`. -/
lemma n77_u7_classes (hq : ‖q‖ < 1) :
    (q ^ 2; q ^ 2)_∞ = (q ^ 2; q ^ 20)_∞ * (q ^ 4; q ^ 20)_∞ * (q ^ 6; q ^ 20)_∞ *
      (q ^ 8; q ^ 20)_∞ * (q ^ 10; q ^ 20)_∞ * (q ^ 12; q ^ 20)_∞ * (q ^ 14; q ^ 20)_∞ *
      (q ^ 16; q ^ 20)_∞ * (q ^ 18; q ^ 20)_∞ * (q ^ 20; q ^ 20)_∞ ∧
    (q ^ 4; q ^ 4)_∞ = (q ^ 4; q ^ 20)_∞ * (q ^ 8; q ^ 20)_∞ * (q ^ 12; q ^ 20)_∞ *
      (q ^ 16; q ^ 20)_∞ * (q ^ 20; q ^ 20)_∞ ∧
    (q ^ 4; q ^ 10)_∞ = (q ^ 4; q ^ 20)_∞ * (q ^ 14; q ^ 20)_∞ ∧
    (q ^ 6; q ^ 10)_∞ = (q ^ 6; q ^ 20)_∞ * (q ^ 16; q ^ 20)_∞ ∧
    (q ^ 2; q ^ 10)_∞ = (q ^ 2; q ^ 20)_∞ * (q ^ 12; q ^ 20)_∞ ∧
    (q ^ 8; q ^ 10)_∞ = (q ^ 8; q ^ 20)_∞ * (q ^ 18; q ^ 20)_∞ ∧
    (q ^ 10; q ^ 10)_∞ = (q ^ 10; q ^ 20)_∞ * (q ^ 20; q ^ 20)_∞ := by
  have h10 := n77_u4_norm_pow_lt hq 10 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qPochhammerInf_dissect (q ^ 2) (n77_u4_norm_pow_lt hq 2 (by norm_num))
      (show 0 < 10 by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    ring_nf
  · rw [qPochhammerInf_split_five (q ^ 4) (n77_u4_norm_pow_lt hq 4 (by norm_num))]
    ring_nf
  all_goals rw [qPochhammerInf_split_an _ h10]; ring_nf

/-- `G(−q)` and `H(−q)` over the base `q^{10}`. -/
lemma n77_u7_Gneg (hq : ‖q‖ < 1) :
    n77_u1_G (-q) = ((-q; q ^ 10)_∞ * (q ^ 6; q ^ 10)_∞ * ((q ^ 4; q ^ 10)_∞ *
      (-q ^ 9; q ^ 10)_∞))⁻¹ ∧
    n77_u1_H (-q) = ((q ^ 2; q ^ 10)_∞ * (-q ^ 7; q ^ 10)_∞ * ((-q ^ 3; q ^ 10)_∞ *
      (q ^ 8; q ^ 10)_∞))⁻¹ := by
  have h5 : ‖-q ^ 5‖ < 1 := by rw [norm_neg]; exact norm_pow_five_lt_one hq
  constructor
  · rw [n77_u1_G, show (-q) ^ 5 = -q ^ 5 by ring, show (-q) ^ 4 = q ^ 4 by ring,
      qPochhammerInf_split_an (-q) h5, qPochhammerInf_split_an (q ^ 4) h5]
    ring_nf
  · rw [n77_u1_H, show (-q) ^ 5 = -q ^ 5 by ring, show (-q) ^ 2 = q ^ 2 by ring,
      show (-q) ^ 3 = -q ^ 3 by ring, qPochhammerInf_split_an (q ^ 2) h5,
      qPochhammerInf_split_an (-q ^ 3) h5]
    ring_nf

/-- `(q, q⁹, q^{10}; q^{10})_∞ · (q⁴; q⁴)_∞G(q⁴) = (q²; q²)_∞(q^{20}; q^{20})_∞G(−q)`. -/
lemma n77_u7_coreG (hq : ‖q‖ < 1) :
    (q ^ 10; q ^ 10)_∞ * (q ^ 9; q ^ 10)_∞ * (q; q ^ 10)_∞ *
      ((q ^ 4; q ^ 4)_∞ * n77_u1_G (q ^ 4)) =
      (q ^ 2; q ^ 2)_∞ * (q ^ 20; q ^ 20)_∞ * n77_u1_G (-q) := by
  have n : ∀ k : ℕ, k ≠ 0 → ‖q ^ k‖ < 1 := fun k hk ↦ n77_u4_norm_pow_lt hq k hk
  have nn : ∀ k : ℕ, k ≠ 0 → ‖-q ^ k‖ < 1 := fun k hk ↦ by rw [norm_neg]; exact n k hk
  have h10 := n 10 (by norm_num)
  have h20 := n 20 (by norm_num)
  obtain ⟨c2, c4, s4, s6, -, -, s10⟩ := n77_u7_classes hq
  obtain ⟨gm, -⟩ := n77_u7_Gneg hq
  have g4 : n77_u1_G (q ^ 4) = ((q ^ 4; q ^ 20)_∞ * (q ^ 16; q ^ 20)_∞)⁻¹ := by
    rw [n77_u1_G]; ring_nf
  have a1 := qPochhammerInf_mul_neg_an q h10
  have a9 := qPochhammerInf_mul_neg_an (q ^ 9) h10
  ring_nf at a1 a9
  have z1 := n77_u7_ne hq h10
  have z9 := n77_u7_ne (n 9 (by norm_num)) h10
  have zm1 := n77_u7_ne (nn 1 (by norm_num)) h10
  have zm9 := n77_u7_ne (nn 9 (by norm_num)) h10
  have b1 : (-q; q ^ 10)_∞ = (q ^ 2; q ^ 20)_∞ / (q; q ^ 10)_∞ := by
    field_simp; linear_combination a1
  have b9 : (-q ^ 9; q ^ 10)_∞ = (q ^ 18; q ^ 20)_∞ / (q ^ 9; q ^ 10)_∞ := by
    field_simp; linear_combination a9
  have z : ∀ k : ℕ, k ≠ 0 → (q ^ k; q ^ 20)_∞ ≠ 0 := fun k hk ↦ n77_u7_ne (n k hk) h20
  have := z 2 (by norm_num); have := z 4 (by norm_num); have := z 6 (by norm_num)
  have := z 8 (by norm_num); have := z 10 (by norm_num); have := z 12 (by norm_num)
  have := z 14 (by norm_num); have := z 16 (by norm_num); have := z 18 (by norm_num)
  have := z 20 (by norm_num)
  rw [g4, gm, c2, c4, s4, s6, s10, b1, b9]
  field_simp

/-- `(q³, q⁷, q^{10}; q^{10})_∞ · (q⁴; q⁴)_∞H(q⁴) = (q²; q²)_∞(q^{20}; q^{20})_∞H(−q)`. -/
lemma n77_u7_coreH (hq : ‖q‖ < 1) :
    (q ^ 10; q ^ 10)_∞ * (q ^ 7; q ^ 10)_∞ * (q ^ 3; q ^ 10)_∞ *
      ((q ^ 4; q ^ 4)_∞ * n77_u1_H (q ^ 4)) =
      (q ^ 2; q ^ 2)_∞ * (q ^ 20; q ^ 20)_∞ * n77_u1_H (-q) := by
  have n : ∀ k : ℕ, k ≠ 0 → ‖q ^ k‖ < 1 := fun k hk ↦ n77_u4_norm_pow_lt hq k hk
  have nn : ∀ k : ℕ, k ≠ 0 → ‖-q ^ k‖ < 1 := fun k hk ↦ by rw [norm_neg]; exact n k hk
  have h10 := n 10 (by norm_num)
  have h20 := n 20 (by norm_num)
  obtain ⟨c2, c4, -, -, s2, s8, s10⟩ := n77_u7_classes hq
  obtain ⟨-, hm⟩ := n77_u7_Gneg hq
  have h4 : n77_u1_H (q ^ 4) = ((q ^ 8; q ^ 20)_∞ * (q ^ 12; q ^ 20)_∞)⁻¹ := by
    rw [n77_u1_H]; ring_nf
  have a3 := qPochhammerInf_mul_neg_an (q ^ 3) h10
  have a7 := qPochhammerInf_mul_neg_an (q ^ 7) h10
  ring_nf at a3 a7
  have z3 := n77_u7_ne (n 3 (by norm_num)) h10
  have z7 := n77_u7_ne (n 7 (by norm_num)) h10
  have zm3 := n77_u7_ne (nn 3 (by norm_num)) h10
  have zm7 := n77_u7_ne (nn 7 (by norm_num)) h10
  have b3 : (-q ^ 3; q ^ 10)_∞ = (q ^ 6; q ^ 20)_∞ / (q ^ 3; q ^ 10)_∞ := by
    field_simp; linear_combination a3
  have b7 : (-q ^ 7; q ^ 10)_∞ = (q ^ 14; q ^ 20)_∞ / (q ^ 7; q ^ 10)_∞ := by
    field_simp; linear_combination a7
  have z : ∀ k : ℕ, k ≠ 0 → (q ^ k; q ^ 20)_∞ ≠ 0 := fun k hk ↦ n77_u7_ne (n k hk) h20
  have := z 2 (by norm_num); have := z 4 (by norm_num); have := z 6 (by norm_num)
  have := z 8 (by norm_num); have := z 10 (by norm_num); have := z 12 (by norm_num)
  have := z 14 (by norm_num); have := z 16 (by norm_num); have := z 18 (by norm_num)
  have := z 20 (by norm_num)
  rw [h4, hm, c2, c4, s2, s8, s10, b3, b7]
  field_simp

/-- `ϑ₃(q) = (q²; q²)_∞⁵/((q; q)_∞²(q⁴; q⁴)_∞²)`. -/
lemma n77_u7_th3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_th3 q = (q ^ 2; q ^ 2)_∞ ^ 5 / ((q; q)_∞ ^ 2 * (q ^ 4; q ^ 4)_∞ ^ 2) := by
  obtain ⟨r1, r2, -, r4, -, -⟩ := n77_u4_poch_rel hq
  have h2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have h4 := n77_u4_norm_pow_lt hq 4 (by norm_num)
  have zP := n77_u7_ne hq hq
  have zw := n77_u7_ne h4 h4
  rw [n77_u4_th3_eq hq0 hq, eq_div_iff (by positivity), r1]
  linear_combination ((q ^ 2; q ^ 2)_∞ ^ 3 * (q ^ 4; q ^ 4)_∞ ^ 2 *
      ((q; q ^ 2)_∞ * (-q; q ^ 2)_∞ + (q ^ 2; q ^ 4)_∞)) * r4 -
    ((q ^ 2; q ^ 2)_∞ ^ 3 * ((q ^ 2; q ^ 4)_∞ * (q ^ 4; q ^ 4)_∞ + (q ^ 2; q ^ 2)_∞)) * r2

/-- `ψ(q²) = (q⁴; q⁴)_∞²/(q²; q²)_∞`. -/
lemma n77_u7_psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_psi (q ^ 2) = (q ^ 4; q ^ 4)_∞ ^ 2 / (q ^ 2; q ^ 2)_∞ := by
  have h2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have hm := qPochhammerInf_mul_neg_an (q ^ 2) h2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hm
  have z2 := n77_u7_ne h2 h2
  rw [n77_u4_psi_eq hq0 hq, eq_div_iff z2, ← hm]
  ring

/-- `ϑ₄(q) = (q; q)_∞²/(q²; q²)_∞`. -/
lemma n77_u7_th4 (hq : ‖q‖ < 1) : n77_u3_th4 q = (q; q)_∞ ^ 2 / (q ^ 2; q ^ 2)_∞ := by
  have h2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have hm := qPochhammerInf_mul_neg_an q hq
  have zm := n77_u7_ne (show ‖-q‖ < 1 by rwa [norm_neg]) hq
  rw [n77_u3_th4_eq hq, ← hm]
  field_simp

/-! ### The theta series as products -/

/-- `X = e^{2πiτ/120}`, so that `q^{k/120} = Xᵏ`. -/
lemma n77_u7_X (k : ℕ) (c : ℂ) (h : c = k / 120) :
    cexp (2 * π * I * τ * c) = cexp (2 * π * I * τ / 120) ^ k := by
  rw [← Complex.exp_nat_mul, h]; congr 1; ring

lemma n77_u7_eta (hτ : 0 < τ.im) (M : ℕ) (hM : 0 < M) :
    ModularForm.eta (M * τ) = cexp (2 * π * I * τ / 120) ^ (5 * M) * (qOf τ ^ M; qOf τ ^ M)_∞ := by
  rw [eta_eq_qPochhammerInf (n77_u5_im2 hτ M hM), qOf_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

lemma n77_u7_eta_one (hτ : 0 < τ.im) :
    ModularForm.eta τ = cexp (2 * π * I * τ / 120) ^ 5 * (qOf τ; qOf τ)_∞ := by
  have := n77_u7_eta hτ 1 one_pos
  simpa using this

lemma n77_u7_term5 (M e : ℕ) (s n k : ℤ) (he : (e : ℤ) = 3 * s ^ 2)
    (h : n * (5 * n + s) = 2 * k) (τ : ℂ) :
    cexp (2 * π * I * (M * τ) * ((10 * n + s : ℤ) : ℂ) ^ 2 / 40) =
      cexp (2 * π * I * τ / 120) ^ (e * M) * (qOf τ ^ M) ^ (n * (5 * n + s) / 2) := by
  rw [h, show 2 * k / 2 = k by omega, n77_u4_pz, qOf_zpow, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  have h' : (n : ℂ) * (5 * n + s) = 2 * k := by exact_mod_cast h
  have he' : (e : ℂ) = 3 * s ^ 2 := by exact_mod_cast he
  push_cast
  linear_combination (π * I * M * τ) * h' - (2 * π * I * M * τ / 120) * he'

/-- `Θ_{5,2}(Mτ) = q^{M/40}(q^M; q^M)_∞G(q^M)`. -/
lemma n77_u7_Th5_two (hτ : 0 < τ.im) (M : ℕ) (hM : 0 < M) :
    n77_u7_Th5 2 (M * τ) = cexp (2 * π * I * τ / 120) ^ (3 * M) *
      ((qOf τ ^ M; qOf τ ^ M)_∞ * n77_u1_G (qOf τ ^ M)) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  rw [← n77_u4_AG _ (pow_ne_zero M hq0) (n77_u4_norm_pow_lt hq M hM.ne'), ← tsum_mul_left,
    n77_u7_Th5]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := n77_u4_even_five n 1
  rw [show (10 * n + 5 - 2 * 2 : ℤ) = 10 * n + 1 by ring,
    n77_u7_term5 M 3 1 n m (by norm_num) (by linear_combination hm)]
  ring

/-- `Θ_{5,1}(Mτ) = q^{9M/40}(q^M; q^M)_∞H(q^M)`. -/
lemma n77_u7_Th5_one (hτ : 0 < τ.im) (M : ℕ) (hM : 0 < M) :
    n77_u7_Th5 1 (M * τ) = cexp (2 * π * I * τ / 120) ^ (27 * M) *
      ((qOf τ ^ M; qOf τ ^ M)_∞ * n77_u1_H (qOf τ ^ M)) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  rw [← n77_u4_AH _ (pow_ne_zero M hq0) (n77_u4_norm_pow_lt hq M hM.ne'), ← tsum_mul_left,
    n77_u7_Th5]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := n77_u4_even_five n 2
  rw [show (10 * n + 5 - 2 * 1 : ℤ) = 10 * n + 3 by ring,
    n77_u7_term5 M 27 3 n m (by norm_num) (by linear_combination hm)]
  ring

lemma n77_u7_term10 (e : ℕ) (v n : ℤ) (he : (e : ℤ) = 6 * v ^ 2) (τ : ℂ) :
    cexp (2 * π * I * τ * ((10 * n + v : ℤ) : ℂ) ^ 2 / 20) =
      cexp (2 * π * I * τ / 120) ^ e * qOf τ ^ (5 * n ^ 2 + v * n) := by
  rw [qOf_zpow, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have he' : (e : ℂ) = 6 * v ^ 2 := by exact_mod_cast he
  push_cast
  linear_combination (-(2 * π * I * τ / 120)) * he'

lemma n77_u7_jtp10 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (v : ℕ) (hv : 0 < v ∧ v < 10) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (5 * n ^ 2 + (v - 5 : ℤ) * n) =
      (q ^ 10; q ^ 10)_∞ * (q ^ v; q ^ 10)_∞ * (q ^ (10 - v); q ^ 10)_∞ := by
  have hd : q ^ 10 / q ^ v = q ^ (10 - v) := by
    rw [div_eq_iff (pow_ne_zero v hq0), ← pow_add, Nat.sub_add_cancel hv.2.le]
  rw [← hd]
  refine n77_u4_jtp (pow_ne_zero 10 hq0) (n77_u4_norm_pow_lt hq 10 (by norm_num))
    (pow_ne_zero v hq0) _ fun n ↦ ?_
  rw [n77_u4_pz, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]
  congr 2
  have := zChoose2_mul_two n
  push_cast
  linear_combination 5 * this

/-- `Θ_{10,1}(τ) = q^{4/5}(q^{10}, q⁹, q; q^{10})_∞`. -/
lemma n77_u7_Th10_one (hτ : 0 < τ.im) :
    n77_u7_Th10 1 τ = cexp (2 * π * I * τ / 120) ^ 96 *
      ((qOf τ ^ 10; qOf τ ^ 10)_∞ * (qOf τ ^ 9; qOf τ ^ 10)_∞ * (qOf τ ^ 1; qOf τ ^ 10)_∞) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  rw [← n77_u7_jtp10 hq0 hq 9 (by norm_num), ← tsum_mul_left, n77_u7_Th10]
  refine tsum_congr fun n ↦ ?_
  rw [show (10 * n + 5 - 1 : ℤ) = 10 * n + 4 by ring, n77_u7_term10 96 4 n (by norm_num)]
  norm_num
  ring

/-- `Θ_{10,3}(τ) = q^{1/5}(q^{10}, q⁷, q³; q^{10})_∞`. -/
lemma n77_u7_Th10_three (hτ : 0 < τ.im) :
    n77_u7_Th10 3 τ = cexp (2 * π * I * τ / 120) ^ 24 *
      ((qOf τ ^ 10; qOf τ ^ 10)_∞ * (qOf τ ^ 7; qOf τ ^ 10)_∞ * (qOf τ ^ 3; qOf τ ^ 10)_∞) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  rw [← n77_u7_jtp10 hq0 hq 7 (by norm_num), ← tsum_mul_left, n77_u7_Th10]
  refine tsum_congr fun n ↦ ?_
  rw [show (10 * n + 5 - 3 : ℤ) = 10 * n + 2 by ring, n77_u7_term10 24 2 n (by norm_num)]
  norm_num
  ring

/-! ### The six η-quotient forms -/

lemma n77_u7_etas (hτ : 0 < τ.im) :
    ModularForm.eta (2 * τ) = cexp (2 * π * I * τ / 120) ^ 10 * (qOf τ ^ 2; qOf τ ^ 2)_∞ ∧
    ModularForm.eta (4 * τ) = cexp (2 * π * I * τ / 120) ^ 20 * (qOf τ ^ 4; qOf τ ^ 4)_∞ ∧
    ModularForm.eta (5 * τ) = cexp (2 * π * I * τ / 120) ^ 25 * (qOf τ ^ 5; qOf τ ^ 5)_∞ ∧
    ModularForm.eta (20 * τ) =
      cexp (2 * π * I * τ / 120) ^ 100 * (qOf τ ^ 20; qOf τ ^ 20)_∞ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (2 : ℂ) * τ = ((2 : ℕ) : ℂ) * τ by norm_num, n77_u7_eta hτ 2 (by norm_num)]
  · rw [show (4 : ℂ) * τ = ((4 : ℕ) : ℂ) * τ by norm_num, n77_u7_eta hτ 4 (by norm_num)]
  · rw [show (5 : ℂ) * τ = ((5 : ℕ) : ℂ) * τ by norm_num, n77_u7_eta hτ 5 (by norm_num)]
  · rw [show (20 : ℂ) * τ = ((20 : ℕ) : ℂ) * τ by norm_num, n77_u7_eta hτ 20 (by norm_num)]

lemma n77_u7_exps (τ : ℂ) :
    cexp (2 * π * I * τ / 24) = cexp (2 * π * I * τ / 120) ^ 5 ∧
    cexp (2 * π * I * τ * (-1 / 60)) = (cexp (2 * π * I * τ / 120) ^ 2)⁻¹ ∧
    cexp (2 * π * I * τ * (59 / 60)) = cexp (2 * π * I * τ / 120) ^ 118 ∧
    cexp (2 * π * I * τ * (11 / 60)) = cexp (2 * π * I * τ / 120) ^ 22 := by
  refine ⟨?_, ?_, n77_u7_X 118 _ (by norm_num), n77_u7_X 22 _ (by norm_num)⟩
  · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n77_u7_nz (hτ : 0 < τ.im) :
    cexp (2 * π * I * τ / 120) ≠ 0 ∧ (qOf τ; qOf τ)_∞ ≠ 0 ∧ (qOf τ ^ 2; qOf τ ^ 2)_∞ ≠ 0 ∧
    (qOf τ ^ 4; qOf τ ^ 4)_∞ ≠ 0 ∧ (qOf τ ^ 5; qOf τ ^ 5)_∞ ≠ 0 ∧
    (qOf τ ^ 20; qOf τ ^ 20)_∞ ≠ 0 ∧ n77_u1_G (qOf τ) ≠ 0 ∧ n77_u1_H (qOf τ) ≠ 0 ∧
    n77_u1_G (qOf τ ^ 4) ≠ 0 ∧ n77_u1_H (qOf τ ^ 4) ≠ 0 := by
  obtain ⟨-, hq⟩ := n77_u5_q hτ
  have n : ∀ k : ℕ, k ≠ 0 → ‖qOf τ ^ k‖ < 1 := fun k hk ↦ n77_u4_norm_pow_lt hq k hk
  exact ⟨Complex.exp_ne_zero _, n77_u7_ne hq hq, n77_u7_ne (n 2 (by norm_num)) (n 2 (by norm_num)),
    n77_u7_ne (n 4 (by norm_num)) (n 4 (by norm_num)),
    n77_u7_ne (n 5 (by norm_num)) (n 5 (by norm_num)),
    n77_u7_ne (n 20 (by norm_num)) (n 20 (by norm_num)), n77_u7_G_ne hq, n77_u7_H_ne hq,
    n77_u7_G_ne (n 4 (by norm_num)), n77_u7_H_ne (n 4 (by norm_num))⟩

lemma n77_u7_GH4 (hτ : 0 < τ.im) :
    (qOf τ ^ 4; qOf τ ^ 4)_∞ * n77_u1_G (qOf τ ^ 4) * n77_u1_H (qOf τ ^ 4) =
      (qOf τ ^ 20; qOf τ ^ 20)_∞ := by
  obtain ⟨-, hq⟩ := n77_u5_q hτ
  have := n77_u7_GH (n77_u4_norm_pow_lt hq 4 (by norm_num))
  rwa [show (qOf τ ^ 4) ^ 5 = qOf τ ^ 20 by ring] at this

/-- **`W₁,₁ = E₃Θ_{10,1}(τ)Θ_{5,2}(4τ)`**. -/
theorem n77_u7_W11_eq (hτ : 0 < τ.im) :
    n77_u5_W11 τ = n77_u7_E3 τ * n77_u7_Th10 1 τ * n77_u7_Th5 2 (4 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, e4, -, e20⟩ := n77_u7_etas hτ
  obtain ⟨x24, xm1, -, -⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, zP4, -, zP20, -, -, zG4, -⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_two hτ 4 (by norm_num)
  rw [show ((4 : ℕ) : ℂ) * τ = 4 * τ by norm_num] at t
  have hG := n77_u7_coreG hq
  have hGm : n77_u1_G (-qOf τ) = (qOf τ ^ 10; qOf τ ^ 10)_∞ * (qOf τ ^ 9; qOf τ ^ 10)_∞ *
      (qOf τ; qOf τ ^ 10)_∞ * ((qOf τ ^ 4; qOf τ ^ 4)_∞ * n77_u1_G (qOf τ ^ 4)) /
      ((qOf τ ^ 2; qOf τ ^ 2)_∞ * (qOf τ ^ 20; qOf τ ^ 20)_∞) := by
    rw [hG]; field_simp
  rw [n77_u5_W11, n77_u7_E3, e2, e4, e20, n77_u7_eta_one hτ, n77_u7_Th10_one hτ, t,
    n77_u5_pre_eq hτ, x24, xm1, n77_u7_th3 hq0 hq, hGm, pow_one]
  field_simp
  ring

/-- **`W₃,₁ = E₃Θ_{10,3}(τ)Θ_{5,1}(4τ)`**. -/
theorem n77_u7_W31_eq (hτ : 0 < τ.im) :
    n77_u5_W31 τ = n77_u7_E3 τ * n77_u7_Th10 3 τ * n77_u7_Th5 1 (4 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, e4, -, e20⟩ := n77_u7_etas hτ
  obtain ⟨x24, -, -, x11⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, zP4, -, zP20, -, -, -, zH4⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_one hτ 4 (by norm_num)
  rw [show ((4 : ℕ) : ℂ) * τ = 4 * τ by norm_num] at t
  have hH := n77_u7_coreH hq
  have hHm : n77_u1_H (-qOf τ) = (qOf τ ^ 10; qOf τ ^ 10)_∞ * (qOf τ ^ 7; qOf τ ^ 10)_∞ *
      (qOf τ ^ 3; qOf τ ^ 10)_∞ * ((qOf τ ^ 4; qOf τ ^ 4)_∞ * n77_u1_H (qOf τ ^ 4)) /
      ((qOf τ ^ 2; qOf τ ^ 2)_∞ * (qOf τ ^ 20; qOf τ ^ 20)_∞) := by
    rw [hH]; field_simp
  rw [n77_u5_W31, n77_u7_E3, e2, e4, e20, n77_u7_eta_one hτ, n77_u7_Th10_three hτ, t,
    n77_u5_pre_eq hτ, x24, x11, n77_u7_th3 hq0 hq, hHm]
  field_simp
  ring

/-- **`W₁,₂ = 2E₂/Θ_{5,2}(4τ)`**. -/
theorem n77_u7_W12_eq (hτ : 0 < τ.im) :
    n77_u5_W12 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 2 (4 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, e4, -, e20⟩ := n77_u7_etas hτ
  obtain ⟨x24, -, x59, -⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, zP4, -, zP20, -, -, zG4, zH4⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_two hτ 4 (by norm_num)
  rw [show ((4 : ℕ) : ℂ) * τ = 4 * τ by norm_num] at t
  have hGH := n77_u7_GH4 hτ
  have hH : n77_u1_H (qOf τ ^ 4) = (qOf τ ^ 20; qOf τ ^ 20)_∞ /
      ((qOf τ ^ 4; qOf τ ^ 4)_∞ * n77_u1_G (qOf τ ^ 4)) := by
    rw [← hGH]; field_simp
  rw [n77_u5_W12, n77_u7_E2, e2, e4, e20, n77_u7_eta_one hτ, t, n77_u5_pre_eq hτ, x24, x59,
    n77_u7_psi hq0 hq, hH]
  field_simp

/-- **`W₃,₂ = 2E₂/Θ_{5,1}(4τ)`**. -/
theorem n77_u7_W32_eq (hτ : 0 < τ.im) :
    n77_u5_W32 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 1 (4 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, e4, -, e20⟩ := n77_u7_etas hτ
  obtain ⟨x24, -, -, x11⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, zP4, -, zP20, -, -, zG4, zH4⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_one hτ 4 (by norm_num)
  rw [show ((4 : ℕ) : ℂ) * τ = 4 * τ by norm_num] at t
  have hGH := n77_u7_GH4 hτ
  have hG : n77_u1_G (qOf τ ^ 4) = (qOf τ ^ 20; qOf τ ^ 20)_∞ /
      ((qOf τ ^ 4; qOf τ ^ 4)_∞ * n77_u1_H (qOf τ ^ 4)) := by
    rw [← hGH]; field_simp
  rw [n77_u5_W32, n77_u7_E2, e2, e4, e20, n77_u7_eta_one hτ, t, n77_u5_pre_eq hτ, x24, x11,
    n77_u7_psi hq0 hq, hG]
  field_simp

/-- **`T₁,₁ = E₁/Θ_{5,1}(τ)`**. -/
theorem n77_u7_T11_eq (hτ : 0 < τ.im) : n77_u5_T11 τ = n77_u7_E1 τ / n77_u7_Th5 1 τ := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, -, e5, -⟩ := n77_u7_etas hτ
  obtain ⟨x24, xm1, -, -⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, -, zP5, -, zG, zH, -, -⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_one hτ 1 one_pos
  simp only [Nat.cast_one, one_mul, pow_one, mul_one] at t
  have hGH := n77_u7_GH hq
  have hH : n77_u1_H (qOf τ) =
      (qOf τ ^ 5; qOf τ ^ 5)_∞ / ((qOf τ; qOf τ)_∞ * n77_u1_G (qOf τ)) := by
    rw [← hGH]; field_simp
  rw [n77_u5_T11, n77_u7_E1, e2, e5, n77_u7_eta_one hτ, t, n77_u5_pre_eq hτ, x24, xm1,
    n77_u7_th4 hq, hH]
  field_simp

/-- **`T₃,₁ = −E₁/Θ_{5,2}(τ)`**. -/
theorem n77_u7_T31_eq (hτ : 0 < τ.im) : n77_u5_T31 τ = -(n77_u7_E1 τ / n77_u7_Th5 2 τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨e2, -, e5, -⟩ := n77_u7_etas hτ
  obtain ⟨x24, -, -, x11⟩ := n77_u7_exps τ
  obtain ⟨zX, zP, zP2, -, zP5, -, zG, zH, -, -⟩ := n77_u7_nz hτ
  have t := n77_u7_Th5_two hτ 1 one_pos
  simp only [Nat.cast_one, one_mul, pow_one, mul_one] at t
  have hGH := n77_u7_GH hq
  have hH : n77_u1_H (qOf τ) =
      (qOf τ ^ 5; qOf τ ^ 5)_∞ / ((qOf τ; qOf τ)_∞ * n77_u1_G (qOf τ)) := by
    rw [← hGH]; field_simp
  rw [n77_u5_T31, n77_u7_E1, e2, e5, n77_u7_eta_one hτ, t, n77_u5_pre_eq hτ, x24, x11,
    n77_u7_th4 hq, hH]
  field_simp

/-- `Θ_{5,r}(Mτ) ≠ 0` (`r ∈ {1, 2}`, `M ≥ 1`) and `Θ_{10,r}(τ) ≠ 0` (`r ∈ {1, 3}`) on `ℍ`. -/
lemma n77_u7_Th_ne (hτ : 0 < τ.im) (M : ℕ) (hM : 0 < M) :
    n77_u7_Th5 1 (M * τ) ≠ 0 ∧ n77_u7_Th5 2 (M * τ) ≠ 0 ∧ n77_u7_Th10 1 τ ≠ 0 ∧
      n77_u7_Th10 3 τ ≠ 0 := by
  obtain ⟨-, hq⟩ := n77_u5_q hτ
  have n : ∀ k : ℕ, k ≠ 0 → ‖qOf τ ^ k‖ < 1 := fun k hk ↦ n77_u4_norm_pow_lt hq k hk
  have hM' := n M hM.ne'
  have h10 := n 10 (by norm_num)
  have zX : cexp (2 * π * I * τ / 120) ≠ 0 := Complex.exp_ne_zero _
  rw [n77_u7_Th5_one hτ M hM, n77_u7_Th5_two hτ M hM, n77_u7_Th10_one hτ, n77_u7_Th10_three hτ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ zX) (mul_ne_zero (n77_u7_ne hM' hM') (n77_u7_H_ne hM'))
  · exact mul_ne_zero (pow_ne_zero _ zX) (mul_ne_zero (n77_u7_ne hM' hM') (n77_u7_G_ne hM'))
  · exact mul_ne_zero (pow_ne_zero _ zX) (mul_ne_zero (mul_ne_zero (n77_u7_ne h10 h10)
      (n77_u7_ne (n 9 (by norm_num)) h10)) (n77_u7_ne (n 1 (by norm_num)) h10))
  · exact mul_ne_zero (pow_ne_zero _ zX) (mul_ne_zero (mul_ne_zero (n77_u7_ne h10 h10)
      (n77_u7_ne (n 7 (by norm_num)) h10)) (n77_u7_ne (n 3 (by norm_num)) h10))

/-- **v282 Lemma P393, the η-quotient forms**: on `ℍ`,
`W₁,₁ = E₃Θ_{10,1}(τ)Θ_{5,2}(4τ)`, `W₁,₂ = 2E₂/Θ_{5,2}(4τ)`, `W₃,₁ = E₃Θ_{10,3}(τ)Θ_{5,1}(4τ)`,
`W₃,₂ = 2E₂/Θ_{5,1}(4τ)`, `T₁,₁ = E₁/Θ_{5,1}(τ)`, `T₃,₁ = −E₁/Θ_{5,2}(τ)`, and the theta series
`Θ_{5,1}, Θ_{5,2}` (at `τ` and `4τ`), `Θ_{10,1}, Θ_{10,3}` do not vanish on `ℍ`.
[formalises: v282 Lemma P393 (the η-quotient forms)] -/
theorem n77_u7_P393_eta : ∀ τ : ℂ, 0 < τ.im →
    (n77_u5_W11 τ = n77_u7_E3 τ * n77_u7_Th10 1 τ * n77_u7_Th5 2 (4 * τ) ∧
      n77_u5_W12 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 2 (4 * τ) ∧
      n77_u5_W31 τ = n77_u7_E3 τ * n77_u7_Th10 3 τ * n77_u7_Th5 1 (4 * τ) ∧
      n77_u5_W32 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 1 (4 * τ) ∧
      n77_u5_T11 τ = n77_u7_E1 τ / n77_u7_Th5 1 τ ∧
      n77_u5_T31 τ = -(n77_u7_E1 τ / n77_u7_Th5 2 τ)) ∧
    (n77_u7_Th5 1 τ ≠ 0 ∧ n77_u7_Th5 2 τ ≠ 0 ∧ n77_u7_Th5 1 (4 * τ) ≠ 0 ∧
      n77_u7_Th5 2 (4 * τ) ≠ 0 ∧ n77_u7_Th10 1 τ ≠ 0 ∧ n77_u7_Th10 3 τ ≠ 0) := by
  intro τ hτ
  have h1 := n77_u7_Th_ne hτ 1 one_pos
  have h4 := n77_u7_Th_ne hτ 4 (by norm_num)
  simp only [Nat.cast_one, one_mul] at h1
  rw [show ((4 : ℕ) : ℂ) * τ = 4 * τ by norm_num] at h4
  exact ⟨⟨n77_u7_W11_eq hτ, n77_u7_W12_eq hτ, n77_u7_W31_eq hτ, n77_u7_W32_eq hτ,
    n77_u7_T11_eq hτ, n77_u7_T31_eq hτ⟩, h1.1, h1.2.1, h4.1, h4.2.1, h1.2.2.1, h1.2.2.2⟩

section Whole

open scoped MatrixGroups
open UpperHalfPlane hiding I

/-- **v282 Lemma P393**: the η-quotient forms of `W₁,₁, W₁,₂, W₃,₁, W₃,₂, T₁,₁, T₃,₁`
(`n77_u7_P393_eta`), (1) holomorphy on `ℍ` and vanishing at every cusp with invariant order
`≥ 1/40` (`n77_u5_P393_1`) and (2) the common weight-`3/2` multiplier `ν_s` on
`Γ₁(20) ∩ Γ₀(160)` (`n77_u5_P393_2`). Scope: as in those two theorems (for `γ ∈ Γ` with `c < 0`
or `d < 0` only the existence of `ν_s(γ)` with `ν_s(γ)^{40} = 1`).
[formalises: v282 Lemma P393] -/
theorem n77_u7_P393 :
    (∀ τ : ℂ, 0 < τ.im →
      (n77_u5_W11 τ = n77_u7_E3 τ * n77_u7_Th10 1 τ * n77_u7_Th5 2 (4 * τ) ∧
        n77_u5_W12 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 2 (4 * τ) ∧
        n77_u5_W31 τ = n77_u7_E3 τ * n77_u7_Th10 3 τ * n77_u7_Th5 1 (4 * τ) ∧
        n77_u5_W32 τ = 2 * n77_u7_E2 τ / n77_u7_Th5 1 (4 * τ) ∧
        n77_u5_T11 τ = n77_u7_E1 τ / n77_u7_Th5 1 τ ∧
        n77_u5_T31 τ = -(n77_u7_E1 τ / n77_u7_Th5 2 τ)) ∧
      (n77_u7_Th5 1 τ ≠ 0 ∧ n77_u7_Th5 2 τ ≠ 0 ∧ n77_u7_Th5 1 (4 * τ) ≠ 0 ∧
        n77_u7_Th5 2 (4 * τ) ≠ 0 ∧ n77_u7_Th10 1 τ ≠ 0 ∧ n77_u7_Th10 3 τ ≠ 0)) ∧
    ((DifferentiableOn ℂ n77_u5_W11 {z | 0 < z.im} ∧ DifferentiableOn ℂ n77_u5_W12 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_T11 {z | 0 < z.im} ∧
      DifferentiableOn ℂ (n77_u5_R 1) {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_W31 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_W32 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_T31 {z | 0 < z.im} ∧
      DifferentiableOn ℂ (n77_u5_R 3) {z | 0 < z.im}) ∧
    ∀ (γ : SL(2, ℤ)) (τ : ℍ), 20 ≤ τ.im →
      let C := 4 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40))
      let w := ((γ • τ : ℍ) : ℂ)
      ‖n77_u5_W11 w‖ ≤ C ∧ ‖n77_u5_W12 w‖ ≤ C ∧ ‖n77_u5_T11 w‖ ≤ C ∧ ‖n77_u5_R 1 w‖ ≤ C ∧
      ‖n77_u5_W31 w‖ ≤ C ∧ ‖n77_u5_W32 w‖ ≤ C ∧ ‖n77_u5_T31 w‖ ≤ C ∧ ‖n77_u5_R 3 w‖ ≤ C) ∧
    ((∀ a b c d : ℤ, a * d - b * c = 1 → a % 20 = 1 → 160 ∣ c → 0 < c → 0 < d →
      n77_u5_Law (n77_u5_nu 1 b c d) (n77_u5_nu 3 b c d) a b c d ∧
        n77_u5_nu 1 b c d ^ 40 = 1 ∧ n77_u5_nu 3 b c d ^ 40 = 1) ∧
    (∀ b : ℤ, n77_u5_Law (n77_u5_nu 1 b 0 1) (n77_u5_nu 3 b 0 1) 1 b 0 1 ∧
      ∀ s : ℤ, n77_u5_nu s b 0 1 = cexp (2 * π * I * s ^ 2 * b / 40)) ∧
    (∀ a b c d : ℤ, a * d - b * c = 1 → a % 20 = 1 → d % 20 = 1 → 160 ∣ c →
      ∃ ν₁ ν₃ : ℂ, ν₁ ^ 40 = 1 ∧ ν₃ ^ 40 = 1 ∧ n77_u5_Law ν₁ ν₃ a b c d)) :=
  ⟨n77_u7_P393_eta, n77_u5_P393_1, n77_u5_P393_2⟩

end Whole

end MockTheta.N77
