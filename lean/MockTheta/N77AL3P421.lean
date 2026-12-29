module

public import MockTheta.N77AL3T345
public import MockTheta.N73AObsF1
import Mathlib.Tactic

/-!
# Lemma P421 of v294: the double sum is theta times false theta

Notation of v294 §0, §4 and `MockTheta.N77AL3T345`:
`D(q) = Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Sₙ`,
`θ_G(Q) = Σ_{a∈ℤ} (−1)^a Q^{(5a²+a)/2}`, `θ_H(Q) = Σ_{a∈ℤ} (−1)^a Q^{(5a²+3a)/2}`
(`n77_al3_thetaG`, `n77_al3_thetaH`), and the false theta functions `A`, `B` of v292 §0
(`N73.n73a_falseA`, `N73.n73a_falseB`, with `χ_A`, `χ_B` = `N26.n26_p4_chiA`, `n26_p4_chiB`).

* `n77_al3_lemmaP421`: `D(q) = ½[θ_H(q²)A(q) + θ_G(q²)B(q)]` for `|q| < 1`.

The proof is that of v294 §4: both sides are written as sums over `(M, b) ∈ ℤ²` of
`c(M, b)q^{(6M²+b²−55)/120}`, the left side through `M = N + J`, `b = 2N − 3J`
(`n77_al3_phi`, from Theorem 345 (ii)), the right side through `M = 10a + 3` (`θ_H·A`) and
`M = 10a + 1` (`θ_G·B`); after the symmetrisation over `M ↦ −M`, `b ↦ −b` the coefficients agree,
which is the check of 3600 residue classes (`n77_al3_check`, by `decide +kernel`).
-/

@[expose] public section

open Finset QSeries.Analytic MockTheta.N26 MockTheta.N73
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `θ_G(Q) = Σ_{a∈ℤ} (−1)^a Q^{a(5a+1)/2}`. -/
def n77_al3_thetaG (Q : ℂ) : ℂ := ∑' a : ℤ, (-1 : ℂ) ^ a * Q ^ (a * (5 * a + 1) / 2)

/-- `θ_H(Q) = Σ_{a∈ℤ} (−1)^a Q^{a(5a+3)/2}`. -/
def n77_al3_thetaH (Q : ℂ) : ℂ := ∑' a : ℤ, (-1 : ℂ) ^ a * Q ^ (a * (5 * a + 3) / 2)

/-! ### The coefficient functions and the finite check -/

/-- `c⁰_L(M, b)`: `(−1)^{(N−2)/6}` if `N = (3M + b)/5 ≡ 2 (mod 6)` and `J = (2M − b)/5` is odd. -/
def n77_al3_cL0 (M b : ℤ) : ℤ :=
  if (3 * M + b) % 5 = 0 ∧ (3 * M + b) / 5 % 6 = 2 ∧ (2 * M - b) / 5 % 2 = 1 then
    (if (3 * M + b) / 5 % 12 = 2 then 1 else -1) else 0

/-- `c_R(M, b)`: `(−1)^{(M−3)/10}χ_A(b)` for `M ≡ 3`, `(−1)^{(M−1)/10}χ_B(b)` for
`M ≡ 1 (mod 10)`. -/
def n77_al3_cR (M b : ℤ) : ℤ :=
  if M % 10 = 3 then (if M / 10 % 2 = 0 then 1 else -1) * n26_p4_chiA b
  else if M % 10 = 1 then (if M / 10 % 2 = 0 then 1 else -1) * n26_p4_chiB b else 0

/-- The symmetrised left coefficient (for `b > 0`). -/
def n77_al3_PL (M b : ℤ) : ℤ :=
  n77_al3_cL0 M b + n77_al3_cL0 (-M) b - n77_al3_cL0 M (-b) - n77_al3_cL0 (-M) (-b)

/-- The symmetrised right coefficient (for `b > 0`). -/
def n77_al3_PR (M b : ℤ) : ℤ := n77_al3_cR M b + n77_al3_cR (-M) b

/-- **The check of v294 §4** (check C2 of `bailey_proof.py`) on a full period. -/
theorem n77_al3_check : ∀ m c : Fin 60, n77_al3_PL m c = n77_al3_PR m c := by
  decide +kernel

lemma n77_al3_cL0_mod (M b : ℤ) : n77_al3_cL0 M b = n77_al3_cL0 (M % 60) (b % 60) := by
  unfold n77_al3_cL0
  split_ifs <;> omega

lemma n77_al3_chiA_mod (b : ℤ) : n26_p4_chiA b = n26_p4_chiA (b % 60) :=
  (n26_p4_chiA_emod b).symm

lemma n77_al3_chiB_mod (b : ℤ) : n26_p4_chiB b = n26_p4_chiB (b % 60) :=
  (n26_p4_chiB_emod b).symm

lemma n77_al3_cR_mod (M b : ℤ) : n77_al3_cR M b = n77_al3_cR (M % 60) (b % 60) := by
  unfold n77_al3_cR
  rw [n77_al3_chiA_mod b, n77_al3_chiB_mod b, n77_al3_chiA_mod (b % 60), n77_al3_chiB_mod (b % 60)]
  split_ifs <;> omega

lemma n77_al3_PL_mod (M b : ℤ) : n77_al3_PL M b = n77_al3_PL (M % 60) (b % 60) := by
  unfold n77_al3_PL
  rw [n77_al3_cL0_mod M b, n77_al3_cL0_mod (-M) b, n77_al3_cL0_mod M (-b),
    n77_al3_cL0_mod (-M) (-b), n77_al3_cL0_mod (M % 60) (b % 60),
    n77_al3_cL0_mod (-(M % 60)) (b % 60), n77_al3_cL0_mod (M % 60) (-(b % 60)),
    n77_al3_cL0_mod (-(M % 60)) (-(b % 60))]
  have h1 : M % 60 % 60 = M % 60 := by omega
  have h2 : b % 60 % 60 = b % 60 := by omega
  have h3 : -(M % 60) % 60 = -M % 60 := by omega
  have h4 : -(b % 60) % 60 = -b % 60 := by omega
  rw [h1, h2, h3, h4]

lemma n77_al3_PR_mod (M b : ℤ) : n77_al3_PR M b = n77_al3_PR (M % 60) (b % 60) := by
  unfold n77_al3_PR
  rw [n77_al3_cR_mod M b, n77_al3_cR_mod (-M) b, n77_al3_cR_mod (M % 60) (b % 60),
    n77_al3_cR_mod (-(M % 60)) (b % 60)]
  have h1 : M % 60 % 60 = M % 60 := by omega
  have h2 : b % 60 % 60 = b % 60 := by omega
  have h3 : -(M % 60) % 60 = -M % 60 := by omega
  rw [h1, h2, h3]

lemma n77_al3_PL_PR (M b : ℤ) : n77_al3_PL M b = n77_al3_PR M b := by
  rw [n77_al3_PL_mod, n77_al3_PR_mod]
  have hM : 0 ≤ M % 60 ∧ M % 60 < 60 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have hb : 0 ≤ b % 60 ∧ b % 60 < 60 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have := n77_al3_check ⟨(M % 60).toNat, by omega⟩ ⟨(b % 60).toNat, by omega⟩
  simp only at this
  rwa [Int.toNat_of_nonneg hM.1, Int.toNat_of_nonneg hb.1] at this

theorem n77_al3_chiA_odd_check : ∀ c : Fin 60, n26_p4_chiA (-(c : ℤ)) = -n26_p4_chiA c := by
  decide +kernel

theorem n77_al3_chiB_odd_check : ∀ c : Fin 60, n26_p4_chiB (-(c : ℤ)) = -n26_p4_chiB c := by
  decide +kernel

lemma n77_al3_chiA_odd (b : ℤ) : n26_p4_chiA (-b) = -n26_p4_chiA b := by
  have hb : 0 ≤ b % 60 ∧ b % 60 < 60 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have := n77_al3_chiA_odd_check ⟨(b % 60).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg hb.1] at this
  rw [n77_al3_chiA_mod (-b), n77_al3_chiA_mod b, n77_al3_chiA_mod (-(b % 60))] at *
  rw [show -b % 60 = -(b % 60) % 60 by omega, this]

lemma n77_al3_chiB_odd (b : ℤ) : n26_p4_chiB (-b) = -n26_p4_chiB b := by
  have hb : 0 ≤ b % 60 ∧ b % 60 < 60 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have := n77_al3_chiB_odd_check ⟨(b % 60).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg hb.1] at this
  rw [n77_al3_chiB_mod (-b), n77_al3_chiB_mod b, n77_al3_chiB_mod (-(b % 60))] at *
  rw [show -b % 60 = -(b % 60) % 60 by omega, this]

lemma n77_al3_cR_odd (M b : ℤ) : n77_al3_cR M (-b) = -n77_al3_cR M b := by
  unfold n77_al3_cR
  rw [n77_al3_chiA_odd, n77_al3_chiB_odd]
  split_ifs <;> ring

/-- `F_L(M, b) = sg(b)·c⁰_L(M, b)`. -/
def n77_al3_FL (p : ℤ × ℤ) : ℤ := Int.sign p.2 * n77_al3_cL0 p.1 p.2

/-- `F_R(M, b) = c_R(M, b)` for `b > 0`, `0` otherwise. -/
def n77_al3_FR (p : ℤ × ℤ) : ℤ := if 0 < p.2 then n77_al3_cR p.1 p.2 else 0

lemma n77_al3_sym (M b : ℤ) :
    n77_al3_FL (M, b) + n77_al3_FL (-M, b) + n77_al3_FL (M, -b) + n77_al3_FL (-M, -b) =
      n77_al3_FR (M, b) + n77_al3_FR (-M, b) + n77_al3_FR (M, -b) + n77_al3_FR (-M, -b) := by
  have hL : n77_al3_FL (M, b) + n77_al3_FL (-M, b) + n77_al3_FL (M, -b) + n77_al3_FL (-M, -b) =
      Int.sign b * n77_al3_PL M b := by
    simp only [n77_al3_FL, n77_al3_PL, Int.sign_neg]; ring
  rw [hL, n77_al3_PL_PR]
  simp only [n77_al3_FR, n77_al3_PR]
  rcases lt_trichotomy b 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      ite_eq_left (by omega), n77_al3_cR_odd, n77_al3_cR_odd]
    ring
  · simp
  · rw [Int.sign_eq_one_of_pos h, ite_eq_left h, ite_eq_left h, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring

/-! ### The exponent and the three lattice maps -/

/-- `e(M, b) = (6M² + b² − 55)/120`. -/
def n77_al3_e (p : ℤ × ℤ) : ℕ := ((6 * p.1 ^ 2 + p.2 ^ 2 - 55) / 120).toNat

/-- `(n, j) ↦ (M, b) = (N + J, 2N − 3J)` with `N = 6n + 2`, `J = 2j + 1`. -/
def n77_al3_phi (p : ℤ × ℤ) : ℤ × ℤ := (6 * p.1 + 2 * p.2 + 3, 12 * p.1 + 1 - 6 * p.2)

lemma n77_al3_phi_inj : Function.Injective n77_al3_phi := by
  rintro ⟨n, j⟩ ⟨n', j'⟩ h
  simp only [n77_al3_phi, Prod.mk.injEq] at h ⊢
  constructor <;> omega

lemma n77_al3_two_dvd (j : ℤ) : 2 ∣ j * (j + 1) := by
  rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (j + 1), by rw [hk]; ring⟩
  · exact ⟨j * (k + 1), by rw [hk]; ring⟩

lemma n77_al3_nonneg_P (n : ℤ) : 0 ≤ 3 * n ^ 2 + 2 * n := by
  rcases le_or_gt 0 n with h | h
  · positivity
  · nlinarith

lemma n77_al3_nonneg_T (j : ℤ) : 0 ≤ j * (j + 1) / 2 := by
  apply Int.ediv_nonneg _ (by norm_num)
  rcases le_or_gt 0 j with h | h
  · positivity
  · nlinarith

lemma n77_al3_e_phi (p : ℤ × ℤ) :
    n77_al3_e (n77_al3_phi p) = n77_al3_P p.1 + n77_al3_T p.2 := by
  obtain ⟨n, j⟩ := p
  obtain ⟨t, ht⟩ := n77_al3_two_dvd j
  have hT : j * (j + 1) / 2 = t := by rw [ht]; omega
  have hx : (6 * (6 * n + 2 * j + 3) ^ 2 + (12 * n + 1 - 6 * j) ^ 2 - 55) / 120 =
      (3 * n ^ 2 + 2 * n) + j * (j + 1) / 2 := by
    rw [hT, show 6 * (6 * n + 2 * j + 3) ^ 2 + (12 * n + 1 - 6 * j) ^ 2 - 55 =
      120 * ((3 * n ^ 2 + 2 * n) + t) by linear_combination 60 * ht]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp only [n77_al3_e, n77_al3_phi, n77_al3_P, n77_al3_T]
  rw [hx, Int.toNat_add (n77_al3_nonneg_P n) (n77_al3_nonneg_T j)]

lemma n77_al3_neg_one_zpow (n : ℤ) : ((if n % 2 = 0 then 1 else -1 : ℤ) : ℂ) = (-1 : ℂ) ^ n := by
  rcases Int.even_or_odd n with h | h
  · rw [ite_eq_left (Int.even_iff.mp h), h.neg_one_zpow]; simp
  · rw [ite_eq_right (by have := Int.odd_iff.mp h; omega), h.neg_one_zpow]; simp

lemma n77_al3_FL_phi (p : ℤ × ℤ) :
    n77_al3_FL (n77_al3_phi p) = n77_al3_sg p.1 p.2 * (if p.1 % 2 = 0 then 1 else -1) := by
  obtain ⟨n, j⟩ := p
  have hc : n77_al3_cL0 (6 * n + 2 * j + 3) (12 * n + 1 - 6 * j) =
      if n % 2 = 0 then 1 else -1 := by
    unfold n77_al3_cL0
    rw [ite_eq_left (show (3 * (6 * n + 2 * j + 3) + (12 * n + 1 - 6 * j)) % 5 = 0 ∧
      (3 * (6 * n + 2 * j + 3) + (12 * n + 1 - 6 * j)) / 5 % 6 = 2 ∧
      (2 * (6 * n + 2 * j + 3) - (12 * n + 1 - 6 * j)) / 5 % 2 = 1 by omega)]
    split_ifs <;> omega
  simp only [n77_al3_FL, n77_al3_phi, n77_al3_sg]
  rw [hc]
  have hs : Int.sign (12 * n + 1 - 6 * j) = if 0 < 12 * n + 1 - 6 * j then 1 else -1 := by
    split_ifs with h
    · exact Int.sign_eq_one_of_pos h
    · exact Int.sign_eq_neg_one_of_neg (by omega)
  rw [hs]

lemma n77_al3_FL_support {p : ℤ × ℤ} (h : n77_al3_FL p ≠ 0) : p ∈ Set.range n77_al3_phi := by
  obtain ⟨M, b⟩ := p
  simp only [n77_al3_FL, n77_al3_cL0] at h
  by_cases hc : (3 * M + b) % 5 = 0 ∧ (3 * M + b) / 5 % 6 = 2 ∧ (2 * M - b) / 5 % 2 = 1
  · refine ⟨(((3 * M + b) / 5 - 2) / 6, ((2 * M - b) / 5 - 1) / 2), ?_⟩
    simp only [n77_al3_phi, Prod.mk.injEq]
    constructor <;> omega
  · rw [ite_eq_right hc, mul_zero] at h; exact absurd rfl h

/-! ### The left side on the lattice -/

/-- The terms of the left side on `ℤ²`: `F_L(M, b)q^{e(M,b)}`. -/
def n77_al3_WL (q : ℂ) (p : ℤ × ℤ) : ℂ := (n77_al3_FL p : ℂ) * q ^ n77_al3_e p

/-- The terms of the right side on `ℤ²`: `F_R(M, b)q^{e(M,b)}`. -/
def n77_al3_WR (q : ℂ) (p : ℤ × ℤ) : ℂ := (n77_al3_FR p : ℂ) * q ^ n77_al3_e p

lemma n77_al3_WL_phi (q : ℂ) (p : ℤ × ℤ) :
    n77_al3_WL q (n77_al3_phi p) = (n77_al3_sg p.1 p.2 : ℂ) * n77_al3_g q p := by
  rw [n77_al3_WL, n77_al3_FL_phi, n77_al3_e_phi, n77_al3_g, Int.cast_mul, n77_al3_neg_one_zpow,
    pow_add]
  ring

lemma n77_al3_WL_support (q : ℂ) :
    Function.support (n77_al3_WL q) ⊆ Set.range n77_al3_phi := by
  intro p hp
  apply n77_al3_FL_support
  intro h
  apply hp
  simp [n77_al3_WL, h]

lemma n77_al3_left {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (n77_al3_WL q) ∧ 2 * n77_al3_D q = ∑' p, n77_al3_WL q p := by
  have hs := n77_al3_summable_mul hq (fun p ↦ n77_al3_sg p.1 p.2)
    (fun p ↦ by unfold n77_al3_sg; split_ifs <;> simp)
  have hcomp : n77_al3_WL q ∘ n77_al3_phi = fun p ↦ (n77_al3_sg p.1 p.2 : ℂ) * n77_al3_g q p :=
    funext (n77_al3_WL_phi q)
  have hz : ∀ x ∉ Set.range n77_al3_phi, n77_al3_WL q x = 0 := fun x hx ↦ by
    by_contra h; exact hx (n77_al3_WL_support q h)
  refine ⟨(n77_al3_phi_inj.summable_iff hz).mp (hcomp ▸ hs), ?_⟩
  rw [n77_al3_theorem345_ii hq, ← n77_al3_phi_inj.tsum_eq (n77_al3_WL_support q)]
  simp only [n77_al3_WL_phi]
  ring

/-! ### The right side on the lattice -/

lemma n77_al3_zpow_toNat (Q : ℂ) {k : ℤ} (hk : 0 ≤ k) : Q ^ k = Q ^ k.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg hk]

lemma n77_al3_nonneg_k (a c : ℤ) (hc : 0 ≤ c) (hc5 : c ≤ 5) : 0 ≤ a * (5 * a + c) / 2 := by
  apply Int.ediv_nonneg _ (by norm_num)
  rcases le_or_gt 0 a with h | h
  · positivity
  · nlinarith

lemma n77_al3_two_mul_k (a c : ℤ) (hc : c = 1 ∨ c = 3) : 2 * (a * (5 * a + c) / 2) =
    5 * a ^ 2 + c * a := by
  have : 2 ∣ a * (5 * a + c) := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (5 * a + c), by rw [hk]; ring⟩
    · rcases hc with rfl | rfl
      · exact ⟨a * (5 * k + 3), by rw [hk]; ring⟩
      · exact ⟨a * (5 * k + 4), by rw [hk]; ring⟩
  rw [Int.mul_ediv_cancel' this]; ring

/-- `Σ_{a∈ℤ} ‖(−1)^a(q²)^{a(5a+c)/2}‖` converges (`c = 1, 3`). -/
lemma n77_al3_summable_theta {q : ℂ} (hq : ‖q‖ < 1) (c : ℤ) (hc : c = 1 ∨ c = 3) :
    Summable fun a : ℤ ↦ ‖(-1 : ℂ) ^ a * (q ^ 2) ^ (a * (5 * a + c) / 2)‖ := by
  have hc0 : 0 ≤ c ∧ c ≤ 5 := by omega
  have hq2 := n77_al3_sq_lt hq
  have h := n77_al3_summable_int (norm_nonneg _) hq2 (fun a ↦ (a * (5 * a + c) / 2).toNat)
    (fun m ↦ by
      have h2 := n77_al3_two_mul_k (m : ℤ) c hc
      have h3 : (m : ℤ) ≤ (m : ℤ) * (5 * (m : ℤ) + c) / 2 := by nlinarith
      generalize (m : ℤ) * (5 * (m : ℤ) + c) / 2 = k at h3 ⊢
      omega)
    (fun m ↦ by
      have h2 := n77_al3_two_mul_k (-((m : ℤ) + 1)) c hc
      have h3 : (m : ℤ) ≤ -((m : ℤ) + 1) * (5 * -((m : ℤ) + 1) + c) / 2 := by nlinarith
      generalize -((m : ℤ) + 1) * (5 * -((m : ℤ) + 1) + c) / 2 = k at h3 ⊢
      omega)
  convert h using 1
  funext a
  rw [n77_al3_zpow_toNat _ (n77_al3_nonneg_k a c hc0.1 hc0.2), norm_mul, norm_zpow, norm_neg,
    norm_one, one_zpow, one_mul, norm_pow]

lemma n77_al3_summable_shift {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (K : ℕ) :
    Summable fun n : ℕ ↦ ρ ^ (n - K) := by
  rw [← summable_nat_add_iff K]
  simpa using summable_geometric_of_lt_one hρ0 hρ

/-- `Σ_n ‖χ(n)q^{(n²−r)/120}‖` converges for every `χ` with values in `{−1, 0, 1}`. -/
lemma n77_al3_summable_false {q : ℂ} (hq : ‖q‖ < 1) (χ : ℤ → ℤ) (hχ : ∀ n, |χ n| ≤ 1)
    (r : ℕ) (hr : r ≤ 49) :
    Summable fun n : ℕ ↦ ‖(χ n : ℂ) * q ^ ((n ^ 2 - r) / 120)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (n77_al3_summable_shift (norm_nonneg q) hq 120)
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  have h1 : |(χ n : ℝ)| ≤ 1 := by exact_mod_cast hχ n
  have h2 : n - 120 ≤ (n ^ 2 - r) / 120 := by
    rcases le_or_gt n 120 with h | h
    · omega
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : n * 120 ≤ n ^ 2 := by nlinarith
      omega
  calc |(χ n : ℝ)| * ‖q‖ ^ ((n ^ 2 - r) / 120) ≤ 1 * ‖q‖ ^ (n - 120) :=
        mul_le_mul h1 (pow_le_pow_of_le_one (norm_nonneg _) hq.le h2) (by positivity)
          (by norm_num)
    _ = ‖q‖ ^ (n - 120) := one_mul _

lemma n77_al3_chiA_abs (n : ℤ) : |n26_p4_chiA n| ≤ 1 := by
  unfold n26_p4_chiA; split_ifs <;> simp

lemma n77_al3_chiB_abs (n : ℤ) : |n26_p4_chiB n| ≤ 1 := by
  unfold n26_p4_chiB; split_ifs <;> simp

theorem n77_al3_chiA_sq_check : ∀ r : Fin 120, n26_p4_chiA (r : ℕ) ≠ 0 → (r : ℕ) ^ 2 % 120 = 1 := by
  decide +kernel

theorem n77_al3_chiB_sq_check :
    ∀ r : Fin 120, n26_p4_chiB (r : ℕ) ≠ 0 → (r : ℕ) ^ 2 % 120 = 49 := by
  decide +kernel

lemma n77_al3_chiA_120 (n : ℕ) : n26_p4_chiA (n : ℤ) = n26_p4_chiA ((n % 120 : ℕ) : ℤ) := by
  rw [← n26_p4_chiA_emod, ← n26_p4_chiA_emod ((n % 120 : ℕ) : ℤ)]
  congr 1; omega

lemma n77_al3_chiB_120 (n : ℕ) : n26_p4_chiB (n : ℤ) = n26_p4_chiB ((n % 120 : ℕ) : ℤ) := by
  rw [← n26_p4_chiB_emod, ← n26_p4_chiB_emod ((n % 120 : ℕ) : ℤ)]
  congr 1; omega

lemma n77_al3_chiA_sq {n : ℕ} (h : n26_p4_chiA n ≠ 0) : n ^ 2 % 120 = 1 := by
  rw [n77_al3_chiA_120] at h
  have := n77_al3_chiA_sq_check ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩ h
  simp only at this
  rw [Nat.pow_mod]; exact this

lemma n77_al3_chiB_sq {n : ℕ} (h : n26_p4_chiB n ≠ 0) : n ^ 2 % 120 = 49 := by
  rw [n77_al3_chiB_120] at h
  have := n77_al3_chiB_sq_check ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩ h
  simp only at this
  rw [Nat.pow_mod]; exact this

/-- `(a, n) ↦ (10a + s, n)`. -/
def n77_al3_psi (s : ℤ) (p : ℤ × ℕ) : ℤ × ℤ := (10 * p.1 + s, (p.2 : ℤ))

lemma n77_al3_psi_inj (s : ℤ) : Function.Injective (n77_al3_psi s) := by
  rintro ⟨a, n⟩ ⟨a', n'⟩ h
  simp only [n77_al3_psi, Prod.mk.injEq] at h ⊢
  constructor <;> omega

/-- The `A`- or `B`-part of the right side on `ℤ²` (`s = 3` with `χ_A`, `s = 1` with `χ_B`). -/
def n77_al3_WRs (q : ℂ) (s : ℤ) (χ : ℤ → ℤ) (p : ℤ × ℤ) : ℂ :=
  if 0 < p.2 ∧ p.1 % 10 = s then
    ((if p.1 / 10 % 2 = 0 then 1 else -1 : ℤ) : ℂ) * (χ p.2 : ℂ) * q ^ n77_al3_e p
  else 0

lemma n77_al3_WR_eq (q : ℂ) (p : ℤ × ℤ) :
    n77_al3_WR q p = n77_al3_WRs q 3 n26_p4_chiA p + n77_al3_WRs q 1 n26_p4_chiB p := by
  obtain ⟨M, b⟩ := p
  simp only [n77_al3_WR, n77_al3_FR, n77_al3_cR, n77_al3_WRs]
  by_cases hb : 0 < b
  · by_cases h3 : M % 10 = 3
    · have h1 : ¬ M % 10 = 1 := by omega
      simp only [hb, h3, true_and, ite_true]
      push_cast; ring
    · by_cases h1 : M % 10 = 1
      · simp only [hb, h1, true_and, ite_true]
        push_cast; ring
      · simp [hb, h3, h1]
  · simp [hb]

lemma n77_al3_WRs_support (q : ℂ) (s : ℤ) (_hs : 0 ≤ s ∧ s < 10) (χ : ℤ → ℤ) :
    Function.support (n77_al3_WRs q s χ) ⊆ Set.range (n77_al3_psi s) := by
  rintro ⟨M, b⟩ hp
  simp only [Function.mem_support, n77_al3_WRs] at hp
  by_cases h : 0 < b ∧ M % 10 = s
  · refine ⟨((M - s) / 10, b.toNat), ?_⟩
    simp only [n77_al3_psi, Prod.mk.injEq]
    constructor <;> omega
  · rw [ite_eq_right h] at hp; exact absurd rfl hp

/-- `u(a)·v(n) = W_s(10a + s, n)`: the product of the theta and false theta terms. -/
lemma n77_al3_WRs_psi (q : ℂ) (s : ℤ) (hs : s = 1 ∨ s = 3) (χ : ℤ → ℤ) (r : ℕ)
    (hr : 6 * s ^ 2 - 55 = -(r : ℤ)) (hχ : ∀ n : ℕ, χ n ≠ 0 → (n ^ 2 % 120 = r ∧ r ≤ 49))
    (hχ0 : χ 0 = 0) (p : ℤ × ℕ) :
    n77_al3_WRs q s χ (n77_al3_psi s p) =
      ((-1 : ℂ) ^ p.1 * (q ^ 2) ^ (p.1 * (5 * p.1 + s) / 2)) *
        ((χ p.2 : ℂ) * q ^ ((p.2 ^ 2 - r) / 120)) := by
  obtain ⟨a, n⟩ := p
  simp only [n77_al3_WRs, n77_al3_psi]
  by_cases hχn : χ n = 0
  · rw [hχn]; split_ifs <;> simp
  obtain ⟨hn120, hr49⟩ := hχ n hχn
  have hn : 0 < (n : ℤ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd hχ0 hχn
    · exact_mod_cast h
  have hs0 : 0 ≤ s ∧ s < 10 := by omega
  have hm : (10 * a + s) % 10 = s := by omega
  have hd : (10 * a + s) / 10 = a := by omega
  simp only [hn, hm, hd, and_self, ↓reduceIte]
  rw [n77_al3_neg_one_zpow,
    n77_al3_zpow_toNat _ (n77_al3_nonneg_k a s hs0.1 (by omega))]
  -- the exponents
  have hk := n77_al3_two_mul_k a s hs
  have hk0 := n77_al3_nonneg_k a s hs0.1 (by omega)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n ^ 2 = 120 * t + r := ⟨n ^ 2 / 120, by omega⟩
  have hdiv : (n ^ 2 - r) / 120 = t := by rw [ht]; omega
  have he : n77_al3_e (10 * a + s, (n : ℤ)) = 2 * (a * (5 * a + s) / 2).toNat + t := by
    simp only [n77_al3_e]
    have hz : (n : ℤ) ^ 2 = 120 * t + r := by exact_mod_cast ht
    rw [show 6 * (10 * a + s) ^ 2 + (n : ℤ) ^ 2 - 55 =
      120 * (2 * (a * (5 * a + s) / 2) + t) by rw [hk, hz]; linear_combination hr]
    rw [Int.mul_ediv_cancel_left _ (by norm_num)]
    generalize a * (5 * a + s) / 2 = k at hk0 ⊢
    omega
  rw [he, hdiv, pow_add, pow_mul]
  ring

lemma n77_al3_right_part {q : ℂ} (hq : ‖q‖ < 1) (s : ℤ) (hs : s = 1 ∨ s = 3) (χ : ℤ → ℤ)
    (hχa : ∀ n, |χ n| ≤ 1) (r : ℕ) (hr : 6 * s ^ 2 - 55 = -(r : ℤ))
    (hχ : ∀ n : ℕ, χ n ≠ 0 → (n ^ 2 % 120 = r ∧ r ≤ 49)) (hχ0 : χ 0 = 0) (hr49 : r ≤ 49) :
    Summable (n77_al3_WRs q s χ) ∧
      (∑' a : ℤ, (-1 : ℂ) ^ a * (q ^ 2) ^ (a * (5 * a + s) / 2)) *
        (∑' n : ℕ, (χ n : ℂ) * q ^ ((n ^ 2 - r) / 120)) = ∑' p, n77_al3_WRs q s χ p := by
  have hs0 : 0 ≤ s ∧ s < 10 := by omega
  have h1 := n77_al3_summable_theta hq s hs
  have h2 := n77_al3_summable_false hq χ hχa r hr49
  have hcomp : n77_al3_WRs q s χ ∘ n77_al3_psi s = fun p : ℤ × ℕ ↦
      ((-1 : ℂ) ^ p.1 * (q ^ 2) ^ (p.1 * (5 * p.1 + s) / 2)) *
        ((χ p.2 : ℂ) * q ^ ((p.2 ^ 2 - r) / 120)) :=
    funext (n77_al3_WRs_psi q s hs χ r hr hχ hχ0)
  have hz : ∀ x ∉ Set.range (n77_al3_psi s), n77_al3_WRs q s χ x = 0 := fun x hx ↦ by
    by_contra h; exact hx (n77_al3_WRs_support q s hs0 χ h)
  refine ⟨((n77_al3_psi_inj s).summable_iff hz).mp
    (hcomp ▸ (summable_mul_of_summable_norm h1 h2)), ?_⟩
  rw [tsum_mul_tsum_of_summable_norm h1 h2,
    ← (n77_al3_psi_inj s).tsum_eq (n77_al3_WRs_support q s hs0 χ)]
  exact tsum_congr fun p ↦ (n77_al3_WRs_psi q s hs χ r hr hχ hχ0 p).symm

lemma n77_al3_right {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (n77_al3_WR q) ∧
      n77_al3_thetaH (q ^ 2) * n73a_falseA q + n77_al3_thetaG (q ^ 2) * n73a_falseB q =
        ∑' p, n77_al3_WR q p := by
  obtain ⟨sA, eA⟩ := n77_al3_right_part hq 3 (by norm_num) n26_p4_chiA n77_al3_chiA_abs 1
    (by norm_num) (fun n h ↦ ⟨n77_al3_chiA_sq h, by norm_num⟩) (by decide) (by norm_num)
  obtain ⟨sB, eB⟩ := n77_al3_right_part hq 1 (by norm_num) n26_p4_chiB n77_al3_chiB_abs 49
    (by norm_num) (fun n h ↦ ⟨n77_al3_chiB_sq h, by norm_num⟩) (by decide) (by norm_num)
  have hW : n77_al3_WR q = fun p ↦ n77_al3_WRs q 3 n26_p4_chiA p + n77_al3_WRs q 1 n26_p4_chiB p :=
    funext (n77_al3_WR_eq q)
  refine ⟨hW ▸ sA.add sB, ?_⟩
  rw [show (∑' p, n77_al3_WR q p) = ∑' p, (n77_al3_WRs q 3 n26_p4_chiA p +
    n77_al3_WRs q 1 n26_p4_chiB p) from tsum_congr (n77_al3_WR_eq q), sA.tsum_add sB, ← eA, ← eB]
  rfl

/-! ### The symmetrisation -/

/-- The four sign changes of `(M, b)`. -/
def n77_al3_flip (ε δ : Bool) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (if ε then -p.1 else p.1, if δ then -p.2 else p.2)
  invFun p := (if ε then -p.1 else p.1, if δ then -p.2 else p.2)
  left_inv p := by cases ε <;> cases δ <;> simp
  right_inv p := by cases ε <;> cases δ <;> simp

lemma n77_al3_e_flip (ε δ : Bool) (p : ℤ × ℤ) : n77_al3_e (n77_al3_flip ε δ p) = n77_al3_e p := by
  cases ε <;> cases δ <;> simp [n77_al3_flip, n77_al3_e]

/-- `4Σ F q^e = Σ (F + F∘σ₁ + F∘σ₂ + F∘σ₃) q^e`. -/
lemma n77_al3_tsum_sym (q : ℂ) (F : ℤ × ℤ → ℤ)
    (hs : Summable fun p ↦ (F p : ℂ) * q ^ n77_al3_e p) :
    4 * ∑' p, (F p : ℂ) * q ^ n77_al3_e p =
      ∑' p : ℤ × ℤ, ((F (p.1, p.2) + F (-p.1, p.2) + F (p.1, -p.2) + F (-p.1, -p.2) : ℤ) : ℂ) *
        q ^ n77_al3_e p := by
  have hf : ∀ ε δ, ∑' p, (F p : ℂ) * q ^ n77_al3_e p =
      ∑' p, (F (n77_al3_flip ε δ p) : ℂ) * q ^ n77_al3_e p := fun ε δ ↦ by
    rw [← (n77_al3_flip ε δ).tsum_eq]
    exact tsum_congr fun p ↦ by rw [n77_al3_e_flip]
  have hsf : ∀ ε δ, Summable fun p ↦ (F (n77_al3_flip ε δ p) : ℂ) * q ^ n77_al3_e p :=
    fun ε δ ↦ by
      have := (n77_al3_flip ε δ).summable_iff.mpr hs
      convert this using 1
      funext p; simp only [Function.comp_apply, n77_al3_e_flip]
  have e1 := hf true false
  have e2 := hf false true
  have e3 := hf true true
  have s1 := hsf true false
  have s2 := hsf false true
  have s3 := hsf true true
  rw [show (4 : ℂ) * ∑' p, (F p : ℂ) * q ^ n77_al3_e p = ∑' p, (F p : ℂ) * q ^ n77_al3_e p +
    ∑' p, (F (n77_al3_flip true false p) : ℂ) * q ^ n77_al3_e p +
    ∑' p, (F (n77_al3_flip false true p) : ℂ) * q ^ n77_al3_e p +
    ∑' p, (F (n77_al3_flip true true p) : ℂ) * q ^ n77_al3_e p by rw [← e1, ← e2, ← e3]; ring,
    ← hs.tsum_add s1, ← (hs.add s1).tsum_add s2, ← ((hs.add s1).add s2).tsum_add s3]
  refine tsum_congr fun p ↦ ?_
  simp only [n77_al3_flip, Equiv.coe_fn_mk, ite_true]
  push_cast
  ring

/-- **Lemma P421** (v294): `Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Sₙ =
½[θ_H(q²)A(q) + θ_G(q²)B(q)]`.

Scope: `q ∈ ℂ`, `|q| < 1`; `θ_G`, `θ_H` by their series over `a ∈ ℤ`, `A`, `B` the false theta
series of v292 §0 (`N73.n73a_falseA`, `n73a_falseB`); the finite check of v294 §4 is
`n77_al3_check` (`decide +kernel` on the 3600 classes).
[formalises: v294 Lemma P421] -/
theorem n77_al3_lemmaP421 {q : ℂ} (hq : ‖q‖ < 1) :
    n77_al3_D q =
      1 / 2 * (n77_al3_thetaH (q ^ 2) * n73a_falseA q +
        n77_al3_thetaG (q ^ 2) * n73a_falseB q) := by
  obtain ⟨sL, eL⟩ := n77_al3_left hq
  obtain ⟨sR, eR⟩ := n77_al3_right hq
  have hL := n77_al3_tsum_sym q n77_al3_FL sL
  have hR := n77_al3_tsum_sym q n77_al3_FR sR
  have hLR : ∑' p, n77_al3_WL q p = ∑' p, n77_al3_WR q p := by
    have h4 : (4 : ℂ) * ∑' p, n77_al3_WL q p = 4 * ∑' p, n77_al3_WR q p := by
      simp only [n77_al3_WL, n77_al3_WR]
      rw [hL, hR]
      exact tsum_congr fun p ↦ by rw [n77_al3_sym]
    have : (4 : ℂ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ this h4
  rw [eR, ← hLR, ← eL]
  ring

end MockTheta.N77
