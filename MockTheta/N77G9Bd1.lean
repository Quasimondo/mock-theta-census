module

public import MockTheta.N77G9Bd
import Mathlib.Tactic

/-!
# The inner sums of the Hecke sides near a root of unity

With `c(ν) = (−1)^ν ξ^{−e(ν)}` (`ξ` a primitive `m`-th root of unity) and `q = e^{−t}ξ`, the
inner sums of `T_r` are `I₁(r) = S(r)f₊(r) + B₋(r)(f₋(r) − f₊(r)) + O(f₊(r) t r)` with
`f_±(r) = e^{tE_±(r)}` and `B₋` bounded (`n77_g9_I1_approx`): two summations by parts with the
periodic coefficients `c(±i)` of mean zero.
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- Partial sums `C(j) = Σ_{i≤j} c(i)`. -/
def n77_g9_Cs (c : ℕ → ℂ) (j : ℕ) : ℂ := ∑ i ∈ range (j + 1), c i

/-- The mean `c̄` of `C` over a period. -/
def n77_g9_cb (c : ℕ → ℂ) (P : ℕ) : ℂ := (∑ j ∈ range P, n77_g9_Cs c j) / P

/-- `K = Σ_{j<P} |C(j) − c̄|`. -/
def n77_g9_KD (c : ℕ → ℂ) (P : ℕ) : ℝ := ∑ j ∈ range P, ‖n77_g9_Cs c j - n77_g9_cb c P‖

lemma n77_g9_KD_nonneg (c : ℕ → ℂ) (P : ℕ) : 0 ≤ n77_g9_KD c P :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

lemma n77_g9_anti_facts {m : ℕ} {u : ℕ → ℂ} (hu : ∀ i, u (i + m) = -u i) :
    (∀ i, u (i + 2 * m) = u i) ∧ ∑ j ∈ range (2 * m), u j = 0 := by
  refine ⟨fun i ↦ by rw [two_mul, ← add_assoc, hu, hu, neg_neg], ?_⟩
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  exact sum_eq_zero fun j _ ↦ by rw [add_comm m j, hu]; ring

lemma n77_g9_B_le {P : ℕ} (hP : 0 < P) {c : ℕ → ℂ} (hc : ∀ i, c (i + P) = c i)
    (hc0 : ∑ j ∈ range P, c j = 0) (r : ℕ) :
    ‖n77_g9_Cs c r - n77_g9_cb c P‖ ≤ n77_g9_KD c P :=
  n77_g9_per_le hP (f := fun r ↦ ‖n77_g9_Cs c r - n77_g9_cb c P‖)
    (fun i ↦ by simp only [n77_g9_Cs]; rw [n77_g9_C_per hc hc0]) (fun _ ↦ norm_nonneg _) r

/-- The inner summation by parts for `f(i) = e^{tE(i)}`. -/
lemma n77_g9_inner_exp {P : ℕ} (hP : 0 < P) {c : ℕ → ℂ} (hc : ∀ i, c (i + P) = c i)
    (hc0 : ∑ j ∈ range P, c j = 0) {E : ℕ → ℕ} (hE : ∀ i, E i ≤ E (i + 1))
    (hE2 : ∀ i, E (i + 1) + E (i + 1) ≤ E i + E (i + 2)) {t : ℝ} (ht : 0 ≤ t) {D : ℝ}
    (hD : ∀ r : ℕ, (E r : ℝ) - E (r - 1) ≤ D * r) (r : ℕ) :
    ‖∑ i ∈ range (r + 1), c i * ((Real.exp (t * E i) : ℝ) : ℂ)
        - n77_g9_cb c P * ((Real.exp (t * E 0) : ℝ) : ℂ)
        - (n77_g9_Cs c r - n77_g9_cb c P) * ((Real.exp (t * E r) : ℝ) : ℂ)‖
      ≤ 2 * n77_g9_KD c P * (Real.exp (t * E r) * (t * (D * r))) := by
  obtain ⟨hmono, hconv⟩ := n77_g9_expconv ht hE hE2
  have h := n77_g9_inner_abel hP hc hc0 hmono hconv r
  refine h.trans ?_
  have hmon : Monotone E := monotone_nat_of_le_succ hE
  have hd := n77_g9_dexp ht (hmon (Nat.sub_le r 1)) (hD r)
  exact mul_le_mul_of_nonneg_left hd (by have := n77_g9_KD_nonneg c P; positivity)

section coef

variable {k ℓ m : ℕ} {ξ : ℂ}

lemma n77_g9_cp_anti (hm : 0 < m) (hp : IsPrimitiveRoot ξ m) (i : ℕ) :
    n77_g9_cz k ℓ ξ ((i + m : ℕ) : ℤ) = -n77_g9_cz k ℓ ξ (i : ℤ) := by
  push_cast; exact n77_g9_cz_anti k ℓ hm hp i

lemma n77_g9_cm_anti (hm : 0 < m) (hp : IsPrimitiveRoot ξ m) (i : ℕ) :
    n77_g9_cz k ℓ ξ (-((i + m : ℕ) : ℤ)) = -n77_g9_cz k ℓ ξ (-(i : ℤ)) := by
  have h := n77_g9_cz_anti k ℓ hm hp (-((i : ℤ) + m))
  rw [show -((i : ℤ) + m) + m = -(i : ℤ) by ring] at h
  push_cast; rw [h, neg_neg]

lemma n77_g9_c3_anti (hm : 0 < m) (hp : IsPrimitiveRoot ξ m) (i : ℕ) :
    n77_g9_cz k ℓ ξ (-1 - ((i + m : ℕ) : ℤ)) = -n77_g9_cz k ℓ ξ (-1 - (i : ℤ)) := by
  have h := n77_g9_cz_anti k ℓ hm hp (-1 - ((i : ℤ) + m))
  rw [show -1 - ((i : ℤ) + m) + m = -1 - (i : ℤ) by ring] at h
  push_cast; rw [h, neg_neg]

end coef

lemma n77_g9_Ep_step (k ℓ i : ℕ) : n77_v7_Ep k ℓ i ≤ n77_v7_Ep k ℓ (i + 1) := by
  rw [n77_v7_Ep_succ]; omega

lemma n77_g9_Em_step (k ℓ i : ℕ) : n77_v7_Em k ℓ i ≤ n77_v7_Em k ℓ (i + 1) := by
  rw [n77_v7_Em_succ]; omega

lemma n77_g9_Ep_conv (k ℓ i : ℕ) :
    n77_v7_Ep k ℓ (i + 1) + n77_v7_Ep k ℓ (i + 1) ≤ n77_v7_Ep k ℓ i + n77_v7_Ep k ℓ (i + 2) := by
  rw [show i + 2 = (i + 1) + 1 by ring, n77_v7_Ep_succ k ℓ (i + 1), n77_v7_Ep_succ k ℓ i]
  nlinarith

lemma n77_g9_Em_conv (k ℓ i : ℕ) :
    n77_v7_Em k ℓ (i + 1) + n77_v7_Em k ℓ (i + 1) ≤ n77_v7_Em k ℓ i + n77_v7_Em k ℓ (i + 2) := by
  rw [show i + 2 = (i + 1) + 1 by ring, n77_v7_Em_succ k ℓ (i + 1), n77_v7_Em_succ k ℓ i]
  nlinarith

lemma n77_g9_Ep_D (k ℓ r : ℕ) :
    (n77_v7_Ep k ℓ r : ℝ) - n77_v7_Ep k ℓ (r - 1) ≤ (2 * k + 1) * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, n77_v7_Ep_succ]
  have : 2 * k + 1 - ℓ ≤ 2 * k + 1 := Nat.sub_le _ _
  have h' : ((2 * k + 1 - ℓ : ℕ) : ℝ) ≤ 2 * k + 1 := by exact_mod_cast this
  push_cast; nlinarith

lemma n77_g9_Em_D {k ℓ : ℕ} (hℓ : ℓ ≤ k) (r : ℕ) :
    (n77_v7_Em k ℓ r : ℝ) - n77_v7_Em k ℓ (r - 1) ≤ (2 * k + 1) * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, n77_v7_Em_succ]
  have h' : (ℓ : ℝ) ≤ k := by exact_mod_cast hℓ
  push_cast; nlinarith

/-- `(q^E)⁻¹ = e^{tE} ξ^{−E}` for `q = e^{−t}ξ`. -/
lemma n77_g9_qinv (t : ℝ) (ξ : ℂ) (E : ℕ) :
    ((((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ E)⁻¹ = ((Real.exp (t * E) : ℝ) : ℂ) * (ξ ^ E)⁻¹ := by
  rw [mul_pow, mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, n77_g9_rho_pow,
    ← Real.exp_neg, neg_neg]

lemma n77_g9_qpow (t : ℝ) (ξ : ℂ) (E : ℕ) :
    (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ E = ((Real.exp (-(t * E)) : ℝ) : ℂ) * ξ ^ E := by
  rw [mul_pow, ← Complex.ofReal_pow, n77_g9_rho_pow]

/-- **The inner sums of `F₁`**: `I₁(r) = S(r)f₊(r) + B₋(r)(f₋(r) − f₊(r)) + O(f₊(r) t r)`. -/
lemma n77_g9_I1_approx {k ℓ m : ℕ} (hℓ : ℓ ≤ k) (hm : 0 < m) {ξ : ℂ}
    (hp : IsPrimitiveRoot ξ m) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    ‖n77_g9_I1 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r -
        (n77_g9_S (n77_g9_cz k ℓ ξ) r * ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ) +
          (n77_g9_Cs (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) r -
            n77_g9_cb (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) (2 * m)) *
          (((Real.exp (t * n77_v7_Em k ℓ r) : ℝ) : ℂ) -
            ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ)))‖ ≤
      2 * (n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m) +
        n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) (2 * m)) *
        (Real.exp (t * n77_v7_Ep k ℓ r) * (t * ((2 * k + 1) * r))) := by
  set c := n77_g9_cz k ℓ ξ
  set cp : ℕ → ℂ := fun i ↦ c (i : ℤ) with hcp
  set cm : ℕ → ℂ := fun i ↦ c (-(i : ℤ)) with hcm
  obtain ⟨hcpP, hcp0⟩ := n77_g9_anti_facts (u := cp) (m := m) (n77_g9_cp_anti hm hp)
  obtain ⟨hcmP, hcm0⟩ := n77_g9_anti_facts (u := cm) (m := m) (n77_g9_cm_anti hm hp)
  have hP : 0 < 2 * m := by omega
  have hip := n77_g9_inner_exp hP hcpP hcp0 (n77_g9_Ep_step k ℓ) (n77_g9_Ep_conv k ℓ) ht
    (n77_g9_Ep_D k ℓ) r
  have him := n77_g9_inner_exp hP hcmP hcm0 (n77_g9_Em_step k ℓ) (n77_g9_Em_conv k ℓ) ht
    (n77_g9_Em_D hℓ) r
  have hE0 : n77_v7_Ep k ℓ 0 = 0 := by simp [n77_v7_Ep]
  have hM0 : n77_v7_Em k ℓ 0 = 0 := by simp [n77_v7_Em]
  rw [hE0, CharP.cast_eq_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at hip
  rw [hM0, CharP.cast_eq_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at him
  -- the sums
  have hsp : ∑ i ∈ range (r + 1), (-1) ^ i *
      ((((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ n77_v7_Ep k ℓ i)⁻¹ =
      ∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) :=
    sum_congr rfl fun i _ ↦ by
      simp only [hcp, c]; rw [n77_g9_qinv, n77_g9_cz_pos hℓ]; ring
  have hsm : ∑ i ∈ range (r + 1), (-1) ^ i *
      ((((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ n77_v7_Em k ℓ i)⁻¹ =
      ∑ i ∈ range (r + 1), cm i * ((Real.exp (t * n77_v7_Em k ℓ i) : ℝ) : ℂ) :=
    sum_congr rfl fun i _ ↦ by
      simp only [hcm, c]; rw [n77_g9_qinv, n77_g9_cz_neg]; ring
  -- `S = C₊ + C₋ − 1` and `c̄₊ + c̄₋ = 1`
  have hc0 : c 0 = 1 := n77_g9_cz_zero k ℓ ξ
  have hS : ∀ j, n77_g9_S c j = n77_g9_Cs cp j + n77_g9_Cs cm j - 1 := fun j ↦ by
    rw [n77_g9_S_eq, hc0]; rfl
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hSsum : ∑ j ∈ range (2 * m), n77_g9_S c j = 0 := by
    rw [two_mul, sum_range_add, ← sum_add_distrib]
    exact sum_eq_zero fun j _ ↦ by rw [add_comm m j, n77_g9_S_shift hc]; ring
  have hcb : n77_g9_cb cp (2 * m) + n77_g9_cb cm (2 * m) = 1 := by
    have hP' : ((2 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have e : ∑ j ∈ range (2 * m), (n77_g9_Cs cp j + n77_g9_Cs cm j) =
        ∑ j ∈ range (2 * m), (n77_g9_S c j + 1) := sum_congr rfl fun j _ ↦ by rw [hS]; ring
    rw [sum_add_distrib, sum_add_distrib, hSsum, sum_const, card_range] at e
    simp only [n77_g9_cb]
    rw [← add_div, e, div_eq_one_iff_eq hP']
    simp
  -- combine
  rw [n77_g9_I1, hsp, hsm]
  set fp := ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ)
  set fm := ((Real.exp (t * n77_v7_Em k ℓ r) : ℝ) : ℂ)
  have e : ∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) +
      ∑ i ∈ range (r + 1), cm i * ((Real.exp (t * n77_v7_Em k ℓ i) : ℝ) : ℂ) - 1 -
      (n77_g9_S c r * fp + (n77_g9_Cs cm r - n77_g9_cb cm (2 * m)) * (fm - fp)) =
      (∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) -
        n77_g9_cb cp (2 * m) - (n77_g9_Cs cp r - n77_g9_cb cp (2 * m)) * fp) +
      (∑ i ∈ range (r + 1), cm i * ((Real.exp (t * n77_v7_Em k ℓ i) : ℝ) : ℂ) -
        n77_g9_cb cm (2 * m) - (n77_g9_Cs cm r - n77_g9_cb cm (2 * m)) * fm) := by
    rw [hS]; linear_combination (1 - fp) * hcb
  rw [e]
  have hmle : Real.exp (t * n77_v7_Em k ℓ r) ≤ Real.exp (t * n77_v7_Ep k ℓ r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast n77_g9_Em_le_Ep hℓ r) ht)
  have hx : 0 ≤ t * ((2 * k + 1) * r) := by positivity
  have hKm := n77_g9_KD_nonneg cm (2 * m)
  refine (norm_add_le _ _).trans ?_
  have him' : 2 * n77_g9_KD cm (2 * m) * (Real.exp (t * n77_v7_Em k ℓ r) * (t * ((2 * k + 1) * r)))
      ≤ 2 * n77_g9_KD cm (2 * m) * (Real.exp (t * n77_v7_Ep k ℓ r) * (t * ((2 * k + 1) * r))) := by
    gcongr
  have := him.trans him'
  linarith

end MockTheta.N77
