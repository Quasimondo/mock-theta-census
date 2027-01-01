module

public import MockTheta.N37SLaw
import Mathlib.Tactic

/-!
# v34 Theorem 26: one frame, the full group

Notation of `MockTheta.N37Defs`, `MockTheta.N37SLaw`.

* `n37_nu_ne_adm`: `ν(a) ≠ 0` for admissible `c₀` off the poles `κ ∈ P` (zeros of `Φ_b(iκ/b)`
  lie at height at most that of `−c_b`, below the line).
* `n37_H_add_one`, `n37_TLaw`: (T) `𝐉(a, c₀, x + 1) = C_T·𝐉(a, c₀, x)`.
* `n37_det_Sy`: `det 𝐒_y = λ²e^{−2πic₀}·det 𝐒(a₁)` (v30), nonzero where `ν ≠ 0`.
* `n37_thm26`: **Theorem 26** of v34.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  QSeries.Analytic QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-! ### `ν ≠ 0` for admissible `c₀` -/

lemma n37_N_pt_zero (hx : 0 < x.im) (k : ℕ) (n : ℤ) :
    z9_N x (z9_pt x (-(k + 1 / 2)) (n - 1 / 2)) = 0 := by
  rw [z9_N, qPochhammerInf_eq_zero_iff _ (z9_norm_Q_lt_one hx)]
  refine ⟨k, ?_⟩
  rw [z9_aN_pt hx, z9_Q, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

/-- **`ν(a) ≠ 0`** for `c₀` admissible (line through `0`) and `κ = c₀ + x/2 ∉ P`. -/
theorem n37_nu_ne_adm (hx : 0 < x.im) {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (a : ℂ) : n34_l_nu x a c₀ ≠ 0 := by
  have hadm' := (n34_l_g_adm_zero_iff hx).2 hadm
  obtain ⟨hδ, hδ', -, -, hpos⟩ := hadm'
  obtain ⟨hA, hB⟩ := n34_l_AB_pos hx hδ hδ'
  set s := n34_l_s x c₀ 0
  have hs : s = z9_pt x (z9_cM x s) (z9_cN x s) := (z9_pt_coord hx s).symm
  have hht := hpos
  rw [n34_l_ht_coord hx] at hht
  have hlow : ¬ (z9_cM x s ≤ -(1 / 2) ∧ z9_cN x s ≤ -(1 / 2)) := by
    rintro ⟨h1, h2⟩; nlinarith
  have hPsi : n34_l_Psi x (-s) ≠ 0 := by
    by_cases hN : z9_N x (-s) ≠ 0
    · rw [n34_l_Psi_of_N hN]
      refine div_ne_zero (fun hD ↦ ?_) hN
      rw [hs, z9_neg_pt] at hD hN
      obtain ⟨n, k, h1, h2⟩ := z9_D_eq_zero hx hD
      rcases le_or_gt k 0 with hk | hk
      · obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hk
        apply hN
        rw [h1, h2, hj]
        convert n37_N_pt_zero hx j (n + 1) using 2 <;> push_cast <;> ring
      · apply hlow
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        constructor <;> linarith
    · push_neg at hN
      have hg := n34_mc_good_of hx hP
      have hD : z9_D x s ≠ 0 := hg.resolve_left (by simpa using hN)
      rw [n34_l_Psi_of_D hx (by rwa [neg_neg]), neg_neg]
      refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) fun hN' ↦ ?_)
        (mul_ne_zero (n33_K0_ne hx) hD)
      rw [hs] at hN'
      rw [hs, z9_neg_pt] at hN
      obtain ⟨k, n, h1, -⟩ := n21_a_N_eq_zero hx hN'
      obtain ⟨k', n', h1', -⟩ := n21_a_N_eq_zero hx hN
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      have : (0 : ℝ) ≤ k' := k'.cast_nonneg
      linarith
  have hb := z9_b_ne_zero hx
  unfold n34_l_nu n34_l_Phi
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero
    (mul_ne_zero (mul_ne_zero (n33_K0_ne hx) (Complex.exp_ne_zero _)) hPsi))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) (mul_ne_zero hb (Complex.exp_ne_zero _))

/-! ### (T) -/

lemma n37_qOf_sq_quarter (m : ℕ) :
    qOf ((m : ℂ) ^ 2 / 4) = (1 + I) / 2 + (1 - I) / 2 * (-1) ^ m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [pow_mul, neg_one_sq, one_pow, qOf]
    rw [Complex.exp_eq_one_iff.2 ⟨(k : ℤ) ^ 2, by push_cast; ring⟩]
    ring
  · rw [pow_succ (-1 : ℂ) (2 * k), pow_mul, neg_one_sq, one_pow, qOf]
    have : 2 * π * I * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 4) =
        π / 2 * I + ((k : ℤ) ^ 2 + k : ℤ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring

/-- `H(y; q)` at `x + 1`: `H_e(y; q) + i·H_o(y; q)`. -/
lemma n37_H_add_one (hx : 0 < x.im) (y : ℂ) :
    n21_H (x + 1) y = n21_He x y + I * n21_Ho x y := by
  have h1 := n21_c_hasSum_H hx y
  have h2 := n21_c_hasSum_H hx (-y)
  have h := (h1.mul_left ((1 + I) / 2)).add (h2.mul_left ((1 - I) / 2))
  have hq : qOf (x + 1) = qOf x := by
    rw [qOf, qOf, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold n21_H
  rw [hq]
  have e : n21_He x y + I * n21_Ho x y =
      (1 + I) / 2 * n21_H x y + (1 - I) / 2 * n21_H x (-y) := by
    unfold n21_He n21_Ho; ring
  rw [show (∑' m : ℕ, y ^ m * qOf ((m : ℂ) ^ 2 * (x + 1) / 4) / (qOf x; qOf x)_m) =
      (1 + I) / 2 * n21_H x y + (1 - I) / 2 * n21_H x (-y) from ?_, e]
  rw [← h.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have : qOf ((m : ℂ) ^ 2 * (x + 1) / 4) = qOf ((m : ℂ) ^ 2 * x / 4) * qOf ((m : ℂ) ^ 2 / 4) := by
    rw [qOf, qOf, qOf, ← Complex.exp_add]; congr 1; ring
  rw [this, n37_qOf_sq_quarter, neg_pow]
  ring

/-- **(T)**: `𝐉(a, c₀, x + 1) = C_T·𝐉(a, c₀, x)`. -/
theorem n37_TLaw (hx : 0 < x.im) (a c₀ : ℂ) :
    n37_frame (x + 1) a c₀ = n37_CT * n37_frame x a c₀ := by
  have hQ : z9_Q (x + 1) = z9_Q x := by
    rw [z9_Q, z9_Q, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hy : n34_l_yv (x + 1) c₀ = n34_l_yv x c₀ := by unfold n34_l_yv; rw [hQ]
  have hmu : n37_mu (x + 1) a c₀ = I * n37_mu x a c₀ := by
    unfold n37_mu
    have : qOf (-(3 * (x + 1) / 4)) = I * qOf (-(3 * x / 4)) := by
      rw [qOf, qOf, show 2 * π * I * -(3 * (x + 1) / 4) =
        π / 2 * I + 2 * π * I * -(3 * x / 4) + (-1 : ℤ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    rw [this]; ring
  have hh : qOf ((x + 1) / 2) = -qOf (x / 2) := by
    rw [qOf, qOf, show 2 * π * I * ((x + 1) / 2) = π * I + 2 * π * I * (x / 2) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  unfold n37_frame n37_CT
  rw [hQ, hy, hmu, hh]
  simp only [n37_H_add_one hx, n21_He, n21_Ho, neg_neg, mul_neg, neg_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals (ring_nf; try simp only [I_sq]; try ring_nf)

/-! ### The determinant -/

/-- `det 𝐒_y = λ²·e^{−2πic₀}·det 𝐒(a₁)` with `𝐒` of v30, for any first row. -/
theorem n37_det_Sy (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (Jf : ℂ → ℂ) (a c₀ : ℂ) :
    (n37_SyG Jf x δ a c₀).det =
      n37_lam x a c₀ ^ 2 * cexp (-(2 * π * I * c₀)) * (n27_d_S x δ (a - c₀)).det := by
  obtain ⟨l1, l2, l3, l4, -, -⟩ := n37_lower hx δ a c₀
  rw [(n27_theorem20 hx hδ hδ' (a - c₀)).2.2.2.1, Matrix.det_fin_three]
  simp only [n37_SyG, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, l1, l2, l3, l4]
  ring

lemma n37_det_Sy_ne (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (Jf : ℂ → ℂ) (a c₀ : ℂ) (hν : n34_l_nu x a c₀ ≠ 0) : (n37_SyG Jf x δ a c₀).det ≠ 0 := by
  have hx0 := z9_ne_zero hx
  rw [n37_det_Sy hx hδ hδ', (n27_theorem20 hx hδ hδ' (a - c₀)).2.2.2.2]
  have hlam : n37_lam x a c₀ ≠ 0 := div_ne_zero hν (n37_pre_ne hx _)
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam) (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (qOf_ne_zero _)) (qOf_ne_zero _))
      (Complex.exp_ne_zero _))
  exact neg_ne_zero.2 (div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero hx0))

/-! ### Theorem 26 -/

lemma n37_det_K (x a c₀ : ℂ) : (n37_K x a c₀).det = 2 * n37_k x a c₀ ^ 2 := by
  simp [n37_K, Matrix.det_fin_three]; ring

lemma n37_det_R (x a c₀ : ℂ) :
    (n37_R x a c₀).det = n37_wt x c₀ ^ 2 * n21_p x * n37_T x a := by
  simp [n37_R, Matrix.det_fin_three]; ring

/-- **Theorem 26** of v34. For `Im x > 0`, `a ∈ ℂ`, `c₀` admissible (line through `0`):
(S) `K(P)·𝐉(S·P)·R(P)·𝐒_y(P) = Δ_y(P)·𝐉(P)`, that is `𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹` with
`Λ_S = K⁻¹·Δ_y` and `W = R·𝐒_y`; (T) `𝐉(T·P) = C_T·𝐉(P)`; `det 𝐒_y ≠ 0`.

Scope: `𝐉` is `n37_frame` (with `𝔉` = `n37_F`, `H` = `n21_H`), `S·P` is
`(n37_Sa x a, n37_Sc x c₀, −1/x)`, `T·P = (a, c₀, x + 1)`, `𝐒_y` is `n37_Sy34` (`J` on the line
`e^{−iδ}ℝ`, `I` = `n21_I x δ`), `K`, `R`, `Δ_y`, `C_T` are `n37_K`, `n37_R`, `n37_Del`, `n37_CT`.
As in `n37_thmY_offP`, `κ = c₀ + x/2` is off the poles `P` of `ν` (`n34_mc_P`).
[formalises: v34 Theorem 26] -/
theorem n37_thm26 (hx : 0 < x.im) {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (a : ℂ) :
    n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n37_R x a c₀ *
        n37_Sy34 x δ a c₀ = n37_Del x a c₀ * n37_frame x a c₀ ∧
    n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) =
      (n37_K x a c₀)⁻¹ * n37_Del x a c₀ * n37_frame x a c₀ *
        (n37_R x a c₀ * n37_Sy34 x δ a c₀)⁻¹ ∧
    n37_frame (x + 1) a c₀ = n37_CT * n37_frame x a c₀ ∧
    (n37_Sy34 x δ a c₀).det ≠ 0 := by
  have hδ' : δ < π / 2 - arg (z9_b x) := by
    have := hadm.2.1
    rwa [n34_l_g_n27_b hx, abs_of_pos (z9_arg_b hx).1] at this
  have hδ := hadm.1
  have hY : ∀ a, n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) =
      n37_Yrhs (fun a ↦ n37_cJ34 x δ a c₀) x δ a c₀ := fun a ↦ by
    rw [n37_thmY_offP hx hadm hP a]; unfold n37_Yrhs n37_cJ34 n37_i0 n37_i1 n37_Ybr; ring
  have hS := n37_S_of_Y hx hδ hδ' (fun a ↦ n37_cJ34 x δ a c₀) a c₀ (hY a) (hY (a + x))
  have hdet := n37_det_Sy_ne hx hδ hδ' (fun a ↦ n37_cJ34 x δ a c₀) a c₀
    (n37_nu_ne_adm hx hadm hP a)
  have hK : IsUnit (n37_K x a c₀).det := by
    rw [n37_det_K]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 ?_))
    unfold n37_k
    exact neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.exp_ne_zero _)) (qOf_ne_zero _)) (Complex.exp_ne_zero _)))
  have hW : IsUnit (n37_R x a c₀ * n37_Sy34 x δ a c₀).det := by
    rw [Matrix.det_mul, n37_det_R]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Complex.exp_ne_zero _)) (n21_p_ne x)) (Complex.exp_ne_zero _)) hdet)
  refine ⟨hS, ?_, n37_TLaw hx a c₀, hdet⟩
  simp only [n37_Sy34] at hW ⊢
  rw [Matrix.mul_assoc (n37_K x a c₀)⁻¹ (n37_Del x a c₀), ← hS]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hK, ← Matrix.mul_assoc (n37_R x a c₀),
    Matrix.mul_nonsing_inv _ hW, Matrix.mul_one]

end MockTheta.N37
