module

public import MockTheta.N77DCoeff
import Mathlib.Tactic

/-!
# v230 Lemma P298 (a): `T_j = ϱ_j(y*)` at every saddle

Assembly of the proof of Lemma P298 (a) of v230: the coefficients of `𝔟*` are
`𝔟*_j(2j − 1)!! = √2·2^j·H_j` (`n77_bj_eq`), `H_j = Σ_{m+i=j}(2m − 1)!!h_{i,2m}` is the formal
Gaussian functional in the Morse coordinate (`n77_lapCoef_morse`), which the recipe (R) evaluates
in the coordinate `û − û*` (`n77_lapCoef_saddle`): `Σ_l (1/8)^l/l!·H_{j−l} = H_0·c_j(y*)`. With
`e^{τ/8}Σϱ_jτ^j = Σc_jτ^j` (`n76_lemP298_b`): `H_j = H_0ϱ_j(y*)` and `T_j = H_j/H_0`.
-/

@[expose] public section

open Complex Filter Topology Set Metric Finset
open scoped Interval Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76 QSeries.Analytic

/-- `Γ(j + ½)·2^j = (2j − 1)!!·Γ(½)`. -/
lemma n77_gamma_half (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) * 2 ^ j = (2 * j - 1).doubleFactorial * Real.Gamma (1 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : ((j : ℝ) + 1 / 2) ≠ 0 := by positivity
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hs, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      doubleFactorial_two_mul_add_one, pow_succ]
    calc ((j : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) * (2 ^ j * 2) =
        (2 * j + 1) * (Real.Gamma ((j : ℝ) + 1 / 2) * 2 ^ j) := by ring
      _ = _ := by rw [ih]; ring

/-- `Σ_{k≤j}Σ_{i≤k}G(k − i, i) = Σ_{l≤j}Σ_{i≤j−l}G(l, i)`. -/
lemma n77_sum_reindex (G : ℕ → ℕ → ℂ) (j : ℕ) :
    ∑ k ∈ range (j + 1), ∑ i ∈ range (k + 1), G (k - i) i =
      ∑ l ∈ range (j + 1), ∑ i ∈ range (j - l + 1), G l i := by
  have hL : ∑ k ∈ range (j + 1), ∑ i ∈ range (k + 1), G (k - i) i =
      ∑ i ∈ range (j + 1), ∑ k ∈ Ico i (j + 1), G (k - i) i :=
    Finset.sum_comm' fun k i ↦ by simp only [Finset.mem_range, Finset.mem_Ico]; omega
  have hR : ∑ l ∈ range (j + 1), ∑ i ∈ range (j - l + 1), G l i =
      ∑ i ∈ range (j + 1), ∑ l ∈ range (j - i + 1), G l i :=
    Finset.sum_comm' fun l i ↦ by simp only [Finset.mem_range]; omega
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [Finset.sum_Ico_eq_sum_range, show j + 1 - i = j - i + 1 by omega]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.add_sub_cancel_left]

/-- `P` is linear on finite sums. -/
lemma n77_P_sum {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) (m : ℕ) (s : Finset ℕ)
    (a : ℕ → ℂ) {g : ℕ → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    n77_P u m (fun v ↦ ∑ i ∈ s, a i * g i v) = ∑ i ∈ s, a i * n77_P u m (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := n77_P_lin hu hu0 (f := fun _ ↦ (0 : ℂ)) (g := fun _ ↦ (0 : ℂ)) analyticAt_const
      analyticAt_const 0 0 m
    simpa using h
  | insert i s hi ih =>
    have hs : AnalyticAt ℂ (fun v ↦ ∑ i ∈ s, a i * g i v) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hg i)
    have e : (fun v ↦ ∑ k ∈ insert i s, a k * g k v) =
        fun v ↦ a i * g i v + 1 * ∑ k ∈ s, a k * g k v := by
      funext v; rw [Finset.sum_insert hi, one_mul]
    rw [e, n77_P_lin hu hu0 (hg i) hs, ih, Finset.sum_insert hi, one_mul]

section Main

variable {Φ Φ1 A U : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ} (h : n77_Sad Φ Φ1 A u0 V)
  (hU : AnalyticAt ℂ U 0) (hU0 : U 0 = u0) (hΦU : ∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2)
include h hU hU0

omit hU hU0 in
lemma n77_f_an (i : ℕ) : AnalyticAt ℂ (fun v ↦ A (u0 + v) * n76_mEps (u0 + v) i) 0 := by
  have hA : AnalyticAt ℂ A (u0 + 0) := by rw [add_zero]; exact n77_sad_A_an h
  have h1 : AnalyticAt ℂ (fun v ↦ A (u0 + v)) 0 := hA.comp (by fun_prop)
  refine h1.mul ?_
  rcases i with _ | n
  · simp only [n76_mEps]; exact analyticAt_const
  · have hm : u0 + 0 ∈ S2piᶜ := by rw [add_zero]; exact n77_notS2pi h h.mem
    have h2 : AnalyticAt ℂ (fun v ↦ n76_mE v n) (u0 + 0) :=
      (n76_m_diff_mE n).analyticAt (n76_m_isOpen_compl.mem_nhds hm)
    exact h2.comp (by fun_prop)

omit h hU hU0 in
lemma n77_P_f (m i : ℕ) :
    n77_P (fun s ↦ U s - u0) m (fun v ↦ A (u0 + v) * n76_mEps (u0 + v) i) =
      tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) i) (2 * m) *
        ((2 * m - 1).doubleFactorial : ℂ) := by
  have e : (fun s ↦ A (u0 + (U s - u0)) * n76_mEps (u0 + (U s - u0)) i *
      deriv (fun s ↦ U s - u0) s) = fun s ↦ n77_aS A U s * n76_mEps (U s) i := by
    funext s
    rw [show u0 + (U s - u0) = U s by ring, deriv_sub_const, n77_aS]; ring
  simp only [n77_P]
  rw [e]

include hΦU in
/-- `Σ_{l≤j}(1/8)^l/l!·H_{j−l} = 𝐀(û*)u′(0)·c_j(y*)`. -/
lemma n77_H_recipe (j : ℕ) :
    ∑ l ∈ range (j + 1), (1 / 8 : ℂ) ^ l / l.factorial * n77_H A U (j - l) =
      A u0 * deriv U 0 * cR (n77_y u0) j := by
  set u : ℂ → ℂ := fun s ↦ U s - u0
  have hu : AnalyticAt ℂ u 0 := hU.sub analyticAt_const
  have hu0 : u 0 = 0 := by simp [u, hU0]
  have hΨu : ∀ᶠ s in 𝓝 0, n77_Psi Φ u0 (u s) = -s ^ 2 / 2 := by
    filter_upwards [hΦU] with s hs
    simp only [n77_Psi, u, show u0 + (U s - u0) = U s by ring, hs]; ring
  have hdu : deriv u 0 = deriv U 0 := by simp only [u]; rw [deriv_sub_const]
  have hβ : deriv (deriv (n77_Psi Φ u0)) 0 = -(1 + n77_y u0 / 2) := n77_Psi_deriv20 h
  have hM := n77_lapCoef_morse (n77_Psi_an h) n77_Psi_zero (n77_Psi_deriv0 h) hβ hu hu0 hΨu
    (n77_amp_an h) j
  rw [n77_lapCoef_saddle h] at hM
  have hsq := n77_deriv_u_sq (n77_Psi_an h) hu hu0 hΨu (n77_Psi_deriv0 h) hβ
  have hd0 : deriv u 0 ≠ 0 := fun h0 ↦ by rw [h0] at hsq; simp at hsq
  -- `𝔞_k = Σ_{i≤k}(1/8)^{k−i}/(k−i)!·f_i`
  have hamp : ∀ k, n77_amp A u0 k = fun v ↦ ∑ i ∈ range (k + 1),
      (1 / 8 : ℂ) ^ (k - i) / (k - i).factorial * (A (u0 + v) * n76_mEps (u0 + v) i) := by
    intro k; funext v
    simp only [n77_amp, n76_mConv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  set G : ℕ → ℕ → ℂ := fun l i ↦ (1 / 8 : ℂ) ^ l / l.factorial *
    (tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) i) (2 * (j - (l + i))) *
      ((2 * (j - (l + i)) - 1).doubleFactorial : ℂ))
  have hP : ∀ k ∈ range (j + 1), n77_P u (j - k) (n77_amp A u0 k) =
      ∑ i ∈ range (k + 1), G (k - i) i := by
    intro k _
    rw [hamp k, n77_P_sum hu hu0 _ _ _ (n77_f_an h)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik := Finset.mem_range.1 hi
    rw [n77_P_f]
    simp only [G]
    rw [show k - i + i = k by omega]
  rw [Finset.sum_congr rfl hP, n77_sum_reindex G j] at hM
  have e : ∑ l ∈ range (j + 1), (1 / 8 : ℂ) ^ l / l.factorial * n77_H A U (j - l) =
      ∑ l ∈ range (j + 1), ∑ i ∈ range (j - l + 1), G l i := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [n77_H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [G]
    rw [show j - l - i = j - (l + i) by omega]
  rw [e, ← hdu]
  rw [show A u0 * deriv u 0 * cR (n77_y u0) j = deriv u 0 * (A u0 * cR (n77_y u0) j) by ring,
    hM]
  field_simp

include hΦU in
lemma n77_dU_ne : deriv U 0 ≠ 0 := by
  set u : ℂ → ℂ := fun s ↦ U s - u0
  have hu : AnalyticAt ℂ u 0 := hU.sub analyticAt_const
  have hu0 : u 0 = 0 := by simp [u, hU0]
  have hΨu : ∀ᶠ s in 𝓝 0, n77_Psi Φ u0 (u s) = -s ^ 2 / 2 := by
    filter_upwards [hΦU] with s hs
    simp only [n77_Psi, u, show u0 + (U s - u0) = U s by ring, hs]; ring
  have hdu : deriv u 0 = deriv U 0 := by simp only [u]; rw [deriv_sub_const]
  have hsq := n77_deriv_u_sq (n77_Psi_an h) hu hu0 hΨu (n77_Psi_deriv0 h) (n77_Psi_deriv20 h)
  rw [← hdu]
  intro h0; rw [h0] at hsq; simp at hsq

omit h hU in
lemma n77_H_zero : n77_H A U 0 = A u0 * deriv U 0 := by
  simp [n77_H, tcoef, n76_mEps, n77_aS, hU0]

include hΦU in
/-- `H_j = H_0·ϱ_j(y*)`. -/
lemma n77_H_rho (j : ℕ) : n77_H A U j = n77_H A U 0 * n76_rho (n77_y u0) j := by
  rw [n77_H_zero hU0]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h1 := n77_H_recipe h hU hU0 hΦU j
    have h2 := (n76_lemP298_b (n77_y u0)).2 j
    rw [Finset.sum_range_succ'] at h1 h2
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Nat.sub_zero] at h1 h2
    have hrest : ∑ l ∈ range j, (1 / 8 : ℂ) ^ (l + 1) / (l + 1).factorial *
        n77_H A U (j - (l + 1)) = A u0 * deriv U 0 * ∑ l ∈ range j,
          (1 / 8 : ℂ) ^ (l + 1) / (l + 1).factorial * n76_rho (n77_y u0) (j - (l + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ih (j - (l + 1)) (by have := Finset.mem_range.1 hl; omega)]; ring
    linear_combination h1 - (A u0 * deriv U 0) * h2 - hrest

include hΦU in
/-- **Lemma P298 (a)**: `T_j = ϱ_j(y*)`. -/
theorem n77_T_eq_rho (j : ℕ) : n77_T A U j = n76_rho (n77_y u0) j := by
  obtain ⟨r, hr0, hr⟩ := n77_exists_r h hU hU0
  have hb := n77_bj_eq h hr hr0 j
  have hb0 := n77_bj_eq h hr hr0 0
  simp only [mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, mul_one, pow_zero]
    at hb0
  have hH := n77_H_rho h hU hU0 hΦU j
  have hH0 : n77_H A U 0 ≠ 0 := by
    rw [n77_H_zero hU0]; exact mul_ne_zero h.A_ne (n77_dU_ne h hU hU0 hΦU)
  have hg : (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * 2 ^ j =
      ((2 * j - 1).doubleFactorial : ℂ) * (Real.Gamma (1 / 2) : ℂ) := by
    exact_mod_cast n77_gamma_half j
  have hg0 : (Real.Gamma (1 / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hdf : ((2 * j - 1).doubleFactorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hbj0 : n77_bj A U 0 ≠ 0 := by rw [hb0]; exact mul_ne_zero hs2 hH0
  rw [n77_T, div_eq_iff (mul_ne_zero hbj0 hg0)]
  apply mul_right_cancel₀ hdf
  linear_combination (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * hb -
    (n76_rho (n77_y u0) j * (Real.Gamma (1 / 2) : ℂ) * ((2 * j - 1).doubleFactorial : ℂ)) * hb0 +
    ((√2 : ℝ) : ℂ) * n77_H A U j * hg +
    (((√2 : ℝ) : ℂ) * ((2 * j - 1).doubleFactorial : ℂ) * (Real.Gamma (1 / 2) : ℂ)) * hH

end Main

end MockTheta.N77
