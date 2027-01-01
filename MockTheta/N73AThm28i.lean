module

public import MockTheta.N73AThm28
public import MockTheta.N58GLaw
import Mathlib.Tactic

/-!
# Theorem 28 (i) of v36: the law of `φ₀`, `φ₁` with the kernel integrals of the fixed point

Notation of v36 and of `MockTheta.N73AThm28`: for `Im τ > 0`, `b = √τ`, `r = e^{πiτ}`,
`p = r̃ = e^{−πi/τ}`, `Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ` (`n73a_Phi`),
`𝒮 = N26.n26_p4_S`, and (v36 §0, item 2 (i))

  `N₀ = (i/b)·q^{1/60}·p^{−1/24}·J(1/b; −1)`,  `N₁ = (i/b)·q^{19/60}·p^{−1/24}·J(b + 1/b; −1)`,

`J(·; −1)` the kernel integral (kernel `1/(1 − e^{2πs/b})`) on a line `e^{−iδ}(ih₀ + ℝ)` admissible
for the strip `0` at `c₀ = −τ/2`, i.e. between the kernel poles `−ib` and `0`
(`N33.n33_m_Jup τ (−τ/2) δ h₀`, the line of `N58.n58_gp_line`).

* `n73a_F_phi0`, `n73a_F_phi1`: `𝔉(1/t, −t; t²) = φ₀(t)`, `𝔉(t, −t; t²) = φ₁(t)/t`;
* `n73a_root_neg_half`: `(−iτ)^{−1/2} = i·e^{−πi/4}/b`;
* `n73a_thm28_i_line`, `n73a_thm28_i`: **Theorem 28 (i)**,
  `Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + (N₀, N₁)ᵀ`;
* `n73a_thm28`: the whole Theorem 28 (both forms of `N`).
-/

@[expose] public section

open Complex Matrix QSeries.Modular QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N6 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N37
  MockTheta.N54 MockTheta.N58 MockTheta.Z9

lemma n73a_two_half (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- `𝔉(1/t, −t; t²) = Σ t^{n²}(−t; t²)ₙ = φ₀(t)`. -/
theorem n73a_F_phi0 {t : ℂ} (ht : t ≠ 0) : n37_F t⁻¹ (-t) (t ^ 2) = n6_c101_phi0 t := by
  unfold n37_F n6_c101_phi0
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [← pow_mul, n73a_two_half, inv_pow]
  have e : n * (n + 1) = n ^ 2 + n := by ring
  rw [e, pow_add]
  field_simp

/-- `𝔉(t, −t; t²) = Σ t^{n²+2n}(−t; t²)ₙ = φ₁(t)/t`. -/
theorem n73a_F_phi1 {t : ℂ} (ht : t ≠ 0) : n37_F t (-t) (t ^ 2) = n6_c101_phi1 t / t := by
  unfold n37_F n6_c101_phi1
  rw [← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, n73a_two_half]
  have e : (n + 1) ^ 2 = n + n * (n + 1) + 1 := by ring
  rw [e, pow_succ, pow_add]
  field_simp
  ring

/-- `(−iτ)^{−1/2} = i·e^{−πi/4}/b` for `Im τ > 0`. -/
theorem n73a_root_neg_half {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ (-(1 / 2 : ℂ)) = I * cexp (-(π * I / 4)) / z9_b τ := by
  have hb := z9_b_ne_zero hτ
  have hE : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  have hsq : (cexp (-(π * I / 4)) * z9_b τ) ^ 2 = -I * τ := by
    rw [mul_pow, exp_neg_pi_quarter_sq, z9_b_sq hτ]
  have hval : cexp (-(π * I / 4)) = ((√2 / 2 : ℝ) : ℂ) - ((√2 / 2 : ℝ) : ℂ) * I := by
    rw [show -((π : ℂ) * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hre : 0 < (cexp (-(π * I / 4)) * z9_b τ).re := by
    obtain ⟨h1, h2⟩ := z9_b_re_im_pos hτ
    rw [hval]
    simp only [mul_re, sub_re, sub_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    have h2p : (0 : ℝ) < √2 := by positivity
    ring_nf
    positivity
  have hs := sqrt_eq_of_sq_of_re_pos hsq hre
  rw [Complex.cpow_neg, cpow_half_eq, hs]
  have hI : I * cexp (-(π * I / 4)) ^ 2 = 1 := by
    rw [exp_neg_pi_quarter_sq]; ring_nf; rw [I_sq]; ring
  field_simp
  linear_combination -hI

/-- `N = (N₀, N₁)ᵀ` of v36 §0, item 2 (i), with `J(·; −1)` on the line `e^{−iδ}(ih₀ + ℝ)`:
`N₀ = (i/b)·q^{1/60}·p^{−1/24}·J(1/b)`, `N₁ = (i/b)·q^{19/60}·p^{−1/24}·J(b + 1/b)`. -/
def n73a_N1L (τ : ℂ) (δ h₀ : ℝ) : Fin 2 → ℂ :=
  (I / z9_b τ * cexp (π * I / (24 * τ))) •
    ![qOf (τ / 60) * n33_m_Jup τ (-τ / 2) δ h₀ (1 / z9_b τ),
      qOf (19 * τ / 60) * n33_m_Jup τ (-τ / 2) δ h₀ (z9_b τ + 1 / z9_b τ)]

/-- `N` of the form (i), on the chosen admissible line (`N58.n58_gp_line`). -/
def n73a_N1 (τ : ℂ) : Fin 2 → ℂ := n73a_N1L τ (n58_gp_line τ).1 (n58_gp_line τ).2

lemma n73a_T1 (hτ : 0 < τ.im) : n37_T τ (1 - τ / 2) = -(n21_p τ)⁻¹ := by
  have := z9_ne_zero hτ
  rw [n37_T, n21_p_eq, ← Complex.exp_neg, neg_neg,
    show π * I * (2 * (1 - τ / 2) - 1) / τ = π * I / τ + -(π * I) by field_simp; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

lemma n73a_T2 (hτ : 0 < τ.im) : n37_T τ (1 + τ / 2) = -(n21_p τ)⁻¹ := by
  have := z9_ne_zero hτ
  rw [n37_T, n21_p_eq, ← Complex.exp_neg, neg_neg,
    show π * I * (2 * (1 + τ / 2) - 1) / τ = π * I / τ + π * I by field_simp; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The two instances of Theorem Y′ (v35) used in the proof, in the variables of v36. -/
theorem n73a_Y_pair (hτ : 0 < τ.im) {δ h₀ : ℝ} (hadm : n34_l_adm τ (-τ / 2) 0 δ h₀) :
    n6_c101_phi0 (n54_d_r τ) = n54_d_nu τ * (n33_m_Jup τ (-τ / 2) δ h₀ (1 / z9_b τ) +
        n21_I τ (n54_d_del τ) 0 * n6_c101_phi0 (n21_p τ) +
        n21_I τ (n54_d_del τ) (1 / z9_b τ) * (n6_c101_phi1 (n21_p τ) / n21_p τ)) ∧
    n6_c101_phi1 (n54_d_r τ) / n54_d_r τ =
      n54_d_nu τ * (n33_m_Jup τ (-τ / 2) δ h₀ (z9_b τ + 1 / z9_b τ) +
        n21_I τ (n54_d_del τ) (z9_b τ) * n6_c101_phi0 (n21_p τ) +
        n21_I τ (n54_d_del τ) (z9_b τ + 1 / z9_b τ) * (n6_c101_phi1 (n21_p τ) / n21_p τ)) := by
  have h0 := z9_ne_zero hτ
  have hb := z9_b_ne_zero hτ
  have hb2 := z9_b_sq hτ
  have hr0 : n54_d_r τ ≠ 0 := Complex.exp_ne_zero _
  have hp0 : n21_p τ ≠ 0 := n21_p_ne τ
  have hδ : 0 < δ := hadm.1
  have hδ' : δ < π / 2 - arg (z9_b τ) := n54_y_delta_lt hτ hadm
  have hI := n58_gp_I_del hτ hδ hδ'
  have h1 := n58_gp_Y hτ hadm (1 - τ / 2)
  have h2 := n58_gp_Y hτ hadm (1 + τ / 2)
  have ez1 : cexp (2 * π * I * (1 - τ / 2)) = (n54_d_r τ)⁻¹ := by
    rw [n54_d_r, ← Complex.exp_neg, show 2 * π * I * (1 - τ / 2) = 2 * π * I + -(π * I * τ) by
      ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have ez2 : cexp (2 * π * I * (1 + τ / 2)) = n54_d_r τ := by
    rw [n54_d_r, show 2 * π * I * (1 + τ / 2) = 2 * π * I + π * I * τ by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, one_mul]
  have hpp : -(n21_p τ ^ 2 * -(n21_p τ)⁻¹) = n21_p τ := by field_simp
  have hpi : -(-(n21_p τ)⁻¹) = (n21_p τ)⁻¹ := neg_neg _
  have hmp : -1 * n21_p τ = -n21_p τ := neg_one_mul _
  rw [ez1, n58_gp_yv, n58_gp_Q, n73a_F_phi0 hr0] at h1
  rw [ez2, n58_gp_yv, n58_gp_Q, n73a_F_phi1 hr0] at h2
  unfold n54_y_Ybr at h1 h2
  rw [n58_gp_wt hτ, n73a_T1 hτ, hI, hI, hpp, hpi, hmp, n73a_F_phi0 hp0, n73a_F_phi1 hp0] at h1
  rw [n58_gp_wt hτ, n73a_T2 hτ, hI, hI, hpp, hpi, hmp, n73a_F_phi0 hp0, n73a_F_phi1 hp0] at h2
  have ea1 : (1 - τ / 2 - -τ / 2 : ℂ) / z9_b τ = 1 / z9_b τ := by congr 1; ring
  have ea0 : (1 - τ / 2 - -τ / 2 - 1 : ℂ) / z9_b τ = 0 := by
    rw [show (1 - τ / 2 - -τ / 2 - 1 : ℂ) = 0 by ring, zero_div]
  have eb1 : (1 + τ / 2 - -τ / 2 : ℂ) / z9_b τ = z9_b τ + 1 / z9_b τ := by
    rw [show (1 + τ / 2 - -τ / 2 : ℂ) = 1 + z9_b τ * z9_b τ by rw [← sq, hb2]; ring]
    field_simp
    ring
  have eb0 : (1 + τ / 2 - -τ / 2 - 1 : ℂ) / z9_b τ = z9_b τ := by
    rw [show (1 + τ / 2 - -τ / 2 - 1 : ℂ) = z9_b τ * z9_b τ by rw [← sq, hb2]; ring]
    field_simp
  rw [ea1, ea0] at h1
  rw [eb1, eb0] at h2
  constructor
  · rw [h1]; field_simp; ring
  · rw [h2]; field_simp; ring

lemma n73a_qOf_nat (z : ℂ) (n : ℕ) : qOf (n * z) = qOf z ^ n := by
  rw [qOf, qOf, ← Complex.exp_nat_mul]; congr 1; ring

lemma n73a_qOf_neg (z : ℂ) : qOf (-z) = (qOf z)⁻¹ := by
  rw [qOf, qOf, ← Complex.exp_neg]; congr 1; ring

/-- **Theorem 28 (i)** of v36 on an admissible line:
`Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ)`, `N` of the form (i). -/
theorem n73a_thm28_i_line {τ : ℂ} (hτ : 0 < τ.im) {δ h₀ : ℝ}
    (hadm : n34_l_adm τ (-τ / 2) 0 δ h₀) :
    n73a_Phi τ = (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) +
      n73a_N1L τ δ h₀ := by
  have h0 := z9_ne_zero hτ
  have hb := z9_b_ne_zero hτ
  obtain ⟨H1, H2⟩ := n73a_Y_pair hτ hadm
  obtain ⟨m0, m1, mb, mb1⟩ := n21_propM hτ (n54_d_del_pos hτ) (n54_d_del_lt hτ)
  rw [m0, m1] at H1
  rw [mb, mb1] at H2
  have hr0 : n54_d_r τ ≠ 0 := Complex.exp_ne_zero _
  have H2' := (div_eq_iff hr0).1 H2
  set u := qOf (τ / 240) with hu
  set v := qOf (1 / (240 * τ)) with hv
  have hu0 : u ≠ 0 := qOf_ne_zero _
  have hv0 : v ≠ 0 := qOf_ne_zero _
  have fu : ∀ c : ℕ, qOf (c * τ / 240) = u ^ c := fun c ↦ by
    rw [← n73a_qOf_nat]; congr 1; ring
  have fv : ∀ c : ℕ, qOf (c / (240 * τ)) = v ^ c := fun c ↦ by
    rw [← n73a_qOf_nat]; congr 1; ring
  have fu' : ∀ c : ℕ, qOf (-(c * τ / 240)) = (u ^ c)⁻¹ := fun c ↦ by
    rw [n73a_qOf_neg, fu]
  have fv' : ∀ c : ℕ, qOf (-(c / (240 * τ))) = (v ^ c)⁻¹ := fun c ↦ by
    rw [n73a_qOf_neg, fv]
  have hr : n54_d_r τ = u ^ 120 := by
    rw [n54_d_r, ← fu, qOf]; congr 1; push_cast; ring
  have hr' : qOf (τ / 2) = u ^ 120 := by rw [← fu]; congr 1; push_cast; ring
  have hp : n21_p τ = (v ^ 120)⁻¹ := by
    rw [n21_p, ← fv']; congr 1; push_cast; field_simp; ring
  have e1 : cexp (π * I * τ / 24) = u ^ 5 := by
    rw [← fu, qOf]; congr 1; push_cast; ring
  have e2 : cexp (π * I / (24 * τ)) = v ^ 5 := by
    rw [← fv, qOf]; congr 1; push_cast; field_simp; ring
  have a1 : qOf (-τ / 60) = (u ^ 4)⁻¹ := by rw [← fu']; congr 1; push_cast; ring
  have a2 : qOf (-1 / τ / 60) = (v ^ 4)⁻¹ := by
    rw [← fv']; congr 1; push_cast; field_simp; ring
  have a3 : qOf (19 * (-1 / τ) / 60) = (v ^ 76)⁻¹ := by
    rw [← fv']; congr 1; push_cast; field_simp; ring
  have a4 : qOf (-19 * τ / 60) = (u ^ 76)⁻¹ := by rw [← fu']; congr 1; push_cast; ring
  have a5 : qOf (τ / 60) = u ^ 4 := by rw [← fu]; congr 1; push_cast; ring
  have a6 : qOf (19 * τ / 60) = u ^ 76 := by rw [← fu]; congr 1; push_cast; ring
  have a7 : qOf (-τ / 240) = u⁻¹ := by rw [← pow_one u, ← fu']; congr 1; push_cast; ring
  have a8 : qOf (-49 * τ / 240) = (u ^ 49)⁻¹ := by rw [← fu']; congr 1; push_cast; ring
  have a9 : qOf (-(-1 / τ) / 240) = v := by
    rw [← pow_one v, ← fv]; congr 1; push_cast; field_simp
  have a10 : qOf (-49 * (-1 / τ) / 240) = v ^ 49 := by
    rw [← fv]; congr 1; push_cast; field_simp
  have hpq : qOf (-1 / τ / 2) = n21_p τ := rfl
  rw [n73a_Phi, n73a_Phi, n73a_N1L, hr', a7, a8, a9, a10, hpq, a5, a6, e2]
  rw [n73a_root_neg_half hτ]
  rw [hr] at H1 H2'
  simp only [n54_d_nu, e1, e2, a1, a2, a3, a4] at H1 H2'
  ext i
  fin_cases i
  · simp [n26_p4_S]
    rw [H1, hp]
    push_cast
    field_simp
    ring
  · simp [n26_p4_S]
    rw [H2', hp]
    push_cast
    field_simp
    ring

/-- **Theorem 28 (i)** of v36: for `Im τ > 0`,
`r^{−1/120}φ₀(r) = (−iτ)^{−1/2}(2/√5)[s₂·r̃^{−1/120}φ₀(r̃) + s₁·r̃^{−49/120}φ₁(r̃)] + N₀`,
`r^{−49/120}φ₁(r) = (−iτ)^{−1/2}(2/√5)[s₁·r̃^{−1/120}φ₀(r̃) − s₂·r̃^{−49/120}φ₁(r̃)] + N₁`,
`N₀ = (i/b)q^{1/60}p^{−1/24}J(1/b; −1)`, `N₁ = (i/b)q^{19/60}p^{−1/24}J(b + 1/b; −1)`.

Scope: vector form `Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N` with `Φ̃ = n73a_Phi`, `𝒮 = n26_p4_S`
and `N = n73a_N1 τ`; `J(·; −1)` is `n33_m_Jup τ (−τ/2) δ h₀` on the chosen line admissible for the
strip `0` at `c₀ = −τ/2` (`n58_gp_line`; every admissible line gives the law,
`n73a_thm28_i_line`); principal root. Theorem Y′ of v35 and Proposition M of v24 are used in
their Lean forms without hypotheses (`n54_y_thmYp`, `n21_propM`).
[formalises: v36 Theorem 28 (i)] -/
theorem n73a_thm28_i {τ : ℂ} (hτ : 0 < τ.im) :
    n73a_Phi τ = (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) + n73a_N1 τ :=
  n73a_thm28_i_line hτ (n58_gp_line_adm hτ)

/-- **Theorem 28** of v36: for `Im τ > 0`, `Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ)` with `N` in
the kernel-integral form (i) (`n73a_N1`) and in the Mordell-integral form (ii) (`n73a_N2`).

Scope: as in `n73a_thm28_i` and `n73a_thm28_ii`.
[formalises: v36 Theorem 28] -/
theorem n73a_thm28 {τ : ℂ} (hτ : 0 < τ.im) :
    n73a_Phi τ = (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) + n73a_N1 τ ∧
      n73a_Phi τ = (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) + n73a_N2 τ :=
  ⟨n73a_thm28_i hτ, n73a_thm28_ii hτ⟩

end MockTheta.N73

end
