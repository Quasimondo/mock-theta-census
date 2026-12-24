module

public import MockTheta.N74NH
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v121 Theorem 124, Step 5: the series `α₊`, `β₊`, `β₋` on the ray

On the ray `x = ρe^{i·arctan ½}` (`h = 2πρ ≤ e^{−1}`, `B = C·log(1/h)`, `s = 5^{−1/2}`), with
`a = lh`, Lemma P102 (i) for finite products (`n74_k_P102_i`) gives for the terms of `α₊`, `β₋`,
`β₊` of Lemma P95 (`n74_n_αT`, `n74_n_βT`)

  `|αT₊(l)| ≤ e^{J₁(a)/h + 2B}·|p|^l`,  `|βT₋(l)| ≤ e^{J₁(a)/h + 2B}·|p|^l/(1 − |p|)`,
  `|βT₊(l)| ≤ e^{J₂(a)/h + 2B}·|p|^l/(1 − |p|)`,

with `J₁(a) = −(s/2)a² − g₁(a) + g₁(2a)`, `J₂(a) = −(s/2)a² − g₂(a) + g₁(2a)` of (I′); by
Lemma P103 (`n74_k_P103_J1`, `n74_k_P103_J2`) `J₁ ≤ 0.27`, `J₂ ≤ 1.6`, so
`|α₊| ≤ e^{0.27/h + 2B}/(1 − |p|)`, `|β₋| ≤ e^{0.27/h + 2B}/(1 − |p|)²` and
`|β₊| ≤ e^{1.6/h + 2B}/(1 − |p|)²` (`n74_n_αβ_bounds`). The factor `|p|^l` (from `p^{2l}`,
`p^{3l+1}` in the terms) replaces the tail estimate for `a ≥ 6` of v121.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.N65 QSeries.Analytic

lemma n74_n_fin_prods (ρ : ℝ) (l : ℕ) :
    qPochhammer (-1 * n74_d_p (n74_d_xr ρ)) (n74_d_p (n74_d_xr ρ) ^ 2) l =
      ∏ j ∈ range l, (1 - n74_k_E n74_k_z ((j + 1 / 2) * (2 * π * ρ))) ∧
    qPochhammer (-1 * n74_d_p (n74_d_xr ρ) ^ 2) (n74_d_p (n74_d_xr ρ) ^ 2) l =
      ∏ j ∈ range l, (1 + n74_k_E n74_k_z ((j + 1) * (2 * π * ρ))) ∧
    qPochhammer (-(-1) * n74_d_p (n74_d_xr ρ) ^ 2) (n74_d_p (n74_d_xr ρ) ^ 2) l =
      ∏ j ∈ range l, (1 - n74_k_E n74_k_z ((j + 1) * (2 * π * ρ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold qPochhammer <;> refine prod_congr rfl fun j _ ↦ ?_
  · rw [show -1 * n74_d_p (n74_d_xr ρ) * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j =
      -(n74_d_p (n74_d_xr ρ) * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j) by ring, (n74_n_fac ρ j).2,
      neg_neg]
  · rw [show -1 * n74_d_p (n74_d_xr ρ) ^ 2 * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j =
      -(n74_d_p (n74_d_xr ρ) ^ 2 * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j) by ring, (n74_n_fac ρ j).1,
      sub_neg_eq_add]
  · rw [show -(-1) * n74_d_p (n74_d_xr ρ) ^ 2 * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j =
      n74_d_p (n74_d_xr ρ) ^ 2 * (n74_d_p (n74_d_xr ρ) ^ 2) ^ j by ring, (n74_n_fac ρ j).1]

/-- `|p|^{l²} = e^{−(s/2)(lh)²/h}` on the ray. -/
lemma n74_n_pow_sq {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) :
    ‖n74_d_p (n74_d_xr ρ)‖ ^ (l ^ 2) =
      Real.exp (-(n74_k_s / 2) * (l * (2 * π * ρ)) ^ 2 / (2 * π * ρ)) := by
  have hpi := Real.pi_pos
  rw [n74_m_p_norm_xr, ← Real.exp_nat_mul]
  congr 1; push_cast; field_simp

/-- The common estimate: `‖p‖^{l²+k}·|N|/|D| ≤ e^{J/h + 2B}·‖p‖^l/c` from the bounds of the two
products, with `J = −(s/2)a² − g + g₁(2a)`. -/
lemma n74_n_term_le {ρ : ℝ} (hρ : 0 < ρ) {l k : ℕ} (hk : l ≤ k) {N D : ℂ} {g B c : ℝ}
    (hc : 0 < c) (hN : ‖N‖ ≤ Real.exp (-(g / (2 * π * ρ)) + B))
    (hD : Real.exp (-(n74_k_g1 n74_k_z (2 * (l * (2 * π * ρ))) / (2 * π * ρ)) - B) * c ≤ ‖D‖) :
    ‖n74_d_p (n74_d_xr ρ)‖ ^ (l ^ 2 + k) * ‖N‖ / ‖D‖ ≤
      Real.exp ((-(n74_k_s / 2) * (l * (2 * π * ρ)) ^ 2 - g +
        n74_k_g1 n74_k_z (2 * (l * (2 * π * ρ)))) / (2 * π * ρ) + 2 * B) *
        ‖n74_d_p (n74_d_xr ρ)‖ ^ l / c := by
  have hpi := Real.pi_pos
  set h := 2 * π * ρ
  have hh : 0 < h := by positivity
  set q := ‖n74_d_p (n74_d_xr ρ)‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q ≤ 1 := (n74_n_p_lt hρ).le
  have hpow : q ^ (l ^ 2 + k) ≤ q ^ (l ^ 2) * q ^ l := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  set E := Real.exp (-(n74_k_g1 n74_k_z (2 * (l * h)) / h) - B)
  set F := Real.exp ((-(n74_k_s / 2) * (l * h) ^ 2 - g + n74_k_g1 n74_k_z (2 * (l * h))) / h +
    2 * B)
  have hD0 : 0 < ‖D‖ := (mul_pos (Real.exp_pos _) hc).trans_le hD
  have hmain : q ^ (l ^ 2 + k) * ‖N‖ ≤ F * q ^ l * E := by
    calc q ^ (l ^ 2 + k) * ‖N‖ ≤ q ^ (l ^ 2) * q ^ l * Real.exp (-(g / h) + B) :=
          mul_le_mul hpow hN (norm_nonneg _) (by positivity)
      _ = F * q ^ l * E := by
          rw [n74_n_pow_sq hρ, mul_comm (Real.exp _) (q ^ l), mul_assoc, ← Real.exp_add,
            mul_comm F (q ^ l), mul_assoc (q ^ l), ← Real.exp_add]
          congr 2; field_simp; ring
  rw [div_le_div_iff₀ hD0 hc]
  calc q ^ (l ^ 2 + k) * ‖N‖ * c ≤ F * q ^ l * E * c := by gcongr
    _ = F * q ^ l * (E * c) := by ring
    _ ≤ F * q ^ l * ‖D‖ := by gcongr

/-- The bounds for the terms of `α₊`, `β₋`, `β₊`. -/
theorem n74_n_αβT_bounds {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) (l : ℕ) :
    let p := n74_d_p (n74_d_xr ρ)
    let h := 2 * π * ρ
    let B := n74_k_C n74_k_z * Real.log (1 / h)
    ‖n74_n_αT 1 p l‖ ≤ Real.exp (0.27 / h + 2 * B) * ‖p‖ ^ l / 1 ∧
    ‖n74_n_βT (-1) p l‖ ≤ Real.exp (0.27 / h + 2 * B) * ‖p‖ ^ l / (1 - ‖p‖) ∧
    ‖n74_n_βT 1 p l‖ ≤ Real.exp (1.6 / h + 2 * B) * ‖p‖ ^ l / (1 - ‖p‖) := by
  intro p h B
  have hpi := Real.pi_pos
  have hh0 : 0 < h := by positivity
  have hp := n74_n_p_lt hρ
  have hp1 : 0 < 1 - ‖p‖ := by linarith
  have hP := (n74_k_P102_i n74_n_z_norm1 n74_k_zre_pos).1 h hh0 hh1
  obtain ⟨fh, -, -⟩ := hP (1 / 2) (by simp)
  obtain ⟨f1, -, -⟩ := hP 1 (by simp)
  obtain ⟨e1, e2, e3⟩ := n74_n_fin_prods ρ l
  have h2a : ((2 * l : ℕ) : ℝ) * h = 2 * (l * h) := by push_cast; ring
  -- the denominator `(q; q)_{2l}`
  have hD2 : Real.exp (-(n74_k_g1 n74_k_z (2 * (l * h)) / h) - B) * 1 ≤
      ‖qPochhammer (p ^ 2) (p ^ 2) (2 * l)‖ := by
    have hne := n74_d_qp_ne hp (k := 2) (by norm_num) (2 * l)
    have b := (f1 (2 * l)).1
    rw [h2a] at b
    rw [n74_m_qp2] at hne ⊢
    rw [mul_one]
    exact n74_n_log_low hne b
  -- the denominator `(q; q)_{2l+1}`
  have hD3 : Real.exp (-(n74_k_g1 n74_k_z (2 * (l * h)) / h) - B) * (1 - ‖p‖) ≤
      ‖qPochhammer (p ^ 2) (p ^ 2) (2 * l + 1)‖ := by
    rw [qPochhammer_succ', norm_mul]
    rw [mul_one] at hD2
    refine mul_le_mul hD2 ?_ hp1.le (norm_nonneg _)
    have h1 := norm_sub_norm_le (1 : ℂ) (p ^ 2 * (p ^ 2) ^ (2 * l))
    rw [norm_one] at h1
    have h2 : ‖p ^ 2 * (p ^ 2) ^ (2 * l)‖ ≤ ‖p‖ := by
      rw [← pow_succ', norm_pow, norm_pow, ← pow_mul]
      exact pow_le_of_le_one (norm_nonneg _) hp.le (by omega)
    linarith
  have hJ1 := div_le_div_of_nonneg_right (n74_k_P103_J1 (a := l * h) (by positivity)) hh0.le
  have hJ2 := div_le_div_of_nonneg_right (n74_k_P103_J2 (a := l * h) (by positivity)) hh0.le
  unfold n74_k_J1 at hJ1
  unfold n74_k_J2 at hJ2
  have hN1 : ‖qPochhammer (-1 * p) (p ^ 2) l‖ ≤ Real.exp (-(n74_k_g1 n74_k_z (l * h) / h) + B) := by
    rw [e1]; exact n74_n_log_up (fh l).1
  have hN2 : ‖qPochhammer (-1 * p ^ 2) (p ^ 2) l‖ ≤
      Real.exp (-(n74_k_g2 n74_k_z (l * h) / h) + B) := by
    rw [e2]; exact n74_n_log_up (f1 l).2
  have hN3 : ‖qPochhammer (-(-1) * p ^ 2) (p ^ 2) l‖ ≤
      Real.exp (-(n74_k_g1 n74_k_z (l * h) / h) + B) := by
    rw [e3]; exact n74_n_log_up (f1 l).1
  have hq : 0 ≤ ‖p‖ ^ l / 1 := by positivity
  have hq' : 0 ≤ ‖p‖ ^ l / (1 - ‖p‖) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := n74_n_term_le hρ (k := 2 * l) (by omega) one_pos hN1 hD2
    rw [n74_n_αT]
    simp only [one_pow, one_mul, norm_div, norm_mul, norm_pow]
    refine this.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hq
  · have := n74_n_term_le hρ (k := 3 * l + 1) (by omega) hp1 hN3 hD3
    rw [n74_n_βT]
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine this.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hq'
  · have := n74_n_term_le hρ (k := 3 * l + 1) (by omega) hp1 hN2 hD3
    rw [n74_n_βT]
    simp only [norm_div, norm_mul, norm_pow, one_pow, one_mul]
    refine this.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hq'

end MockTheta.N74
