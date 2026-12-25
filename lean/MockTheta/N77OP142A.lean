module

public import MockTheta.N77OP306V
public import MockTheta.N58CLemmaC
import Mathlib.Tactic

/-!
# v275 Corollary 142: preliminaries at `y = −q` (`c₀ = 0`)

* `n77_oo_fA_eq`, `n77_oo_cM_eq`: the v33/v37 matrices `𝐀(z)`, `𝐌_n(z, q)` are `𝐀_y`, `𝐌_{n,0}`
  at `c₀ = 0`;
* `n77_oo_wGd_zero`: at `c₀ = 0` and `Im x ≠ 0` every point of every word is generic
  (`n77_oo_wGd`), by a parity argument;
* `n77_oo_MP_comb`: the `ℤ²`-cocycle law for `𝐌` in the form used for the covariance.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

lemma n77_oo_yv_zero (x : ℂ) : n34_l_yv x 0 = -z9_Q x := by simp [n34_l_yv]

lemma n77_oo_normQ_ne {x : ℂ} (hx : x.im ≠ 0) : ‖z9_Q x‖ ≠ 1 := by
  have e : (2 * π * I * x).re = -(2 * π * x.im) := by simp
  rw [z9_Q, Complex.norm_exp, e]
  intro h
  rw [Real.exp_eq_one_iff, neg_eq_zero] at h
  exact hx ((mul_eq_zero.1 h).resolve_left (by positivity))

/-- At `c₀ = 0` and `Im x ≠ 0`: `y·qᵏ ≠ 1` for all `k ∈ ℤ`. -/
lemma n77_oo_goodP_zero {x : ℂ} (hx : x.im ≠ 0) : n77_oo_goodP x 0 := by
  intro k h
  rw [n77_oo_yv_zero] at h
  have hQ : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have e : z9_Q x ^ (k + 1) = -1 := by
    rw [zpow_add_one₀ hQ]; linear_combination -h
  have hn := congrArg norm e
  rw [norm_zpow, norm_neg, norm_one] at hn
  have hk : k + 1 = 0 := (zpow_eq_one_iff_right₀ (norm_nonneg _) (n77_oo_normQ_ne hx)).1 hn
  rw [hk, zpow_zero] at e
  norm_num at e

lemma n77_oo_fA_eq (x a : ℂ) :
    n54_f_A (z9_Q x) (cexp (2 * π * I * a)) = n77_oo_AP x a 0 := by
  have hQ : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have hz : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  simp only [n77_oo_AP, n77_oo_A, n54_f_A, n77_oo_yv_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **`𝐌_n(z, q) = 𝐌_{n,0}(x, a, 0)`** for `Im x ≠ 0`. -/
lemma n77_oo_cM_eq {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) (n : ℤ) :
    n58_c_M (z9_Q x) (cexp (2 * π * I * a)) n = n77_oo_MP n 0 x a 0 := by
  have hQ : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have hz : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hg := n77_oo_goodP_zero hx
  have step : ∀ n : ℤ, n77_oo_MP (n + 1) 0 x a 0 =
      n77_oo_MP n 0 x a 0 * n54_f_A (z9_Q x) (cexp (2 * π * I * a) * z9_Q x ^ n) := by
    intro n
    have h := n77_oo_MP_add (a := a) hg n 0 1 0
    simp only [add_zero, Int.cast_zero, zero_mul] at h
    rw [h, n77_oo_MP_one_zero, ← n77_oo_fA_eq]
    congr 2
    rw [z9_Q, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; ring
  have hA : ∀ n : ℤ, IsUnit (n54_f_A (z9_Q x) (cexp (2 * π * I * a) * z9_Q x ^ n)).det :=
    fun n ↦ n58_c_A_unit hQ (mul_ne_zero hz (zpow_ne_zero _ hQ))
  induction n using Int.induction_on with
  | zero => rw [n58_c_M_zero, n77_oo_MP_zero]
  | succ n ih => rw [n58_c_M_succ hQ hz, ih, ← step]
  | pred n ih =>
    have h1 := n58_c_M_succ hQ hz (-(n : ℤ) - 1)
    have h2 := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h1 h2
    rw [ih, h2] at h1
    have := congrArg (· * (n54_f_A (z9_Q x) (cexp (2 * π * I * a) * z9_Q x ^ (-(n : ℤ) - 1)))⁻¹)
      h1
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ (hA _)] at this
    exact this.symm

/-- **At `c₀ = 0` every point of a word is generic**: for `Im x ≠ 0`,
`c₀(ŵ·P) + jx(ŵ·P) ∉ ½ + ℤ` (parity of the entries of `g`). -/
lemma n77_oo_Gd_word0 (v : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    n77_oo_Gd (n77_oo_wact v (x, a, 0)).1 (n77_oo_wact v (x, a, 0)).2.2 := by
  obtain ⟨U, V, hU, hV, hf⟩ := n77_oo_wact_form v
  have hX := n77_oo_wact_im v (p := (x, a, 0)) hx
  have hdet := n77_oo_wmat_det v
  rw [Matrix.det_fin_two] at hdet
  have hd := n77_oo_den_ne hdet hx
  rw [hf x a 0 hx] at hX ⊢
  simp only [n77_oo_form] at hX ⊢
  generalize n77_oo_wmat v 0 0 = A at *
  generalize n77_oo_wmat v 0 1 = B at *
  generalize n77_oo_wmat v 1 0 = C at *
  generalize n77_oo_wmat v 1 1 = D at *
  have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  intro j l h
  have hxd : x / (C * x + D) = D * ((A * x + B) / (C * x + D)) - B := by
    have hd' := hd
    generalize hdd : (C : ℂ) * x + D = d at hd' ⊢
    field_simp
    linear_combination (-x) * hdet' - (B : ℂ) * hdd
  generalize hY : (A * x + B) / (C * x + D) = Y at hX hxd h
  have h' : ((U : ℂ) - B) / 2 - l - 1 / 2 + (((D : ℂ) + V - 1) / 2 + j) * Y = 0 := by
    rw [show (0 + x / 2) / (C * x + D) = x / (C * x + D) / 2 by ring, hxd] at h
    linear_combination h
  have him := congrArg Complex.im h'
  simp only [add_im, sub_im, div_ofNat_im, intCast_im, mul_im, one_im, zero_im, div_ofNat_re,
    add_re, sub_re, intCast_re, one_re, zero_div, sub_zero, zero_sub, im_ofNat] at him
  simp at him
  have hk : ((D : ℝ) + V - 1) / 2 + j = 0 := by
    rcases him with h1 | h1
    · linarith
    · exact absurd h1 hX
  have hk' : D + V - 1 + 2 * j = 0 := by
    have : ((D + V - 1 + 2 * j : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast this
  have hkc : ((D : ℂ) + V - 1) / 2 + j = 0 := by
    have : ((D + V - 1 + 2 * j : ℤ) : ℂ) = 0 := by rw [hk']; simp
    push_cast at this; linear_combination this / 2
  rw [hkc, zero_mul, add_zero] at h'
  have hl : U - B - 2 * l - 1 = 0 := by
    have : ((U - B - 2 * l - 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination 2 * h'
    exact_mod_cast this
  obtain ⟨u, hu⟩ := hU
  obtain ⟨w, hw⟩ := hV
  have key : ∀ A B C D : ZMod 2, A * D - B * C = 1 → D + C * D - 1 = 0 → A * B - B - 1 = 0 →
      False := by decide
  have e1 := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hdet
  have e2 := congrArg (fun n : ℤ ↦ (n : ZMod 2))
    (show D + C * D - 1 = 2 * (-w - j) by linear_combination hk' - hw)
  have e3 := congrArg (fun n : ℤ ↦ (n : ZMod 2))
    (show A * B - B - 1 = 2 * (l - u) by linear_combination hl - hu)
  push_cast at e1 e2 e3
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at e2 e3
  exact key _ _ _ _ e1 e2 e3

/-- At `c₀ = 0` and `Im x ≠ 0` every word is generic (`n77_oo_wgood`). -/
lemma n77_oo_wgood_zero (w : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    n77_oo_wgood w (x, a, 0) :=
  n77_oo_wgood_of_wGd hx (n77_oo_wGd_of_take fun k _ ↦ n77_oo_Gd_word0 (w.take k) hx a)

/-- The `ℤ²`-cocycle law with a lattice shift of the second point. -/
lemma n77_oo_MP_comb {R : ℂ × ℂ × ℂ} (hR : n77_oo_goodP R.1 R.2.2) (n₁ s₁ n₂ s₂ m r : ℤ) :
    n77_oo_MP n₁ s₁ R.1 R.2.1 R.2.2 * n77_oo_MP n₂ s₂ (n77_oo_lam m n₁ r s₁ R).1
      (n77_oo_lam m n₁ r s₁ R).2.1 (n77_oo_lam m n₁ r s₁ R).2.2 =
      n77_oo_MP (n₁ + n₂) (s₁ + s₂) R.1 R.2.1 R.2.2 := by
  obtain ⟨x, a, c⟩ := R
  rw [n77_oo_MP_add hR]
  congr 1
  have := n77_oo_MP_int n₂ s₂ x (a + n₁ * x) (c + s₁ * x) m r
  simp only [n77_oo_lam]
  rw [← this]; congr 1 <;> ring

end MockTheta.N77
