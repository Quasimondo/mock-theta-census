module

public import MockTheta.LemmaP243
public import MockTheta.Corollary76
public import MockTheta.LemmaP241bFinal
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic

/-!
# v230 Lemma P298: the saddle series

The rational functions of the lemma are `ϱ_j(y) = [τ^j] e^{−τ/8}·Σ_i c_i(y)τ^i`, with `c_i = cR`
the recipe (R) of v190 (the rational functions of Lemma P251 of v213). With this choice (b) holds
for every `y` by construction, and (c) is Corollary 76 of v213 at `y₀ = φ`. In the setting of v210
(`y* = φ`) the identity `T_j = ϱ_j(φ)` of (a) is Lemma P243 (a) of v210 with `a_j = c_j(φ)`
(`aP_eq_cR`) and the value `𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}` of Lemma P242 (a).
-/

@[expose] public section

open Complex Real PowerSeries Metric

noncomputable section

namespace MockTheta.N76

open MockTheta.V190 MockTheta.V210 MockTheta.V213

/-- `e^{aτ}` as a formal power series. -/
def n76_eS (a : ℂ) : ℂ⟦X⟧ := rescale a (exp ℂ)

lemma n76_eS_mul (a b : ℂ) : n76_eS a * n76_eS b = n76_eS (a + b) :=
  exp_mul_exp_eq_exp_add a b

lemma n76_eS_zero : n76_eS 0 = 1 := by
  ext n; rcases n with _ | n <;> simp [n76_eS]

lemma n76_coeff_eS (a : ℂ) (n : ℕ) : coeff n (n76_eS a) = a ^ n / n.factorial := by
  simp [n76_eS, coeff_exp, div_eq_mul_inv, mul_comm]

lemma n76_rescale_eS (c a : ℂ) : rescale c (n76_eS a) = n76_eS (c * a) := by
  ext n; simp [n76_eS, coeff_rescale, mul_pow, mul_assoc]

/-- The series `Σ_j c_j(y)τ^j` of the recipe (R). -/
def n76_cSer (y : ℂ) : ℂ⟦X⟧ := PowerSeries.mk (cR y)

/-- `Σ_j ϱ_j(y)τ^j = e^{−τ/8}·Σ_j c_j(y)τ^j`. -/
def n76_rhoSer (y : ℂ) : ℂ⟦X⟧ := n76_eS (-1 / 8) * n76_cSer y

/-- The rational function `ϱ_j`. -/
def n76_rho (y : ℂ) (j : ℕ) : ℂ := coeff j (n76_rhoSer y)

lemma n76_rho_eq (y : ℂ) (j : ℕ) :
    n76_rho y j = ∑ k ∈ Finset.range (j + 1), (-1 / 8 : ℂ) ^ k / k.factorial * cR y (j - k) := by
  rw [n76_rho, n76_rhoSer, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (n76_eS (-1 / 8)) * coeff b (n76_cSer y))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [n76_coeff_eS, n76_cSer, coeff_mk]

lemma n76_rho_zero (y : ℂ) : n76_rho y 0 = 1 := by
  rw [n76_rho_eq]; simp [cR_zero]

/-- `e^{τ/8}·Σ_j ϱ_j(y)τ^j = Σ_j c_j(y)τ^j` for every `y`. -/
lemma n76_eS_rhoSer (y : ℂ) : n76_eS (1 / 8) * n76_rhoSer y = n76_cSer y := by
  rw [n76_rhoSer, ← mul_assoc, n76_eS_mul, show (1 / 8 : ℂ) + -1 / 8 = 0 by ring, n76_eS_zero,
    one_mul]

/-- `−φ/(1 + φ) = −1/φ`. -/
lemma n76_conj_phi : -(goldenRatio : ℂ) / (1 + goldenRatio) = -1 / goldenRatio := by
  have hφ : (goldenRatio : ℂ) ≠ 0 := ofReal_ne_zero.2 goldenRatio_pos.ne'
  have h1 : (1 + goldenRatio : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + goldenRatio := by linarith [goldenRatio_pos]
    exact_mod_cast this.ne'
  have hsq : (goldenRatio : ℂ) ^ 2 = goldenRatio + 1 := by exact_mod_cast goldenRatio_sq
  field_simp
  linear_combination -hsq

lemma n76_phi_ne : (goldenRatio : ℂ) ≠ 0 ∧ (goldenRatio : ℂ) ≠ -1 ∧ (goldenRatio : ℂ) ≠ -2 := by
  have hφ := goldenRatio_pos
  refine ⟨ofReal_ne_zero.2 hφ.ne', fun h ↦ ?_, fun h ↦ ?_⟩
  · have : ((goldenRatio : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by rw [h]; push_cast; ring
    linarith [ofReal_injective this]
  · have : ((goldenRatio : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by rw [h]; push_cast; ring
    linarith [ofReal_injective this]

/-- `Σ_j c_j(−1/φ)τ^j = Σ_j c_j(φ)(−τ)^j` (Corollary 76 of v213). -/
lemma n76_cSer_conj : n76_cSer (-1 / goldenRatio) = rescale (-1 : ℂ) (n76_cSer goldenRatio) := by
  obtain ⟨h0, h1, h2⟩ := n76_phi_ne
  ext j
  rw [n76_cSer, coeff_mk, coeff_rescale, n76_cSer, coeff_mk, ← n76_conj_phi,
    (corollary76 j).2 _ h0 h1 h2]

/-- **Lemma P298 (b)** of v230.

Scope: `ϱ_j = n76_rho · j` is defined as `[τ^j] e^{−τ/8}Σ_i c_i(y)τ^i` with `c_i = cR · i` the
recipe (R) (the `c_j(y₀)` of Lemma P251 of v213), so the identity holds as formal power series
for every complex `y`, in particular for `y = φ` and `y = −1/φ`; that this `ϱ_j` is the one of (a)
is proved in the setting of v210 (`n76_lemP298_a_v210`), and in general it is not formalised.

[formalises: v230 Lemma P298 (b)] -/
theorem n76_lemP298_b (y : ℂ) : n76_eS (1 / 8) * n76_rhoSer y = n76_cSer y ∧
    ∀ j, ∑ k ∈ Finset.range (j + 1), (1 / 8 : ℂ) ^ k / k.factorial * n76_rho y (j - k) =
      cR y j := by
  refine ⟨n76_eS_rhoSer y, fun j ↦ ?_⟩
  have h := congrArg (coeff j) (n76_eS_rhoSer y)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (n76_eS (1 / 8)) * coeff b (n76_rhoSer y))] at h
  rw [n76_cSer, coeff_mk] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [n76_coeff_eS, n76_rho]

/-- **Lemma P298 (c)** of v230: `Σ_j ϱ_j(−1/φ)τ^j = e^{−τ/4}·Σ_j ϱ_j(φ)(−τ)^j`.

Scope: as formal power series in `τ` over `ℂ`, with `ϱ_j` as in `n76_lemP298_b`; the proof is the
text's (Corollary 76 of v213 at `y₀ = φ`, formalised as `corollary76`).

[formalises: v230 Lemma P298 (c)] -/
theorem n76_lemP298_c : n76_rhoSer (-1 / goldenRatio) =
    n76_eS (-1 / 4) * rescale (-1 : ℂ) (n76_rhoSer goldenRatio) := by
  rw [n76_rhoSer, n76_cSer_conj, ← n76_eS_rhoSer goldenRatio, map_mul, n76_rescale_eS, ← mul_assoc,
    n76_eS_mul]
  congr 2
  ring

/-- `Σ_j ϱ_j(−1/φ)τ^j = e^{−τ/4}·Σ_j ϱ_j(φ)(−τ)^j`, coefficientwise. -/
lemma n76_rho_conj (j : ℕ) : n76_rho (-1 / goldenRatio) j =
    ∑ k ∈ Finset.range (j + 1), (-1 / 4 : ℂ) ^ k / k.factorial *
      ((-1) ^ (j - k) * n76_rho goldenRatio (j - k)) := by
  rw [n76_rho, n76_lemP298_c, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (n76_eS (-1 / 4)) * coeff b (rescale (-1 : ℂ) (n76_rhoSer goldenRatio)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [n76_coeff_eS, coeff_rescale, n76_rho]

/-! ### (a) in the setting of v210 -/

/-- `T_j = 𝔟_jΓ(j + ½)/(𝔟₀Γ(½))` for the function `𝔟 = bB u` of Lemma P242 of v210. -/
def n76_fT (u : ℂ → ℂ) (j : ℕ) : ℂ :=
  bj u j * Real.Gamma ((j : ℝ) + 1 / 2) / (bj u 0 * Real.Gamma (1 / 2))

lemma n76_bj_zero (u : ℂ → ℂ) : bj u 0 = bB u 0 := by simp [bj]

lemma n76_cB_eq {u : ℂ → ℂ} (hu : Hyp240 u) (i : ℕ) :
    cB u i = ((√(2 / √5) : ℝ) : ℂ) * n76_fT u i := by
  have h := (lemmaP242_a hu).2.2.2
  have hb0 : bB u 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at h
    exact (ofReal_ne_zero.2 (by positivity : (√(2 / √5) : ℝ) ≠ 0)) h.symm
  have hG : (Real.Gamma (1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.Gamma_pos_of_pos
    (by norm_num)).ne'
  have hpi : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = (((√(2 * π))⁻¹ : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  rw [cB, n76_fT, n76_bj_zero, ← h, hpi]
  push_cast
  field_simp

/-- `T_j = ϱ_j(φ)` for the function `𝔟 = bB u` of v210. -/
theorem n76_lemP298_a_v210 {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) (j : ℕ) :
    n76_fT u j = n76_rho goldenRatio j := by
  have hq : ((√(2 / √5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  -- `Σ_j a_jτ^j = e^{τ/8}·Σ_j T_jτ^j`
  have hser : n76_cSer goldenRatio = n76_eS (1 / 8) * PowerSeries.mk (n76_fT u) := by
    ext k
    have h := (lemmaP243_a hu hb).1 k
    rw [n76_cSer, coeff_mk, ← aP_eq_cR, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (n76_eS (1 / 8)) * coeff b (PowerSeries.mk (n76_fT u)))]
    apply mul_left_cancel₀ hq
    rw [h, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [n76_cB_eq hu, n76_coeff_eS, coeff_mk, show k + 1 - 1 - i = k - i by omega,
      show k - (k - i) = i by omega]
    ring
  have : PowerSeries.mk (n76_fT u) = n76_rhoSer goldenRatio := by
    rw [n76_rhoSer, hser, ← mul_assoc, n76_eS_mul, show (-1 / 8 : ℂ) + 1 / 8 = 0 by ring,
      n76_eS_zero, one_mul]
  rw [n76_rho, ← this, coeff_mk]

end MockTheta.N76
