module

public import MockTheta.N73AMatrix
public import MockTheta.N19P306
public import MockTheta.N21Thm17
import Mathlib.Tactic

/-!
# Theorem 28 (ii) of v36: the law of `φ₀`, `φ₁` into itself, with Mordell integrals

Notation of v36: for `Im τ > 0`, `r = e^{πiτ}`,
`Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ` (`n73a_Phi`), `𝒮 = N26.n26_p4_S`,
`D`, `D₁` (`n73a_D`, `n73a_D1`), `t = 2πi/(τ − 1)` (`n73a_t`),
`𝐋(α) = (L(2/5, α), L(1/5, α))ᵀ` with the Mordell integral `L = N16.n16_L` of v24
(`n73a_L`), and

  `N(τ) = (√15·t/π)·𝒮·D₁·𝒮·[e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt)]` (`n73a_N2`).

* `n73a_thm28_ii`: **Theorem 28 (ii)**, `Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ)`.

The proof is that of the text: the law of `ψ₁`, `ψ₀` (Lemma P306 (a) of v233 in vector form,
`N19.n19_p306`, which is lines 2 and 4 of Theorem 16 with the Mordell integrals of Theorem 17)
at the two moduli `x = 1/(1 − τ)` and `x − 1 = τ/(1 − τ)`, where `Φ̂(x) = D₁·Φ̃(τ)`,
`Φ̂(x − 1) = D₁⁻¹·Φ̃(−1/τ)` and `Ψ̂(x − 1) = D·Ψ̂(x)`; elimination of `Ψ̂` and the matrix
identity `D₁𝒮D𝒮D₁ = e^{−πi/4}𝒮` (`n73a_matrix`).
-/

@[expose] public section

open Complex Matrix QSeries.Modular QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N6 MockTheta.N15 MockTheta.N16
  MockTheta.N19 MockTheta.N21 MockTheta.Z9

/-- `Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ`, `r = e^{πiτ}` (v36). -/
def n73a_Phi (τ : ℂ) : Fin 2 → ℂ :=
  ![qOf (-τ / 240) * n6_c101_phi0 (qOf (τ / 2)), qOf (-49 * τ / 240) * n6_c101_phi1 (qOf (τ / 2))]

/-- `t = 2πi/(τ − 1)` (v36 §2). -/
def n73a_t (τ : ℂ) : ℂ := 2 * π * I / (τ - 1)

/-- `𝐋(α) = (L(2/5, α), L(1/5, α))ᵀ` (v36 §2). -/
def n73a_L (α : ℂ) : Fin 2 → ℂ := ![n16_L (2 / 5) α, n16_L (1 / 5) α]

/-- The form (ii) of `N` (v36 §0, item 2):
`N(τ) = (√15·t/π)·𝒮D₁𝒮·[e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt)]`. -/
def n73a_N2 (τ : ℂ) : Fin 2 → ℂ :=
  (((√15 : ℝ) : ℂ) * n73a_t τ / π) • ((n26_p4_S * n73a_D1 * n26_p4_S) *ᵥ
    (cexp (π * I / 4) • (n73a_D *ᵥ n73a_L (10 * n73a_t τ)) -
      (I * (-I * τ) ^ (1 / 2 : ℂ)) • n73a_L (10 * τ * n73a_t τ)))

/-! ## The objects at the two moduli -/

theorem n73a_qOf_half : qOf (1 / 2) = -1 := by
  rw [qOf, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]

theorem n73a_qOf_neg_half : qOf (-(1 / 2)) = -1 := by
  rw [qOf, show 2 * (π : ℂ) * I * (-(1 / 2)) = -(π * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; norm_num

/-- `Φ̂(y − 1) = D₁·Φ̃(y)` for the vector `Φ̂ = N16.n16_Phi` of v233. -/
theorem n73a_Phi_sub_one (y : ℂ) : n16_Phi (y - 1) = n73a_D1 *ᵥ n73a_Phi y := by
  have h1 : -qOf ((y - 1) / 2) = qOf (y / 2) := by
    rw [show (y - 1) / 2 = y / 2 + -(1 / 2) by ring, qOf_add, n73a_qOf_neg_half]; ring
  have h2 : qOf (-(y - 1) / 240) = cexp (π * I / 120) * qOf (-y / 240) := by
    rw [show -(y - 1) / 240 = 1 / 240 + -y / 240 by ring, qOf_add, qOf]; congr 2; ring
  have h3 : qOf (-49 * (y - 1) / 240) = cexp (49 * π * I / 120) * qOf (-49 * y / 240) := by
    rw [show -49 * (y - 1) / 240 = 49 / 240 + -49 * y / 240 by ring, qOf_add, qOf]; congr 2; ring
  ext i
  fin_cases i
  · simp only [n16_Phi, n73a_Phi, n73a_D1, Matrix.mulVec_diagonal, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [h1, h2]; ring
  · simp only [n16_Phi, n73a_Phi, n73a_D1, Matrix.mulVec_diagonal, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h1, h3]; ring

/-- `Φ̂(y + 1) = D₁⁻¹·Φ̃(y)`. -/
theorem n73a_Phi_add_one (y : ℂ) : n16_Phi (y + 1) = n60a_D1inv *ᵥ n73a_Phi y := by
  have h1 : -qOf ((y + 1) / 2) = qOf (y / 2) := by
    rw [show (y + 1) / 2 = y / 2 + 1 / 2 by ring, qOf_add, n73a_qOf_half]; ring
  have h2 : qOf (-(y + 1) / 240) = cexp (-(π * I / 120)) * qOf (-y / 240) := by
    rw [show -(y + 1) / 240 = -1 / 240 + -y / 240 by ring, qOf_add, qOf]; congr 2; ring
  have h3 : qOf (-49 * (y + 1) / 240) = cexp (-(49 * π * I / 120)) * qOf (-49 * y / 240) := by
    rw [show -49 * (y + 1) / 240 = -49 / 240 + -49 * y / 240 by ring, qOf_add, qOf]
    congr 2; ring
  ext i
  fin_cases i
  · simp only [n16_Phi, n73a_Phi, n60a_D1inv, Matrix.mulVec_diagonal, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [h1, h2]; ring
  · simp only [n16_Phi, n73a_Phi, n60a_D1inv, Matrix.mulVec_diagonal, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h1, h3]; ring

/-- `Ψ̂(x − 1) = D·Ψ̂(x)` for the vector `Ψ̂ = N15.n15_Psi`. -/
theorem n73a_Psi_sub_one (x : ℂ) : n15_Psi (x - 1) = n73a_D *ᵥ n15_Psi x := by
  have h0 : qOf (x - 1) = qOf x := by
    rw [show x = (x - 1) + 1 by ring, qOf_add_one]; ring_nf
  have h1 : qOf (11 * (x - 1) / 60) = cexp (-(2 * π * I * 11 / 60)) * qOf (11 * x / 60) := by
    rw [show 11 * (x - 1) / 60 = -11 / 60 + 11 * x / 60 by ring, qOf_add, qOf]; congr 2; ring
  have h2 : qOf (-(x - 1) / 60) = cexp (2 * π * I / 60) * qOf (-x / 60) := by
    rw [show -(x - 1) / 60 = 1 / 60 + -x / 60 by ring, qOf_add, qOf]; congr 2; ring
  ext i
  fin_cases i
  · simp only [n15_Psi, n73a_D, Matrix.mulVec_diagonal, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [h0, h1]; ring
  · simp only [n15_Psi, n73a_D, Matrix.mulVec_diagonal, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h2]; ring

theorem n73a_rrS : (rrS : Matrix (Fin 2) (Fin 2) ℂ) = n26_p4_S := by
  have e1 : Real.cos (π / 10) = Real.sin (2 * π / 5) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have e2 : Real.cos (3 * π / 10) = Real.sin (π / 5) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  change rrSMat = n26_p4_S
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rrSMat, n26_p4_S, rrCosA, rrCosB, e1, e2]

theorem n73a_S_mul_S : n26_p4_S * n26_p4_S = 1 := by
  ext i j
  have := congrFun (n65b_S_mulVec_S (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, Pi.single_apply] at this
  simpa [Matrix.one_apply, eq_comm] using this

theorem n73a_D1_mul_inv : n73a_D1 * n60a_D1inv = 1 := by
  rw [n73a_D1, n60a_D1inv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_add]

/-! ## Roots -/

theorem n73a_sqrt_mul {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hab : 0 < (a * b).im) :
    z9_b (a * b) = z9_b a * z9_b b := by
  refine sqrt_eq_of_sq_of_im_pos ?_ hab ?_
  · rw [mul_pow, z9_b_sq ha, z9_b_sq hb]
  · have h1 := re_sqrt_pos (show a ∈ slitPlane from Or.inr ha.ne')
    have h2 := re_sqrt_pos (show b ∈ slitPlane from Or.inr hb.ne')
    have h3 := im_sqrt_pos ha
    have h4 := im_sqrt_pos hb
    rw [z9_b, z9_b, mul_im]
    nlinarith

/-- `(π/t)^{1/2}·√2·e^{−πi/4}·b = 1`, `t = −2πix`, `b = √x`. -/
theorem n73a_root_pi_t {x : ℂ} (hx : 0 < x.im) :
    (π / n16_t x) ^ (1 / 2 : ℂ) * ((√2 : ℝ) * (cexp (-(π * I / 4)) * z9_b x)) = 1 := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hE : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  set s : ℂ := ((√2 : ℝ) * (cexp (-(π * I / 4)) * z9_b x))⁻¹ with hs
  have hsq : s ^ 2 = π / n16_t x := by
    have hb2 := z9_b_sq hx
    have hE2 := exp_neg_pi_quarter_sq
    have hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hs, inv_pow, mul_pow, mul_pow, hr2, hE2, hb2, n16_t]
    field_simp
  have hre : 0 < s.re := by
    have h1 := re_sqrt_pos (show x ∈ slitPlane from Or.inr hx.ne')
    have h3 := im_sqrt_pos hx
    have hval : cexp (-(π * I / 4)) = ((√2 / 2 : ℝ) : ℂ) - ((√2 / 2 : ℝ) : ℂ) * I := by
      rw [show -((π : ℂ) * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hpos : 0 < (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x)).re := by
      rw [hval, z9_b]
      simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
      have h2p : (0 : ℝ) < √2 := by positivity
      ring_nf
      positivity
    rw [hs, inv_re]
    exact div_pos hpos (Complex.normSq_pos.2 (mul_ne_zero h2 (mul_ne_zero hE hb)))
  have := sqrt_eq_of_sq_of_re_pos hsq hre
  rw [cpow_half_eq, this, hs, inv_mul_cancel₀]
  exact mul_ne_zero h2 (mul_ne_zero hE hb)

/-! ## The theorem -/

theorem n73a_M_eq (x : ℂ) :
    n16_M x = (60 * n16_t x / π) ^ (1 / 2 : ℂ) • n73a_L (10 * n16_t x) := by
  ext i; fin_cases i <;> simp [n16_M, n73a_L]

/-- **Theorem 28 (ii)** of v36: for `Im τ > 0`,
`Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ)` with
`N(τ) = (√15·t/π)·𝒮D₁𝒮·[e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt)]`, `t = 2πi/(τ − 1)`.

Scope: `Φ̃ = n73a_Phi`, `𝒮 = N26.n26_p4_S`, `D`, `D₁` as in v36 (`n73a_D`, `n73a_D1`), `𝐋` from
the Mordell integral `N16.n16_L` (`n73a_L`), principal roots; the statement is the text's. The
input "Theorems 16 and 17 of v24" is used in the form proved in Lean without hypotheses (the
laws of `ψ₁`, `ψ₀` with the Mordell integrals, `N19.n19_p306`).

[formalises: v36 Theorem 28 (ii)] -/
theorem n73a_thm28_ii {τ : ℂ} (hτ : 0 < τ.im) :
    n73a_Phi τ = (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) + n73a_N2 τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hτ1 : 1 - τ ≠ 0 := fun h ↦ by
    have : (1 - τ).im = 0 := by rw [h, zero_im]
    simp at this; linarith
  set x : ℂ := 1 / (1 - τ) with hxdef
  have hns : 0 < Complex.normSq (1 - τ) := Complex.normSq_pos.2 hτ1
  have hx : 0 < x.im := by
    rw [hxdef, one_div, inv_im]; simp only [sub_im, one_im, zero_sub, neg_neg]
    exact div_pos hτ hns
  have hxm : x - 1 = τ * x := by rw [hxdef]; field_simp; ring
  have hx1 : 0 < (x - 1).im := by
    rw [show x - 1 = τ / (1 - τ) by rw [hxdef]; field_simp; ring, div_im]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg]
    rw [show τ.im * (1 - τ.re) / normSq (1 - τ) - -(τ.re * τ.im) / normSq (1 - τ) =
      τ.im / normSq (1 - τ) by ring]
    exact div_pos hτ hns
  have hix : -1 / x = τ - 1 := by rw [hxdef]; field_simp; ring
  have hix1 : -1 / (x - 1) = -1 / τ + 1 := by rw [hxm, hxdef]; field_simp; ring
  have ht : n16_t x = n73a_t τ := by
    rw [n16_t, n73a_t, hxdef]
    have : τ - 1 ≠ 0 := fun h ↦ hτ1 (by linear_combination -h)
    field_simp; ring
  have ht1 : n16_t (x - 1) = τ * n73a_t τ := by rw [hxm, ← ht, n16_t, n16_t]; ring
  -- the two laws
  have L1 := (n19_p306).1 x hx
  have L2 := (n19_p306).1 (x - 1) hx1
  rw [n73a_rrS, hix, n73a_Phi_sub_one, n73a_M_eq] at L1
  rw [n73a_rrS, hix1, n73a_Phi_add_one, n73a_Psi_sub_one, n73a_M_eq] at L2
  set A := (π / n16_t x) ^ (1 / 2 : ℂ) with hA
  set A' := (π / n16_t (x - 1)) ^ (1 / 2 : ℂ) with hA'
  set m := (60 * n16_t x / π) ^ (1 / 2 : ℂ) with hm
  set m' := (60 * n16_t (x - 1) / π) ^ (1 / 2 : ℂ) with hm'
  set S := n26_p4_S
  set V := S * n73a_D1 * S with hV
  set Φ := n73a_Phi τ
  set Φ' := n73a_Phi (-1 / τ)
  set L := n73a_L (10 * n16_t x) with hL
  set L' := n73a_L (10 * n16_t (x - 1)) with hL'
  have hLt : n73a_L (10 * n73a_t τ) = L := by rw [hL, ht]
  have hLt' : n73a_L (10 * τ * n73a_t τ) = L' := by rw [hL', ht1, mul_assoc]
  set Ψ := n15_Psi x
  have hSS : S * S = 1 := n73a_S_mul_S
  have hVS : V * S * n60a_D1inv = S := by
    calc V * S * n60a_D1inv = S * n73a_D1 * (S * S) * n60a_D1inv := by
          simp only [hV, Matrix.mul_assoc]
      _ = S * (n73a_D1 * n60a_D1inv) := by rw [hSS, Matrix.mul_one, Matrix.mul_assoc]
      _ = S := by rw [n73a_D1_mul_inv, Matrix.mul_one]
  have hVD : V * n73a_D * S * n73a_D1 = cexp (-(π * I / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← n73a_S_D1_S_D_S_D1, hV]
  -- the key relation
  have key : A' • (S *ᵥ Φ') = (A * cexp (-(π * I / 4))) • Φ +
      V *ᵥ ((1 / 2 : ℂ) • (m' • L') - n73a_D *ᵥ ((1 / 2 : ℂ) • (m • L))) := by
    have e2 : n73a_D *ᵥ Ψ + (1 / 2 : ℂ) • (m' • L') = A' • (S *ᵥ (n60a_D1inv *ᵥ Φ')) := by
      rw [L2]; abel
    have e3 := congrArg (V *ᵥ ·) e2
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVS] at e3
    rw [← e3, L1, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hVD, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    abel
  -- roots
  have rA := n73a_root_pi_t hx
  have rA' := n73a_root_pi_t hx1
  have rm := n21_root60 hx
  have rm' := n21_root60 hx1
  rw [← hA] at rA; rw [← hA'] at rA'; rw [← hm] at rm; rw [← hm'] at rm'
  have hbm : z9_b (x - 1) = z9_b τ * z9_b x := by
    rw [hxm]; exact n73a_sqrt_mul hτ hx (by rw [← hxm]; exact hx1)
  have rR : (-I * τ) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * z9_b τ := n21_root hτ
  have rc : (-I * τ) ^ (-(1 / 2 : ℂ)) = (cexp (-(π * I / 4)) * z9_b τ)⁻¹ := by
    rw [Complex.cpow_neg, rR]
  unfold n73a_N2
  rw [rR, rc, hLt, hLt']
  have hb := z9_b_ne_zero hx
  have hbτ := z9_b_ne_zero hτ
  have hbx2 := z9_b_sq hx
  have hE : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  have hEE : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE2 := exp_pi_quarter_sq
  have hr2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have h120 : ((√2 : ℝ) : ℂ) * ((√120 : ℝ) : ℂ) = 4 * ((√15 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * 120 = 4 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    push_cast; ring
  have htx : n73a_t τ = -(2 * π * I * x) := by rw [← ht, n16_t]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- scalar identities
  have hAE : A * cexp (-(π * I / 4)) ≠ 0 := by
    intro h0
    have : A = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hE
    rw [this, zero_mul] at rA; exact zero_ne_one rA
  have s1 : A * cexp (-(π * I / 4)) * (cexp (-(π * I / 4)) * z9_b τ)⁻¹ = A' := by
    have : A' = (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * (z9_b τ * z9_b x)))⁻¹ := by
      rw [← hbm]; exact eq_inv_of_mul_eq_one_left rA'
    rw [this]
    have hA0 : A = (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x))⁻¹ :=
      eq_inv_of_mul_eq_one_left rA
    rw [hA0]
    field_simp
  have hEm2 := exp_neg_pi_quarter_sq
  have hEE' : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := hEE
  have htp : ((√15 : ℝ) : ℂ) * n73a_t τ / π = ((√15 : ℝ) : ℂ) * -(2 * I * z9_b x ^ 2) := by
    rw [htx, hbx2]; field_simp
  have s2' : cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) * cexp (π * I / 4) =
      1 / 2 * m * (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x)) := by
    rw [htp, rm]
    linear_combination (-2 * I * ((√15 : ℝ) : ℂ) * z9_b x ^ 2) * hEE' -
      (1 / 2 * z9_b x ^ 2 * cexp (-(π * I / 4)) ^ 2) * h120 -
      (2 * ((√15 : ℝ) : ℂ) * z9_b x ^ 2) * hEm2
  have s2 : A * cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) * cexp (π * I / 4) =
      1 / 2 * m := by
    calc _ = A * (cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) *
          cexp (π * I / 4)) := by ring
      _ = 1 / 2 * m * (A * (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x))) := by
          rw [s2']; ring
      _ = 1 / 2 * m := by rw [rA, mul_one]
  have s3' : cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) *
      (I * (cexp (-(π * I / 4)) * z9_b τ)) =
      1 / 2 * m' * (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x)) := by
    rw [htp, rm', hbm]
    linear_combination (-1 / 2 * cexp (-(π * I / 4)) ^ 2 * z9_b x ^ 2 * z9_b τ) * h120 +
      (-2 * ((√15 : ℝ) : ℂ) * z9_b x ^ 2 * z9_b τ * cexp (-(π * I / 4)) ^ 2) * I_sq
  have s3 : A * cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) *
      (I * (cexp (-(π * I / 4)) * z9_b τ)) = 1 / 2 * m' := by
    calc _ = A * (cexp (-(π * I / 4)) * (((√15 : ℝ) : ℂ) * n73a_t τ / π) *
          (I * (cexp (-(π * I / 4)) * z9_b τ))) := by ring
      _ = 1 / 2 * m' * (A * (((√2 : ℝ) : ℂ) * (cexp (-(π * I / 4)) * z9_b x))) := by
          rw [s3']; ring
      _ = 1 / 2 * m' := by rw [rA, mul_one]
  apply smul_right_injective _ hAE
  simp only
  rw [smul_add, smul_smul, s1, key, smul_smul]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul]
  linear_combination (norm := module) (-s2) • (V *ᵥ (n73a_D *ᵥ L)) + s3 • (V *ᵥ L')


end MockTheta.N73

end
