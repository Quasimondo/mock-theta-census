module

public import MockTheta.N77AF7Gev
public import MockTheta.N77AF7Dual
import Mathlib.Tactic

/-!
# v290 Theorem 339 (2): uniform Gevrey-1 bounds for `K₊ = I₊ − iI₋`

`F_K = (I₊ − iI₋)/((2/√3)^{1/2}e^{iV/(2τ)})` (`n77_af7_FK`).

* `n77_af7_pieceA`: on `[0.2°, φ₂]`, `φ₂ < π`: `F_K = F₊ − iF₋e^{−iV/τ}` with `F₊` Gevrey
  (Lemma P414 (2), `n77_af6_GevIp_02`) and `|F₋e^{−iV/τ}| ≤ Me^{−V sin φ/|τ|}`.
* `n77_af7_pieceBC`: on `[−b, b]` with `V sin b < π² cos b`: by Lemma P412 (4)
  `K₊ = (e₂² + o₂²)J₁ + (e₂o₁ + o₂e₁)J₋₁`, `J₁/((2/√3)^{1/2}e^{iV/(2τ)}) = conj F₋(τ̄)` is Gevrey
  with the coefficients `β_j` (Theorem 338 (1)), `|e₂² + o₂² − 1| ≤ |p|`, `|e₂o₁ + o₂e₁| ≤ 3|p|`,
  and `|J₋₁(τ)| = |K₊(τ̄)| ≤ Ce^{V sin b/(2|τ|)}` by applying the same identity at `τ` and `τ̄`
  (a contraction, since `3|p| ≤ 3/4`); this replaces the series bound of `G(±i; q)` in the text.
-/

@[expose] public section

open Complex Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

/-- `F_K = (I₊ − iI₋)/((2/√3)^{1/2}e^{iV/(2τ)})`; `I₊ − iI₋ = K₊` for `Re τ > 0`. -/
def n77_af7_FK (τ : ℂ) : ℂ :=
  (n77_af2_Ip τ - I * n77_af2_Im τ) / (n77_af3_c * cexp (I * Vcl / (2 * τ)))

lemma n77_af7_FK_diff : DifferentiableOn ℂ n77_af7_FK n77_af2_CP := by
  intro τ h
  have h0 := n77_af3_ne_of_CP h
  refine ((n77_af2_Ip_diff τ h).sub ((n77_af2_Im_diff τ h).const_mul I)).div ?_
    (mul_ne_zero n77_af3_c_ne (Complex.exp_ne_zero _))
  exact ((differentiableAt_const _).mul ((((differentiableAt_const _).div
    ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero two_ne_zero h0))).cexp)
    ).differentiableWithinAt

lemma n77_af7_FK_eq (τ : ℂ) :
    n77_af3_Fp τ = n77_af7_FK τ + I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ) := by
  have hc := n77_af3_c_ne
  have e : cexp (-(I * Vcl) / τ) =
      cexp (-(I * Vcl) / (2 * τ)) / cexp (I * Vcl / (2 * τ)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [n77_af3_Fp, n77_af7_FK, n77_af3_Fm, e]
  field_simp
  ring

/-- `min(sin a, sin b) ≤ sin φ` on `[a, b] ⊆ [0, π]`. -/
lemma n77_af7_sin_ge {a b φ : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (h1 : a ≤ φ) (h2 : φ ≤ b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin φ := by
  have hpi := Real.pi_pos
  rcases le_total φ (π / 2) with h | h
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1)
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub φ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `|iF₋e^{−iV/τ}| ≤ Me^{−V min(sin a, sin b)/|τ|}` on `𝒮(a, b; 1/2)`, `0 < a ≤ b < π`. -/
lemma n77_af7_small {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∃ C k : ℝ, 0 < k ∧ ∀ τ ∈ n77_af2_CP, a ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b →
      ‖τ‖ ≤ 1 / 2 → ‖I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ)‖ ≤ C * Real.exp (-(k / ‖τ‖)) := by
  have hpi := Real.pi_pos
  have hV := V210.Vcl_ge
  obtain ⟨M, hM0, hM⟩ := n77_af7_Gev_bdd n77_af6_T338one
  set s := min (Real.sin a) (Real.sin b)
  have hs : 0 < s := lt_min (Real.sin_pos_of_pos_of_lt_pi ha (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) hb)
  refine ⟨M, Vcl * s, by positivity, fun τ hτ h1 h2 h3 ↦ ?_⟩
  have hρ : 0 < ‖τ‖ := (n77_af2_CP_facts hτ).2.2.1
  have hFm := hM τ hτ (by unfold n77_af3_deg; linarith) (by unfold n77_af3_deg; linarith) h3
  obtain ⟨-, -, hn, -⟩ := n77_af7_norms hτ
  have hsin := n77_af7_sin_ge ha.le hb.le h1 h2
  rw [norm_mul, norm_mul, norm_I, one_mul, hn]
  gcongr

/-- **Piece A**: Gevrey-1 bounds of `F_K` with the coefficients `β_j` on `𝒮(0.2°, φ₂; 1/2)`. -/
theorem n77_af7_pieceA {b : ℝ} (hb0 : n77_af3_deg 0.2 ≤ b) (hb : b < π) :
    n77_af3_Gev (n77_af3_deg 0.2) b n77_af7_FK V190.bP := by
  have hpi := Real.pi_pos
  have h0 : 0 < n77_af3_deg 0.2 := by unfold n77_af3_deg; positivity
  obtain ⟨C, k, hk, hC⟩ := n77_af7_small h0 hb0 hb
  have hG := n77_af7_Gev_sub n77_af6_GevIp_02 le_rfl
    (show b ≤ n77_af3_deg 235.5 by unfold n77_af3_deg; linarith)
  have h := n77_af7_Gev_add hG (G := fun τ ↦ -(I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ))) hk
    (C := C) fun τ hτ h1 h2 h3 ↦ by rw [norm_neg]; exact hC τ hτ h1 h2 h3
  have e : (fun τ ↦ n77_af3_Fp τ + -(I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ))) =
      n77_af7_FK := by
    funext τ; rw [n77_af7_FK_eq]; ring
  rwa [e] at h

/-- `τ̄` for `τ` in the cut plane with `|arg τ| < π/2`. -/
lemma n77_af7_conj_CP {τ : ℂ} (hτ : τ ∈ n77_af2_CP) (h0 : -(π / 2) < n77_af2_phi τ)
    (h1 : n77_af2_phi τ < π / 2) :
    conj τ ∈ n77_af2_CP ∧ n77_af2_phi (conj τ) = -n77_af2_phi τ ∧ ‖conj τ‖ = ‖τ‖ ∧
      0 < τ.re ∧ 0 < (conj τ).re := by
  obtain ⟨-, -, hρ, he⟩ := n77_af2_CP_facts hτ
  have hpi := Real.pi_pos
  obtain ⟨k1, k2, k3⟩ := n77_af5_polar (φ := -n77_af2_phi τ) hρ (by linarith) (by linarith)
  have hc : conj τ = (‖τ‖ : ℂ) * cexp (((-n77_af2_phi τ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [he]
    exact n77_af7_conj_polar
  rw [← hc] at k1 k2 k3
  have hre : 0 < τ.re := by
    rw [(n77_af7_norms hτ).1]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩)
  exact ⟨k1, k2, k3, hre, by simpa using hre⟩

lemma n77_af7_conj_exp (τ : ℂ) :
    conj (cexp (-(I * Vcl) / (2 * conj τ))) = cexp (I * Vcl / (2 * τ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]

/-- `J₁(τ) = conj F₋(τ̄)·(2/√3)^{1/2}e^{iV/(2τ)}` for `Re τ > 0`. -/
lemma n77_af7_J1_eq {τ : ℂ} (hre : 0 < τ.re) :
    n77_af1_J1 τ = conj (n77_af3_Fm (conj τ)) * (n77_af3_c * cexp (I * Vcl / (2 * τ))) := by
  have hre' : 0 < (conj τ).re := by simpa using hre
  rw [(n77_af1_P412_four hre).1, ← ((n77_af2_P412_three).2.2.2.2 (conj τ) hre').2.1]
  have e : n77_af2_Im (conj τ) =
      n77_af3_Fm (conj τ) * (n77_af3_c * cexp (-(I * Vcl) / (2 * conj τ))) := by
    rw [n77_af3_Fm]
    field_simp [n77_af3_c_ne, Complex.exp_ne_zero]
  rw [e, map_mul, map_mul, n77_af7_conj_exp]
  simp [n77_af3_c, Complex.conj_ofReal]

/-- `V sin b < π² cos b` with `0 ≤ b < π/2` forces `cos b ≥ 1/10`, hence `b ≤ 88°`. -/
lemma n77_af7_cos_ge {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < π / 2)
    (hc : Vcl * Real.sin b < π ^ 2 * Real.cos b) : 1 / 10 ≤ Real.cos b ∧ b ≤ n77_af3_deg 88 := by
  have hpi := Real.pi_pos
  have hV := V210.Vcl_ge
  have hp2 := Real.pi_lt_d2
  have hs0 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have hc0 : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb1⟩
  have hsc := Real.sin_sq_add_cos_sq b
  have h10 : 1 / 10 ≤ Real.cos b := by
    by_contra hn
    push Not at hn
    have h1 : Real.sin b < π ^ 2 / 10 := by nlinarith
    have h2 : π ^ 2 / 10 < 0.993 := by nlinarith
    nlinarith
  refine ⟨h10, ?_⟩
  by_contra hn
  push Not at hn
  have hd : n77_af3_deg 88 = π / 2 - n77_af3_deg 2 := by unfold n77_af3_deg; ring
  have h1 : Real.cos b ≤ Real.cos (n77_af3_deg 88) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by unfold n77_af3_deg; positivity) (by linarith) hn.le
  rw [hd, Real.cos_pi_div_two_sub] at h1
  have h2 := Real.sin_le (show 0 ≤ n77_af3_deg 2 by unfold n77_af3_deg; positivity)
  have h3 : n77_af3_deg 2 < 1 / 10 := by unfold n77_af3_deg; linarith
  linarith

/-- On `|arg τ| ≤ b`, `|τ| ≤ 1/2`, `cos b ≥ 1/10`: `|p| ≤ e^{−π² cos b/|τ|}` and `|p| ≤ 1/4`. -/
lemma n77_af7_p_le {b : ℝ} (hb : b ≤ π) (hcb : 1 / 10 ≤ Real.cos b) {τ : ℂ}
    (hτ : τ ∈ n77_af2_CP) (h1 : -b ≤ n77_af2_phi τ) (h2 : n77_af2_phi τ ≤ b) (h3 : ‖τ‖ ≤ 1 / 2) :
    ‖n76_p τ‖ ≤ Real.exp (-(π ^ 2 * Real.cos b / ‖τ‖)) ∧ ‖n76_p τ‖ ≤ 1 / 4 := by
  have hpi := Real.pi_gt_three
  have hρ : 0 < ‖τ‖ := (n77_af2_CP_facts hτ).2.2.1
  have hcos : Real.cos b ≤ Real.cos (n77_af2_phi τ) := by
    rw [← Real.cos_abs (n77_af2_phi τ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb (abs_le.2 ⟨h1, h2⟩)
  rw [(n77_af7_norms hτ).2.2.2]
  have e1 : Real.exp (-(π ^ 2 * Real.cos (n77_af2_phi τ) / ‖τ‖)) ≤
      Real.exp (-(π ^ 2 * Real.cos b / ‖τ‖)) := by
    gcongr
  refine ⟨e1, e1.trans ?_⟩
  have h4 : 9 / 5 ≤ π ^ 2 * Real.cos b / ‖τ‖ := by
    rw [le_div_iff₀ hρ]; nlinarith
  have h5 : (4 : ℝ) ≤ Real.exp (9 / 5) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 9 / 5) (by norm_num)
    norm_num at this ⊢; linarith
  calc Real.exp (-(π ^ 2 * Real.cos b / ‖τ‖)) ≤ Real.exp (-(9 / 5)) := by gcongr
    _ = (Real.exp (9 / 5))⁻¹ := Real.exp_neg _
    _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5

/-- One application of Lemma P412 (4): `|K₊(σ)| ≤ (5/4)M|c|e^{V sin b/(2|σ|)} + (3/4)|K₊(σ̄)|`. -/
lemma n77_af7_Kp_step {b M : ℝ} (hb1 : b < π / 2) (hcb : 1 / 10 ≤ Real.cos b)
    (hM : ∀ τ ∈ n77_af2_CP, -b ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b → ‖τ‖ ≤ 1 / 2 →
      ‖conj (n77_af3_Fm (conj τ))‖ ≤ M) (hM0 : 0 ≤ M) {σ : ℂ} (hσ : σ ∈ n77_af2_CP)
    (h1 : -b ≤ n77_af2_phi σ) (h2 : n77_af2_phi σ ≤ b) (h3 : ‖σ‖ ≤ 1 / 2) :
    ‖n76_Kp σ‖ ≤ 5 / 4 * (M * ‖n77_af3_c‖ * Real.exp (Vcl * Real.sin b / (2 * ‖σ‖))) +
      3 / 4 * ‖n76_Kp (conj σ)‖ := by
  have hpi := Real.pi_pos
  have hV := V210.Vcl_ge
  have hρ : 0 < ‖σ‖ := (n77_af2_CP_facts hσ).2.2.1
  obtain ⟨-, -, -, hre, -⟩ := n77_af7_conj_CP hσ (by linarith) (by linarith)
  obtain ⟨-, hP⟩ := n77_af7_p_le (by linarith) hcb hσ h1 h2 h3
  obtain ⟨d1, d2⟩ := n77_af7_dual hre hP
  obtain ⟨-, j2, k, -⟩ := n77_af1_P412_four hre
  rw [k, j2, n77_af7_J1_eq hre]
  have hX : ‖n77_af3_c * cexp (I * Vcl / (2 * σ))‖ ≤
      ‖n77_af3_c‖ * Real.exp (Vcl * Real.sin b / (2 * ‖σ‖)) := by
    rw [norm_mul, (n77_af7_norms hσ).2.1]
    gcongr
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb1.le h2
  have hA : ‖n76_e2 σ ^ 2 + n76_o2 σ ^ 2‖ ≤ 5 / 4 := by
    have := norm_le_norm_sub_add (n76_e2 σ ^ 2 + n76_o2 σ ^ 2) 1
    rw [norm_one] at this; linarith
  have hR := hM σ hσ h1 h2 h3
  set P := ‖n76_p σ‖
  calc ‖(n76_e2 σ ^ 2 + n76_o2 σ ^ 2) * (conj (n77_af3_Fm (conj σ)) *
        (n77_af3_c * cexp (I * Vcl / (2 * σ)))) +
        (n76_e2 σ * n76_o1 σ + n76_o2 σ * n76_e1 σ) * conj (n76_Kp (conj σ))‖
      ≤ ‖n76_e2 σ ^ 2 + n76_o2 σ ^ 2‖ * (‖conj (n77_af3_Fm (conj σ))‖ *
        ‖n77_af3_c * cexp (I * Vcl / (2 * σ))‖) +
        ‖n76_e2 σ * n76_o1 σ + n76_o2 σ * n76_e1 σ‖ * ‖n76_Kp (conj σ)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, Complex.norm_conj]
    _ ≤ 5 / 4 * (M * (‖n77_af3_c‖ * Real.exp (Vcl * Real.sin b / (2 * ‖σ‖)))) +
        3 * P * ‖n76_Kp (conj σ)‖ := by gcongr
    _ ≤ _ := by
        have : 3 * P * ‖n76_Kp (conj σ)‖ ≤ 3 / 4 * ‖n76_Kp (conj σ)‖ := by
          gcongr; linarith
        linarith [mul_assoc M ‖n77_af3_c‖ (Real.exp (Vcl * Real.sin b / (2 * ‖σ‖)))]

/-- `|K₊(σ)| ≤ 5M|c|e^{V sin b/(2|σ|)}` on `|arg σ| ≤ b`, `|σ| ≤ 1/2`. -/
lemma n77_af7_Kp_le {b M : ℝ} (hb1 : b < π / 2) (hcb : 1 / 10 ≤ Real.cos b)
    (hM : ∀ τ ∈ n77_af2_CP, -b ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b → ‖τ‖ ≤ 1 / 2 →
      ‖conj (n77_af3_Fm (conj τ))‖ ≤ M) (hM0 : 0 ≤ M) {σ : ℂ} (hσ : σ ∈ n77_af2_CP)
    (h1 : -b ≤ n77_af2_phi σ) (h2 : n77_af2_phi σ ≤ b) (h3 : ‖σ‖ ≤ 1 / 2) :
    ‖n76_Kp σ‖ ≤ 5 * (M * ‖n77_af3_c‖ * Real.exp (Vcl * Real.sin b / (2 * ‖σ‖))) := by
  have hpi := Real.pi_pos
  obtain ⟨k1, k2, k3, -, -⟩ := n77_af7_conj_CP hσ (by linarith) (by linarith)
  have s1 := n77_af7_Kp_step hb1 hcb hM hM0 hσ h1 h2 h3
  have s2 := n77_af7_Kp_step hb1 hcb hM hM0 k1 (by rw [k2]; linarith) (by rw [k2]; linarith)
    (by rw [k3]; exact h3)
  rw [k3, Complex.conj_conj] at s2
  linarith

/-- **Pieces B and C**: Gevrey-1 bounds of `F_K` with the coefficients `β_j` on `𝒮(−b, b; 1/2)`
for `0 ≤ b < π/2` with `V sin b < π² cos b`. -/
theorem n77_af7_pieceBC {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < π / 2)
    (hc : Vcl * Real.sin b < π ^ 2 * Real.cos b) :
    n77_af3_Gev (-b) b n77_af7_FK V190.bP := by
  have hpi := Real.pi_pos
  have hV := V210.Vcl_ge
  obtain ⟨hcb, hb88⟩ := n77_af7_cos_ge hb0 hb1 hc
  have hR0 := n77_af7_Gev_conj (by linarith) hb1 (n77_af7_Gev_sub n77_af6_T338one
    (show n77_af3_deg (-88) ≤ -b by unfold n77_af3_deg at hb88 ⊢; linarith)
    (show b ≤ n77_af3_deg 268 by unfold n77_af3_deg at hb88 ⊢; linarith))
  simp only [neg_neg, Complex.conj_conj] at hR0
  have hR : n77_af3_Gev (-b) b (fun τ ↦ conj (n77_af3_Fm (conj τ))) V190.bP := hR0
  obtain ⟨M, hM0, hM⟩ := n77_af7_Gev_bdd hR
  set k := π ^ 2 * Real.cos b - Vcl * Real.sin b with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have hs0 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have hcn : 0 < ‖n77_af3_c‖ := norm_pos_iff.2 n77_af3_c_ne
  have hE : ∀ τ ∈ n77_af2_CP, -b ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b → ‖τ‖ ≤ 1 / 2 →
      ‖n77_af7_FK τ - conj (n77_af3_Fm (conj τ))‖ ≤ (16 * M) * Real.exp (-(k / ‖τ‖)) := by
    intro τ hτ h1 h2 h3
    have hρ : 0 < ‖τ‖ := (n77_af2_CP_facts hτ).2.2.1
    obtain ⟨k1, k2, k3, hre, -⟩ := n77_af7_conj_CP hτ (by linarith) (by linarith)
    obtain ⟨hPe, hP⟩ := n77_af7_p_le (by linarith) hcb hτ h1 h2 h3
    obtain ⟨d1, d2⟩ := n77_af7_dual hre hP
    obtain ⟨-, j2, kk, -⟩ := n77_af1_P412_four hre
    have hKc := n77_af7_Kp_le hb1 hcb hM hM0 k1 (by rw [k2]; linarith) (by rw [k2]; linarith)
      (by rw [k3]; exact h3)
    rw [k3] at hKc
    set ρ := ‖τ‖
    set X := n77_af3_c * cexp (I * Vcl / (2 * τ)) with hXdef
    set W := Real.exp (Vcl * Real.sin b / (2 * ρ)) with hW
    set P := ‖n76_p τ‖
    have hX0 : X ≠ 0 := mul_ne_zero n77_af3_c_ne (Complex.exp_ne_zero _)
    have hXl : ‖n77_af3_c‖ * W⁻¹ ≤ ‖X‖ := by
      rw [hXdef, norm_mul, (n77_af7_norms hτ).2.1, hW, ← Real.exp_neg]
      gcongr
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -b) (y := n77_af2_phi τ)
        (by linarith) (by linarith) h1
      rw [Real.sin_neg] at this
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hW0 : 0 < W := Real.exp_pos _
    have hFK : n77_af7_FK τ - conj (n77_af3_Fm (conj τ)) =
        (n76_e2 τ ^ 2 + n76_o2 τ ^ 2 - 1) * conj (n77_af3_Fm (conj τ)) +
          (n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ) * conj (n76_Kp (conj τ)) / X := by
      rw [n77_af7_FK, ((n77_af2_P412_three).2.2.2.2 τ hre).2.2, kk, j2, n77_af7_J1_eq hre,
        ← hXdef]
      field_simp
      ring
    have key1 : P * (W * W) ≤ Real.exp (-(k / ρ)) := by
      have e : W * W = Real.exp (Vcl * Real.sin b / ρ) := by
        rw [hW, ← Real.exp_add]; congr 1; ring
      rw [e]
      calc P * Real.exp (Vcl * Real.sin b / ρ) ≤
          Real.exp (-(π ^ 2 * Real.cos b / ρ)) * Real.exp (Vcl * Real.sin b / ρ) := by gcongr
        _ = Real.exp (-(k / ρ)) := by rw [← Real.exp_add, hk]; congr 1; ring
    have key2 : P ≤ Real.exp (-(k / ρ)) := hPe.trans (by
      gcongr
      rw [hk]; nlinarith)
    have hRτ := hM τ hτ h1 h2 h3
    rw [hFK]
    have t2 : ‖(n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ) * conj (n76_Kp (conj τ)) / X‖ ≤
        15 * M * (P * (W * W)) := by
      rw [norm_div, norm_mul, Complex.norm_conj]
      have hXp : 0 < ‖n77_af3_c‖ * W⁻¹ := by positivity
      calc ‖n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ‖ * ‖n76_Kp (conj τ)‖ / ‖X‖
          ≤ (3 * P) * (5 * (M * ‖n77_af3_c‖ * W)) / (‖n77_af3_c‖ * W⁻¹) := by
            gcongr
        _ = 15 * M * (P * (W * W)) := by field_simp; ring
    calc ‖(n76_e2 τ ^ 2 + n76_o2 τ ^ 2 - 1) * conj (n77_af3_Fm (conj τ)) +
          (n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ) * conj (n76_Kp (conj τ)) / X‖
        ≤ P * M + 15 * M * (P * (W * W)) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
      _ ≤ M * Real.exp (-(k / ρ)) + 15 * M * Real.exp (-(k / ρ)) := by
          have a1 : P * M ≤ M * Real.exp (-(k / ρ)) := by
            rw [mul_comm M]; exact mul_le_mul_of_nonneg_right key2 hM0
          have a2 : 15 * M * (P * (W * W)) ≤ 15 * M * Real.exp (-(k / ρ)) :=
            mul_le_mul_of_nonneg_left key1 (by positivity)
          linarith
      _ = 16 * M * Real.exp (-(k / ρ)) := by ring
  have h := n77_af7_Gev_add hR (G := fun τ ↦ n77_af7_FK τ - conj (n77_af3_Fm (conj τ))) hk0 hE
  have e : (fun τ ↦ conj (n77_af3_Fm (conj τ)) + (n77_af7_FK τ - conj (n77_af3_Fm (conj τ)))) =
      n77_af7_FK := by funext τ; ring
  rwa [e] at h

end MockTheta.N77
