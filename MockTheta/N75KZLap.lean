module

public import MockTheta.N75KZFar
public import MockTheta.N75KZLine
public import MockTheta.N75IH273
import Mathlib.Tactic

/-!
# v219 Lemma P273 (a), (b) for `c = ±z`

The integrand of `G_{±z}` on the line `Im ũ = t`, in the variable `û = 2ũ + π/2`, `τ′ = 4τ`,
satisfies the hypotheses `n75_k_HypH` of the abstract Laplace form (`N75KGenE`) with
`A_θ`, `K_θ` (`N75KZData`): the near part by `n75_k_ig_eq` and the tail `n75_k_tail`, the far part
by (★₄) `n75_k_far_pt`. So `∫ 𝔦_c = ½∫ H(4τ) = ½e^{iV/(8τ)}[∫₀^{0.2} e^{−x/τ′}x^{−1/2}𝔟̂(x) dx + ε]`
with `𝔟̂ = n75_k_bB A_θ K_θ û` holomorphic on `|x| < 0.3855`; the substitution `x = 4ξ` gives
the Laplace form with `𝔟_±(ξ) = 𝔟̂(4ξ)`, `σ₁⁽⁴⁾ = 0.05`, holomorphic on `|ξ| < 0.3855/4`, and
`|ε| ≤ C·t^{−1}e^{−(0.158/4)ϰ} ≤ C·t^{−1}e^{−0.0392ϰ}` for `0 < t ≤ 1/200`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V211 (A1 PhiW w0)
open N71

lemma n75_k_hypH {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    n75_k_HypH (n75_k_Az θ) (n75_k_Kz θ) (n75_k_Hz θ) n75_k_CT n75_k_CF0 where
  CT0 := n75_k_CT_nonneg
  CF00 := n75_k_CF0_nonneg
  cont := fun t σ ht _ _ _ ↦ n75_k_Hz_cont θ (by rw [n75_k_re_tau]; exact ht)
  far := fun t σ ht ht0 hσ0 hσ v c hc0 hc ↦
    n75_k_far_pt hθ ht (by linarith) hσ0 hσ v hc0 hc
  near := fun t σ ht ht0 hσ0 hσ v _ ↦ by
    have hσ2 : σ ^ 2 ≤ 15 := by
      have := pow_le_pow_left₀ hσ0 hσ 2; rwa [Real.sq_sqrt (by norm_num)] at this
    set τ' : ℂ := (t : ℂ) * (1 + σ * I)
    have hτ' : 0 < (τ' / 4).re := by simp [τ']; linarith
    set ŵ : ℂ := w0 + v + ((t / 2 : ℝ) : ℂ) * I
    set ũ : ℂ := ((((-(π / 6) + v : ℝ)) : ℂ) + ((τ'.re / 2 : ℝ) : ℂ) * I) / 2
    have hũ : 0 < ũ.im := by simp [ũ, τ']; linarith
    have h2 : 2 * ũ + π / 2 = ŵ := by
      simp only [ũ, ŵ, τ', n75_k_re_tau, w0]; push_cast; ring
    have h4 : 4 * (τ' / 4) = τ' := by ring
    have hE := n75_k_ig_eq hθ hτ' hũ
    rw [h2, h4] at hE
    refine ⟨n75_k_LapK θ τ' ŵ - ∫ s in (0 : ℝ)..(1 / 2), cexp (-(s : ℂ) / τ') *
      n75_k_Kz θ (ŵ, (s : ℂ)), ?_, ?_⟩
    · change n75_k_ig θ (τ' / 4) ũ = _
      rw [hE, n75_k_brW]; ring
    · exact n75_k_tail ht (by linarith) hσ2 (by simp [ŵ, w0])

/-- The abstract Laplace form for the integrand of `G_{±z}` on the line. -/
lemma n75_k_lapH {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      ∫ v : ℝ, n75_k_Hz θ ((t : ℂ) * (1 + σ * I)) v = cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * n75_k_bB (n75_k_Az θ) (n75_k_Kz θ) n71_h_uh x) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2))))) :=
  n75_k_laplace (n75_k_hyp hθ) (n75_k_geo hθ) (n75_k_hypH hθ)

/-- `𝔟_±(ξ) = 𝔟̂(4ξ)`. -/
def n75_k_bz (θ : ℝ) (ξ : ℂ) : ℂ := n75_k_bB (n75_k_Az θ) (n75_k_Kz θ) n71_h_uh (4 * ξ)

lemma n75_k_bz_diff {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    DifferentiableOn ℂ (n75_k_bz θ) (ball 0 0.09637) := by
  have hd := n75_k_diffOn_bB (n75_k_hyp hθ) (n75_k_hypL (n75_k_geo hθ))
  have hR : n71_h_R ^ 2 / 2 = 0.3855 := by rw [n71_h_R, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hR] at hd
  intro ξ hξ
  have h4 : 4 * ξ ∈ ball (0 : ℂ) 0.3855 := by
    rw [mem_ball_zero_iff, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have := mem_ball_zero_iff.1 hξ; linarith
  exact ((hd.differentiableAt (isOpen_ball.mem_nhds h4)).comp ξ
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ ↦ 4 * ξ) ξ)).differentiableWithinAt

/-- `𝔟_±` as a `BD` with `σ₁ = 0.05`, `ρ = 0.096`, `ρ′ = 0.09637`. -/
def n75_k_BD {θ : ℝ} (hθ : θ = 0 ∨ θ = π) : V211.BD where
  b := n75_k_bz θ
  s1 := 0.05
  ρ := 0.096
  ρ' := 0.09637
  hs1 := by norm_num
  hs1ρ := by norm_num
  hρ' := by norm_num
  diff := n75_k_bz_diff hθ

/-- The substitution `x = 4ξ` in the Laplace integral. -/
lemma n75_k_subst (θ : ℝ) (τ : ℂ) :
    ∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / (4 * τ)) * (((√x)⁻¹ : ℝ) : ℂ) *
        n75_k_bB (n75_k_Az θ) (n75_k_Kz θ) n71_h_uh x =
      2 * ∫ ξ in (0 : ℝ)..0.05, cexp (-(ξ : ℂ) / τ) * (((√ξ)⁻¹ : ℝ) : ℂ) * n75_k_bz θ ξ := by
  set f : ℝ → ℂ := fun x ↦ cexp (-(x : ℂ) / (4 * τ)) * (((√x)⁻¹ : ℝ) : ℂ) *
    n75_k_bB (n75_k_Az θ) (n75_k_Kz θ) n71_h_uh x
  have h := intervalIntegral.integral_comp_mul_left f (c := (4 : ℝ)) (by norm_num)
    (a := 0) (b := 0.05)
  rw [mul_zero, show (4 : ℝ) * 0.05 = 0.2 by norm_num] at h
  have e : ∫ x in (0 : ℝ)..0.2, f x = 4 * ∫ x in (0 : ℝ)..0.05, f (4 * x) := by
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [e]
  have e2 : ∀ ξ : ℝ, f (4 * ξ) = (1 / 2 : ℂ) * (cexp (-(ξ : ℂ) / τ) * (((√ξ)⁻¹ : ℝ) : ℂ) *
      n75_k_bz θ ξ) := fun ξ ↦ by
    have hs4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    simp only [f, n75_k_bz]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ξ, hs4]
    push_cast
    rw [show -(4 * (ξ : ℂ)) = 4 * -(ξ : ℂ) by ring,
      mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0), mul_inv]
    ring
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The Laplace form of `G_{e^{iθ}z}` (Lemma P273 (b) of v219) for `θ = 0, π`. -/
theorem n75_k_HForm {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    n75_i_HForm (n75_k_BD hθ) (V215.Gx (-1) (n75_k_cz θ)) (I * V210.Vcl / 8) (1 / 200)
      0.0392 := by
  obtain ⟨C, hC⟩ := n75_k_lapH hθ
  refine ⟨max C 0 / 8, fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h4τ : (4 * t : ℝ) * (1 + σ * I) = 4 * τ := by simp only [τ]; push_cast; ring
  obtain ⟨ε, he, hε⟩ := hC (4 * t) σ (by positivity) (by linarith) hσ0 hσ
  rw [show ((4 * t : ℝ) : ℂ) * (1 + σ * I) = 4 * τ from h4τ] at he
  -- the line integral
  have hline := n75_k_Gx_line (ξ := -1) (c := n75_k_cz θ) (τ := τ) (L := t) (by simp)
    (by rw [n75_k_norm_cz, one_mul]; exact Real.exp_lt_one_iff.2 (by linarith)) hτ
  set g : ℝ → ℂ := fun x ↦ n75_k_ig θ τ (x + t * I)
  have hHg : ∀ v : ℝ, n75_k_Hz θ (4 * τ) v = g (v / 2) := fun v ↦ by
    simp only [n75_k_Hz, g]
    have e1 : (4 * τ).re / 2 = 2 * t := by simp [τ]; ring
    rw [e1, show 4 * τ / 4 = τ by ring]
    congr 1; push_cast; ring
  have hint : ∫ v : ℝ, n75_k_Hz θ (4 * τ) v = 2 * ∫ x : ℝ, g x := by
    simp_rw [hHg]
    rw [Measure.integral_comp_div g 2, abs_two, Complex.real_smul]; push_cast; ring
  have hgline : ∫ x : ℝ, g x = ∫ v : ℝ, cexp (I * (v + t * I) / 2) *
      cexp (-(v + t * I) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - n75_k_cz θ * cexp (I * (v + t * I)) * (-1 * cexp (-2 * τ)) ^ k))⁻¹ := rfl
  rw [← hgline] at hline
  rw [n75_k_subst] at he
  set M := ∫ ξ in (0 : ℝ)..0.05, cexp (-(ξ : ℂ) / τ) * (((√ξ)⁻¹ : ℝ) : ℂ) * n75_k_bz θ ξ
  have hM : (n75_k_BD hθ).mainI τ = M := rfl
  refine ⟨ε / 2, ?_, ?_⟩
  · rw [hline, hM]
    have hA : cexp (A1 / (4 * τ)) = cexp (I * V210.Vcl / 8 / τ) := by
      congr 1; rw [A1]; field_simp; ring
    have hx : ∫ x : ℝ, g x = cexp (A1 / (4 * τ)) * (2 * M + ε) / 2 := by
      rw [← he, hint]; ring
    rw [hx, hA]; ring
  · rw [norm_div, Complex.norm_two]
    have hκ : 0 ≤ 1 / (t * (1 + σ ^ 2)) := by positivity
    have e1 : 0.158 * (1 / (4 * t * (1 + σ ^ 2))) = 0.0395 * (1 / (t * (1 + σ ^ 2))) := by
      field_simp; ring
    rw [e1] at hε
    have hg := V211.SaddleData.gain (show (0.0392 : ℝ) ≤ 0.0395 by norm_num) hκ
    have hCm : C ≤ max C 0 := le_max_left _ _
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    calc ‖ε‖ / 2 ≤ C / (4 * t) * Real.exp (-(0.0395 * (1 / (t * (1 + σ ^ 2))))) / 2 := by
          gcongr
      _ ≤ max C 0 / (4 * t) * Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) / 2 := by
          gcongr
      _ = max C 0 / 8 / t * Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) := by
          field_simp; ring

lemma n75_k_cz_zero : n75_k_cz 0 = V215.zq := by simp [n75_k_cz]

lemma n75_k_cz_pi : n75_k_cz π = -V215.zq := by
  rw [n75_k_cz, mul_comm I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi,
    Real.sin_pi]; simp

/-- **Lemma P273 (a), (b)** of v219 for `c = ±z` (the proposition `n75_i_H273b`). -/
theorem n75_k_H273b : n75_i_H273b := by
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = π := Or.inl rfl
  have hπ : (π : ℝ) = 0 ∨ (π : ℝ) = π := Or.inr rfl
  have Fp := n75_k_HForm h0
  have Fm := n75_k_HForm hπ
  rw [n75_k_cz_zero] at Fp
  rw [n75_k_cz_pi] at Fm
  exact ⟨n75_k_BD h0, n75_k_BD hπ, rfl, rfl, rfl, rfl, 1 / 200, by norm_num, by norm_num, Fp, Fm⟩

end MockTheta.N75
