module

public import MockTheta.N73AThm34
public import QSeries.Analytic.SegmentInvExp
import Mathlib.Tactic

/-!
# Lemma P5 (ii) and the segment form of Theorem 34 of v52

Notation of `N73AThm34`. For `Im τ′ < 0` (v52 §1):

* `n73a_E τ′ = ∫_{−τ′}^{−τ′+i∞} g^{AB}(z)(z + τ′)^{−1/2} dz` (vertical path), with
  `2κ·E = Θ^{AB}` (`n73a_E_eq`);
* `n73a_Y τ′ = ∫₀^{−τ′} g^{AB}(z)(z + τ′)^{−1/2} dz` on the straight segment `z = −tτ′`,
  `0 < t < 1` (principal root).

The segment integral is evaluated termwise after the substitution of Lemma P4
(`g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z)`): with `z = t/x` each term is
`∫₀¹ (1 − t)^{−1/2}t^{−3/2}e^{−bn²/t} dt = e^{−bn²}(π/(bn²))^{1/2}` (`QSeries.Analytic.
integral_segInvExp`, the integral `∫₁^∞ e^{−bn²u}(u − 1)^{−1/2} du`), `b = πix/30`. This gives
`2κ·c₀(x)·𝒮·Y(−1/x) = −J₀·Θ^{AB}(4x)` for every `x` in the lower half-plane (`n73a_Y_eq`),
directly (the text proves it on the imaginary axis and continues).

* `n73a_lemmaP5_ii`, `n73a_lemmaP5`: **Lemma P5** (ii) and whole;
* `n73a_thm34Y`: the first equality `Ψ̂°(x) = 2κ·c₀(x)·𝒮·Y(−1/x)` of Theorem 34;
* `n73a_psi0_circ`, `n73a_psi1_circ`: `ψ₀°(x) = −½A(Q²)`, `ψ₁°(x) = −½Q·B(Q²)`;
* `n73a_thm34_whole`, `n73a_obsF2_whole`: **Theorem 34** of v52 and **Observation F2** of v38.
-/

@[expose] public section

open Complex Set MeasureTheory Matrix QSeries.Modular QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N16

/-! ## Definitions -/

/-- `E(τ′) = ∫_{−τ′}^{−τ′+i∞} g^{AB}(z)(z + τ′)^{−1/2} dz` (vertical path, principal root). -/
def n73a_E (τ' : ℂ) : Fin 2 → ℂ := eichlerQ n26_p4_gAB 1 (-τ') τ'

/-- `Y(τ′) = ∫₀^{−τ′} g^{AB}(z)(z + τ′)^{−1/2} dz` on the straight segment `z = −tτ′`,
`0 < t < 1`, where `z + τ′ = (1 − t)τ′` (principal root). -/
def n73a_Y (τ' : ℂ) : Fin 2 → ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (-τ' * ((1 - (t : ℂ)) * τ') ^ (-(1 / 2 : ℂ))) •
    n26_p4_gAB (-((t : ℂ) * τ'))

/-! ## `E` -/

/-- `E(τ′) = √2·∫_{−τ′/2}^{−τ′/2+i∞} h(w)(w + τ′/2)^{−1/2} dw` (substitution `z = 2w`). -/
theorem n73a_E_h (τ' : ℂ) :
    n73a_E τ' = ((√2 : ℝ) : ℂ) • eichlerQ n73a_h 1 (-(τ' / 2)) (τ' / 2) := by
  unfold n73a_E eichlerQ
  rw [one_smul, one_smul]
  set G : ℝ → Fin 2 → ℂ := fun t ↦
    (I * (-τ' + I * t + τ') ^ (-(1 / 2 : ℂ))) • n26_p4_gAB (-τ' + I * t) with hG
  have hsub := integral_comp_mul_left_Ioi G 0 (show (0 : ℝ) < 2 by norm_num)
  rw [mul_zero] at hsub
  have e : ∀ s : ℝ, G (2 * s) = (2 : ℂ) ^ (-(1 / 2 : ℂ)) •
      ((I * (-(τ' / 2) + I * s + τ' / 2) ^ (-(1 / 2 : ℂ))) • n73a_h (-(τ' / 2) + I * s)) :=
    fun s ↦ by
    simp only [hG, n73a_h]
    rw [show -τ' + I * ((2 * s : ℝ) : ℂ) + τ' = 2 * (-(τ' / 2) + I * s + τ' / 2) by
        push_cast; ring,
      show -τ' + I * ((2 * s : ℝ) : ℂ) = 2 * (-(τ' / 2) + I * s) by push_cast; ring, smul_smul]
    congr 1
    rw [mul_cpow ?_ (-(1 / 2 : ℂ))]
    · ring
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num), zero_add]
      exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  simp_rw [e] at hsub
  rw [integral_smul] at hsub
  have : ∫ t in Ioi (0 : ℝ), G t = (2 : ℝ) • ((2 : ℂ) ^ (-(1 / 2 : ℂ)) •
      ∫ s in Ioi (0 : ℝ), (I * (-(τ' / 2) + I * s + τ' / 2) ^ (-(1 / 2 : ℂ))) •
        n73a_h (-(τ' / 2) + I * s)) := by
    rw [hsub, smul_smul]; norm_num
  rw [this, ← Complex.coe_smul, smul_smul, Complex.ofReal_ofNat, n73a_two_cpow]

theorem n73a_kappa_const :
    2 * n60a_kappa * ((√2 : ℝ) : ℂ) * (cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) = 1 := by
  have h120 : ((√120 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs : ((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ) = ((√120 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  unfold n60a_kappa
  field_simp
  linear_combination (((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ)) * he + hs

/-- `2κ·E(τ′) = Θ^{AB}(τ′)` for `Im τ′ < 0` (termwise, as in Lemma P3 (i) of v51). -/
theorem n73a_E_eq {τ' : ℂ} (hτ : τ'.im < 0) : (2 * n60a_kappa) • n73a_E τ' = n73a_ThetaAB τ' := by
  have hu : (τ' / 2).im < 0 := by simp; linarith
  rw [n73a_E_h, n73a_G_h hu, smul_smul, smul_smul, show 2 * (τ' / 2) = τ' by ring]
  rw [show 2 * n60a_kappa * ((√2 : ℝ) : ℂ) * (cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) = 1 from
    n73a_kappa_const, one_smul]

/-! ## Summability and the vector `HasSum` -/

theorem n73a_hasSum_mulVec {f : ℕ → Fin 2 → ℂ} {v : Fin 2 → ℂ}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (h : HasSum f v) :
    HasSum (fun n ↦ A *ᵥ f n) (A *ᵥ v) := by
  have := h.mapL (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A))
  simpa using this

theorem n73a_g_summable {w : ℂ} (hw : 0 < w.im) (i : Fin 2) :
    Summable (fun n : ℕ ↦ (n : ℂ) * n26_p4_chiAB n i * cexp (π * I * (n : ℂ) ^ 2 * w / 120)) := by
  set Y := π * w.im / 120 with hY
  have hY0 : 0 < Y := by positivity
  refine (Real.summable_pow_mul_exp_neg_nat_mul 1 hY0).of_norm_bounded fun n ↦ ?_
  have h := norm_theta_term (M := 120) n (n26_p4_chiAB n i) w
  simp only [Nat.cast_ofNat] at h
  rw [h]
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have h2 : -π * (n : ℝ) ^ 2 * w.im / 120 ≤ -Y * n := by
    rw [hY]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ π * w.im)
    nlinarith
  calc (n : ℝ) * ‖n26_p4_chiAB n i‖ * Real.exp (-π * (n : ℝ) ^ 2 * w.im / 120)
      ≤ n * 1 * Real.exp (-Y * n) := by
        gcongr
        exact n73a_chiAB_norm n i
    _ = (n : ℝ) ^ 1 * Real.exp (-Y * n) := by ring

/-- `g^{AB}(w) = Σ_n (n·e^{πin²w/120})·χ^{AB}(n)` as a vector `HasSum`. -/
theorem n73a_g_hasSum {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 * w / 120)) • n26_p4_chiAB n)
      (n26_p4_gAB w) := by
  rw [Pi.hasSum]
  intro i
  have := (n73a_g_summable hw i).hasSum
  simp only [Pi.smul_apply, smul_eq_mul]
  convert this using 1
  · funext n; ring
  · rfl

theorem n73a_chiAB_norm_le (n : ℕ) : ‖n26_p4_chiAB n‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ n73a_chiAB_norm n i

/-- `Θ^{AB}(τ) = Σ_n e^{−πin²τ/120}·χ^{AB}(n)` as a vector `HasSum` (`Im τ < 0`). -/
theorem n73a_Theta_hasSum {τ : ℂ} (hτ : τ.im < 0) :
    HasSum (fun n : ℕ ↦ cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120)) • n26_p4_chiAB n)
      (n73a_ThetaAB τ) := by
  rw [Pi.hasSum]
  intro i
  have hs : Summable (fun n : ℕ ↦ n26_p4_chiAB n i * cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120))) := by
    set Y := -(π * τ.im) / 120 with hY
    have hY0 : 0 < Y := by
      rw [hY]; have := Real.pi_pos; apply div_pos _ (by norm_num); nlinarith
    refine (Real.summable_pow_mul_exp_neg_nat_mul 0 hY0).of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(π * I * (n : ℂ) ^ 2 * τ / 120)).re = -(Y * (n : ℝ) ^ 2) := by
      rw [show -(π * I * (n : ℂ) ^ 2 * τ / 120) = ((-(π * (n : ℝ) ^ 2 / 120) : ℝ) : ℂ) * (I * τ) by
        push_cast; ring, re_ofReal_mul, I_mul_re, hY]
      ring
    rw [hre]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith
    calc ‖n26_p4_chiAB n i‖ * Real.exp (-(Y * (n : ℝ) ^ 2)) ≤ 1 * Real.exp (-Y * n) := by
          gcongr
          · exact n73a_chiAB_norm n i
          · nlinarith
      _ = (n : ℝ) ^ 0 * Real.exp (-Y * n) := by ring
  have := hs.hasSum
  simp only [Pi.smul_apply, smul_eq_mul]
  convert this using 1
  · funext n; ring
  · rfl

/-! ## The segment integral -/

/-- `b = πix/30`. -/
def n73a_b (x : ℂ) : ℂ := π * I * x / 30

/-- The constant `−τ′·τ′^{−1/2}·(−i/(2x))^{−3/2}` at `τ′ = −1/x`. -/
def n73a_C (x : ℂ) : ℂ := -(-1 / x) * (-1 / x) ^ (-(1 / 2 : ℂ)) * (-I / (2 * x)) ^ (-(3 : ℂ) / 2)

/-- The `n`-th term of the segment integrand at `τ′ = −1/x`. -/
def n73a_F (x : ℂ) (n : ℕ) (t : ℝ) : Fin 2 → ℂ :=
  (n73a_C x * (n : ℂ) * segInvExp (n73a_b x * (n : ℂ) ^ 2) t) •
    ((n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n)

theorem n73a_b_re {x : ℂ} (hx : x.im < 0) : 0 < (n73a_b x).re := by
  unfold n73a_b
  simp
  have := Real.pi_pos
  nlinarith

theorem n73a_im_div_pos {x : ℂ} (hx : x.im < 0) {t : ℝ} (ht : 0 < t) : 0 < ((t : ℂ) / x).im := by
  rw [div_im]
  simp only [ofReal_im, zero_mul, ofReal_re, zero_div, zero_sub]
  have : 0 < normSq x := normSq_pos.2 (fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx)
  rw [neg_div', div_pos_iff_of_pos_right this]
  nlinarith

/-- The segment integrand at `τ′ = −1/x` is the sum of the terms `n73a_F`. -/
theorem n73a_Y_term {x : ℂ} (hx : x.im < 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n ↦ n73a_F x n t)
      ((-(-1 / x) * ((1 - (t : ℂ)) * (-1 / x)) ^ (-(1 / 2 : ℂ))) •
        n26_p4_gAB (-((t : ℂ) * (-1 / x)))) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have hz := n73a_im_div_pos hx ht.1
  have e1 : -((t : ℂ) * (-1 / x)) = (t : ℂ) / x := by ring
  have e2 : ((1 - (t : ℂ)) * (-1 / x)) ^ (-(1 / 2 : ℂ)) =
      ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (-1 / x) ^ (-(1 / 2 : ℂ)) := by
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      mul_cpow (by rw [arg_ofReal_of_nonneg (by linarith [ht.2]), zero_add]
                   exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩)]
  have e3 : (-I * ((t : ℂ) / x) / 2) ^ (-(3 : ℂ) / 2) =
      (t : ℂ) ^ (-(3 / 2 : ℂ)) * (-I / (2 * x)) ^ (-(3 : ℂ) / 2) := by
    rw [show -I * ((t : ℂ) / x) / 2 = (t : ℂ) * (-I / (2 * x)) by field_simp,
      mul_cpow (by rw [arg_ofReal_of_nonneg ht.1.le, zero_add]
                   exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩)]
    congr 2; ring
  rw [e1, n26_p4_law hz, e2, e3, smul_smul]
  have hg := n73a_hasSum_mulVec (n26_p4_S * n26_p4_J0) (n73a_g_hasSum
    (show 0 < (-4 / ((t : ℂ) / x)).im by
      rw [show -4 / ((t : ℂ) / x) = ((4 / t : ℝ) : ℂ) * (-x) by push_cast; field_simp]
      rw [im_ofReal_mul, neg_im]
      have : 0 < 4 / t := by have := ht.1; positivity
      nlinarith))
  convert hg.const_smul (-(-1 / x) * (((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
    (-1 / x) ^ (-(1 / 2 : ℂ))) * ((t : ℂ) ^ (-(3 / 2 : ℂ)) * (-I / (2 * x)) ^ (-(3 : ℂ) / 2)))
    using 1
  funext n
  rw [n73a_F, Matrix.mulVec_smul, smul_smul]
  congr 1
  unfold n73a_C segInvExp n73a_b
  have he : cexp (π * I * (n : ℂ) ^ 2 * (-4 / ((t : ℂ) / x)) / 120) =
      cexp (-(π * I * x / 30 * (n : ℂ) ^ 2 / (t : ℂ))) := by
    congr 1; field_simp; ring
  rw [he]
  push_cast
  ring

theorem n73a_F_zero (x : ℂ) (t : ℝ) : n73a_F x 0 t = 0 := by
  simp [n73a_F]

theorem n73a_F_integrable {x : ℂ} (hx : x.im < 0) (n : ℕ) :
    IntegrableOn (n73a_F x n) (Ioo 0 1) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : n73a_F x 0 = 0 := funext (n73a_F_zero x)
    rw [this]
    exact integrableOn_zero
  · have hb : 0 < (n73a_b x * (n : ℂ) ^ 2).re := by
      have : (n73a_b x * (n : ℂ) ^ 2).re = (n73a_b x).re * (n : ℝ) ^ 2 := by
        rw [show (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]
      rw [this]; have := n73a_b_re hx; positivity
    exact ((integrableOn_segInvExp hb).const_mul (n73a_C x * (n : ℂ))).smul_const _

theorem n73a_F_integral {x : ℂ} (hx : x.im < 0) (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, n73a_F x n t =
      (n73a_C x * (π / n73a_b x) ^ (1 / 2 : ℂ) * cexp (-(n73a_b x * (n : ℂ) ^ 2))) •
        ((n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp only [n73a_F_zero, integral_zero]
    have : n26_p4_chiAB ((0 : ℕ) : ℤ) = 0 := funext fun i ↦ n73a_chiAB_zero i
    rw [this]; simp
  · have hb0 := n73a_b_re hx
    have hb : 0 < (n73a_b x * (n : ℂ) ^ 2).re := by
      have : (n73a_b x * (n : ℂ) ^ 2).re = (n73a_b x).re * (n : ℝ) ^ 2 := by
        rw [show (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]
      rw [this]; positivity
    unfold n73a_F
    rw [integral_smul_const, integral_const_mul, integral_segInvExp hb]
    congr 1
    have hn : (0 : ℝ) < n := by exact_mod_cast h0
    have hpow : (π / (n73a_b x * (n : ℂ) ^ 2)) ^ (1 / 2 : ℂ) =
        (((1 / n : ℝ) : ℂ)) * (π / n73a_b x) ^ (1 / 2 : ℂ) := by
      rw [show π / (n73a_b x * (n : ℂ) ^ 2) = (((1 / n) ^ 2 : ℝ) : ℂ) * (π / n73a_b x) by
          push_cast; field_simp,
        mul_cpow (by rw [arg_ofReal_of_nonneg (by positivity), zero_add]
                     exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩)]
      congr 1
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [hpow]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp

theorem n73a_F_integral_norm (x : ℂ) (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, ‖n73a_F x n t‖ =
      ‖n73a_C x‖ * n * ‖(n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n‖ *
        ∫ t in Ioo (0 : ℝ) 1, ‖segInvExp (n73a_b x * (n : ℂ) ^ 2) t‖ := by
  unfold n73a_F
  simp_rw [norm_smul, norm_mul, Complex.norm_natCast]
  rw [← integral_const_mul]
  congr 1; funext t; ring

theorem n73a_SJ_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Fin 2 → ℂ,
    ‖(n26_p4_S * n26_p4_J0) *ᵥ v‖ ≤ K * ‖v‖ := by
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (n26_p4_S * n26_p4_J0))
  refine ⟨‖L‖, norm_nonneg _, fun v ↦ ?_⟩
  exact L.le_opNorm v

theorem n73a_F_summable {x : ℂ} (hx : x.im < 0) :
    Summable (fun n ↦ ∫ t in Ioo (0 : ℝ) 1, ‖n73a_F x n t‖) := by
  obtain ⟨K, hK, hKv⟩ := n73a_SJ_bound
  set β := (n73a_b x).re with hβ
  have hβ0 : 0 < β := n73a_b_re hx
  refine ((Real.summable_pow_mul_exp_neg_nat_mul 0 hβ0).mul_left
    (‖n73a_C x‖ * K * √(π / β))).of_nonneg_of_le
    (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) fun n ↦ ?_
  rw [n73a_F_integral_norm]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
    positivity
  · have hn : (0 : ℝ) < n := by exact_mod_cast h0
    have hre : (n73a_b x * (n : ℂ) ^ 2).re = β * (n : ℝ) ^ 2 := by
      rw [show (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]
    have hb : 0 < (n73a_b x * (n : ℂ) ^ 2).re := by rw [hre]; positivity
    rw [integral_norm_segInvExp hb, hre]
    have hw : ‖(n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n‖ ≤ K := by
      have := hKv (n26_p4_chiAB n)
      have h1 := n73a_chiAB_norm_le n
      nlinarith
    have hs : (n : ℝ) * √(π / (β * (n : ℝ) ^ 2)) = √(π / β) := by
      rw [show π / (β * (n : ℝ) ^ 2) = (π / β) / (n : ℝ) ^ 2 by field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn.le]
      field_simp
    have he : Real.exp (-(β * (n : ℝ) ^ 2)) ≤ Real.exp (-β * n) := by
      apply Real.exp_le_exp.2
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith
      nlinarith
    calc ‖n73a_C x‖ * n * ‖(n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n‖ *
          (Real.exp (-(β * (n : ℝ) ^ 2)) * √(π / (β * (n : ℝ) ^ 2)))
        = ‖n73a_C x‖ * ‖(n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n‖ *
            Real.exp (-(β * (n : ℝ) ^ 2)) * ((n : ℝ) * √(π / (β * (n : ℝ) ^ 2))) := by ring
      _ ≤ ‖n73a_C x‖ * K * Real.exp (-β * n) * √(π / β) := by
          rw [hs]
          gcongr
      _ = ‖n73a_C x‖ * K * √(π / β) * ((n : ℝ) ^ 0 * Real.exp (-β * n)) := by ring

/-- The segment integral `Y(−1/x)` as a termwise sum. -/
theorem n73a_Y_hasSum {x : ℂ} (hx : x.im < 0) :
    HasSum (fun n : ℕ ↦ (n73a_C x * (π / n73a_b x) ^ (1 / 2 : ℂ) *
        cexp (-(n73a_b x * (n : ℂ) ^ 2))) • ((n26_p4_S * n26_p4_J0) *ᵥ n26_p4_chiAB n))
      (n73a_Y (-1 / x)) := by
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (fun n ↦ n73a_F_integrable hx n) (n73a_F_summable hx)
  simp_rw [n73a_F_integral hx] at h
  convert h using 1
  unfold n73a_Y
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  exact (n73a_Y_term hx ht).tsum_eq.symm

theorem n73a_S_SJ : n26_p4_S * (n26_p4_S * n26_p4_J0) = n26_p4_J0 := by
  calc n26_p4_S * (n26_p4_S * n26_p4_J0)
      = (n26_p4_J0 * (n26_p4_S * n26_p4_J0)) * (n26_p4_S * n26_p4_J0) := by rw [n73a_J0_SJ]
    _ = n26_p4_J0 := by rw [Matrix.mul_assoc, n73a_SJ_sq, Matrix.mul_one]

/-- `Y(−1/x) = C(x)·(π/b)^{1/2}·𝒮J₀·Θ^{AB}(4x)` for `Im x < 0`. -/
theorem n73a_Y_formula {x : ℂ} (hx : x.im < 0) :
    n73a_Y (-1 / x) = (n73a_C x * (π / n73a_b x) ^ (1 / 2 : ℂ)) •
      ((n26_p4_S * n26_p4_J0) *ᵥ n73a_ThetaAB (4 * x)) := by
  have h4 : (4 * x).im < 0 := by simp; linarith
  have hT := (n73a_hasSum_mulVec (n26_p4_S * n26_p4_J0) (n73a_Theta_hasSum h4)).const_smul
    (n73a_C x * (π / n73a_b x) ^ (1 / 2 : ℂ))
  refine (n73a_Y_hasSum hx).unique ?_
  convert hT using 1
  funext n
  rw [Matrix.mulVec_smul, smul_smul, show -(n73a_b x * (n : ℂ) ^ 2) =
    -(π * I * (n : ℂ) ^ 2 * (4 * x) / 120) by unfold n73a_b; ring]

/-! ## The constant -/

theorem n73a_log_eq {z : ℂ} {r θ : ℝ} (hn : ‖z‖ = r) (ha : arg z = θ) :
    Complex.log z = Real.log r + θ * I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hn, ha]

/-- `2κ·c₀(x)·C(x)·(π/b)^{1/2} = −1` for `Im x < 0` (all roots principal). -/
theorem n73a_const_Y {x : ℂ} (hx : x.im < 0) :
    2 * n60a_kappa * eichlerC (2 * x) * (n73a_C x * (π / n73a_b x) ^ (1 / 2 : ℂ)) = -1 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  set θ := arg x with hθ
  have hθ1 : θ < 0 := arg_neg_iff.2 hx
  have hθ2 : -π < θ := neg_pi_lt_arg x
  have hθπ : θ ≠ π := by linarith [Real.pi_pos]
  set ℓ := Real.log ‖x‖ with hℓ
  have hL : Complex.log x = ℓ + θ * I := n73a_log_eq rfl rfl
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  -- arguments
  have hinv : arg x⁻¹ = -θ := by rw [arg_inv]; simp [← hθ, hθπ]
  have hinvim : 0 < (x⁻¹).im := by
    rw [inv_im]; have := normSq_pos.2 hx0; exact div_pos (by linarith) this
  have hIinv : arg (-I * x⁻¹) = -(π / 2) - θ := by
    rw [(arg_mul_eq_add_arg_iff (by simp) (inv_ne_zero hx0)).2, arg_neg_I, hinv]
    · ring
    · rw [arg_neg_I, hinv]; constructor <;> linarith [Real.pi_pos]
  have l1 : Complex.log (2 * x) = Real.log 2 + ℓ + θ * I := by
    rw [n73a_log_eq (r := 2 * ‖x‖) (θ := θ) (by simp)
      (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_real_mul _ two_pos])]
    rw [Real.log_mul two_ne_zero hxn.ne']; push_cast; ring
  have l2 : Complex.log (-1 / x) = -ℓ - θ * I - π * I := by
    rw [n73a_log_eq (r := ‖x‖⁻¹) (θ := -θ - π) (by simp)
      (by rw [show -1 / x = -x⁻¹ by ring, arg_neg_eq_arg_sub_pi_of_im_pos hinvim, hinv])]
    rw [Real.log_inv]; push_cast; ring
  have l3 : Complex.log (-I / (2 * x)) = -Real.log 2 - ℓ - θ * I - π / 2 * I := by
    rw [n73a_log_eq (r := ‖x‖⁻¹ / 2) (θ := -(π / 2) - θ) (by simp; ring)
      (by rw [show -I / (2 * x) = ((1 / 2 : ℝ) : ℂ) * (-I * x⁻¹) by push_cast; field_simp,
        arg_real_mul _ (by norm_num), hIinv])]
    rw [Real.log_div (inv_ne_zero hxn.ne') two_ne_zero, Real.log_inv]; push_cast; ring
  have l4 : Complex.log (π / n73a_b x) = Real.log 30 - ℓ - θ * I - π / 2 * I := by
    rw [n73a_log_eq (r := 30 * ‖x‖⁻¹) (θ := -(π / 2) - θ)
      (by unfold n73a_b; simp; field_simp)
      (by rw [show π / n73a_b x = ((30 : ℝ) : ℂ) * (-I * x⁻¹) by
            unfold n73a_b
            have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
            field_simp; ring_nf; simp,
        arg_real_mul _ (by norm_num), hIinv])]
    rw [Real.log_mul (by norm_num) (inv_ne_zero hxn.ne'), Real.log_inv]; push_cast; ring
  have h2x : (2 * x) ≠ 0 := mul_ne_zero two_ne_zero hx0
  have h1x : (-1 / x) ≠ 0 := div_ne_zero (by norm_num) hx0
  have h3x : (-I / (2 * x)) ≠ 0 := div_ne_zero (by simp) h2x
  have h4x : (π / n73a_b x) ≠ 0 := by
    unfold n73a_b
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero this (div_ne_zero (mul_ne_zero (mul_ne_zero this I_ne_zero) hx0)
      (by norm_num))
  unfold eichlerC n73a_C n60a_kappa
  rw [cpow_def_of_ne_zero h2x, cpow_def_of_ne_zero h1x, cpow_def_of_ne_zero h3x,
    cpow_def_of_ne_zero h4x, l1, l2, l3, l4]
  -- collect the exponentials
  have hE : cexp ((Real.log 2 + ℓ + θ * I) * -(1 / 2)) * cexp ((-ℓ - θ * I - π * I) * -(1 / 2)) *
      cexp ((-Real.log 2 - ℓ - θ * I - π / 2 * I) * (-3 / 2)) *
      cexp ((Real.log 30 - ℓ - θ * I - π / 2 * I) * (1 / 2)) =
      cexp (ℓ + θ * I) * cexp (Real.log 2) * cexp (Real.log 30 / 2) * cexp (π * I) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have e1 : cexp (ℓ + θ * I) = x := by rw [← hL, exp_log hx0]
  have e2 : cexp (Real.log 2) = 2 := by
    rw [← ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have e3 : cexp (Real.log 30 / 2) = ((√30 : ℝ) : ℂ) := by
    rw [show (Real.log 30 : ℂ) / 2 = ((Real.log 30 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 2; ring
  have e4 : cexp (π * I) = -1 := by simp
  have h120 : ((√120 : ℝ) : ℂ) = 2 * ((√30 : ℝ) : ℂ) := by
    rw [show (120 : ℝ) = 2 ^ 2 * 30 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; push_cast; ring
  rw [e1, e2, e3, e4] at hE
  have hq : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  have h30 : ((√30 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  generalize cexp ((Real.log 2 + ℓ + θ * I) * -(1 / 2)) = A at hE ⊢
  generalize cexp ((-ℓ - θ * I - π * I) * -(1 / 2)) = B at hE ⊢
  generalize cexp ((-Real.log 2 - ℓ - θ * I - π / 2 * I) * (-3 / 2)) = C at hE ⊢
  generalize cexp ((Real.log 30 - ℓ - θ * I - π / 2 * I) * (1 / 2)) = D at hE ⊢
  generalize cexp (-(π * I / 4)) = P at hq ⊢
  generalize cexp (π * I / 4) = Q at hq ⊢
  rw [h120]
  field_simp
  linear_combination (P * Q) * hE - 2 * ((√30 : ℝ) : ℂ) * x * hq

/-! ## Lemma P5 (ii) and Theorem 34 -/

/-- The segment form: `2κ·c₀(x)·𝒮·Y(−1/x) = −J₀·Θ^{AB}(4x)` for `Im x < 0`. -/
theorem n73a_Y_eq {x : ℂ} (hx : x.im < 0) :
    (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_Y (-1 / x)) =
      -(n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)) := by
  rw [n73a_Y_formula hx, Matrix.mulVec_smul, Matrix.mulVec_mulVec, n73a_S_SJ, smul_smul,
    n73a_const_Y hx, neg_one_smul]

/-- **Lemma P5 (ii)** of v52: for `Im x < 0`, `M(x) = 2κ·c₀(x)·𝒮·[E(−1/x) − Y(−1/x)]`.

Scope: `M` is any holomorphic function on the cut plane equal to `N16.n16_M` above the axis
(the kernel integrals continued, the given input as in `n73a_lemmaP6`); `c₀(x) = eichlerC (2x)`,
`E = n73a_E` (vertical path), `Y = n73a_Y` (straight segment), principal roots. The proof goes
through Theorem 34 (`n73a_thm34`) and the termwise evaluation of `Y`, not through the path
deformation of the text.

[formalises: v52 Lemma P5 (ii)] -/
theorem n73a_lemmaP5_ii (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    M x = (2 * n60a_kappa * eichlerC (2 * x)) •
      (n26_p4_S *ᵥ (n73a_E (-1 / x) - n73a_Y (-1 / x))) := by
  have t := n73a_thm34 M hM hMu hx
  have hE := n73a_E_eq (im_neg_one_div_neg hx)
  rw [Matrix.mulVec_sub, smul_sub, n73a_Y_eq hx]
  have e : (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_E (-1 / x)) =
      eichlerC (2 * x) • (n26_p4_S *ᵥ ((2 * n60a_kappa) • n73a_E (-1 / x))) := by
    rw [Matrix.mulVec_smul, smul_smul, mul_comm (2 * n60a_kappa)]
  rw [e, hE]
  linear_combination (norm := module) (-1 : ℂ) • t

/-- **Lemma P5** of v52: (i) for `Im x > 0`, `M(x) = 2κ·c₀(x)·𝒮·Π(−1/x)`; (ii) for `Im x < 0`,
`M(x) = 2κ·c₀(x)·𝒮·[E(−1/x) − Y(−1/x)]`.

Scope: (i) as in `n73a_lemmaP5_i` (`M = N16.n16_M`, the form of Theorem 17 of v24); in (ii)
`M` is any holomorphic function on the cut plane equal to `N16.n16_M` above the axis, as in
`n73a_lemmaP5_ii`.

[formalises: v52 Lemma P5] -/
theorem n73a_lemmaP5 :
    (∀ x : ℂ, 0 < x.im →
      n16_M x = (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_PiAB (-1 / x))) ∧
    ∀ M : ℂ → Fin 2 → ℂ, DifferentiableOn ℂ M slitPlane →
      (∀ x : ℂ, 0 < x.im → M x = n16_M x) → ∀ x : ℂ, x.im < 0 →
      M x = (2 * n60a_kappa * eichlerC (2 * x)) •
        (n26_p4_S *ᵥ (n73a_E (-1 / x) - n73a_Y (-1 / x))) :=
  ⟨fun _ hx ↦ n73a_lemmaP5_i hx, fun M hM hMu _ hx ↦ n73a_lemmaP5_ii M hM hMu hx⟩

/-- `Ψ̂°(x) = −M(x) + c₀(x)·𝒮·Θ^{AB}(−1/x)` (the definition of v52, `M` the continued kernel
integrals; `Ψ̂ = 2·(q^{11/60}ψ₁, q^{−1/60}ψ₀)`). -/
def n73a_PsiCirc (M : ℂ → Fin 2 → ℂ) (x : ℂ) : Fin 2 → ℂ :=
  -M x + eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x))

/-- The first equality of Theorem 34: `Ψ̂°(x) = 2κ·c₀(x)·𝒮·Y(−1/x)` for `Im x < 0`. -/
theorem n73a_thm34Y (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    n73a_PsiCirc M x = (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_Y (-1 / x)) := by
  rw [n73a_Y_eq hx, n73a_PsiCirc]
  exact n73a_thm34 M hM hMu hx

/-- `A(q) = Σ_{n>0} χ_A(n)·q^{(n²−1)/120}` (v38 §2). -/
def n73a_A (q : ℂ) : ℂ := ∑' n : ℕ, n26_p4_cA n * q ^ ((n ^ 2 - 1) / 120)

/-- `B(q) = Σ_{n>0} χ_B(n)·q^{(n²−49)/120}` (v38 §2). -/
def n73a_B (q : ℂ) : ℂ := ∑' n : ℕ, n26_p4_cB n * q ^ ((n ^ 2 - 49) / 120)

/-- `ψ₀°(x) = ½·q^{1/60}·(Ψ̂°)₁(x)`. -/
def n73a_psi0c (M : ℂ → Fin 2 → ℂ) (x : ℂ) : ℂ := 1 / 2 * qOf (x / 60) * n73a_PsiCirc M x 1

/-- `ψ₁°(x) = ½·q^{−11/60}·(Ψ̂°)₀(x)`. -/
def n73a_psi1c (M : ℂ → Fin 2 → ℂ) (x : ℂ) : ℂ :=
  1 / 2 * qOf (-(11 * x) / 60) * n73a_PsiCirc M x 0

theorem n73a_chiA_sq (n : ℕ) (h : n26_p4_chiA n ≠ 0) : n ^ 2 % 120 = 1 := by
  have key : ∀ r : Fin 120, n26_p4_chiA ((r : ℕ) : ℤ) ≠ 0 → (r : ℕ) ^ 2 % 120 = 1 := by
    decide +kernel
  have h1 : n26_p4_chiA n = n26_p4_chiA ((n % 120 : ℕ) : ℤ) := by
    rw [← n26_p4_chiA_emod, ← n26_p4_chiA_emod ((n % 120 : ℕ) : ℤ)]
    congr 1
    push_cast
    omega
  rw [Nat.pow_mod]
  exact key ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩ (h1 ▸ h)

theorem n73a_chiB_sq (n : ℕ) (h : n26_p4_chiB n ≠ 0) : n ^ 2 % 120 = 49 := by
  have key : ∀ r : Fin 120, n26_p4_chiB ((r : ℕ) : ℤ) ≠ 0 → (r : ℕ) ^ 2 % 120 = 49 := by
    decide +kernel
  have h1 : n26_p4_chiB n = n26_p4_chiB ((n % 120 : ℕ) : ℤ) := by
    rw [← n26_p4_chiB_emod, ← n26_p4_chiB_emod ((n % 120 : ℕ) : ℤ)]
    congr 1
    push_cast
    omega
  rw [Nat.pow_mod]
  exact key ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩ (h1 ▸ h)

theorem n73a_cexp_sq_pow (z : ℂ) (k : ℕ) : (cexp z ^ 2) ^ k = cexp (2 * k * z) := by
  rw [← pow_mul, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- `ψ₀°(x) = −½·A(Q²)`, `Q = e^{−2πix}`, for `Im x < 0`. -/
theorem n73a_psi0_circ (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    n73a_psi0c M x = -(1 / 2) * n73a_A (cexp (-(2 * π * I * x)) ^ 2) := by
  have t := n73a_thm34 M hM hMu hx
  unfold n73a_psi0c
  rw [show n73a_PsiCirc M x = _ from t]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, n26_p4_J0,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul, one_mul]
  unfold n73a_ThetaAB n73a_A qOf
  rw [add_zero, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext n
  have hc : n26_p4_chiAB n 0 = (n26_p4_chiA n : ℂ) := by simp [n26_p4_chiAB]
  rw [hc]
  by_cases h : n26_p4_chiA n = 0
  · simp [n26_p4_cA, h]
  · have h2 := n73a_chiA_sq n h
    have hk : (n : ℂ) ^ 2 = 120 * (((n ^ 2 - 1) / 120 : ℕ) : ℂ) + 1 := by
      have : n ^ 2 = 120 * ((n ^ 2 - 1) / 120) + 1 := by omega
      exact_mod_cast this
    rw [n73a_cexp_sq_pow, n26_p4_cA]
    have e : cexp (2 * π * I * (x / 60)) * cexp (-(π * I * (n : ℂ) ^ 2 * (4 * x) / 120)) =
        cexp (2 * (((n ^ 2 - 1) / 120 : ℕ) : ℂ) * -(2 * π * I * x)) := by
      rw [← Complex.exp_add, hk]; congr 1; ring
    linear_combination (-(1 / 2) * (n26_p4_chiA n : ℂ)) * e

/-- `ψ₁°(x) = −½·Q·B(Q²)`, `Q = e^{−2πix}`, for `Im x < 0`. -/
theorem n73a_psi1_circ (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    n73a_psi1c M x =
      -(1 / 2) * cexp (-(2 * π * I * x)) * n73a_B (cexp (-(2 * π * I * x)) ^ 2) := by
  have t := n73a_thm34 M hM hMu hx
  unfold n73a_psi1c
  rw [show n73a_PsiCirc M x = _ from t]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, n26_p4_J0,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul, zero_add, neg_mul, one_mul, neg_neg]
  unfold n73a_ThetaAB n73a_B qOf
  rw [← tsum_mul_left, ← tsum_mul_left]
  rw [← tsum_neg]
  congr 1
  funext n
  have hc : n26_p4_chiAB n 1 = -(n26_p4_chiB n : ℂ) := by simp [n26_p4_chiAB]
  rw [hc]
  by_cases h : n26_p4_chiB n = 0
  · simp [n26_p4_cB, h]
  · have h2 := n73a_chiB_sq n h
    have hk : (n : ℂ) ^ 2 = 120 * (((n ^ 2 - 49) / 120 : ℕ) : ℂ) + 49 := by
      have : n ^ 2 = 120 * ((n ^ 2 - 49) / 120) + 49 := by omega
      exact_mod_cast this
    rw [n73a_cexp_sq_pow, n26_p4_cB]
    have e : cexp (2 * π * I * (-(11 * x) / 60)) *
        cexp (-(π * I * (n : ℂ) ^ 2 * (4 * x) / 120)) =
        cexp (-(2 * π * I * x)) * cexp (2 * (((n ^ 2 - 49) / 120 : ℕ) : ℂ) * -(2 * π * I * x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hk]; congr 1; ring
    linear_combination (-(1 / 2) * (n26_p4_chiB n : ℂ)) * e

/-- **Theorem 34** of v52: for `Im x < 0`,
`Ψ̂°(x) = 2κ·c₀(x)·𝒮·Y(−1/x) = −(Θ_B(4x), Θ_A(4x))ᵀ = −J₀·Θ^{AB}(4x)`, equivalently
`ψ₀°(x) = −½·A(Q²)` and `ψ₁°(x) = −½·Q·B(Q²)`, `Q = e^{−2πix}`.

Scope: `M` is any holomorphic function on the cut plane equal to `N16.n16_M` above the axis
(the kernel integrals continued, given as in `n73a_lemmaP6`); `Ψ̂° = n73a_PsiCirc M` (the text's
definition), `ψ₀° = ½q^{1/60}(Ψ̂°)₁`, `ψ₁° = ½q^{−11/60}(Ψ̂°)₀` (from `Ψ̂ = 2·N15.n15_Psi`);
`Y = n73a_Y` (straight segment), `c₀(x) = eichlerC (2x)`, `A`, `B` the series of v38 §2.

[formalises: v52 Theorem 34] -/
theorem n73a_thm34_whole (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    n73a_PsiCirc M x = (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_Y (-1 / x)) ∧
    n73a_PsiCirc M x = -(n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)) ∧
    n73a_psi0c M x = -(1 / 2) * n73a_A (cexp (-(2 * π * I * x)) ^ 2) ∧
    n73a_psi1c M x =
      -(1 / 2) * cexp (-(2 * π * I * x)) * n73a_B (cexp (-(2 * π * I * x)) ^ 2) :=
  ⟨n73a_thm34Y M hM hMu hx, n73a_thm34 M hM hMu hx, n73a_psi0_circ M hM hMu hx,
    n73a_psi1_circ M hM hMu hx⟩

/-- **Observation F2** of v38 (= Theorem 34 of v52): for `Im x < 0`, `ψ₀°(x) = −½·A(Q²)` and
`ψ₁°(x) = −½·Q·B(Q²)`, `Q = e^{−2πix}`.

Scope: as in `n73a_thm34_whole`; the numerical findings of v38 (the coefficient fit on the line
`Im x = −0.5`, the 20-digit checks) are not restated.

[formalises: v38 Observation F2] -/
theorem n73a_obsF2_whole (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    n73a_psi0c M x = -(1 / 2) * n73a_A (cexp (-(2 * π * I * x)) ^ 2) ∧
    n73a_psi1c M x =
      -(1 / 2) * cexp (-(2 * π * I * x)) * n73a_B (cexp (-(2 * π * I * x)) ^ 2) :=
  ⟨n73a_psi0_circ M hM hMu hx, n73a_psi1_circ M hM hMu hx⟩

end MockTheta.N73

end
