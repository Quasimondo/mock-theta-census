module

public import MockTheta.N77AA3Half
import Mathlib.Tactic

/-!
# v284 Theorem 327 (b): the antipodal case `z^m = −1`

`B(z; ζe^{−t}) = (2π/(m²t√3))^{1/2}e^{−π²/(3m²t)}[e^{iCl₂(π/3)/(m²t) + iπ/12}(𝔤(y₊)A₊ + O(t))
+ e^{−iCl₂(π/3)/(m²t) − iπ/12}(𝔤(y₋)A₋ + O(t))]`, `y_± = e^{∓2πi/(3m)}`.

Proof: `B = I₀ + I₊ + I₋` with `I₀` on the saddle line `Im X = 2π/3` of `V_{1/2}`; the kernel of
`I₋` is split as `e^{−2πix} + e^{−4πix}/(1 − e^{−2πix})`, and `F_{1/2}(x)e^{−2πix} = F_{−1/2}(x)`
has its saddle `−2πi/3` on the line `Im X = −2π/3`; `I₊` and the remainder of `I₋` are
`O(e^{−5π²/(3T)}/√T)`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44
  MockTheta.N9 MockTheta.Z2

/-- `‖√3e^{iφ}‖ = √3`. -/
lemma n77_aa3_norm_beta (φ : ℝ) : ‖(√3 : ℂ) * cexp ((φ : ℂ) * I)‖ = √3 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma n77_aa3_absorb_eq {P a e I₁ b I₂ : ℂ} (hP : P ≠ 0) :
    P * (a + e) + I₁ + (b + I₂) = P * (a + (e + (I₁ + I₂) / P)) + b := by
  rw [mul_add P a (e + (I₁ + I₂) / P), mul_add P e, mul_div_cancel₀ _ hP]; ring

set_option maxHeartbeats 3000000 in
-- the four integrals are assembled in one context
/-- **Theorem 327 (b)** with `ζ` a primitive `m`-th root of unity and `z^m = −1`. -/
theorem n77_aa3_T327b_aux {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) (hzm : z ^ m = -1) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ ep em : ℂ, ‖ep‖ ≤ C * t ∧
      ‖em‖ ≤ C * t ∧
      Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        ((√(2 * π / ((m : ℝ) ^ 2 * t * √3)) : ℝ) : ℂ) *
          ((Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          (cexp (((Cl2 (π / 3) / ((m : ℝ) ^ 2 * t) + π / 12 : ℝ) : ℂ) * I) *
              (zf_g m ζ (cexp (-(2 * π * I / (3 * m)))) *
                zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 + ep) +
            cexp (((-(Cl2 (π / 3) / ((m : ℝ) ^ 2 * t)) - π / 12 : ℝ) : ℂ) * I) *
              (zf_g m ζ (cexp (2 * π * I / (3 * m))) *
                zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 + em)) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hzm' : z ^ m = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) := by
    rw [hzm, show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hXi : n44_Xh.im = 2 * π / 3 := n44_Xh_im
  have hXr : n44_Xh.re = 0 := by simp [n44_Xh]
  have hyp : |n44_Xh.im| ≤ 2 * π / 3 := by rw [hXi, abs_of_pos (by positivity)]
  have hym : |(-n44_Xh).im| ≤ 2 * π / 3 := by rw [neg_im, abs_neg]; exact hyp
  have hUp : z8_U1 n44_Xh = -(2 * π * I * ((1 / 2 : ℝ) : ℂ)) := by
    rw [n44_Xh]; exact z10_U1_half
  obtain ⟨C₀, t₁, ht₁, hLp⟩ := n77_aa3_line_laplace hodd hζ hUp hyp hz
  obtain ⟨C₁, t₅, ht₅, hLm⟩ := n77_aa3_line_laplace hodd hζ n77_aa1_U1_neg_half hym hz
  obtain ⟨t₂, ht₂, hdec⟩ := n77_aa3_decomp hodd hζ
  obtain ⟨K, t₃, hK, ht₃, hside⟩ := n77_aa3_sides hodd hζ
  obtain ⟨t₄, ht₄, hdecay⟩ := n77_aa3_decay hodd hζ
  set βp := -z8_U2 n44_Xh with hβpd
  have hβp : βp = (√3 : ℂ) * cexp (((-(π / 6)) : ℝ) * I) := n77_aa3_beta_plus
  have hβm : -z8_U2 (-n44_Xh) = (√3 : ℂ) * cexp (((π / 6) : ℝ) * I) := n77_aa3_beta_minus
  have hβpn : ‖βp‖ = √3 := by rw [hβp, n77_aa3_norm_beta]
  have hβp0 : βp ≠ 0 := by
    intro h; rw [h, norm_zero] at hβpn; have : 0 < √3 := by positivity
    linarith
  have hβpn0 : 0 < ‖βp‖ := norm_pos_iff.2 hβp0
  set g : ℝ := 4 * π ^ 2 / 3 with hgd
  have hg : 0 < g := by positivity
  refine ⟨(|C₀| + |C₁| + 8 * (2 * K) * √‖βp‖ / g ^ 2) * (m : ℝ) ^ 2,
    min (min (min t₁ t₅) (min t₂ t₃)) (min t₄ (1 / (m : ℝ) ^ 2)),
    lt_min (lt_min (lt_min ht₁ ht₅) (lt_min ht₂ ht₃)) (lt_min ht₄ (by positivity)),
    fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have ht5 : t ≤ t₅ := htt.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have ht2 : t ≤ t₂ := htt.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have ht3 : t ≤ t₃ := htt.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have ht4 : t ≤ t₄ := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht6 : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ (by positivity)] at ht6; rw [hTd]; linarith
  obtain ⟨e₀, he₀, hI₀⟩ := hLp t ht ht1
  obtain ⟨e₁, he₁, hI₁⟩ := hLm t ht ht5
  have hD := hdec t ht ht2 z hz (1 / 2) hzm' n44_Xh.im hyp
  obtain ⟨hP, -, hM2⟩ := hside t ht ht3 hT1 z hz (1 / 2)
  obtain ⟨Cd, hCd⟩ := hdecay t ht ht4 z hz (1 / 2)
  obtain ⟨Cd', hCd'⟩ := hdecay t ht ht4 z hz (-(1 / 2))
  set η := 2 * π / 3 / T with hηd
  have hη0 : 0 < η := by positivity
  -- the line `Im x = −η`
  have hstrip : ∀ x : ℝ, (x : ℂ) + ((-η : ℝ) : ℂ) * I ∈ n76_strip m t := fun x ↦ by
    change |(m : ℝ) ^ 2 * t * ((x : ℂ) + ((-η : ℝ) : ℂ) * I).im| < π
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero]
    rw [← hTd, hηd, mul_neg, abs_neg, mul_div_cancel₀ _ hT.ne', abs_of_pos (by positivity)]
    linarith
  have hline : ∀ x : ℝ, |((x : ℂ) + ((-η : ℝ) : ℂ) * I).im| ≤ 2 * π / 3 / T := fun x ↦ by
    simp [hηd, abs_of_pos (show 0 < 2 * π / 3 / T by positivity)]
  have hwM : ∀ x : ℝ, ‖cexp (-(2 * π * I * ((x : ℂ) + ((-η : ℝ) : ℂ) * I)))‖ ≤ 1 / 2 :=
    fun x ↦ by
      rw [Complex.norm_exp]
      have : (-(2 * π * I * ((x : ℂ) + ((-η : ℝ) : ℂ) * I))).re = -(4 * π ^ 2 / 3 / T) := by
        simp; rw [hηd]; field_simp; ring
      rw [this]; apply n77_aa3_exp_le_half
      rw [le_div_iff₀ hT]; nlinarith [Real.pi_gt_three]
  have hcF : ∀ (α : ℝ) (x : ℝ), ContinuousAt (n77_aa3_F m ζ t z α)
      ((x : ℂ) + ((-η : ℝ) : ℂ) * I) := fun α x ↦
    ((n77_aa3_F_diff hodd hζ.pow_eq_one ht z α).differentiableAt
      ((n76_isOpen_strip m t).mem_nhds (hstrip x))).continuousAt
  set k : ℂ → ℂ := fun y ↦ cexp (-(2 * π * I * y)) with hkd
  have hk1 : ∀ x : ℝ, 1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) ≠ 0 := fun x h ↦ by
    have h1 : k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) = 1 := by linear_combination -h
    have := hwM x
    rw [show cexp (-(2 * π * I * ((x : ℂ) + ((-η : ℝ) : ℂ) * I))) =
      k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) from rfl, h1, norm_one] at this
    norm_num at this
  have hi1 : Integrable fun x : ℝ ↦ n77_aa3_F m ζ t z (-(1 / 2)) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) :=
    n77_aa1_integrable_line (K := Cd') (fun x ↦ hcF _ x)
      (fun x ↦ by simpa using hCd' _ (hline x))
  have hi2 : Integrable fun x : ℝ ↦ n77_aa3_F m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) *
      (k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) ^ 2 / (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I))) := by
    refine n77_aa1_integrable_line (K := Cd) (g := fun y ↦ n77_aa3_F m ζ t z (1 / 2) y *
      (k y ^ 2 / (1 - k y))) (fun x ↦ ?_) (fun x ↦ ?_)
    · refine (hcF _ x).mul (ContinuousAt.div (by fun_prop) (by fun_prop) (hk1 x))
    · beta_reduce
      rw [norm_mul]
      have hk := (n77_aa3_ker_le (hwM x)).2
      have hk' : ‖k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) ^ 2 /
          (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I))‖ ≤ 1 := by
        refine hk.trans ?_
        have := hwM x
        have h0 := norm_nonneg (cexp (-(2 * π * I * ((x : ℂ) + ((-η : ℝ) : ℂ) * I))))
        nlinarith
      have hF := hCd _ (hline x)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hF
      have hC0 : 0 ≤ Cd / (1 + x ^ 2) := (norm_nonneg _).trans hF
      calc _ ≤ Cd / (1 + x ^ 2) * 1 := mul_le_mul hF hk' (norm_nonneg _) hC0
        _ = _ := mul_one _
  -- the split of `I₋`
  have hsplit : (∫ x : ℝ, n77_aa3_F m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) *
      (k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) / (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I)))) =
      (∫ x : ℝ, n77_aa3_F m ζ t z (-(1 / 2)) ((x : ℂ) + ((-η : ℝ) : ℂ) * I)) +
      ∫ x : ℝ, n77_aa3_F m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) *
        (k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) ^ 2 / (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I))) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    have h1 := hk1 x
    have hs := n77_aa3_F_shift m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I)
    rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2) by norm_num] at hs
    rw [← hs]
    change _ = _ * k _ + _
    field_simp
    ring
  -- the remainder `R = I₊ + I₋⁽²⁾`
  set Ip := ∫ x : ℝ, n77_aa3_F m ζ t z (1 / 2) (x + ((2 * π / 3 / T : ℝ) : ℂ) * I) *
    (cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / T : ℝ) : ℂ) * I)) /
      (1 - cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / T : ℝ) : ℂ) * I))))
  set Im2 := ∫ x : ℝ, n77_aa3_F m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) *
    (k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) ^ 2 / (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I)))
  have hΦp : (z10_V (1 / 2) n44_Xh).re = -(π ^ 2 / 3) := by
    rw [n77_aa1_V_half]; simp; norm_cast
  have hR : ‖Ip + Im2‖ ≤ 2 * K * Real.exp ((-(π ^ 2 / 3) - g) / T) * √(8 * π / T) := by
    refine (norm_add_le _ _).trans ?_
    have e1 : (-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (1 / 2 + 1 / 2)) = -(π ^ 2 / 3) - g := by
      rw [hgd]; ring
    have e2 : (-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (3 / 2 - 1 / 2)) = -(π ^ 2 / 3) - g := by
      rw [hgd]; ring
    rw [e1] at hP; rw [e2] at hM2
    have : ‖Im2‖ ≤ K * Real.exp ((-(π ^ 2 / 3) - g) / T) * √(8 * π / T) := hM2
    linarith
  have hRP := n77_aa3_ratio hT hT1 hg hβpn0 (by positivity : (0 : ℝ) ≤ 2 * K) hR
  set Pp := ((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / βp) ^ (1 / 2 : ℂ) *
    cexp (z10_V (1 / 2) n44_Xh / ((T : ℝ) : ℂ)) with hPpd
  have hPpn : ‖Pp‖ = T⁻¹ * √(2 * π * T / ‖βp‖) * Real.exp (-(π ^ 2 / 3) / T) := by
    rw [hPpd, n77_aa3_norm_pref hT hβp0, hΦp]
  have hPp0 : Pp ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hPpn
    have : 0 < T⁻¹ * √(2 * π * T / ‖βp‖) * Real.exp (-(π ^ 2 / 3) / T) := by
      have := Real.sqrt_pos.2 (show 0 < 2 * π * T / ‖βp‖ by positivity)
      positivity
    linarith
  rw [← hPpn] at hRP
  refine ⟨e₀ + (Ip + Im2) / Pp, e₁, ?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div]
    have h1 : ‖e₀‖ ≤ |C₀| * T := he₀.trans (by gcongr; exact le_abs_self _)
    have : (|C₀| + |C₁| + 8 * (2 * K) * √‖βp‖ / g ^ 2) * (m : ℝ) ^ 2 * t =
        |C₀| * T + |C₁| * T + 8 * (2 * K) * √‖βp‖ / g ^ 2 * T := by rw [hTd]; ring
    rw [this]
    have : 0 ≤ |C₁| * T := by positivity
    linarith
  · have h1 : ‖e₁‖ ≤ |C₁| * T := he₁.trans (by gcongr; exact le_abs_self _)
    have : (|C₀| + |C₁| + 8 * (2 * K) * √‖βp‖ / g ^ 2) * (m : ℝ) ^ 2 * t =
        |C₀| * T + |C₁| * T + 8 * (2 * K) * √‖βp‖ / g ^ 2 * T := by rw [hTd]; ring
    rw [this]
    have : 0 ≤ |C₀| * T := by positivity
    have : 0 ≤ 8 * (2 * K) * √‖βp‖ / g ^ 2 * T := by positivity
    linarith
  · -- the main identity
    have hηl : ((-n44_Xh).im / T) = -η := by rw [neg_im, hXi, hηd, neg_div]
    rw [hηl] at hI₁
    have hD' : Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        Pp * (z10_aS m ζ z n44_Xh 0 + e₀) + Ip +
          (∫ x : ℝ, n77_aa3_F m ζ t z (1 / 2) ((x : ℂ) + ((-η : ℝ) : ℂ) * I) *
            (k ((x : ℂ) + ((-η : ℝ) : ℂ) * I) / (1 - k ((x : ℂ) + ((-η : ℝ) : ℂ) * I)))) := by
      rw [hD, hI₀]
    rw [hD', hsplit, hI₁]
    -- the two prefactors
    have hVm : z10_V (-(1 / 2)) (-n44_Xh) =
        -((π : ℂ) ^ 2 / 3) + ((-Cl2 (π / 3) : ℝ) : ℂ) * I := by
      rw [n77_aa1_V_neg_half]; push_cast; ring
    have hPp : Pp = ((√(2 * π / (T * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / T) : ℝ) : ℂ) *
        cexp (((Cl2 (π / 3) / T + π / 12 : ℝ) : ℂ) * I) := by
      rw [hPpd, hβp, n77_aa1_V_half, n77_aa3_P_polar hT (by
        rw [abs_lt]; constructor <;> linarith [Real.pi_pos])]
      congr 3; ring
    have hPm : ((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / -z8_U2 (-n44_Xh)) ^ (1 / 2 : ℂ) *
        cexp (z10_V (-(1 / 2)) (-n44_Xh) / ((T : ℝ) : ℂ)) =
        ((√(2 * π / (T * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / T) : ℝ) : ℂ) *
          cexp (((-(Cl2 (π / 3) / T) - π / 12 : ℝ) : ℂ) * I) := by
      rw [hβm, hVm, n77_aa3_P_polar hT (by
        rw [abs_lt]; constructor <;> linarith [Real.pi_pos])]
      congr 3; ring
    -- the two amplitudes
    have hSp : z10_aS m ζ z n44_Xh 0 = zf_g m ζ (cexp (-(2 * π * I / (3 * m)))) *
        zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 := by
      have h := n77_aa3_sum_a0 hodd hζ z (X := n44_Xh) (by rw [hXr])
        (by rw [hXi, abs_of_pos (by positivity)]; linarith)
      have e : -n44_Xh / (m : ℂ) = -(2 * π * I / (3 * m)) := by
        rw [n44_Xh]; push_cast; ring
      rw [e] at h
      rw [← h, z10_aS]; simp
    have hSm : z10_aS m ζ z (-n44_Xh) 0 = zf_g m ζ (cexp (2 * π * I / (3 * m))) *
        zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 := by
      have h := n77_aa3_sum_a0 hodd hζ z (X := -n44_Xh) (by rw [neg_re, hXr, neg_zero])
        (by rw [neg_im, abs_neg, hXi, abs_of_pos (by positivity)]; linarith)
      have e : -(-n44_Xh) / (m : ℂ) = 2 * π * I / (3 * m) := by
        rw [n44_Xh]; push_cast; ring
      rw [e] at h
      rw [← h, z10_aS]; simp
    rw [hPm, hSp, hSm]
    rw [n77_aa3_absorb_eq hPp0, hPp]
    ring

end MockTheta.N77
