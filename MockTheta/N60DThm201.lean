module

public import MockTheta.N60DArcs
import Mathlib.Tactic

/-!
# v192: Theorem 201 and Corollary 52, the coefficients of `θ₄·𝒪`

`c(n) = Σ_j (−1)ʲOE(n − j²)` (`MockTheta.N55.n55_c`) satisfies, for every `J`,

  `c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_j𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}e^{√(Vn)})`.

By `MockTheta.N60.n60d_split` and `n60d_arc_minus` only the arc at `q = −1` matters, where the
integrand is `θ₃(e^{−τ})g_i(τ)e^{nτ}`, `τ = t(1 + iσ)`, `t = t_n`. For `σ ≤ 0`,
`|θ₃| ≤ 4√π t^{−1/2}` and Lemma P189 (b) give `O(t^{−5/2}e^{3V/(8t)})`. For `σ ≥ 0`,
`θ₃ = √π τ^{−1/2}(1 + ϑ)`, `|ϑ| ≤ 3e^{−π²/(16t)}` (Lemma P198), and Lemma P192 (a) give
`θ₃g_ie^{nτ} = √π(2/√3)^{1/2}e^{A₁/τ+nτ}τ^{−1/2}(Σ_{j<J} b_jτ^j + ε′)`, `|ε′| ≤ Ct^J`, so the
difference with the model `√π(2/√3)^{1/2}Σ b_je^{A₁/τ+nτ}τ^{j−1/2}` integrates to
`O(t^Je^{V/(2t)})`. The model terms are the `𝔅^{½}_j(A₁, n)` up to `O(e^{0.7422√(Vn)})`
(Lemma P199 (b)).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N60

open MockTheta.V189 MockTheta.V210

/-! ### `θ₃` on the segment -/

/-- `(π/τ)^{1/2} = √π·τ^{−1/2}` for `Re τ > 0`. -/
lemma n60d_pi_div_cpow {τ : ℂ} (hτ : 0 < τ.re) :
    ((π : ℂ) / τ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have harg : |τ.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hτ)
  have harg' : |(τ⁻¹).arg| < π / 2 := by
    rw [Complex.arg_inv]; split_ifs with h
    · exfalso; rw [h] at harg; rw [abs_of_pos Real.pi_pos] at harg; linarith [Real.pi_pos]
    · rwa [abs_neg]
  have hπ : ((π : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg Real.pi_pos.le
  rw [div_eq_mul_inv, mul_cpow (by
    rw [hπ, zero_add]; constructor <;> linarith [abs_lt.1 harg', Real.pi_pos]),
    inv_cpow _ _ (by intro h; rw [h, abs_of_pos Real.pi_pos] at harg; linarith [Real.pi_pos]),
    ← cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  push_cast; rfl

lemma n60d_line_re {t σ : ℝ} (ht : 0 < t) : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht

lemma n60d_sigma_sq {σ : ℝ} (hσ : |σ| ≤ √15) : σ ^ 2 ≤ 15 := by
  have := sq_abs σ ▸ pow_le_pow_left₀ (abs_nonneg σ) hσ 2
  rwa [Real.sq_sqrt (by norm_num)] at this

/-- Lemma P198 on the segment: `θ₃(e^{−τ}) = √πτ^{−1/2}(1 + ϑ)`, `|ϑ| ≤ 3e^{−π²/(16t)}`. -/
lemma n60d_theta3_expand {t σ : ℝ} (ht : 0 < t) (ht16 : t ≤ 1 / 16) (hσ : |σ| ≤ √15) :
    ∃ ϑ : ℂ, N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) =
      ((√π : ℝ) : ℂ) * ((t : ℂ) * (1 + σ * I)) ^ (-(1 / 2 : ℂ)) * (1 + ϑ) ∧
      ‖ϑ‖ ≤ 3 * Real.exp (-(π ^ 2 / 16 / t)) := by
  have hre := n60d_line_re (σ := σ) ht
  obtain ⟨-, -, hP, hy⟩ := N26.n26_lemmaP198 hre
  have hy' := hy t σ ht (by ring)
  have hσ2 := n60d_sigma_sq hσ
  have hy16 : 1 / (16 * t) ≤ (1 / ((t : ℂ) * (1 + σ * I))).re := by
    rw [hy']; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hy1 : 1 ≤ (1 / ((t : ℂ) * (1 + σ * I))).re :=
    le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hy16
  obtain ⟨⟨ϑ, h3, hϑ⟩, -⟩ := hP hy1
  refine ⟨ϑ, by rw [h3, n60d_pi_div_cpow hre], hϑ.trans ?_⟩
  gcongr
  rw [show π ^ 2 / 16 / t = π ^ 2 * (1 / (16 * t)) by field_simp]
  gcongr

/-- `|θ₃(e^{−τ})| ≤ 4√π·t^{−1/2}` on the segment. -/
lemma n60d_theta3_line_le {t σ : ℝ} (ht : 0 < t) (ht16 : t ≤ 1 / 16) (hσ : |σ| ≤ √15) :
    ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ ≤ 4 * √π / √t := by
  obtain ⟨ϑ, h, hϑ⟩ := n60d_theta3_expand ht ht16 hσ
  have hnorm : t ≤ ‖(t : ℂ) * (1 + σ * I)‖ := by
    have := Complex.re_le_norm ((t : ℂ) * (1 + σ * I)); simpa using this
  rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_cpow_neg_half]
  have h1 : (√‖(t : ℂ) * (1 + σ * I)‖)⁻¹ ≤ (√t)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt hnorm)
  have h2 : ‖1 + ϑ‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    have : Real.exp (-(π ^ 2 / 16 / t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < π ^ 2 / 16 / t := by positivity
      linarith)
    simp only [norm_one]; linarith
  calc √π * (√‖(t : ℂ) * (1 + σ * I)‖)⁻¹ * ‖1 + ϑ‖ ≤ √π * (√t)⁻¹ * 4 := by gcongr
    _ = 4 * √π / √t := by ring

/-! ### The segment at `q = −1` against the model -/

/-- `(2/√3)^{1/2}`. -/
def n60d_s : ℝ := √(2 / √3)

lemma n60d_s_pos : 0 < n60d_s := Real.sqrt_pos.2 (by positivity)

/-- The integrand at `q = −1` minus the model `√π(2/√3)^{1/2}Σ_{j<J} b_je^{A₁/τ+nτ}τ^{j−1/2}`. -/
def n60d_D3 (J : ℕ) (t : ℝ) (n : ℕ) (σ : ℝ) : ℂ :=
  n60d_G3 t n σ - ((√π : ℝ) : ℂ) * (n60d_s : ℂ) *
    ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j ((t : ℂ) * (1 + σ * I))

lemma n60d_continuous_g_line (n : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
  have h := n60d_continuous_g_vert AV n j ht
  have e : (fun σ : ℝ ↦ n60d_g AV n j ((t : ℂ) * (1 + σ * I))) =
      (fun y : ℝ ↦ n60d_g AV n j (t + y * I)) ∘ (fun σ : ℝ ↦ t * σ) := by
    funext σ; simp only [Function.comp]; congr 1; push_cast; ring
  rw [e]; exact h.comp (by fun_prop)

lemma n60d_continuous_D3 (J : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n60d_D3 J t n) :=
  (n60d_continuous_G3 ht n).sub (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (n60d_continuous_g_line n j ht)))

lemma n60d_cpow_split {τ : ℂ} (hτ : τ ≠ 0) (j : ℕ) :
    τ ^ ((j : ℂ) - 1 / 2) = τ ^ j * τ ^ (-(1 / 2 : ℂ)) := by
  rw [sub_eq_add_neg, cpow_add _ _ hτ, cpow_natCast]

/-- The segment at `q = −1` against the model: `O(t^Je^{V/(2t)})`. -/
lemma n60d_seg3_bound (J : ℕ) : ∃ K, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 20 → ∀ n : ℕ,
    (n : ℝ) * t ^ 2 = Vcl / 4 →
    ‖∫ σ in (-lamB)..0, n60d_G3 t n σ‖ + ‖∫ σ in (0 : ℝ)..lamB, n60d_D3 J t n σ‖ ≤
      K * t ^ J * Real.exp (Vcl / (2 * t)) := by
  obtain ⟨Cb, hCb⟩ := V189.lemmaP189_b
  obtain ⟨Ca, hCa⟩ := V190.lemmaP192_a J
  have hV1 := Vcl_ge
  have hV : (0 : ℝ) < Vcl := by linarith
  have h15 : (2 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have h15' : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl : lamB = √15 := rfl
  set s : ℝ := n60d_s
  have hs : 0 < s := n60d_s_pos
  set SB := ∑ j ∈ Finset.range J, ‖V190.bP j‖
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
  set K1 := |Ca| + 3 * J.factorial * 2 ^ J * (SB + |Ca|)
  set Kn := 4 * √π * |Cb| * ((J + 3).factorial * 8 ^ (J + 3)) * 4
  set Kp := √π * s * K1 * √(64 * π / Vcl)
  refine ⟨Kn + Kp, by positivity, fun t ht ht20 n hn ↦ ?_⟩
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have ht1 : t ≤ 1 := by linarith
  have ht16 : t ≤ 1 / 16 := by linarith
  have hsqt : 0 < √t := Real.sqrt_pos.2 ht
  have hsqt1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  -- `σ ≤ 0`
  have hneg : ‖∫ σ in (-lamB)..0, n60d_G3 t n σ‖ ≤ Kn * t ^ J * Real.exp (Vcl / (2 * t)) := by
    have hb : ∀ σ ∈ Ι (-lamB) 0, ‖n60d_G3 t n σ‖ ≤
        4 * √π * |Cb| / (t ^ 2 * √t) * Real.exp (3 * Vcl / (8 * t)) := by
      intro σ hσ
      rw [uIoc_of_le (by rw [hl]; linarith)] at hσ
      have hσ1 : -√15 ≤ σ := by have := hσ.1; rw [hl] at this; linarith
      have hσa : |σ| ≤ √15 := abs_le.2 ⟨hσ1, by linarith [hσ.2]⟩
      rw [n60d_G3, norm_mul, norm_mul, Complex.norm_exp]
      have hre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = Vcl / (4 * t) := by
        rw [← hnt]; simp
      rw [hre]
      have h3 := n60d_theta3_line_le ht ht16 hσa
      have hg := (hCb t σ ht (by linarith) hσ1 hσ.2).trans
        (by gcongr; exact le_abs_self Cb : Cb / t ^ 2 * Real.exp (Vcl / (8 * t)) ≤
          |Cb| / t ^ 2 * Real.exp (Vcl / (8 * t)))
      calc ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ *
            (‖gc I ((t : ℂ) * (1 + σ * I))‖ * Real.exp (Vcl / (4 * t)))
          ≤ 4 * √π / √t * (|Cb| / t ^ 2 * Real.exp (Vcl / (8 * t)) *
              Real.exp (Vcl / (4 * t))) := by gcongr
        _ = _ := by
            rw [mul_assoc (|Cb| / t ^ 2), ← Real.exp_add]
            rw [show Vcl / (8 * t) + Vcl / (4 * t) = 3 * Vcl / (8 * t) by field_simp; ring]
            field_simp
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [show (0 : ℝ) - -lamB = lamB by ring, abs_of_pos (a := lamB) (by rw [hl]; positivity)]
    have he := V190.expNeg_le (c := Vcl / 8) (T := t) (by positivity) ht (J + 3)
    have e1 : Real.exp (3 * Vcl / (8 * t)) =
        Real.exp (-(Vcl / 8 / t)) * Real.exp (Vcl / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hl4 : lamB ≤ 4 := by rw [hl]; exact h15'
    have h8 : t / (Vcl / 8) ≤ 8 * t := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hK0 : 0 ≤ 4 * √π * |Cb| := by positivity
    calc 4 * √π * |Cb| / (t ^ 2 * √t) * Real.exp (3 * Vcl / (8 * t)) * lamB
        ≤ 4 * √π * |Cb| / (t ^ 2 * √t) * ((J + 3).factorial * (8 * t) ^ (J + 3) *
            Real.exp (Vcl / (2 * t))) * 4 := by
          rw [e1]
          gcongr <;> first | exact hl4 | (rw [hl]; positivity) | exact he.trans (by gcongr)
      _ = Kn * t ^ J * (t / √t) * Real.exp (Vcl / (2 * t)) := by
          simp only [Kn]; field_simp; ring
      _ ≤ Kn * t ^ J * 1 * Real.exp (Vcl / (2 * t)) := by
          have : 0 ≤ Kn := by simp only [Kn]; positivity
          gcongr
          rw [div_le_one hsqt]
          calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
            _ ≤ √t * 1 := by gcongr
            _ = √t := mul_one _
      _ = _ := by ring
  -- `σ ≥ 0`
  have hpos : ‖∫ σ in (0 : ℝ)..lamB, n60d_D3 J t n σ‖ ≤
      Kp * t ^ J * Real.exp (Vcl / (2 * t)) := by
    set c := Vcl / (64 * t)
    have hc : 0 < c := by positivity
    set g : ℝ → ℝ := fun σ ↦ √π * s * K1 * t ^ J / √t * Real.exp (Vcl / (2 * t)) *
      Real.exp (-c * (σ - 1) ^ 2)
    have hb : ∀ σ ∈ Ioc (0 : ℝ) lamB, ‖n60d_D3 J t n σ‖ ≤ g σ := by
      intro σ hσ
      have hσ2 : σ ≤ √15 := hσ.2
      have hσa : |σ| ≤ √15 := by rw [abs_of_pos hσ.1]; exact hσ2
      have hσsq := n60d_sigma_sq hσa
      obtain ⟨ε, hε, he⟩ := hCa t σ ht ht20 hσ.1.le hσ2
      obtain ⟨ϑ, hθ, hϑ⟩ := n60d_theta3_expand ht ht16 hσa
      set τ : ℂ := (t : ℂ) * (1 + σ * I)
      have hτ0 : τ ≠ 0 := fun h ↦ by
        have := n60d_line_re (σ := σ) ht; rw [show (t : ℂ) * (1 + σ * I) = τ from rfl, h] at this
        simp at this
      set P := ∑ j ∈ Finset.range J, V190.bP j * τ ^ j
      have hsum : ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j τ =
          cexp (AV / τ + n * τ) * τ ^ (-(1 / 2 : ℂ)) * P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [n60d_g, n60d_cpow_split hτ0]; push_cast; ring
      have hD : n60d_D3 J t n σ = ((√π : ℝ) : ℂ) * (s : ℂ) * cexp (AV / τ + n * τ) *
          τ ^ (-(1 / 2 : ℂ)) * (ε + ϑ * (P + ε)) := by
        have he' : gc I τ = cexp (I * Vcl / (2 * τ)) * ((s : ℂ) * (P + ε)) := he
        rw [n60d_D3, n60d_G3, hθ, he', hsum, AV_div, Complex.exp_add]
        push_cast; ring
      have hτ1 : ‖τ‖ ≤ 1 := (norm_line_le ht hσa).trans (by linarith)
      have hP : ‖P‖ ≤ SB := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hτ1)
      have hε' : ‖ε‖ ≤ |Ca| * t ^ J := hε.trans (by gcongr; exact le_abs_self Ca)
      have htJ : t ^ J ≤ 1 := pow_le_one₀ ht.le ht1
      have hε1 : ‖ε‖ ≤ |Ca| := hε'.trans (mul_le_of_le_one_right (abs_nonneg _) htJ)
      have hϑ' : ‖ϑ‖ ≤ 3 * J.factorial * 2 ^ J * t ^ J := by
        refine hϑ.trans ?_
        have h1 := V190.expNeg_le (c := π ^ 2 / 16) (T := t) (by positivity) ht J
        have h2 : t / (π ^ 2 / 16) ≤ 2 * t := by
          have : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        calc 3 * Real.exp (-(π ^ 2 / 16 / t)) ≤ 3 * (J.factorial * (2 * t) ^ J) := by
              gcongr; exact h1.trans (by gcongr)
          _ = _ := by rw [mul_pow]; ring
      have hin : ‖ε + ϑ * (P + ε)‖ ≤ K1 * t ^ J := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have : ‖P + ε‖ ≤ SB + |Ca| := (norm_add_le _ _).trans (add_le_add hP hε1)
        calc ‖ε‖ + ‖ϑ‖ * ‖P + ε‖ ≤ |Ca| * t ^ J +
              3 * J.factorial * 2 ^ J * t ^ J * (SB + |Ca|) := by gcongr
          _ = K1 * t ^ J := by simp only [K1]; ring
      have hnorm : t ≤ ‖τ‖ := by
        have := Complex.re_le_norm τ; simpa [τ] using this
      have hpow : ‖τ ^ (-(1 / 2 : ℂ))‖ ≤ 1 / √t := by
        rw [norm_cpow_neg_half, one_div]
        exact inv_anti₀ hsqt (Real.sqrt_le_sqrt hnorm)
      have hexp : ‖cexp (AV / τ + n * τ)‖ ≤ Real.exp (Vcl / (2 * t) - c * (σ - 1) ^ 2) := by
        rw [Complex.norm_exp, add_re, AV_div, re_IV_div ht]
        have h3 : ((n : ℂ) * τ).re = Vcl / (4 * t) := by rw [← hnt]; simp [τ]
        rw [h3]
        exact Real.exp_le_exp.2 (expo_seg ht hσsq)
      rw [hD, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hs.le]
      calc √π * s * ‖cexp (AV / τ + n * τ)‖ * ‖τ ^ (-(1 / 2 : ℂ))‖ * ‖ε + ϑ * (P + ε)‖
          ≤ √π * s * Real.exp (Vcl / (2 * t) - c * (σ - 1) ^ 2) * (1 / √t) * (K1 * t ^ J) := by
            gcongr
        _ = g σ := by
            simp only [g]; rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have hgc : Continuous g := by simp only [g]; fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le (by rw [hl]; positivity)
      (ae_of_all _ hb) (hgc.intervalIntegrable _ _)).trans ?_
    have hG := gauss_shift hc (L := lamB) (by rw [hl]; positivity)
    rw [show (fun σ ↦ g σ) = fun σ ↦ (√π * s * K1 * t ^ J / √t * Real.exp (Vcl / (2 * t))) *
      Real.exp (-c * (σ - 1) ^ 2) from rfl, intervalIntegral.integral_const_mul]
    have hsq : √(π / c) = √(64 * π / Vcl) * √t := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; simp only [c]; field_simp
    have hK10 : 0 ≤ K1 := by simp only [K1]; positivity
    calc √π * s * K1 * t ^ J / √t * Real.exp (Vcl / (2 * t)) *
          ∫ σ in (0 : ℝ)..lamB, Real.exp (-c * (σ - 1) ^ 2)
        ≤ √π * s * K1 * t ^ J / √t * Real.exp (Vcl / (2 * t)) * √(π / c) := by gcongr
      _ = Kp * t ^ J * Real.exp (Vcl / (2 * t)) := by
          rw [hsq]; simp only [Kp]; field_simp
  calc _ ≤ Kn * t ^ J * Real.exp (Vcl / (2 * t)) + Kp * t ^ J * Real.exp (Vcl / (2 * t)) :=
        add_le_add hneg hpos
    _ = _ := by ring

/-! ### Theorem 201 -/

lemma n60d_pow_le_rpow {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (hxn : x ≤ 1 / √n) (J : ℕ) :
    x ^ (J + 1) ≤ n ^ (-((J : ℝ) + 1) / 2) := by
  have e2 : 1 / √n = n ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn.le, one_div]
  calc x ^ (J + 1) ≤ (1 / √n) ^ (J + 1) := by gcongr
    _ = n ^ (-((J : ℝ) + 1) / 2) := by
        rw [e2, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]; push_cast; ring_nf

/-- `t^{−3/2}e^{0.1/t + nt} ≤ 40200·e^{0.72√(Vn)}` at `t = t_n`. -/
lemma n60d_arc_one_absorb {t x : ℝ} (ht : 0 < t) (hxt : x = Vcl / (2 * t)) :
    1 / (t * √t) * Real.exp (0.1 / t + Vcl / (4 * t)) ≤ 40200 * Real.exp (0.72 * x) := by
  have hV1 := Vcl_ge
  have hV : (0 : ℝ) < Vcl := by linarith
  have hx0 : 0 < x := by rw [hxt]; positivity
  have h1t : 1 / t ≤ 2 * x := by
    rw [hxt, show 2 * (Vcl / (2 * t)) = Vcl / t by field_simp]
    exact div_le_div_of_nonneg_right hV1 ht.le
  have hinv := n60d_inv_sqrt_le (x := x) ht (by norm_num : (0 : ℝ) < 0.01) h1t
  have h2 : 1 / t ≤ 200 * Real.exp (0.01 * x) := by
    have := Real.add_one_le_exp (0.01 * x)
    linarith
  have hE : 0.1 / t + Vcl / (4 * t) ≤ 0.7 * x := by
    rw [hxt, div_add_div _ _ ht.ne' (by positivity), div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  calc 1 / (t * √t) * Real.exp (0.1 / t + Vcl / (4 * t))
      = (1 / t) * (1 / √t) * Real.exp (0.1 / t + Vcl / (4 * t)) := by field_simp
    _ ≤ (200 * Real.exp (0.01 * x)) * ((1 + 2 / 0.01) * Real.exp (0.01 * x)) *
          Real.exp (0.7 * x) := by gcongr
    _ = 40200 * Real.exp (0.72 * x) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

/-- **Theorem 201** for every `J`:
`|c(n) − (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_j𝔅^{½}_j(A₁, n)]| ≤ Cn^{−(J+1)/2}e^{√(Vn)}`. -/
theorem n60d_thm201 (J : ℕ) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
        ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re| ≤
      C * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n)) := by
  choose Cj Nj hj using n60d_p199_b
  obtain ⟨K1, hK10, hK1⟩ := n60d_arc_one_bound
  obtain ⟨Ks, hKs0, hKs⟩ := n60d_seg3_bound J
  set p : ℝ := -((J : ℝ) + 1) / 2 with hpdef
  obtain ⟨Ca, hCa0, hCa⟩ := rpow_le_exp_sqrt (δ := 1 - 0.92) (by norm_num) (-p)
  obtain ⟨Cb, hCb0, hCb⟩ := rpow_le_exp_sqrt (δ := 1 - 0.7422) (by norm_num) (-p)
  obtain ⟨Cc, hCc0, hCc⟩ := rpow_le_exp_sqrt (δ := 1 - 0.72) (by norm_num) (-p)
  set s : ℝ := n60d_s
  have hs : 0 < s := n60d_s_pos
  set S := ∑ j ∈ Finset.range J, ‖V190.bP j‖ * |Cj j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hV1 := Vcl_ge
  have hV2 := Vcl_le
  have hV : (0 : ℝ) < Vcl := by linarith
  refine ⟨16 * Ca + K1 * 40200 * Cc + 2 * (Ks + √π * s * S * Cb),
    1e60 + ∑ j ∈ Finset.range J, |Nj j|, fun n hn ↦ ?_⟩
  have hNS : 0 ≤ ∑ j ∈ Finset.range J, |Nj j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn60 : (1e60 : ℝ) ≤ n := by linarith
  have hnj : ∀ j ∈ Finset.range J, Nj j ≤ n := fun j hj ↦ by
    have := Finset.single_le_sum (f := fun j ↦ |Nj j|) (fun _ _ ↦ abs_nonneg _) hj
    linarith [le_abs_self (Nj j)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  set t := tn Vcl n with htdef
  have ht : 0 < t := tn_pos hV hn0
  have ht20 : t ≤ 1 / 20 := tn_le_twentieth (by linarith)
  have ht16 : t ≤ 1 / 16 := by linarith
  have ht4 : t ≤ 1 / 4 := by linarith
  have htn : (n : ℝ) * t ^ 2 = Vcl / 4 := tn_sq hV hn0
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have h15 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have htπ : 2 * √15 * t ≤ π := by nlinarith [Real.pi_gt_three]
  have hsq : √(n : ℝ) ≤ √(Vcl * n) := Real.sqrt_le_sqrt (by nlinarith)
  set x := √(Vcl * (n : ℝ))
  have hxt : x = Vcl / (2 * t) := sqrt_Vn hV hn0
  have hnp : 0 ≤ (n : ℝ) ^ p := (Real.rpow_pos_of_pos hn0 p).le
  -- the pieces
  set Ap := ∫ θ in (-(lamB * t))..(lamB * t), n60d_F t n θ
  set X := ∫ σ in (-lamB)..lamB, n60d_G3 t n σ
  have hsplit := n60d_split (n := n) ht ht4 htπ
  rw [n60d_arc_minus ht n] at hsplit
  have hrest := n60d_rest_bound hn60
  rw [← htdef] at hrest
  -- the segment
  have hG := n60d_continuous_G3 ht n
  have hD := n60d_continuous_D3 J ht n
  have hgj : ∀ j, IntervalIntegrable (fun σ : ℝ ↦ n60d_g AV n j ((t : ℂ) * (1 + σ * I)))
      volume 0 lamB := fun j ↦ (n60d_continuous_g_line n j ht).intervalIntegrable _ _
  have hX : X = (∫ σ in (-lamB)..0, n60d_G3 t n σ) + (∫ σ in (0 : ℝ)..lamB, n60d_D3 J t n σ) +
      ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j *
        ∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
    have hsum : IntervalIntegrable (fun σ : ℝ ↦ ((√π : ℝ) : ℂ) * (s : ℂ) *
        ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j ((t : ℂ) * (1 + σ * I))) volume 0 lamB :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (n60d_continuous_g_line n j ht))).intervalIntegrable _ _
    have e1 : ∫ σ in (0 : ℝ)..lamB, n60d_G3 t n σ = (∫ σ in (0 : ℝ)..lamB, n60d_D3 J t n σ) +
        ∫ σ in (0 : ℝ)..lamB, ((√π : ℝ) : ℂ) * (s : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
      rw [← intervalIntegral.integral_add (hD.intervalIntegrable _ _) hsum]
      congr 1; funext σ; simp only [n60d_D3, s]; ring
    simp only [X]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ 0)
      (hG.intervalIntegrable 0 _), e1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j _ ↦ (hgj j).const_mul _]
    simp only [intervalIntegral.integral_const_mul]
    ring
  set Ej : ℕ → ℂ := fun j ↦ ((t / (2 * π) : ℝ) : ℂ) *
    (∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) - n60d_B AV n j
  have hEj : ∀ j ∈ Finset.range J, ‖Ej j‖ ≤ |Cj j| * Real.exp (0.7422 * x) := fun j hj' ↦
    (hj j n (hnj j hj')).trans (by gcongr; exact le_abs_self _)
  set Y := (∫ σ in (-lamB)..0, n60d_G3 t n σ) + ∫ σ in (0 : ℝ)..lamB, n60d_D3 J t n σ
  have hkey : ((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) - (1 + I) * ((√π : ℝ) : ℂ) * (s : ℂ) *
      ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j =
      (1 + I) * (((t / (2 * π) : ℝ) : ℂ) * Y +
        ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ej j) := by
    have e : ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ej j =
        ((t / (2 * π) : ℝ) : ℂ) * (((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j *
          ∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) -
        ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j := by
      simp only [Ej]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hX, e]; simp only [Y]; ring
  have hY : ‖Y‖ ≤ Ks * t ^ J * Real.exp x := by
    rw [hxt]; exact (norm_add_le _ _).trans (hKs t ht ht20 n htn)
  have hW : ‖((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) - (1 + I) * ((√π : ℝ) : ℂ) * (s : ℂ) *
      ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j‖ ≤
      2 * (Ks * (n : ℝ) ^ p * Real.exp x + √π * s * S * Cb * (n : ℝ) ^ p * Real.exp x) := by
    rw [hkey, norm_mul]
    have h1I : ‖(1 : ℂ) + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    refine mul_le_mul h1I ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      (by norm_num)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htp := n60d_pow_le_rpow ht hn0 (tn_le_inv_sqrt (by linarith) hn0) J
      calc t / (2 * π) * ‖Y‖ ≤ t / (2 * π) * (Ks * t ^ J * Real.exp x) := by gcongr
        _ ≤ t * (Ks * t ^ J * Real.exp x) := by
            gcongr
            exact div_le_self ht.le (by nlinarith [Real.pi_gt_three])
        _ = Ks * t ^ (J + 1) * Real.exp x := by ring
        _ ≤ Ks * (n : ℝ) ^ p * Real.exp x := by gcongr
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hs.le]
      have h74 := absorb_exp (a := 0.7422) hn1 hsq (by norm_num) (hCb n hn1)
      have hsum : ‖∑ j ∈ Finset.range J, V190.bP j * Ej j‖ ≤ S * Real.exp (0.7422 * x) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj' ↦ ?_
        rw [norm_mul, mul_assoc]
        gcongr
        exact hEj j hj'
      calc √π * s * ‖∑ j ∈ Finset.range J, V190.bP j * Ej j‖
          ≤ √π * s * (S * (Cb * (n : ℝ) ^ p * Real.exp x)) := by
            gcongr; exact hsum.trans (by gcongr)
        _ = _ := by ring
  -- the arc at `q = 1`
  have hA : ‖(2 * π : ℂ)⁻¹ * Ap‖ ≤ K1 * 40200 * Cc * (n : ℝ) ^ p * Real.exp x := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le).trans ?_
    have h1 := hK1 n t ht ht16
    rw [hnt] at h1
    have h2 := n60d_arc_one_absorb ht hxt
    have h3 := absorb_exp (a := 0.72) hn1 hsq (by norm_num) (hCc n hn1)
    calc ‖Ap‖ ≤ K1 * (1 / (t * √t) * Real.exp (0.1 / t + Vcl / (4 * t))) := by
          refine h1.trans (le_of_eq ?_); ring
      _ ≤ K1 * (40200 * (Cc * (n : ℝ) ^ p * Real.exp x)) :=
          mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hK10
      _ = _ := by ring
  -- the rest
  have hR : 16 * Real.exp (0.92 * √(n : ℝ)) ≤ 16 * Ca * (n : ℝ) ^ p * Real.exp x := by
    have h := absorb_exp (a := 0.92) hn1 hsq (by norm_num) (hCa n hn1)
    calc 16 * Real.exp (0.92 * √(n : ℝ)) ≤ 16 * Real.exp (0.92 * x) := by gcongr
      _ ≤ 16 * (Ca * (n : ℝ) ^ p * Real.exp x) := by gcongr
      _ = _ := by ring
  -- assembling
  set M := ((1 + I) * (n60d_s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re
  have hcast : ((N55.n55_c n - (-1) ^ n * √π * M : ℝ) : ℂ) =
      ((N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (Ap + 2 * π * ((-1) ^ n *
        (((((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X)).re : ℝ) : ℂ)))) + (2 * π : ℂ)⁻¹ * Ap +
      (-1) ^ n * ((((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) - (1 + I) * ((√π : ℝ) : ℂ) *
        (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hM : ((1 + I) * ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J,
        V190.bP j * n60d_B AV n j).re = √π * M := by
      simp only [M, s]
      rw [show (1 + I) * ((√π : ℝ) : ℂ) * (n60d_s : ℂ) * ∑ j ∈ Finset.range J,
        V190.bP j * n60d_B AV n j = ((√π : ℝ) : ℂ) * ((1 + I) * (n60d_s : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j) by ring, Complex.re_ofReal_mul]
    rw [Complex.sub_re, hM]
    push_cast
    field_simp
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hpm : ‖((-1 : ℂ) ^ n * ((((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) - (1 + I) *
      ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re : ℂ))‖ =
      |(((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) - (1 + I) * ((√π : ℝ) : ℂ) * (s : ℂ) *
        ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re| := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hpm]
  have hre := (Complex.abs_re_le_norm (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * X) -
    (1 + I) * ((√π : ℝ) : ℂ) * (s : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j)).trans hW
  have hfin := add_le_add (add_le_add (hsplit.trans (hrest.trans hR)) hA) hre
  refine hfin.trans (le_of_eq ?_)
  ring

/-! ### The case `J = 1` -/

/-- `2(A₁n)^{1/2} = (1 + i)√(Vn)`. -/
lemma n60d_two_sqrt_AVn {n : ℝ} (hn : 0 < n) :
    2 * (AV * n) ^ (1 / 2 : ℂ) = (√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  set x := √(Vcl * n)
  have hx : x ^ 2 = Vcl * n := Real.sq_sqrt (by positivity)
  have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
  have e : AV * n = ((x / 2 : ℂ) * (1 + I)) ^ 2 := by
    rw [AV]
    have : (x : ℂ) ^ 2 = Vcl * n := by exact_mod_cast hx
    ring_nf; rw [Complex.I_sq, this]; push_cast; ring
  rw [e, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, sq_cpow_two_inv (by simp; positivity)]
  ring

/-- The term of `J = 1`: `√π·Re[(1 + i)(2/√3)^{1/2}b₀𝔅^{½}_0(A₁, n)] =
(2/√3)^{1/2}n^{−1/2}(cosh x cos x − sinh x sin x)`, `x = √(Vn)`. -/
lemma n60d_main_one {n : ℝ} (hn : 0 < n) :
    √π * ((1 + I) * (n60d_s : ℂ) * (V190.bP 0 * n60d_B AV n 0)).re =
      n60d_s / √n * (Real.cosh (√(Vcl * n)) * Real.cos (√(Vcl * n)) -
        Real.sinh (√(Vcl * n)) * Real.sin (√(Vcl * n))) := by
  set x := √(Vcl * n)
  rw [V190.bP_zero, one_mul, n60d_p199_c0 AV hn, n60d_two_sqrt_AVn hn, Complex.cosh_add,
    Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hπn : √(π * n) = √π * √n := Real.sqrt_mul Real.pi_pos.le n
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hn' : 0 < √n := Real.sqrt_pos.2 hn
  rw [hπn, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  field_simp
  ring

/-- `(2/√3)^{1/2}/√2 = 3^{−1/4}`. -/
lemma n60d_s_div_sqrt_two : n60d_s / √2 = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [n60d_s, ← Real.sqrt_div' _ (by norm_num), show 2 / √3 / 2 = (√3)⁻¹ by field_simp,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- **Theorem 201** for `J = 1`, in the form of the hypothesis of `N55.n55_corollary52`. -/
theorem n60d_thm201_one : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / √n ∧
    N55.n55_c n = (-1) ^ n * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / √n * Real.exp (√(Vcl * n))) *
      (Real.cos (√(Vcl * n) + π / 4) + ε) := by
  obtain ⟨C1, N1, h1⟩ := n60d_thm201 1
  have hs := n60d_s_pos
  refine ⟨2 * (|C1| + n60d_s), ⌈max N1 1⌉₊, fun n hn ↦ ?_⟩
  have hnr : max N1 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnr
  have hn0 : (0 : ℝ) < n := by linarith
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  set x := √(Vcl * n)
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsq1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hxn : √(n : ℝ) ≤ x := Real.sqrt_le_sqrt (by nlinarith [Vcl_ge])
  set a : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have ha : 0 < a := by positivity
  have hs2 : n60d_s = a * √2 := by
    rw [show a = n60d_s / √2 from n60d_s_div_sqrt_two.symm]; field_simp
  have ha2 : 1 / 2 ≤ a := by
    have h4 : a ^ 4 = 1 / 3 := by
      simp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt ha.le (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at this; norm_num at this
  set A := a / √n * Real.exp x
  have hA : 0 < A := by positivity
  set u : ℝ := (-1) ^ n
  have hu : u * u = 1 := by simp only [u]; rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; simp
  have hu1 : |u| = 1 := by simp [u]
  set ε := u * N55.n55_c n / A - Real.cos (x + π / 4)
  refine ⟨ε, ?_, ?_⟩
  swap
  · have e1 : Real.cos (x + π / 4) + ε = u * N55.n55_c n / A := by simp only [ε]; ring
    rw [e1]
    field_simp
    linear_combination (-(N55.n55_c n)) * hu
  -- the bound
  have h := h1 n ((le_max_left _ _).trans hnr)
  rw [Finset.sum_range_one, mul_assoc ((-1 : ℝ) ^ n), n60d_main_one hn0] at h
  have hpow : (n : ℝ) ^ (-(((1 : ℕ) : ℝ) + 1) / 2) = 1 / n := by
    rw [show (-(((1 : ℕ) : ℝ) + 1) / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [hpow] at h
  have hcos : Real.cos (x + π / 4) = (Real.cos x - Real.sin x) * √2 / 2 := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  set M := n60d_s / √n * (Real.cosh x * Real.cos x - Real.sinh x * Real.sin x)
  have hid : u * N55.n55_c n - A * Real.cos (x + π / 4) = u * (N55.n55_c n - u * M) +
      n60d_s / (2 * √n) * Real.exp (-x) * (Real.cos x + Real.sin x) := by
    simp only [M, A]
    rw [hcos, Real.cosh_eq, Real.sinh_eq, hs2]
    field_simp
    linear_combination (2 * (a * √2) * (Real.exp x + Real.exp (-x)) * Real.cos x / 2 -
      2 * (a * √2) * (Real.exp x - Real.exp (-x)) * Real.sin x / 2) * hu
  have hcs : |Real.cos x + Real.sin x| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (Real.abs_cos_le_one x) (Real.abs_sin_le_one x)).trans
      (by norm_num))
  have hb : |u * N55.n55_c n - A * Real.cos (x + π / 4)| ≤
      |C1| * Real.exp x / n + n60d_s * Real.exp (-x) / √n := by
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hu1, one_mul]
      exact h.trans (by rw [mul_one_div, div_mul_eq_mul_div]; gcongr; exact le_abs_self C1)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < n60d_s / (2 * √n) * Real.exp (-x))]
      calc n60d_s / (2 * √n) * Real.exp (-x) * |Real.cos x + Real.sin x|
          ≤ n60d_s / (2 * √n) * Real.exp (-x) * 2 := by gcongr
        _ = _ := by field_simp
  have hε : |ε| = |u * N55.n55_c n - A * Real.cos (x + π / 4)| / A := by
    rw [show ε = (u * N55.n55_c n - A * Real.cos (x + π / 4)) / A by
      simp only [ε]; field_simp, abs_div, abs_of_pos hA]
  rw [hε, div_le_iff₀ hA]
  refine hb.trans ?_
  have hnn : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn0.le).symm
  have hex : √(n : ℝ) ≤ Real.exp (2 * x) := by
    calc √(n : ℝ) ≤ x := hxn
      _ ≤ 2 * x + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  have hexx : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have k1 : |C1| * Real.exp x / n ≤ 2 * a * |C1| * Real.exp x / n := by
    gcongr ?_ / _
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C1) (Real.exp_pos x).le)
      (by linarith : (0 : ℝ) ≤ 2 * a - 1)]
  have k2 : n60d_s * Real.exp (-x) / √n ≤ 2 * a * n60d_s * Real.exp x / n := by
    rw [div_le_div_iff₀ hsqn hn0]
    conv_lhs => rw [hnn]
    have h2a : 1 ≤ 2 * a := by linarith
    calc n60d_s * Real.exp (-x) * (√n * √n) = n60d_s * √n * (Real.exp (-x) * √n) := by ring
      _ ≤ n60d_s * √n * (Real.exp (-x) * Real.exp (2 * x)) := by gcongr
      _ = 1 * n60d_s * Real.exp x * √n := by rw [hexx]; ring
      _ ≤ 2 * a * n60d_s * Real.exp x * √n := by gcongr
  calc |C1| * Real.exp x / n + n60d_s * Real.exp (-x) / √n
      ≤ 2 * a * |C1| * Real.exp x / n + 2 * a * n60d_s * Real.exp x / n := add_le_add k1 k2
    _ = 2 * (|C1| + n60d_s) * a * Real.exp x / (√n * √n) := by
        rw [Real.mul_self_sqrt hn0.le]; ring
    _ = 2 * (|C1| + n60d_s) / √n * A := by simp only [A]; field_simp

/-! ### The tagged statements -/

/-- **Theorem 201** of v192: for every `J ≥ 1`, as `n → ∞`, `c(n) = (−1)ⁿ√π·Re[(1 + i)·(2/√3)^{1/2}·
Σ_{j<J} b_j𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}e^{√(Vn)})`; for `J = 1`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}[cos(√(Vn) + π/4) + O(n^{−1/2})]`.

Scope: `c(n) = Σ_j (−1)ʲOE(n − j²)` is `N55.n55_c`, `V = Cl₂(π/3)` is `Vcl`, `A₁ = iV/2` is `AV`,
`b_j` are the coefficients `V190.bP` of Lemma P192 (a), and `𝔅^{½}_j(A, n)` is the series
`n60d_B` of Lemma P199; the first formula holds for every `J ∈ ℕ` with `|error| ≤ C·n^{−(J+1)/2}·
e^{√(Vn)}` for `n ≥ N`, the second in the form `∃ ε, |ε| ≤ C/√n ∧ …` of the hypothesis of
`N55.n55_corollary52`; there are no hypotheses (Lemmas P186, P187, P189, P192 are proved in Lean).
The arc at `q = 1` is bounded with `Re Φ₁(u) + σ·Im Φ₁(u) ≤ π²/12 + V|σ|/2` in place of the
text's bounds `0.482` and `0.305` (exponent `0.72·√(Vn)` in place of `0.798·√(Vn)`). Not
formalised: the closing remark comparing the terms with the series `C(n)` of Conjecture 2
(`I_{k+1/2}` in place of `I_{−k−1/2}`).
[formalises: v192 Theorem 201 (the two asymptotic formulas)] -/
theorem n60_theorem201 :
    (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re| ≤
        C * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n))) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / √n ∧
      N55.n55_c n = (-1) ^ n * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / √n * Real.exp (√(Vcl * n))) *
        (Real.cos (√(Vcl * n) + π / 4) + ε)) :=
  ⟨n60d_thm201, n60d_thm201_one⟩

/-- **Corollary 52** of v192: (a) `limsup_{n→∞} log|c(n)|/√n = √V = Cl₂(π/3)^{1/2}`;
(b) `(−1)ⁿc(n)` changes its sign infinitely often, with the frequency `√V/(2π)` in `√n`.

Scope: `c(n)` is `N55.n55_c`, `V` is `Vcl`; (a) as: for every `ε > 0`, eventually
`log|c(n)|/√n ≤ √V + ε` and frequently `≥ √V − ε`; (b) as: for every `δ > 0`, eventually the sign
of `(−1)ⁿc(n)` is that of `cos(√(Vn) + π/4)` where `|cos(√(Vn) + π/4)| ≥ δ`, and both signs occur
for infinitely many `n`. This is `N55.n55_corollary52` with its hypothesis (Theorem 201 for
`J = 1`) supplied by `n60_theorem201`, so there are no hypotheses.
[formalises: v192 Corollary 52] -/
theorem n60_corollary52 :
    (∀ ε > 0, (∀ᶠ n : ℕ in atTop, Real.log |N55.n55_c n| / √n ≤ √Vcl + ε) ∧
      ∃ᶠ n : ℕ in atTop, √Vcl - ε ≤ Real.log |N55.n55_c n| / √n) ∧
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (δ ≤ Real.cos (√(Vcl * n) + π / 4) → 0 < (-1) ^ n * N55.n55_c n) ∧
      (Real.cos (√(Vcl * n) + π / 4) ≤ -δ → (-1) ^ n * N55.n55_c n < 0)) ∧
    (∀ M : ℕ, ∃ n ≥ M, 0 < (-1) ^ n * N55.n55_c n) ∧
    (∀ M : ℕ, ∃ n ≥ M, (-1) ^ n * N55.n55_c n < 0) :=
  N55.n55_corollary52 n60_theorem201.2

end MockTheta.N60
