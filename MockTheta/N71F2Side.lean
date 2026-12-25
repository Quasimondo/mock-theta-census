module

public import MockTheta.N71F2Main
import Mathlib.Tactic

/-!
# The sector at `q = i` (v218, proof of Theorem 231): the integrand against the model

On `τ = t(1 + iσ)`, `σ` between `a` and `b` in `[−λ, λ]`, let `𝒪(ie^{−τ}) = e^{A/τ}(d + ε) + 𝔈`
with `|ε| ≤ C|τ|`, `|𝔈| ≤ Ct^{−C}e^{V/(32t)}` (Theorem 227 of v215 with `J = 1`) and
`Re(A/τ) = sVσ/(8t(1 + σ²))`, `s = ±1`. With `θ₄(ie^{−τ}) = √πτ^{−1/2}(½(1 − i) + ϑ₄)`:

  `θ₄𝒪e^{nτ} − √π·½(1 − i)·d·e^{A/τ+nτ}τ^{−1/2}
     = √πτ^{−1/2}[½(1 − i)(e^{A/τ+nτ}ε + 𝔈e^{nτ}) + ϑ₄𝒪e^{nτ}]`.

For `nt² = V/16`: `|e^{A/τ+nτ}| ≤ e^{V/(8t) − V(σ − s)²/(256t)}` (as `σ² ≤ 15`), so the term
with `ε` integrates to `O(t·t^{1/2}·t^{1/2}e^{V/(8t)}) = O(t²e^{V/(8t)})` (Gaussian integral);
`𝔈` gives the exponent `V/16 + V/32`, and `|ϑ₄e^{A/τ}| ≤ 6e^{(Vσ/8 − π²/4)/(t(1+σ²))} ≤ 6`
the exponent `V/16`. Both are absorbed into `t²e^{V/(8t)}` (`n71_f2_side`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.N60

/-- The integrand at `q = i` without the factor `(−i)ⁿ`: `θ₄(ie^{−τ})𝒪(ie^{−τ})e^{nτ}`. -/
def n71_f2_G (t : ℝ) (n : ℕ) (σ : ℝ) : ℂ :=
  N14.n14_phi (-(I * cexp (-N44.n44_tau t σ))) * oeF (I * cexp (-N44.n44_tau t σ)) *
    cexp (n * N44.n44_tau t σ)

lemma n71_f2_G_eq (t : ℝ) (n : ℕ) (σ : ℝ) :
    n71_f2_G t n σ = I ^ n * n60d_F t n (π / 2 - t * σ) := by
  rw [n71_f2_F_sub, ← mul_assoc, ← mul_pow, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg],
    one_pow, one_mul, n71_f2_G]

lemma n71_f2_continuous_G {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n71_f2_G t n) := by
  have h : n71_f2_G t n = fun σ ↦ I ^ n * n60d_F t n (π / 2 - t * σ) :=
    funext fun σ ↦ n71_f2_G_eq t n σ
  rw [h]
  exact continuous_const.mul ((n60d_continuous_F ht n).comp (by fun_prop))

lemma n71_f2_continuous_g_line (A : ℂ) (n : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ n60d_g A n 0 (N44.n44_tau t σ) := by
  have h := n60d_continuous_g_vert A n 0 ht
  have e : (fun σ : ℝ ↦ n60d_g A n 0 (N44.n44_tau t σ)) =
      (fun y : ℝ ↦ n60d_g A n 0 (t + y * I)) ∘ (fun σ : ℝ ↦ t * σ) := by
    funext σ; simp only [Function.comp, N44.n44_tau]; congr 1; push_cast; ring
  rw [e]; exact h.comp (by fun_prop)

/-- The algebra of the remainder. -/
lemma n71_f2_alg (P ϑ a d ε E N : ℂ) {p c1 c2 X Nt y : ℝ} (hP : ‖P‖ ≤ p) (hϑ : ‖ϑ‖ ≤ 6 * y)
    (hay : ‖a‖ * y ≤ 1) (hy : y ≤ 1) (hε : ‖ε‖ ≤ c1) (hE : ‖E‖ ≤ c2) (hX : ‖a * N‖ ≤ X)
    (hN : ‖N‖ = Nt) :
    ‖P * ((1 - I) / 2 + ϑ) * ((a * (d + ε) + E) * N) - P * ((1 - I) / 2) * d * (a * N)‖ ≤
      p * (c1 * X + 7 * c2 * Nt + 6 * (‖d‖ + c1) * Nt) := by
  have e : P * ((1 - I) / 2 + ϑ) * ((a * (d + ε) + E) * N) - P * ((1 - I) / 2) * d * (a * N) =
      P * ((1 - I) / 2 * ((a * N) * ε + E * N) + ϑ * ((a * (d + ε) + E) * N)) := by ring
  rw [e, norm_mul]
  have hI : ‖(1 - I : ℂ) / 2‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact n71_f2_norm_half_le _ (by simp)
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hε
  have hc2 : 0 ≤ c2 := (norm_nonneg _).trans hE
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hNt : 0 ≤ Nt := hN ▸ norm_nonneg _
  have hy0 : 0 ≤ y := by
    have := (norm_nonneg ϑ).trans hϑ; linarith
  have h1 : ‖(1 - I) / 2 * ((a * N) * ε + E * N)‖ ≤ c1 * X + c2 * Nt := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hI).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul (a * N) ε, norm_mul E N, hN]
    have := mul_le_mul hX hε (norm_nonneg _) hX0
    have := mul_le_mul_of_nonneg_right hE hNt
    linarith
  have h2 : ‖ϑ * ((a * (d + ε) + E) * N)‖ ≤ (6 * (‖d‖ + c1) + 6 * c2) * Nt := by
    rw [norm_mul, norm_mul, hN]
    have hde : ‖d + ε‖ ≤ ‖d‖ + c1 := (norm_add_le _ _).trans (by linarith)
    have h3 : ‖ϑ‖ * ‖a * (d + ε) + E‖ ≤ 6 * (‖d‖ + c1) + 6 * c2 := by
      have h4 : ‖a * (d + ε) + E‖ ≤ ‖a‖ * (‖d‖ + c1) + c2 :=
        (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
      calc ‖ϑ‖ * ‖a * (d + ε) + E‖ ≤ (6 * y) * (‖a‖ * (‖d‖ + c1) + c2) := by gcongr
        _ = 6 * (‖a‖ * y) * (‖d‖ + c1) + 6 * y * c2 := by ring
        _ ≤ 6 * 1 * (‖d‖ + c1) + 6 * 1 * c2 := by gcongr
        _ = _ := by ring
    calc ‖ϑ‖ * (‖a * (d + ε) + E‖ * Nt) = (‖ϑ‖ * ‖a * (d + ε) + E‖) * Nt := by ring
      _ ≤ _ := by gcongr
  have hp : 0 ≤ p := (norm_nonneg _).trans hP
  calc ‖P‖ * ‖(1 - I) / 2 * ((a * N) * ε + E * N) + ϑ * ((a * (d + ε) + E) * N)‖
      ≤ p * ((c1 * X + c2 * Nt) + (6 * (‖d‖ + c1) + 6 * c2) * Nt) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- `Re(1/τ) = 1/(t(1 + σ²))`. -/
lemma n71_f2_re_inv {t σ : ℝ} (ht : 0 < t) :
    (1 / N44.n44_tau t σ).re = 1 / (t * (1 + σ ^ 2)) := by
  obtain ⟨-, -, -, h⟩ := N26.n26_lemmaP198 (τ := N44.n44_tau t σ) (by simpa [N44.n44_tau] using ht)
  exact h t σ ht (by rw [N44.n44_tau]; ring)

/-- The integrand at one point of the sector against the model. -/
lemma n71_f2_core {t σ : ℝ} (ht : 0 < t) (ht64 : t ≤ 1 / 64) (hσ : |σ| ≤ √15) (n : ℕ)
    {A d ε E : ℂ} {c1 c2 X : ℝ}
    (hO : oeF (I * cexp (-N44.n44_tau t σ)) = cexp (A / N44.n44_tau t σ) * (d + ε) + E)
    (hε : ‖ε‖ ≤ c1) (hE : ‖E‖ ≤ c2)
    (hX : ‖cexp (A / N44.n44_tau t σ + n * N44.n44_tau t σ)‖ ≤ X)
    (hA : (A / N44.n44_tau t σ).re ≤ Vcl * |σ| / (8 * t * (1 + σ ^ 2))) :
    ‖n71_f2_G t n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) * d * n60d_g A n 0 (N44.n44_tau t σ)‖ ≤
      √π / √t * (c1 * X + 7 * c2 * Real.exp (n * t) + 6 * (‖d‖ + c1) * Real.exp (n * t)) := by
  set τ := N44.n44_tau t σ
  have hre : 0 < τ.re := by simpa [τ, N44.n44_tau] using ht
  have hσ2 := n60d_sigma_sq hσ
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hκ := n71_f2_re_inv (σ := σ) ht
  have hy1 : 1 ≤ (1 / τ).re := by
    rw [hκ, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨ϑ, hθ, hϑ⟩ := n71_f2_theta4_i_expand hre hy1
  have hnorm : t ≤ ‖τ‖ := by
    have := Complex.re_le_norm τ; simpa [τ, N44.n44_tau] using this
  have hP : ‖((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ))‖ ≤ √π / √t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_cpow_neg_half, div_eq_mul_inv]
    gcongr
  have hN : ‖cexp (n * τ)‖ = Real.exp (n * t) := by
    rw [Complex.norm_exp]; congr 1; simp [τ, N44.n44_tau]
  have hay : ‖cexp (A / τ)‖ * Real.exp (-(π ^ 2 * (1 / τ).re / 4)) ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_one_iff, hκ]
    have hV := Vcl_le
    have hπ : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4 : |σ| ≤ 4 := hσ.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    have e : Vcl * |σ| / (8 * t * (1 + σ ^ 2)) + -(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4) =
        (Vcl * |σ| - 2 * π ^ 2) / (8 * t * (1 + σ ^ 2)) := by field_simp; ring
    have : (Vcl * |σ| - 2 * π ^ 2) / (8 * t * (1 + σ ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [abs_nonneg σ]) (by positivity)
    linarith
  have hy : Real.exp (-(π ^ 2 * (1 / τ).re / 4)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 ≤ π ^ 2 * (1 / τ).re := by positivity
                              linarith)
  have hX' : ‖cexp (A / τ) * cexp (n * τ)‖ ≤ X := by rwa [← Complex.exp_add]
  have hg : n60d_g A n 0 τ = cexp (A / τ) * cexp (n * τ) * τ ^ (-(1 / 2 : ℂ)) := by
    rw [n60d_g, Complex.exp_add]; congr 2; push_cast; ring
  have hG : n71_f2_G t n σ = ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) * ((1 - I) / 2 + ϑ) *
      ((cexp (A / τ) * (d + ε) + E) * cexp (n * τ)) := by
    rw [n71_f2_G, hθ, hO]; ring
  have h := n71_f2_alg (((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ))) ϑ (cexp (A / τ)) d ε E
    (cexp (n * τ)) hP hϑ hay hy hε hE hX' hN
  rw [hG, hg]
  convert h using 2
  ring

/-- `C·t^{−C} ≤ |C|·t^{−⌈|C|⌉}` for `0 < t ≤ 1`. -/
lemma n71_f2_rpow_le {C t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    C * t ^ (-C) ≤ |C| * (t ^ ⌈|C|⌉₊)⁻¹ := by
  have h1 : C * t ^ (-C) ≤ |C| * t ^ (-C) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht.le _)
  have h2 : t ^ (-C) ≤ t ^ (-((⌈|C|⌉₊ : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
      have := Nat.le_ceil |C|; have := le_abs_self C; linarith)
  rw [Real.rpow_neg ht.le ((⌈|C|⌉₊ : ℕ) : ℝ), Real.rpow_natCast] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))

/-- `t^{−k}e^{V/(10t)} ≤ (k + 2)!(40/V)^{k+2}·t²e^{V/(8t)}`. -/
lemma n71_f2_absorb (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ k)⁻¹ * Real.exp (Vcl / (10 * t)) ≤
      (k + 2).factorial * (40 / Vcl) ^ (k + 2) * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
  have hV := n71_f_Vpos
  have he := V190.expNeg_le (c := Vcl / 40) (T := t) (by positivity) ht (k + 2)
  have e : Real.exp (Vcl / (10 * t)) = Real.exp (-(Vcl / 40 / t)) * Real.exp (Vcl / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have htk : 0 < (t ^ k)⁻¹ := by positivity
  calc (t ^ k)⁻¹ * (Real.exp (-(Vcl / 40 / t)) * Real.exp (Vcl / (8 * t)))
      ≤ (t ^ k)⁻¹ * ((k + 2).factorial * (t / (Vcl / 40)) ^ (k + 2) *
          Real.exp (Vcl / (8 * t))) := by gcongr
    _ = _ := by
        rw [show (t / (Vcl / 40)) ^ (k + 2) = (40 / Vcl) ^ (k + 2) * t ^ (k + 2) by
          rw [← mul_pow]; congr 1; field_simp, pow_add t k 2]
        field_simp

/-- `∫_a^b e^{−c(σ−s)²}dσ ≤ √(π/c)`. -/
lemma n71_f2_gauss {c s a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ σ in a..b, Real.exp (-c * (σ - s) ^ 2) ≤ √(π / c) := by
  have hi : Integrable fun σ : ℝ ↦ Real.exp (-c * (σ - s) ^ 2) :=
    (integrable_exp_neg_mul_sq hc).comp_sub_right s
  rw [intervalIntegral.integral_of_le hab, ← integral_gaussian c]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans
    (le_of_eq ?_)
  exact integral_sub_right_eq_self (fun σ ↦ Real.exp (-c * σ ^ 2)) s

/-- `Re(A/τ) + nt ≤ V/(8t) − V(σ − s)²/(256t)` for `s = ±1`, `σ² ≤ 15`, `nt² = V/16`. -/
lemma n71_f2_expo {t σ s n : ℝ} (ht : 0 < t) (hs : s ^ 2 = 1) (hσ : σ ^ 2 ≤ 15)
    (hn : n * t ^ 2 = Vcl / 16) :
    s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) + n * t ≤
      Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2 := by
  have hV := n71_f_Vpos
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hnt : n * t = Vcl / (16 * t) := by field_simp; linarith
  rw [hnt]
  have hs' : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have key : Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2 -
      (s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) + Vcl / (16 * t)) =
      Vcl * (σ - s) ^ 2 * (15 - σ ^ 2) / (256 * t * (1 + σ ^ 2)) := by
    rcases hs' with rfl | rfl <;> field_simp <;> ring
  have : 0 ≤ Vcl * (σ - s) ^ 2 * (15 - σ ^ 2) / (256 * t * (1 + σ ^ 2)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith

/-- The side of the sector at `q = i` between `a` and `b` (`−λ ≤ a ≤ b ≤ λ`): given
`𝒪(ie^{−τ}) = e^{A/τ}(d + ε) + 𝔈`, `|ε| ≤ C|τ|`, `|𝔈| ≤ Ct^{−C}e^{V/(32t)}` and
`Re(A/τ) = sVσ/(8t(1 + σ²))`, `s = ±1`, on the side, and `nt² = V/16`:
`|t∫_a^b (θ₄𝒪e^{nτ} − √π·½(1 − i)·d·e^{A/τ+nτ}τ^{−1/2})dσ| ≤ K·t²e^{V/(8t)}`. -/
lemma n71_f2_side {a b s C : ℝ} (hs : s ^ 2 = 1) (hab : a ≤ b) (ha : -√15 ≤ a) (hb : b ≤ √15)
    (d : ℂ) : ∃ K : ℝ, ∀ (A : ℂ) (t : ℝ), 0 < t → t ≤ 1 / 64 → ∀ n : ℕ,
      (n : ℝ) * t ^ 2 = Vcl / 16 →
      (∀ σ ∈ Icc a b, (A / N44.n44_tau t σ).re = s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) ∧
        ∃ ε E : ℂ, oeF (I * cexp (-N44.n44_tau t σ)) =
          cexp (A / N44.n44_tau t σ) * (d + ε) + E ∧ ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ∧
          ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t))) →
      ‖(t : ℂ) * ∫ σ in a..b, (n71_f2_G t n σ -
        ((√π : ℝ) : ℂ) * ((1 - I) / 2) * d * n60d_g A n 0 (N44.n44_tau t σ))‖ ≤
        K * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
  set k := ⌈|C|⌉₊
  have hV := n71_f_Vpos
  have hV1 := Vcl_ge
  set K1 := 80 * |C| * π / √Vcl
  set K2 := 8 * √π * (7 * |C| + 6 * (‖d‖ + 5 * |C|)) * ((k + 2).factorial * (40 / Vcl) ^ (k + 2))
  refine ⟨K1 + K2, fun A t ht ht64 n hn hdata ↦ ?_⟩
  have ht1 : t ≤ 1 := by linarith
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hsq1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hstt : √t * √t = t := Real.mul_self_sqrt ht.le
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := by field_simp; linarith
  set c := Vcl / (256 * t)
  have hc : 0 < c := by positivity
  set Q := (t ^ k)⁻¹
  have hQ1 : 1 ≤ Q := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ ht.le ht1)
  set B1 := 5 * |C| * √π * √t * Real.exp (Vcl / (8 * t))
  set B2 := √π / √t * (7 * |C| * Q * Real.exp (3 * Vcl / (32 * t)) +
    6 * (‖d‖ + 5 * |C|) * Real.exp (Vcl / (16 * t)))
  set bnd : ℝ → ℝ := fun σ ↦ B1 * Real.exp (-c * (σ - s) ^ 2) + B2
  have hpt : ∀ σ ∈ Ioc a b, ‖n71_f2_G t n σ -
      ((√π : ℝ) : ℂ) * ((1 - I) / 2) * d * n60d_g A n 0 (N44.n44_tau t σ)‖ ≤ bnd σ := by
    intro σ hσ
    obtain ⟨hre, ε, E, hO, hε, hE⟩ := hdata σ ⟨hσ.1.le, hσ.2⟩
    have hσa : |σ| ≤ √15 := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hσ2 := n60d_sigma_sq hσa
    have hD : 0 < 1 + σ ^ 2 := by positivity
    have hτ5 := norm_line_le ht hσa
    have hε' : ‖ε‖ ≤ 5 * |C| * t := by
      refine hε.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans ?_)
      calc |C| * ‖N44.n44_tau t σ‖ ≤ |C| * (5 * t) := by
            gcongr; simpa [N44.n44_tau] using hτ5
        _ = _ := by ring
    have hE' : ‖E‖ ≤ |C| * Q * Real.exp (Vcl / (32 * t)) := by
      exact hE.trans (mul_le_mul_of_nonneg_right (n71_f2_rpow_le ht ht1) (Real.exp_pos _).le)
    have hX : ‖cexp (A / N44.n44_tau t σ + n * N44.n44_tau t σ)‖ ≤
        Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - s) ^ 2) := by
      rw [Complex.norm_exp, ← Real.exp_add, Complex.add_re, hre]
      have h3 : ((n : ℂ) * N44.n44_tau t σ).re = n * t := by simp [N44.n44_tau]
      rw [h3]
      exact Real.exp_le_exp.2 (by
        have := n71_f2_expo (n := (n : ℝ)) ht hs hσ2 hn
        simp only [c]; linarith)
    have hA : (A / N44.n44_tau t σ).re ≤ Vcl * |σ| / (8 * t * (1 + σ ^ 2)) := by
      rw [hre]
      have hsσ : s * σ ≤ |σ| := by
        have : |s| = 1 := by
          have := sq_abs s; rw [hs] at this
          nlinarith [abs_nonneg s]
        calc s * σ ≤ |s * σ| := le_abs_self _
          _ = |σ| := by rw [abs_mul, this, one_mul]
      rw [show s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) = (s * σ) * (Vcl / (8 * t * (1 + σ ^ 2)))
        by ring, show Vcl * |σ| / (8 * t * (1 + σ ^ 2)) = |σ| * (Vcl / (8 * t * (1 + σ ^ 2)))
        by ring]
      exact mul_le_mul_of_nonneg_right hsσ (by positivity)
    have h := n71_f2_core ht ht64 hσa n hO hε' hE' hX hA
    refine h.trans ?_
    rw [hnt]
    simp only [bnd, B1, B2]
    have e1 : √π / √t * (5 * |C| * t * (Real.exp (Vcl / (8 * t)) *
        Real.exp (-c * (σ - s) ^ 2))) =
        5 * |C| * √π * √t * Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - s) ^ 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff hsq.ne']
      linear_combination (-(5 * |C| * √π * (Real.exp (Vcl / (8 * t)) *
        Real.exp (-c * (σ - s) ^ 2)))) * hstt
    have e2 : 7 * (|C| * Q * Real.exp (Vcl / (32 * t))) * Real.exp (Vcl / (16 * t)) =
        7 * |C| * Q * Real.exp (3 * Vcl / (32 * t)) := by
      rw [show Real.exp (3 * Vcl / (32 * t)) = Real.exp (Vcl / (32 * t)) *
        Real.exp (Vcl / (16 * t)) by rw [← Real.exp_add]; congr 1; field_simp; ring]
      ring
    have h6 : 6 * (‖d‖ + 5 * |C| * t) * Real.exp (Vcl / (16 * t)) ≤
        6 * (‖d‖ + 5 * |C|) * Real.exp (Vcl / (16 * t)) := by
      have : 5 * |C| * t ≤ 5 * |C| := by nlinarith [abs_nonneg C]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    calc √π / √t * (5 * |C| * t * (Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - s) ^ 2)) +
          7 * (|C| * Q * Real.exp (Vcl / (32 * t))) * Real.exp (Vcl / (16 * t)) +
          6 * (‖d‖ + 5 * |C| * t) * Real.exp (Vcl / (16 * t)))
        = √π / √t * (5 * |C| * t * (Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - s) ^ 2))) +
          √π / √t * (7 * |C| * Q * Real.exp (3 * Vcl / (32 * t)) +
          6 * (‖d‖ + 5 * |C| * t) * Real.exp (Vcl / (16 * t))) := by rw [← e2]; ring
      _ ≤ _ := by rw [e1]; gcongr
  have hbc : Continuous bnd := by simp only [bnd]; fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all volume fun σ hσ ↦ hpt σ hσ) (hbc.intervalIntegrable a b)
  have hib : ∫ σ in a..b, bnd σ ≤ B1 * √(π / c) + B2 * 8 := by
    simp only [bnd]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun σ ↦
      B1 * Real.exp (-c * (σ - s) ^ 2)).intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hB1 : 0 ≤ B1 := by simp only [B1]; positivity
    have hB2 : 0 ≤ B2 := by simp only [B2]; positivity
    have h8 : b - a ≤ 8 := by
      have : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith
    have := n71_f2_gauss (s := s) hc hab
    have := mul_le_mul_of_nonneg_left this hB1
    nlinarith
  have hsqc : √(π / c) = 16 * √π * √t / √Vcl := by
    rw [show π / c = 16 ^ 2 * π * t / Vcl by simp only [c]; field_simp; norm_num,
      Real.sqrt_div' _ hV.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsV : 0 < √Vcl := Real.sqrt_pos.2 hV
  have hsπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hp1 : t * (B1 * √(π / c)) = K1 * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
    rw [hsqc]; simp only [B1, K1]
    have e : t * (5 * |C| * √π * √t * Real.exp (Vcl / (8 * t)) * (16 * √π * √t / √Vcl)) =
        80 * |C| * (√π * √π) * (t * (√t * √t)) * Real.exp (Vcl / (8 * t)) / √Vcl := by ring
    rw [e, hsπ, hstt]; ring
  have hp2 : t * (B2 * 8) ≤ K2 * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
    have hab := n71_f2_absorb k ht
    have hE1 : Real.exp (3 * Vcl / (32 * t)) ≤ Real.exp (Vcl / (10 * t)) := by
      rw [← div_div, ← div_div]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) ht.le)
    have hE2 : Real.exp (Vcl / (16 * t)) ≤ Real.exp (Vcl / (10 * t)) := by
      rw [← div_div, ← div_div]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) ht.le)
    have hts : t / √t ≤ 1 := by
      rw [div_le_one hsq]
      calc t = √t * √t := hstt.symm
        _ ≤ √t * 1 := by gcongr
        _ = √t := mul_one _
    set M := 7 * |C| + 6 * (‖d‖ + 5 * |C|)
    have hM : 0 ≤ M := by simp only [M]; positivity
    set e10 := Real.exp (Vcl / (10 * t))
    have he10 : 0 ≤ e10 := (Real.exp_pos _).le
    have i1 : 7 * |C| * Q * Real.exp (3 * Vcl / (32 * t)) ≤ 7 * |C| * (Q * e10) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hE1 (by positivity)
    have i2 : 6 * (‖d‖ + 5 * |C|) * Real.exp (Vcl / (16 * t)) ≤
        6 * (‖d‖ + 5 * |C|) * (Q * e10) :=
      mul_le_mul_of_nonneg_left (hE2.trans (le_mul_of_one_le_left he10 hQ1)) (by positivity)
    have i3 : 7 * |C| * Q * Real.exp (3 * Vcl / (32 * t)) +
        6 * (‖d‖ + 5 * |C|) * Real.exp (Vcl / (16 * t)) ≤ M * (Q * e10) := by
      have : M * (Q * e10) = 7 * |C| * (Q * e10) + 6 * (‖d‖ + 5 * |C|) * (Q * e10) := by
        simp only [M]; ring
      rw [this]; exact add_le_add i1 i2
    have hB2 : B2 ≤ √π / √t * (M * (Q * e10)) :=
      mul_le_mul_of_nonneg_left i3 (by positivity)
    calc t * (B2 * 8) ≤ t * (√π / √t * (M * (Q * e10)) * 8) := by gcongr
      _ = 8 * √π * M * (t / √t) * (Q * e10) := by ring
      _ ≤ 8 * √π * M * 1 * ((k + 2).factorial * (40 / Vcl) ^ (k + 2) *
            (t ^ 2 * Real.exp (Vcl / (8 * t)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hts (by positivity)) hab (by positivity)
            (by positivity)
      _ = K2 * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by simp only [K2, M]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  calc t * ‖∫ σ in a..b, (n71_f2_G t n σ -
        ((√π : ℝ) : ℂ) * ((1 - I) / 2) * d * n60d_g A n 0 (N44.n44_tau t σ))‖
      ≤ t * (B1 * √(π / c) + B2 * 8) := by gcongr; exact hint.trans hib
    _ = t * (B1 * √(π / c)) + t * (B2 * 8) := by ring
    _ ≤ K1 * (t ^ 2 * Real.exp (Vcl / (8 * t))) + K2 * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
        rw [hp1]; gcongr
    _ = _ := by ring

end MockTheta.N71
