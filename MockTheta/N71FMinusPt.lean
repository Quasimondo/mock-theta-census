module

public import MockTheta.N71FRem
import Mathlib.Tactic

/-!
# The sector at `q = −1` of Theorem 231 of v218: pointwise bounds

On `τ = t(1 + iσ)`, `t = t_n`, `J = J(n)`, with `G₃ = θ₃(e^{−τ})g_i(τ)e^{nτ}`
(`N60.n60d_G3`) and `D₃ = G₃ − √π(2/√3)^{1/2}Σ_{j<J} β_je^{A₁/τ+nτ}τ^{j−1/2}` (`N60.n60d_D3`),
every bound is `C·t^{−k}·e^{0.1265/t}`:

* `n71_f_G3_neg`: `−Λ ≤ σ ≤ 0` (Lemma P267 (b), `|g_i| ≤ Ct^{−k}e^{0.035/t}`);
* `n71_f_G3_high`: `8 ≤ σ ≤ Λ` (Lemma P267 (b) with one term, `|g_i| ≤ C|e^{A₁/τ}|`, and
  `a(σ) ≤ a(8)`);
* `n71_f_D3_mid`: `0 ≤ σ ≤ 8` (Lemma P271 (b) for `σ ≥ 0.4`, Lemma P250 for `σ ≤ 0.4`, the
  factor `ϑ` of Lemma P198 with `a(σ) ≤ π²/(1 + σ²)`).

`θ₃(e^{−τ}) = (π/τ)^{1/2}(1 + ϑ)`, `|ϑ| ≤ 3e^{−π²Re(1/τ)}` (Lemma P198) needs
`t(1 + σ²) ≤ 1`, i.e. `t ≤ 1/225` on the whole sector `|σ| ≤ Λ = √224`.
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.N60

/-- Lemma P198 on the line: `θ₃(e^{−τ}) = √πτ^{−1/2}(1 + ϑ)`, `|ϑ| ≤ 3e^{−π²/(t(1+σ²))}`. -/
lemma n71_f_theta3 {t σ : ℝ} (ht : 0 < t) (hs : t * (1 + σ ^ 2) ≤ 1) :
    ∃ ϑ : ℂ, N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) =
      ((√π : ℝ) : ℂ) * ((t : ℂ) * (1 + σ * I)) ^ (-(1 / 2 : ℂ)) * (1 + ϑ) ∧
      ‖ϑ‖ ≤ 3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) := by
  have hre := n60d_line_re (σ := σ) ht
  obtain ⟨-, -, hP, hy⟩ := N26.n26_lemmaP198 hre
  have hy' := hy t σ ht (by ring)
  have hy1 : 1 ≤ (1 / ((t : ℂ) * (1 + σ * I))).re := by
    rw [hy', le_div_iff₀ (by positivity)]; linarith
  obtain ⟨⟨ϑ, h3, hϑ⟩, -⟩ := hP hy1
  exact ⟨ϑ, by rw [h3, n60d_pi_div_cpow hre], by rwa [hy'] at hϑ⟩

lemma n71_f_norm_cpow {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖((t : ℂ) * (1 + σ * I)) ^ (-(1 / 2 : ℂ))‖ ≤ 1 / t := by
  rw [norm_cpow_neg_half]
  have hnorm : t ≤ ‖(t : ℂ) * (1 + σ * I)‖ := by
    have := Complex.re_le_norm ((t : ℂ) * (1 + σ * I)); simpa using this
  have h1 : (√t)⁻¹ ≤ 1 / t := by
    rw [inv_eq_one_div]
    refine one_div_le_one_div_of_le ht ?_
    rw [Real.le_sqrt ht.le ht.le]; nlinarith
  exact (inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt hnorm)).trans h1

lemma n71_f_theta3_le {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : t * (1 + σ ^ 2) ≤ 1) :
    ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ ≤ 4 * √π * (1 / t) := by
  obtain ⟨ϑ, h, hϑ⟩ := n71_f_theta3 ht hs
  rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : ‖1 + ϑ‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    have : Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 < π ^ 2 * (1 / (t * (1 + σ ^ 2))) := by positivity
                                linarith)
    simp only [norm_one]; linarith
  have h3 := n71_f_norm_cpow (σ := σ) ht ht1
  calc √π * ‖((t : ℂ) * (1 + σ * I)) ^ (-(1 / 2 : ℂ))‖ * ‖1 + ϑ‖ ≤ √π * (1 / t) * 4 := by
        gcongr
    _ = _ := by ring

lemma n71_f_sq_le {t σ L : ℝ} (ht : 0 < t) (hL : L ^ 2 ≤ 224) (hσ : |σ| ≤ L)
    (ht225 : t ≤ 1 / 225) : t * (1 + σ ^ 2) ≤ 1 := by
  have h : σ ^ 2 ≤ 224 := by
    have := sq_abs σ ▸ pow_le_pow_left₀ (abs_nonneg σ) hσ 2; linarith
  have : t * (1 + σ ^ 2) ≤ (1 / 225) * 225 := by
    apply mul_le_mul ht225 (by linarith) (by positivity) (by norm_num)
  linarith

lemma n71_f_A1_eq (τ : ℂ) : I * Vcl / (2 * τ) = V211.A1 / τ := by
  rw [V211.A1]; ring

lemma n71_f_absorb {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0.1265) :
    Real.exp (x / t) ≤ Real.exp (0.1265 / t) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right hx ht.le)

/-- `−Λ ≤ σ ≤ 0`: `|G₃| ≤ 4√π|C|t^{−k−1}e^{0.1265/t}`. -/
lemma n71_f_G3_neg (h2 : n71_f_H267b2) : ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ (t : ℝ) (n : ℕ) (σ : ℝ),
    0 < t → t ≤ ε₀ → (n : ℝ) * t = Vcl / (16 * t) → -√224 ≤ σ → σ ≤ 0 →
    ‖n60d_G3 t n σ‖ ≤ C * (1 / t) ^ k * Real.exp (0.1265 / t) := by
  obtain ⟨t₀, ht₀, C, k, hC⟩ := h2
  refine ⟨4 * √π * |C|, k + 1, min t₀ (1 / 225), lt_min ht₀ (by norm_num),
    fun t n σ ht htt hnt hσ1 hσ2 ↦ ?_⟩
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht225 : t ≤ 1 / 225 := htt.trans (min_le_right _ _)
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (by rw [Real.sq_sqrt] <;> norm_num)
    (abs_le.2 ⟨hσ1, by linarith [Real.sqrt_nonneg 224]⟩) ht225
  have h3 := n71_f_theta3_le ht (by linarith) hs
  have hg := hC t σ ht ht0 hσ1 hσ2
  rw [n60d_G3, norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [hre, hnt]
  have hg' : ‖gc I ((t : ℂ) * (1 + σ * I))‖ ≤ |C| * (1 / t) ^ k * Real.exp (0.035 / t) := by
    refine hg.trans ?_
    rw [div_eq_mul_one_div C, ← one_div_pow]
    gcongr; exact le_abs_self C
  have hE : Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show 0.035 / t + Vcl / (16 * t) = (Vcl / 16 + 0.035) / t by field_simp; ring]
    exact div_le_div_of_nonneg_right n71_f_E2 ht.le
  calc ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ * (‖gc I ((t : ℂ) * (1 + σ * I))‖ *
        Real.exp (Vcl / (16 * t)))
      ≤ 4 * √π * (1 / t) * (|C| * (1 / t) ^ k * Real.exp (0.035 / t) *
          Real.exp (Vcl / (16 * t))) := by gcongr
    _ = 4 * √π * |C| * (1 / t) ^ (k + 1) *
          (Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t))) := by ring
    _ ≤ _ := by gcongr

/-- `8 ≤ σ ≤ Λ`: `|G₃| ≤ 4√π(2/√3)^{1/2}(1 + |C|)t^{−1}e^{0.1265/t}`. -/
lemma n71_f_G3_high (h1 : n71_f_H267b1) : ∃ C : ℝ, ∃ ε₀ > 0, ∀ (t : ℝ) (n : ℕ) (σ : ℝ),
    0 < t → t ≤ ε₀ → (n : ℝ) * t = Vcl / (16 * t) → 8 ≤ σ → σ ≤ √224 →
    ‖n60d_G3 t n σ‖ ≤ C * (1 / t) ^ 1 * Real.exp (0.1265 / t) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := h1 1 le_rfl
  refine ⟨4 * √π * (√(2 / √3) * (1 + |C|)), min t₀ (1 / 225), lt_min ht₀ (by norm_num),
    fun t n σ ht htt hnt hσ1 hσ2 ↦ ?_⟩
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht225 : t ≤ 1 / 225 := htt.trans (min_le_right _ _)
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (by rw [Real.sq_sqrt] <;> norm_num)
    (by rw [abs_of_nonneg (by linarith)]; exact hσ2) ht225
  have h3 := n71_f_theta3_le ht (by linarith) hs
  obtain ⟨ε, hε, hg⟩ := hC t σ ht ht0 (by linarith) hσ2
  have hτ1 : ‖n71_tau t σ‖ ≤ 1 := by
    rw [n71_f_norm_tau ht]
    have hm : √(1 + σ ^ 2) ≤ 1 / t := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc t * √(1 + σ ^ 2) ≤ t * (1 / t) := by gcongr
      _ = 1 := by field_simp
  have hgn : ‖gc I ((t : ℂ) * (1 + σ * I))‖ ≤
      √(2 / √3) * (1 + |C|) * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) := by
    have hg' : gc I ((t : ℂ) * (1 + σ * I)) = cexp (V211.A1 / n71_tau t σ) *
        (((√(2 / √3) : ℝ) : ℂ) * (1 + ε)) := by
      rw [show (t : ℂ) * (1 + σ * I) = n71_tau t σ from rfl, hg, n71_f_A1_eq]
      simp [V190.bP_zero]
    rw [hg', norm_mul, norm_mul, n71_f_norm_expA ht, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : ‖1 + ε‖ ≤ 1 + |C| := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_one, pow_one] at hε ⊢
      have : C * ‖n71_tau t σ‖ ≤ |C| := by
        calc C * ‖n71_tau t σ‖ ≤ |C| * ‖n71_tau t σ‖ := by gcongr; exact le_abs_self C
          _ ≤ |C| * 1 := by gcongr
          _ = |C| := mul_one _
      linarith
    calc Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * (√(2 / √3) * ‖1 + ε‖)
        ≤ Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * (√(2 / √3) * (1 + |C|)) := by gcongr
      _ = _ := by ring
  have ha := n71_f_a_le_dec (σ₁ := 8) (α := 8 / (2 * (1 + 8 ^ 2))) (by norm_num) hσ1 le_rfl
  have hE : Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t)) ≤
      Real.exp (0.1265 / t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show Vcl * σ / (2 * (1 + σ ^ 2)) / t + Vcl / (16 * t) =
      (Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2))) / t by field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have := n71_f_E3
    have e : Vcl * (8 / (2 * (1 + 8 ^ 2))) = Vcl * 8 / (2 * (1 + 8 ^ 2)) := by ring
    linarith
  rw [n60d_G3, norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [hre, hnt]
  calc ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ * (‖gc I ((t : ℂ) * (1 + σ * I))‖ *
        Real.exp (Vcl / (16 * t)))
      ≤ 4 * √π * (1 / t) * (√(2 / √3) * (1 + |C|) *
          Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t))) := by gcongr
    _ = 4 * √π * (√(2 / √3) * (1 + |C|)) * (1 / t) ^ 1 *
          (Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t))) := by ring
    _ ≤ _ := by gcongr

lemma n71_f_cut_of {n : ℕ} (hn : 1 ≤ n) (ht : n71_f_t n ≤ 0.004) :
    n71_f_Cut (n71_f_t n) n (n71_f_J n) :=
  ⟨n71_f_t_pos hn, ht, n71_f_nt hn, n71_f_J_le hn, n71_f_J_gt hn⟩

lemma n71_f_pow_mono {t : ℝ} (h1 : 1 ≤ 1 / t) {a b : ℕ} (hab : a ≤ b) :
    (1 / t) ^ a ≤ (1 / t) ^ b := pow_le_pow_right₀ h1 hab

/-- `0 ≤ σ ≤ 8`: `|D₃| ≤ Ct^{−k}e^{0.1265/t}`. -/
lemma n71_f_D3_mid (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → n71_f_t n ≤ ε₀ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 8 →
      ‖n60d_D3 (n71_f_J n) (n71_f_t n) n σ‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) := by
  obtain ⟨t₁, ht₁, C₁, k₁, hC₁⟩ := h271
  obtain ⟨K, hK⟩ := h271a
  obtain ⟨B, hρ, hs1, t₂, κ₀, C₂, ht₂, hκ₀, hH⟩ := h250
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  set s := √(2 / √3)
  set Cr := |C₁| * (1 + 80 * Real.exp 3) + |C₂| * (1 + 36 * Real.exp 3)
  have hCr : 0 ≤ Cr := by positivity
  refine ⟨√π * (4 * Cr + 3 * s * (K * (1 + Real.exp 1))), k₁ + 6,
    min (min t₁ t₂) (min 0.004 (1 / 225)), by positivity, fun n hn htn σ hσ0 hσ8 ↦ ?_⟩
  set t := n71_f_t n
  set J := n71_f_J n
  have ht1 : t ≤ t₁ := htn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ 0.004 := htn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht225 : t ≤ 1 / 225 := htn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc := n71_f_cut_of hn ht4
  have ht := hc.pos
  have h1t := hc.one_le_inv
  have hJ1 := hc.one_le_J
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ0 : τ ≠ 0 := fun h ↦ by
    have := n60d_line_re (σ := σ) ht; rw [← hτdef, h] at this; simp at this
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (L := 8) (by norm_num)
    (by rw [abs_of_nonneg hσ0]; exact hσ8) ht225
  obtain ⟨ϑ, hθ, hϑ⟩ := n71_f_theta3 ht hs
  set P := ∑ j ∈ Finset.range J, V190.bP j * τ ^ j
  set S := ((s : ℝ) : ℂ) * cexp (V211.A1 / τ) * P
  set Rm := gc I τ - S
  -- the norms
  have hτn : ‖τ‖ ≤ √65 * t := by
    rw [show τ = n71_tau t σ from rfl, n71_f_norm_tau ht]
    rw [mul_comm]; gcongr; nlinarith
  have hP : ‖P‖ ≤ K * (1 + Real.exp 1) * (1 / t) ^ 2 :=
    n71_f_sum_le_t hK hn (by linarith) hτn
  have hEn : ‖cexp (n * τ)‖ = Real.exp (n * t) := by
    rw [Complex.norm_exp]; congr 1; simp [τ]
  have hnt := hc.nt
  have hX0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
  -- the remainder
  have hRm : ‖Rm‖ * Real.exp (n * t) ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t) := by
    rcases le_total 0.4 σ with h4 | h4
    · have hR := hC₁ t σ J ht ht1 h4 hσ8 hJ1
      have hK1 := n71_f_K1 hc h4 hσ8
      have hb : 0 ≤ Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
          J * n71_MJ J ‖n71_tau t σ‖ σ := by
        have := n71_f_MJ_nonneg (J := J) (r := ‖n71_tau t σ‖) (σ := σ)
          (by rw [n71_f_norm_tau ht]; positivity) (by linarith [n71_f_gam_pos σ])
        positivity
      have hR' : ‖Rm‖ ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
        refine hR.trans ?_
        rw [div_eq_mul_one_div C₁, ← one_div_pow, mul_assoc]
        gcongr; exact le_abs_self C₁
      calc ‖Rm‖ * Real.exp (n * t) ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (n * t) * (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
              J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
            have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
            refine this.trans (le_of_eq ?_); ring
        _ ≤ |C₁| * (1 / t) ^ k₁ * ((1 + 80 * Real.exp 3) * (1 / t) ^ 3 *
            Real.exp (0.1265 / t)) := by gcongr
        _ = |C₁| * (1 + 80 * Real.exp 3) * (1 / t) ^ (k₁ + 3) * Real.exp (0.1265 / t) := by
            ring
        _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t) := by
            gcongr
            · simp only [Cr]; have : 0 ≤ |C₂| * (1 + 36 * Real.exp 3) := by positivity
              linarith
            · first | omega | exact n71_f_pow_mono h1t (by omega)
    · have hσ15 : σ ≤ √15 := le_trans h4 (by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      have hR := hH t σ J ht ht2 hσ0 hσ15 hJ1
      have hK2 := n71_f_K2 hc B hρ hs1 hκ₀ hσ0 h4
      have hb : 0 ≤ Real.exp (-(κ₀ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
          J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re := by
        have := B.MJ_nonneg (J := J) (κ := (1 / ((t : ℂ) * (1 + σ * I))).re)
          (by rw [re_inv_tau ht]; positivity)
        positivity
      rw [show ((t : ℂ) * (1 + σ * I)) = n71_tau t σ from rfl] at hb
      have hR' : ‖Rm‖ ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) + J * B.MJ J (1 / n71_tau t σ).re)) := by
        refine hR.trans ?_
        rw [div_eq_mul_one_div C₂, ← one_div_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂)
          (by positivity)) (mul_nonneg (norm_nonneg _) hb)
      calc ‖Rm‖ * Real.exp (n * t) ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (n * t) * (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) +
              J * B.MJ J (1 / n71_tau t σ).re)) := by
            have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
            refine this.trans (le_of_eq ?_); ring
        _ ≤ |C₂| * (1 / t) ^ 2 * ((1 + 36 * Real.exp 3) * (1 / t) ^ 3 *
            Real.exp (0.1265 / t)) := by gcongr
        _ = |C₂| * (1 + 36 * Real.exp 3) * (1 / t) ^ 5 * Real.exp (0.1265 / t) := by ring
        _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t) := by
            gcongr
            · simp only [Cr]; have : 0 ≤ |C₁| * (1 + 80 * Real.exp 3) := by positivity
              linarith
            · first | omega | exact n71_f_pow_mono h1t (by omega)
  -- the factor `ϑ`
  have hϑ3 : ‖ϑ‖ ≤ 3 := hϑ.trans (by
    have : Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 < π ^ 2 * (1 / (t * (1 + σ ^ 2))) := by positivity
                                linarith)
    linarith)
  have hϑS : ‖ϑ‖ * ‖S‖ * Real.exp (n * t) ≤
      3 * s * (K * (1 + Real.exp 1)) * (1 / t) ^ 2 * Real.exp (0.1265 / t) := by
    have hSn : ‖S‖ = s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * ‖P‖ := by
      simp only [S]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show τ = n71_tau t σ from rfl, n71_f_norm_expA ht]
    have h9 : 3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
        Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) ≤ 3 := by
      rw [mul_assoc, ← Real.exp_add]
      have : Vcl * σ / (2 * (1 + σ ^ 2)) / t ≤ π ^ 2 * (1 / (t * (1 + σ ^ 2))) := by
        have := n71_f_E9 hσ8
        rw [div_le_iff₀ ht]
        calc Vcl * σ / (2 * (1 + σ ^ 2)) ≤ π ^ 2 / (1 + σ ^ 2) := this
          _ = π ^ 2 * (1 / (t * (1 + σ ^ 2))) * t := by
            field_simp; first | rfl | exact (div_self ht.ne').symm
      have : Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2)))) +
          Vcl * σ / (2 * (1 + σ ^ 2)) / t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hE1 : Real.exp (n * t) ≤ Real.exp (0.1265 / t) := by
      rw [hnt]
      exact Real.exp_le_exp.2 (by rw [show Vcl / (16 * t) = Vcl / 16 / t by ring]
                                  exact div_le_div_of_nonneg_right
                                    (by linarith [Vcl_le']) ht.le)
    rw [hSn]
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    calc ‖ϑ‖ * (s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * ‖P‖) * Real.exp (n * t)
        ≤ 3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
            (s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) *
              (K * (1 + Real.exp 1) * (1 / t) ^ 2)) * Real.exp (0.1265 / t) := by gcongr
      _ = s * (K * (1 + Real.exp 1) * (1 / t) ^ 2) * Real.exp (0.1265 / t) *
            (3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
              Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t)) := by ring
      _ ≤ s * (K * (1 + Real.exp 1) * (1 / t) ^ 2) * Real.exp (0.1265 / t) * 3 := by gcongr
      _ = _ := by ring
  -- the identity for `D₃`
  have hsum : ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j τ =
      cexp (V211.A1 / τ) * cexp (n * τ) * τ ^ (-(1 / 2 : ℂ)) * P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n60d_g, n60d_cpow_split hτ0, n71_f_AV_eq, Complex.exp_add]; push_cast; ring
  have hD : n60d_D3 J t n σ = ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) * cexp (n * τ) *
      (Rm + ϑ * (S + Rm)) := by
    have hg : gc I τ = S + Rm := by simp only [Rm]; ring
    rw [n60d_D3, n60d_G3, hθ, ← hτdef, hsum, hg]
    simp only [S, n60d_s, s]; ring
  have hcp := n71_f_norm_cpow (σ := σ) ht (by linarith)
  rw [hD, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), hEn]
  have hin : ‖Rm + ϑ * (S + Rm)‖ * Real.exp (n * t) ≤
      4 * (‖Rm‖ * Real.exp (n * t)) + ‖ϑ‖ * ‖S‖ * Real.exp (n * t) := by
    have h1 : ‖Rm + ϑ * (S + Rm)‖ ≤ ‖Rm‖ + ‖ϑ‖ * ‖S‖ + 3 * ‖Rm‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := norm_add_le S Rm
      nlinarith [norm_nonneg ϑ, norm_nonneg Rm]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (n * t)).le
    nlinarith [Real.exp_pos (n * t)]
  have hpow : (1 / t) ^ (k₁ + 5) * (1 / t) = (1 / t) ^ (k₁ + 6) := by ring
  have hpow2 : (1 / t) ^ 2 * (1 / t) ≤ (1 / t) ^ (k₁ + 6) := by
    rw [← pow_succ]; exact n71_f_pow_mono h1t (by omega)
  calc √π * ‖τ ^ (-(1 / 2 : ℂ))‖ * Real.exp (n * t) * ‖Rm + ϑ * (S + Rm)‖
      = √π * ‖τ ^ (-(1 / 2 : ℂ))‖ * (‖Rm + ϑ * (S + Rm)‖ * Real.exp (n * t)) := by ring
    _ ≤ √π * (1 / t) * (4 * (Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t)) +
          3 * s * (K * (1 + Real.exp 1)) * (1 / t) ^ 2 * Real.exp (0.1265 / t)) := by
        gcongr
        exact hin.trans (by gcongr)
    _ = √π * (4 * Cr * ((1 / t) ^ (k₁ + 5) * (1 / t)) +
          3 * s * (K * (1 + Real.exp 1)) * ((1 / t) ^ 2 * (1 / t))) *
          Real.exp (0.1265 / t) := by ring
    _ ≤ √π * (4 * Cr * (1 / t) ^ (k₁ + 6) + 3 * s * (K * (1 + Real.exp 1)) *
          (1 / t) ^ (k₁ + 6)) * Real.exp (0.1265 / t) := by
        rw [hpow]; gcongr
    _ = _ := by ring

end MockTheta.N71
