module

public import MockTheta.G3BoundaryTail
public import MockTheta.G3RadialExact
import Mathlib.Tactic

/-!
# The limit of `g₃ + X^{−2} g̃` on the boundary (v242 §3, Theorem 260)

The series `g₃(X, Q)` and `X^{−2} g̃(X, Q)` regrouped into blocks of `m` terms; the main range
(`g3_main_range`), the tails (`G3BoundaryTail`) and the Gaussian sums give
`g₃ + X^{−2}g̃ → (F₁ + G₁) − (7/3 + 2κ)F₀` as `t → 0⁺`.
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.G3

/-- Regrouping a series into blocks of `m` terms, under a summable bound on the blocks. -/
lemma g3_tsum_blocks {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hf : ∀ s j : ℕ, j < m → ‖f (s * m + j)‖ ≤ b s) :
    Summable f ∧ Summable (fun s ↦ ∑ j ∈ range m, f (s * m + j)) ∧
      ∑' n, f n = ∑' s, ∑ j ∈ range m, f (s * m + j) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  set e := Nat.divModEquiv m
  set g : ℕ × Fin m → ℂ := fun p ↦ f (p.1 * m + p.2)
  have hb0 : ∀ s, 0 ≤ b s := fun s ↦ (norm_nonneg _).trans (hf s 0 hm)
  have hbp : Summable (fun p : ℕ × Fin m ↦ b p.1) := by
    refine (summable_prod_of_nonneg fun p ↦ hb0 p.1).2 ⟨fun x ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hb.mul_left _
  have hg : Summable g := Summable.of_norm_bounded hbp fun p ↦ hf p.1 p.2 p.2.isLt
  have hfe : f = g ∘ e := funext fun n ↦ by
    simp only [Function.comp_apply, g, e, Nat.divModEquiv_apply, Fin.val_ofNat]
    rw [Nat.div_add_mod']
  have hgs : ∀ s, ∑' j : Fin m, g (s, j) = ∑ j ∈ range m, f (s * m + j) := fun s ↦ by
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j ↦ f (s * m + j))]
  refine ⟨hfe ▸ e.summable_iff.2 hg, ?_, ?_⟩
  · simpa only [hgs] using hg.prod
  · rw [tsum_congr (congrFun hfe), Function.comp_def, e.tsum_eq g, hg.tsum_prod]
    exact tsum_congr hgs

variable {m B : ℕ} {Q₀ X₀ : ℂ} {A : ℤ}

/-- The forward block `e^{−s²T} Π_s^{−1} F(smBt, t)`. -/
def g3_Fb (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B s : ℕ) (t : ℝ) : ℂ :=
  ((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
    (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t)⁻¹ * g3_FF m Q₀ X₀ A B (s * m * B * t, t)

/-- The tail block `Π_s G(smBt, t)`. -/
def g3_Gb (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B s : ℕ) (t : ℝ) : ℂ :=
  (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t) * g3_GG m Q₀ X₀ A B (s * m * B * t, t)

lemma g3_rho_prod_ge {T : ℝ} (hT : 0 < T) (s : ℕ) :
    Real.exp (-(s ^ 2 * T / 2)) ≤ ∏ r ∈ range s, g3_rhoB (r * T) := by
  calc Real.exp (-(s ^ 2 * T / 2)) ≤ Real.exp (∑ r ∈ range s, -(r * T)) := by
        apply Real.exp_le_exp.2
        rw [sum_neg_distrib, ← sum_mul, neg_le_neg_iff]
        have hsum : ∑ r ∈ range s, (r : ℝ) ≤ s ^ 2 / 2 := by
          rcases s with _ | n
          · simp
          · rw [g3_sum_range_id_real]; push_cast
            have : (0 : ℝ) ≤ n := n.cast_nonneg
            nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hsum hT.le]
    _ = ∏ r ∈ range s, Real.exp (-(r * T)) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
        fun r _ ↦ (g3_rhoB_ge (by positivity)).1

/-- The standing smallness conditions on `t`. -/
def g3_small (m : ℕ) (A : ℤ) (B : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 ∧ (|(A : ℝ)| + m * B) * t ≤ 1 ∧ g3_C1 m A B * t ≤ 1 / 4 ∧ m ^ 2 * B * t ≤ 1

lemma g3_small_eventually (hm : 0 < m) (hB : 0 < B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g3_small m A B t := by
  have hc : ∀ c : ℝ, 0 ≤ c → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ 1 / 4 := fun c hc ↦ by
    have : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 0) := by
      exact ((continuous_const_mul c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact this.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hc 1 zero_le_one,
    hc (|(A : ℝ)| + m * B) (by positivity), hc (g3_C1 m A B) g3_C1_nonneg,
    hc (m ^ 2 * B) (by positivity)] with t ht h1 h2 h3 h4
  exact ⟨ht, by linarith, by linarith, h3, by linarith⟩

/-- Single-term bounds for small `t`. -/
lemma g3_term_bounds (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) (s j : ℕ) (hj : j < m) :
    ‖((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
        (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t)⁻¹ * g3_FFj m Q₀ X₀ A B j (s * m * B * t, t)‖ ≤
      Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀ * Real.exp (-(s ^ 2 * (m ^ 2 * B * t) / 2)) ∧
    ‖(∏ r ∈ range s, g3_P Q₀ X₀ A B m r t) * g3_GGj m Q₀ X₀ A B j (s * m * B * t, t)‖ ≤
      Real.exp (3 * g3_C1 m A B) * (∏ r ∈ range s, g3_rhoB (r * (m ^ 2 * B * t))) *
        (8 * 4 ^ (2 * m) * Real.exp (-(s * m * B * t))) := by
  obtain ⟨ht0, ht1, htD, htC, -⟩ := ht
  set T := m ^ 2 * B * t
  have hT : 0 < T := by positivity
  obtain ⟨hlo, hhi⟩ := g3_prod_bounds (A := A) hm hB hq hX hω ht0 ht1 htD htC s
  have hρ := g3_rho_prod_ge hT s
  have hcF := g3_cF_pos hm hq hω
  have hη : 0 ≤ (s * m * B * t : ℝ) := by positivity
  constructor
  · have hP0 : 0 < ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖ :=
      lt_of_lt_of_le (by positivity) (le_trans (mul_le_mul_of_nonneg_left hρ
        (Real.exp_pos _).le) hlo)
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hF := g3_FFj_bound (A := A) (B := B) hm hq hX hω hj hη ht0.le
    have hlo' : Real.exp (-(6 * g3_C1 m A B)) * Real.exp (-(s ^ 2 * T / 2)) ≤
        ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖ :=
      le_trans (mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le) hlo
    have hinv : ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖⁻¹ ≤
        Real.exp (6 * g3_C1 m A B) * Real.exp (s ^ 2 * T / 2) := by
      rw [inv_le_comm₀ hP0 (by positivity), mul_inv, ← Real.exp_neg, ← Real.exp_neg]
      exact hlo'
    have he : Real.exp (-(s ^ 2 * T)) * (Real.exp (6 * g3_C1 m A B) * Real.exp (s ^ 2 * T / 2)) =
        Real.exp (6 * g3_C1 m A B) * Real.exp (-(s ^ 2 * T / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (-(s ^ 2 * T)) * ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖⁻¹ *
          ‖g3_FFj m Q₀ X₀ A B j (s * m * B * t, t)‖
        ≤ Real.exp (-(s ^ 2 * T)) * (Real.exp (6 * g3_C1 m A B) * Real.exp (s ^ 2 * T / 2)) *
          (1 / g3_cF m Q₀ X₀) := by gcongr
      _ = _ := by rw [he]; ring
  · rw [norm_mul]
    have hG := g3_GGj_bound (A := A) (B := B) hm hq hX hj hη ht0.le htD
    exact mul_le_mul hhi hG (norm_nonneg _) (by
      have := prod_nonneg fun r (_ : r ∈ range s) ↦
        le_trans (by norm_num) (g3_rhoB_ge (w := r * T) (by positivity)).2
      positivity)

/-! ### The Gaussian model -/

/-- The model term `e^{−s²T/2}((F₁ + G₁)sT − 2F₀(sT/2 + s³T²/3 + κsT))`. -/
def g3_mod (κ F₀ F₁ G₁ : ℂ) (T : ℝ) (s : ℕ) : ℂ :=
  ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) *
    ((F₁ + G₁) * ((s * T : ℝ) : ℂ) - 2 * F₀ *
      ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)))

lemma g3_mod_eq (κ F₀ F₁ G₁ : ℂ) (T : ℝ) (s : ℕ) :
    g3_mod κ F₀ F₁ G₁ T s =
      (F₁ + G₁ - F₀ - 2 * F₀ * κ) * ((s * T * Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) +
        (-(2 / 3) * F₀) * ((s ^ 3 * T ^ 2 * Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) := by
  rw [g3_mod]; push_cast; ring

/-- `s^k T^{(k+1)/2}`-type Gaussian sums: summability and tails. -/
lemma g3_gauss_pow {T : ℝ} (hT : 0 < T) (k N : ℕ) :
    Summable (fun s : ℕ ↦ ((s + N : ℕ) : ℝ) ^ k * T ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2))) ∧
    ∑' s : ℕ, ((s + N : ℕ) : ℝ) ^ k * T ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) ≤
      √T ^ k * (Real.exp (-(N ^ 2 * T / 4)) * (Real.exp ((k + 2) ^ 2) * (1 + 1 / √T))) := by
  obtain ⟨hs, hb⟩ := g3_gauss_tail hT k N
  have e : ∀ s : ℕ, ((s + N : ℕ) : ℝ) ^ k * T ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) =
      √T ^ k * (((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2))) := fun s ↦ by
    have hTk : T ^ k = √T ^ k * √T ^ k := by rw [← mul_pow, Real.mul_self_sqrt hT.le]
    rw [hTk]; ring
  simp only [e]
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma g3_mod_summable (κ F₀ F₁ G₁ : ℂ) {T : ℝ} (hT : 0 < T) :
    Summable (g3_mod κ F₀ F₁ G₁ T) ∧
      ∑' s, g3_mod κ F₀ F₁ G₁ T s =
        (F₁ + G₁ - F₀ - 2 * F₀ * κ) * ((∑' s : ℕ, s * T * Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) +
          (-(2 / 3) * F₀) * ((∑' s : ℕ, s ^ 3 * T ^ 2 * Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) := by
  have h1 := (g3_gauss_pow hT 1 0).1
  have h3 := (g3_gauss_pow hT 3 0).1
  simp only [add_zero, pow_one] at h1 h3
  have h3' : Summable (fun s : ℕ ↦ (s : ℝ) ^ 3 * T ^ 2 * Real.exp (-(s ^ 2 * T / 2))) := by
    have := (h3.mul_left (1 / T))
    refine this.congr fun s ↦ ?_
    field_simp
  have c1 := (Complex.ofRealCLM.summable h1).mul_left (F₁ + G₁ - F₀ - 2 * F₀ * κ)
  have c3 := (Complex.ofRealCLM.summable h3').mul_left (-(2 / 3) * F₀)
  simp only [Complex.ofRealCLM_apply] at c1 c3
  have hs : Summable (g3_mod κ F₀ F₁ G₁ T) := by
    refine (c1.add c3).congr fun s ↦ ?_
    rw [g3_mod_eq]
  refine ⟨hs, ?_⟩
  rw [tsum_congr (g3_mod_eq κ F₀ F₁ G₁ T), c1.tsum_add c3, tsum_mul_left, tsum_mul_left,
    Complex.ofReal_tsum, Complex.ofReal_tsum]

/-- The model sum tends to `(F₁ + G₁) − (7/3 + 2κ)F₀`. -/
lemma g3_mod_tendsto (κ F₀ F₁ G₁ : ℂ) :
    Tendsto (fun T ↦ ∑' s, g3_mod κ F₀ F₁ G₁ T s) (𝓝[>] 0)
      (𝓝 (F₁ + G₁ - (7 / 3 + 2 * κ) * F₀)) := by
  have h1 := (Complex.continuous_ofReal.tendsto 1).comp g3_gauss_one
  have h2 := (Complex.continuous_ofReal.tendsto 2).comp g3_gauss_two
  have := (h1.const_mul (F₁ + G₁ - F₀ - 2 * F₀ * κ)).add (h2.const_mul (-(2 / 3) * F₀))
  have e : (F₁ + G₁ - F₀ - 2 * F₀ * κ) * ((1 : ℝ) : ℂ) + -(2 / 3) * F₀ * ((2 : ℝ) : ℂ) =
      F₁ + G₁ - (7 / 3 + 2 * κ) * F₀ := by push_cast; ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [(g3_mod_summable κ F₀ F₁ G₁ hT).2]
  rfl

/-! ### The regrouping -/

lemma g3_exp_sq_summable {T : ℝ} (hT : 0 < T) :
    Summable (fun s : ℕ ↦ Real.exp (-(s ^ 2 * T / 2))) := by
  have := (g3_gauss_pow hT 0 0).1
  simpa using this

/-- For small `t`: the blocks are summable and `g₃ + X^{−2}g̃ = Σ_s (F_s + G_s)`. -/
lemma g3_blocks_eq (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) :
    Summable (fun s ↦ g3_Fb m Q₀ X₀ A B s t) ∧ Summable (fun s ↦ g3_Gb m Q₀ X₀ A B s t) ∧
      g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
          (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t) =
        ∑' s, g3_Fb m Q₀ X₀ A B s t + ∑' s, g3_Gb m Q₀ X₀ A B s t := by
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have ht0 := ht.1
  set T := m ^ 2 * B * t
  have hT : 0 < T := by positivity
  -- forward series
  set f : ℕ → ℂ := fun i ↦ g3_Qt Q₀ B t ^ ((i + 1) * i) /
    ((g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1) * (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1))
  have hfb := g3_tsum_blocks (f := f) hm ((g3_exp_sq_summable hT).mul_left
    (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀)) fun s j hj ↦ by
      have h := (g3_term_bounds (A := A) hm hB hq hX hω ht s j hj).1
      simp only [f]
      rw [show s * m + j + 1 = s * m + j + 1 from rfl, g3_fwd_term_blk hq hX0 t s j]
      exact h
  -- tail series
  set u : ℕ → ℂ := fun i ↦ (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_u Q₀ X₀ A B i t
  have hρ1 : ∀ s : ℕ, ∏ r ∈ range s, g3_rhoB (r * T) ≤ 1 := fun s ↦
    prod_le_one₀ (fun r _ ↦ le_trans (by norm_num) (g3_rhoB_ge (by positivity)).2)
      fun r _ ↦ g3_rhoB_le_one (by positivity)
  have hgeo : Summable (fun s : ℕ ↦ Real.exp (-(s * m * B * t))) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-(m * B * t))).le
      (Real.exp_lt_one_iff.2 (by
        have : (0 : ℝ) < m * B * t := by
          have : (0 : ℝ) < m := by exact_mod_cast hm
          have : (0 : ℝ) < B := by exact_mod_cast hB
          positivity
        linarith))
    refine this.congr fun s ↦ ?_
    rw [← Real.exp_nat_mul]; ring_nf
  have hub := g3_tsum_blocks (f := u) hm (hgeo.mul_left
    (Real.exp (3 * g3_C1 m A B) * (8 * 4 ^ (2 * m)))) fun s j hj ↦ by
      have h := (g3_term_bounds (A := A) hm hB hq hX hω ht s j hj).2
      simp only [u]
      rw [g3_tail_term hq hX0 t s j]
      refine h.trans ?_
      have := hρ1 s
      have : 0 ≤ Real.exp (3 * g3_C1 m A B) := (Real.exp_pos _).le
      have : 0 ≤ 8 * 4 ^ (2 * m) * Real.exp (-(s * m * B * t)) := by positivity
      calc _ ≤ Real.exp (3 * g3_C1 m A B) * 1 *
            (8 * 4 ^ (2 * m) * Real.exp (-(s * m * B * t))) := by
            gcongr
        _ = _ := by ring
  have hF : ∀ s, ∑ j ∈ range m, f (s * m + j) = g3_Fb m Q₀ X₀ A B s t := fun s ↦ by
    simp only [f]; rw [g3_fwd_block hq hX0 t s]; rfl
  have hG : ∀ s, ∑ j ∈ range m, u (s * m + j) = g3_Gb m Q₀ X₀ A B s t := fun s ↦ by
    simp only [u]; rw [← mul_sum, g3_tail_block hq hX0 t s]; rfl
  simp only [hF] at hfb
  simp only [hG] at hub
  refine ⟨hfb.2.1, hub.2.1, ?_⟩
  rw [← hfb.2.2, ← hub.2.2, g3_g3, g3_gt, ← tsum_mul_left]
  rfl

/-! ### The tails -/

lemma g3_norm_tsum_le {f : ℕ → ℂ} {b : ℕ → ℝ} (hb : Summable b) (h : ∀ s, ‖f s‖ ≤ b s) :
    ‖∑' s, f s‖ ≤ ∑' s, b s := by
  have hf : Summable (fun s ↦ ‖f s‖) := hb.of_nonneg_of_le (fun s ↦ norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum h hb)

lemma g3_Fb_bound (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) (s : ℕ) :
    ‖g3_Fb m Q₀ X₀ A B s t‖ ≤ m * (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀) *
      Real.exp (-(s ^ 2 * (m ^ 2 * B * t) / 2)) := by
  rw [g3_Fb, g3_FF_eq_sum, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j hj ↦ (g3_term_bounds (A := A) hm hB hq hX hω ht s j
    (mem_range.1 hj)).1).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]; ring_nf; rfl

lemma g3_Gb_bound (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) (s : ℕ) :
    ‖g3_Gb m Q₀ X₀ A B s t‖ ≤ m * (Real.exp (3 * g3_C1 m A B) *
      (∏ r ∈ range s, g3_rhoB (r * (m ^ 2 * B * t))) *
        (8 * 4 ^ (2 * m) * Real.exp (-(s * m * B * t)))) := by
  rw [g3_Gb, g3_GG_eq_sum, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j hj ↦ (g3_term_bounds (A := A) hm hB hq hX hω ht s j
    (mem_range.1 hj)).2).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

lemma g3_Fb_tail (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) (N : ℕ) :
    ‖∑' s, g3_Fb m Q₀ X₀ A B (s + N) t‖ ≤
      m * (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀) *
        (Real.exp (-(N ^ 2 * (m ^ 2 * B * t) / 4)) *
        (Real.exp 4 * (1 + 1 / √(m ^ 2 * B * t)))) := by
  set T := m ^ 2 * B * t
  have hT : 0 < T := by have := ht.1; positivity
  obtain ⟨hs, hb⟩ := g3_gauss_pow hT 0 N
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hs hb
  norm_num at hb
  have hc : 0 ≤ m * (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀) := by
    have := g3_cF_pos hm hq hω; positivity
  refine (g3_norm_tsum_le (hs.mul_left (m * (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀)))
    fun s ↦ ?_).trans ?_
  · exact g3_Fb_bound hm hB hq hX hω ht (s + N)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (by norm_num at hb ⊢; linarith) hc

lemma g3_Gb_tail (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht : g3_small m A B t) {S : ℕ}
    (hS : S * (m ^ 2 * B * t) ≤ 1 / 4) :
    ‖∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t‖ ≤
      m * Real.exp (3 * g3_C1 m A B) * (8 * 4 ^ (2 * m)) *
        Real.exp (-((m ^ 2 * B * t) * S * (S + 1) / 4)) * (2 / (m * B * t)) := by
  set T := m ^ 2 * B * t
  have ht0 := ht.1
  have hT : 0 < T := by positivity
  have hmB : (0 : ℝ) < m * B * t := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  have hmBT : m * B * t ≤ 1 := by
    have h4 := ht.2.2.2.2
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : m * B * t ≤ m ^ 2 * B * t := by
      have : (0 : ℝ) ≤ B * t := by positivity
      nlinarith
    linarith
  set ρ := Real.exp (-(m * B * t))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set c := m * Real.exp (3 * g3_C1 m A B) * (8 * 4 ^ (2 * m)) * Real.exp (-(T * S * (S + 1) / 4))
  have hc : 0 ≤ c := by positivity
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  refine (g3_norm_tsum_le (hgeo.mul_left c) fun s ↦ ?_).trans ?_
  · refine (g3_Gb_bound hm hB hq hX hω ht (s + (S + 1))).trans ?_
    have hP := g3_rho_prod_tail hT (le_trans (by norm_num) hS) (show S + 1 ≤ s + (S + 1) by omega)
    have hE : Real.exp (-(((s + (S + 1) : ℕ) : ℝ) * m * B * t)) ≤ ρ ^ s := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      push_cast
      have : (0 : ℝ) ≤ (S + 1) * m * B * t := by positivity
      nlinarith
    have hρP : 0 ≤ ∏ r ∈ range (s + (S + 1)), g3_rhoB (r * T) :=
      prod_nonneg fun r _ ↦ le_trans (by norm_num) (g3_rhoB_ge (by positivity)).2
    calc _ ≤ (m : ℝ) * (Real.exp (3 * g3_C1 m A B) * Real.exp (-(T * S * (S + 1) / 4)) *
          (8 * 4 ^ (2 * m) * ρ ^ s)) := by gcongr
      _ = c * ρ ^ s := by simp only [c]; ring
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    have h1 := g3_one_sub_exp_ge hmB.le hmBT
    have h2 : (1 - ρ)⁻¹ ≤ 2 / (m * B * t) := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      rw [inv_div]; linarith
    calc c * (1 - ρ)⁻¹ ≤ c * (2 / (m * B * t)) := mul_le_mul_of_nonneg_left h2 hc
      _ = _ := rfl

lemma g3_mod_tail (κ F₀ F₁ G₁ : ℂ) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (N : ℕ) :
    ‖∑' s, g3_mod κ F₀ F₁ G₁ T (s + N)‖ ≤
      (‖F₁ + G₁ - F₀ - 2 * F₀ * κ‖ * Real.exp 9 + ‖-(2 / 3) * F₀‖ * Real.exp 25) *
        (Real.exp (-(N ^ 2 * T / 4)) * 2) := by
  obtain ⟨s1, b1⟩ := g3_gauss_pow hT 1 N
  obtain ⟨s3, b3⟩ := g3_gauss_pow hT 3 N
  simp only [pow_one] at s1 b1
  rw [show (((1 : ℕ) : ℝ) + 2) ^ 2 = 9 by norm_num] at b1
  rw [show (((3 : ℕ) : ℝ) + 2) ^ 2 = 25 by norm_num] at b3
  set c₁ := ‖F₁ + G₁ - F₀ - 2 * F₀ * κ‖
  set c₂ := ‖-(2 / 3) * F₀‖
  have s3' := s3.mul_left (c₂ / T)
  refine (g3_norm_tsum_le ((s1.mul_left c₁).add s3') fun s ↦ ?_).trans ?_
  · rw [g3_mod_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    apply add_le_add (le_of_eq (by ring))
    apply le_of_eq; rw [div_mul_eq_mul_div, eq_div_iff hT.ne']; ring
  · rw [(s1.mul_left c₁).tsum_add s3', tsum_mul_left, tsum_mul_left]
    have hsq : √T ^ 3 / T = √T := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt hT.le]; field_simp
    have hsT : √T * (1 + 1 / √T) = √T + 1 := by
      have : 0 < √T := Real.sqrt_pos.2 hT; field_simp
    have hs1 : √T ≤ 1 := Real.sqrt_le_one.2 hT1
    have hE := Real.exp_pos (-(N ^ 2 * T / 4))
    have hc1 : 0 ≤ c₁ := norm_nonneg _
    have hc2 : 0 ≤ c₂ := norm_nonneg _
    have e1 : c₁ * ∑' s : ℕ, ((s + N : ℕ) : ℝ) * T * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) ≤
        c₁ * Real.exp 9 * (Real.exp (-(N ^ 2 * T / 4)) * 2) := by
      refine (mul_le_mul_of_nonneg_left b1 hc1).trans ?_
      rw [show √T * (Real.exp (-(N ^ 2 * T / 4)) * (Real.exp 9 * (1 + 1 / √T))) =
        Real.exp (-(N ^ 2 * T / 4)) * Real.exp 9 * (√T * (1 + 1 / √T)) by ring, hsT]
      have := mul_le_mul_of_nonneg_left (show √T + 1 ≤ 2 by linarith)
        (mul_nonneg (mul_nonneg hc1 hE.le) (Real.exp_pos 9).le)
      linarith
    have e3 : c₂ / T * ∑' s : ℕ, ((s + N : ℕ) : ℝ) ^ 3 * T ^ 3 *
        Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) ≤
          c₂ * Real.exp 25 * (Real.exp (-(N ^ 2 * T / 4)) * 2) := by
      refine (mul_le_mul_of_nonneg_left b3 (by positivity)).trans ?_
      rw [show c₂ / T * (√T ^ 3 * (Real.exp (-(N ^ 2 * T / 4)) * (Real.exp 25 * (1 + 1 / √T)))) =
        c₂ * Real.exp (-(N ^ 2 * T / 4)) * Real.exp 25 * ((√T ^ 3 / T) * (1 + 1 / √T)) by ring,
        hsq, hsT]
      have := mul_le_mul_of_nonneg_left (show √T + 1 ≤ 2 by linarith)
        (mul_nonneg (mul_nonneg hc2 hE.le) (Real.exp_pos 25).le)
      linarith
    linarith

/-! ### The limit -/

/-- `ψ(T) = e^{−δ²/(4T)}(1 + 1/T) → 0`. -/
lemma g3_psi_le {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    Real.exp (-(δ ^ 2 / (4 * T))) * (1 + 1 / T) ≤ 32 / δ ^ 4 * (T ^ 2 + T) := by
  set y := δ ^ 2 / (4 * T)
  have hy : 0 < y := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hy.le
  have h2 : Real.exp (-y) ≤ 2 / y ^ 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    nlinarith
  have h3 : 2 / y ^ 2 = 32 / δ ^ 4 * T ^ 2 := by simp only [y]; field_simp; ring
  rw [h3] at h2
  calc _ ≤ 32 / δ ^ 4 * T ^ 2 * (1 + 1 / T) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by field_simp

lemma g3_psi_tendsto {δ : ℝ} (hδ : 0 < δ) {C₁ C₂ : ℝ} :
    Tendsto (fun T : ℝ ↦ C₁ * (T + √T) + C₂ * (32 / δ ^ 4 * (T ^ 2 + T))) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (fun T : ℝ ↦ C₁ * (T + √T) + C₂ * (32 / δ ^ 4 * (T ^ 2 + T))) := by
    fun_prop
  have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h

/-- The tails beyond the main range against `ψ(T)`. -/
lemma g3_exp_N_le {δ T : ℝ} (hT : 0 < T) {N : ℕ} (hN : δ < N * T) (hδ : 0 < δ) :
    Real.exp (-(N ^ 2 * T / 4)) ≤ Real.exp (-(δ ^ 2 / (4 * T))) := by
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_lt_mul'' hN hN hδ.le hδ.le]

lemma g3_exp_SS_le {δ T : ℝ} (hT : 0 < T) {S : ℕ} (hST : S * T ≤ δ) (hN : δ < (S + 1) * T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp (-(T * S * (S + 1) / 4)) ≤ 2 * Real.exp (-(δ ^ 2 / (4 * T))) := by
  have h2 : Real.exp (δ / 4) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h4 : Real.exp (δ / 4) ^ 4 ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    by_contra hc
    push_neg at hc
    have : (2 : ℝ) ^ 4 < Real.exp (δ / 4) ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    norm_num at this h1
    linarith
  have hS0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have h3 : -(T * S * (S + 1) / 4) ≤ δ / 4 + -(δ ^ 2 / (4 * T)) := by
    have hSd : δ - T ≤ S * T := by nlinarith
    -- `T S (S+1) ≥ (δ − T)(δ/T) = δ²/T − δ`
    have : δ ^ 2 / T - δ ≤ T * S * (S + 1) := by
      rw [div_sub' hT.ne', div_le_iff₀ hT]
      nlinarith [mul_le_mul_of_nonneg_left hN.le (by positivity : (0 : ℝ) ≤ S * T),
        mul_le_mul hSd hN.le (by positivity) (by positivity)]
    have e : δ ^ 2 / (4 * T) = δ ^ 2 / T / 4 := by field_simp
    rw [e]; linarith
  calc _ ≤ Real.exp (δ / 4 + -(δ ^ 2 / (4 * T))) := Real.exp_le_exp.2 h3
    _ = Real.exp (δ / 4) * Real.exp (-(δ ^ 2 / (4 * T))) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **The limit of `g₃ + X^{−2} g̃` on the boundary**, in the normalized variables:
`X = X₀e^{−At}`, `Q = Q₀e^{−Bt}`, `(X₀^m)² − X₀^m + 1 = 0`. The limit is
`(F₁ + G₁) − (7/3 + 2κ) F₀` with `F₀ = S_fwd(1)`, `F₁ + G₁ = ∂_η(F + G)(0, 0)/m` and
`κ = ∂_t P(0, 0)/(m²B)`. -/
theorem g3_blocks_tendsto (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    Tendsto (fun t ↦ g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
        (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m + fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m -
        (7 / 3 + 2 * (fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) / (m ^ 2 * B))) *
          g3_Sfwd m Q₀ X₀ 1)) := by
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  obtain ⟨K, δ, hδ, hδ64, hK, hKδ, hκ, hF₀, hF₁, hG₁, hloc⟩ :=
    g3_block_hyps (A := A) hm hB hq hω
  set κ := fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) / (m ^ 2 * B)
  set F₀ := g3_Sfwd m Q₀ X₀ 1
  set F₁ := fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m
  set G₁ := fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m
  set KF := m * (Real.exp (6 * g3_C1 m A B) / g3_cF m Q₀ X₀)
  set KG := m * Real.exp (3 * g3_C1 m A B) * (8 * 4 ^ (2 * m))
  set KM := ‖F₁ + G₁ - F₀ - 2 * F₀ * κ‖ * Real.exp 9 + ‖-(2 / 3) * F₀‖ * Real.exp 25
  have hKF : 0 ≤ KF := by have := g3_cF_pos hm hq hω; positivity
  have hKG : 0 ≤ KG := by positivity
  have hKM : 0 ≤ KM := by positivity
  set C₂ := KF * Real.exp 4 + KG * 2 * (2 * m) + KM * 2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  -- the estimate for one small `t`
  have key : ∀ t, g3_small m A B t → m ^ 2 * B * t ≤ δ →
      ‖(g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
        (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t)) -
        ∑' s, g3_mod κ F₀ F₁ G₁ (m ^ 2 * B * t) s‖ ≤
      4 * Real.exp 64 * g3_CD K * (m ^ 2 * B * t + √(m ^ 2 * B * t)) +
        C₂ * (32 / δ ^ 4 * ((m ^ 2 * B * t) ^ 2 + m ^ 2 * B * t)) := by
    intro t ht hTδ
    set T := m ^ 2 * B * t with hTdef
    have ht0 := ht.1
    have hT : 0 < T := by positivity
    have hT1 : T ≤ 1 := ht.2.2.2.2
    obtain ⟨hFs, hGs, heq⟩ := g3_blocks_eq (A := A) hm hB hq hX hω ht
    have hMs := (g3_mod_summable κ F₀ F₁ G₁ hT).1
    set S := ⌊δ / T⌋₊
    have hST : S * T ≤ δ := by
      have := Nat.floor_le (div_nonneg hδ.le hT.le)
      rwa [le_div_iff₀ hT] at this
    have hSN : δ < (S + 1) * T := by
      have := Nat.lt_floor_add_one (δ / T)
      rwa [div_lt_iff₀ hT] at this
    rw [heq, ← hFs.sum_add_tsum_nat_add (S + 1), ← hGs.sum_add_tsum_nat_add (S + 1),
      ← hMs.sum_add_tsum_nat_add (S + 1)]
    have hsplit : (∑ s ∈ range (S + 1), g3_Fb m Q₀ X₀ A B s t +
          ∑' s, g3_Fb m Q₀ X₀ A B (s + (S + 1)) t) +
        (∑ s ∈ range (S + 1), g3_Gb m Q₀ X₀ A B s t +
          ∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t) -
        (∑ s ∈ range (S + 1), g3_mod κ F₀ F₁ G₁ T s + ∑' s, g3_mod κ F₀ F₁ G₁ T (s + (S + 1))) =
        ∑ s ∈ range (S + 1), ((g3_Fb m Q₀ X₀ A B s t + g3_Gb m Q₀ X₀ A B s t) -
          g3_mod κ F₀ F₁ G₁ T s) + (∑' s, g3_Fb m Q₀ X₀ A B (s + (S + 1)) t +
          ∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t - ∑' s, g3_mod κ F₀ F₁ G₁ T (s + (S + 1))) := by
      rw [sum_sub_distrib, sum_add_distrib]; ring
    rw [hsplit]
    -- the main range
    have hmain := g3_main_range (T := T) (δ := δ) (K := K) (S := S) (κ := κ) (F₀ := F₀)
      (F₁ := F₁) (G₁ := G₁) (P := fun r ↦ g3_P Q₀ X₀ A B m r t)
      (F := fun s ↦ g3_FF m Q₀ X₀ A B (s * m * B * t, t))
      (G := fun s ↦ g3_GG m Q₀ X₀ A B (s * m * B * t, t)) hT hTδ hδ64 hK hKδ hκ hF₀ hF₁ hG₁ hST
      (fun r hr ↦ by
        have hrT : (r : ℝ) * T ≤ δ := le_trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hr.le) hT.le) hST
        have := (hloc t T ht0 rfl hTδ).1 r hrT
        rw [g3_P_eq hq hX0]; exact this)
      (fun s hs ↦ (hloc t T ht0 rfl hTδ).2.1 s (le_trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hs) hT.le) hST))
      (fun s hs ↦ (hloc t T ht0 rfl hTδ).2.2 s (le_trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hs) hT.le) hST))
    have hmain' : ‖∑ s ∈ range (S + 1), ((g3_Fb m Q₀ X₀ A B s t + g3_Gb m Q₀ X₀ A B s t) -
        g3_mod κ F₀ F₁ G₁ T s)‖ ≤ 4 * Real.exp 64 * g3_CD K * (T + √T) := hmain
    -- the tails
    have hψ := g3_psi_le hδ hT
    have hEN := g3_exp_N_le hT (N := S + 1) (by push_cast; exact hSN) hδ
    have hESS := g3_exp_SS_le hT hST hSN hδ (by linarith)
    set ψ := Real.exp (-(δ ^ 2 / (4 * T)))
    have hψ0 : 0 ≤ ψ := (Real.exp_pos _).le
    have hiT : 1 / √T ≤ 1 / T := by
      apply one_div_le_one_div_of_le hT
      calc T = √T * √T := (Real.mul_self_sqrt hT.le).symm
        _ ≤ √T * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hT1) (Real.sqrt_nonneg _)
        _ = √T := mul_one _
    have h1T : (1 : ℝ) ≤ 1 + 1 / T := by have : 0 ≤ 1 / T := by positivity
                                         linarith
    have tF := g3_Fb_tail (A := A) hm hB hq hX hω ht (S + 1)
    have tF' : ‖∑' s, g3_Fb m Q₀ X₀ A B (s + (S + 1)) t‖ ≤ KF * Real.exp 4 * (ψ * (1 + 1 / T)) := by
      refine tF.trans ?_
      push_cast
      calc KF * (Real.exp (-((S + 1) ^ 2 * T / 4)) * (Real.exp 4 * (1 + 1 / √T)))
          ≤ KF * (ψ * (Real.exp 4 * (1 + 1 / T))) := by
            gcongr
            push_cast at hEN; exact hEN
        _ = _ := by ring
    have tG := g3_Gb_tail (A := A) hm hB hq hX hω ht (S := S) (by linarith)
    have hmBt : 2 / (m * B * t) = 2 * m / T := by
      simp only [hTdef]; field_simp
    have tG' : ‖∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t‖ ≤
        KG * 2 * (2 * m) * (ψ * (1 + 1 / T)) := by
      refine tG.trans ?_
      rw [hmBt]
      have h2m : 2 * m / T ≤ 2 * m * (1 + 1 / T) := by
        rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
        have : (0 : ℝ) ≤ 2 * m := by positivity
        linarith
      have := mul_le_mul (mul_le_mul_of_nonneg_left hESS hKG) h2m (by positivity) (by positivity)
      calc _ = KG * Real.exp (-(T * S * (S + 1) / 4)) * (2 * m / T) := rfl
        _ ≤ _ := this
        _ = _ := by ring
    have tM := g3_mod_tail κ F₀ F₁ G₁ hT hT1 (S + 1)
    have tM' : ‖∑' s, g3_mod κ F₀ F₁ G₁ T (s + (S + 1))‖ ≤ KM * 2 * (ψ * (1 + 1 / T)) := by
      refine tM.trans ?_
      calc KM * (Real.exp (-(((S + 1 : ℕ) : ℝ) ^ 2 * T / 4)) * 2) ≤ KM * (ψ * 2) := by gcongr
        _ ≤ KM * (ψ * 2 * (1 + 1 / T)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h1T) hKM
        _ = _ := by ring
    have htails : ‖∑' s, g3_Fb m Q₀ X₀ A B (s + (S + 1)) t +
        ∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t - ∑' s, g3_mod κ F₀ F₁ G₁ T (s + (S + 1))‖ ≤
        C₂ * (ψ * (1 + 1 / T)) := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (∑' s, g3_Fb m Q₀ X₀ A B (s + (S + 1)) t)
        (∑' s, g3_Gb m Q₀ X₀ A B (s + (S + 1)) t)
      have : C₂ * (ψ * (1 + 1 / T)) = KF * Real.exp 4 * (ψ * (1 + 1 / T)) +
          KG * 2 * (2 * m) * (ψ * (1 + 1 / T)) + KM * 2 * (ψ * (1 + 1 / T)) := by
        simp only [C₂]; ring
      linarith
    have hC₂ : 0 ≤ C₂ := by positivity
    refine (norm_add_le _ _).trans (add_le_add hmain' (htails.trans ?_))
    exact mul_le_mul_of_nonneg_left hψ hC₂
  -- conclusion
  set L := F₁ + G₁ - (7 / 3 + 2 * κ) * F₀
  have hTt : Tendsto (fun t : ℝ ↦ m ^ 2 * B * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const_mul _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by positivity) ht
  have hmod := (g3_mod_tendsto κ F₀ F₁ G₁).comp hTt
  have herr := (g3_psi_tendsto hδ (C₁ := 4 * Real.exp 64 * g3_CD K) (C₂ := C₂)).comp hTt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g3_small m A B t ∧ m ^ 2 * B * t ≤ δ := by
    filter_upwards [g3_small_eventually (A := A) hm hB,
      hTt.eventually ((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds)] with t h1 h2
    exact ⟨h1, h2⟩
  have hdiff : Tendsto (fun t ↦ (g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
      (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t)) -
      ∑' s, g3_mod κ F₀ F₁ G₁ (m ^ 2 * B * t) s) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hev] with t ht
    exact key t ht.1 ht.2
  have := hdiff.add hmod
  rw [zero_add] at this
  refine this.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply]
  ring

end MockTheta.G3
