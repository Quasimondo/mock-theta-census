module

public import MockTheta.N77S16C
public import MockTheta.N77GHead
import Mathlib.Tactic

/-!
# v281 Theorem 321: the head of `G(ε)` on a sector, uniformly in its length

The head estimate `N77GHead.n77_gg_head` on the ray `arg x = arctan ½` uses only Corollary 13
(iii) for `a_{−1}`, `a_{−2}` and the recurrence of the blocks. With Theorem 319 (2)
(`n77_s16_T319_2` at `n = −1, −2`) in place of the ray version, the same proof works uniformly on
every sector `ε₀ ≤ arg x ≤ ε_max < 90°`:

* `n77_s17_e_base`: `|a_{−r−1}·exp(i·Cl₂/t) − L_r| ≤ C|t|` for `r = 0, 1` on the sector;
* `n77_s17_head`: `|Σ_{r<R} ε^r c_r a_{−r−1}·exp(i·Cl₂/t) − 𝔄_{ε,R}| ≤ K|t|` for all `R` with
  `(2R + 3)|t| ≤ 0.03`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

lemma n77_s17_p_lt {x : ℂ} (him : 0 < x.im) : ‖n74_d_p x‖ < 1 := by
  rw [n74_d_p_norm, Real.exp_lt_one_iff, neg_lt_zero]; have := Real.pi_pos; positivity

/-- `|a_{−r−1}·exp(i·Cl₂/t) − L_r| ≤ C|t|` for `r ∈ {0, 1}` on a sector (Theorem 319 (2)). -/
theorem n77_s17_e_base {ε₀ εm : ℝ} (hε₀ : 0 < ε₀) (hεm : εm < π / 2) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ r : ℕ, r ≤ 1 →
      ‖n77_gg_b (n74_d_p x) r * n74_d_eC x - n74_m_L r‖ ≤ C * ‖n74_d_t x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨K, r₀, hr₀, h⟩ := (n77_s16_T319_2 hε₀ hεm (C₀ := 2) (by norm_num)).1
  refine ⟨5 * |K|, min r₀ (Real.exp (-1) / (2 * π)), by positivity,
    lt_min hr₀ (by positivity), fun x hx0 h1 h2 hx r hr ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have htn := n74_d_t_norm x
  have hT0 : 0 < ‖n74_d_t x‖ := by rw [htn]; positivity
  have hT1 : ‖n74_d_t x‖ ≤ Real.exp (-1) := by
    rw [htn]; have := hx.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hL : 1 ≤ Real.log (1 / ‖n74_d_t x‖) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hT0]
    have e : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have hn : |((-(r : ℤ) - 1 : ℤ) : ℝ)| ≤ 2 * Real.log (1 / ‖n74_d_t x‖) := by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    rw [abs_le]; push_cast; constructor <;> nlinarith [r.cast_nonneg (α := ℝ)]
  have hb := ((h x hx0 h1 h2 (hx.trans (min_le_left _ _))).2 (-(r : ℤ) - 1) hn).1
  rw [n74_m_L_eq] at hb
  rw [← n77_gg_a_eq, n74_d_a]
  set p := n74_d_p x
  have e : cω p (p ^ ((-(r : ℤ) - 1) + 1)) * n74_d_eC x - n74_m_L r =
      (cω p (p ^ ((-(r : ℤ) - 1) + 1)) - n74_m_L r * n74_d_fC x) * n74_d_eC x := by
    rw [sub_mul, mul_assoc, n74_m_fC_eC, mul_one]
  rw [e, norm_mul]
  have hfe : ‖n74_d_fC x‖ * ‖n74_d_eC x‖ = 1 := by rw [← norm_mul, n74_m_fC_eC, norm_one]
  have hr2 : (1 + (((-(r : ℤ) - 1 : ℤ) : ℝ)) ^ 2) ≤ 5 := by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    push_cast; nlinarith [r.cast_nonneg (α := ℝ)]
  have hK : K ≤ |K| := le_abs_self K
  calc _ ≤ K * (1 + (((-(r : ℤ) - 1 : ℤ) : ℝ)) ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ *
        ‖n74_d_eC x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = K * (1 + (((-(r : ℤ) - 1 : ℤ) : ℝ)) ^ 2) * ‖n74_d_t x‖ := by
        rw [mul_assoc _ ‖n74_d_fC x‖, hfe, mul_one]
    _ ≤ |K| * 5 * ‖n74_d_t x‖ := by
        have h0 : 0 ≤ 1 + (((-(r : ℤ) - 1 : ℤ) : ℝ)) ^ 2 := by positivity
        have : K * (1 + (((-(r : ℤ) - 1 : ℤ) : ℝ)) ^ 2) ≤ |K| * 5 :=
          (mul_le_mul_of_nonneg_right hK h0).trans
            (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
        exact mul_le_mul_of_nonneg_right this hT0.le
    _ = 5 * |K| * ‖n74_d_t x‖ := by ring

/-- **The head on a sector with `O(|t|)`**: for `|ε| = 1` and `0 < ε₀`, `ε_max < 90°` there are
`K`, `r₁` such that for `ε₀ ≤ arg x ≤ ε_max`, `0 < |x| ≤ r₁` and every `R` with
`(2R + 3)|t| ≤ 0.03`: `|Σ_{r<R} ε^r c_r a_{−r−1}·exp(i·Cl₂/t) − 𝔄_{ε,R}| ≤ K·|t|`. -/
theorem n77_s17_head {ε : ℂ} (hε : ‖ε‖ = 1) {ε₀ εm : ℝ} (hε₀ : 0 < ε₀) (hεm : εm < π / 2) :
    ∃ K r₁ : ℝ, 0 ≤ K ∧ 0 < r₁ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₁ →
    ∀ R : ℕ, (2 * R + 3) * (2 * π * ‖x‖) ≤ 0.03 →
    ‖(∑ r ∈ range R, ε ^ r * n74_d_c (n74_d_p x) r * n74_d_a (n74_d_p x) (-(r : ℤ) - 1)) *
      n74_d_eC x - n74_m_AR ε R‖ ≤ K * (2 * π * ‖x‖) := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨C₀, r₀, hC₀, hr₀, h0⟩ := n77_s17_e_base hε₀ hεm
  set Ke := C₀ + 5 * n74_d_κ with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  refine ⟨Ke * 22 + 750 * n74_d_κ, r₀, by positivity, hr₀,
    fun x hx0 h1 h2 hx R hR ↦ ?_⟩
  have ha0 : 0 < arg x := hε₀.trans_le h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have him : 0 < x.im := by
    have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    rw [Complex.sin_arg] at hs; exact (div_pos_iff_of_pos_right hxn).1 hs
  set p := n74_d_p x with hpdef
  set h := 2 * π * ‖x‖ with hh
  have hh0 : 0 < h := by positivity
  have htn : ‖n74_d_t x‖ = h := n74_d_t_norm x
  have hp : ‖p‖ < 1 := n77_s17_p_lt him
  have hp0 : p ≠ 0 := n77_gg_p_ne _
  set E := n74_d_eC x
  set e : ℕ → ℂ := fun r ↦ n77_gg_b p r * E - n74_m_L r with he
  set s : ℕ → ℂ := fun r ↦ (p ^ (r + 1))⁻¹ with hs
  set g : ℕ → ℂ := fun r ↦ (s r - ((-1 : ℂ) ^ (r + 1))⁻¹) * n74_m_L (r + 1) with hg
  have hRh : (R : ℝ) * h ≤ 0.015 := by nlinarith
  have hrec : ∀ r, r + 2 ≤ R → e (r + 2) = e r + s r * e (r + 1) + g r := by
    intro r _
    simp only [he, hs, hg]
    rw [n77_gg_b_rec hp hp0, n77_gg_L_rec]
    ring
  have hsg : ∀ r, r + 2 ≤ R → ‖s r - ((-1 : ℂ) ^ (r + 1))⁻¹‖ ≤ (r + 1) * h := by
    intro r hr
    have hr' : ((r + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (by omega : r + 1 ≤ R)
    have := n77_gg_p_inv_sub (x := x) (m := r + 1) (by push_cast at hr' ⊢; nlinarith)
    push_cast at this; exact this
  have hs1 : ∀ r, r + 2 ≤ R → ‖s r‖ ≤ 1.1 := by
    intro r hr
    have h1 := hsg r hr
    have hr' : ((r : ℝ) + 1) ≤ R := by exact_mod_cast (by omega : r + 1 ≤ R)
    have h2 := norm_le_norm_add_norm_sub' (s r) (((-1 : ℂ) ^ (r + 1))⁻¹)
    have hσ : ‖((-1 : ℂ) ^ (r + 1))⁻¹‖ = 1 := by simp
    rw [hσ] at h2
    nlinarith
  have hg1 : ∀ r, r + 2 ≤ R → ‖g r‖ ≤ (r + 1) * h * n74_d_κ := by
    intro r hr
    simp only [hg]
    rw [norm_mul]
    exact mul_le_mul (hsg r hr) (n77_gg_L_norm _) (norm_nonneg _) (by positivity)
  have he0 : ‖e 0‖ ≤ Ke * h := (h0 x hx0 h1 h2 hx 0 (by norm_num)).trans
    (by rw [htn]; gcongr; linarith)
  have he1 : ‖e 1‖ ≤ Ke * h := (h0 x hx0 h1 h2 hx 1 le_rfl).trans
    (by rw [htn]; gcongr; linarith)
  have hE := n77_gg_seq_e hh0.le hκ.le (by linarith) hrec hs1 hg1 he0 he1
  set a : ℕ → ℂ := fun r ↦ p ^ (2 * r + 2) / (1 - p ^ (2 * r + 3)) with ha
  set d : ℕ → ℂ := fun r ↦ n74_d_c p r - (1 / 2) ^ r with hd
  have hrat : ∀ r, r + 1 ≤ R → ‖a r - 1 / 2‖ ≤ (2 * r + 3) * h ∧ ‖a r‖ ≤ 0.53 := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    exact n77_gg_ratio (x := x) (r := r) (by nlinarith)
  have hD := n77_gg_seq_d (d := d) (a := a) (N := R) hh0.le
    (fun r _ ↦ by simp only [hd, ha]; rw [n77_gg_c_succ]; ring)
    (fun r hr ↦ (hrat r hr).2) (fun r hr ↦ (hrat r hr).1)
    (by simp only [hd]; rw [n77_gg_c_zero]; simp)
  have hC : ∀ r, r ≤ R → ‖n74_d_c p r‖ ≤ (0.53 : ℝ) ^ r := by
    intro r
    induction r with
    | zero => intro _; rw [n77_gg_c_zero]; simp
    | succ r ih =>
      intro hr
      rw [n77_gg_c_succ, norm_mul, pow_succ]
      exact mul_le_mul (ih (by omega)) (hrat r hr).2 (norm_nonneg _) (pow_nonneg (by norm_num) _)
  have hsum : (∑ r ∈ range R, ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)) * E -
      n74_m_AR ε R = ∑ r ∈ range R, ε ^ r * (n74_d_c p r * e r + d r * n74_m_L r) := by
    rw [n74_m_AR, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [he, hd]
    rw [n77_gg_a_eq]
    ring
  rw [hsum]
  have hterm : ∀ r ∈ range R, ‖ε ^ r * (n74_d_c p r * e r + d r * n74_m_L r)‖ ≤
      Ke * h * (0.954 : ℝ) ^ r + 300 * h * n74_d_κ * (0.6 : ℝ) ^ r := by
    intro r hr
    have hr' : r ≤ R := (mem_range.1 hr).le
    rw [norm_mul, norm_pow, hε, one_pow, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 : ‖n74_d_c p r‖ * ‖e r‖ ≤ (0.53 : ℝ) ^ r * (Ke * h * (9 / 5) ^ r) :=
      mul_le_mul (hC r hr') (hE r hr') (norm_nonneg _) (pow_nonneg (by norm_num) _)
    have t2 : ‖d r‖ * ‖n74_m_L r‖ ≤ 300 * h * (0.6 : ℝ) ^ r * n74_d_κ :=
      mul_le_mul (hD r hr') (n77_gg_L_norm r) (norm_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _))
    have e1 : (0.53 : ℝ) ^ r * (Ke * h * (9 / 5) ^ r) = Ke * h * (0.954 : ℝ) ^ r := by
      rw [show (0.954 : ℝ) = 0.53 * (9 / 5) by norm_num, mul_pow]; ring
    linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have g1 : ∑ i ∈ range R, (0.954 : ℝ) ^ i ≤ 22 := by
    rw [geom_sum_eq (by norm_num)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.954) R
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have g2 : ∑ i ∈ range R, (0.6 : ℝ) ^ i ≤ 2.5 := by
    rw [geom_sum_eq (by norm_num)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.6) R
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have hKh : 0 ≤ Ke * h := by positivity
  have hκh : 0 ≤ 300 * h * n74_d_κ := by positivity
  have := mul_le_mul_of_nonneg_left g1 hKh
  have := mul_le_mul_of_nonneg_left g2 hκh
  nlinarith

end MockTheta.N77
