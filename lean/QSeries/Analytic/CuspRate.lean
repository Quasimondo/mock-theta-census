module

public import QSeries.Analytic.SectorOnePlus
import Mathlib.Tactic

/-!
# Logarithmic rates `log‖f(t)‖ = x·Re(1/t) + b·log‖t‖ + O(1)` in sectors

`CuspRate f x b`: for every `κ > 0` there are `C` and `δ > 0` with `f t ≠ 0` and
`|log‖f t‖ − x·Re(1/t) − b·log‖t‖| ≤ C` whenever `t ≠ 0`, `κ‖t‖ ≤ Re t`, `‖t‖ < δ` (the sector
`|arg t| ≤ arccos κ`). With `t = |t|e^{−iα}`, `Re(1/t) = cos α/|t|`, so `x` is the exponential rate
of `f` at the cusp and `b` the power of `|t|` in the prefactor.

Closed under products, inverses, powers and `n`-th roots (`CuspRate.mul`, `inv`, `pow`, `of_pow`),
finite products, and rescaling `t ↦ λt` (`CuspRate.comp_mul`); contains nonzero constants,
`1 + O(|t|)` functions (`CuspRate.of_onePlusO`), `e^{c/t}` (`CuspRate.cexp_div`), `t`
(`CuspRate.id`) and `1 − e^{−λt}` (`CuspRate.one_sub_cexp`).
-/

@[expose] public section

open Complex Filter

noncomputable section

namespace QSeries.Analytic

/-- `log‖f t‖ = x·Re(1/t) + b·log‖t‖ + O(1)`, `f t ≠ 0`, as `t → 0` in every sector
`κ‖t‖ ≤ Re t`. -/
def CuspRate (f : ℂ → ℂ) (x b : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, t ≠ 0 → κ * ‖t‖ ≤ t.re → ‖t‖ < δ →
    f t ≠ 0 ∧ |Real.log ‖f t‖ - x * (1 / t).re - b * Real.log ‖t‖| ≤ C

namespace CuspRate

variable {f g : ℂ → ℂ} {x y b c : ℝ}

theorem congr (hf : CuspRate f x b) (h : ∀ t, 0 < t.re → f t = g t) : CuspRate g x b := by
  intro κ hκ
  obtain ⟨C, δ, hδ, hb⟩ := hf κ hκ
  refine ⟨C, δ, hδ, fun t ht0 hs hδt ↦ ?_⟩
  have hre : 0 < t.re := lt_of_lt_of_le (mul_pos hκ (norm_pos_iff.2 ht0)) hs
  rw [← h t hre]; exact hb t ht0 hs hδt

theorem of_eq (hf : CuspRate f x b) {x' b' : ℝ} (hx : x = x') (hb : b = b') :
    CuspRate f x' b' := hx ▸ hb ▸ hf

theorem mul (hf : CuspRate f x b) (hg : CuspRate g y c) :
    CuspRate (fun t ↦ f t * g t) (x + y) (b + c) := by
  intro κ hκ
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := hf κ hκ
  obtain ⟨C₂, δ₂, hδ₂, h₂⟩ := hg κ hκ
  refine ⟨C₁ + C₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 hs hδt ↦ ?_⟩
  obtain ⟨a1, b1⟩ := h₁ t ht0 hs (lt_of_lt_of_le hδt (min_le_left _ _))
  obtain ⟨a2, b2⟩ := h₂ t ht0 hs (lt_of_lt_of_le hδt (min_le_right _ _))
  refine ⟨mul_ne_zero a1 a2, ?_⟩
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a1) (norm_ne_zero_iff.2 a2)]
  calc _ = |(Real.log ‖f t‖ - x * (1 / t).re - b * Real.log ‖t‖) +
        (Real.log ‖g t‖ - y * (1 / t).re - c * Real.log ‖t‖)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add b1 b2)

theorem inv (hf : CuspRate f x b) : CuspRate (fun t ↦ (f t)⁻¹) (-x) (-b) := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := hf κ hκ
  refine ⟨C, δ, hδ, fun t ht0 hs hδt ↦ ?_⟩
  obtain ⟨a1, b1⟩ := h t ht0 hs hδt
  refine ⟨inv_ne_zero a1, ?_⟩
  rw [norm_inv, Real.log_inv]
  calc _ = |Real.log ‖f t‖ - x * (1 / t).re - b * Real.log ‖t‖| := by
        rw [← abs_neg]; ring_nf
    _ ≤ C := b1

theorem div (hf : CuspRate f x b) (hg : CuspRate g y c) :
    CuspRate (fun t ↦ f t / g t) (x - y) (b - c) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hg.inv

theorem const {a : ℂ} (ha : a ≠ 0) : CuspRate (fun _ ↦ a) 0 0 :=
  fun _ _ ↦ ⟨|Real.log ‖a‖|, 1, one_pos, fun _ _ _ _ ↦ ⟨ha, by simp⟩⟩

theorem const_mul (hf : CuspRate f x b) {a : ℂ} (ha : a ≠ 0) :
    CuspRate (fun t ↦ a * f t) x b := by
  simpa using (const ha).mul hf

theorem pow (hf : CuspRate f x b) (n : ℕ) : CuspRate (fun t ↦ f t ^ n) (n * x) (n * b) := by
  induction n with
  | zero => simpa using const (a := 1) one_ne_zero
  | succ n ih =>
    refine (ih.mul hf).of_eq ?_ ?_ <;> push_cast <;> ring

theorem finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x b : ι → ℝ}
    (hf : ∀ i ∈ s, CuspRate (f i) (x i) (b i)) :
    CuspRate (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, x i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (a := 1) one_ne_zero
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- From the rate of `fⁿ` to the rate of `f` (`n ≥ 1`). -/
theorem of_pow {n : ℕ} (hn : 0 < n) (hf : CuspRate (fun t ↦ f t ^ n) x b) :
    CuspRate f (x / n) (b / n) := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := hf κ hκ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨C / n, δ, hδ, fun t ht0 hs hδt ↦ ?_⟩
  obtain ⟨a1, b1⟩ := h t ht0 hs hδt
  have hf0 : f t ≠ 0 := fun h0 ↦ a1 (by simp only [h0, zero_pow hn.ne'])
  refine ⟨hf0, ?_⟩
  rw [norm_pow, Real.log_pow] at b1
  rw [le_div_iff₀ hn', ← abs_of_pos hn', ← abs_mul, abs_of_pos hn']
  calc _ = |↑n * Real.log ‖f t‖ - x * (1 / t).re - b * Real.log ‖t‖| := by
        congr 1; field_simp
    _ ≤ C := b1

/-- `1 + O(|t|)` functions have rate `(0, 0)`. -/
theorem of_onePlusO (hf : OnePlusO f) : CuspRate f 0 0 := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := hf κ hκ
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Real.log 2, min δ (1 / (2 * C')), by positivity, fun t ht0 hs hδt ↦ ?_⟩
  have hb := (h t ht0 hs (lt_of_lt_of_le hδt (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg t))
  have hsmall : C' * ‖t‖ ≤ 1 / 2 := by
    have := lt_of_lt_of_le hδt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; nlinarith
  have h1 := norm_sub_norm_le (1 : ℂ) (f t)
  have h2 := norm_sub_norm_le (f t) 1
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one] at h2
  have hf0 : 1 / 2 ≤ ‖f t‖ := by linarith
  have hf1 : ‖f t‖ ≤ 2 := by linarith
  have hfne : f t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf0; norm_num at hf0
  refine ⟨hfne, ?_⟩
  simp only [zero_mul, sub_zero]
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) hf0
    rw [one_div, Real.log_inv] at this; linarith
  · exact Real.log_le_log (by linarith) hf1

/-- `‖e^{c/t}‖ = e^{c·Re(1/t)}`: rate `(c, 0)` for real `c`. -/
theorem cexp_div (a : ℝ) : CuspRate (fun t ↦ cexp (a / t)) a 0 :=
  fun _ _ ↦ ⟨0, 1, one_pos, fun t _ _ _ ↦ ⟨Complex.exp_ne_zero _, by
    rw [OnePlusO.norm_cexp_div, Real.log_exp]; simp⟩⟩

/-- `t` has rate `(0, 1)`. -/
theorem id : CuspRate (fun t ↦ t) 0 1 :=
  fun _ _ ↦ ⟨0, 1, one_pos, fun t ht0 _ _ ↦ ⟨ht0, by simp⟩⟩

/-- Rescaling: `t ↦ f(λt)` with `λ > 0` has rate `(x/λ, b)`. -/
theorem comp_mul (hf : CuspRate f x b) {l : ℝ} (hl : 0 < l) :
    CuspRate (fun t ↦ f (l * t)) (x / l) b := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := hf κ hκ
  refine ⟨C + |b * Real.log l|, δ / l, by positivity, fun t ht0 hs hδt ↦ ?_⟩
  have hlt0 : (l : ℂ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') ht0
  have hnorm : ‖(l : ℂ) * t‖ = l * ‖t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hs' : κ * ‖(l : ℂ) * t‖ ≤ ((l : ℂ) * t).re := by
    rw [hnorm, Complex.re_ofReal_mul]; nlinarith
  have hδ' : ‖(l : ℂ) * t‖ < δ := by
    rw [hnorm]; rw [lt_div_iff₀ hl] at hδt; linarith
  obtain ⟨a1, b1⟩ := h _ hlt0 hs' hδ'
  refine ⟨a1, ?_⟩
  have hre : (1 / ((l : ℂ) * t)).re = (1 / t).re / l := by
    rw [show (1 : ℂ) / (l * t) = ((1 / l : ℝ) : ℂ) * (1 / t) by
      push_cast; field_simp, Complex.re_ofReal_mul]; field_simp
  rw [hnorm, Real.log_mul hl.ne' (norm_ne_zero_iff.2 ht0), hre] at b1
  calc _ = |(Real.log ‖f (↑l * t)‖ - x * ((1 / t).re / l) - b * (Real.log l + Real.log ‖t‖)) +
        b * Real.log l| := by congr 1; field_simp; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add b1 le_rfl)

/-- `(1 − e^{−u})/u = 1 + O(|u|)` along `u = λt`. -/
theorem onePlusO_one_sub_cexp_div {l : ℝ} (hl : 0 < l) :
    OnePlusO fun t ↦ (1 - cexp (-(l * t))) / (l * t) := by
  intro κ _
  refine ⟨l, 1 / l, by positivity, fun t ht0 _ hδt ↦ ?_⟩
  set u : ℂ := l * t with hu
  have hu0 : u ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') ht0
  have hnorm : ‖u‖ = l * ‖t‖ := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hu1 : ‖u‖ ≤ 1 := by
    rw [hnorm]; rw [lt_div_iff₀ hl] at hδt; nlinarith
  have hb : ‖cexp (-u) - 1 - (-u)‖ ≤ ‖-u‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (by
    rw [norm_neg]; exact hu1)
  rw [norm_neg] at hb
  rw [show (1 - cexp (-u)) / u - 1 = -(cexp (-u) - 1 - -u) / u by field_simp; ring, norm_div,
    norm_neg, div_le_iff₀ (norm_pos_iff.2 hu0)]
  calc _ ≤ ‖u‖ ^ 2 := hb
    _ = l * ‖t‖ * ‖u‖ := by rw [hnorm]; ring

/-- `1 − e^{−λt}` (`λ > 0`) has rate `(0, 1)`. -/
theorem one_sub_cexp {l : ℝ} (hl : 0 < l) : CuspRate (fun t ↦ 1 - cexp (-(l * t))) 0 1 := by
  have h := ((of_onePlusO (onePlusO_one_sub_cexp_div hl)).mul
    (id.const_mul (a := (l : ℂ)) (by exact_mod_cast hl.ne'))).of_eq (x' := 0) (b' := 1)
    (by ring) (by ring)
  refine h.congr fun t ht ↦ ?_
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at ht; exact lt_irrefl _ ht
  have : (l : ℂ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') ht0
  exact div_mul_cancel₀ _ this

/-- Cancelling a factor with known rate: `f = (fg)/g` where `g ≠ 0`. -/
theorem cancel_right (hfg : CuspRate (fun t ↦ f t * g t) x b) (hg : CuspRate g y c) :
    CuspRate f (x - y) (b - c) := by
  have h := hfg.mul hg.inv
  intro κ hκ
  obtain ⟨C, δ, hδ, h1⟩ := h κ hκ
  obtain ⟨C', δ', hδ', h2⟩ := hg κ hκ
  refine ⟨C, min δ δ', lt_min hδ hδ', fun t ht0 hs hδt ↦ ?_⟩
  have hg0 := (h2 t ht0 hs (lt_of_lt_of_le hδt (min_le_right _ _))).1
  have := h1 t ht0 hs (lt_of_lt_of_le hδt (min_le_left _ _))
  simp only [mul_inv_cancel_right₀ hg0] at this
  exact ⟨this.1, by simpa [sub_eq_add_neg] using this.2⟩

/-- `1 + a(1 − e^{−t}) = 1 + O(|t|)`. -/
theorem onePlusO_one_add_mul_one_sub_cexp (a : ℂ) :
    OnePlusO fun t ↦ 1 + a * (1 - cexp (-t)) := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := OnePlusO.cexp_mul (-1) κ hκ
  refine ⟨‖a‖ * C, δ, hδ, fun t ht0 hs hδt ↦ ?_⟩
  have := h t ht0 hs hδt
  simp only [neg_one_mul] at this
  simp only [add_sub_cancel_left]
  rw [norm_mul, norm_sub_rev, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg a)

/-- `1 − ζe^{−t}` with `ζ ≠ 1` has rate `(0, 0)`. -/
theorem one_sub_mul_cexp {ζ : ℂ} (hζ : ζ ≠ 1) : CuspRate (fun t ↦ 1 - ζ * cexp (-t)) 0 0 := by
  have h1 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 hζ.symm
  refine ((of_onePlusO (onePlusO_one_add_mul_one_sub_cexp (ζ / (1 - ζ)))).const_mul h1).congr
    fun t _ ↦ ?_
  field_simp; ring

end CuspRate

end QSeries.Analytic
