module

public import QSeries.Analytic.ConvexMidpoint
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-!
# Sums over a progression against a primitive, and the factor `log ‖1 − w e^{−x}‖`

For `F′ = f` (mean value theorem only, no integrals), points `x_k = x₀ + kh`:

* `primStep_ge`, `primStep_le`: `(b − a)c ≤ F(b) − F(a)` if `f ≥ c` on `(a, b)`, and the reverse;
* `lip_sum_le`, `lip_sum_ge`: if `f ≥ f(x_k) − e_k` (resp. `≤ f(x_k) + e_k`) on `(x_k, x_{k+1})`,
  then `hΣ_{k<K} f(x_k) ≤ F(x_K) − F(x₀) + hΣe_k` (resp. `≥ F(x_K) − F(x₀) − hΣe_k`);
* for `g` concave on `(0, ∞)` with `G′ = g`: the midpoint rule
  `G(Kh) − G(0) ≤ hΣ_{k<K} g((k + ½)h)` (`concave_midpoint_sum`) and the trapezoid rule
  `hΣ_{k<K} g(x_k) ≤ G(x_K) − G(x₀) + (h/2)(g(x₀) − g(x_K))` (`concave_trap_sum`);
* `unimodal_sum_le`: if `f = g + r` with `g` concave and `r ≥ 0` antitone on `(0, ∞)`, and
  `0 < x₀ ≤ h`, then `hΣ_{k<K} f(x_k) ≤ F(x_K) − F(0) + (G(0) − G(x₀)) + (h − x₀)f(x₀) +
  (x₀ − h/2)g(x₀) − (h/2)g(x_K)`.

For the factor: `g(x) = log(1 − e^{−x})` is concave on `(0, ∞)` (`concaveOn_log_one_sub_exp`);
for `‖w‖ = 1`, `r(x) = log ‖1 − we^{−x}‖ − g(x)` is `≥ 0` and antitone
(`log_norm_one_sub_mul_exp_sub`);
`‖1 − wy‖ ≥ ρ/2` for `y ∈ [0, 1]` when `‖1 − w‖ ≥ ρ`, `0 ≤ ρ ≤ 1` (`half_le_norm_one_sub_mul`);
`G(0) − G(x₀) ≤ x₀(1 + log(2/x₀))` for a primitive `G` of `g` (`prim_log_one_sub_exp_le`); and
the Lipschitz bound `|log ‖1 − we^{−x}‖ − log ‖1 − we^{−y}‖| ≤ e^{−x}(y − x)/δ` when
`‖1 − we^{−s}‖ ≥ δ` for all `s ≥ 0` (`abs_log_norm_one_sub_mul_exp_sub_le`).
-/

@[expose] public section

namespace QSeries.Analytic

open Set Finset

/-! ### One step -/

/-- `(b − a)c ≤ F(b) − F(a)` if `F′ = f ≥ c` on `(a, b)`. -/
theorem primStep_ge {F f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioo a b, c ≤ f x) :
    (b - a) * c ≤ F b - F a := by
  have h := le_of_hasDerivAt_nonneg_Ioo (f := fun x ↦ F x - c * x) (f' := fun x ↦ f x - c) hab
    (hc.sub (continuousOn_const.mul continuousOn_id))
    (fun x hx ↦ by
      have := (hd x hx).sub ((hasDerivAt_id x).const_mul c)
      rw [mul_one] at this
      exact this)
    (fun x hx ↦ sub_nonneg.2 (hf x hx))
  linarith

/-- `F(b) − F(a) ≤ (b − a)c` if `F′ = f ≤ c` on `(a, b)`. -/
theorem primStep_le {F f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioo a b, f x ≤ c) :
    F b - F a ≤ (b - a) * c := by
  have h := primStep_ge (F := fun x ↦ -F x) (f := fun x ↦ -f x) (c := -c) hab hc.neg
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ neg_le_neg (hf x hx))
  linarith

/-! ### Sums with a per-step error -/

variable {F f : ℝ → ℝ} {x₀ h : ℝ}

lemma primCont_Icc (hc : ContinuousOn F (Ici x₀)) {a b : ℝ} (ha : x₀ ≤ a) :
    ContinuousOn F (Icc a b) := hc.mono fun x hx ↦ le_trans ha hx.1

/-- `hΣ_{k<K} f(x_k) ≤ F(x_K) − F(x₀) + hΣ_{k<K} e_k` if `f ≥ f(x_k) − e_k` on `(x_k, x_{k+1})`. -/
theorem lip_sum_le (hF : ∀ x, x₀ < x → HasDerivAt F (f x) x) (hc : ContinuousOn F (Ici x₀))
    (hh : 0 < h) (e : ℕ → ℝ) (K : ℕ)
    (he : ∀ k < K, ∀ x ∈ Ioo (x₀ + k * h) (x₀ + (k + 1) * h), f (x₀ + k * h) - e k ≤ f x) :
    h * ∑ k ∈ range K, f (x₀ + k * h) ≤ F (x₀ + K * h) - F x₀ + h * ∑ k ∈ range K, e k := by
  have hKh : ∀ K : ℕ, (0 : ℝ) ≤ K * h := fun K ↦ by positivity
  induction K with
  | zero => simp
  | succ K ih =>
    have hk := primStep_ge (F := F) (f := f) (a := x₀ + K * h) (b := x₀ + (K + 1) * h)
      (c := f (x₀ + K * h) - e K) (by nlinarith)
      (primCont_Icc hc (by linarith [hKh K]))
      (fun x hx ↦ hF x (by linarith [hx.1, hKh K]))
      (he K (Nat.lt_succ_self K))
    have ih' := ih fun k hk x hx ↦ he k (Nat.lt_succ_of_lt hk) x hx
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have e1 : x₀ + (K + 1) * h - (x₀ + K * h) = h := by ring
    rw [e1] at hk
    nlinarith

/-- `F(x_K) − F(x₀) − hΣ_{k<K} e_k ≤ hΣ_{k<K} f(x_k)` if `f ≤ f(x_k) + e_k` on `(x_k, x_{k+1})`. -/
theorem lip_sum_ge (hF : ∀ x, x₀ < x → HasDerivAt F (f x) x) (hc : ContinuousOn F (Ici x₀))
    (hh : 0 < h) (e : ℕ → ℝ) (K : ℕ)
    (he : ∀ k < K, ∀ x ∈ Ioo (x₀ + k * h) (x₀ + (k + 1) * h), f x ≤ f (x₀ + k * h) + e k) :
    F (x₀ + K * h) - F x₀ - h * ∑ k ∈ range K, e k ≤ h * ∑ k ∈ range K, f (x₀ + k * h) := by
  have h := lip_sum_le (F := fun x ↦ -F x) (f := fun x ↦ -f x) (x₀ := x₀) (h := h)
    (fun x hx ↦ (hF x hx).neg) hc.neg hh e K
    (fun k hk x hx ↦ by have := he k hk x hx; linarith)
  simp only [sum_neg_distrib] at h
  linarith

/-! ### Concave functions: midpoint and trapezoid rules -/

variable {G g : ℝ → ℝ}

/-- The midpoint rule for a concave `g`: `G(m + s) − G(m − s) ≤ 2s·g(m)`, `0 < s ≤ m`. -/
theorem concave_midpoint_step (hg : ConcaveOn ℝ (Ioi 0) g) (hG : ∀ x, 0 < x → HasDerivAt G (g x) x)
    (hGc : ContinuousOn G (Ici 0)) {m s : ℝ} (hs : 0 < s) (hsm : s ≤ m) :
    G (m + s) - G (m - s) ≤ 2 * s * g m := by
  have hm : 0 < m := lt_of_lt_of_le hs hsm
  have h := le_of_hasDerivAt_nonneg_Ioo (f := fun u ↦ 2 * u * g m - (G (m + u) - G (m - u)))
    (f' := fun u ↦ 2 * g m - (g (m + u) + g (m - u))) hs.le ?_ ?_ ?_
  · simp only [mul_zero, zero_mul, add_zero, sub_zero, sub_self] at h
    linarith
  · refine (continuousOn_const.mul continuousOn_id).mul continuousOn_const |>.sub ?_
    refine ContinuousOn.sub ?_ ?_
    · exact hGc.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ by
        simp only [Set.mem_Ici]; linarith [hu.1]
    · exact hGc.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦ by
        simp only [Set.mem_Ici]; linarith [hu.2]
  · intro u hu
    have h1 := HasDerivAt.comp_const_add m u (hG (m + u) (by linarith [hu.1]))
    have h2 := HasDerivAt.comp_const_sub m u (hG (m - u) (by linarith [hu.2]))
    have h3 := ((hasDerivAt_id u).const_mul 2).mul_const (g m)
    exact (h3.sub (h1.sub h2)).congr_deriv (by ring)
  · intro u hu
    have hx : m - u ∈ Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hu.2]
    have hy : m + u ∈ Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hu.1]
    have := hg.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * (m - u) + 1 / 2 * (m + u) = m := by ring
    rw [e] at this
    linarith

/-- The midpoint rule summed: `G(Kh) − G(0) ≤ hΣ_{k<K} g((k + ½)h)`. -/
theorem concave_midpoint_sum (hg : ConcaveOn ℝ (Ioi 0) g)
    (hG : ∀ x, 0 < x → HasDerivAt G (g x) x) (hGc : ContinuousOn G (Ici 0)) (hh : 0 < h)
    (K : ℕ) : G (K * h) - G 0 ≤ h * ∑ k ∈ range K, g ((k + 1 / 2) * h) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hKh : (0 : ℝ) ≤ K * h := by positivity
    have hs := concave_midpoint_step hg hG hGc (m := (K + 1 / 2) * h) (s := h / 2)
      (by positivity) (by nlinarith)
    have e1 : (K + 1 / 2) * h + h / 2 = ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have e2 : (K + 1 / 2) * h - h / 2 = (K : ℝ) * h := by ring
    rw [e1, e2] at hs
    rw [sum_range_succ, mul_add]
    linarith

/-- The trapezoid rule for a concave `g`: `h(g(a) + g(a + h))/2 ≤ G(a + h) − G(a)`, `a > 0`. -/
theorem concave_trap_step (hg : ConcaveOn ℝ (Ioi 0) g) (hG : ∀ x, 0 < x → HasDerivAt G (g x) x)
    {a : ℝ} (ha : 0 < a) (hh : 0 < h) : h * (g a + g (a + h)) / 2 ≤ G (a + h) - G a := by
  set d := g (a + h) - g a
  have hcont : ContinuousOn G (Icc a (a + h)) := fun x hx ↦
    (hG x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have h1 := le_of_hasDerivAt_nonneg_Ioo
    (f := fun u ↦ G (a + u) - G a - u * g a - u ^ 2 / (2 * h) * d)
    (f' := fun u ↦ g (a + u) - g a - u / h * d) hh.le ?_ ?_ ?_
  · simp only [add_zero, sub_self, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h1
    have e : h ^ 2 / (2 * h) * d = h * d / 2 := by field_simp
    rw [e] at h1
    simp only [d] at h1
    linarith
  · refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const)
      (continuousOn_id.mul continuousOn_const)) ((continuousOn_id.pow 2).div_const _ |>.mul
        continuousOn_const)
    exact hcont.comp (continuousOn_const.add continuousOn_id) fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · intro u hu
    have h2 := HasDerivAt.comp_const_add a u (hG (a + u) (by linarith [hu.1]))
    have h3 := (hasDerivAt_id u).mul_const (g a)
    have h4 := ((hasDerivAt_pow 2 u).div_const (2 * h)).mul_const d
    exact (((h2.sub_const (G a)).sub h3).sub h4).congr_deriv (by
      rw [show (2 - 1 : ℕ) = 1 by norm_num, pow_one]; push_cast; field_simp)
  · intro u hu
    set θ := u / h
    have hθ0 : 0 ≤ θ := by simp only [θ]; exact div_nonneg hu.1.le hh.le
    have hθ1 : θ ≤ 1 := by simp only [θ]; rw [div_le_one hh]; exact hu.2.le
    have := hg.2 (show a ∈ Ioi (0 : ℝ) from ha) (show a + h ∈ Ioi (0 : ℝ) by
      simp only [Set.mem_Ioi]; linarith) (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul] at this
    have e : (1 - θ) * a + θ * (a + h) = a + u := by simp only [θ]; field_simp; ring
    rw [e] at this
    simp only [d]
    have e2 : u / h * (g (a + h) - g a) = θ * g (a + h) - θ * g a := by simp only [θ]; ring
    rw [e2]
    linarith

/-- The trapezoid rule summed: `hΣ_{k<K} g(x_k) ≤ G(x_K) − G(x₀) + (h/2)(g(x₀) − g(x_K))`. -/
theorem concave_trap_sum (hg : ConcaveOn ℝ (Ioi 0) g) (hG : ∀ x, 0 < x → HasDerivAt G (g x) x)
    (hx₀ : 0 < x₀) (hh : 0 < h) (K : ℕ) :
    h * ∑ k ∈ range K, g (x₀ + k * h) ≤
      G (x₀ + K * h) - G x₀ + h / 2 * (g x₀ - g (x₀ + K * h)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hKh : (0 : ℝ) ≤ K * h := by positivity
    have hs := concave_trap_step hg hG (a := x₀ + K * h) (by linarith) hh
    have e1 : x₀ + K * h + h = x₀ + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [e1] at hs
    rw [sum_range_succ, mul_add]
    nlinarith

/-! ### The unimodal bound -/

/-- If `f = g + r` with `g` concave and `r ≥ 0` antitone on `(0, ∞)`, `F′ = f`, `G′ = g`, and
`0 < x₀ ≤ h`, then `hΣ_{k<K} f(x_k) ≤ F(x_K) − F(0) + (G(0) − G(x₀)) + (h − x₀)f(x₀) +
(x₀ − h/2)g(x₀) − (h/2)g(x_K)`. -/
theorem unimodal_sum_le (hF : ∀ x, 0 < x → HasDerivAt F (f x) x) (hFc : ContinuousOn F (Ici 0))
    (hG : ∀ x, 0 < x → HasDerivAt G (g x) x) (hGc : ContinuousOn G (Ici 0))
    (hg : ConcaveOn ℝ (Ioi 0) g) (hr0 : ∀ x, 0 < x → g x ≤ f x)
    (hr : ∀ x y, 0 < x → x ≤ y → f y - g y ≤ f x - g x) (hx₀ : 0 < x₀) (hxh : x₀ ≤ h)
    (K : ℕ) :
    h * ∑ k ∈ range K, f (x₀ + k * h) ≤ F (x₀ + K * h) - F 0 + (G 0 - G x₀) +
      (h - x₀) * f x₀ + (x₀ - h / 2) * g x₀ - h / 2 * g (x₀ + K * h) := by
  have hh : 0 < h := lt_of_lt_of_le hx₀ hxh
  set R : ℝ → ℝ := fun x ↦ F x - G x with hR
  set r : ℝ → ℝ := fun x ↦ f x - g x with hrdef
  have hRd : ∀ x, 0 < x → HasDerivAt R (r x) x := fun x hx ↦ (hF x hx).sub (hG x hx)
  have hRc : ContinuousOn R (Ici 0) := hFc.sub hGc
  have hRc' : ∀ a b : ℝ, 0 ≤ a → ContinuousOn R (Icc a b) := fun a b ha ↦
    hRc.mono fun x hx ↦ le_trans ha hx.1
  -- `R` increases
  have hRmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → R a ≤ R b := by
    intro a b ha hab
    have := primStep_ge (c := 0) hab (hRc' a b ha) (fun x hx ↦ hRd x (by linarith [hx.1]))
      (fun x hx ↦ by simp only [r]; linarith [hr0 x (by linarith [hx.1])])
    linarith
  -- the sum of `r`
  have hrsum : ∀ K : ℕ, h * ∑ k ∈ range (K + 1), r (x₀ + k * h) ≤
      (h - x₀) * r x₀ + R (x₀ + K * h) - R 0 := by
    intro K
    induction K with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, zero_mul, add_zero]
      have := primStep_ge (c := r x₀) hx₀.le (hRc' 0 x₀ le_rfl) (fun x hx ↦ hRd x hx.1)
        (fun x hx ↦ hr x x₀ hx.1 hx.2.le)
      linarith
    | succ K ih =>
      have hKh : (0 : ℝ) ≤ K * h := by positivity
      have hk := primStep_ge (c := r (x₀ + ((K + 1 : ℕ) : ℝ) * h)) (a := x₀ + K * h)
        (b := x₀ + ((K + 1 : ℕ) : ℝ) * h) (by push_cast; linarith)
        (hRc' _ _ (by positivity))
        (fun x hx ↦ hRd x (by linarith [hx.1]))
        (fun x hx ↦ hr x _ (by linarith [hx.1]) hx.2.le)
      rw [sum_range_succ, mul_add]
      have e : x₀ + ((K + 1 : ℕ) : ℝ) * h - (x₀ + K * h) = h := by push_cast; ring
      rw [e] at hk
      linarith
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    have := primStep_ge (c := r x₀) hx₀.le (hRc' 0 x₀ le_rfl) (fun x hx ↦ hRd x hx.1)
      (fun x hx ↦ hr x x₀ hx.1 hx.2.le)
    have hr0' := hr0 x₀ hx₀
    simp only [R, r] at this
    nlinarith
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hgs := concave_trap_sum hg hG hx₀ hh (K' + 1)
    have hrs := hrsum K'
    have hRm := hRmono (x₀ + K' * h) (x₀ + ((K' + 1 : ℕ) : ℝ) * h) (by positivity)
      (by push_cast; linarith)
    have hsplit : h * ∑ k ∈ range (K' + 1), f (x₀ + k * h) =
        h * ∑ k ∈ range (K' + 1), g (x₀ + k * h) + h * ∑ k ∈ range (K' + 1), r (x₀ + k * h) := by
      rw [← mul_add, ← sum_add_distrib]; congr 1
      exact sum_congr rfl fun k _ ↦ by simp only [r]; ring
    rw [hsplit]
    simp only [R, r] at hrs hRm ⊢
    nlinarith

/-! ### The factor `log ‖1 − we^{−x}‖` -/

/-- `x ↦ log(1 − e^{−x})` is concave on `(0, ∞)`. -/
theorem concaveOn_log_one_sub_exp :
    ConcaveOn ℝ (Ioi 0) (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < 1 - Real.exp (-x) := fun x hx ↦ by
    have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ ↦ Real.log (1 - Real.exp (-x)))
      (Real.exp (-x) / (1 - Real.exp (-x))) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-x)) x := by
      have := ((hasDerivAt_neg x).exp).const_sub 1
      convert this using 1; simp
    exact h1.log (hpos x hx).ne'
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; intro x hx; exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx' := hpos x hx
    have hy' := hpos y hy
    rw [div_le_div_iff₀ hy' hx']
    have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    nlinarith

/-- `‖1 − wy‖² = (1 − y)² + y‖1 − w‖²` for `‖w‖ = 1`, real `y`. -/
lemma normSq_one_sub_mul {w : ℂ} (hw : ‖w‖ = 1) (y : ℝ) :
    ‖1 - w * y‖ ^ 2 = (1 - y) ^ 2 + y * ‖1 - w‖ ^ 2 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    add_zero, zero_sub]
  linear_combination (y ^ 2 - y) * hw2

/-- `‖1 − wy‖ ≥ ρ/2` for `‖w‖ = 1`, `‖1 − w‖ ≥ ρ`, `0 ≤ ρ ≤ 1`, `y ∈ [0, 1]`. -/
theorem half_le_norm_one_sub_mul {w : ℂ} (hw : ‖w‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ρ ≤ ‖1 - w‖) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ρ / 2 ≤ ‖1 - w * y‖ := by
  have h := normSq_one_sub_mul hw y
  have h2 : ρ ^ 2 ≤ ‖1 - w‖ ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
  have h3 : (ρ / 2) ^ 2 ≤ ‖1 - w * y‖ ^ 2 := by
    rw [h]
    have : ρ ^ 2 * ((1 - y) ^ 2 + y) ≤ (1 - y) ^ 2 + y * ‖1 - w‖ ^ 2 := by
      have : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (1 - y), mul_le_mul_of_nonneg_left h2 hy0]
    nlinarith [sq_nonneg (y - 1 / 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3

/-- For `‖w‖ = 1` and `0 < x`: `log(1 − e^{−x}) ≤ log ‖1 − we^{−x}‖`, and the difference
`log ‖1 − we^{−x}‖ − log(1 − e^{−x})` decreases in `x`. -/
theorem log_norm_one_sub_mul_exp_sub {w : ℂ} (hw : ‖w‖ = 1) :
    (∀ x : ℝ, 0 < x → Real.log (1 - Real.exp (-x)) ≤ Real.log ‖1 - w * Real.exp (-x)‖) ∧
    (∀ x y : ℝ, 0 < x → x ≤ y →
      Real.log ‖1 - w * Real.exp (-y)‖ - Real.log (1 - Real.exp (-y)) ≤
        Real.log ‖1 - w * Real.exp (-x)‖ - Real.log (1 - Real.exp (-x))) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < 1 - Real.exp (-x) := fun x hx ↦ by
    have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith
  have hge : ∀ x : ℝ, 0 < x → 1 - Real.exp (-x) ≤ ‖1 - w * Real.exp (-x)‖ := by
    intro x hx
    have h := normSq_one_sub_mul hw (Real.exp (-x))
    have : (1 - Real.exp (-x)) ^ 2 ≤ ‖1 - w * Real.exp (-x)‖ ^ 2 := by
      rw [h]; nlinarith [Real.exp_pos (-x), sq_nonneg ‖1 - w‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this
  refine ⟨fun x hx ↦ Real.log_le_log (hpos x hx) (hge x hx), fun x y hx hxy ↦ ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  set a := Real.exp (-x)
  set b := Real.exp (-y)
  have hba : b ≤ a := Real.exp_le_exp.2 (by linarith)
  have hb0 : 0 < b := Real.exp_pos _
  have ha1 : a < 1 := by have := hpos x hx; linarith
  have hpa := hpos x hx
  have hpb := hpos y hy
  have hna : 0 < ‖1 - w * a‖ := lt_of_lt_of_le hpa (hge x hx)
  have hnb : 0 < ‖1 - w * b‖ := lt_of_lt_of_le hpb (hge y hy)
  rw [← Real.log_div hnb.ne' hpb.ne', ← Real.log_div hna.ne' hpa.ne']
  refine Real.log_le_log (div_pos hnb hpb) ?_
  rw [div_le_div_iff₀ hpb hpa]
  have key : (‖1 - w * b‖ * (1 - a)) ^ 2 ≤ (‖1 - w * a‖ * (1 - b)) ^ 2 := by
    rw [mul_pow, mul_pow, normSq_one_sub_mul hw, normSq_one_sub_mul hw]
    have hq : b * (1 - a) ^ 2 ≤ a * (1 - b) ^ 2 := by
      nlinarith [mul_nonneg hb0.le (sub_nonneg.2 hba)]
    nlinarith [sq_nonneg ‖1 - w‖, mul_le_mul_of_nonneg_left hq (sq_nonneg ‖1 - w‖)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) key

/-- `−log(1 − e^{−x}) ≤ log(2/x)` for `0 < x ≤ 1`. -/
lemma neg_log_one_sub_exp_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    -Real.log (1 - Real.exp (-x)) ≤ Real.log (2 / x) := by
  have h1 : x / 2 ≤ 1 - Real.exp (-x) := by
    have h2 := Real.add_one_le_exp x
    have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-x)
    nlinarith
  rw [← Real.log_inv, show (2 / x) = (x / 2)⁻¹ by field_simp]
  exact Real.log_le_log (inv_pos.2 (lt_of_lt_of_le (by positivity) h1))
    (inv_anti₀ (by positivity) h1)

/-- For a primitive `G` of `g = log(1 − e^{−x})` continuous at `0`:
`G(0) − G(x₀) ≤ x₀(1 + log(2/x₀))` for `0 < x₀ ≤ 1`. -/
theorem prim_log_one_sub_exp_le {G : ℝ → ℝ}
    (hG : ∀ x, 0 < x → HasDerivAt G (Real.log (1 - Real.exp (-x))) x)
    (hGc : ContinuousOn G (Ici 0)) {x₀ : ℝ} (hx₀ : 0 < x₀) (hx1 : x₀ ≤ 1) :
    G 0 - G x₀ ≤ x₀ * (1 + Real.log (2 / x₀)) := by
  set H : ℝ → ℝ := fun x ↦ x * Real.log (x / 2) - x
  have hHc : ContinuousOn H (Icc 0 x₀) := by
    have : Continuous fun x : ℝ ↦ x * Real.log (x / 2) := by
      have e : (fun x : ℝ ↦ x * Real.log (x / 2)) =
          fun x ↦ 2 * ((x / 2) * Real.log (x / 2)) := by funext x; ring
      rw [e]
      exact continuous_const.mul ((Real.continuous_mul_log).comp (continuous_id.div_const 2))
    exact (this.sub continuous_id).continuousOn
  have hHd : ∀ x ∈ Ioo 0 x₀, HasDerivAt H (Real.log (x / 2)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / 2)) (1 / 2 / (x / 2)) x :=
      ((hasDerivAt_id x).div_const 2).log (by simp only [id_eq]; positivity)
    have hx0' : x ≠ 0 := hx0.ne'
    exact (((hasDerivAt_id x).mul h1).sub (hasDerivAt_id x)).congr_deriv (by
      simp only [id_eq]; field_simp; ring)
  have h := primStep_ge (F := fun x ↦ G x - H x) (f := fun x ↦ Real.log (1 - Real.exp (-x)) -
      Real.log (x / 2)) (c := 0) hx₀.le
    ((hGc.mono Icc_subset_Ici_self).sub hHc)
    (fun x hx ↦ (hG x hx.1).sub (hHd x hx))
    (fun x hx ↦ by
      have h3 := neg_log_one_sub_exp_le hx.1 (by linarith [hx.2])
      have h4 : Real.log (2 / x) = -Real.log (x / 2) := by
        rw [← Real.log_inv]; congr 1; field_simp
      linarith)
  have hH0 : H 0 = 0 := by simp [H]
  have hHx : H x₀ = x₀ * Real.log (x₀ / 2) - x₀ := rfl
  rw [hH0, hHx, mul_zero] at h
  have h5 : Real.log (x₀ / 2) = -Real.log (2 / x₀) := by
    rw [← Real.log_inv]; congr 1; field_simp
  rw [h5] at h
  nlinarith

/-- `|log ‖1 − we^{−x}‖ − log ‖1 − we^{−y}‖| ≤ e^{−x}(y − x)/δ` for `0 ≤ x ≤ y`, `‖w‖ ≤ 1`, if
`‖1 − we^{−s}‖ ≥ δ > 0` for `s ≥ 0`. -/
theorem abs_log_norm_one_sub_mul_exp_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - w * Real.exp (-s)‖) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    |Real.log ‖1 - w * Real.exp (-x)‖ - Real.log ‖1 - w * Real.exp (-y)‖| ≤
      Real.exp (-x) * (y - x) / δ := by
  set A := ‖1 - w * Real.exp (-x)‖
  set B := ‖1 - w * Real.exp (-y)‖
  have hA : δ ≤ A := hlow x hx
  have hB : δ ≤ B := hlow y (by linarith)
  have hAB : |A - B| ≤ Real.exp (-x) - Real.exp (-y) := by
    have h1 : |A - B| ≤ ‖(1 - w * Real.exp (-x)) - (1 - w * Real.exp (-y))‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : (1 - w * Real.exp (-x)) - (1 - w * Real.exp (-y)) =
        w * ((Real.exp (-y) - Real.exp (-x) : ℝ) : ℂ) := by push_cast; ring
    have hey : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (show Real.exp (-y) - Real.exp (-x) ≤ 0 by linarith)] at h1
    have h3 : ‖w‖ * -(Real.exp (-y) - Real.exp (-x)) ≤ 1 * -(Real.exp (-y) - Real.exp (-x)) :=
      mul_le_mul_of_nonneg_right hw (by linarith)
    linarith
  have hexp : Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-x) * (y - x) := by
    have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]
    have := Real.add_one_le_exp (-(y - x))
    nlinarith [Real.exp_pos (-x)]
  have hlog : ∀ a b : ℝ, δ ≤ a → δ ≤ b → Real.log a - Real.log b ≤ |a - b| / δ := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hδ ha
    have hb0 : 0 < b := lt_of_lt_of_le hδ hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne', div_le_div_iff₀ hb0 hδ]
    nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
  rw [abs_le]
  constructor
  · have := hlog B A hB hA
    rw [abs_sub_comm] at this
    have : |A - B| / δ ≤ Real.exp (-x) * (y - x) / δ :=
      div_le_div_of_nonneg_right (hAB.trans hexp) hδ.le
    linarith
  · have := hlog A B hA hB
    have : |A - B| / δ ≤ Real.exp (-x) * (y - x) / δ :=
      div_le_div_of_nonneg_right (hAB.trans hexp) hδ.le
    linarith

end QSeries.Analytic
