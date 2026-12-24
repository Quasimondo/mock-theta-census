module

public import MockTheta.N76GP293C
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v228 Lemma P293: `𝔏` is a line of descent

For `π/12 ≤ φ ≤ π/2` and all real `λ`: `h_φ(λ) ≥ 0.05·min(λ², |λ|)`, where
`h_φ(λ) = Re[e^{−iφ}(Φ(u_s) − Φ(u_s + λe^{iθ}))]`, `θ = π/12`, `u_s = −π/6`,
`Φ(u) = −u²/2 + Li₂(e^{iû})/2` continued (`MockTheta.N76GP293Ball`).

The proof of the text: (reduction) `h_φ = a·h_{π/12} + b·h_{π/2}` with `a, b ≥ 0`, `a + b ≥ 1`;
for the two directions: `h_φ` is twice differentiable along `𝔏` with
`h_φ″ = Re[e^{−iφ}e^{2iθ}(1 − S/2)]` (the derivatives of the two pieces of the continuation, as
in `N69.n69_f_P290a`); (i) `h_φ″ ≥ 0.1` on `|λ| ≤ 1/2` (certificate), so `h_φ ≥ 0.05λ²` there;
(ii) `h_φ ≥ 0.05·min(λ², |λ|)` on `1/2 ≤ |λ| ≤ 13` (certificate, from the dilogarithm in balls);
(iii) `h_φ(±12) ≥ 0.6` and `h_φ(±13) − h_φ(±12) ≥ 0.05` (certificate); (iv) `h_φ″ ≥ 0` for
`|λ| ≥ 12` (`|z| ≤ e^{−3}` resp. `|z| ≥ e³`), so by convexity `h_φ(λ) ≥ 0.05|λ|` for `|λ| ≥ 13`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 QSeries.Ball

/-! ### The line `𝔏` -/

lemma n76_gp_eth_eq : n76_gp_eth = (Real.cos (π / 12) : ℂ) + (Real.sin (π / 12) : ℂ) * I := by
  rw [n76_gp_eth, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma n76_gp_w_re (l : ℝ) : (n76_gp_w l).re = π / 3 + l * Real.cos (π / 12) := by
  rw [n76_gp_w, n76_gp_eth_eq]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_im, div_ofNat_re]
  ring

lemma n76_gp_w_im (l : ℝ) : (n76_gp_w l).im = l * Real.sin (π / 12) := by
  rw [n76_gp_w, n76_gp_eth_eq]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_im, div_ofNat_im]
  ring

lemma n76_gp_sin_pos : 0 < Real.sin (π / 12) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma n76_gp_hasDerivAt_w (l : ℝ) : HasDerivAt n76_gp_w n76_gp_eth l := by
  unfold n76_gp_w
  have h := (((hasDerivAt_id (l : ℂ)).mul_const n76_gp_eth).const_add
    ((π : ℂ) / 3)).comp_ofReal
  simp only [id, one_mul] at h
  exact h

lemma n76_gp_continuous_w : Continuous n76_gp_w := by
  unfold n76_gp_w; fun_prop

/-- The set of `λ` where the first piece is used: `λ > 0` or `û` in the strip. -/
def n76_gp_G : Set ℝ := Ioi 0 ∪ {l | |(n76_gp_w l).re - π| < π}

lemma n76_gp_isOpen_G : IsOpen n76_gp_G :=
  isOpen_Ioi.union (isOpen_lt (continuous_abs.comp ((continuous_re.comp
    n76_gp_continuous_w).sub continuous_const)) continuous_const)

lemma n76_gp_mem_G {l : ℝ} (hl : 0 ≤ l) : l ∈ n76_gp_G := by
  rcases hl.lt_or_eq with h | rfl
  · exact Or.inl h
  · right
    change |(n76_gp_w 0).re - π| < π
    rw [n76_gp_w_re, zero_mul, add_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]

lemma n76_gp_G_cases {l : ℝ} (hl : l ∈ n76_gp_G) :
    (0 ≤ (n76_gp_w l).im ∨ |(n76_gp_w l).re - π| < π) ∧ cexp (I * n76_gp_w l) ∈ Uslit := by
  rcases hl with h | h
  · have him : 0 < (n76_gp_w l).im := by rw [n76_gp_w_im]; exact mul_pos h n76_gp_sin_pos
    exact ⟨Or.inl him.le, n69_f_mem_of_im_pos him⟩
  · exact ⟨Or.inr h, n69_f_mem_of_strip h⟩

lemma n76_gp_neg_im {l : ℝ} (hl : l < 0) : (n76_gp_w l).im < 0 := by
  rw [n76_gp_w_im]; exact mul_neg_of_neg_of_pos hl n76_gp_sin_pos

/-- Derivative along `𝔏` of a function that is locally one of two pieces. -/
lemma n76_gp_line {F F1 F2 G : ℂ → ℂ}
    (h1 : ∀ l ∈ n76_gp_G, F (n76_gp_w l) = F1 (n76_gp_w l) ∧
      HasDerivAt F1 (G (n76_gp_w l)) (n76_gp_w l))
    (h2 : ∀ l < 0, F (n76_gp_w l) = F2 (n76_gp_w l) ∧
      HasDerivAt F2 (G (n76_gp_w l)) (n76_gp_w l)) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ F (n76_gp_w m)) (G (n76_gp_w l) * n76_gp_eth) l := by
  rcases lt_or_ge l 0 with hl | hl
  · have hev : (fun m : ℝ ↦ F2 (n76_gp_w m)) =ᶠ[𝓝 l] fun m ↦ F (n76_gp_w m) :=
      Filter.eventually_of_mem (Iio_mem_nhds hl) fun m hm ↦ ((h2 m hm).1).symm
    exact (((h2 l hl).2).comp l (n76_gp_hasDerivAt_w l)).congr_of_eventuallyEq hev.symm
  · have hG := n76_gp_mem_G hl
    have hev : (fun m : ℝ ↦ F1 (n76_gp_w m)) =ᶠ[𝓝 l] fun m ↦ F (n76_gp_w m) :=
      Filter.eventually_of_mem (n76_gp_isOpen_G.mem_nhds hG) fun m hm ↦ ((h1 m hm).1).symm
    exact (((h1 l hG).2).comp l (n76_gp_hasDerivAt_w l)).congr_of_eventuallyEq hev.symm

lemma n76_gp_hasDerivAt_L (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_L (n76_gp_w m)) (n69_f_D (n76_gp_w l) * n76_gp_eth) l := by
  refine n76_gp_line (F1 := n69_f_A1) (F2 := n69_f_A2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n76_gp_G_cases hm
    obtain ⟨e1, e2⟩ := n69_f_eq1 hc hz
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A1 hz⟩
  · intro m hm
    have hi := n76_gp_neg_im hm
    obtain ⟨e1, e2⟩ := n69_f_eq2 hi
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A2 (n69_f_mem_of_im_neg hi)⟩

lemma n76_gp_hasDerivAt_D (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_D (n76_gp_w m)) (n69_f_S (n76_gp_w l) * n76_gp_eth) l := by
  refine n76_gp_line (F1 := n69_f_D1) (F2 := n69_f_D2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n76_gp_G_cases hm
    exact ⟨(n69_f_eq1 hc hz).2, n69_f_hasDerivAt_D1 hz⟩
  · intro m hm
    have hi := n76_gp_neg_im hm
    refine ⟨(n69_f_eq2 hi).2, n69_f_hasDerivAt_D2 (n69_f_mem_of_im_neg hi) ?_⟩
    intro h1
    have := congrArg norm h1
    rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
    linarith

/-! ### `h_φ` and its derivatives -/

/-- `𝔣′(λ)·e^{−iθ} = û − π/2 − D(û)/2` (with `D = n69_f_D`). -/
def n76_gp_df (l : ℝ) : ℂ := (n76_gp_w l - π / 2 - n69_f_D (n76_gp_w l) / 2) * n76_gp_eth

lemma n76_gp_f_eq (l : ℝ) : n76_gp_f l = n76_gp_Phi (-(π / 6)) -
    (-(n76_gp_w l - π / 2) ^ 2 / 2 + n69_f_L (n76_gp_w l) / 2) := by
  rw [n76_gp_f, n76_gp_Phi_line]

lemma n76_gp_hasDerivAt_f (l : ℝ) : HasDerivAt n76_gp_f (n76_gp_df l) l := by
  have hw := n76_gp_hasDerivAt_w l
  have key := ((((hw.sub_const ((π : ℂ) / 2)).pow 2).neg.div_const 2).add
    ((n76_gp_hasDerivAt_L l).div_const 2)).const_sub (n76_gp_Phi (-(π / 6)))
  rw [show n76_gp_f = fun m : ℝ ↦ n76_gp_Phi (-(π / 6)) -
    (-(n76_gp_w m - π / 2) ^ 2 / 2 + n69_f_L (n76_gp_w m) / 2) from funext n76_gp_f_eq]
  refine key.congr_deriv ?_
  simp only [n76_gp_df]
  push_cast
  ring

lemma n76_gp_hasDerivAt_df (l : ℝ) :
    HasDerivAt n76_gp_df ((1 - n69_f_S (n76_gp_w l) / 2) * n76_gp_eth ^ 2) l := by
  have hw := n76_gp_hasDerivAt_w l
  have key := (((hw.sub_const ((π : ℂ) / 2)).sub ((n76_gp_hasDerivAt_D l).div_const 2)).mul_const
    n76_gp_eth)
  refine key.congr_deriv ?_
  ring

lemma n76_gp_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

/-- `h_φ′(λ) = Re[e^{−iφ}𝔣′(λ)]`. -/
def n76_gp_dh (φ l : ℝ) : ℝ := (cexp (-(φ * I)) * n76_gp_df l).re

lemma n76_gp_hasDerivAt_h (φ l : ℝ) : HasDerivAt (n76_gp_h φ) (n76_gp_dh φ l) l :=
  n76_gp_hasDerivAt_re ((n76_gp_hasDerivAt_f l).const_mul _)

lemma n76_gp_hasDerivAt_dh (φ l : ℝ) : HasDerivAt (n76_gp_dh φ) (n76_gp_H2 φ l) l := by
  have := n76_gp_hasDerivAt_re ((n76_gp_hasDerivAt_df l).const_mul (cexp (-(φ * I))))
  refine this.congr_deriv ?_
  rw [n76_gp_H2]; congr 1; ring

lemma n76_gp_w_zero : n76_gp_w 0 = π / 3 := by simp [n76_gp_w]

/-- `log(1 − e^{iπ/3}) = −iπ/3`. -/
lemma n76_gp_log_s : Complex.log (1 - cexp (I * (π / 3))) = -(I * (π / 3)) := by
  have hc : Complex.cos ((π : ℂ) / 3) = 1 / 2 := by
    rw [show ((π : ℂ) / 3) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_pi_div_three]; push_cast; ring
  have h2 := Complex.two_cos ((π : ℂ) / 3)
  rw [hc] at h2
  have e2 : 1 - cexp (I * (π / 3)) = cexp (-(I * (π / 3))) := by
    rw [show I * (π / 3 : ℂ) = π / 3 * I by ring,
      show -(π / 3 * I : ℂ) = -(π / 3) * I by ring]
    linear_combination h2
  rw [e2, Complex.log_exp]
  · have : (-(I * (π / 3 : ℂ))).im = -(π / 3) := by simp
    rw [this]; linarith [Real.pi_pos]
  · have : (-(I * (π / 3 : ℂ))).im = -(π / 3) := by simp
    rw [this]; linarith [Real.pi_pos]

lemma n76_gp_h_zero (φ : ℝ) : n76_gp_h φ 0 = 0 := by
  simp [n76_gp_h, n76_gp_f]

lemma n76_gp_dh_zero (φ : ℝ) : n76_gp_dh φ 0 = 0 := by
  have him : 0 ≤ ((π : ℂ) / 3).im := by simp
  have hD : n69_f_D (π / 3) = -(π / 3) := by
    simp only [n69_f_D, him, ↓reduceIte]
    rw [n69_f_D1, n76_gp_log_s]
    ring_nf
    rw [I_sq]
    ring
  have h0 : n76_gp_df 0 = 0 := by
    rw [n76_gp_df, n76_gp_w_zero, hD]; ring
  rw [n76_gp_dh, h0, mul_zero, zero_re]

/-! ### Calculus lemmas -/

/-- If `g(0) = g′(0) = 0` and `g″ ≥ c` on `[−a, a]`, then `g ≥ cλ²/2` there. -/
lemma n76_gp_quad {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (h0 : g 0 = 0) (h1 : g1 0 = 0) {a c : ℝ}
    (hc : ∀ x, |x| ≤ a → c ≤ g2 x) {x : ℝ} (hx : |x| ≤ a) : c * x ^ 2 / 2 ≤ g x := by
  set k : ℝ → ℝ := fun t ↦ g t - c * t ^ 2 / 2
  set k1 : ℝ → ℝ := fun t ↦ g1 t - c * t
  have hk : ∀ t, HasDerivAt k (k1 t) t := fun t ↦ by
    have := (hg t).sub (((hasDerivAt_pow 2 t).const_mul c).div_const 2)
    refine this.congr_deriv ?_
    simp only [k1]; push_cast; ring
  have hk1 : ∀ t, HasDerivAt k1 (g2 t - c) t := fun t ↦ by
    have := (hg1 t).sub ((hasDerivAt_id t).const_mul c)
    refine this.congr_deriv ?_
    simp
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t ↦ (hk t).continuousAt
  have hk1c : Continuous k1 := continuous_iff_continuousAt.2 fun t ↦ (hk1 t).continuousAt
  have hk0 : k 0 = 0 := by simp [k, h0]
  have hk10 : k1 0 = 0 := by simp [k1, h1]
  suffices 0 ≤ k x by simp only [k] at this; linarith
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k1 hx0 hkc.continuousOn
      fun t _ ↦ hk t
    obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope k1 (fun t ↦ g2 t - c) hξ.2
      hk1c.continuousOn fun t _ ↦ hk1 t
    have hηa : |η| ≤ a := by
      rw [abs_le] at hx ⊢; constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
    have hpos : 0 ≤ g2 η - c := by linarith [hc η hηa]
    rw [hk10] at hηe
    have hξneg : ξ < 0 := hξ.2
    have hk1ξ : k1 ξ ≤ 0 := by
      have : (0 - k1 ξ) / (0 - ξ) ≥ 0 := by rw [← hηe]; exact hpos
      have h' : 0 < 0 - ξ := by linarith
      rw [ge_iff_le, le_div_iff₀ h'] at this; linarith
    rw [hk0] at hξe
    have h' : 0 < 0 - x := by linarith
    have : k1 ξ * (0 - x) = 0 - k x := by rw [hξe]; field_simp
    nlinarith
  · simp [hk0]
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k1 hx0 hkc.continuousOn
      fun t _ ↦ hk t
    obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope k1 (fun t ↦ g2 t - c) hξ.1
      hk1c.continuousOn fun t _ ↦ hk1 t
    have hηa : |η| ≤ a := by
      rw [abs_le] at hx ⊢; constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
    have hpos : 0 ≤ g2 η - c := by linarith [hc η hηa]
    rw [hk10] at hηe
    have hk1ξ : 0 ≤ k1 ξ := by
      have : (k1 ξ - 0) / (ξ - 0) ≥ 0 := by rw [← hηe]; exact hpos
      have h' : 0 < ξ - 0 := by linarith [hξ.1]
      rw [ge_iff_le, le_div_iff₀ h'] at this; linarith
    rw [hk0] at hξe
    have : k1 ξ * (x - 0) = k x - 0 := by rw [hξe]; field_simp
    nlinarith

/-- Convexity on `[p, ∞)`: if `g″ ≥ 0` there and `p < q`, then for `x ≥ q`
`g(x) ≥ g(q) + (x − q)·(g(q) − g(p))/(q − p)`. -/
lemma n76_gp_tail_right {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {p q : ℝ} (hpq : p < q) (hc : ∀ x, p ≤ x → 0 ≤ g2 x)
    {x : ℝ} (hx : q ≤ x) : g q + (x - q) * ((g q - g p) / (q - p)) ≤ g x := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun t ↦ (hg1 t).continuousAt
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g g1 hpq hgc.continuousOn fun t _ ↦ hg t
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope g g1 hx hgc.continuousOn fun t _ ↦ hg t
    have hξζ : ξ < ζ := by linarith [hξ.2, hζ.1]
    obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope g1 g2 hξζ hg1c.continuousOn
      fun t _ ↦ hg1 t
    have h2 : 0 ≤ g2 η := hc η (by linarith [hξ.1, hη.1])
    have hmono : g1 ξ ≤ g1 ζ := by
      have : 0 ≤ (g1 ζ - g1 ξ) / (ζ - ξ) := hηe ▸ h2
      rw [le_div_iff₀ (by linarith)] at this; linarith
    rw [← hξe]
    have h' : g x - g q = g1 ζ * (x - q) := by rw [hζe]; field_simp
    nlinarith
  · simp

/-- Convexity on `(−∞, p]`: if `g″ ≥ 0` there and `q < p`, then for `x ≤ q`
`g(x) ≥ g(q) + (q − x)·(g(q) − g(p))/(p − q)`. -/
lemma n76_gp_tail_left {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {p q : ℝ} (hqp : q < p) (hc : ∀ x, x ≤ p → 0 ≤ g2 x)
    {x : ℝ} (hx : x ≤ q) : g q + (q - x) * ((g q - g p) / (p - q)) ≤ g x := by
  have hg' : ∀ t, HasDerivAt (fun s ↦ g (-s)) (-g1 (-t)) t := fun t ↦ by
    have := (hg (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  have hg1' : ∀ t, HasDerivAt (fun s ↦ -g1 (-s)) (g2 (-t)) t := fun t ↦ by
    have h0 : HasDerivAt (fun s ↦ g1 (-s)) (-g2 (-t)) t := by
      simpa [Function.comp_def] using (hg1 (-t)).comp t (hasDerivAt_neg t)
    have h1 := h0.neg
    rw [neg_neg] at h1
    exact h1
  have := n76_gp_tail_right hg' hg1' (p := -p) (q := -q) (by linarith)
    (fun t ht ↦ hc (-t) (by linarith)) (x := -x) (by linarith)
  simp only [neg_neg] at this
  have e : (-x - -q) * ((g q - g p) / (-q - -p)) = (q - x) * ((g q - g p) / (p - q)) := by
    ring_nf
  linarith

/-! ### The two directions -/

lemma n76_gp_sin12_ge : 1 / 4 ≤ Real.sin (π / 12) := by
  have h := Real.sin_gt_sub_cube (x := π / 12) (by positivity)
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hx3 : (π / 12) ^ 3 ≤ (0.2625 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  norm_num at hx3
  linarith

lemma n76_gp_exp3 : 13 ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
  norm_num at this
  linarith

/-- `h_φ″ = ½Re c + ½Re(c/(1 − z))` with `c = e^{−iφ}e^{2iθ}`, `z = e^{iû}`. -/
lemma n76_gp_H2_eq (φ l : ℝ) : n76_gp_H2 φ l = (cexp (-(φ * I)) * n76_gp_eth ^ 2).re / 2 +
    (cexp (-(φ * I)) * n76_gp_eth ^ 2 / (1 - cexp (I * n76_gp_w l))).re / 2 := by
  have hz : 1 - cexp (I * n76_gp_w l) ≠ 0 := by
    intro h
    have h1 : cexp (I * n76_gp_w l) = 1 := by linear_combination -h
    rcases lt_or_ge l 0 with hl | hl
    · have := congrArg norm h1
      rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
      linarith [n76_gp_neg_im hl]
    · exact n69_f_ne_one (n76_gp_G_cases (n76_gp_mem_G hl)).2 h1
  have e : cexp (-(φ * I)) * n76_gp_eth ^ 2 * (1 - -cexp (I * n76_gp_w l) /
      (1 - cexp (I * n76_gp_w l)) / 2) = cexp (-(φ * I)) * n76_gp_eth ^ 2 / 2 +
      cexp (-(φ * I)) * n76_gp_eth ^ 2 / (1 - cexp (I * n76_gp_w l)) / 2 := by
    field_simp; ring
  rw [n76_gp_H2, n69_f_S, e, add_re, div_ofNat_re, div_ofNat_re]

/-- `h_φ″ ≥ 0` for `|λ| ≥ 12` when `Re(e^{−iφ}e^{2iθ}) ≥ 1/2` and `|e^{−iφ}e^{2iθ}| = 1`. -/
lemma n76_gp_H2_tail {φ : ℝ} (hc : 1 / 2 ≤ (cexp (-(φ * I)) * n76_gp_eth ^ 2).re) {l : ℝ}
    (hl : 12 ≤ |l|) : 0 ≤ n76_gp_H2 φ l := by
  set c := cexp (-(φ * I)) * n76_gp_eth ^ 2
  have hcn : ‖c‖ = 1 := by
    rw [norm_mul, norm_pow, n76_gp_eth, Complex.norm_exp, Complex.norm_exp]; simp
  set z := cexp (I * n76_gp_w l)
  have hzn : ‖z‖ = Real.exp (-(l * Real.sin (π / 12))) := by
    rw [n69_f_norm_eI, n76_gp_w_im]
  have hs := n76_gp_sin12_ge
  have he3 := n76_gp_exp3
  rw [n76_gp_H2_eq]
  rcases le_or_gt 0 l with h0 | h0
  · rw [abs_of_nonneg h0] at hl
    have hz : ‖z‖ ≤ 1 / 13 := by
      rw [hzn]
      have h1 : Real.exp (-(l * Real.sin (π / 12))) ≤ Real.exp (-3) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 : Real.exp (-3) ≤ 1 / 13 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      linarith
    have h1z : 12 / 13 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have key : c / (1 - z) = c + c * z / (1 - z) := by
      have : 1 - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1z; linarith
      field_simp; ring
    have hb : ‖c * z / (1 - z)‖ ≤ 1 / 12 := by
      rw [norm_div, norm_mul, hcn, one_mul, div_le_iff₀ (by linarith)]
      linarith
    have hre := (Complex.abs_re_le_norm (c * z / (1 - z))).trans hb
    rw [abs_le] at hre
    rw [key, add_re]
    linarith [hre.1]
  · rw [abs_of_neg h0] at hl
    have hz : 13 ≤ ‖z‖ := by
      rw [hzn]
      exact he3.trans (Real.exp_le_exp.2 (by nlinarith))
    have h1z : 12 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le z (1 : ℂ); rw [norm_one, norm_sub_rev] at this; linarith
    have hb : ‖c / (1 - z)‖ ≤ 1 / 12 := by
      rw [norm_div, hcn, div_le_iff₀ (by linarith)]
      linarith
    have hre := (Complex.abs_re_le_norm (c / (1 - z))).trans hb
    rw [abs_le] at hre
    linarith [hre.1]

lemma n76_gp_c_re (φ : ℝ) : (cexp (-(φ * I)) * n76_gp_eth ^ 2).re = Real.cos (π / 6 - φ) := by
  rw [n76_gp_eth, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [show -((φ : ℂ) * I) + ((2 : ℕ) : ℂ) * (((π / 12 : ℝ) : ℂ) * I) = ((π / 6 - φ : ℝ) : ℂ) * I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]

/-- The common part of the argument for one direction, given the certificates. -/
lemma n76_gp_dir {φ : ℝ} {em : CBall} (he : CBall.Mem (cexp (-(φ * I))) em)
    (hc : 1 / 2 ≤ (cexp (-(φ * I)) * n76_gp_eth ^ 2).re)
    {Lp Ln : List (ℤ × ℤ × ℕ)} {M : List ℤ} {ρ : ℤ} {N : ℕ}
    (hp : n76_gp_chain em n76_gp_D 524288 Lp = true)
    (hpl : n76_gp_last 524288 Lp = 13631488)
    (hn : n76_gp_chain em n76_gp_D (-13631488) Ln = true)
    (hnl : n76_gp_last (-13631488) Ln = -524288)
    (h2 : n76_gp_chain2 em n76_gp_D (-524288) M = true)
    (h2l : n76_gp_last2 (-524288) M = 524288)
    (htp : n76_gp_twoOK em 12582912 13631488 n76_gp_D ρ N = true)
    (htn : n76_gp_twoOK em (-12582912) (-13631488) n76_gp_D ρ N = true)
    (l : ℝ) : 0.05 * min (l ^ 2) |l| ≤ n76_gp_h φ l := by
  have hD : (0 : ℤ) < n76_gp_D := by norm_num [n76_gp_D]
  have hDr : ((n76_gp_D : ℤ) : ℝ) = 1048576 := by norm_num [n76_gp_D]
  have hg := n76_gp_hasDerivAt_h φ
  have hg1 := n76_gp_hasDerivAt_dh φ
  -- (i) near 0
  have hnear : ∀ x : ℝ, |x| ≤ 1 / 2 → 0.1 ≤ n76_gp_H2 φ x := by
    intro x hx
    cases M with
    | nil => simp [n76_gp_last2] at h2l
    | cons b t =>
      refine n76_gp_chain2_sound he hD t (-524288) b h2 x ?_ ?_
      · rw [hDr]; rw [abs_le] at hx; push_cast; linarith [hx.1]
      · rw [h2l, hDr]; rw [abs_le] at hx; push_cast; linarith [hx.2]
  -- (iv) the tails
  have htail : ∀ x : ℝ, 12 ≤ |x| → 0 ≤ n76_gp_H2 φ x := fun x hx ↦ n76_gp_H2_tail hc hx
  obtain ⟨tp1, tp2⟩ := n76_gp_twoOK_sound he hD htp
  obtain ⟨tn1, tn2⟩ := n76_gp_twoOK_sound he hD htn
  rw [hDr] at tp1 tp2 tn1 tn2
  norm_num at tp1 tp2 tn1 tn2
  rcases le_or_gt |l| (1 / 2) with hl | hl
  · have hq := n76_gp_quad hg hg1 (n76_gp_h_zero φ) (n76_gp_dh_zero φ) hnear hl
    have : min (l ^ 2) |l| ≤ l ^ 2 := min_le_left _ _
    nlinarith
  rcases le_or_gt |l| 13 with hl2 | hl2
  · rcases le_or_gt 0 l with h0 | h0
    · rw [abs_of_nonneg h0] at hl hl2
      cases Lp with
      | nil => simp [n76_gp_last] at hpl
      | cons b t =>
        obtain ⟨b1, b2, b3⟩ := b
        refine n76_gp_chain_sound he hD t 524288 b1 b2 b3 hp l ?_ ?_
        · rw [hDr]; push_cast; linarith
        · rw [hpl, hDr]; push_cast; linarith
    · rw [abs_of_neg h0] at hl hl2
      cases Ln with
      | nil => simp [n76_gp_last] at hnl
      | cons b t =>
        obtain ⟨b1, b2, b3⟩ := b
        refine n76_gp_chain_sound he hD t (-13631488) b1 b2 b3 hn l ?_ ?_
        · rw [hDr]; push_cast; linarith
        · rw [hnl, hDr]; push_cast; linarith
  · have hmin : min (l ^ 2) |l| ≤ |l| := min_le_right _ _
    rcases le_or_gt 0 l with h0 | h0
    · rw [abs_of_nonneg h0] at hl2 hmin ⊢
      have := n76_gp_tail_right hg hg1 (p := 12) (q := 13) (by norm_num)
        (fun x hx ↦ htail x (by rw [abs_of_nonneg (by linarith)]; exact hx)) hl2.le
      have hd : (n76_gp_h φ 13 - n76_gp_h φ 12) / (13 - 12) = n76_gp_h φ 13 - n76_gp_h φ 12 := by
        norm_num
      rw [hd] at this
      have hm2 : (l - 13) * 0.05 ≤ (l - 13) * (n76_gp_h φ 13 - n76_gp_h φ 12) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · rw [abs_of_neg h0] at hl2 hmin ⊢
      have := n76_gp_tail_left hg hg1 (p := -12) (q := -13) (by norm_num)
        (fun x hx ↦ htail x (by rw [abs_of_neg (by linarith)]; linarith)) (x := l) (by linarith)
      have hd : (n76_gp_h φ (-13) - n76_gp_h φ (-12)) / (-12 - -13) =
          n76_gp_h φ (-13) - n76_gp_h φ (-12) := by norm_num
      rw [hd] at this
      have hm2 : (-13 - l) * 0.05 ≤ (-13 - l) * (n76_gp_h φ (-13) - n76_gp_h φ (-12)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith

/-- **v228 Lemma P293** for `φ = π/12`. -/
lemma n76_gp_dir_a (l : ℝ) : 0.05 * min (l ^ 2) |l| ≤ n76_gp_h (π / 12) l := by
  have he : CBall.Mem (cexp (-(((π / 12 : ℝ) : ℂ) * I))) n76_gp_emaB := n76_gp_mem_ema
  refine n76_gp_dir he ?_ n76_gp_cert_ap n76_gp_last_ap n76_gp_cert_an n76_gp_last_an
    n76_gp_cert2_a n76_gp_last2_a n76_gp_two_ap n76_gp_two_an l
  rw [n76_gp_c_re, show π / 6 - π / 12 = π / 12 by ring]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (x := π / 12) (y := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at this
  linarith

/-- **v228 Lemma P293** for `φ = π/2`. -/
lemma n76_gp_dir_b (l : ℝ) : 0.05 * min (l ^ 2) |l| ≤ n76_gp_h (π / 2) l := by
  have he : CBall.Mem (cexp (-(((π / 2 : ℝ) : ℂ) * I))) n76_gp_embB := n76_gp_mem_emb
  refine n76_gp_dir he ?_ n76_gp_cert_bp n76_gp_last_bp n76_gp_cert_bn n76_gp_last_bn
    n76_gp_cert2_b n76_gp_last2_b n76_gp_two_bp n76_gp_two_bn l
  rw [n76_gp_c_re, show π / 6 - π / 2 = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]

/-! ### The reduction to two directions -/

lemma n76_gp_h_eq (φ l : ℝ) :
    n76_gp_h φ l = Real.cos φ * (n76_gp_f l).re + Real.sin φ * (n76_gp_f l).im := by
  rw [n76_gp_h, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- **v228 Lemma P293** (`𝔏` is a line of descent): for `π/12 ≤ φ ≤ π/2` and all real `λ`,
`h_φ(λ) ≥ 0.05·min(λ², |λ|)`, where `h_φ(λ) = Re[e^{−iφ}(Φ(u_s) − Φ(u_s + λe^{iθ}))]`,
`θ = π/12`, `u_s = −π/6`, `Φ(u) = −u²/2 + Li₂(e^{iû})/2`, `û = u + π/2`.

Scope: `Li₂(e^{iû})` continued as in Lemma P292 (b) (`n69_f_L`: the series for `Im û ≥ 0`, the
inversion formula below); the four certificates of the text (`h″ ≥ 0.1` on `|λ| ≤ 1/2`, `h` on
`1/2 ≤ |λ| ≤ 13`, the values at `±12`, `±13`) are kernel-checked ball computations
(`MockTheta.N76GP293C`; the convexity step uses `h(±13) − h(±12)` instead of `h′(±13)`);
nothing of the text is left out.

[formalises: v228 Lemma P293] -/
theorem n76_gp_P293 {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) (l : ℝ) :
    0.05 * min (l ^ 2) |l| ≤ n76_gp_h φ l := by
  set m := 0.05 * min (l ^ 2) |l|
  have hm0 : 0 ≤ m := by positivity
  have ha := n76_gp_dir_a l
  have hb := n76_gp_dir_b l
  have hc12 : 0 < Real.cos (π / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set A := Real.cos φ / Real.cos (π / 12)
  set B := Real.sin (φ - π / 12) / Real.cos (π / 12)
  have hA : 0 ≤ A := div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩)
    hc12.le
  have hB : 0 ≤ B := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])) hc12.le
  have hAB : 1 ≤ A + B := by
    rw [← add_div, le_div_iff₀ hc12, one_mul]
    have e1 : Real.sin (φ - π / 12) = Real.cos (7 * π / 12 - φ) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have e2 := Real.cos_add_cos (x := φ) (y := 7 * π / 12 - φ)
    have e3 := Real.cos_add_cos (x := π / 12) (y := π / 2)
    rw [Real.cos_pi_div_two, add_zero] at e3
    rw [e1, e2, e3]
    have hc7 : 0 < Real.cos ((π / 12 + π / 2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have e4 : |(π / 12 - π / 2) / 2| = 5 * π / 24 := by
      rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
    have h5 : |(φ - (7 * π / 12 - φ)) / 2| ≤ 5 * π / 24 := by
      rw [abs_le]; constructor <;> linarith
    have hmono : Real.cos ((π / 12 - π / 2) / 2) ≤ Real.cos ((φ - (7 * π / 12 - φ)) / 2) := by
      rw [← Real.cos_abs ((π / 12 - π / 2) / 2), ← Real.cos_abs ((φ - (7 * π / 12 - φ)) / 2), e4]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h5
    rw [show (φ + (7 * π / 12 - φ)) / 2 = (π / 12 + π / 2) / 2 by ring]
    nlinarith
  have hdec : n76_gp_h φ l = A * n76_gp_h (π / 12) l + B * n76_gp_h (π / 2) l := by
    rw [n76_gp_h_eq, n76_gp_h_eq, n76_gp_h_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [A, B]
    rw [Real.sin_sub]
    field_simp
    ring
  rw [hdec]
  have t1 := mul_le_mul_of_nonneg_left ha hA
  have t2 := mul_le_mul_of_nonneg_left hb hB
  have t3 : 0 ≤ (A + B - 1) * m := mul_nonneg (by linarith) hm0
  simp only [m] at t3 ⊢
  nlinarith

end MockTheta.N76
