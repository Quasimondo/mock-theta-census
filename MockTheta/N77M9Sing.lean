module

public import MockTheta.N77M9Whole
public import MockTheta.N51Dec
public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# The singularity of the Borel transform in Theorem 308 (3)

* `n77_m9_W_ex`: the root `W` of `W² + W = e^{−2πia}` with `Im W < 0` (`0 < a < 1`);
* `n77_m9_FI_ne`: `I(a/b) ≠ 0` for small real `x > 0` (v19 Theorem 7, `N51.n51_dec_thm7`);
* `n77_m9_borelSum_rotate`: Borel sums along two rays agree when `B` is holomorphic on the
  closed sector between them with an exponential bound (`ray_rotate_of_sector_bound_exp`);
* `n77_m9_thm308_sing`: for `a ∈ [0.10, 0.11]`, `B(z; ·)` has no holomorphic continuation of
  exponential type to a neighbourhood of the closed sector `−111° ≤ arg ξ ≤ −35.5°`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N51 MockTheta.N62

/-- The root `W` of `W² + W = e^{−2πia}` with `Im W < 0`. -/
lemma n77_m9_W_ex {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) ∧ W.im < 0 := by
  have hpi := Real.pi_pos
  set c : ℂ := 1 + 4 * cexp (-(2 * π * I * a))
  set s : ℂ := c ^ ((2 : ℕ)⁻¹ : ℂ)
  have hs : s ^ 2 = c := Complex.cpow_nat_inv_pow c two_ne_zero
  have he : cexp (-(2 * π * I * a)) = ((Real.cos (2 * π * a) : ℝ) : ℂ) -
      ((Real.sin (2 * π * a) : ℝ) : ℂ) * I := by
    rw [show -(2 * π * I * (a : ℂ)) = ((-(2 * π * a) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hci : c.im = -(4 * Real.sin (2 * π * a)) := by
    simp [c, he, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hcr : c.re = 1 + 4 * Real.cos (2 * π * a) := by
    simp [c, he, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hsi : s.im ≠ 0 := by
    intro h0
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have hs2 : c = ((s.re ^ 2 : ℝ) : ℂ) := by
      rw [← hs]; conv_lhs => rw [hsr]
      push_cast; ring
    have him : c.im = 0 := by rw [hs2, ofReal_im]
    have hre : 0 ≤ c.re := by rw [hs2, ofReal_re]; positivity
    rw [hci] at him; rw [hcr] at hre
    have hsin : Real.sin (2 * π * a - π) = 0 := by rw [Real.sin_sub_pi]; linarith
    have h1 : 0 < 2 * π * a := by positivity
    have h2 : 2 * π * a < 2 * π := by nlinarith
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin
    have hcos : Real.cos (2 * π * a) = -1 := by
      rw [show 2 * π * a = π by linarith, Real.cos_pi]
    linarith
  rcases lt_or_gt_of_ne hsi with h | h
  · refine ⟨(-1 + s) / 2, ?_, by simp; linarith⟩
    have : ((-1 + s) / 2) ^ 2 + (-1 + s) / 2 = (s ^ 2 - 1) / 4 := by ring
    rw [this, hs]; simp only [c]; ring
  · refine ⟨(-1 - s) / 2, ?_, by simp; linarith⟩
    have : ((-1 - s) / 2) ^ 2 + (-1 - s) / 2 = (s ^ 2 - 1) / 4 := by ring
    rw [this, hs]; simp only [c]; ring

/-- **`I(a/b) ≠ 0` for small real `x > 0`** (v19 Theorem 7). -/
lemma n77_m9_FI_ne {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ → n29_FI (π / 18) x ((a : ℂ) / z9_b x) ≠ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW, hWi⟩ := n77_m9_W_ex ha0 ha1
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_thm7 ha0 ha1 hW hWi (δ := π / 18) (by positivity)
    (by linarith)
  refine ⟨min x₁ (1 / (2 * (|C| + 1))), lt_min hx₁ (by positivity), fun x hx hxx h0 ↦ ?_⟩
  have hb := h x hx (hxx.trans (min_le_left _ _))
  rw [h0, zero_sub, norm_neg] at hb
  set M := 1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^
    (1 / 2 : ℂ) * cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
      V189.Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have h1W : 1 + W ≠ 0 := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun e ↦ by
    have : (1 + 2 * W).im = 0 := by rw [e]; simp
    simp at this; linarith
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hM : M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by simp [hpic, hb0]) ?_) (Complex.exp_ne_zero _)
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpic)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpic) I_ne_zero) hx0)) h1W) h2W
  have hn := norm_pos_iff.2 hM
  have hxC : C * x < 1 := by
    have h2 : x ≤ 1 / (2 * (|C| + 1)) := hxx.trans (min_le_right _ _)
    have h3 : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx.le
    have h4 : |C| * x ≤ |C| / (2 * (|C| + 1)) := by
      rw [mul_comm]; calc x * |C| ≤ 1 / (2 * (|C| + 1)) * |C| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = _ := by ring
    have h5 : |C| / (2 * (|C| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
    linarith
  have : ‖M‖ ≤ C * x * ‖M‖ := hb
  nlinarith

/-- `Re(e^{iθ}/t) = −sin θ/(2πx)` at real `x > 0`, `t = −2πix`. -/
lemma n77_m9_re_ray {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    (cexp (θ * I) / n62_s_t x).re = -Real.sin θ / (2 * π * x) := by
  have hpi := Real.pi_pos
  have e : cexp (θ * I) / n62_s_t x = ((-Real.sin θ / (2 * π * x) : ℝ) : ℂ) +
      ((Real.cos θ / (2 * π * x) : ℝ) : ℂ) * I := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [n62_s_t, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **Rotating the Borel sum** across a closed sector `θ₁ ≤ arg ξ ≤ θ₂` (opening `≤ 90°`) on
which `B` is holomorphic and `|B(ξ)| ≤ C·e^{|K|(a+c)}` at `ξ = a·e^{iθ₁} + c·e^{iθ₂}`, for `t`
with `Re(e^{iθᵢ}/t) > |K|`. -/
lemma n77_m9_borelSum_rotate {θ₁ θ₂ : ℝ} {B : ℂ → ℂ}
    {C K : ℝ} (hd : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      DifferentiableAt ℂ B (a * cexp (θ₁ * I) + c * cexp (θ₂ * I)))
    (hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖B (a * cexp (θ₁ * I) + c * cexp (θ₂ * I))‖ ≤ C * Real.exp (|K| * (a + c)))
    {t : ℂ} (h1 : |K| < (cexp (θ₁ * I) / t).re) (h2 : |K| < (cexp (θ₂ * I) / t).re) :
    borelSum θ₁ B t = borelSum θ₂ B t := by
  set v := cexp (θ₁ * I); set w := cexp (θ₂ * I)
  set m := min (v / t).re (w / t).re
  have hm : |K| < m := lt_min h1 h2
  set f : ℂ → ℂ := fun ξ ↦ cexp (-(ξ / t)) * B ξ
  have hdf : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (0 + a * v + c * w) :=
    fun a ha c hc ↦ by
      rw [zero_add]
      exact ((differentiableAt_id.div_const t).neg.cexp).mul (hd a c ha hc)
  have hbf : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ a + c →
      ‖f (0 + a * v + c * w)‖ ≤ C * Real.exp (-((m - |K|) * (a + c))) := by
    intro a c ha hc _
    rw [zero_add]
    simp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((a * v + c * w) / t)).re = -(a * (v / t).re + c * (w / t).re) := by
      rw [neg_re, add_div, add_re, mul_div_assoc, mul_div_assoc, re_ofReal_mul, re_ofReal_mul]
    rw [hre]
    have e1 : a * m + c * m ≤ a * (v / t).re + c * (w / t).re := by
      have := min_le_left (v / t).re (w / t).re
      have := min_le_right (v / t).re (w / t).re
      nlinarith
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hb 0 0 le_rfl le_rfl); nlinarith [Real.exp_pos (|K| * (0 + 0))]
    calc Real.exp (-(a * (v / t).re + c * (w / t).re)) * ‖B (a * v + c * w)‖ ≤
        Real.exp (-(a * m + c * m)) * (C * Real.exp (|K| * (a + c))) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hb a c ha hc) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = C * Real.exp (-((m - |K|) * (a + c))) := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨-, -, heq⟩ := ray_rotate_of_sector_bound_exp (g := 0) hdf (sub_pos.2 hm)
    (R₀ := 0) fun a c ha hc h ↦ hbf a c ha hc h
  unfold borelSum laplaceRay
  congr 1
  have ev : ∀ (u : ℂ), (fun r : ℝ ↦ f (0 + r * u) * u) =
      fun r : ℝ ↦ cexp (-(u * r / t)) * B (u * r) * u := fun u ↦ by
    funext r; simp only [f, zero_add, mul_comm (r : ℂ) u]
  rw [ev v, ev w] at heq
  exact heq

/-- **The singularity of Theorem 308 (3)**: for `a ∈ [0.10, 0.11]` no function `B̂`, holomorphic
on a `ρ`-neighbourhood of the closed sector `Σ = {−111° ≤ arg ξ ≤ −35.5°} ∪ {0}` with
`|B̂(ξ)| ≤ C·e^{K|ξ|}` on `Σ`, equals `Σ c_k(z)ξᵏ/k!` near `0`. -/
theorem n77_m9_thm308_sing {a : ℝ} (ha1 : 10 / 100 ≤ a) (ha2 : a ≤ 11 / 100) :
    ¬ ∃ (Bh : ℂ → ℂ) (ρ C K : ℝ), 0 < ρ ∧
      DifferentiableOn ℂ Bh {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-111)) (n77_m9_deg (-71) / 2),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ θ ∈ Icc (n77_m9_deg (-111)) (n77_m9_deg (-71) / 2), ∀ r : ℝ, 0 ≤ r →
        ‖Bh (r * cexp (θ * I))‖ ≤ C * Real.exp (K * r)) ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bh ξ)) := by
  rintro ⟨Bh, ρ, C, K, hρ, hd, hb, hs⟩
  have hpi := Real.pi_pos
  set θB := n77_m9_deg (-111)
  set θA := n77_m9_deg (-71) / 2
  have hθB : θB = -(111 * π / 180) := by simp only [θB, n77_m9_deg]; push_cast; ring
  have hθA : θA = -(71 * π / 360) := by simp only [θA, n77_m9_deg]; push_cast; ring
  have hBA : θB ≤ θA := by rw [hθA, hθB]; nlinarith
  have hΔ : θA - θB ≤ π / 2 := by rw [hθA, hθB]; nlinarith
  obtain ⟨R, hR, hjump⟩ := n77_m9_thm308F_jump
  obtain ⟨x₂, hx₂, hI⟩ := n77_m9_FI_ne (a := a) (by linarith) (by linarith)
  -- the positive constants of the conditions on `x`
  have hcA : 0 < Real.cos (θA + π / 2) := by
    apply Real.cos_pos_of_mem_Ioo; rw [hθA]; constructor <;> linarith
  have hcB : 0 < Real.cos (θB + π / 2) := by
    apply Real.cos_pos_of_mem_Ioo; rw [hθB]; constructor <;> linarith
  have hsA : 0 < -Real.sin θA := by
    rw [hθA, Real.sin_neg, neg_neg]; apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  have hsB : 0 < -Real.sin θB := by
    rw [hθB, Real.sin_neg, neg_neg]; apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  set x := min (min x₂ (R * min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) / (4 * π)))
    (min (-Real.sin θA) (-Real.sin θB) / (4 * π * (|K| + 1)))
  have hm1 : 0 < min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) := lt_min hcA hcB
  have hm2 : 0 < min (-Real.sin θA) (-Real.sin θB) := lt_min hsA hsB
  have hx : 0 < x := lt_min (lt_min hx₂ (by positivity)) (by positivity)
  have hxa : x ≤ R * min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) / (4 * π) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hxb : x ≤ min (-Real.sin θA) (-Real.sin θB) / (4 * π * (|K| + 1)) := min_le_right _ _
  have hxR : ∀ cθ : ℝ, min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) ≤ cθ →
      2 * π * x < R * cθ := fun cθ hc ↦ by
    have : 4 * π * x ≤ R * min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) := by
      rw [le_div_iff₀ (by positivity)] at hxa; linarith
    have : R * min (Real.cos (θA + π / 2)) (Real.cos (θB + π / 2)) ≤ R * cθ :=
      mul_le_mul_of_nonneg_left hc hR.le
    nlinarith
  have hK : ∀ s : ℝ, min (-Real.sin θA) (-Real.sin θB) ≤ s →
      |K| < s / (2 * π * x) := fun s hs' ↦ by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 4 * π * (|K| + 1) * x ≤ min (-Real.sin θA) (-Real.sin θB) := by
      rw [le_div_iff₀ (by positivity)] at hxb; linarith
    nlinarith [abs_nonneg K]
  -- the jump with `B_A = B_B = B̂`
  have hstrip : ∀ θ ∈ Icc θB θA, DifferentiableOn ℂ Bh
      {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := fun θ hθ ↦ hd.mono fun ξ hξ ↦ ⟨θ, hθ, hξ⟩
  have hj := hjump a ha1 ha2 x hx (hxR _ (min_le_left _ _)) (hxR _ (min_le_right _ _)) ρ hρ Bh Bh
    (hstrip θA ⟨hBA, le_rfl⟩) (hstrip θB ⟨le_rfl, hBA⟩) hs hs
  -- rotation from `θ_B` to `θ_A`
  have hrot : borelSum θB Bh (n62_s_t x) = borelSum θA Bh (n62_s_t x) := by
    have hsec : ∀ a' c : ℝ, 0 ≤ a' → 0 ≤ c → ∃ θ ∈ Icc θB θA, ∃ r : ℝ, 0 ≤ r ∧
        (a' : ℂ) * cexp (θB * I) + c * cexp (θA * I) = r * cexp (θ * I) := by
      intro a' c ha hc
      obtain ⟨γ', ρ', h1, h2, h3, h4⟩ := n77_m9_sector_pt (γ₁ := -θA) (γ₂ := -θB) (a := c)
        (c := a') (by linarith) (by linarith) hc ha
      have hcos : 0 ≤ Real.cos (-θB - -θA) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,
        by linarith⟩
      have hρ0 : 0 ≤ ρ' := le_trans (mul_nonneg (by linarith) hcos) h3
      refine ⟨-γ', ⟨by linarith, by linarith⟩, ρ', hρ0, ?_⟩
      rw [show (a' : ℂ) * cexp (θB * I) + c * cexp (θA * I) =
        (c : ℂ) * cexp (-((-θA : ℝ) * I)) + a' * cexp (-((-θB : ℝ) * I)) by push_cast; ring_nf,
        h4]; push_cast; ring_nf
    refine n77_m9_borelSum_rotate (C := max C 0) (K := |K|) (fun a' c ha hc ↦ ?_)
      (fun a' c ha hc ↦ ?_) ?_ ?_
    · obtain ⟨θ, hθ, r, hr, he⟩ := hsec a' c ha hc
      rw [he]
      have hmem : (r : ℂ) * cexp (θ * I) ∈ {ξ : ℂ | ∃ θ ∈ Icc θB θA,
          cexp (-(θ * I)) * ξ ∈ borelStrip ρ} :=
        ⟨θ, hθ, (mem_rot_borelStrip_iff θ ρ _).2 ⟨r, hr, by simpa using hρ⟩⟩
      refine hd.differentiableAt (Filter.mem_of_superset (ball_mem_nhds _ hρ) fun ξ hξ ↦ ?_)
      refine ⟨θ, hθ, (mem_rot_borelStrip_iff θ ρ _).2 ⟨r, hr, ?_⟩⟩
      rw [mem_ball, dist_eq_norm] at hξ; exact hξ
    · obtain ⟨θ, hθ, r, hr, he⟩ := hsec a' c ha hc
      rw [he]
      have hr' : r ≤ a' + c := by
        have : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        rw [← this, ← he]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hc, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        linarith
      refine (hb θ hθ r hr).trans ?_
      have e1 : K * r ≤ |(|K|)| * (a' + c) := by
        rw [abs_abs]
        nlinarith [le_abs_self K, abs_nonneg K]
      calc C * Real.exp (K * r) ≤ max C 0 * Real.exp (K * r) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e1) (le_max_right _ _)
    · rw [n77_m9_re_ray hx, abs_abs]; exact hK _ (min_le_right _ _)
    · rw [n77_m9_re_ray hx, abs_abs]; exact hK _ (min_le_left _ _)
  rw [hrot, sub_self] at hj
  have hP : n33_P x ≠ 0 := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    unfold n33_P QSeries.Modular.qOf
    refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne') ?_)
    exact MockTheta.Z7.z7_sqrt_ne hx0
  have hxx : x ≤ x₂ := (min_le_left _ _).trans (min_le_left _ _)
  exact hI x hx hxx (by
    have := hj.symm
    simpa [hP, Complex.exp_ne_zero, I_ne_zero] using this)

end MockTheta.N77
