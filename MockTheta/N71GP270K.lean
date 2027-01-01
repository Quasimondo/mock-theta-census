module

public import MockTheta.N71GP270Defs
public import MockTheta.N71C3Core
public import MockTheta.N71C2Real
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 5: the distance `ℓ(u) ≥ 0.004` from (K)

`ℓ(u) = −Im(ûe^{−iφ}) = Re û·sin φ − Im û·cos φ` (`û = u + π/2`, `φ = arctan σ`). For `u ∈ G_i`:

* `n71_gp_ell_of_im`: `ℓ(u) ≥ 0.0045` if `Im u ≤ 0` (`Re û ≥ 0.15`);
* `n71_gp_ell_of_K`: given (K) (`n71_gp_K`), `ℓ(u) ≥ 0.0045` if `f(u) ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`:
  either `Im û ≤ 0`, or `u ∉ Z` by (K), so `Im û < tan 20°·Re û` and
  `ℓ ≥ (σ − tan 20°)Re û/m ≥ 0.15·(σ − 0.364)/m` (`tan 20° ≤ 0.364`, `n71_gp_tan20`);
* `n71_gp_good_of_ell`: such points, moved up by `s ≤ 0.001`, are good (`n71_gp_good`);
* `n71_gp_GeomLift`: `n71_e_GeomLift M` (the line condition with `ℓ = 0.002` on the lifts of
  `[0, v]`, where `f = (y²/2)e^{iφ} ∈ Y⁽¹⁾_φ`), given (K);
* `n71_gp_mem_Y`, `n71_gp_arg_seg`: membership in `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` from the argument, and the
  arguments on a segment between two points of a sector (for the lifted segments of `𝔓`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-- `ℓ(u) = −Im(ûe^{−iφ})`. -/
def n71_gp_ell (σ : ℝ) (u : ℂ) : ℝ := -((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).im

lemma n71_gp_ell_eq (σ : ℝ) (u : ℂ) :
    n71_gp_ell σ u = (σ * (u.re + π / 2) - u.im) / √(1 + σ ^ 2) := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [n71_gp_ell, n71_gp_im_rot]
  simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
  field_simp
  ring

/-! ### `tan 20° ≤ 0.364` -/

lemma n71_gp_cos20 : (93969 / 100000 : ℝ) ≤ Real.cos (20 / 180 * π) := by
  have h := (n71_c3_cos_of_check (n := 1) (d := 9) (pl := 93969) (ql := 100000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  convert h using 2; push_cast; ring

lemma n71_gp_sin20 : Real.sin (20 / 180 * π) ≤ (34203 / 100000 : ℝ) := by
  have h := (n71_c3_cos_of_check (n := 7) (d := 18) (pl := 0) (ql := 1) (ph := 34203)
    (qh := 100000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).2
  rw [← Real.cos_pi_div_two_sub]
  convert h using 2; push_cast; ring

lemma n71_gp_tan20 : Real.tan (20 / 180 * π) ≤ 0.364 := by
  have hc := n71_gp_cos20
  have hs := n71_gp_sin20
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### `ℓ` on `G_i` -/

lemma n71_gp_Gi_re {u : ℂ} (hu : u ∈ n71_Gi) : 0.15 ≤ u.re + π / 2 ∧ u.re + π / 2 ≤ 2.2 := by
  obtain ⟨h1, h2, -, -⟩ := hu
  have := Real.pi_gt_d6
  have := Real.pi_lt_d6
  constructor <;> linarith

lemma n71_gp_ell_of_im {σ : ℝ} (hσ0 : 0.4 ≤ σ) {u : ℂ} (hu : u ∈ n71_Gi) (him : u.im ≤ 0) :
    0.0045 ≤ n71_gp_ell σ u := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 1 + σ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  obtain ⟨h1, -⟩ := n71_gp_Gi_re hu
  rw [n71_gp_ell_eq, le_div_iff₀ hm]
  nlinarith

theorem n71_gp_ell_of_K (hK : n71_gp_K) {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {u : ℂ}
    (hu : u ∈ n71_Gi) (hY : n71_fi u ∈ n71_gp_Y1 σ ∪ n71_gp_Y2 σ) :
    0.0045 ≤ n71_gp_ell σ u := by
  rcases le_or_gt u.im 0 with him | him
  · exact n71_gp_ell_of_im hσ0 hu him
  have hZ : u ∉ n71_gp_Z := fun hZ ↦ hK σ hσ0 hσ1 u hZ hY
  have hlt : (u + π / 2).im < Real.tan (20 / 180 * π) * (u + π / 2).re := by
    by_contra h
    exact hZ ⟨subset_closure hu, not_lt.1 h⟩
  simp only [add_im, add_re, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, add_zero]
    at hlt
  obtain ⟨h1, -⟩ := n71_gp_Gi_re hu
  have ht := n71_gp_tan20
  have hlt' : u.im < 0.364 * (u.re + π / 2) := by nlinarith
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 100 / 3 * (σ - 0.364) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [n71_gp_ell_eq, le_div_iff₀ hm]
  have : (σ - 0.364) * 0.15 ≤ (σ - 0.364) * (u.re + π / 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- `ℓ(x) ≥ 0.05` on the real axis where `x̂ ≥ 0.19`. -/
lemma n71_gp_ell_real {σ : ℝ} (hσ0 : 0.4 ≤ σ) {x : ℝ} (hx : 0.19 ≤ x + π / 2) :
    0.05 ≤ n71_gp_ell σ x := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 1 + σ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [n71_gp_ell_eq, le_div_iff₀ hm]
  simp only [ofReal_re, ofReal_im, sub_zero]
  nlinarith

/-- `ℓ(u + is) = ℓ(u) − s·cos φ`. -/
lemma n71_gp_ell_shift (σ : ℝ) (u : ℂ) (s : ℝ) :
    n71_gp_ell σ (u + s * I) = n71_gp_ell σ u - s / √(1 + σ ^ 2) := by
  rw [n71_gp_ell_eq, n71_gp_ell_eq]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- Points with `ℓ ≥ 0.003` and `Re û ∈ [0.15, 2.2]`, `Im û ∈ [−1.1, 1.0]`, moved up by
`0 ≤ s ≤ 0.001`, are good. -/
lemma n71_gp_good_of_ell0 {σ : ℝ} (hσ0 : 0.4 ≤ σ) {u : ℂ} (hre : 0.15 ≤ u.re + π / 2)
    (hre1 : u.re + π / 2 ≤ 2.2) (him : -1.1 ≤ u.im) (him1 : u.im ≤ 1.0)
    (hℓ : 0.003 ≤ n71_gp_ell σ u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n71_gp_good σ (u + s * I) := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : 1 ≤ √(1 + σ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsm : s / √(1 + σ ^ 2) ≤ s := div_le_self hs0 hm1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hre
  · simpa using hre1
  · simp; linarith
  · simp; linarith
  · have := n71_gp_ell_shift σ u s
    rw [n71_gp_ell] at this
    linarith

lemma n71_gp_good_of_ell {σ : ℝ} (hσ0 : 0.4 ≤ σ) {u : ℂ} (hu : u ∈ n71_Gi)
    (hℓ : 0.003 ≤ n71_gp_ell σ u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n71_gp_good σ (u + s * I) := by
  obtain ⟨h1, h2⟩ := n71_gp_Gi_re hu
  obtain ⟨-, -, h3, h4⟩ := hu
  exact n71_gp_good_of_ell0 hσ0 h1 h2 h3.le h4.le hℓ hs0 hs1

/-! ### Membership in `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` -/

lemma n71_gp_th_bounds : |n71_gp_th - π / 3| < 1 / 10 ^ 9 := n71_c_Xi_polar.2

lemma n71_gp_th_lt : n71_gp_th < π / 2 := by
  have := n71_gp_th_bounds
  have := Real.pi_gt_three
  rw [abs_lt] at *; linarith

/-- An argument between `φ` and `θ*` and `Re(e^{−iφ}Ξ) ≤ γ` give `Ξ ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`. -/
lemma n71_gp_mem_Y {σ : ℝ} {Ξ : ℂ} (hΞ : Ξ ≠ 0)
    (ha : min (Real.arctan σ) n71_gp_th ≤ arg Ξ) (hb : arg Ξ ≤ max (Real.arctan σ) n71_gp_th)
    (hre : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re ≤ n71_gam σ) :
    Ξ ∈ n71_gp_Y1 σ ∪ n71_gp_Y2 σ := by
  have hφ := Real.arctan_lt_pi_div_two σ
  have hθ := n71_gp_th_lt
  rcases le_or_gt (Real.arctan σ) (arg Ξ) with h | h
  · refine Or.inl ⟨hΞ, h, ?_, hre⟩
    exact hb.trans (max_le hφ.le hθ.le)
  · refine Or.inr ⟨hΞ, ?_, h.le, hre⟩
    rcases min_choice (Real.arctan σ) n71_gp_th with hm | hm
    · rw [hm] at ha; linarith
    · rwa [hm] at ha

/-- On a segment between two points of the right half-plane whose arguments lie in `[α, β]`
(`−π/2 < α`, `β < π/2`), the real part is positive and the argument lies in `[α, β]`. -/
lemma n71_gp_arg_seg {a b : ℂ} {α β : ℝ} (hα : -(π / 2) < α) (hβ : β < π / 2)
    (ha : 0 < a.re) (hb : 0 < b.re) (ha1 : α ≤ arg a) (ha2 : arg a ≤ β) (hb1 : α ≤ arg b)
    (hb2 : arg b ≤ β) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 < (a + l * (b - a)).re ∧ α ≤ arg (a + l * (b - a)) ∧ arg (a + l * (b - a)) ≤ β := by
  have hαβ : α < π / 2 := lt_of_le_of_lt (ha1.trans ha2) hβ
  have hβα : -(π / 2) < β := lt_of_lt_of_le hα (ha1.trans ha2)
  have e1 : (a + l * (b - a)).re = (1 - l) * a.re + l * b.re := by simp; ring
  have e2 : (a + l * (b - a)).im = (1 - l) * a.im + l * b.im := by simp; ring
  have hre : 0 < (a + l * (b - a)).re := by
    rw [e1]
    rcases hl0.eq_or_lt with h | h
    · subst h; simpa using ha
    · nlinarith
  have hA1 := (n71_c2_le_arg_iff ha hα hαβ).1 ha1
  have hA2 := (n71_c2_arg_le_iff ha hβα hβ).1 ha2
  have hB1 := (n71_c2_le_arg_iff hb hα hαβ).1 hb1
  have hB2 := (n71_c2_arg_le_iff hb hβα hβ).1 hb2
  rw [le_div_iff₀ ha] at hA1; rw [div_le_iff₀ ha] at hA2
  rw [le_div_iff₀ hb] at hB1; rw [div_le_iff₀ hb] at hB2
  refine ⟨hre, (n71_c2_le_arg_iff hre hα hαβ).2 ?_, (n71_c2_arg_le_iff hre hβα hβ).2 ?_⟩
  · rw [le_div_iff₀ hre, e1, e2]
    have h1 : 0 ≤ 1 - l := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hA1 h1, mul_le_mul_of_nonneg_left hB1 hl0]
  · rw [div_le_iff₀ hre, e1, e2]
    have h1 : 0 ≤ 1 - l := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hA2 h1, mul_le_mul_of_nonneg_left hB2 hl0]

/-- `arg(r·e^{iθ}) = θ` for `r > 0`, `−π < θ ≤ π`. -/
lemma n71_gp_arg_polar {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) :
    arg ((r : ℂ) * cexp (θ * I)) = θ := by
  rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-! ### The lifts of `[0, v]` (Lemma P270, step 5; the hypothesis of step 6) -/

lemma n71_gp_arctan_bounds {σ : ℝ} (hσ0 : 0.4 ≤ σ) :
    0 < Real.arctan σ ∧ Real.arctan σ < π / 2 :=
  ⟨Real.arctan_pos.2 (by linarith), Real.arctan_lt_pi_div_two σ⟩

/-- `ℓ ≥ 0.0045` on the lifts of `[0, v]`, given (K). -/
theorem n71_gp_ell_lift (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {y : ℝ} (hy : |y| ≤ √(2 * n71_gam σ)) :
    0.0045 ≤ n71_gp_ell σ (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I))) ∧
      M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) ∈ n71_Gi := by
  set s : ℂ := y * cexp ((Real.arctan σ / 2 : ℝ) * I) with hs
  have hγ := n71_e_gam_le σ
  have hγ0 := n71_e_gam_pos σ
  have hsn : ‖s‖ = |y| := by
    rw [hs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hball : s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, hsn]
    exact hy.trans_lt (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hG := M.mapsTo hball
  refine ⟨?_, hG⟩
  rcases eq_or_ne y 0 with hy0 | hy0
  · have : s = 0 := by rw [hs, hy0]; simp
    rw [this, M.zero]
    have hpi := Real.pi_gt_three
    exact le_trans (by norm_num) (n71_gp_ell_real hσ0 (x := -(π / 6)) (by linarith))
  have hf : n71_fi (M.u s) = ((y ^ 2 / 2 : ℝ) : ℂ) * cexp ((Real.arctan σ : ℝ) * I) := by
    rw [M.eq s hball, hs, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hφ := n71_gp_arctan_bounds hσ0
  have hy2 : 0 < y ^ 2 / 2 := by positivity
  refine n71_gp_ell_of_K hK hσ0 hσ1 hG (Or.inl ⟨?_, ?_, ?_, ?_⟩)
  · rw [hf]; exact mul_ne_zero (by exact_mod_cast hy2.ne') (Complex.exp_ne_zero _)
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact hφ.2.le
  · rw [hf, mul_left_comm, ← Complex.exp_add,
      show -((Real.arctan σ : ℝ) : ℂ) * I + (Real.arctan σ : ℝ) * I = 0 by ring,
      Complex.exp_zero, mul_one, ofReal_re]
    have : y ^ 2 ≤ 2 * n71_gam σ := by
      have h := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
      rwa [Real.sq_sqrt (by linarith)] at h
    linarith

/-- The hypothesis of step 6 (`n71_e_GeomLift`), given (K): the line condition with
`ℓ = 0.002` on the lifts of `[0, v]`. -/
theorem n71_gp_GeomLift (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ) :
    n71_e_GeomLift M := by
  refine ⟨0.002, by norm_num, fun σ hσ0 hσ1 y hy ↦ ?_⟩
  obtain ⟨hℓ, hG⟩ := n71_gp_ell_lift hK hρ M hσ0 hσ1 hy
  have hg := n71_gp_good_of_ell hσ0 hG (by linarith) (le_refl 0) (by norm_num)
  simp only [ofReal_zero, zero_mul, add_zero] at hg
  exact (n71_gp_good_spec hσ0 hg).2

end MockTheta.N71
