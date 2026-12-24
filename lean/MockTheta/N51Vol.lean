module

public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# The volume of the z-family saddle points

For `0 < a < 1` let `W` be the root of `W² + W = e^{−2πia}` with `Im W > 0` and `W₇ = −1 − W`.
With `Li₂ = Li2c` (principal branch), `V₁₃(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` at
`w₀ = Log W` and `V₇(w) = −w²/2 − 2πiaw + Li₂(−e^w)` at `w₁ = Log W₇`:

* `n51_vol_rel`: `Im V₇(w₁) = −Im V₁₃(w₀)`;
* `n51_vol_pos`: `Im V₁₃(w₀) < 0`.

Route. `D(z) = Im Li₂(z) + arg(1 − z)·log|z|` (`n51_volD`, the Bloch–Wigner formula).

* Euler's reflection, imaginary part (`n51_vol_im_E`): `Li₂(z) + Li₂(1 − z) + log z·log(1 − z)`
  has derivative `0` on `ℂ ∖ ((−∞, 0] ∪ [1, ∞))` (star-shaped about `1/2`), so it is constant
  there, and its value at `1/2` is real.
* Along a ray (`n51_vol_D_neg`): for `Im z < 0`, `|z| ≤ 1`, `g(t) = D(tz)` (with `log|tz|`) has
  `g(0) = 0` and `g′(t) = log(t|z|)·Im(−z/(1 − tz)) = log(t|z|)·(−Im z)/|1 − tz|² < 0` on
  `(0, 1)`; hence `D(z) < 0`.
* With `L = Log W = x + iθ`, `M = Log(1 + W) = −x + iψ` (`|W|·|1 + W| = 1`), `Log(−W) = L − iπ`,
  `w₁ = M − iπ`: the reflection gives `D(−W) + D(1 + W) = 0` and the relation; `θ + ψ = 2π(1 − a)`
  gives `Im V₁₃(w₀) = D(−W)`. If `|W| ≤ 1`, `D(−W) < 0` by the ray; otherwise `|1 + W| < 1` and
  `D(1 + W) = −D(conj(1 + W)) > 0` (conjugation via the series on the disc).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.N49

/-! ### Euler's reflection, imaginary part -/

/-- `ℂ ∖ ((−∞, 0] ∪ [1, ∞))`. -/
def n51_volS : Set ℂ := {z | z ∈ slitPlane ∧ 1 - z ∈ slitPlane}

/-- `Li₂(z) + Li₂(1 − z) + log z · log(1 − z)`. -/
def n51_volE (z : ℂ) : ℂ := Li2c z + Li2c (1 - z) + Complex.log z * Complex.log (1 - z)

lemma n51_vol_isOpen_S : IsOpen n51_volS :=
  isOpen_slitPlane.inter (isOpen_slitPlane.preimage (by fun_prop))

lemma n51_vol_half_mem : (1 / 2 : ℂ) ∈ n51_volS := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩ <;> norm_num

lemma n51_vol_starConvex_S : StarConvex ℝ (1 / 2 : ℂ) n51_volS := by
  intro z hz s t hs ht hst
  obtain ⟨h1, h2⟩ := hz
  rw [mem_slitPlane_iff] at h1 h2
  have hre : (s • (1 / 2 : ℂ) + t • z).re = s / 2 + t * z.re := by
    simp; ring
  have him : (s • (1 / 2 : ℂ) + t • z).im = t * z.im := by simp
  refine ⟨?_, ?_⟩ <;> rw [mem_slitPlane_iff]
  · by_cases hzi : z.im = 0
    · have h1' : 0 < z.re := by tauto
      left; rw [hre]; nlinarith [mul_nonneg ht h1'.le]
    · rcases eq_or_lt_of_le ht with h | h
      · left; rw [hre, ← h]; linarith
      · right; rw [him]; exact mul_ne_zero h.ne' hzi
  · by_cases hzi : z.im = 0
    · have h2' : 0 < 1 - z.re := by simpa [hzi] using h2
      left; simp only [sub_re, one_re]; rw [hre]; nlinarith [mul_nonneg ht h2'.le]
    · rcases eq_or_lt_of_le ht with h | h
      · left; simp only [sub_re, one_re]; rw [hre, ← h]; linarith
      · right; simp only [sub_im, one_im]; rw [him]; simpa using mul_ne_zero h.ne' hzi

lemma n51_vol_hasDerivAt_E {z : ℂ} (hz : z ∈ n51_volS) : HasDerivAt n51_volE 0 z := by
  obtain ⟨h1, h2⟩ := hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero h1
  have hz1 : 1 - z ≠ 0 := slitPlane_ne_zero h2
  have hA := hasDerivAt_Li2c (show z ∈ Uslit from h2)
  have hB := (hasDerivAt_Li2c (show 1 - z ∈ Uslit by
    show 1 - (1 - z) ∈ slitPlane; rwa [sub_sub_cancel])).comp z ((hasDerivAt_id' z).const_sub 1)
  have hC := Complex.hasDerivAt_log h1
  have hD := (Complex.hasDerivAt_log h2).comp z ((hasDerivAt_id' z).const_sub 1)
  have := (hA.add hB).add (hC.mul hD)
  convert this using 1
  · funext w; rfl
  rw [fL_eq hz0, fL_eq hz1, sub_sub_cancel]
  simp only [Function.comp_apply]
  field_simp
  ring

lemma n51_vol_Li2c_half_im : (Li2c (1 / 2)).im = 0 := by
  rw [Li2c_eq_Li2 (by norm_num) (by norm_num)]
  have h := n49_Li2_conj (1 / 2)
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := Complex.ext (by simp) (by simp)
  rw [hc] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- Euler's reflection, imaginary part: `Im(Li₂(z) + Li₂(1 − z) + log z·log(1 − z)) = 0`
on `ℂ ∖ ((−∞, 0] ∪ [1, ∞))`. -/
theorem n51_vol_im_E {z : ℂ} (hz : z ∈ n51_volS) : (n51_volE z).im = 0 := by
  have hc := n51_vol_isOpen_S.is_const_of_deriv_eq_zero
    (n51_vol_starConvex_S.isPathConnected n51_vol_half_mem).isConnected.isPreconnected
    (fun x hx ↦ (n51_vol_hasDerivAt_E hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (n51_vol_hasDerivAt_E hx).deriv) hz n51_vol_half_mem
  rw [hc, n51_volE, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  have hl : Complex.log (1 / 2) = ((Real.log (1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; push_cast; rfl
  rw [hl]
  simp only [add_im, n51_vol_Li2c_half_im, ← ofReal_mul, ofReal_im]
  norm_num

/-! ### The Bloch–Wigner formula along a ray -/

/-- The Bloch–Wigner formula `D(z) = Im Li₂(z) + arg(1 − z)·log|z|`. -/
def n51_volD (z : ℂ) : ℝ := (Li2c z).im + arg (1 - z) * Real.log ‖z‖

/-- `D(tz)` written with `log(t|z|)`. -/
def n51_volG (z : ℂ) (t : ℝ) : ℝ :=
  (Li2c (t * z)).im + arg (1 - t * z) * Real.log (t * ‖z‖)

lemma n51_vol_hasDerivAt_G {z : ℂ} (hzi : z.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (n51_volG z) (Real.log (t * ‖z‖) * (-z / (1 - t * z)).im) t := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzi
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hsl : 1 - (t : ℂ) * z ∈ slitPlane := Or.inr (by simp [ht.ne', hzi])
  have hs0 : 1 - (t : ℂ) * z ≠ 0 := slitPlane_ne_zero hsl
  have h1 : HasDerivAt (fun s : ℝ ↦ Li2c (s * z)) (fL (t * z) * z) t := by
    have := (hasDerivAt_Li2c (n49_mem_Ud_of_im_ne hzi t)).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).mul_const z)
    simpa using this.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.log (1 - s * z)) (-z / (1 - t * z)) t := by
    have := (Complex.hasDerivAt_log hsl).comp (t : ℂ)
      (((hasDerivAt_id' (t : ℂ)).mul_const z).const_sub 1)
    exact this.comp_ofReal.congr_deriv (by ring)
  have h1i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
  have h2i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (s * ‖z‖)) (1 * ‖z‖ / (t * ‖z‖)) t :=
    ((hasDerivAt_id' t).mul_const _).log (by positivity)
  have := h1i.add (h2i.mul h3)
  convert this using 1
  · funext s
    simp [n51_volG, Complex.log_im]
  · have htz : (t : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') hz0
    have e : -Complex.log (1 - t * z) / (t * z) * z =
        ((-(1 / t) : ℝ) : ℂ) * Complex.log (1 - t * z) := by
      push_cast; field_simp
    simp only [Function.comp_apply, Complex.imCLM_apply]
    rw [fL_eq htz, e, Complex.im_ofReal_mul, Complex.log_im]
    field_simp
    ring

lemma n51_vol_continuousAt_G0 {z : ℂ} (hzi : z.im ≠ 0) : ContinuousAt (n51_volG z) 0 := by
  have hc : ContinuousAt (fun t : ℝ ↦ Li2c (t * z)) 0 := by
    have h := (hasDerivAt_Li2c (n49_mem_Ud_of_im_ne hzi 0)).continuousAt
    exact h.comp (f := fun t : ℝ ↦ (t : ℂ) * z) (by fun_prop)
  have hA : ContinuousAt (fun t : ℝ ↦ (Li2c (t * z)).im) 0 :=
    continuous_im.continuousAt.comp hc
  have hm : Tendsto (fun t : ℝ ↦ 3 / 2 * ((t * ‖z‖) * Real.log (t * ‖z‖))) (𝓝 0) (𝓝 0) := by
    have hc2 : Continuous fun t : ℝ ↦ t * ‖z‖ := by fun_prop
    have := ((Real.continuous_mul_log.comp hc2).tendsto 0).const_mul (3 / 2)
    simpa using this
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * ‖z‖ < 1 / 2 := by
    have := ((continuous_abs.mul continuous_const : Continuous fun t : ℝ ↦ |t| * ‖z‖).tendsto 0)
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hB : Tendsto (fun t : ℝ ↦ arg (1 - t * z) * Real.log (t * ‖z‖)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hm.norm)
    · filter_upwards [hev] with t ht
      have hl : ‖Complex.log (1 + -((t : ℂ) * z))‖ ≤ 3 / 2 * ‖-((t : ℂ) * z)‖ :=
        Complex.norm_log_one_add_half_le_self (by simpa using ht.le)
      have ha : |arg (1 - t * z)| ≤ 3 / 2 * (|t| * ‖z‖) := by
        rw [← Complex.log_im]
        refine (Complex.abs_im_le_norm _).trans ?_
        simpa [sub_eq_add_neg] using hl
      simp only [Real.norm_eq_abs, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (Real.log (t * ‖z‖)))]
  have h0 : n51_volG z 0 = (Li2c ((0 : ℝ) * z)).im + 0 := by simp [n51_volG]
  show Tendsto _ _ _
  rw [h0]
  exact hA.tendsto.add hB

/-- `D(z) < 0` for `Im z < 0`, `|z| ≤ 1`. -/
theorem n51_vol_D_neg {z : ℂ} (hzi : z.im < 0) (hz1 : ‖z‖ ≤ 1) : n51_volD z < 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzi
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hanti : StrictAntiOn (n51_volG z) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; exact (n51_vol_continuousAt_G0 hzi.ne).continuousWithinAt
      · exact (n51_vol_hasDerivAt_G hzi.ne h).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(n51_vol_hasDerivAt_G hzi.ne ht.1).deriv]
      apply mul_neg_of_neg_of_pos
      · exact Real.log_neg (by have := ht.1; positivity) (by nlinarith [ht.2])
      · have hs0 : 1 - (t : ℂ) * z ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp at this
          rcases this with h' | h'
          · exact ht.1.ne' h'
          · exact hzi.ne h'
        have e : (-z / (1 - t * z)).im = -z.im / normSq (1 - t * z) := by
          rw [div_im]; simp; field_simp; ring
        rw [e]
        exact div_pos (by linarith) (normSq_pos.2 hs0)
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have h0 : n51_volG z 0 = 0 := by simp [n51_volG, Li2c_zero]
  have h1 : n51_volG z 1 = n51_volD z := by simp [n51_volG, n51_volD]
  linarith

/-- `D(z̄) = −D(z)` for `Im z ≠ 0`, `|z| ≤ 1`. -/
lemma n51_vol_D_conj {z : ℂ} (hzi : z.im ≠ 0) (hz : ‖z‖ ≤ 1) :
    n51_volD (conj z) = -n51_volD z := by
  have hz1 : z ≠ 1 := by rintro rfl; simp at hzi
  have hc1 : conj z ≠ 1 := by
    intro h; apply hzi; have := congrArg Complex.im h; simp at this; linarith
  have harg : arg (1 - z) ≠ π := by
    rw [Ne, arg_eq_pi_iff]; rintro ⟨-, h⟩; simp at h; exact hzi (by linarith)
  rw [n51_volD, n51_volD, Li2c_eq_Li2 (by simpa using hz) hc1, Li2c_eq_Li2 hz hz1,
    n49_Li2_conj, conj_im, show (1 : ℂ) - conj z = conj (1 - z) by simp, arg_conj,
    ite_eq_right harg, norm_conj]
  ring

/-! ### The saddle points -/

section Saddle

variable {a : ℝ} {W : ℂ}

/-- The logarithms at the saddle points, `x = log|W|`. -/
lemma n51_vol_logs (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    Complex.log W = Real.log ‖W‖ + arg W * I ∧
    Complex.log (1 + W) = -Real.log ‖W‖ + arg (1 + W) * I ∧
    Complex.log (-W) = Real.log ‖W‖ + (arg W - π) * I ∧
    Complex.log (-1 - W) = -Real.log ‖W‖ + (arg (1 + W) - π) * I ∧
    Real.log ‖1 + W‖ = -Real.log ‖W‖ := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWi
  have h1W : 0 < (1 + W).im := by simpa using hWi
  have hW10 : 1 + W ≠ 0 := by rintro h; rw [h] at h1W; simp at h1W
  have hn : ‖W‖ * ‖1 + W‖ = 1 := by
    rw [← norm_mul, show W * (1 + W) = W ^ 2 + W by ring, hW, Complex.norm_exp]; simp
  have hx : Real.log ‖1 + W‖ = -Real.log ‖W‖ := by
    have := Real.log_mul (norm_ne_zero_iff.2 hW0) (norm_ne_zero_iff.2 hW10)
    rw [hn, Real.log_one] at this; linarith
  refine ⟨?_, ?_, ?_, ?_, hx⟩
  · apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  · apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hx]
  · apply Complex.ext <;>
      simp [Complex.log_re, Complex.log_im, arg_neg_eq_arg_sub_pi_of_im_pos hWi]
  · rw [show -1 - W = -(1 + W) by ring]
    apply Complex.ext
    · rw [Complex.log_re, norm_neg, hx]; simp
    · rw [Complex.log_im, arg_neg_eq_arg_sub_pi_of_im_pos h1W]; simp

/-- The reflection at `z = −W`, imaginary part. -/
lemma n51_vol_refl (hWi : 0 < W.im) :
    (Li2c (-W)).im + (Li2c (1 + W)).im + (Complex.log (-W) * Complex.log (1 + W)).im = 0 := by
  have h1W : 0 < (1 + W).im := by simpa using hWi
  have hE := n51_vol_im_E (z := -W)
    ⟨Or.inr (by simp; linarith), Or.inr (by simp; linarith)⟩
  rw [n51_volE, show (1 : ℂ) - -W = 1 + W by ring] at hE
  simpa using hE

/-- `D(−W) + D(1 + W) = 0`. -/
lemma n51_vol_D_add (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    n51_volD (-W) + n51_volD (1 + W) = 0 := by
  obtain ⟨-, hM, hLm, -, hx⟩ := n51_vol_logs hW hWi
  have hR := n51_vol_refl hWi
  rw [hLm, hM] at hR
  have h1W : 0 < (1 + W).im := by simpa using hWi
  rw [n51_volD, n51_volD, show (1 : ℂ) - -W = 1 + W by ring,
    show (1 : ℂ) - (1 + W) = -W by ring, norm_neg, hx, arg_neg_eq_arg_sub_pi_of_im_pos hWi]
  simp only [mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im,
    neg_re, neg_im] at hR
  norm_num at hR ⊢
  linear_combination hR

end Saddle

/-- **Volume relation.** `Im V₇(w₁) = −Im V₁₃(w₀)` for `V₁₃(w) = −w²/2 − 2πi(a − 1)w +
Li₂(−e^w)`, `w₀ = Log W`, and `V₇(w) = −w²/2 − 2πiaw + Li₂(−e^w)`, `w₁ = Log(−1 − W)`. -/
theorem n51_vol_rel {a : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    (-(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        Li2c (-cexp (Complex.log (-1 - W)))).im =
      -(-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
        Li2c (-cexp (Complex.log W))).im := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWi
  have hW7 : -1 - W ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  obtain ⟨hL, hM, hLm, hw1, -⟩ := n51_vol_logs hW hWi
  have hR := n51_vol_refl hWi
  rw [hLm, hM] at hR
  rw [Complex.exp_log hW7, Complex.exp_log hW0, show -(-1 - W) = 1 + W by ring, hw1, hL]
  simp only [mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im,
    neg_re, neg_im, div_im, pow_two] at hR ⊢
  norm_num at hR ⊢
  linear_combination hR

/-- **Positive volume.** `Im V₁₃(w₀) < 0` for `V₁₃(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`,
`w₀ = Log W`, i.e. `Vol(z) = −Im V₁₃(w₀) > 0` (it equals `D(−W)`, `D` the Bloch–Wigner
function). -/
theorem n51_vol_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    (-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
        Li2c (-cexp (Complex.log W))).im < 0 := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWi
  have h1W : 0 < (1 + W).im := by simpa using hWi
  obtain ⟨hL, hM, -, -, hx⟩ := n51_vol_logs hW hWi
  -- `θ + ψ = 2π(1 − a)`
  have hsum : arg W + arg (1 + W) = 2 * π * (1 - a) := by
    have he : cexp (Complex.log W + Complex.log (1 + W)) = cexp (-(2 * π * I * a)) := by
      rw [Complex.exp_add, Complex.exp_log hW0,
        Complex.exp_log (by rintro h; rw [h] at h1W; simp at h1W), ← hW]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hi := congrArg Complex.im hn
    rw [hL, hM] at hi
    simp at hi
    have hθ0 : 0 < arg W := by
      rcases (arg_nonneg_iff.2 hWi.le).lt_or_eq with h | h
      · exact h
      · exact absurd (arg_eq_zero_iff.1 h.symm).2 hWi.ne'
    have hψ0 : 0 < arg (1 + W) := by
      rcases (arg_nonneg_iff.2 h1W.le).lt_or_eq with h | h
      · exact h
      · exact absurd (arg_eq_zero_iff.1 h.symm).2 h1W.ne'
    have hθ1 := arg_le_pi W
    have hψ1 := arg_le_pi (1 + W)
    have hθπ : arg W ≠ π := fun h ↦ hWi.ne' (arg_eq_pi_iff.1 h).2
    have hψπ : arg (1 + W) ≠ π := fun h ↦ h1W.ne' (arg_eq_pi_iff.1 h).2
    have hθ1' := lt_of_le_of_ne hθ1 hθπ
    have hψ1' := lt_of_le_of_ne hψ1 hψπ
    have hn1 : (n : ℝ) = 1 := by
      have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
      have h2 : (n : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (2 : ℤ) := by exact_mod_cast h2
      have : n = 1 := by omega
      simp [this]
    rw [hn1] at hi
    linarith
  -- `Im V₁₃(w₀) = D(−W)`
  have hV : (-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
      Li2c (-cexp (Complex.log W))).im = n51_volD (-W) := by
    rw [Complex.exp_log hW0, n51_volD, show (1 : ℂ) - -W = 1 + W by ring, norm_neg, hL]
    simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      neg_im, div_im, pow_two]
    norm_num
    have : arg (1 + W) = 2 * π * (1 - a) - arg W := by linarith
    rw [this]
    ring
  rw [hV]
  rcases le_or_gt ‖W‖ 1 with h | h
  · exact n51_vol_D_neg (by simpa using hWi) (by simpa using h)
  · have hn : ‖1 + W‖ < 1 := by
      have := Real.exp_lt_exp.2 (show Real.log ‖1 + W‖ < 0 by
        rw [hx]; linarith [Real.log_pos h])
      rwa [Real.exp_log (norm_pos_iff.2 (by rintro h; rw [h] at h1W; simp at h1W)),
        Real.exp_zero] at this
    have hc := n51_vol_D_neg (z := conj (1 + W)) (by simpa using h1W)
      (by rw [norm_conj]; exact hn.le)
    rw [n51_vol_D_conj h1W.ne' hn.le] at hc
    linarith [n51_vol_D_add hW hWi]

end MockTheta.N51
