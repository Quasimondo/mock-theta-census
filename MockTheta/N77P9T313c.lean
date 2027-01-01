module

public import MockTheta.N53VVol
public import MockTheta.N53L6
import Mathlib.Tactic

/-!
# v279 Theorem 313 (3) (i), (ii) and the inequality of (iii): the two growth exponents

Notation of v279 (`N53Base`): `W₀ = n46_W a`, `w₀ = Log W₀` (`n53_w0`), `W₁ = −1 − W₀`
(`n46_W1`), `w₁ = Log W₁` (`n53_w1`), the growing potential `V = n53_V a` and the kernel
potential `V_a = n53_Va a`, `Vol = n53_Vol a = −Im V(w₀)`. The real parts
`R_g(a) = Re V(w₀) + π²/12` (`n77_p9_Rg`), `R_k(a) = Re V_a(w₁) + π²/12` (`n77_p9_Rk`) and the
growth exponents `r_g = cos ε·Vol + sin ε·R_g`, `r_k = −cos ε·Vol + sin ε·R_k`.

* `n77_p9_Va_w1`: `V_a(w₁(a)) = conj V(w₀(1 − a))` (the symmetry `W₁(a) = conj W₀(1 − a)`), so
  `R_k(a) = R_g(1 − a)` and `Im V_a(w₁) = Vol(a)`;
* `n77_p9_thm313_3i`: `R_k′ = 2π·Im w₁ < 0`, `R_k` decreases strictly from `π²/60` to
  `−71π²/60`, `R_k(½) = −π²/3`, a unique root `a_c ∈ (0, ½)`; and the mirror statements for `R_g`
  (from v252 Lemma P342 (1c), `N53VVol`);
* `n77_p9_thm313_3` (tagged (i), (ii)): with (ii) `r_k < 0` for `a ≥ a_c`,
  `{r_g ≥ 0} ∩ {r_k ≥ 0} = ∅`, and the inequality `R_k < 4π²(1 − a) + cot ε·Vol` of (iii).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N53

/-- `R_g(a) = Re V(w₀(a)) + π²/12`. -/
def n77_p9_Rg (a : ℝ) : ℝ := (n53_V a (n53_w0 a)).re + π ^ 2 / 12

/-- `R_k(a) = Re V_a(w₁(a)) + π²/12`. -/
def n77_p9_Rk (a : ℝ) : ℝ := (n53_Va a (n53_w1 a)).re + π ^ 2 / 12

/-- The growth exponent of the growing saddle, `r_g = cos ε·Vol + sin ε·R_g`. -/
def n77_p9_rg (a ε : ℝ) : ℝ := Real.cos ε * n53_Vol a + Real.sin ε * n77_p9_Rg a

/-- The growth exponent of the kernel saddle, `r_k = −cos ε·Vol + sin ε·R_k`. -/
def n77_p9_rk (a ε : ℝ) : ℝ := -(Real.cos ε * n53_Vol a) + Real.sin ε * n77_p9_Rk a

/-- `V_a(w₁(a)) = conj V(w₀(1 − a))`. -/
lemma n77_p9_Va_w1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Va a (n53_w1 a) = conj (n53_V (1 - a) (n53_w0 (1 - a))) := by
  have h0' : 0 < 1 - a := by linarith
  have h1' : 1 - a < 1 := by linarith
  have hlog := (n46_lemmaP342_1a h0 h1).2.2.2.2.1
  have hw1 : n53_w1 a = conj (n53_w0 (1 - a)) := by rw [n53_w1, hlog, n53_w0]
  have hexp : cexp (n53_w0 (1 - a)) = n46_W (1 - a) := n53_exp_w0 h0' h1'
  have him : (-n46_W (1 - a)).im ≠ 0 := by
    rw [neg_im]; exact neg_ne_zero.2 (n46_W_im_pos h0' h1').ne'
  rw [hw1, n53_Va, n53_V, n53_Va, Complex.exp_conj, hexp, ← map_neg, n53_l_Li2c_conj him]
  simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, conj_ofReal, conj_I,
    map_ofNat]
  push_cast
  ring

lemma n77_p9_Rk_eq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n77_p9_Rk a = n77_p9_Rg (1 - a) := by
  rw [n77_p9_Rk, n77_p9_Rg, n77_p9_Va_w1 h0 h1, conj_re]

lemma n77_p9_Va_w1_im {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n53_Va a (n53_w1 a)).im = n53_Vol a := by
  rw [n77_p9_Va_w1 h0 h1, conj_im, ← n53_vv_Vol_one_sub h0 h1, n53_Vol]

lemma n77_p9_w1_im {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : (n53_w1 a).im = -n46_eta0 (1 - a) := by
  rw [n53_w1, Complex.log_im]; exact (n46_lemmaP342_1a h0 h1).2.2.2.2.2.2

lemma n77_p9_hasDerivAt_Rg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n77_p9_Rg (2 * π * n46_eta0 a) a := by
  have h := (n53_vv_lemmaP342_1c.1 a h0 h1).1
  have hr := (n46_hasDerivAt_re h).add_const (π ^ 2 / 12)
  have e : (2 * (π : ℂ) * (n46_eta0 a : ℂ) - 2 * π * (n46_r0 a : ℂ) * I).re =
      2 * π * n46_eta0 a := by simp
  rw [e] at hr
  exact hr

lemma n77_p9_hasDerivAt_Rk {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n77_p9_Rk (2 * π * (n53_w1 a).im) a := by
  have hg := n77_p9_hasDerivAt_Rg (a := 1 - a) (by linarith) (by linarith)
  have hc : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have hcomp := hg.comp a hc
  rw [n77_p9_w1_im h0 h1]
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with t ht
  exact n77_p9_Rk_eq ht.1 ht.2

lemma n77_p9_Rg_strictMonoOn : StrictMonoOn n77_p9_Rg (Ioo 0 1) := by
  intro a ha b hb hab
  have := n53_vv_lemmaP342_1c.2.2.2.2.2.2.2.2.2.2.1 ha hb hab
  simp only [n77_p9_Rg]; linarith

lemma n77_p9_Rk_strictAntiOn : StrictAntiOn n77_p9_Rk (Ioo 0 1) := by
  intro a ha b hb hab
  rw [n77_p9_Rk_eq ha.1 ha.2, n77_p9_Rk_eq hb.1 hb.2]
  exact n77_p9_Rg_strictMonoOn ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)

lemma n77_p9_Rg_lim0 : Tendsto n77_p9_Rg (𝓝[>] 0) (𝓝 (-(71 * π ^ 2 / 60))) := by
  have h := (n53_vv_lemmaP342_1c.2.2.2.2.2.2.2.2.2.2.2.1).add_const (π ^ 2 / 12)
  rw [show -(71 * π ^ 2 / 60) = -(19 * π ^ 2 / 15) + π ^ 2 / 12 by ring]; exact h

lemma n77_p9_Rg_lim1 : Tendsto n77_p9_Rg (𝓝[<] 1) (𝓝 (π ^ 2 / 60)) := by
  have h := (n53_vv_lemmaP342_1c.2.2.2.2.2.2.2.2.2.2.2.2.1).add_const (π ^ 2 / 12)
  rw [show π ^ 2 / 60 = -(π ^ 2 / 15) + π ^ 2 / 12 by ring]; exact h

lemma n77_p9_Rg_half : n77_p9_Rg (1 / 2) = -(π ^ 2 / 3) := by
  rw [n77_p9_Rg, n53_vv_lemmaP342_1c.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring

lemma n77_p9_Rk_half : n77_p9_Rk (1 / 2) = -(π ^ 2 / 3) := by
  rw [n77_p9_Rk_eq (by norm_num) (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    n77_p9_Rg_half]

/-- `t ↦ 1 − t` maps `𝓝[>] 0` to `𝓝[<] 1` and `𝓝[<] 1` to `𝓝[>] 0`. -/
lemma n77_p9_tendsto_one_sub_gt : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_Iio]; linarith [mem_Ioi.1 ht]

lemma n77_p9_tendsto_one_sub_lt : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_Ioi]; linarith [mem_Iio.1 ht]

lemma n77_p9_Rk_lim0 : Tendsto n77_p9_Rk (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) := by
  refine (n77_p9_Rg_lim1.comp n77_p9_tendsto_one_sub_gt).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (n77_p9_Rk_eq ht.1 ht.2).symm

lemma n77_p9_Rk_lim1 : Tendsto n77_p9_Rk (𝓝[<] 1) (𝓝 (-(71 * π ^ 2 / 60))) := by
  refine (n77_p9_Rg_lim0.comp n77_p9_tendsto_one_sub_lt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (n77_p9_Rk_eq ht.1 ht.2).symm

/-- `R_k < π²/60` on `(0, 1)` (strictly decreasing with limit `π²/60` at `0⁺`). -/
lemma n77_p9_Rk_lt {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n77_p9_Rk a < π ^ 2 / 60 := by
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), n77_p9_Rk (a / 2) ≤ n77_p9_Rk t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < a / 2 by linarith)] with t ht
    exact (n77_p9_Rk_strictAntiOn ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩
      ht.2).le
  have hle := ge_of_tendsto n77_p9_Rk_lim0 hb
  have := n77_p9_Rk_strictAntiOn ⟨by linarith, by linarith⟩ ⟨h0, h1⟩ (by linarith : a / 2 < a)
  linarith

/-- The unique root `a_c ∈ (0, ½)` of `R_k`. -/
lemma n77_p9_ac_exists : ∃ ac : ℝ, 0 < ac ∧ ac < 1 / 2 ∧ n77_p9_Rk ac = 0 ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, n77_p9_Rk a = 0 → a = ac := by
  have hpi := Real.pi_pos
  -- a point with `R_k > 0`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < n77_p9_Rk t :=
    n77_p9_Rk_lim0.eventually (lt_mem_nhds (by positivity))
  obtain ⟨a₁, ha₁, ha₁0⟩ := ((hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists)
  have hcont : ContinuousOn n77_p9_Rk (Icc a₁ (1 / 2)) := fun t ht ↦
    (n77_p9_hasDerivAt_Rk (by linarith [ha₁0.1, ht.1]) (by linarith [ht.2])).continuousAt
      |>.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (n77_p9_Rk (1 / 2)) (n77_p9_Rk a₁) := by
    rw [n77_p9_Rk_half]; constructor <;> nlinarith
  obtain ⟨ac, hac, hac0⟩ := intermediate_value_Icc' (by linarith [ha₁0.2]) hcont hmem
  have hac1 : ac ≠ 1 / 2 := by
    intro h; rw [h, n77_p9_Rk_half] at hac0; nlinarith
  refine ⟨ac, by linarith [ha₁0.1, hac.1], lt_of_le_of_ne hac.2 hac1, hac0, fun a ha h ↦ ?_⟩
  have hacI : ac ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha₁0.1, hac.1], by linarith [hac.2]⟩
  exact n77_p9_Rk_strictAntiOn.injOn ha hacI (h.trans hac0.symm)

/-- **v279 Theorem 313 (3) (i)**: `R_k′(a) = 2π·Im w₁(a) < 0`, `R_k` strictly decreasing on
`(0, 1)` from `π²/60` (`a → 0⁺`) to `−71π²/60` (`a → 1⁻`) with a unique root `a_c ∈ (0, ½)`;
`R_g′(a) = 2π·Im w₀(a) > 0`, `R_g` strictly increasing from `−71π²/60` to `π²/60`. -/
theorem n77_p9_thm313_3i :
    (∀ a : ℝ, 0 < a → a < 1 → HasDerivAt n77_p9_Rk (2 * π * (n53_w1 a).im) a ∧
      (n53_w1 a).im < 0 ∧ HasDerivAt n77_p9_Rg (2 * π * (n53_w0 a).im) a ∧
      0 < (n53_w0 a).im) ∧
    StrictAntiOn n77_p9_Rk (Ioo 0 1) ∧ StrictMonoOn n77_p9_Rg (Ioo 0 1) ∧
    Tendsto n77_p9_Rk (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) ∧
    Tendsto n77_p9_Rk (𝓝[<] 1) (𝓝 (-(71 * π ^ 2 / 60))) ∧
    Tendsto n77_p9_Rg (𝓝[>] 0) (𝓝 (-(71 * π ^ 2 / 60))) ∧
    Tendsto n77_p9_Rg (𝓝[<] 1) (𝓝 (π ^ 2 / 60)) ∧
    ∃ ac : ℝ, 0 < ac ∧ ac < 1 / 2 ∧ n77_p9_Rk ac = 0 ∧
      ∀ a ∈ Ioo (0 : ℝ) 1, n77_p9_Rk a = 0 → a = ac := by
  refine ⟨fun a h0 h1 ↦ ⟨n77_p9_hasDerivAt_Rk h0 h1, ?_, ?_, ?_⟩, n77_p9_Rk_strictAntiOn,
    n77_p9_Rg_strictMonoOn, n77_p9_Rk_lim0, n77_p9_Rk_lim1, n77_p9_Rg_lim0, n77_p9_Rg_lim1,
    n77_p9_ac_exists⟩
  · rw [n77_p9_w1_im h0 h1]; linarith [n53_vv_eta0_pos (a := 1 - a) (by linarith) (by linarith)]
  · have : (n53_w0 a).im = n46_eta0 a := by rw [n53_w0, Complex.log_im]; rfl
    rw [this]; exact n77_p9_hasDerivAt_Rg h0 h1
  · have : (n53_w0 a).im = n46_eta0 a := by rw [n53_w0, Complex.log_im]; rfl
    rw [this]; exact n53_vv_eta0_pos h0 h1

/-- **v279 Theorem 313 (3)**, the parts on the exponents: (i) `n77_p9_thm313_3i`; (ii) for the
root `a_c` of `R_k`: `r_k(a, ε) < 0` on `[a_c, 1) × [0°, 90°)` and on `(a_c, 1) × [0°, 90°]`, and
`{r_g ≥ 0} ∩ {r_k ≥ 0} = ∅` on `(0, 1) × (0°, 90°)`; (iii) `R_k(a) < 4π²(1 − a) + cot ε·Vol(a)`
on `(0, 1) × (0°, 90°)`.

Scope: `R_k = n77_p9_Rk`, `R_g = n77_p9_Rg`, `r_k = n77_p9_rk`, `r_g = n77_p9_rg`,
`Vol = n53_Vol`, `w₁ = Log(−1 − W₀)`; the end values are one-sided limits; `a_c` is the unique
root in `(0, 1)`, shown to lie in `(0, ½)` (the decimal value `0.10736584…` is not formalised);
(ii) is on `0 < a < 1` (the text includes `a = 1` through the limit values); in (ii) `r_k < 0`
fails at `(a_c, 90°)`, where `r_k = 0` (the text's statement on `[a_c, 1) × [0°, 90°]` has this
exception, noted in its proof). Of (iii) only the inequality is formalised, not the bound
`|pTK| ≤ Ce^{−c sin ε/|x|}` (it needs parts (1) and (2)); hence the tag covers (i) and (ii).
[formalises: v279 Theorem 313 (3, i and ii)] -/
theorem n77_p9_thm313_3 :
    ∃ ac : ℝ, 0 < ac ∧ ac < 1 / 2 ∧ n77_p9_Rk ac = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, n77_p9_Rk a = 0 → a = ac) ∧
      (∀ a ε : ℝ, ac ≤ a → a < 1 → 0 ≤ ε → ε < π / 2 → n77_p9_rk a ε < 0) ∧
      (∀ a ε : ℝ, ac < a → a < 1 → 0 ≤ ε → ε ≤ π / 2 → n77_p9_rk a ε < 0) ∧
      (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε < π / 2 →
        ¬ (0 ≤ n77_p9_rg a ε ∧ 0 ≤ n77_p9_rk a ε)) ∧
      (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε < π / 2 →
        n77_p9_Rk a < 4 * π ^ 2 * (1 - a) + Real.cos ε / Real.sin ε * n53_Vol a) := by
  have hpi := Real.pi_pos
  obtain ⟨ac, hac0, hac1, hacr, hacu⟩ := n77_p9_ac_exists
  -- `R_k ≤ 0` for `a ≥ a_c`, `< 0` for `a > a_c`, `> 0` for `a < a_c`
  have hle : ∀ a, ac ≤ a → a < 1 → n77_p9_Rk a ≤ 0 := fun a h h1 ↦ by
    rcases h.lt_or_eq with h | rfl
    · exact (hacr ▸ n77_p9_Rk_strictAntiOn ⟨hac0, by linarith⟩ ⟨by linarith, h1⟩ h).le
    · exact hacr.le
  have hlt : ∀ a, ac < a → a < 1 → n77_p9_Rk a < 0 := fun a h h1 ↦
    hacr ▸ n77_p9_Rk_strictAntiOn ⟨hac0, by linarith⟩ ⟨by linarith, h1⟩ h
  have hpos_lt : ∀ a, 0 < a → a < 1 → 0 < n77_p9_Rk a → a < ac := fun a h0 h1 h ↦ by
    by_contra hc; push Not at hc; linarith [hle a hc h1]
  refine ⟨ac, hac0, hac1, hacr, hacu, ?_, ?_, ?_, ?_⟩
  · intro a ε h1 h2 h3 h4
    have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4⟩
    have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith)
    have hV := n53_vv_Vol_pos (by linarith) h2
    have := mul_nonpos_of_nonneg_of_nonpos hs (hle a h1 h2)
    unfold n77_p9_rk; nlinarith [mul_pos hc hV]
  · intro a ε h1 h2 h3 h4
    have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h4⟩
    have hV := n53_vv_Vol_pos (by linarith) h2
    have hR := hlt a h1 h2
    unfold n77_p9_rk
    rcases (Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith)).lt_or_eq with hs | hs
    · nlinarith [mul_nonneg hc hV.le, mul_neg_of_pos_of_neg hs hR]
    · have hc0 : 0 < Real.cos ε := by
        have := Real.sin_sq_add_cos_sq ε; rw [← hs] at this
        rcases hc.lt_or_eq with h | h
        · exact h
        · rw [← h] at this; norm_num at this
      rw [← hs]; nlinarith [mul_pos hc0 hV]
  · rintro a ε h0 h1 h2 h3 ⟨hg, hk⟩
    have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
    have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
    have hV := n53_vv_Vol_pos h0 h1
    have hR : 0 < n77_p9_Rk a := by
      unfold n77_p9_rk at hk
      by_contra hc'; push Not at hc'
      nlinarith [mul_pos hc hV, mul_nonpos_of_nonneg_of_nonpos hs.le hc']
    have ha : a < 1 / 2 := (hpos_lt a h0 h1 hR).trans hac1
    have hg2 : n77_p9_Rg a < -(π ^ 2 / 3) :=
      n77_p9_Rg_half ▸ n77_p9_Rg_strictMonoOn ⟨h0, h1⟩ ⟨by norm_num, by norm_num⟩ ha
    have hk2 := n77_p9_Rk_lt h0 h1
    unfold n77_p9_rg at hg
    unfold n77_p9_rk at hk
    nlinarith [mul_lt_mul_of_pos_left (show n77_p9_Rk a + n77_p9_Rg a < 0 by nlinarith) hs]
  · intro a ε h0 h1 h2 h3
    have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
    have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
    have hV := n53_vv_Vol_pos h0 h1
    have hcot : 0 < Real.cos ε / Real.sin ε * n53_Vol a := by positivity
    rcases le_or_gt (n77_p9_Rk a) 0 with hR | hR
    · nlinarith
    · have ha : a < 1 / 2 := (hpos_lt a h0 h1 hR).trans hac1
      have hk2 := n77_p9_Rk_lt h0 h1
      nlinarith

end MockTheta.N77
