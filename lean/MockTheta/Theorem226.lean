module

public import MockTheta.LemmaP252f
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-!
# v213 Theorem 226: the two recipes agree

`c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀)`. For `y₀ > 0` the two sides are the coefficients of two
asymptotic expansions of the same function `g_s(t)` (Lemmas P251 and P252 (b), with the same
exponent by Euler's reflection formula), and the coefficients of an asymptotic expansion are unique.
Both sides are holomorphic in `y₀` on `ℂ ∖ {0, −2}`, which is connected, so they agree there.
-/

@[expose] public section

open Complex Real Set Filter Topology PowerSeries

noncomputable section

namespace MockTheta.V213

open MockTheta.V190

/-! ### Uniqueness of the coefficients -/

/-- `f(t) = K·(Σ_{j<J} a_j t^j + O(t^J))` as `t → 0+`, for every `J`. -/
def HasExpansion (f : ℝ → ℂ) (K : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ J : ℕ, ∃ C t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 → ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
    f t = K * (∑ j ∈ Finset.range J, a j * (t : ℂ) ^ j + ε)

lemma HasExpansion.unique {f : ℝ → ℂ} {K1 K2 : ℂ} {a b : ℕ → ℂ} (ha : HasExpansion f K1 a)
    (hb : HasExpansion f K2 b) (n : ℕ) : K1 * a n = K2 * b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨C1, t1, ht1, h1⟩ := ha (n + 1)
  obtain ⟨C2, t2, ht2, h2⟩ := hb (n + 1)
  set M := ‖K1‖ * C1 + ‖K2‖ * C2
  have key : ∀ t : ℝ, 0 < t → t ≤ min t1 t2 → ‖K1 * a n - K2 * b n‖ ≤ M * t := by
    intro t ht htm
    obtain ⟨ε1, hε1, e1⟩ := h1 t ht (htm.trans (min_le_left _ _))
    obtain ⟨ε2, hε2, e2⟩ := h2 t ht (htm.trans (min_le_right _ _))
    have hlow : K1 * ∑ j ∈ Finset.range n, a j * (t : ℂ) ^ j =
        K2 * ∑ j ∈ Finset.range n, b j * (t : ℂ) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ih j (Finset.mem_range.1 hj)]
    have e := e1.symm.trans e2
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have hd : (K1 * a n - K2 * b n) * (t : ℂ) ^ n = K2 * ε2 - K1 * ε1 := by
      linear_combination e - hlow
    have hn := congrArg norm hd
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hn
    have hb' : ‖K2 * ε2 - K1 * ε1‖ ≤ M * t * t ^ n := by
      calc ‖K2 * ε2 - K1 * ε1‖ ≤ ‖K2 * ε2‖ + ‖K1 * ε1‖ := norm_sub_le _ _
        _ ≤ ‖K2‖ * (C2 * t ^ (n + 1)) + ‖K1‖ * (C1 * t ^ (n + 1)) := by
          rw [norm_mul, norm_mul]; gcongr
        _ = M * t * t ^ n := by ring
    exact le_of_mul_le_mul_right (hn ▸ hb') (pow_pos ht n)
  have h0 : ‖K1 * a n - K2 * b n‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖K1 * a n - K2 * b n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hM : 0 < |M| + 1 := by positivity
    set t := min (min t1 t2) (‖K1 * a n - K2 * b n‖ / (2 * (|M| + 1)))
    have ht : 0 < t := lt_min (lt_min ht1 ht2) (by positivity)
    have h1 := key t ht (min_le_left _ _)
    have h3 : M * t ≤ (|M| + 1) * (‖K1 * a n - K2 * b n‖ / (2 * (|M| + 1))) :=
      calc M * t ≤ |M| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
        _ ≤ (|M| + 1) * t := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
    have h4 : (|M| + 1) * (‖K1 * a n - K2 * b n‖ / (2 * (|M| + 1))) =
        ‖K1 * a n - K2 * b n‖ / 2 := by field_simp
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ### The case `y₀ > 0` -/

lemma recipe_zero {χ : ℂ⟦X⟧} {amp : ℕ → ℂ⟦X⟧} {D : ℂ} {s : ℂ⟦X⟧} {q : ℕ → ℂ⟦X⟧}
    (h : amp 0 = expS s * eRecA q 0) : fgauss χ amp D 0 = 1 := by
  have hI : lapIdx 0 = {(0, 0, 0)} := by decide
  simp [fgauss, hI, h, eRecA_zero, expS, eRec_zero]

lemma cR_zero (y0 : ℂ) : cR y0 0 = 1 := by
  rw [cR_eq_fgauss]; exact recipe_zero rfl

lemma aS_zero (A B y : ℂ) : aS A B y 0 = 1 := recipe_zero rfl

section Pos

open MockTheta.V213.P251 MockTheta.V213.P252

variable {w0 : ℝ}

/-- `Ψ* = L² + Li₂(w₀)`, by Euler's reflection formula. -/
lemma Pst_eq (hw : 0 < w0) (hw1 : w0 < 1) : Pst w0 = LL w0 ^ 2 + V189.Li2R w0 := by
  have hr := V189.Li2R_reflection hw hw1
  have hL : Real.log (1 - w0) = -2 * LL w0 := by rw [LL]; ring
  rw [hL] at hr
  rw [Pst, PsiR, exp_neg_μs hw1, ls_eq hw, μs]
  linear_combination -hr

theorem theorem226_w (hw : 0 < w0) (hw1 : w0 < 1) (j : ℕ) :
    cR ((w0 : ℂ) / (1 - w0)) j = 2 ^ j * aS (1 / 2) (1 / 4) (yS w0) j := by
  set f : ℝ → ℂ := fun t ↦ V189.gc (sW w0) t * cexp (-((Pst w0 / (2 * t) : ℝ) : ℂ))
  set Kc : ℂ := (((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  have hcancel : ∀ t : ℝ, ∀ z : ℂ, cexp ((Pst w0 / (2 * t) : ℝ) : ℂ) * z *
      cexp (-((Pst w0 / (2 * t) : ℝ) : ℂ)) = z := fun t z ↦ by
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have ha : HasExpansion f Kc (cR ((w0 : ℂ) / (1 - w0))) := fun J ↦ by
    obtain ⟨C, hC⟩ := lemmaP251 hw hw1 J
    refine ⟨C, 1, one_pos, fun t ht ht1 ↦ ?_⟩
    obtain ⟨ε, hε, he⟩ := hC t ht ht1
    refine ⟨ε, hε, ?_⟩
    simp only [f]
    rw [he, ← Pst_eq hw hw1, hcancel]
  have hb : HasExpansion f (Kq w0) (fun j ↦ 2 ^ j * aS (1 / 2) (1 / 4) (yS w0) j) := fun J ↦ by
    obtain ⟨C, hC⟩ := lemmaP252_half hw hw1 J
    refine ⟨C * 2 ^ J, hq0 w0 / 2, by have := hq0_pos w0; positivity, fun t ht ht0 ↦ ?_⟩
    obtain ⟨ε, hε, he⟩ := hC (2 * t) (by positivity) (by linarith)
    refine ⟨ε, hε.trans_eq (by ring), ?_⟩
    have e1 : ((2 * t / 2 : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [e1] at he
    simp only [f]
    rw [he, hcancel]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hu := ha.unique hb
  have hK : Kc = Kq w0 := by
    have := hu 0
    rwa [cR_zero, aS_zero, pow_zero, one_mul, mul_one, mul_one] at this
  have := hu j
  rw [hK] at this
  exact mul_left_cancel₀ (Kq_ne hw hw1) this

/-- **Theorem 226** for `y₀ > 0`. -/
theorem theorem226_pos {r : ℝ} (hr : 0 < r) (j : ℕ) :
    cR (r : ℂ) j = 2 ^ j * aS (1 / 2) (1 / 4) (1 / (r : ℂ)) j := by
  set w0 := r / (1 + r) with hw0
  have hw : 0 < w0 := by positivity
  have hw1 : w0 < 1 := by rw [hw0, div_lt_one (by linarith)]; linarith
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hr1 : (1 + r : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.2 (by linarith)
  have e1 : (w0 : ℂ) / (1 - w0) = r := by
    rw [hw0]; push_cast; field_simp; ring
  have e2 : yS w0 = 1 / (r : ℂ) := by
    rw [yS, x0c, hw0]; push_cast; field_simp; ring_nf; exact mul_inv_cancel₀ hr0
  have := theorem226_w hw hw1 j
  rwa [e1, e2] at this

end Pos

/-! ### Holomorphy in the parameter -/

/-- A family of power series whose coefficients are holomorphic on `U`. -/
def DS (U : Set ℂ) (F : ℂ → ℂ⟦X⟧) : Prop := ∀ n, DifferentiableOn ℂ (fun y ↦ coeff n (F y)) U

namespace DS

variable {U : Set ℂ} {F G : ℂ → ℂ⟦X⟧}

lemma const (a : ℂ⟦X⟧) : DS U fun _ ↦ a := fun _ ↦ differentiableOn_const _

lemma add (hF : DS U F) (hG : DS U G) : DS U fun y ↦ F y + G y := fun n ↦ by
  simp only [map_add]; exact (hF n).add (hG n)

lemma mul (hF : DS U F) (hG : DS U G) : DS U fun y ↦ F y * G y := fun n ↦ by
  simp only [coeff_mul]
  exact DifferentiableOn.fun_sum fun p _ ↦ (hF p.1).mul (hG p.2)

lemma pow (hF : DS U F) (k : ℕ) : DS U fun y ↦ F y ^ k := by
  induction k with
  | zero => simpa using const (U := U) 1
  | succ k ih => simpa [pow_succ] using ih.mul hF

lemma ofC {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) : DS U fun y ↦ PowerSeries.C (f y) :=
  fun n ↦ by
    by_cases hn : n = 0
    · simpa [hn, coeff_C] using hf
    · simp [hn, coeff_C]

lemma mk {f : ℂ → ℕ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (fun y ↦ f y n) U) :
    DS U fun y ↦ PowerSeries.mk (f y) := fun n ↦ by simpa [coeff_mk] using hf n

lemma eRecA' {q : ℂ → ℕ → ℂ⟦X⟧} (hq : ∀ m, DS U fun y ↦ q y m) (k : ℕ) :
    DS U fun y ↦ eRecA (q y) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa [eRecA_zero] using const (U := U) 1
    · intro n
      simp only [eRecA_succ, PowerSeries.coeff_smul, map_sum, smul_eq_mul]
      refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i hi ↦
        DifferentiableOn.const_mul (((hq _).mul (ih _ ?_)) n) _) _
      have := Finset.mem_range.1 hi; omega

end DS

lemma differentiableOn_eRec {U : Set ℂ} {q : ℂ → ℕ → ℂ}
    (hq : ∀ m, DifferentiableOn ℂ (fun y ↦ q y m) U) (k : ℕ) :
    DifferentiableOn ℂ (fun y ↦ eRec (q y) k) U := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [eRec_zero]
    · simp only [eRec_succ]
      refine DifferentiableOn.div_const (DifferentiableOn.fun_sum fun i hi ↦
        (DifferentiableOn.const_mul (hq _) _).mul (ih _ ?_)) _
      have := Finset.mem_range.1 hi; omega

lemma DS.expS' {U : Set ℂ} {F : ℂ → ℂ⟦X⟧} (hF : DS U F) : DS U fun y ↦ expS (F y) := fun n ↦ by
  simp only [expS, coeff_mk]
  refine differentiableOn_eRec (fun m ↦ ?_) n
  by_cases hm : m = 0
  · simp [hm]
  · simpa [hm] using hF m

lemma differentiableOn_fgauss {U : Set ℂ} {χ : ℂ → ℂ⟦X⟧} {amp : ℂ → ℕ → ℂ⟦X⟧} {D : ℂ → ℂ}
    (hχ : DS U χ) (ha : ∀ k, DS U fun y ↦ amp y k) (hD : DifferentiableOn ℂ D U)
    (hD0 : ∀ y ∈ U, D y ≠ 0) (j : ℕ) :
    DifferentiableOn ℂ (fun y ↦ fgauss (χ y) (amp y) (D y) j) U := by
  unfold fgauss
  refine DifferentiableOn.fun_sum fun x _ ↦ ?_
  exact ((((hχ.pow _).mul (ha _)) _).div_const _ |>.mul_const _).div (hD.pow _)
    fun y hy ↦ pow_ne_zero _ (hD0 y hy)

section Recipes

variable {U : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
include hg

lemma differentiableOn_pN (n : ℕ) : DifferentiableOn ℂ (fun y ↦ pN n (g y)) U := by
  have hd : Differentiable ℂ (pN n) := fun y ↦ (hasDerivAt_pN n y).differentiableAt
  exact hd.comp_differentiableOn hg

lemma DS_PS (n : ℕ) : DS U fun y ↦ PS (g y) n :=
  DS.mk fun _ ↦ (differentiableOn_pN hg _).div_const _

lemma DS_chiR : DS U fun y ↦ chiR (g y) := DS.mk fun m ↦ by
  by_cases hm : m < 3
  · simp [hm]
  · simpa [hm] using (differentiableOn_pN hg _).div_const _

lemma DS_ampR (k : ℕ) : DS U fun y ↦ ampR (g y) k := by
  refine DS.mul (DS.expS' (DS.mk fun m ↦ ?_)) (DS.eRecA' (fun m ↦ ?_) k)
  · by_cases hm : m = 0
    · simp [hm]
    · simpa [hm] using ((differentiableOn_pN hg _).const_add _).div_const _
  · refine (DS.const _).add ?_
    by_cases hm : m % 2 = 1
    · simpa [hm] using (DS.const _).mul (DS_PS hg _)
    · simpa [hm] using DS.const (U := U) 0

lemma DS_chiS : DS U fun y ↦ chiS (g y) := DS.mk fun m ↦ by
  by_cases hm : m < 3
  · simp [hm]
  · simpa [hm] using (differentiableOn_pN hg _).neg.div_const _

lemma DS_ampS (B : ℂ) (k : ℕ) : DS U fun y ↦ ampS B (g y) k := by
  refine DS.mul (DS.expS' (DS.mk fun m ↦ ?_)) (DS.eRecA' (fun m ↦ ?_) k)
  · by_cases hm : m = 0
    · simp [hm]
    · simpa [hm] using (((differentiableOn_pN hg _).div_const _).const_add _).div_const _
  · exact (DS.const _).add ((DS.const _).mul (DS_PS hg _))

end Recipes

/-- `cR` is holomorphic in `y₀` away from `y₀ = −2`. -/
lemma differentiableOn_cR {U : Set ℂ} (hU : ∀ y ∈ U, y ≠ -2) (j : ℕ) :
    DifferentiableOn ℂ (fun y ↦ cR y j) U := by
  simp only [cR_eq_fgauss]
  refine differentiableOn_fgauss (D := PhiPP) (DS_chiR differentiableOn_id)
    (DS_ampR differentiableOn_id) (by unfold PhiPP; fun_prop) (fun y hy ↦ ?_) j
  simp only [PhiPP]; intro h; exact hU y hy (by linear_combination -2 * h)

/-- `a_j(½, ¼; 1/y₀)` is holomorphic in `y₀` away from `0` and `−2`. -/
lemma differentiableOn_aS_inv {U : Set ℂ} (hU : ∀ y ∈ U, y ≠ 0 ∧ y ≠ -2) (j : ℕ) :
    DifferentiableOn ℂ (fun y ↦ aS (1 / 2) (1 / 4) (1 / y) j) U := by
  have hg : DifferentiableOn ℂ (fun y : ℂ ↦ 1 / y) U :=
    (differentiableOn_const 1).div differentiableOn_id fun y hy ↦ (hU y hy).1
  refine differentiableOn_fgauss (D := fun y ↦ 1 / 2 + 1 / y) (DS_chiS hg) (DS_ampS hg _)
    ((differentiableOn_const _).add hg) (fun y hy ↦ ?_) j
  obtain ⟨h0, h2⟩ := hU y hy
  intro h
  have : y + 2 = 0 := by field_simp at h; linear_combination h
  exact h2 (by linear_combination this)

/-! ### Theorem 226 -/

/-- **Theorem 226**: `c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀)` for every `j` and every `y₀ ≠ 0, −2`.

[formalises: v213 Theorem 226]

Scope: `c_j` is the recipe (R) (`cR`) and `a_j(A, B; y)` the recipe (S) (`aS`). The addendum's
"as rational functions of `y₀`" is stated as the identity at every `y₀ ∈ ℂ ∖ {0, −2}`: the poles
of the two sides (at `y₀ = −2`, and `y₀ = 0` from `y = 1/y₀`) are left out. The proof is that of
the addendum with the continuation done by holomorphy (identity theorem on the connected set
`ℂ ∖ {0, −2}`) in place of rational functions; the interval `y₀ > 0` is covered by Lemmas P251 and
P252 (b) with the parameter `w₀ = y₀/(1 + y₀) ∈ (0, 1)`. The consequences at the two points of the
note are Corollary 75. -/
theorem theorem226 (j : ℕ) {y0 : ℂ} (h0 : y0 ≠ 0) (h2 : y0 ≠ -2) :
    cR y0 j = 2 ^ j * aS (1 / 2) (1 / 4) (1 / y0) j := by
  set U : Set ℂ := ({0, -2} : Set ℂ)ᶜ
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isConnected
      |>.isPreconnected
  have hmem : ∀ y ∈ U, y ≠ 0 ∧ y ≠ -2 := fun y hy ↦ by
    simpa [U, not_or] using hy
  have hf := (differentiableOn_cR (fun y hy ↦ (hmem y hy).2) j).analyticOnNhd hUo
  have hg := ((differentiableOn_aS_inv hmem j).const_mul (2 ^ j : ℂ)).analyticOnNhd hUo
  have h1 : (1 : ℂ) ∈ U := by simp [U]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), cR z j = 2 ^ j * aS (1 / 2) (1 / 4) (1 / z) j := by
    have ht : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[≠] 1) (𝓝[≠] ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun r hr ↦ by simpa using hr
    rw [ofReal_one] at ht
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] 1, cR (r : ℂ) j = 2 ^ j * aS (1 / 2) (1 / 4) (1 / (r : ℂ)) j :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_pos)).mono
        fun r hr ↦ theorem226_pos hr j
    exact ht.frequently hev.frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 hfreq (by simp [U, h0, h2])

/-! ### Corollaries 75 and 76 -/

/-- **Corollary 75**: the coefficients `a_j` (Lemma P192 (b), `aP`) and `b_j` (Lemma P192 (a),
`bP`) of the proved expansions are the coefficients of the note,
`α_j = 2^j·a_j(½, ¼; (√5 − 1)/2)` and `β_j = 2^j·a_j(½, ¼; e^{−2πi/3})`.

[formalises: v213 Corollary 75 (the identities a_j = α_j and b_j = β_j)]

Scope: `α_j`, `β_j` are taken in the form of the addendum's notation paragraph, through the recipe
(S) (`aS`). The parts (a) to (c) of the corollary, that the series `M` and `W` of the cited
theorems are those of the note, are these identities substituted into the earlier statements; they
are not restated. -/
theorem corollary75 (j : ℕ) :
    aP j = 2 ^ j * aS (1 / 2) (1 / 4) (((√5 - 1) / 2 : ℝ) : ℂ) j ∧
      bP j = 2 ^ j * aS (1 / 2) (1 / 4) (cexp (-(2 * π / 3 * I))) j := by
  have hφ : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have hφ0 : (goldenRatio : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ.ne'
  have hφ2 : (goldenRatio : ℂ) ≠ -2 := by
    intro h
    have : ((goldenRatio : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by rw [h]; push_cast; ring
    have := ofReal_injective this
    linarith
  have hE0 : cexp (2 * π / 3 * I) ≠ 0 := Complex.exp_ne_zero _
  have hE2 : cexp (2 * π / 3 * I) ≠ -2 := by
    intro h
    have hn := congrArg norm h
    rw [show (2 * π / 3 * I : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I] at hn
    norm_num at hn
  refine ⟨?_, ?_⟩
  · rw [aP_eq_cR, theorem226 j hφ0 hφ2]
    congr 2
    rw [one_div, ← ofReal_inv, inv_goldenRatio, goldenConj]
    congr 1; ring
  · rw [bP_eq_cR, theorem226 j hE0 hE2,
      show 1 / cexp (2 * π / 3 * I) = cexp (-(2 * π / 3 * I)) by rw [one_div, Complex.exp_neg]]

/-- **Corollary 76**: `a_j(½, ¼; −1 − y) = (−1)^j·a_j(½, ¼; y)` and
`c_j(−y₀/(1 + y₀)) = (−1)^j·c_j(y₀)`.

[formalises: v213 Corollary 76 (the two identities)]

Scope: the identity for `c_j` is stated for `y₀ ≠ 0, −1, −2` (the poles left out, as in
`theorem226`). The consequences for the fields, `α_j ∈ ℚ` for even `j` and `∈ ℚ·√5` for odd `j`
(and the same for `β_j` with `√−3`), need the rationality of the coefficients of the recipe (S)
and are not formalised here. -/
theorem corollary76 (j : ℕ) :
    (∀ y : ℂ, aS (1 / 2) (1 / 4) (-1 - y) j = (-1) ^ j * aS (1 / 2) (1 / 4) y j) ∧
      ∀ y0 : ℂ, y0 ≠ 0 → y0 ≠ -1 → y0 ≠ -2 → cR (-y0 / (1 + y0)) j = (-1) ^ j * cR y0 j := by
  have ha : ∀ y : ℂ, aS (1 / 2) (1 / 4) (-1 - y) j = (-1) ^ j * aS (1 / 2) (1 / 4) y j :=
    fun y ↦ by convert lemmaP254 (1 / 2) (1 / 4) y j using 2 <;> norm_num
  refine ⟨ha, fun y0 h0 h1 h2 ↦ ?_⟩
  have hy1 : 1 + y0 ≠ 0 := fun h ↦ h1 (by linear_combination h)
  have hz0 : -y0 / (1 + y0) ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) hy1
  have hz2 : -y0 / (1 + y0) ≠ -2 := by
    intro h
    rw [div_eq_iff hy1] at h
    exact h2 (by linear_combination h)
  have e : 1 / (-y0 / (1 + y0)) = -1 - 1 / y0 := by field_simp; ring
  rw [theorem226 j hz0 hz2, theorem226 j h0 h2, e, ha]
  ring

end MockTheta.V213
