module

public import MockTheta.N77AK7Split
public import QSeries.Analytic.BesselKMellin
import Mathlib.Tactic
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Unfolding a cone sum of `∫_ℝ f` into the integral over a period of a lattice sum

Let `g` permute `ℤ²` with `a(gq) = a(q)e^L`, `b(gq) = b(q)e^{−L}` and `w(gq) = w(q)`, and let `S`
be `g`-invariant with `ab ≠ 0` on `S`. The cone `a² + b² − 14|ab| < 0` (that is
`e^{−L} < |a/b| < e^L`, since `e^L + e^{−L} = 14`) is a fundamental domain for `g` on `S` when no
point of `S` lies on its boundary, so (`n77_ak7_unfold`)

  `Σ_{q ∈ S, cone} w(q)∫_ℝ f(V, u, a(q), b(q)) du = ∫₀^L Σ_{q ∈ S} w(q) f(V, u, a(q), b(q)) du`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N77

/-! ### `f` is integrable on `ℝ` -/

lemma n77_ak7_f_le_gauss {V a b : ℝ} (hV : 0 < V) (u : ℝ) :
    n77_ak7_f V u a b ≤ rexp (-(π * V / 12 * min (a ^ 2) (b ^ 2)) * u ^ 2) := by
  unfold n77_ak7_f
  refine Real.exp_le_exp.2 ?_
  set m := min (a ^ 2) (b ^ 2)
  have hm1 : m ≤ a ^ 2 := min_le_left _ _
  have hm2 : m ≤ b ^ 2 := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (sq_nonneg a) (sq_nonneg b)
  have hc := QSeries.Analytic.bk_cosh_ge (2 * u)
  rw [Real.cosh_eq] at hc
  have e1 := Real.exp_pos (2 * u)
  have e2 := Real.exp_pos (-(2 * u))
  have : 2 * m * u ^ 2 ≤ a ^ 2 * rexp (2 * u) + b ^ 2 * rexp (-(2 * u)) := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 e1.le, mul_le_mul_of_nonneg_right hm2 e2.le]
  have hπ : 0 < π * V / 24 := by positivity
  nlinarith

lemma n77_ak7_integrable_f {V a b : ℝ} (hV : 0 < V) (ha : a ≠ 0) (hb : b ≠ 0) :
    Integrable fun u ↦ n77_ak7_f V u a b := by
  have hm : 0 < π * V / 12 * min (a ^ 2) (b ^ 2) := by
    have : 0 < min (a ^ 2) (b ^ 2) := lt_min (by positivity) (by positivity)
    positivity
  refine (integrable_exp_neg_mul_sq hm).mono' (n77_ak7_continuous_f V a b).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (n77_ak7_f_pos _ _ _ _).le]
  simpa [neg_mul] using n77_ak7_f_le_gauss (a := a) (b := b) hV u

/-! ### Powers of `g` -/

section Powers

variable {a b w : ℤ × ℤ → ℝ} {g : Equiv.Perm (ℤ × ℤ)} {S : Set (ℤ × ℤ)}

lemma n77_ak7_ginv (g : Equiv.Perm (ℤ × ℤ)) (q : ℤ × ℤ) : g (g⁻¹ q) = q :=
  g.apply_symm_apply q

lemma n77_ak7_zpow_ab (ha : ∀ q, a (g q) = a q * rexp n77_ak7_L)
    (hb : ∀ q, b (g q) = b q * rexp (-n77_ak7_L)) (k : ℤ) (q : ℤ × ℤ) :
    a ((g ^ k) q) = a q * rexp (k * n77_ak7_L) ∧
      b ((g ^ k) q) = b q * rexp (-(k * n77_ak7_L)) := by
  have ha' : ∀ q, a (g⁻¹ q) = a q * rexp (-n77_ak7_L) := fun q ↦ by
    have := ha (g⁻¹ q); rw [n77_ak7_ginv] at this
    rw [this, mul_assoc, ← Real.exp_add]; simp
  have hb' : ∀ q, b (g⁻¹ q) = b q * rexp n77_ak7_L := fun q ↦ by
    have := hb (g⁻¹ q); rw [n77_ak7_ginv] at this
    rw [this, mul_assoc, ← Real.exp_add]; simp
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, (ih _).1, (ih _).2, ha, hb, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    push_cast; constructor <;> ring_nf
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, (ih _).1, (ih _).2, ha', hb', mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    push_cast; constructor <;> ring_nf

lemma n77_ak7_zpow_inv {P : ℤ × ℤ → Prop} (hP : ∀ q, P (g q) ↔ P q) (k : ℤ) (q : ℤ × ℤ) :
    P ((g ^ k) q) ↔ P q := by
  have hP' : ∀ q, P (g⁻¹ q) ↔ P q := fun q ↦ by
    rw [← hP (g⁻¹ q), n77_ak7_ginv]
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply]; exact (ih _).trans (hP _)
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply]; exact (ih _).trans (hP' _)

lemma n77_ak7_zpow_w (hw : ∀ q, w (g q) = w q) (k : ℤ) (q : ℤ × ℤ) : w ((g ^ k) q) = w q := by
  have hw' : ∀ q, w (g⁻¹ q) = w q := fun q ↦ by rw [← hw (g⁻¹ q), n77_ak7_ginv]
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hw]
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hw']

end Powers

/-! ### The cone and the logarithmic ratio -/

lemma n77_ak7_exp_L_add : rexp n77_ak7_L + rexp (-n77_ak7_L) = 14 := by
  rw [n77_ak7_exp_L, n77_ak7_exp_neg_L]; ring

/-- `ℓ = log|a| − log|b|`. -/
def n77_ak7_ell (a b : ℝ) : ℝ := Real.log |a| - Real.log |b|

lemma n77_ak7_cone_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 2 - 14 * |a * b| < 0 ↔ |n77_ak7_ell a b| < n77_ak7_L := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have hρ : rexp (n77_ak7_ell a b) = |a| / |b| := by
    rw [n77_ak7_ell, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have key : a ^ 2 + b ^ 2 - 14 * |a * b| =
      |b| ^ 2 * ((rexp (n77_ak7_ell a b) - rexp n77_ak7_L) *
        (rexp (n77_ak7_ell a b) - rexp (-n77_ak7_L))) := by
    rw [hρ, abs_mul, ← n77_ak7_exp_L_add]
    have e : rexp n77_ak7_L * rexp (-n77_ak7_L) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    rw [← sq_abs a, ← sq_abs b]
    linear_combination (-|b| ^ 2) * e
  rw [key, abs_lt]
  have hb2 : 0 < |b| ^ 2 := by positivity
  constructor
  · intro h
    have h' : (rexp (n77_ak7_ell a b) - rexp n77_ak7_L) *
        (rexp (n77_ak7_ell a b) - rexp (-n77_ak7_L)) < 0 := by
      by_contra hc; push Not at hc; nlinarith
    rcases mul_neg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Real.exp_lt_exp.1 (by linarith : rexp n77_ak7_L < rexp (n77_ak7_ell a b))
      have := Real.exp_lt_exp.1 (by linarith : rexp (n77_ak7_ell a b) < rexp (-n77_ak7_L))
      linarith [n77_ak7_L_pos]
    · exact ⟨Real.exp_lt_exp.1 (by linarith), Real.exp_lt_exp.1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have := Real.exp_lt_exp.2 h1
    have := Real.exp_lt_exp.2 h2
    exact mul_neg_of_pos_of_neg hb2 (mul_neg_of_neg_of_pos (by linarith) (by linarith))

lemma n77_ak7_bd_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hbd : a ^ 2 + b ^ 2 - 14 * |a * b| ≠ 0) : |n77_ak7_ell a b| ≠ n77_ak7_L := by
  intro h
  apply hbd
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have hρ : rexp (n77_ak7_ell a b) = |a| / |b| := by
    rw [n77_ak7_ell, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have e : rexp n77_ak7_L * rexp (-n77_ak7_L) = 1 := by rw [← Real.exp_add]; simp
  have hz : (rexp (n77_ak7_ell a b) - rexp n77_ak7_L) *
      (rexp (n77_ak7_ell a b) - rexp (-n77_ak7_L)) = 0 := by
    rcases abs_eq (n77_ak7_L_pos.le) |>.1 h with h' | h' <;> rw [h'] <;> ring
  have key : a ^ 2 + b ^ 2 - 14 * |a * b| =
      |b| ^ 2 * ((rexp (n77_ak7_ell a b) - rexp n77_ak7_L) *
        (rexp (n77_ak7_ell a b) - rexp (-n77_ak7_L))) := by
    rw [hρ, abs_mul, ← n77_ak7_exp_L_add]
    field_simp
    rw [← sq_abs a, ← sq_abs b]
    linear_combination (-|b| ^ 2) * e
  rw [key, hz, mul_zero]

lemma n77_ak7_ell_scale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    n77_ak7_ell (a * rexp t) (b * rexp (-t)) = n77_ak7_ell a b + 2 * t := by
  simp only [n77_ak7_ell, abs_mul, Real.abs_exp]
  rw [Real.log_mul (abs_pos.2 ha).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (abs_pos.2 hb).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-! ### Summing the translates of an integrable function over the periods -/

lemma n77_ak7_hasSum_periods {h : ℝ → ℝ} (hi : Integrable h) (hc : Continuous h) :
    HasSum (fun k : ℤ ↦ ∫ u in 0..n77_ak7_L, h (u + k * n77_ak7_L)) (∫ u, h u) := by
  have hL := n77_ak7_L_pos
  have hU := iUnion_Ioc_add_zsmul hL (0 : ℝ)
  have hs := hasSum_integral_iUnion (μ := volume) (f := h)
    (fun k : ℤ ↦ measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_add_zsmul (0 : ℝ) n77_ak7_L)
    (by rw [hU]; exact hi.integrableOn)
  rw [hU, Measure.restrict_univ] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hk : (0 : ℝ) + k • n77_ak7_L ≤ 0 + (k + 1) • n77_ak7_L := by
    simp only [zero_add, zsmul_eq_mul]; push_cast; nlinarith
  rw [intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_of_le hk]
  simp only [zero_add, zsmul_eq_mul]; push_cast; ring_nf

/-! ### The unfolding theorem -/

/-- **Unfolding.** For a `g`-equivariant family `(a, b, w)` without points on the boundary of
the cone, the cone sum of `w ∫_ℝ f` is the integral over one period of the full lattice sum. -/
theorem n77_ak7_unfold {V : ℝ} (hV : 0 < V) {a b w : ℤ × ℤ → ℝ} {g : Equiv.Perm (ℤ × ℤ)}
    (ha : ∀ q, a (g q) = a q * rexp n77_ak7_L) (hb : ∀ q, b (g q) = b q * rexp (-n77_ak7_L))
    (hw : ∀ q, w (g q) = w q)
    (hnz : ∀ q, w q ≠ 0 → a q ≠ 0 ∧ b q ≠ 0 ∧ a q ^ 2 + b q ^ 2 - 14 * |a q * b q| ≠ 0)
    {M : ℤ × ℤ → ℝ} (hM : Summable M)
    (hMb : ∀ q, ∀ u ∈ Icc 0 n77_ak7_L, |w q| * n77_ak7_f V u (a q) (b q) ≤ M q) :
    HasSum (fun q ↦ if a q ^ 2 + b q ^ 2 - 14 * |a q * b q| < 0 then
        w q * ∫ u, n77_ak7_f V u (a q) (b q) else 0)
      (∫ u in 0..n77_ak7_L, ∑' q, w q * n77_ak7_f V u (a q) (b q)) := by
  have hL := n77_ak7_L_pos
  set F : ℤ × ℤ → ℝ → ℝ := fun q u ↦ w q * n77_ak7_f V u (a q) (b q) with hF
  have hFb : ∀ q, ∀ u ∈ Set.uIoc 0 n77_ak7_L, ‖F q u‖ ≤ M q := fun q u hu ↦ by
    rw [uIoc_of_le hL.le] at hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (n77_ak7_f_pos _ _ _ _)]
    exact hMb q u ⟨hu.1.le, hu.2⟩
  -- step 1: exchange sum and integral
  have h1 : HasSum (fun q ↦ ∫ u in 0..n77_ak7_L, F q u)
      (∫ u in 0..n77_ak7_L, ∑' q, F q u) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun q _ ↦ M q)
      (fun q ↦ (continuous_const.mul (n77_ak7_continuous_f V (a q) (b q))).aestronglyMeasurable)
      (fun q ↦ Eventually.of_forall fun u hu ↦ hFb q u hu)
      (Eventually.of_forall fun _ _ ↦ hM) intervalIntegrable_const
      (Eventually.of_forall fun u hu ↦ (hM.of_norm_bounded fun q ↦ hFb q u hu).hasSum)
  -- step 2: the orbits
  let C := {c : ℤ × ℤ // w c ≠ 0 ∧ |n77_ak7_ell (a c) (b c)| < n77_ak7_L}
  let Φ : C × ℤ → ℤ × ℤ := fun x ↦ (g ^ x.2) x.1.1
  have hell : ∀ c, w c ≠ 0 → ∀ j : ℤ,
      n77_ak7_ell (a ((g ^ j) c)) (b ((g ^ j) c)) = n77_ak7_ell (a c) (b c) + 2 * (j * n77_ak7_L) :=
    fun c hc j ↦ by
      rw [(n77_ak7_zpow_ab ha hb j c).1, (n77_ak7_zpow_ab ha hb j c).2]
      exact n77_ak7_ell_scale (hnz c hc).1 (hnz c hc).2.1 _
  have hΦi : Function.Injective Φ := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ h
    simp only [Φ] at h
    have e : c.1 = (g ^ (k' - k)) c'.1 := by
      rw [show k' - k = -k + k' by ring, zpow_add, Equiv.Perm.mul_apply, ← h,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have e2 := hell c'.1 c'.2.1 (k' - k)
    rw [← e] at e2
    have h1 := abs_lt.1 c.2.2
    have h2 := abs_lt.1 c'.2.2
    have hj1 : ((k' - k : ℤ) : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have hj2 : (-1 : ℝ) < ((k' - k : ℤ) : ℝ) := by
      by_contra hc; push Not at hc; nlinarith
    have hj : k' - k = 0 := by
      have := Int.cast_lt.1 (by simpa using hj1 : ((k' - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      have := Int.cast_lt.1 (by simpa using hj2 : ((-1 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ))
      omega
    have hk : k = k' := by omega
    subst hk
    rw [sub_self, zpow_zero, Equiv.Perm.one_apply] at e
    exact Prod.ext (Subtype.ext e) rfl
  have hΦr : ∀ q, w q ≠ 0 → q ∈ Set.range Φ := fun q hq ↦ by
    set e := n77_ak7_ell (a q) (b q)
    set k : ℤ := ⌊e / (2 * n77_ak7_L) + 1 / 2⌋
    have hk1 := Int.floor_le (e / (2 * n77_ak7_L) + 1 / 2)
    have hk2 := Int.lt_floor_add_one (e / (2 * n77_ak7_L) + 1 / 2)
    have hc : w ((g ^ (-k)) q) ≠ 0 := by rwa [n77_ak7_zpow_w hw]
    have he := hell q hq (-k)
    have hbd := n77_ak7_bd_iff (hnz _ hc).1 (hnz _ hc).2.1 (hnz _ hc).2.2
    have hlo : -n77_ak7_L ≤ e - 2 * (k * n77_ak7_L) := by
      have : (k : ℝ) ≤ e / (2 * n77_ak7_L) + 1 / 2 := hk1
      have h2L : 0 < 2 * n77_ak7_L := by linarith
      have := mul_le_mul_of_nonneg_right this h2L.le
      rw [add_mul, div_mul_cancel₀ _ h2L.ne'] at this
      linarith
    have hhi : e - 2 * (k * n77_ak7_L) < n77_ak7_L := by
      have : e / (2 * n77_ak7_L) + 1 / 2 < k + 1 := hk2
      have h2L : 0 < 2 * n77_ak7_L := by linarith
      have := mul_lt_mul_of_pos_right this h2L
      rw [add_mul, div_mul_cancel₀ _ h2L.ne'] at this
      linarith
    push_cast at he
    have hlt : |n77_ak7_ell (a ((g ^ (-k)) q)) (b ((g ^ (-k)) q))| < n77_ak7_L := by
      rw [he] at hbd ⊢
      refine abs_lt.2 ⟨lt_of_le_of_ne (by linarith) fun h ↦ hbd ?_, by linarith⟩
      rw [← h, abs_neg, abs_of_pos hL]
    refine ⟨(⟨_, hc, hlt⟩, k), ?_⟩
    simp only [Φ]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  have h2 : HasSum ((fun q ↦ ∫ u in 0..n77_ak7_L, F q u) ∘ Φ)
      (∫ u in 0..n77_ak7_L, ∑' q, F q u) := by
    refine (hΦi.hasSum_iff fun q hq ↦ ?_).2 h1
    have : w q = 0 := by by_contra h; exact hq (hΦr q h)
    simp [hF, this]
  -- step 3: the fibres
  have h3 : HasSum (fun c : C ↦ w c.1 * ∫ u, n77_ak7_f V u (a c.1) (b c.1))
      (∫ u in 0..n77_ak7_L, ∑' q, F q u) := by
    refine h2.prod_fiberwise fun c ↦ ?_
    have hn := hnz c.1 c.2.1
    have := n77_ak7_hasSum_periods (h := fun u ↦ w c.1 * n77_ak7_f V u (a c.1) (b c.1))
      ((n77_ak7_integrable_f hV hn.1 hn.2.1).const_mul _)
      (continuous_const.mul (n77_ak7_continuous_f _ _ _))
    rw [integral_const_mul] at this
    refine this.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Φ, hF]
    rw [n77_ak7_zpow_w hw, (n77_ak7_zpow_ab ha hb k c.1).1, (n77_ak7_zpow_ab ha hb k c.1).2]
    simp only [n77_ak7_f_shift]
  -- step 4: back to `ℤ²`
  have hsub : Function.Injective (fun c : C ↦ c.1) := Subtype.val_injective
  refine (hsub.hasSum_iff fun q hq ↦ ?_).1 ?_
  · by_cases hw0 : w q = 0
    · simp [hw0]
    have hn := hnz q hw0
    rw [if_neg]
    rw [n77_ak7_cone_iff hn.1 hn.2.1]
    exact fun h ↦ hq ⟨⟨q, hw0, h⟩, rfl⟩
  · refine h3.congr_fun fun c ↦ ?_
    have hn := hnz c.1 c.2.1
    simp only [Function.comp_apply]
    rw [if_pos ((n77_ak7_cone_iff hn.1 hn.2.1).2 c.2.2)]

end MockTheta.N77
