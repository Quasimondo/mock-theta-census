module

public import QSeries.Analytic.PeriodRationalLimits
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Complete asymptotic expansions at the rationals from a period relation

The analogue of `QSeries.Analytic.PeriodRationalLimits` for expansions to all orders. If
`F(z) = Ψ(z) + z⁻¹NF(−1/z)` (`N² = 1`), `F(z + 1) = DF(z)`, `F = O(e^{−c|Im z|})` for
`|Im z| ≥ 1`, `Ψ` is analytic on the positive reals and has an expansion to all orders at
`0` inside every double cone, then at every rational `x₀`, for every order `n` and every double
cone `|Re z − x₀| ≤ K|Im z|` at `x₀`, there is a polynomial `p` with
`F(z) = p(z − x₀) + O(|z − x₀|^n)` inside the cone (from above and from below at once).

* `HasPolyExp f l x₀`: for every `n` a polynomial `p` with `f(z) − p(z − x₀) = O(|z − x₀|^n)`
  along `l`; closed under sums, products, composition with analytic maps
  (`HasPolyExp.add`, `.mul`, `.comp`), and true for analytic functions;
* `ntexp_zero`, `ntE_add_int`, `ntE_inv`: the expansion at `0`, translation and inversion;
* `ntexp_rational`: the expansions at every rational point.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology Polynomial

/-- `f` has an asymptotic expansion to all orders at `x₀` along `l`. -/
def HasPolyExp (f : ℂ → ℂ) (l : Filter ℂ) (x₀ : ℂ) : Prop :=
  ∀ n : ℕ, ∃ p : ℂ[X], ∃ M : ℝ, ∀ᶠ z in l, ‖f z - p.eval (z - x₀)‖ ≤ M * ‖z - x₀‖ ^ n

namespace HasPolyExp

variable {f g : ℂ → ℂ} {l l' : Filter ℂ} {x₀ : ℂ}

lemma mono (h : HasPolyExp f l x₀) (hl : l' ≤ l) : HasPolyExp f l' x₀ := fun n ↦ by
  obtain ⟨p, M, hM⟩ := h n; exact ⟨p, M, hM.filter_mono hl⟩

lemma congr' (h : HasPolyExp f l x₀) (he : ∀ᶠ z in l, f z = g z) : HasPolyExp g l x₀ :=
  fun n ↦ by
    obtain ⟨p, M, hM⟩ := h n
    exact ⟨p, M, by filter_upwards [hM, he] with z h1 h2; rwa [← h2]⟩

lemma add (hf : HasPolyExp f l x₀) (hg : HasPolyExp g l x₀) :
    HasPolyExp (fun z ↦ f z + g z) l x₀ := fun n ↦ by
  obtain ⟨p, M, hM⟩ := hf n
  obtain ⟨q, M', hM'⟩ := hg n
  refine ⟨p + q, M + M', ?_⟩
  filter_upwards [hM, hM'] with z h1 h2
  rw [eval_add, show f z + g z - (p.eval (z - x₀) + q.eval (z - x₀)) =
    (f z - p.eval (z - x₀)) + (g z - q.eval (z - x₀)) by ring]
  exact (norm_add_le _ _).trans (by linarith)

lemma const_mul (hf : HasPolyExp f l x₀) (c : ℂ) : HasPolyExp (fun z ↦ c * f z) l x₀ :=
  fun n ↦ by
    obtain ⟨p, M, hM⟩ := hf n
    refine ⟨C c * p, ‖c‖ * M, ?_⟩
    filter_upwards [hM] with z h1
    rw [eval_mul, eval_C, ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

lemma neg (hf : HasPolyExp f l x₀) : HasPolyExp (fun z ↦ -f z) l x₀ :=
  (hf.const_mul (-1)).congr' (Eventually.of_forall fun z ↦ by ring)

lemma sub (hf : HasPolyExp f l x₀) (hg : HasPolyExp g l x₀) :
    HasPolyExp (fun z ↦ f z - g z) l x₀ :=
  (hf.add hg.neg).congr' (Eventually.of_forall fun z ↦ by ring)

lemma const (c : ℂ) : HasPolyExp (fun _ ↦ c) l x₀ := fun n ↦
  ⟨C c, 0, Eventually.of_forall fun z ↦ by simp⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, HasPolyExp (F i) l x₀) :
    HasPolyExp (fun z ↦ ∑ i ∈ s, F i z) l x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (l := l) (x₀ := x₀) 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A function that is `O(|z − x₀|^n)` for every `n` does not change an expansion. -/
lemma add_flat (hf : HasPolyExp f l x₀)
    (hg : ∀ n : ℕ, ∃ M : ℝ, ∀ᶠ z in l, ‖g z‖ ≤ M * ‖z - x₀‖ ^ n) :
    HasPolyExp (fun z ↦ f z + g z) l x₀ :=
  hf.add fun n ↦ by
    obtain ⟨M, hM⟩ := hg n
    exact ⟨0, M, by filter_upwards [hM] with z h; simpa using h⟩

/-- Eventual boundedness of `‖p(z − x₀)‖ + |M|‖z − x₀‖^n` near `x₀`. -/
lemma eventually_bdd (hl : l ≤ 𝓝 x₀) (p : ℂ[X]) (M : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ᶠ z in l, ‖p.eval (z - x₀)‖ + |M| * ‖z - x₀‖ ^ n ≤ B := by
  have hc : Continuous fun z : ℂ ↦ ‖p.eval (z - x₀)‖ + |M| * ‖z - x₀‖ ^ n := by fun_prop
  refine ⟨‖p.eval (x₀ - x₀)‖ + |M| * ‖x₀ - x₀‖ ^ n + 1, ?_⟩
  exact (hc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).filter_mono hl
    |>.mono fun z hz ↦ hz.le

lemma mul (hl : l ≤ 𝓝 x₀) (hf : HasPolyExp f l x₀) (hg : HasPolyExp g l x₀) :
    HasPolyExp (fun z ↦ f z * g z) l x₀ := fun n ↦ by
  obtain ⟨p, M, hM⟩ := hf n
  obtain ⟨q, M', hM'⟩ := hg n
  obtain ⟨B, hB⟩ := eventually_bdd hl q M' n
  obtain ⟨B', hB'⟩ := eventually_bdd hl p 0 n
  refine ⟨p * q, |M| * |B| + |B'| * |M'|, ?_⟩
  filter_upwards [hM, hM', hB, hB'] with z h1 h2 h3 h4
  have hw := norm_nonneg (z - x₀)
  have hg' : ‖g z‖ ≤ |B| := by
    have : ‖g z‖ ≤ ‖q.eval (z - x₀)‖ + ‖g z - q.eval (z - x₀)‖ := by
      have := norm_add_le (q.eval (z - x₀)) (g z - q.eval (z - x₀))
      rwa [add_sub_cancel] at this
    have : M' * ‖z - x₀‖ ^ n ≤ |M'| * ‖z - x₀‖ ^ n := by gcongr; exact le_abs_self M'
    linarith [le_abs_self B]
  have hp' : ‖p.eval (z - x₀)‖ ≤ |B'| := by
    simp only [abs_zero, zero_mul, add_zero] at h4; linarith [le_abs_self B']
  rw [eval_mul, show f z * g z - p.eval (z - x₀) * q.eval (z - x₀) =
    (f z - p.eval (z - x₀)) * g z + p.eval (z - x₀) * (g z - q.eval (z - x₀)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have e1 : ‖f z - p.eval (z - x₀)‖ ≤ |M| * ‖z - x₀‖ ^ n :=
    h1.trans (by gcongr; exact le_abs_self M)
  have e2 : ‖g z - q.eval (z - x₀)‖ ≤ |M'| * ‖z - x₀‖ ^ n :=
    h2.trans (by gcongr; exact le_abs_self M')
  calc ‖f z - p.eval (z - x₀)‖ * ‖g z‖ + ‖p.eval (z - x₀)‖ * ‖g z - q.eval (z - x₀)‖
      ≤ (|M| * ‖z - x₀‖ ^ n) * |B| + |B'| * (|M'| * ‖z - x₀‖ ^ n) := by
        gcongr
    _ = _ := by ring

end HasPolyExp

/-- **Analytic functions** have expansions (their Taylor polynomials). -/
theorem hasPolyExp_of_analyticAt {f : ℂ → ℂ} {x₀ : ℂ} {l : Filter ℂ} (hl : l ≤ 𝓝 x₀)
    (hf : AnalyticAt ℂ f x₀) : HasPolyExp f l x₀ := fun n ↦ by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨M, hM⟩ := (hp.isBigO_sub_partialSum_pow n).bound
  refine ⟨∑ k ∈ Finset.range n, C (p.coeff k) * X ^ k, M, ?_⟩
  have ht : Tendsto (fun z ↦ z - x₀) l (𝓝 0) := by
    have := ((continuous_id.sub (continuous_const (y := x₀))).tendsto x₀).mono_left hl
    simpa [Function.comp_def, Pi.sub_def] using this
  filter_upwards [ht.eventually hM] with z hz
  simp only [norm_pow, norm_norm, add_sub_cancel] at hz
  convert hz using 3
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Composition** with an analytic map. -/
theorem HasPolyExp.comp {f φ : ℂ → ℂ} {l l' : Filter ℂ} {x₀ w₀ : ℂ}
    (hf : HasPolyExp f l' w₀) (hφ : AnalyticAt ℂ φ x₀) (hφ0 : φ x₀ = w₀)
    (hl : l ≤ 𝓝 x₀) (ht : Tendsto φ l l') : HasPolyExp (fun z ↦ f (φ z)) l x₀ := fun n ↦ by
  obtain ⟨p, M, hM⟩ := hf n
  have hg : AnalyticAt ℂ (fun z ↦ p.eval (φ z - w₀)) x₀ := by
    have := (hφ.sub (analyticAt_const (v := w₀))).aeval_polynomial p
    simpa [aeval_def, eval₂_eq_eval_map] using this
  obtain ⟨r, M', hM'⟩ := hasPolyExp_of_analyticAt hl hg n
  obtain ⟨L, hL⟩ := hφ.differentiableAt.hasDerivAt.isBigO_sub.bound
  refine ⟨r, |M| * |L| ^ n + M', ?_⟩
  filter_upwards [ht.eventually hM, hM', hL.filter_mono hl] with z h1 h2 h3
  rw [hφ0] at h3
  have h3' : ‖φ z - w₀‖ ≤ |L| * ‖z - x₀‖ := by
    exact h3.trans (by gcongr; exact le_abs_self L)
  have h4 : M * ‖φ z - w₀‖ ^ n ≤ |M| * |L| ^ n * ‖z - x₀‖ ^ n := by
    calc M * ‖φ z - w₀‖ ^ n ≤ |M| * ‖φ z - w₀‖ ^ n := by gcongr; exact le_abs_self M
      _ ≤ |M| * (|L| * ‖z - x₀‖) ^ n := by gcongr
      _ = _ := by ring
  rw [show f (φ z) - r.eval (z - x₀) = (f (φ z) - p.eval (φ z - w₀)) +
    (p.eval (φ z - w₀) - r.eval (z - x₀)) by ring]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### Expansions in the cones -/

/-- All components of `F` have expansions to all orders inside every double cone at `x₀`. -/
def NTE {ι : Type*} (F : ι → ℂ → ℂ) (x₀ : ℝ) : Prop :=
  ∀ k K, HasPolyExp (F k) (𝓝[ntCone K x₀] (x₀ : ℂ)) x₀

lemma ntCone_eq_empty {K x₀ : ℝ} (hK : K < 0) : ntCone K x₀ = ∅ := by
  ext z
  simp only [ntCone, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h
  have : 0 < |z.im| := abs_pos.2 h
  nlinarith [abs_nonneg (z.re - x₀)]

lemma nte_iff_nonneg {ι : Type*} {F : ι → ℂ → ℂ} {x₀ : ℝ} :
    NTE F x₀ ↔ ∀ k K, 0 ≤ K → HasPolyExp (F k) (𝓝[ntCone K x₀] (x₀ : ℂ)) x₀ := by
  refine ⟨fun h k K _ ↦ h k K, fun h k K ↦ ?_⟩
  rcases lt_or_ge K 0 with hK | hK
  · rw [ntCone_eq_empty hK, nhdsWithin_empty]
    exact fun n ↦ ⟨0, 0, by simp⟩
  · exact h k K hK

section TransE

variable {ι : Type*} {F : ι → ℂ → ℂ} {d : ι → ℂ}

lemma ntE_shift (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z) {x c : ℝ}
    (hc : c = 1 ∨ c = -1) (hd : ∀ k, d k ≠ 0) : NTE F x → NTE F (x + c) := by
  intro h k K
  have ht := tendsto_add_ntCone K (x + c) (-c)
  rw [show x + c + -c = x by ring] at ht
  have hl : 𝓝[ntCone K (x + c)] ((x + c : ℝ) : ℂ) ≤ 𝓝 ((x + c : ℝ) : ℂ) := nhdsWithin_le_nhds
  have hc' := (h k K).comp (φ := fun z ↦ z + ((-c : ℝ) : ℂ)) (by fun_prop)
    (by push_cast; ring) hl ht
  have hrel : ∀ z : ℂ, z.im ≠ 0 →
      F k z = (if c = 1 then d k else (d k)⁻¹) * F k (z + ((-c : ℝ) : ℂ)) := by
    intro z hz
    rcases hc with rfl | rfl
    · have := hper k (z + ((-1 : ℝ) : ℂ)) (by simpa using hz)
      simp only [ofReal_neg, ofReal_one, neg_add_cancel_right] at this
      simp only [ite_true, ofReal_neg, ofReal_one]; rw [← this]
    · have := hper k z hz
      have e : ((-(-1 : ℝ) : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [ite_eq_right_iff.2 (by norm_num), e, this]; field_simp [hd k]
  refine ((hc'.const_mul (if c = 1 then d k else (d k)⁻¹)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hrel z hz.1).symm

lemma ntE_add_int (hd : ∀ k, d k ≠ 0) (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z)
    {x : ℝ} (n : ℤ) : NTE F x → NTE F (x + n) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    intro h
    have := ntE_shift hper (c := 1) (Or.inl rfl) hd (ih h)
    push_cast at this ⊢; rwa [← add_assoc]
  | pred n ih =>
    intro h
    have := ntE_shift hper (c := -1) (Or.inr rfl) hd (ih h)
    have e : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) = x + ((-(n : ℤ) : ℤ) : ℝ) + -1 := by push_cast; ring
    rw [e]; exact this

end TransE

section PeriodE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F Ψ : ι → ℂ → ℂ} {N : Matrix ι ι ℂ}

/-- `‖z‖⁻¹ e^{−a/‖z‖} ≤ (n+1)!/a^{n+1} ‖z‖ⁿ`. -/
lemma inv_mul_exp_le {a : ℝ} (ha : 0 < a) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖z‖⁻¹ * Real.exp (-(a * ‖z‖⁻¹)) ≤ (n + 1).factorial / a ^ (n + 1) * ‖z‖ ^ n := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht : 0 ≤ a * ‖z‖⁻¹ := by positivity
  have h := Real.pow_div_factorial_le_exp (hx := ht) (n := n + 1)
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h
  have he : 0 < Real.exp (a * ‖z‖⁻¹) := Real.exp_pos _
  have h1 : Real.exp (-(a * ‖z‖⁻¹)) ≤ (n + 1).factorial / (a * ‖z‖⁻¹) ^ (n + 1) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    calc (Real.exp (a * ‖z‖⁻¹))⁻¹ * (a * ‖z‖⁻¹) ^ (n + 1)
        ≤ (Real.exp (a * ‖z‖⁻¹))⁻¹ * (Real.exp (a * ‖z‖⁻¹) * (n + 1).factorial) := by gcongr
      _ = (n + 1).factorial := by field_simp
  calc ‖z‖⁻¹ * Real.exp (-(a * ‖z‖⁻¹))
      ≤ ‖z‖⁻¹ * ((n + 1).factorial / (a * ‖z‖⁻¹) ^ (n + 1)) := by gcongr
    _ = _ := by rw [mul_pow, inv_pow]; field_simp; ring

omit [DecidableEq ι] in
/-- The term `z⁻¹NF(−1/z)` is `O(|z|ⁿ)` for every `n` inside every double cone at `0`. -/
lemma ntexp_zero_flat
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| → ‖F k z‖ ≤ C * Real.exp (-(c * |z.im|)))
    (k : ι) (K : ℝ) (n : ℕ) : ∃ M : ℝ, ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ),
      ‖z⁻¹ * ∑ j, N k j * F j (-1 / z)‖ ≤ M * ‖z - ((0 : ℝ) : ℂ)‖ ^ n := by
  obtain ⟨C, c, hc, hC⟩ := hdec
  set A := 1 / (1 + K ^ 2)
  have hA : 0 < A := by positivity
  set S := ∑ j, ‖N k j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  refine ⟨|C| * S * ((n + 1).factorial / (c * A) ^ (n + 1)), ?_⟩
  rw [ofReal_zero]
  have hball : ∀ᶠ z in 𝓝[ntCone K 0] (0 : ℂ), ‖z‖ ≤ A :=
    Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds (0 : ℂ) hA)) fun z hz ↦ by simpa using hz
  filter_upwards [hball, self_mem_nhdsWithin] with z hzA hz
  have hz0 := ne_zero_of_mem_ntCone hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre : |z.re| ≤ K * |z.im| := by simpa using hz.2
  have hsq : ‖z‖ ^ 2 ≤ (1 + K ^ 2) * |z.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have : z.re * z.re ≤ K ^ 2 * |z.im| ^ 2 := by
      rw [← abs_mul_abs_self z.re]; nlinarith [abs_nonneg z.re]
    nlinarith [abs_mul_abs_self z.im]
  have him : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [div_eq_mul_inv, Complex.inv_im]
  have hzi : |z.im| ≤ ‖z‖ := abs_im_le_norm z
  have hI : A * ‖z‖⁻¹ ≤ |(-1 / z).im| := by
    rw [him, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2)]
    have hzi0 : 0 < |z.im| := abs_pos.2 hz.1
    rw [show A * ‖z‖⁻¹ = 1 / ((1 + K ^ 2) * ‖z‖) by simp only [A]; field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hI1 : 1 ≤ |(-1 / z).im| := by
    refine le_trans ?_ hI
    rw [le_mul_inv_iff₀ hn]; linarith
  have hb : ∀ j, ‖F j (-1 / z)‖ ≤ |C| * Real.exp (-(c * (A * ‖z‖⁻¹))) := fun j ↦
    (hC j _ hI1).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_pos _).le (abs_nonneg _))
  rw [norm_mul, norm_inv, sub_zero]
  calc ‖z‖⁻¹ * ‖∑ j, N k j * F j (-1 / z)‖
      ≤ ‖z‖⁻¹ * ∑ j, ‖N k j‖ * (|C| * Real.exp (-(c * (A * ‖z‖⁻¹)))) := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]; gcongr; exact hb j
    _ = |C| * S * (‖z‖⁻¹ * Real.exp (-(c * A * ‖z‖⁻¹))) := by
        rw [← Finset.sum_mul]; simp only [S]; ring_nf
    _ ≤ |C| * S * ((n + 1).factorial / (c * A) ^ (n + 1) * ‖z‖ ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_mul_exp_le (mul_pos hc hA) n hz0
    _ = _ := by ring

omit [DecidableEq ι] in
/-- **The expansion at `0`**: that of `Ψ`. -/
theorem ntexp_zero (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    (hΨ0 : ∀ k K, HasPolyExp (Ψ k) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ)) 0)
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| → ‖F k z‖ ≤ C * Real.exp (-(c * |z.im|))) :
    NTE F 0 := by
  rw [nte_iff_nonneg]
  intro k K hK
  refine ((hΨ0 k K).add_flat (ntexp_zero_flat (N := N) hdec k K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hrel k z hz.1).symm

/-- **Inversion**: the expansions at `−1/x` give those at `x ≠ 0`. -/
theorem ntE_inv (hN : N * N = 1)
    (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    (hΨa : ∀ k (x : ℝ), 0 < x → AnalyticAt ℂ (Ψ k) x) {x : ℝ} (hx : x ≠ 0) :
    NTE F (-1 / x) → NTE F x := by
  intro hE
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  rw [nte_iff_nonneg]
  intro k K hK
  have hw := tendsto_neg_inv_ntCone hx hK
  have hl : 𝓝[ntCone K x] (x : ℂ) ≤ 𝓝 (x : ℂ) := nhdsWithin_le_nhds
  have hφ : AnalyticAt ℂ (fun z : ℂ ↦ -1 / z) (x : ℂ) :=
    analyticAt_const.div analyticAt_id hx'
  have hF : ∀ j, HasPolyExp (fun z ↦ F j (-1 / z)) (𝓝[ntCone K x] (x : ℂ)) x := fun j ↦
    (hE j (2 * K + 1)).comp hφ (by push_cast; rfl) hl hw
  have hinv : HasPolyExp (fun z : ℂ ↦ z⁻¹) (𝓝[ntCone K x] (x : ℂ)) x :=
    hasPolyExp_of_analyticAt hl (analyticAt_inv hx')
  rcases hx.lt_or_gt with hneg | hpos
  · have hy : 0 < -1 / x := by
      rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg one_pos hneg
    have hP : ∀ j, HasPolyExp (fun z ↦ Ψ j (-1 / z)) (𝓝[ntCone K x] (x : ℂ)) x := fun j ↦ by
      refine hasPolyExp_of_analyticAt hl ?_
      have := hΨa j _ hy
      push_cast at this
      exact this.comp hφ
    have h := (hinv.neg).mul hl (HasPolyExp.sum Finset.univ fun j _ ↦
      ((hF j).sub (hP j)).const_mul (N k j))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 := ne_zero_of_mem_ntCone hz
    have hwim : (-1 / z).im ≠ 0 := by
      have : (-1 / z).im = z.im / Complex.normSq z := by
        simp [div_eq_mul_inv, Complex.inv_im]
      rw [this]; exact div_ne_zero hz.1 (Complex.normSq_pos.2 hz0).ne'
    have e : ∀ j, F j (-1 / z) - Ψ j (-1 / z) = -z * ∑ l, N j l * F l z := by
      intro j
      rw [hrel j _ hwim, show -1 / (-1 / z) = z by field_simp,
        show (-1 / z)⁻¹ = -z by rw [inv_div]; ring]
      ring
    simp_rw [e]
    have : ∑ j, N k j * (-z * ∑ l, N j l * F l z) = -z * ∑ j, N k j * ∑ l, N j l * F l z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this, sum_mul_sum_of_sq hN]
    field_simp
  · have h := (hasPolyExp_of_analyticAt hl (hΨa k x hpos)).add
      (hinv.mul hl (HasPolyExp.sum Finset.univ fun j _ ↦ (hF j).const_mul (N k j)))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrel k z hz.1).symm

/-- **Expansions at the rationals.** Under the period relation `F(z) = Ψ(z) + z⁻¹NF(−1/z)`
(`N² = 1`, `Ψ` analytic on the positive reals with expansions to all orders at `0` inside the
cones), `F(z + 1) = DF(z)` (`D` diagonal, invertible) and `F = O(e^{−c|Im z|})` for
`|Im z| ≥ 1`, at every rational `p/q` all components of `F` have expansions to all orders inside
every double cone. -/
theorem ntexp_rational {d : ι → ℂ} (hd : ∀ k, d k ≠ 0)
    (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z) (hN : N * N = 1)
    (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    (hΨa : ∀ k (x : ℝ), 0 < x → AnalyticAt ℂ (Ψ k) x)
    (hΨ0 : ∀ k K, HasPolyExp (Ψ k) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ)) 0)
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| → ‖F k z‖ ≤ C * Real.exp (-(c * |z.im|)))
    (x : ℚ) : NTE F x := by
  have h0 : NTE F 0 := ntexp_zero hrel hΨ0 hdec
  suffices H : ∀ q : ℕ, ∀ p : ℤ, 0 < q → NTE F ((p : ℝ) / q) by
    have := H x.den x.num x.pos
    rwa [show ((x.num : ℝ) / x.den) = ((x : ℚ) : ℝ) by
      rw [Rat.cast_def]] at this
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hq
    have hdec' : p % q + q * (p / q) = p := by
      have := Int.mul_ediv_add_emod p q; linarith
    set r := p % q
    set a := p / q
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hrq : r < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    have hx : (p : ℝ) / q = (r : ℝ) / q + a := by
      rw [← hdec']; push_cast; field_simp
    rw [hx]
    refine ntE_add_int hd hper a ?_
    rcases hr0.lt_or_eq with hr | hr
    · have hrx : (r : ℝ) / q ≠ 0 := by
        have : (0 : ℝ) < r := by exact_mod_cast hr
        positivity
      refine ntE_inv hN hrel hΨa hrx ?_
      have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have := ih r.toNat (by omega) (-(q : ℤ)) (by omega)
      rwa [show ((-(q : ℤ) : ℤ) : ℝ) / (r.toNat : ℕ) = -1 / ((r : ℝ) / q) by
        rw [show ((r.toNat : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast hrn]
        have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        push_cast; field_simp] at this
    · rw [← hr]; simpa using h0

end PeriodE

end QSeries.Analytic
