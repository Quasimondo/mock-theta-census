module

public import MockTheta.N77AL1Real
public import QSeries.Analytic.TsumHolo
import Mathlib.Tactic

/-!
# Ramanujan's identity (L1) of v192 on the unit disc

`θ₄(q)𝒪(q) = v₁(−q) − 2P(q)` for `|q| < 1` (`n77_a_L1`), the hypothesis `N75.n75_b1_L1` of
`MockTheta/N75B1C86.lean` and its users.

Both sides are holomorphic on the unit disc: `θ₄ = (q; q)_∞/(−q; q)_∞` (Gauss), and the series
`𝒪(q)`, `v₁(−q)`, `P(q)` converge normally on smaller discs (`n77_a_diffOn_series`), with the
reciprocal products bounded by `exp(1/(1 − r)²)` on `|q| ≤ r` (`n77_a_norm_inv_prod_le`). They
agree on `0 < q < 1` (`n77_a_L1_real`), so they agree on the disc by the identity theorem.
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic

noncomputable section

namespace MockTheta.N77

open MockTheta.V221 MockTheta.V215 MockTheta.V189 MockTheta.N75

/-- `‖(∏_{i∈s} (1 + a(i)))⁻¹‖ ≤ exp(1/(1 − r)²)` and the product is non-zero, if
`‖a(i)‖ ≤ r^{e(i)}` with `e` injective on `s`, `e ≥ 1` on `s` and `0 ≤ r < 1`. -/
lemma n77_a_norm_inv_prod_le {s : Finset ℕ} {a : ℕ → ℂ} {e : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (he : Set.InjOn e s) (he1 : ∀ i ∈ s, 1 ≤ e i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r ^ e i) :
    ∏ i ∈ s, (1 + a i) ≠ 0 ∧ ‖(∏ i ∈ s, (1 + a i))⁻¹‖ ≤ Real.exp (1 / (1 - r) ^ 2) := by
  have h1r : 0 < 1 - r := by linarith
  have hfac : ∀ i ∈ s, 1 - r ≤ ‖1 + a i‖ := fun i hi ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (-a i)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    have h2 : r ^ e i ≤ r := pow_le_of_le_one hr0 hr1.le (by have := he1 i hi; omega)
    linarith [ha i hi]
  have hfac' : ∀ i ∈ s, ‖(1 + a i)⁻¹‖ ≤ Real.exp (r ^ e i / (1 - r)) := fun i hi ↦ by
    have hpe : r ^ e i ≤ r := pow_le_of_le_one hr0 hr1.le (by have := he1 i hi; omega)
    have hpe0 : 0 ≤ r ^ e i := pow_nonneg hr0 _
    have h1 : 1 - r ^ e i ≤ ‖1 + a i‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-a i)
      rw [sub_neg_eq_add, norm_one, norm_neg] at h1
      linarith [ha i hi]
    have h2 : 0 < 1 - r ^ e i := by linarith
    rw [norm_inv]
    calc ‖1 + a i‖⁻¹ ≤ (1 - r ^ e i)⁻¹ := inv_anti₀ h2 h1
      _ = 1 + r ^ e i / (1 - r ^ e i) := by field_simp; ring
      _ ≤ Real.exp (r ^ e i / (1 - r ^ e i)) := by
          linarith [Real.add_one_le_exp (r ^ e i / (1 - r ^ e i))]
      _ ≤ Real.exp (r ^ e i / (1 - r)) :=
          Real.exp_le_exp.2 (div_le_div_of_nonneg_left hpe0 h1r (by linarith))
  have hne : ∏ i ∈ s, (1 + a i) ≠ 0 := prod_ne_zero_iff.2 fun i hi h ↦ by
    have := hfac i hi; rw [h, norm_zero] at this; linarith
  refine ⟨hne, ?_⟩
  rw [← prod_inv_distrib, norm_prod]
  calc ∏ i ∈ s, ‖(1 + a i)⁻¹‖ ≤ ∏ i ∈ s, Real.exp (r ^ e i / (1 - r)) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac'
    _ = Real.exp (∑ i ∈ s, r ^ e i / (1 - r)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - r) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        rw [← sum_div, div_le_div_iff₀ h1r (by positivity)]
        have hs : ∑ i ∈ s, r ^ e i ≤ 1 / (1 - r) := by
          rw [← sum_image (f := fun j ↦ r ^ j) he, one_div, ← tsum_geometric_of_lt_one hr0 hr1]
          exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
            (fun _ _ ↦ pow_nonneg hr0 _)
        calc (∑ i ∈ s, r ^ e i) * (1 - r) ^ 2 ≤ 1 / (1 - r) * (1 - r) ^ 2 :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = 1 * (1 - r) := by field_simp

/-- A series of functions holomorphic on the unit disc with `‖f(n, z)‖ ≤ C_r·rⁿ` for `|z| < r`
is holomorphic on the unit disc. -/
lemma n77_a_diffOn_series {f : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (hb : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ C : ℝ, ∀ n z, ‖z‖ < r → ‖f n z‖ ≤ C * r ^ n) :
    DifferentiableOn ℂ (fun z ↦ ∑' n, f n z) (ball 0 1) := by
  refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  have hx1 : ‖x‖ < 1 := by simpa using hx
  set ρ := (1 + ‖x‖) / 2
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  obtain ⟨C, hC⟩ := hb ρ hρ0 hρ1
  have hsub : ∀ y ∈ ball x ((1 - ‖x‖) / 2), ‖y‖ < ρ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have := norm_le_insert' y x
    have := norm_sub_norm_le y x
    simp only [ρ]; linarith
  refine ⟨(1 - ‖x‖) / 2, by linarith, fun n ↦ C * ρ ^ n,
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left C, fun n ↦ (hd n).mono fun y hy ↦ ?_,
    fun n y hy ↦ hC n y (hsub y hy)⟩
  have := hsub y hy
  rw [mem_ball_zero_iff]; linarith

lemma n77_a_pow_le {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr1 : r < 1) {a b : ℕ} (hab : b ≤ a) :
    ‖z ^ a‖ ≤ r ^ b := by
  rw [norm_pow]
  calc ‖z‖ ^ a ≤ r ^ a := pow_le_pow_left₀ (norm_nonneg _) hz.le a
    _ ≤ r ^ b := pow_le_pow_of_le_one ((norm_nonneg _).trans hz.le) hr1.le hab

lemma n77_a_pow_le' {z : ℂ} (hz : ‖z‖ < 1) {a b : ℕ} (hab : b ≤ a) : ‖z ^ a‖ ≤ ‖z‖ ^ b := by
  rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hz.le hab

lemma n77_a_term_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr1 : r < 1) {s : Finset ℕ} {a : ℕ → ℂ}
    {e : ℕ → ℕ} (he : Set.InjOn e s) (he1 : ∀ i ∈ s, 1 ≤ e i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r ^ e i) {c : ℂ} {n : ℕ} (hc : ‖c‖ ≤ r ^ n) :
    ‖c * (∏ i ∈ s, (1 + a i))⁻¹‖ ≤ Real.exp (1 / (1 - r) ^ 2) * r ^ n := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz.le
  rw [norm_mul, mul_comm (Real.exp _)]
  exact mul_le_mul hc (n77_a_norm_inv_prod_le hr0 hr1 he he1 ha).2 (norm_nonneg _)
    (pow_nonneg hr0 _)

lemma n77_a_diff_term {s : Finset ℕ} {e : ℕ → ℕ} (he : Set.InjOn e s) (he1 : ∀ i ∈ s, 1 ≤ e i)
    (b : ℕ → ℂ → ℂ) (hbd : ∀ i, Differentiable ℂ (b i))
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ∀ i ∈ s, ‖b i z‖ ≤ ‖z‖ ^ e i) (c : ℂ → ℂ)
    (hc : Differentiable ℂ c) :
    DifferentiableOn ℂ (fun z ↦ c z * (∏ i ∈ s, (1 + b i z))⁻¹) (ball 0 1) := by
  refine hc.differentiableOn.mul (DifferentiableOn.inv ?_ fun z hz ↦ ?_)
  · exact (Differentiable.fun_finsetProd fun i _ ↦
      (differentiable_const _).add (hbd i)).differentiableOn
  · have hz1 : ‖z‖ < 1 := by simpa using hz
    exact (n77_a_norm_inv_prod_le (norm_nonneg z) hz1 he he1 (hb z hz1)).1

/-- `𝒪` is holomorphic on the unit disc. -/
lemma n77_a_oeF_diffOn : DifferentiableOn ℂ oeF (ball 0 1) := by
  have key := n77_a_diffOn_series (f := fun k z ↦ z ^ (k * (k + 1) / 2) * (pochQ (z ^ 2) k)⁻¹)
    (fun k ↦ ?_) fun r hr0 hr1 ↦ ⟨Real.exp (1 / (1 - r) ^ 2), fun k z hz ↦ ?_⟩
  · exact key.congr fun z _ ↦ rfl
  · have e : (fun z : ℂ ↦ z ^ (k * (k + 1) / 2) * (pochQ (z ^ 2) k)⁻¹) =
        fun z ↦ z ^ (k * (k + 1) / 2) * (∏ i ∈ range k, (1 + -(z ^ 2) ^ (i + 1)))⁻¹ := by
      ext z; simp [pochQ, sub_eq_add_neg]
    rw [e]
    refine n77_a_diff_term (e := fun i ↦ i + 1) (fun _ _ _ _ h ↦ by simpa using h)
      (fun _ _ ↦ by omega) (fun i z ↦ -(z ^ 2) ^ (i + 1)) (fun i ↦ by fun_prop)
      (fun z hz i _ ↦ ?_) _ (by fun_prop)
    rw [norm_neg, ← pow_mul]
    exact n77_a_pow_le' hz (by omega)
  · have e : pochQ (z ^ 2) k = ∏ i ∈ range k, (1 + -(z ^ 2) ^ (i + 1)) := by
      simp [pochQ, sub_eq_add_neg]
    rw [e]
    refine n77_a_term_bound hz hr1 (e := fun i ↦ i + 1) (fun _ _ _ _ h ↦ by simpa using h)
      (fun _ _ ↦ by omega) (fun i _ ↦ ?_) (n77_a_pow_le hz hr1 (le_tri k))
    rw [norm_neg, ← pow_mul]
    exact n77_a_pow_le hz hr1 (by omega)

/-- `q ↦ v₁(−q)` is holomorphic on the unit disc. -/
lemma n77_a_v1_diffOn : DifferentiableOn ℂ (fun q ↦ n75_b1_v1 (-q)) (ball 0 1) := by
  have he : Set.InjOn (fun j : ℕ ↦ j) (Icc 1 0 : Finset ℕ) := fun _ _ _ _ h ↦ h
  refine (n77_a_diffOn_series (f := fun m z ↦ (-z) ^ (m * (m + 1) / 2) *
    (∏ k ∈ Icc 1 m, (1 + (-z) ^ (2 * k)))⁻¹) (fun m ↦ ?_)
    fun r hr0 hr1 ↦ ⟨Real.exp (1 / (1 - r) ^ 2), fun m z hz ↦ ?_⟩).congr fun z _ ↦ rfl
  · refine n77_a_diff_term (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (fun k z ↦ (-z) ^ (2 * k)) (fun k ↦ by fun_prop)
      (fun z hz k _ ↦ ?_) _ (by fun_prop)
    rw [← norm_neg z]; exact n77_a_pow_le' (by rwa [norm_neg]) (by omega)
  · have hz' : ‖-z‖ < r := by rwa [norm_neg]
    exact n77_a_term_bound hz hr1 (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (fun k _ ↦ n77_a_pow_le hz' hr1 (by omega))
      (n77_a_pow_le hz' hr1 (le_tri m))

/-- `P` is holomorphic on the unit disc. -/
lemma n77_a_P_diffOn : DifferentiableOn ℂ n75_b1_P (ball 0 1) := by
  have hi : Set.InjOn (fun k : ℕ ↦ 2 * k + 1) (Set.univ : Set ℕ) := fun _ _ _ _ h ↦ by
    simp only at h; omega
  refine (n77_a_diffOn_series (f := fun m z ↦ (-1) ^ m * z ^ (2 * (m + 1) ^ 2) *
    (∏ k ∈ range (2 * (m + 1)), (1 + z ^ (2 * k + 1)))⁻¹) (fun m ↦ ?_)
    fun r hr0 hr1 ↦ ⟨Real.exp (1 / (1 - r) ^ 2), fun m z hz ↦ ?_⟩).congr fun z _ ↦ rfl
  · refine n77_a_diff_term (e := fun k ↦ 2 * k + 1) (hi.mono (Set.subset_univ _))
      (fun _ _ ↦ by omega) (fun k z ↦ z ^ (2 * k + 1)) (fun k ↦ by fun_prop)
      (fun z hz k _ ↦ le_of_eq (norm_pow _ _)) _ (by fun_prop)
  · refine n77_a_term_bound hz hr1 (e := fun k ↦ 2 * k + 1) (hi.mono (Set.subset_univ _))
      (fun _ _ ↦ by omega) (fun k _ ↦ n77_a_pow_le hz hr1 le_rfl) ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact n77_a_pow_le hz hr1 (by nlinarith)

/-- `θ₄` is holomorphic on the unit disc. -/
lemma n77_a_th4_diffOn : DifferentiableOn ℂ th4 (ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ qPochhammerInf z z) (ball 0 1) :=
    differentiableOn_qPochhammerInf_comp isOpen_ball differentiableOn_id differentiableOn_id
      fun z hz ↦ by simpa using (mem_ball_zero_iff.1 hz)
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ qPochhammerInf (-z) z) (ball 0 1) :=
    differentiableOn_qPochhammerInf_comp isOpen_ball differentiableOn_id.neg differentiableOn_id
      fun z hz ↦ by simpa using (mem_ball_zero_iff.1 hz)
  refine (h1.div h2 fun z hz ↦ qPochhammerInf_neg_self_ne_zero (by simpa using hz)).congr
    fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := by simpa using hz
  rw [th4, ← theta4_nat_eq_tsum_int hz1, theta4_eq_qPochhammerInf_div hz1]
  rfl

/-- **Ramanujan's identity (L1) of v192**: `θ₄(q)𝒪(q) = v₁(−q) − 2P(q)` for `|q| < 1`, where
`v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m` and `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}`.

The text (v192) quotes (L1) from Andrews (the sum of (1.10) and (1.11) of [A]); the proof here
is new: for real `0 < q < 1` it is `E(0) = 0` for the solution `E = X − 1 − L` of
`E(n + 1) + E(n − 1) = (2 + qⁿ)E(n)` on `n ∈ ℤ` (`n77_a_E_eq_zero`, a maximum principle), and the
identity theorem extends it to the disc. This discharges the hypothesis `N75.n75_b1_L1`. -/
theorem n77_a_L1 : n75_b1_L1 := by
  intro q hq
  have hU : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun q ↦ th4 q * oeF q) (ball 0 1) :=
    (n77_a_th4_diffOn.mul n77_a_oeF_diffOn).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (fun q ↦ n75_b1_v1 (-q) - 2 * n75_b1_P q) (ball 0 1) :=
    (n77_a_v1_diffOn.sub (n77_a_P_diffOn.const_mul 2)).analyticOnNhd isOpen_ball
  have h0 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  have hfr : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ),
      (fun q ↦ th4 q * oeF q) z = (fun q ↦ n75_b1_v1 (-q) - 2 * n75_b1_P q) z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    set δ := min ε (1 / 2) / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < ε := by
      have := min_le_left ε (1 / 2); simp only [hδ]; linarith
    have hδ2 : δ ≤ 1 / 4 := by
      have := min_le_right ε (1 / 2); simp only [hδ]; linarith
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hεV ⟨?_, ?_⟩, n77_a_L1_real (by linarith) (by linarith)⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show 1 / 2 + δ - 1 / 2 = δ by ring, abs_of_pos hδ0]
      exact hδ1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := Complex.ofReal_injective h
      linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU h0 hfr (mem_ball_zero_iff.2 hq)

end MockTheta.N77
