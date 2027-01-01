module

public import MockTheta.N73FT104W
public import MockTheta.N69CP78
public import MockTheta.N73FP77iii
public import QSeries.Analytic.SeriesExpansion
import Mathlib.Tactic

/-!
# v98 Theorem 106 whole: the expansions of `F` at the rationals are those of the `q`-series

For the halves `F₁`, `F₃` of `U₁` (`MockTheta.N73FT104W`): at every rational `x₀`, inside every
double cone, `F₁(x₀ + w)` has the asymptotic expansion given by the formal power series in `w`
of `e(11(x₀ + w)/60)·𝒢(−1; q)` at `q = ξe(w)`, `ξ = e(x₀)` (`n73f_S106`; the series of
`𝒢(−qʲ; q)` is `N69.n69_c_ser` of Lemma P78), and `F₃` that of `e(59(x₀ + w)/60)·𝒢(−q; q)`.
Along the vertical ray this is Lemma P78 times a Taylor expansion; the expansions to all orders
inside the cones (Theorem 106 (a)) then have these coefficients (`HasSerExp.of_ray`). Part (c)
follows from `P₁(w) = −e(11w/60)F₁(−w)`, `P₃(w) = −e(−w/60)F₃(−w)`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N60 MockTheta.N64
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- The formal power series in `w` of `e(κ(x₀ + w))·𝒢(−qʲ; q)` at `q = ξe(w)`, `ξ = e(x₀)`. -/
def n73f_S106 (j : ℕ) (κ : ℂ) (x₀ : ℚ) : PowerSeries ℂ :=
  taylorSer (fun w ↦ cexp (2 * π * I * ((x₀ : ℂ) + w) * κ)) *
    N69.n69_c_ser j x₀.den (cexp (2 * π * I * (x₀ : ℂ)))

/-- The vertical ray at `x₀`. -/
abbrev n73f_ray (x₀ : ℝ) : Filter ℂ := map (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0)

lemma n73f_ray_le (x₀ : ℝ) : n73f_ray x₀ ≤ 𝓝 (x₀ : ℂ) := by
  have h : Continuous fun s : ℝ ↦ (x₀ : ℂ) + s * I := by fun_prop
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by simpa using this
  exact h2

lemma n73f_ray_cone (x₀ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0) (𝓝[ntCone K x₀] (x₀ : ℂ)) := by
  refine ((n73f_path x₀).mono_right (nhdsWithin_mono _ ?_))
  intro z hz
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  exact ⟨h1, h2.trans (by rw [zero_mul]; positivity)⟩

/-- Lemma P78 on the ray: `𝓖(−qʲ; q)` at `q = e(x₀ + w)` has the series `n69_c_ser`. -/
lemma n73f_G_ray (x₀ : ℚ) (j : ℕ) :
    HasSerExp (fun z ↦ n64_G (-(cexp (2 * π * I * z) ^ j)) (cexp (2 * π * I * z)))
      (n73f_ray x₀) ((x₀ : ℝ) : ℂ) (N69.n69_c_ser j x₀.den (cexp (2 * π * I * (x₀ : ℂ)))) := by
  intro M
  obtain ⟨C, hC⟩ := (N69.n69_c_lemmaP78 (n73f_xi_prim x₀) x₀.den_pos j).2.2.2.2 M
  refine ⟨C, ?_⟩
  rw [Filter.eventually_map]
  have hhalf : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 / 2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hhalf, self_mem_nhdsWithin] with s hs1 hs
  rw [Set.mem_Ioi] at hs
  have hq : cexp (2 * π * I * (((x₀ : ℝ) : ℂ) + s * I)) =
      cexp (2 * π * I * (x₀ : ℂ)) * cexp (2 * Real.pi * I * (s * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hq, n73f_G_t, eval_trunc, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hs]
  exact hC s hs hs1

lemma n73f_cexp_diff (κ : ℂ) : Differentiable ℂ fun z : ℂ ↦ cexp (2 * π * I * z * κ) := by
  fun_prop

/-- The ray expansion of `e(κz)·𝒢(−qʲ; q)`. -/
lemma n73f_EG_ray (x₀ : ℚ) (j : ℕ) (κ : ℂ) :
    HasSerExp (fun z ↦ cexp (2 * π * I * z * κ) *
      n64_G (-(cexp (2 * π * I * z) ^ j)) (cexp (2 * π * I * z)))
      (n73f_ray x₀) ((x₀ : ℝ) : ℂ) (n73f_S106 j κ x₀) := by
  have h := (hasSerExp_of_differentiable (n73f_cexp_diff κ) (n73f_ray_le x₀)).mul
    (n73f_ray_le x₀) (n73f_G_ray x₀ j)
  rw [n73f_S106]
  simpa only [ofReal_ratCast] using h

/-- The expansions of `U₁` inside the cones (Theorem 106 (a) for `U₁`). -/
lemma n73f_U1_106 :
    (∀ x₀ : ℚ, NTE (n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2)) x₀) ∧
    (∀ i (j : ℕ), n73fC (n73f_kap 1) (n73f_AU 1) i j =
      (2 * π * I) ^ j / j.factorial * n73fDPlus (n73f_kap 1) (n73f_AU 1) i (-(j : ℂ))) ∧
    ∀ i (K : ℝ) (n : ℕ), ∃ M : ℝ, ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ),
      ‖n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) i z -
        ∑ j ∈ Finset.range n, n73fC (n73f_kap 1) (n73f_AU 1) i j * z ^ j‖ ≤ M * ‖z‖ ^ n := by
  obtain ⟨Φ, hd, he, -⟩ := n73f_P71 (n73f_setting_U (k := 1))
  exact n73f_theorem106_a n73f_setting_U hd he n73f_hdec_U

/-- From the ray to the cones. -/
lemma n73f_cone_of_ray {f : ℂ → ℂ} {x₀ : ℝ} {S : PowerSeries ℂ}
    (hp : ∀ K, HasPolyExp f (𝓝[ntCone K x₀] (x₀ : ℂ)) x₀) (hr : HasSerExp f (n73f_ray x₀) x₀ S)
    (K : ℝ) : HasSerExp f (𝓝[ntCone K x₀] (x₀ : ℂ)) x₀ S := by
  rcases lt_or_ge K 0 with hK | hK
  · intro n; exact ⟨0, by rw [ntCone_eq_empty hK, nhdsWithin_empty]; exact eventually_bot⟩
  · exact HasSerExp.of_ray nhdsWithin_le_nhds (hp K) (n73f_ray_cone x₀ hK) hr

/-- **Theorem 106 (b)** for `F₁`, `F₃` at every rational `x₀`. -/
lemma n73f_F_ser (x₀ : ℚ) (K : ℝ) :
    HasSerExp n73f_F1 (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ)) ((x₀ : ℝ) : ℂ) (n73f_S106 0 (11 / 60) x₀) ∧
    HasSerExp n73f_F3 (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ)) ((x₀ : ℝ) : ℂ)
      (n73f_S106 1 (59 / 60) x₀) := by
  have hup : ∀ᶠ z in n73f_ray x₀, 0 < z.im := by
    rw [Filter.eventually_map]
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  refine ⟨n73f_cone_of_ray (fun K ↦ n73f_U1_106.1 x₀ n73f_i1 K) ?_ K,
    n73f_cone_of_ray (fun K ↦ n73f_U1_106.1 x₀ n73f_i3 K) ?_ K⟩
  · refine (n73f_EG_ray x₀ 0 (11 / 60)).congr' ?_
    filter_upwards [hup] with z hz
    rw [pow_zero]; exact (n73f_F_eq.1 z hz).1.symm
  · refine (n73f_EG_ray x₀ 1 (59 / 60)).congr' ?_
    filter_upwards [hup] with z hz
    rw [pow_one]; exact (n73f_F_eq.1 z hz).2.symm

lemma n73f_taylor_comp_neg_mul (a b : ℂ → ℂ) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) :
    taylorSer a * PowerSeries.rescale (-1) (taylorSer b) = taylorSer (fun v ↦ a v * b (-v)) := by
  have hb' : Differentiable ℂ fun w ↦ b (-w) := hb.comp differentiable_neg
  rw [← taylorSer_comp_neg]
  exact (taylorSer_mul (ha.analyticAt 0) (hb'.analyticAt 0)).symm

/-- **Theorem 106 (c)**: at a root of unity `ζ = e(w₀)`, as `w → w₀` inside every cone in the
upper half-plane (`Q = e(w)`), `P₁` has the expansion `−𝒢(−1; q)` and `P₃` the expansion
`−q𝒢(−q; q)`, `q = ζ⁻¹e(v)`, as formal series in `v = −(w − w₀)`. -/
lemma n73f_P_ser (w₀ : ℚ) (K : ℝ) :
    HasSerExp n60f_P1 (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)) ((w₀ : ℝ) : ℂ)
      (-PowerSeries.rescale (-1)
        (N69.n69_c_ser 0 w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    HasSerExp n60f_P3 (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)) ((w₀ : ℝ) : ℂ)
      (-PowerSeries.rescale (-1) (taylorSer (fun v ↦ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ *
        cexp (2 * π * I * v)) * N69.n69_c_ser 1 w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) := by
  set l := 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)
  set x₀ : ℚ := -w₀
  have hl : l ≤ 𝓝 ((w₀ : ℝ) : ℂ) := nhdsWithin_le_nhds
  have hup : ∀ᶠ w in l, 0 < w.im := eventually_nhdsWithin_of_forall fun w hw ↦ hw.2
  obtain ⟨h1, h3⟩ := n73f_F_ser x₀ K
  have hn := n73f_neg_cone w₀ K
  have hc : -(((x₀ : ℚ) : ℝ) : ℂ) = ((w₀ : ℝ) : ℂ) := by simp only [x₀]; push_cast; ring
  have h1n := h1.comp_neg hn
  have h3n := h3.comp_neg hn
  rw [hc] at h1n h3n
  have hξ : cexp (2 * π * I * ((x₀ : ℚ) : ℂ)) = (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; simp only [x₀]; push_cast; ring
  have hd : x₀.den = w₀.den := Rat.den_neg_eq_den w₀
  have hw : ((w₀ : ℝ) : ℂ) = (w₀ : ℂ) := ofReal_ratCast w₀
  constructor
  · have hE := (hasSerExp_of_differentiable ((n73f_cexp_diff (11 / 60)).neg) hl).mul hl h1n
    have h := hE.congr' (g := n60f_P1) (by
      filter_upwards [hup] with w hw; exact (n73f_P1_eq hw).symm)
    convert h using 1
    rw [n73f_S106, map_mul, ← mul_assoc, n73f_taylor_comp_neg_mul _ _ (by fun_prop) (by fun_prop),
      hξ, hd]
    conv_lhs => rw [neg_eq_neg_one_mul]
    congr 1
    rw [show (-1 : PowerSeries ℂ) = taylorSer (fun _ ↦ (-1 : ℂ)) by rw [taylorSer_const]; simp]
    apply taylorSer_congr
    filter_upwards with v
    simp only [Pi.neg_apply, neg_mul, neg_inj, ← Complex.exp_add]
    rw [← Complex.exp_zero]; congr 1; simp only [x₀]; push_cast; ring
  · have hE := (hasSerExp_of_differentiable ((n73f_cexp_diff (-(1 / 60))).neg) hl).mul hl h3n
    have h := hE.congr' (g := n60f_P3) (by
      filter_upwards [hup] with w hw; exact (n73f_P3_eq hw).symm)
    convert h using 1
    conv_rhs => rw [n73f_S106, map_mul, ← mul_assoc,
      n73f_taylor_comp_neg_mul _ _ (by fun_prop) (by fun_prop)]
    rw [hξ, hd]
    conv_lhs => rw [map_mul, ← neg_mul]
    congr 1
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ (fun u ↦ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ *
        cexp (2 * π * I * u)) (-w)) 0 := (by fun_prop : Differentiable ℂ _).analyticAt 0
    rw [← taylorSer_comp_neg, neg_eq_neg_one_mul,
      show (-1 : PowerSeries ℂ) = PowerSeries.C (-1 : ℂ) by simp, ← taylorSer_const_mul _ ha]
    apply taylorSer_congr
    filter_upwards with v
    simp only [Pi.neg_apply, neg_mul, one_mul, neg_inj]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [x₀]; push_cast; ring

/-- **v98 Theorem 106.** For `F = (F₁, F₃)` (the halves of `U = (u₁, u₃)`, `F₁ = q^{11/60}𝒢(−1; q)`,
`F₃ = q^{59/60}𝒢(−q; q)` above the axis, `−Q^{−11/60}P₁(Q)`, `−Q^{1/60}P₃(Q)` below; `n73f_F_eq`):

* (a) at every rational `x₀`, inside every double cone, `F(x₀ + w)` has an expansion to all orders
  in `w`, the same from above and from below (`NTE`);
* (b) its coefficients are those of the formal power series in `w` of
  `(e(11(x₀ + w)/60)·𝒢(−1; q), e(59(x₀ + w)/60)·𝒢(−q; q))` at `q = ξe(w)`, `ξ = e(x₀)`
  (`n73f_S106`, with the series of Lemma P78); at `x₀ = 0` they are
  `C_k(0) = ((2πi)^k/k!)·D⁺(−k)`;
* (c) at every root of unity `ζ = e(w₀)`, as `w → w₀` inside every cone in the upper half-plane
  (`Q = e(w)`), to all orders: `P₁ ∼ −𝒢(−1; q)` and `P₃ ∼ −q𝒢(−q; q)`, `q = ζ⁻¹e(v)`, as formal
  power series in `v = −(w − w₀)`.

Scope: `F` is the half of Lemma P71 for the vector `U₁` of the `K₀`-series, identified with the
`q`-series and cone sums by Lemma P74 (iii), (iv); expansions are `HasSerExp` (truncations of a
formal power series, error `O(|w|ⁿ)`) inside the cones; in (c) the text's variable `s`
(`Q = ζe^{−s}`) is `s = 2πiv`, a linear change of the expansion variable.
[formalises: v98 Theorem 106] -/
theorem n73f_theorem106 :
    (∀ x₀ : ℚ, NTE (n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2)) x₀) ∧
    (∀ (x₀ : ℚ) (K : ℝ), type_of% (n73f_F_ser x₀ K)) ∧
    type_of% n73f_U1_106.2 ∧
    (∀ (w₀ : ℚ) (K : ℝ), type_of% (n73f_P_ser w₀ K)) :=
  ⟨n73f_U1_106.1, n73f_F_ser, n73f_U1_106.2, n73f_P_ser⟩

/-- At `x₀ = 0` the coefficients `C_k` of `Ψ` are those of the series `n73f_S106`. -/
lemma n73f_C_ser (i : Fin (1 + 1) × Fin 1) (j : ℕ) (κ : ℂ)
    (hF : HasSerExp (n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) i)
      (𝓝[ntCone 0 ((0 : ℚ) : ℝ)] (((0 : ℚ) : ℝ) : ℂ)) (((0 : ℚ) : ℝ) : ℂ) (n73f_S106 j κ 0)) :
    PowerSeries.mk (n73fC (n73f_kap 1) (n73f_AU 1) i) = n73f_S106 j κ 0 := by
  have hr := n73f_ray_cone ((0 : ℚ) : ℝ) le_rfl
  refine HasSerExp.unique_ray (f := n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) i) ?_ (hF.mono hr)
  intro n
  obtain ⟨M, hM⟩ := n73f_U1_106.2.2 i 0 n
  refine ⟨M, ?_⟩
  have hM' := hr.eventually (by simpa using hM)
  rw [Filter.eventually_map]
  filter_upwards [hM'] with z hz
  rw [eval_trunc]
  simpa [PowerSeries.coeff_mk] using hz

/-- `D⁻ = ½(L₀ − L₁)`. -/
def n73f_DMinus (i : Fin (1 + 1) × Fin 1) (ρ : ℂ) : ℂ :=
  (n73fL (n73f_kap 1) (n73f_AU 1) i 0 ρ - n73fL (n73f_kap 1) (n73f_AU 1) i 1 ρ) / 2

lemma n73f_L_par (i : Fin (1 + 1) × Fin 1) (k : ℕ) (ρ : ℂ) :
    n73fL (n73f_kap 1) (n73f_AU 1) i k ρ = n73fL (n73f_kap 1) (n73f_AU 1) i (k % 2) ρ := by
  simp only [n73fL, Nat.mod_mod]

/-- **v98 Corollary 5 (a)**, except the rationality: for the two forms of v95, `D^±_j` are entire;
as formal power series in `w`, `Σ_k D_j⁺(−k)(2πiw)^k/k!` is the series of `e(11w/60)·𝒢(−1; e(w))`
resp. `e(59w/60)·𝒢(−e(w); e(w))` (the text's form with `2πiw = −t`); and
`D_j⁻(−k) = (−1)^{k+1}D_j⁺(−k)`.

Scope: `D^± = ½(L₀ ± L₁)` with `L_ε` of Lemma P77 for `U₁` (`n73fDPlus`, `n73f_DMinus`); the
identity is stated in the variable `w` (`t = −2πiw`); not formalised: that the `D_j⁺(−k)` are
rational and computed from the terms `n ≤ k`. -/
theorem n73f_corollary5_a :
    (∀ i, Differentiable ℂ (n73fDPlus (n73f_kap 1) (n73f_AU 1) i) ∧
      Differentiable ℂ (n73f_DMinus i)) ∧
    PowerSeries.mk (fun k ↦ (2 * π * I) ^ k / k.factorial *
        n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i1 (-(k : ℂ))) =
      taylorSer (fun w ↦ cexp (2 * π * I * w * (11 / 60))) * N69.n69_c_ser 0 1 1 ∧
    PowerSeries.mk (fun k ↦ (2 * π * I) ^ k / k.factorial *
        n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i3 (-(k : ℂ))) =
      taylorSer (fun w ↦ cexp (2 * π * I * w * (59 / 60))) * N69.n69_c_ser 1 1 1 ∧
    ∀ i (k : ℕ), n73f_DMinus i (-(k : ℂ)) =
      (-1) ^ (k + 1) * n73fDPlus (n73f_kap 1) (n73f_AU 1) i (-(k : ℂ)) := by
  have hS := n73f_setting_U (k := 1)
  have hP77 := n73f_lemmaP77_ii hS
  have hS0 : ∀ j κ, n73f_S106 j κ 0 =
      taylorSer (fun w ↦ cexp (2 * π * I * w * κ)) * N69.n69_c_ser j 1 1 := by
    intro j κ
    simp only [n73f_S106, Rat.cast_zero, zero_add, mul_zero, Complex.exp_zero, Rat.den_zero]
  refine ⟨fun i ↦ ?_, ?_, ?_, fun i k ↦ ?_⟩
  · have hL : ∀ ε, Differentiable ℂ (n73fL (n73f_kap 1) (n73f_AU 1) i ε) := by
      intro ε
      have h0 := (maassL0_props (n73f_FE hS)).1 i
      have h1 := (maassL1_props (n73f_FE hS)).1 i
      rw [n73f_L0_eq hS] at h0
      rw [n73f_L1_eq hS] at h1
      unfold n73fL
      split_ifs
      · exact (h0.const_mul 4).mul (differentiable_Gammaℝ_inv.pow 2)
      · exact (h1.const_mul 4).mul
          ((differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)).pow 2)
    exact ⟨((hL 0).add (hL 1)).div_const 2, ((hL 0).sub (hL 1)).div_const 2⟩
  · rw [← hS0, ← n73f_C_ser n73f_i1 0 (11 / 60) (n73f_F_ser 0 0).1]
    ext k; simp only [PowerSeries.coeff_mk, (hP77.2.1 n73f_i1 k).2]
  · rw [← hS0, ← n73f_C_ser n73f_i3 1 (59 / 60) (n73f_F_ser 0 0).2]
    ext k; simp only [PowerSeries.coeff_mk, (hP77.2.1 n73f_i3 k).2]
  · have hz := hP77.1 i k
    rw [n73f_L_par] at hz
    simp only [n73f_DMinus, n73fDPlus]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h] at hz
      rw [hz, pow_succ, (Nat.even_iff.2 h).neg_one_pow]; ring
    · rw [h] at hz
      rw [hz, pow_succ, (Nat.odd_iff.2 h).neg_one_pow]; ring

/-- **v98 Corollary 5 (b)**: `N·L_{k+1}(k + 1) = (−1)^{k+1}((2π)^{2k+2}/(2·k!²))·D⁺(−k)`. -/
lemma n73f_corollary5_b (i : Fin (1 + 1) × Fin 1) (k : ℕ) :
    ∑ j, n73f_WC 1 i j * n73fL (n73f_kap 1) (n73f_AU 1) j (k + 1) ((k + 1 : ℕ) : ℂ) =
      (-1) ^ (k + 1) * ((2 * π) ^ (2 * k + 2) / (2 * (k.factorial : ℂ) ^ 2)) *
        n73fDPlus (n73f_kap 1) (n73f_AU 1) i (-(k : ℂ)) := by
  rw [n73f_lemmaP77_iii (n73f_setting_U (k := 1)) i k]
  have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hs : ((-1 : ℂ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  set S := ∑ j, n73f_WC 1 i j * n73fL (n73f_kap 1) (n73f_AU 1) j (k + 1) ((k + 1 : ℕ) : ℂ)
  set c : ℂ := 2 * (k.factorial : ℂ) ^ 2 / (2 * π) ^ (2 * k + 2)
  have hc : (2 * π : ℂ) ^ (2 * k + 2) / (2 * (k.factorial : ℂ) ^ 2) * c = 1 := by
    simp only [c]; field_simp
  calc S = ((-1 : ℂ) ^ (k + 1)) ^ 2 *
        ((2 * π : ℂ) ^ (2 * k + 2) / (2 * (k.factorial : ℂ) ^ 2) * c) * S := by rw [hs, hc]; ring
    _ = _ := by ring

/-- **v98 Corollary 5**, both parts, without the rationality of `D_j⁺(−k)`.

Scope: as in `n73f_corollary5_a` (statement in the variable `w`, `t = −2πiw`; `D^± = ½(L₀ ± L₁)`)
and `n73f_corollary5_b`, where `L_{k+1}(k + 1)` is the continued `L_ε` of Lemma P77, equal to the
absolutely convergent cone sums where those converge (Lemma P77 (ii)); `N = n73f_WC 1`. Not
formalised: that the `D_j⁺(−k)` are rational, and the numerical table.
[formalises: v98 Corollary 5 (a without the rationality and b)] -/
theorem n73f_corollary5 : type_of% n73f_corollary5_a ∧ type_of% n73f_corollary5_b :=
  ⟨n73f_corollary5_a, n73f_corollary5_b⟩

end MockTheta.N73
