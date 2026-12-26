module

public import MockTheta.N77T10Lat
public import MockTheta.N77ZC90
public import MockTheta.N77AL1
import Mathlib.Tactic

/-!
# v224 Corollary 90 without hypotheses: the identity (10) of KKSW

`T(q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(−q; q)_n²` (`n77_t10_T`, Andrews's series, `v₃` of Kalita,
Kundu, Storzer and Wang) satisfies `T(q) = v₁(−q) + 2P(q)` on the unit disc (`n77_t10_eq`; their
identity (10), (19.7.1) of the lost notebook). For real `0 < q = p² < 1` this is
`T(q) = 2 − 2 Re S(0)` (`n77_t10_t_zero`, `MockTheta/N77T10Lat.lean`) together with
`S(0) + S̄(0) = 2(1 − P(q)) − v₁(−q)` (`n77_t10_S_add_conj`, from the values of `τ(0, m)` in
`MockTheta/N77AL1Real.lean`); both sides are holomorphic on the disc (`n77_t10_T_diffOn`), so the
identity theorem extends it. Hence the coefficients satisfy `V₃(n) = (−1)ⁿV₁(n) + 2p(n)`
(`n77_t10_coeffV3`), the last hypothesis of `n77_zz_C90`, and Corollary 90 holds as stated
(`n77_t10_C90`).
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic

noncomputable section

namespace MockTheta.N77

open MockTheta.N75

/-- `T(q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(−q; q)_n²`. -/
def n77_t10_T (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1) / 2) * ((∏ k ∈ Icc 1 n, (1 + q ^ k))⁻¹) ^ 2

/-- `T(p²) = t(0)`. -/
lemma n77_t10_T_real (p : ℝ) : n77_t10_T ((p ^ 2 : ℝ) : ℂ) = (n77_t10_t p 0 : ℂ) := by
  rw [n77_t10_t, Complex.ofReal_tsum, n77_t10_T]
  refine tsum_congr fun n ↦ ?_
  have e : (p : ℂ) ^ (n * (n + 1)) = ((p : ℂ) ^ 2) ^ (n * (n + 1) / 2) := by
    rw [← pow_mul, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)]
  simp only [n77_t10_c, zpow_zero, one_pow, mul_one]
  push_cast
  rw [e]

/-- `S(0) + S̄(0) = 2(1 − P(q)) − v₁(−q)`, `q = p²`. -/
theorem n77_t10_S_add_conj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    n77_t10_S p 0 + (starRingEnd ℂ) (n77_t10_S p 0) =
      2 * (1 - n75_b1_P ((p ^ 2 : ℝ) : ℂ)) - n75_b1_v1 (-((p ^ 2 : ℝ) : ℂ)) := by
  have hs := n77_t10_S_summable hp0 hp1 0
  have hc : Summable fun m ↦ (starRingEnd ℂ) ((-1 : ℂ) ^ m * n77_a_tau p 0 m) :=
    Complex.summable_conj.2 hs
  have hg := hs.add hc
  have i2 : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simp only at h; omega
  have i21 : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simp only at h; omega
  have he := hg.comp_injective i2
  have ho := hg.comp_injective i21
  have hsplit := (tsum_even_add_odd
    (f := fun m ↦ (-1 : ℂ) ^ m * n77_a_tau p 0 m + (starRingEnd ℂ) ((-1 : ℂ) ^ m * n77_a_tau p 0 m))
    he ho).symm
  rw [n77_t10_S, Complex.conj_tsum, ← hs.tsum_add hc, hsplit]
  have ee : ∀ k, (-1 : ℂ) ^ (2 * k) * n77_a_tau p 0 (2 * k) +
      (starRingEnd ℂ) ((-1 : ℂ) ^ (2 * k) * n77_a_tau p 0 (2 * k)) =
      (I ^ k + (-I) ^ k) * (n77_a_eps p k : ℂ) := fun k ↦ by
    rw [pow_mul, neg_one_sq, one_pow, one_mul, n77_a_tau_even hp0, map_mul, n77_a_conj_I_pow,
      Complex.conj_ofReal]
    ring
  have eo : ∀ k, (-1 : ℂ) ^ (2 * k + 1) * n77_a_tau p 0 (2 * k + 1) +
      (starRingEnd ℂ) ((-1 : ℂ) ^ (2 * k + 1) * n77_a_tau p 0 (2 * k + 1)) =
      -(((1 + I) / 2 * I ^ k + (1 - I) / 2 * (-I) ^ k) * (n77_a_r p k : ℂ)) := fun k ↦ by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, map_mul, map_neg, map_one,
      n77_a_tau_odd hp0, map_mul, map_mul, n77_a_conj_I_pow, Complex.conj_ofReal, map_div₀,
      map_add, map_one, Complex.conj_I, map_ofNat]
    ring
  rw [tsum_congr ee, tsum_congr eo, tsum_neg, n77_a_odd_part p,
    n77_a_even_part (((n77_a_tau_summable hp0 hp1 0).comp_injective i2).congr fun k ↦
      n77_a_tau_even hp0 k)]
  ring

/-- **The identity (10) of KKSW for real `q`**: `T(q) = v₁(−q) + 2P(q)` for `0 < q < 1`. -/
theorem n77_t10_eq_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    n77_t10_T (q : ℂ) = n75_b1_v1 (-(q : ℂ)) + 2 * n75_b1_P (q : ℂ) := by
  set p := √q with hp
  have hp0 : 0 < p := Real.sqrt_pos.2 hq0
  have hpq : p ^ 2 = q := Real.sq_sqrt hq0.le
  have hp1 : p < 1 := by nlinarith
  have hT := n77_t10_T_real p
  have hS := n77_t10_S_add_conj hp0 hp1
  rw [hpq] at hT hS
  have hre : (((n77_t10_S p 0).re : ℝ) : ℂ) =
      (n77_t10_S p 0 + (starRingEnd ℂ) (n77_t10_S p 0)) / 2 := by
    rw [Complex.re_eq_add_conj]
  rw [hT, n77_t10_t_zero hp0 hp1]
  push_cast
  rw [hre, hS]
  ring

/-- `T` is holomorphic on the unit disc. -/
lemma n77_t10_T_diffOn : DifferentiableOn ℂ n77_t10_T (ball 0 1) := by
  refine (n77_a_diffOn_series (f := fun n z ↦ (-1) ^ n * z ^ (n * (n + 1) / 2) *
    ((∏ k ∈ Icc 1 n, (1 + z ^ k))⁻¹) ^ 2) (fun n ↦ ?_)
    fun r hr0 hr1 ↦ ⟨Real.exp (1 / (1 - r) ^ 2) ^ 2, fun n z hz ↦ ?_⟩).congr fun z _ ↦ rfl
  · have d1 := n77_a_diff_term (s := Icc 1 n) (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (fun k z ↦ z ^ k) (fun k ↦ by fun_prop)
      (fun z hz k _ ↦ le_of_eq (norm_pow _ _)) (fun z ↦ (-1) ^ n * z ^ (n * (n + 1) / 2))
      (by fun_prop)
    have d2 := n77_a_diff_term (s := Icc 1 n) (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (fun k z ↦ z ^ k) (fun k ↦ by fun_prop)
      (fun z hz k _ ↦ le_of_eq (norm_pow _ _)) (fun _ ↦ (1 : ℂ)) (by fun_prop)
    refine (d1.mul d2).congr fun z _ ↦ ?_
    simp only [Pi.mul_apply]
    ring
  · have b1 := n77_a_term_bound hz hr1 (s := Icc 1 n) (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (a := fun k ↦ z ^ k)
      (fun k _ ↦ n77_a_pow_le hz hr1 le_rfl) (c := (-1) ^ n * z ^ (n * (n + 1) / 2)) (n := n)
      (by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact n77_a_pow_le hz hr1 (V189.le_tri n))
    have b2 := n77_a_term_bound hz hr1 (s := Icc 1 n) (e := fun j ↦ j) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ (mem_Icc.1 hj).1) (a := fun k ↦ z ^ k)
      (fun k _ ↦ n77_a_pow_le hz hr1 le_rfl) (c := 1) (n := 0) (by simp)
    calc ‖(-1) ^ n * z ^ (n * (n + 1) / 2) * ((∏ k ∈ Icc 1 n, (1 + z ^ k))⁻¹) ^ 2‖ =
          ‖(-1) ^ n * z ^ (n * (n + 1) / 2) * (∏ k ∈ Icc 1 n, (1 + z ^ k))⁻¹‖ *
            ‖1 * (∏ k ∈ Icc 1 n, (1 + z ^ k))⁻¹‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ (Real.exp (1 / (1 - r) ^ 2) * r ^ n) * (Real.exp (1 / (1 - r) ^ 2) * r ^ 0) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      _ = Real.exp (1 / (1 - r) ^ 2) ^ 2 * r ^ n := by ring

/-- **The identity (10) of Kalita, Kundu, Storzer and Wang** ((19.7.1) of the lost notebook):
`T(q) = v₁(−q) + 2P(q)` for `|q| < 1`, where `T(q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(−q; q)_n²`,
`v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m` and `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}`.

The proof (new here; the text quotes the identity from KKSW) is a maximum principle for the
lattice family `(−1)ⁿ(T(qⁿ) − 2 + 2 Re S(n))` (`n77_t10_E_eq_zero`) and the identity theorem. -/
theorem n77_t10_eq {q : ℂ} (hq : ‖q‖ < 1) :
    n77_t10_T q = n75_b1_v1 (-q) + 2 * n75_b1_P q := by
  have hU : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have hf : AnalyticOnNhd ℂ n77_t10_T (ball 0 1) := n77_t10_T_diffOn.analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (fun q ↦ n75_b1_v1 (-q) + 2 * n75_b1_P q) (ball 0 1) :=
    (n77_a_v1_diffOn.add (n77_a_P_diffOn.const_mul 2)).analyticOnNhd isOpen_ball
  have h0 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  have hfr : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ),
      n77_t10_T z = (fun q ↦ n75_b1_v1 (-q) + 2 * n75_b1_P q) z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    set δ := min ε (1 / 2) / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < ε := by
      have := min_le_left ε (1 / 2); simp only [hδ]; linarith
    have hδ2 : δ ≤ 1 / 4 := by
      have := min_le_right ε (1 / 2); simp only [hδ]; linarith
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hεV ⟨?_, ?_⟩, n77_t10_eq_real (by linarith) (by linarith)⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show 1 / 2 + δ - 1 / 2 = δ by ring, abs_of_pos hδ0]
      exact hδ1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := Complex.ofReal_injective h
      linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU h0 hfr (mem_ball_zero_iff.2 hq)

/-- **The coefficients of `T`**: `V₃(n) = (−1)ⁿV₁(n) + 2p(n)` for the coefficients `V₃`, `V₁`, `p`
of `T`, `v₁`, `P`. -/
theorem n77_t10_coeffV3 {V1 p V3 : ℕ → ℝ} (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hV3 : n75_b3_coeff V3 n77_t10_T) (n : ℕ) :
    V3 n = (-1) ^ n * V1 n + 2 * p n := by
  set b : ℕ → ℝ := fun k ↦ (-1) ^ k * V1 k + 2 * p k with hbdef
  have hb : n75_b3_coeff b n77_t10_T := by
    intro q hq
    rw [n77_t10_eq hq]
    have h1 := hv (-q) (by rwa [norm_neg])
    convert h1.add ((hp q hq).mul_left 2) using 1
    funext k
    simp only [hbdef]
    push_cast
    rw [neg_pow]
    ring
  have key := powerSeries_coeff_eq_of_punctured (a := fun k ↦ (V3 k : ℂ))
    (b := fun k ↦ (b k : ℂ)) (r := 1 / 4) (by norm_num) (n77_ss_abs_summable hV3)
    (n77_ss_abs_summable hb) (fun z _ hz ↦ by
      have hz1 : ‖z‖ < 1 := by linarith
      rw [(hV3 z hz1).tsum_eq, (hb z hz1).tsum_eq]) n
  have : V3 n = b n := by exact_mod_cast key
  rw [this]

section C90

open Real MockTheta.V210

/-- **Corollary 90** of v224: with `κ = 17√(3V)/432`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) +
O(1/n)]`, and the same for `−2p(n) = 2V₄(n)` and for `−V₃(n)`; the bracket is
`(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)`.

Scope: `p`, `V₁`, `V₃`, `V₄` are the coefficients of `P`, `v₁`, `T = Σ(−1)ⁿq^{n(n+1)/2}/(−q; q)_n²`
and `v₄` (`n75_b3_coeff`); the identity `V₃(n) = (−1)ⁿV₁(n) + 2p(n)` is now proved
(`n77_t10_coeffV3`, from identity (10) of KKSW, `n77_t10_eq`), so no hypothesis is left; the error
terms are explicit as in `n75_b2_C90form`. This supersedes `n77_zz_C90`.
[formalises: v224 Corollary 90] -/
theorem n77_t10_C90 (V1 p V3 V4 : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hV4 : n75_b3_coeff V4 n77_ss_v4)
    (hV3 : n75_b3_coeff V3 n77_t10_T) :
    n75_b2_C90form N55.n55_c ∧ n75_b2_C90form (fun n ↦ -2 * p n) ∧
    n75_b2_C90form (fun n ↦ 2 * V4 n) ∧ n75_b2_C90form (fun n ↦ -V3 n) ∧
    ∀ n : ℕ, 1 ≤ n → |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n :=
  n77_zz_C90 V1 p V3 V4 hp hv hV4 (n77_t10_coeffV3 hp hv hV3)

end C90

end MockTheta.N77
