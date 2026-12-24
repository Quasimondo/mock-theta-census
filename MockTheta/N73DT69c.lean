module

public import MockTheta.N73DT69b
public import MockTheta.N63ALemmaP337
public import QSeries.Analytic.LaplaceAllOrdersData
public import QSeries.Analytic.LocalTaylorBound
public import QSeries.Analytic.AsymptoticPolyUnique
public import QSeries.Analytic.PolyMulTrunc
import Mathlib.Tactic

/-!
# v74 Theorem 69 (b): the complete asymptotic expansion of `W(−e^{−ε})`

The route of the v130 addendum: by Lemma P106 (`n74_c_lemmaP106`, with `N` there `= 2N`) the
integrand of `ρ̂₀` is `e^{f(u)/(2ε)}g(u)·exp(Σ_{j<N} β_{2j+2}ε^{2j+1}Li_{−2j}(−e^u) − r)`,
`r = O(ε^{2N−1})`; the exponential is expanded in `ε` (`n63_g_exp_ampc`) and the all-orders
Laplace method (`n63_a_lemmaP337`) gives `ρ̂₀` up to `O(ε^N)` relative; Theorem 68 and the
bounds of `N73DT69b` give `W`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open scoped Real QTheory ContDiff
open Real (goldenRatio)

noncomputable section

namespace MockTheta.N73

open MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N55 MockTheta.N74
  MockTheta.N63 QSeries.Analytic

/-! ### Smoothness -/

lemma n73d_t69c_f_smooth : ContDiff ℝ ∞ n74_c_f := by
  unfold n74_c_f
  exact (contDiff_const.add Real.contDiff_exp).log fun v ↦ (n74_c_one_add_pos v).ne'

lemma n73d_t69c_Li_smooth (n : ℕ) : ContDiff ℝ ∞ (n74_c_Li n) := by
  have h : n74_c_Li n = fun u ↦ -deriv^[n - 1] n74_c_f u := by
    funext u; rw [n74_c_Li, iteratedDeriv_eq_iterate]
  rw [h]
  exact (n73d_t69c_f_smooth.iterate_deriv (n - 1)).neg

lemma n73d_t69c_Phi_smooth : ContDiff ℝ ∞ n73d_t69_Phi := by
  have hd : ∀ u, HasDerivAt n73d_t69_Phi (n73d_t69_F 1 u) u :=
    fun u ↦ n73d_t69_dF 0 (by norm_num) u
  have hD : deriv n73d_t69_Phi = n73d_t69_F 1 := funext fun u ↦ (hd u).deriv
  refine contDiff_infty_iff_deriv.2 ⟨fun u ↦ (hd u).differentiableAt, ?_⟩
  rw [hD]
  change ContDiff ℝ ∞ (fun u ↦ -n74_c_f u - u)
  exact n73d_t69c_f_smooth.neg.sub contDiff_id

lemma n73d_t69c_g_smooth : ContDiff ℝ ∞ n73d_t69_g := by
  unfold n73d_t69_g
  exact (Real.contDiff_exp.comp (contDiff_id.div_const 2)).div
    (contDiff_const.add Real.contDiff_exp) fun u ↦ (n74_c_one_add_pos u).ne'

lemma n73d_t69c_ampc_smooth (N : ℕ) {c : ℕ → ℝ → ℂ} (hc : ∀ j, ContDiff ℝ ∞ (c j)) (m : ℕ) :
    ContDiff ℝ ∞ (fun s ↦ n63_g_ampc N (fun j ↦ c j s) m) := by
  unfold n63_g_ampc
  refine ContDiff.sum fun p _ ↦ ContDiff.sum fun g _ ↦ ?_
  split_ifs
  · exact (contDiff_prod fun i _ ↦ hc (g i)).div_const _
  · exact contDiff_const

/-! ### The data at the saddle -/

/-- The exponent coefficients `c_j(u) = β_{2j+2}·Li_{−2j}(−e^u)`. -/
def n73d_t69c_c (u : ℝ) (j : ℕ) : ℂ :=
  ((n74_c_beta (2 * j + 2) * n74_c_Li (2 * j + 2) u : ℝ) : ℂ)

lemma n73d_t69c_c_smooth (j : ℕ) : ContDiff ℝ ∞ (fun s ↦ n73d_t69c_c (n73d_t69_u0 + s) j) := by
  unfold n73d_t69c_c
  exact ofRealCLM.contDiff.comp
    (contDiff_const.mul ((n73d_t69c_Li_smooth _).comp (contDiff_const.add contDiff_id)))

/-- The amplitudes `a_m(s) = g(u₀ + s)·ã_m(c(u₀ + s))/2^m` (`t = 2ε`). -/
def n73d_t69c_a (N m : ℕ) (s : ℝ) : ℂ :=
  ((n73d_t69_g (n73d_t69_u0 + s) : ℝ) : ℂ) * n63_g_ampc N (n73d_t69c_c (n73d_t69_u0 + s)) m /
    2 ^ m

lemma n73d_t69c_a_smooth (N m : ℕ) : ContDiff ℝ ∞ (n73d_t69c_a N m) := by
  unfold n73d_t69c_a
  refine ContDiff.div_const (ContDiff.mul ?_ ?_) _
  · exact ofRealCLM.contDiff.comp (n73d_t69c_g_smooth.comp (contDiff_const.add contDiff_id))
  · exact n73d_t69c_ampc_smooth N (c := fun j s ↦ n73d_t69c_c (n73d_t69_u0 + s) j)
      n73d_t69c_c_smooth m

/-- `V(s) = f(u₀ + s)` as a real function. -/
def n73d_t69c_V (s : ℝ) : ℝ := n73d_t69_Phi (n73d_t69_u0 + s)

lemma n73d_t69c_V_smooth : ContDiff ℝ ∞ n73d_t69c_V :=
  n73d_t69c_Phi_smooth.comp (contDiff_const.add contDiff_id)

/-- The Taylor coefficients `A_k = V⁽ᵏ⁾(0)/k!`. -/
def n73d_t69c_Aj (k : ℕ) : ℂ := ((iteratedDeriv k n73d_t69c_V 0 / k.factorial : ℝ) : ℂ)

/-- The Taylor coefficients `B_{m,l} = a_m⁽ˡ⁾(0)/l!`. -/
def n73d_t69c_B (N m l : ℕ) : ℂ :=
  ((l.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv l (n73d_t69c_a N m) 0

lemma n73d_t69c_V_d0 : iteratedDeriv 0 n73d_t69c_V 0 = n73d_t69_Phi n73d_t69_u0 := by
  simp [n73d_t69c_V]

lemma n73d_t69c_V_d1 : iteratedDeriv 1 n73d_t69c_V 0 = 0 := by
  rw [show n73d_t69c_V = fun s ↦ n73d_t69_Phi (n73d_t69_u0 + s) from rfl,
    iteratedDeriv_comp_const_add]
  simp only [add_zero]
  have hD : deriv n73d_t69_Phi n73d_t69_u0 = n73d_t69_F 1 n73d_t69_u0 :=
    (n73d_t69_dF 0 (by norm_num) n73d_t69_u0).deriv
  rw [iteratedDeriv_one, hD]
  exact n73d_t69_F1_u0

lemma n73d_t69c_V_d2 : iteratedDeriv 2 n73d_t69c_V 0 = -n73d_t69_A := by
  have hD : deriv n73d_t69_Phi = n73d_t69_F 1 :=
    funext fun u ↦ (n73d_t69_dF 0 (by norm_num) u).deriv
  rw [show n73d_t69c_V = fun s ↦ n73d_t69_Phi (n73d_t69_u0 + s) from rfl,
    iteratedDeriv_comp_const_add]
  simp only [add_zero]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hD, (n73d_t69_dF 1 (by norm_num) n73d_t69_u0).deriv]
  exact n73d_t69_F2_u0

/-- The Taylor bound for `V` of the all-orders Laplace method. -/
lemma n73d_t69c_V_taylor (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
    ‖((n73d_t69c_V s : ℝ) : ℂ) - ((n73d_t69_Phi n73d_t69_u0 : ℝ) : ℂ) -
        ((-n73d_t69_A : ℝ) : ℂ) / 2 * (s : ℂ) ^ 2 -
        ∑ j ∈ Finset.range (2 * N - 1), n73d_t69c_Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
      C * |s| ^ (2 * N + 2) := by
  obtain ⟨C, hC, h⟩ := contDiff_taylor_local (n := 2 * N + 2)
    (n73d_t69c_V_smooth.of_le
      (show ((2 * N + 2 : ℕ) : ℕ∞ω) ≤ ∞ from
        WithTop.coe_le_coe.2 le_top)) one_pos
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have e : 2 * N + 2 = 3 + (2 * N - 1) := by omega
  have h1 := h s hs
  rw [e, Finset.sum_range_add] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, n73d_t69c_V_d0, n73d_t69c_V_d1,
    n73d_t69c_V_d2, smul_eq_mul] at h1
  rw [← e] at h1
  have hs : ∑ j ∈ Finset.range (2 * N - 1), n73d_t69c_Aj (j + 3) * (s : ℂ) ^ (j + 3) =
      ((∑ j ∈ Finset.range (2 * N - 1), ((((3 + j).factorial : ℝ))⁻¹ * s ^ (3 + j)) *
        iteratedDeriv (3 + j) n73d_t69c_V 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm j 3, n73d_t69c_Aj]
    push_cast
    ring
  rw [hs]
  refine le_of_eq_of_le ?_ h1
  rw [← Complex.norm_real]
  congr 1
  push_cast
  simp only [Nat.factorial]
  push_cast
  ring

lemma n73d_t69c_inf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- Taylor bounds for the amplitudes `a_m`, `m < N`. -/
lemma n73d_t69c_a_taylor (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m < N, ∀ s : ℝ, |s| ≤ 1 →
    ‖n73d_t69c_a N m s - ∑ l ∈ Finset.range (2 * N), n73d_t69c_B N m l * (s : ℂ) ^ l‖ ≤
      C * |s| ^ (2 * N) := by
  have h : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
      ‖n73d_t69c_a N m s - ∑ l ∈ Finset.range (2 * N),
        ((l.factorial : ℝ)⁻¹ * s ^ l) • iteratedDeriv l (n73d_t69c_a N m) 0‖ ≤
        C * |s| ^ (2 * N) := fun m ↦
    contDiff_taylor_local ((n73d_t69c_a_smooth N m).of_le (n73d_t69c_inf _)) one_pos
  choose C hC0 hC using h
  refine ⟨∑ m ∈ Finset.range N, C m, Finset.sum_nonneg fun m _ ↦ hC0 m, fun m hm s hs ↦ ?_⟩
  have e : ∑ l ∈ Finset.range (2 * N), n73d_t69c_B N m l * (s : ℂ) ^ l =
      ∑ l ∈ Finset.range (2 * N),
        ((l.factorial : ℝ)⁻¹ * s ^ l) • iteratedDeriv l (n73d_t69c_a N m) 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.real_smul, n73d_t69c_B]; push_cast; ring
  rw [e]
  refine (hC m s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (fun m _ ↦ hC0 m) (Finset.mem_range.2 hm)

lemma n73d_t69c_reindex (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ (Finset.Icc 2 (2 * N)).filter Even, F n = ∑ j ∈ Finset.range N, F (2 * j + 2) := by
  have hs : (Finset.Icc 2 (2 * N)).filter Even =
      (Finset.range N).image (fun j ↦ 2 * j + 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j + 1, by ring⟩⟩
  rw [hs, Finset.sum_image]
  intro a _ b _ h
  simp only at h
  omega

/-- The local amplitude bound: `‖E − e^{V/t}Σ_{m<N} a_m t^m‖ ≤ C|t|^N|e^{V/t}|`, `t = 2ε`. -/
lemma n73d_t69c_amp_local (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₂ > 0, ∀ ε : ℝ,
    0 < ε → ε ≤ ε₂ → ∀ s : ℝ, |s| ≤ 1 →
      ‖((n73d_t69_h ε (n73d_t69_u0 + s) : ℝ) : ℂ) -
          cexp (((n73d_t69c_V s : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ)) *
            ∑ m ∈ Finset.range N, n73d_t69c_a N m s * ((2 * ε : ℝ) : ℂ) ^ m‖ ≤
        C * ‖((2 * ε : ℝ) : ℂ)‖ ^ N * ‖cexp (((n73d_t69c_V s : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ))‖ := by
  -- the bound `L` for the coefficients `c_j` on `|s| ≤ 1`
  have hL : ∀ j, ∃ L : ℝ, ∀ s : ℝ, |s| ≤ 1 → ‖n73d_t69c_c (n73d_t69_u0 + s) j‖ ≤ L := by
    intro j
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (n73d_t69c_c_smooth j).continuous.continuousOn
    exact ⟨L, fun s hs ↦ hL s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩⟩
  choose L hL using hL
  set L0 := ∑ j ∈ Finset.range N, |L j|
  have hL0 : 0 ≤ L0 := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  obtain ⟨C1, hC1, hexp⟩ := n63_g_exp_ampc N hL0
  set Mi := ∫ v, |iteratedDeriv (2 * N) n74_c_f v|
  have hMi : 0 ≤ Mi := integral_nonneg fun v ↦ abs_nonneg _
  set D := 2 ^ (2 * N - 1) / ((2 * N).factorial : ℝ) * |(bernoulli (2 * N) : ℝ)| * Mi
  have hD : 0 ≤ D := by positivity
  refine ⟨C1 * (1 + D), by positivity, min 1 (1 / (D + 1)), lt_min one_pos (by positivity),
    fun ε hε hε2 s hs ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε2.trans (min_le_left _ _)
  have hεD : ε ≤ 1 / (D + 1) := hε2.trans (min_le_right _ _)
  set u := n73d_t69_u0 + s
  have hN2 : 2 ≤ 2 * N := by omega
  obtain ⟨-, hP⟩ := n74_c_lemmaP106 u hε hN2 (even_two_mul N)
  rw [n73d_t69c_reindex] at hP
  set S := ∑ j ∈ Finset.range N, n74_c_beta (2 * j + 2) * ε ^ (2 * j + 2 - 1) *
    n74_c_Li (2 * j + 2) u
  set lp := Real.log (qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2))
  set r := lp + n74_c_Li2 u / (2 * ε) + S
  have hεp : ε ^ (2 * N - 1) ≤ ε ^ N := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hr : |r| ≤ D * ε ^ N := by
    have e : r = lp - (-(n74_c_Li2 u) / (2 * ε) - S) := by simp only [r]; ring
    rw [e]
    refine hP.trans ?_
    rw [mul_pow, show D * ε ^ N = 2 ^ (2 * N - 1) / ((2 * N).factorial : ℝ) *
      |(bernoulli (2 * N) : ℝ)| * Mi * ε ^ N by rfl]
    have : 0 ≤ 2 ^ (2 * N - 1) / ((2 * N).factorial : ℝ) * |(bernoulli (2 * N) : ℝ)| * Mi := hD
    calc 2 ^ (2 * N - 1) * ε ^ (2 * N - 1) / ((2 * N).factorial : ℝ) *
          |(bernoulli (2 * N) : ℝ)| * Mi =
          2 ^ (2 * N - 1) / ((2 * N).factorial : ℝ) * |(bernoulli (2 * N) : ℝ)| * Mi *
            ε ^ (2 * N - 1) := by ring
      _ ≤ _ := by gcongr
  have hr1 : |r| ≤ 1 := by
    refine hr.trans ?_
    have : ε ^ N ≤ ε := by
      calc ε ^ N ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hN
        _ = ε := pow_one ε
    have : D * ε ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hεD; nlinarith
    nlinarith
  -- the integrand
  have hp := n73d_t69_pr_pos hε u
  have hh : n73d_t69_h ε u = rexp (n73d_t69_Phi u / (2 * ε)) * n73d_t69_g u * rexp (S - r) := by
    have e1 : n73d_t69_pr ε u = rexp (-(n74_c_Li2 u / (2 * ε) + S - r)) := by
      rw [show -(n74_c_Li2 u / (2 * ε) + S - r) = lp by simp only [r]; ring]
      exact (Real.exp_log hp).symm
    rw [n73d_t69_h, e1, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    have key : rexp (-(u ^ 2 / (4 * ε))) * rexp (n74_c_Li2 u / (2 * ε) + S - r) =
        rexp (n73d_t69_Phi u / (2 * ε)) * rexp (S - r) := by
      rw [← Real.exp_add, ← Real.exp_add, n73d_t69_Phi]; congr 1; field_simp; ring
    linear_combination (n73d_t69_g u) * key
  have hser : n63_g_ser N (n73d_t69c_c u) (ε : ℂ) = ((S : ℝ) : ℂ) := by
    simp only [n63_g_ser, n73d_t69c_c, S]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcL : ∀ j < N, ‖n73d_t69c_c u j‖ ≤ L0 := fun j hj ↦
    (hL j s hs).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (L j)) (Finset.mem_range.2 hj)))
  have hb := hexp (n73d_t69c_c u) hcL (ε : ℂ) ((-r : ℝ) : ℂ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hε1)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hr1)
  rw [hser, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le, Real.norm_eq_abs,
    abs_neg] at hb
  -- assembling
  have hsum : ∑ m ∈ Finset.range N, n73d_t69c_a N m s * ((2 * ε : ℝ) : ℂ) ^ m =
      ((n73d_t69_g u : ℝ) : ℂ) *
        ∑ m ∈ Finset.range N, n63_g_ampc N (n73d_t69c_c u) m * (ε : ℂ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [n73d_t69c_a, u]
    push_cast
    rw [mul_pow]
    field_simp
  have hE : ((n73d_t69_h ε u : ℝ) : ℂ) =
      cexp (((n73d_t69c_V s : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ)) * ((n73d_t69_g u : ℝ) : ℂ) *
        cexp (((S : ℝ) : ℂ) + ((-r : ℝ) : ℂ)) := by
    rw [hh, n73d_t69_cexp, ← Complex.ofReal_add, ← ofReal_exp]
    simp only [n73d_t69c_V, u]
    push_cast
    ring_nf
  rw [hE, hsum]
  have hg := n73d_t69_g_le u
  have hg0 := n73d_t69_g_pos u
  set X := cexp (((n73d_t69c_V s : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ))
  rw [show X * ((n73d_t69_g u : ℝ) : ℂ) * cexp (((S : ℝ) : ℂ) + ((-r : ℝ) : ℂ)) -
      X * (((n73d_t69_g u : ℝ) : ℂ) *
        ∑ m ∈ Finset.range N, n63_g_ampc N (n73d_t69c_c u) m * (ε : ℂ) ^ m) =
      X * ((n73d_t69_g u : ℝ) : ℂ) * (cexp (((S : ℝ) : ℂ) + ((-r : ℝ) : ℂ)) -
        ∑ m ∈ Finset.range N, n63_g_ampc N (n73d_t69c_c u) m * (ε : ℂ) ^ m) by ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0.le,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε)]
  have hεN : ε ^ N ≤ (2 * ε) ^ N := pow_le_pow_left₀ hε.le (by linarith) N
  have hX := norm_nonneg X
  have h2 : C1 * (ε ^ N + |r|) ≤ C1 * (1 + D) * (2 * ε) ^ N := by
    have : ε ^ N + |r| ≤ (1 + D) * ε ^ N := by linarith
    calc C1 * (ε ^ N + |r|) ≤ C1 * ((1 + D) * ε ^ N) := by gcongr
      _ ≤ C1 * ((1 + D) * (2 * ε) ^ N) := by gcongr
      _ = _ := by ring
  calc ‖X‖ * n73d_t69_g u * ‖_‖ ≤ ‖X‖ * 1 * (C1 * (ε ^ N + |r|)) := by gcongr
    _ ≤ ‖X‖ * 1 * (C1 * (1 + D) * (2 * ε) ^ N) := by gcongr
    _ = _ := by ring

/-- `M_r(ε) = (4πε/A)^{1/2}e^{f(u₀)/(2ε)}`. -/
def n73d_t69c_Mr (ε : ℝ) : ℝ :=
  √(4 * π * ε / n73d_t69_A) * rexp (n73d_t69_Phi n73d_t69_u0 / (2 * ε))

/-- The coefficients `c_k` of the Laplace expansion of `∫h` (`t = 2ε`). -/
def n73d_t69c_lc (N k : ℕ) : ℂ :=
  lao_coeff N ((-n73d_t69_A : ℝ) : ℂ) n73d_t69c_Aj (n73d_t69c_B N) k

lemma n73d_t69c_lc0 (N : ℕ) (hN : 1 ≤ N) :
    n73d_t69c_lc N 0 = ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) := by
  rw [n73d_t69c_lc, lao_coeff_zero hN, n73d_t69c_B]
  simp [n73d_t69c_a, n63_g_ampc_zero hN]

/-- **The all-orders Laplace expansion of `∫h`**. -/
lemma n73d_t69c_laplace (N : ℕ) (hN : 1 ≤ N) : ∃ ε₃ > 0, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₃ →
    ‖(((∫ u : ℝ, n73d_t69_h ε u) : ℝ) : ℂ) - ((n73d_t69c_Mr ε : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N, n73d_t69c_lc N k * ((2 * ε : ℝ) : ℂ) ^ k‖ ≤
      K * (2 * ε) ^ N * n73d_t69c_Mr ε := by
  obtain ⟨CV, hCV, hV⟩ := n73d_t69c_V_taylor N hN
  obtain ⟨Ca, hCa, ha⟩ := n73d_t69c_a_taylor N
  obtain ⟨Cl, hCl, ε₂, hε₂, hl⟩ := n73d_t69c_amp_local N hN
  set SA := ∑ j ∈ Finset.range (2 * N - 1), ‖n73d_t69c_Aj (j + 3)‖
  set SB := ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ‖n73d_t69c_B N m l‖
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C := 3 + CV + Ca + Cl + SA + SB
  have hC : 0 ≤ C := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := n63_a_lemmaP337 hN (c := 1 / 2) (r := 1) (C := C) (A := 2)
    (by norm_num) one_pos hC two_pos
  refine ⟨min (min 1 ε₂) (T₀ / 2), by positivity, K, fun ε hε hεm ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεl : ε ≤ ε₂ := hεm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεT : 2 * ε ≤ T₀ := by linarith [hεm.trans (min_le_right _ _)]
  have hpi := Real.pi_pos
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have hA2 : n73d_t69_A ≤ 2 := by
    have := n73d_t69_gold_pos
    have : goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
    unfold n73d_t69_A; nlinarith
  have ht : ((2 * ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * ε).ne'
  have htn : ‖((2 * ε : ℝ) : ℂ)‖ = 2 * ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp3 : rexp (ε / 2) ≤ 3 := by
    calc rexp (ε / 2) ≤ rexp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hC3 : 3 ≤ C := by simp only [C]; linarith
  obtain ⟨hfi, hb, -, -⟩ := hK ((2 * ε : ℝ) : ℂ) ht (by rw [htn]; exact hεT)
    ((n73d_t69_Phi n73d_t69_u0 : ℝ) : ℂ) ((-n73d_t69_A : ℝ) : ℂ) n73d_t69c_Aj (n73d_t69c_B N)
    (n73d_t69c_a N) (fun s ↦ ((n73d_t69c_V s : ℝ) : ℂ))
    (fun s ↦ ((n73d_t69_h ε (n73d_t69_u0 + s) : ℝ) : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hA]; exact hA2)
    (fun j hj ↦ (Finset.single_le_sum (fun j _ ↦ norm_nonneg (n73d_t69c_Aj (j + 3)))
      (Finset.mem_range.2 hj)).trans (by simp only [C]; linarith))
    (fun m hm l hl ↦ ((Finset.single_le_sum (fun l _ ↦ norm_nonneg (n73d_t69c_B N m l))
      (Finset.mem_range.2 hl)).trans (Finset.single_le_sum (f := fun m ↦
        ∑ l ∈ Finset.range (2 * N), ‖n73d_t69c_B N m l‖)
        (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 hm))).trans
      (by simp only [C]; linarith))
    (Complex.continuous_ofReal.comp ((n73d_t69_h_cont hε).comp
      (by fun_prop))).aestronglyMeasurable
    (fun s hs ↦ (hV s hs).trans (by gcongr; simp only [C]; linarith))
    (fun m hm s hs ↦ (ha m hm s hs).trans (by gcongr; simp only [C]; linarith))
    (by
      intro s
      rw [htn, ← Complex.ofReal_sub, ← Complex.ofReal_div, div_self (by positivity : 2 * ε ≠ 0),
        Complex.ofReal_one, mul_one, ofReal_re]
      have h := n73d_t69_concave s
      have : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
      simp only [n73d_t69c_V]
      linarith)
    (by
      intro s
      obtain ⟨θ, hθ0, hθ1, he⟩ := n73d_t69_h_eq hε (n73d_t69_u0 + s)
      rw [Complex.norm_real, Real.norm_of_nonneg (n73d_t69_h_nonneg hε _), n73d_t69_cexp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, he]
      simp only [n73d_t69c_V]
      have hg := n73d_t69_g_le (n73d_t69_u0 + s)
      have hg' := n73d_t69_g_pos (n73d_t69_u0 + s)
      have : rexp θ ≤ 3 := (Real.exp_le_exp.2 hθ1).trans hexp3
      have h1 : 1 ≤ rexp (C * |s|) := Real.one_le_exp (by positivity)
      have hE := Real.exp_pos (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε))
      have h2 : n73d_t69_g (n73d_t69_u0 + s) * rexp θ ≤ C * rexp (C * |s|) := by nlinarith
      calc rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) * n73d_t69_g (n73d_t69_u0 + s) *
            rexp θ = rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) *
              (n73d_t69_g (n73d_t69_u0 + s) * rexp θ) := by ring
        _ ≤ rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) * (C * rexp (C * |s|)) :=
          mul_le_mul_of_nonneg_left h2 hE.le
        _ = _ := by ring)
    (fun s hs ↦ (hl ε hε hεl s hs).trans (by gcongr; simp only [C]; linarith))
  have hM : (2 * π * ((2 * ε : ℝ) : ℂ) / -((-n73d_t69_A : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      cexp (((n73d_t69_Phi n73d_t69_u0 : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ)) =
      ((n73d_t69c_Mr ε : ℝ) : ℂ) := by
    rw [n73d_t69_cexp, n73d_t69c_Mr, Real.sqrt_eq_rpow,
      show 2 * π * ((2 * ε : ℝ) : ℂ) / -((-n73d_t69_A : ℝ) : ℂ) =
        ((4 * π * ε / n73d_t69_A : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; ring
  have hI : ∫ s : ℝ, ((n73d_t69_h ε (n73d_t69_u0 + s) : ℝ) : ℂ) =
      ((∫ u : ℝ, n73d_t69_h ε u : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_add_left_eq_self (fun u ↦ n73d_t69_h ε u)]
  have hMp : 0 < n73d_t69c_Mr ε := by unfold n73d_t69c_Mr; positivity
  rw [hM, hI, htn, Complex.norm_real, Real.norm_of_nonneg hMp.le] at hb
  simpa [n73d_t69c_lc] using hb

/-! ### The exponentially small terms -/

lemma n73d_t69c_exp_neg_inv {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    rexp (-(1 / ε)) ≤ n.factorial * ε ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := 1 / ε) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : (1 / ε) ^ n / n.factorial * (n.factorial * ε ^ n) = 1 := by
    have h1 : (1 / ε) ^ n * ε ^ n = 1 := by rw [← mul_pow, one_div_mul_cancel hε.ne', one_pow]
    rw [div_mul_eq_mul_div, mul_left_comm, h1, mul_one, div_self hf.ne']
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ n.factorial * ε ^ n)
  linarith

lemma n73d_t69c_w_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : n73d_t69_w ε ≤ n.factorial * ε ^ n := by
  refine le_trans (Real.exp_le_exp.2 ?_) (n73d_t69c_exp_neg_inv hε n)
  have : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right this hε.le

/-- `‖(2/κ₊)X(Q)‖ ≤ 2π·B·(n+1)!·εⁿ` on the radius. -/
lemma n73d_t69c_T1 : ∃ BX : ℝ, 0 ≤ BX ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ,
    ‖2 / n27_kapP (n73d_t69_x ε) * n18_X (n27_Q (n73d_t69_x ε))‖ ≤
      2 * π * BX * (n + 1).factorial * ε ^ n := by
  obtain ⟨BX, hBX, hX⟩ := n73d_t69_X_le
  refine ⟨BX, hBX, fun ε hε hε1 n ↦ ?_⟩
  have hpi := Real.pi_gt_three
  have hw := n73d_t69_w_pos (ε := ε)
  have hQ0 : n27_Q (n73d_t69_x ε) ≠ 0 := Complex.exp_ne_zero _
  have hQn : ‖n27_Q (n73d_t69_x ε)‖ = n73d_t69_w ε ^ 2 := by
    rw [n73d_t69_Qw hε, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw4 := n73d_t69_w_le4 hε hε1
  have hXb := hX _ hQ0 (by rw [hQn]; nlinarith)
  rw [hQn] at hXb
  have hk := n73d_t69_kap hε hε1
  have hw2e : n73d_t69_w ε ^ 2 = rexp (-(2 * (π ^ 2 / ε))) := by
    rw [n73d_t69_w, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : rexp (5 / 12 * (π ^ 2 / ε)) * n73d_t69_w ε ^ 2 ≤
      (n + 1).factorial * ε ^ (n + 1) := by
    rw [hw2e, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) (n73d_t69c_exp_neg_inv hε (n + 1))
    have : 1 ≤ π ^ 2 := by nlinarith
    rw [show 5 / 12 * (π ^ 2 / ε) + -(2 * (π ^ 2 / ε)) = -(19 / 12 * π ^ 2 / ε) by ring,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith) hε.le
  rw [norm_mul]
  calc ‖2 / n27_kapP (n73d_t69_x ε)‖ * ‖n18_X (n27_Q (n73d_t69_x ε))‖
      ≤ 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) * (BX * n73d_t69_w ε ^ 2) := by gcongr
    _ = 2 * (π / ε) * BX * (rexp (5 / 12 * (π ^ 2 / ε)) * n73d_t69_w ε ^ 2) := by ring
    _ ≤ 2 * (π / ε) * BX * ((n + 1).factorial * ε ^ (n + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-- `‖W(−e^{−ε}) − 𝒞ρ̂₀‖ ≤ ‖(2/κ₊)X(Q)‖ + 36w·𝒞ρ̂₀`. -/
lemma n73d_t69c_Wrho {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((n73d_t69_Cr ε * n73d_t69_rho ε : ℝ) : ℂ)‖ ≤
      ‖2 / n27_kapP (n73d_t69_x ε) * n18_X (n27_Q (n73d_t69_x ε))‖ +
        36 * n73d_t69_w ε * (n73d_t69_Cr ε * n73d_t69_rho ε) := by
  obtain ⟨h68, hC⟩ := n73d_theorem68 (n73d_t69_im hε)
  rw [hC, n73d_t69_Cc hε, n73d_t69_P hε] at h68
  rw [h68]
  have hB := n73d_t69_B hε hε1
  have hCr := n73d_t69_Cr_pos hε
  rw [Complex.ofReal_mul, add_sub_assoc, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCr.le]
  calc _ ≤ n73d_t69_Cr ε * (36 * n73d_t69_w ε * n73d_t69_rho ε) := by gcongr
    _ = _ := by ring

/-! ### The expansion to a fixed order -/

/-- `p_i = (−5/24)ⁱ/i!`, the Taylor coefficients of `e^{−5ε/24}`. -/
def n73d_t69c_p (i : ℕ) : ℂ := (-5 / 24 : ℂ) ^ i / i.factorial

/-- `q_j = c_j·2ʲ/g(u₀)`, the normalised Laplace coefficients. -/
def n73d_t69c_q (N j : ℕ) : ℂ :=
  n73d_t69c_lc N j * 2 ^ j / ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ)

/-- **The expansion to order `N`**: `W(−e^{−ε}) = C₀e^{π²/(20ε)}(Σ_{k<N} b_kεᵏ + O(εᴺ))`. -/
lemma n73d_t69c_expN (N : ℕ) (hN : 1 ≤ N) : ∃ C ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            polyMulCoeff N n73d_t69c_p (n73d_t69c_q N) k * (ε : ℂ) ^ k‖ ≤
        C * ε ^ N * (n73d_t69_C0 * rexp (π ^ 2 / (20 * ε))) := by
  have hg0 := n73d_t69_g_pos n73d_t69_u0
  have hg0c : ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  obtain ⟨ε₁, hε₁, K1, hK1⟩ := n73d_t69_laplace
  obtain ⟨ε₃, hε₃, K3, hK3⟩ := n73d_t69c_laplace N hN
  obtain ⟨BX, hBX, hT1⟩ := n73d_t69c_T1
  have hC0 := n73d_t69_C0_pos
  set SP := ∑ i ∈ Finset.range N, ‖n73d_t69c_p i‖
  set SQ := ∑ j ∈ Finset.range N, ‖n73d_t69c_q N j‖
  have hSP : 0 ≤ SP := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSQ : 0 ≤ SQ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨2 * π * BX * (N + 1).factorial / n73d_t69_C0 + 36 * N.factorial * (1 + |K1|) +
    4 * |K3| * 2 ^ N + 2 * SQ + SP * SQ, min 1 (min ε₁ ε₃),
    lt_min one_pos (lt_min hε₁ hε₃), fun ε hε hεm ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεm.trans (min_le_left _ _)
  have hεK1 : ε ≤ ε₁ := hεm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεK3 : ε ≤ ε₃ := hεm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpi := Real.pi_pos
  set E := rexp (π ^ 2 / (20 * ε))
  set Mf := n73d_t69_C0 * E
  set Cr := n73d_t69_Cr ε
  set ρ := n73d_t69_rho ε
  set Mr := n73d_t69c_Mr ε
  set g0 := n73d_t69_g n73d_t69_u0 with hg0def
  set e5 := rexp (-(5 / 24 * ε))
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hCr := n73d_t69_Cr_pos hε
  have hρ := n73d_t69_rho_pos hε
  have hMr : 0 < Mr := by
    have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
    simp only [Mr, n73d_t69c_Mr]; positivity
  have hMf : 0 < Mf := by positivity
  have hMM : n73d_t69_M ε = Mr * g0 := by simp only [Mr, g0, n73d_t69_M, n73d_t69c_Mr]
  have hCM : Cr / (2 * π) * Mr = Mf * e5 / g0 := by
    have h := n73d_t69_CM hε
    rw [hMM] at h
    rw [eq_div_iff hg0.ne']
    calc Cr / (2 * π) * Mr * g0 = Cr * (Mr * g0) / (2 * π) := by ring
      _ = Mf * e5 := h
  have he5 : e5 ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he5p : 0 < e5 := Real.exp_pos _
  have hg04 : 1 / g0 ≤ 4 := by
    rw [div_le_iff₀ hg0]; linarith [n73d_t69_g_u0_ge]
  -- the first-order bound `𝒞ρ̂₀ ≤ (1 + |K₁|)·Mf`
  have hCρ : Cr * ρ ≤ (1 + |K1|) * Mf := by
    have hL := hK1 ε hε hεK1
    have hρe : ρ = (∫ u : ℝ, n73d_t69_h ε u) / (2 * π) := by
      simp only [ρ, n73d_t69_rho]; ring
    have h1 : ρ ≤ (1 + |K1|) * (n73d_t69_M ε / (2 * π)) := by
      rw [hρe, div_le_iff₀ (by positivity)]
      have := (abs_le.1 hL).2
      have := n73d_t69_M_pos hε
      have : K1 * ε * n73d_t69_M ε ≤ |K1| * n73d_t69_M ε := by
        have hM := n73d_t69_M_pos hε
        calc K1 * ε * n73d_t69_M ε ≤ |K1| * ε * n73d_t69_M ε :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K1) hε.le)
                hM.le
          _ ≤ |K1| * 1 * n73d_t69_M ε := by gcongr
          _ = _ := by ring
      have h3 : (1 + |K1|) * (n73d_t69_M ε / (2 * π)) * (2 * π) = (1 + |K1|) * n73d_t69_M ε := by
        field_simp
      rw [h3]
      linarith
    have h2 : Cr * (n73d_t69_M ε / (2 * π)) = Mf * e5 := by
      rw [mul_div_assoc', n73d_t69_CM hε]
    calc Cr * ρ ≤ Cr * ((1 + |K1|) * (n73d_t69_M ε / (2 * π))) := by gcongr
      _ = (1 + |K1|) * (Mf * e5) := by rw [← h2]; ring
      _ ≤ (1 + |K1|) * Mf :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hMf.le he5) (by positivity)
  -- the three pieces
  set Pp := ∑ i ∈ Finset.range N, n73d_t69c_p i * (ε : ℂ) ^ i
  set Qp := ∑ j ∈ Finset.range N, n73d_t69c_q N j * (ε : ℂ) ^ j
  set Lp := ∑ k ∈ Finset.range N, n73d_t69c_lc N k * ((2 * ε : ℝ) : ℂ) ^ k
  set Bp := ∑ k ∈ Finset.range N, polyMulCoeff N n73d_t69c_p (n73d_t69c_q N) k * (ε : ℂ) ^ k
  have hLQ : Lp = (g0 : ℂ) * Qp := by
    simp only [Lp, Qp, Finset.mul_sum, n73d_t69c_q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hg0def]
    push_cast
    field_simp
    ring
  have hρc : ((Cr * ρ : ℝ) : ℂ) =
      ((Cr / (2 * π) : ℝ) : ℂ) * ((∫ u : ℝ, n73d_t69_h ε u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; simp only [ρ, n73d_t69_rho]; ring
  have hmain : ((Cr / (2 * π) : ℝ) : ℂ) * ((Mr : ℝ) : ℂ) * Lp = ((Mf : ℝ) : ℂ) * (e5 : ℂ) * Qp := by
    rw [hLQ, ← Complex.ofReal_mul, hCM]
    push_cast
    field_simp
  have e : n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((Mf : ℝ) : ℂ) * Bp =
      (n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((Cr * ρ : ℝ) : ℂ)) +
      ((Cr / (2 * π) : ℝ) : ℂ) * (((∫ u : ℝ, n73d_t69_h ε u : ℝ) : ℂ) - ((Mr : ℝ) : ℂ) * Lp) +
      ((Mf : ℝ) : ℂ) * (((e5 : ℂ) - Pp) * Qp + (Pp * Qp - Bp)) := by
    rw [hρc]
    linear_combination hmain
  rw [e]
  -- bounds
  have hW := n73d_t69c_Wrho hε hε1
  have hT := hT1 ε hε hε1 N
  have hw := n73d_t69c_w_le hε N
  have hεN : 0 ≤ ε ^ N := by positivity
  have hb1 : ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((Cr * ρ : ℝ) : ℂ)‖ ≤
      (2 * π * BX * (N + 1).factorial / n73d_t69_C0 + 36 * N.factorial * (1 + |K1|)) *
        ε ^ N * Mf := by
    refine hW.trans ?_
    have h1 : 2 * π * BX * (N + 1).factorial * ε ^ N ≤
        2 * π * BX * (N + 1).factorial / n73d_t69_C0 * ε ^ N * Mf := by
      have e2 : 2 * π * BX * (N + 1).factorial / n73d_t69_C0 * ε ^ N * Mf =
          2 * π * BX * (N + 1).factorial * ε ^ N * E := by
        simp only [Mf]; field_simp
      rw [e2]
      exact le_mul_of_one_le_right (by positivity) hE1
    have h2 : 36 * n73d_t69_w ε * (Cr * ρ) ≤ 36 * N.factorial * (1 + |K1|) * ε ^ N * Mf := by
      have := n73d_t69_w_pos (ε := ε)
      calc 36 * n73d_t69_w ε * (Cr * ρ) ≤ 36 * (N.factorial * ε ^ N) * ((1 + |K1|) * Mf) := by
            gcongr
        _ = _ := by ring
    linarith
  have hb2 : ‖((Cr / (2 * π) : ℝ) : ℂ) * (((∫ u : ℝ, n73d_t69_h ε u : ℝ) : ℂ) -
      ((Mr : ℝ) : ℂ) * Lp)‖ ≤ 4 * |K3| * 2 ^ N * ε ^ N * Mf := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h := hK3 ε hε hεK3
    calc Cr / (2 * π) * ‖_‖ ≤ Cr / (2 * π) * (K3 * (2 * ε) ^ N * Mr) := by gcongr
      _ = K3 * (2 * ε) ^ N * (Cr / (2 * π) * Mr) := by ring
      _ = K3 * 2 ^ N * ε ^ N * e5 * (Mf * (1 / g0)) := by rw [hCM, mul_pow]; ring
      _ ≤ |K3| * 2 ^ N * ε ^ N * 1 * (Mf * 4) := by
        gcongr
        · exact le_abs_self K3
      _ = _ := by ring
  have hPp : ‖(e5 : ℂ) - Pp‖ ≤ 2 * ε ^ N := by
    have hx : ‖((-(5 / 24 * ε) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; linarith
    have h := Complex.exp_bound hx (by omega : 0 < N)
    have eP : ∑ m ∈ Finset.range N, ((-(5 / 24 * ε) : ℝ) : ℂ) ^ m / m.factorial = Pp := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [n73d_t69c_p]; push_cast
      rw [show -(5 / 24 * (ε : ℂ)) = (-5 / 24) * ε by ring, mul_pow]; ring
    rw [eP, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)] at h
    refine h.trans ?_
    have hf : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc : ((N.succ : ℕ) : ℝ) * (N.factorial * N : ℝ)⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ (by positivity)]; push_cast; nlinarith
    have hp : (5 / 24 * ε) ^ N ≤ ε ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    calc (5 / 24 * ε) ^ N * ((N.succ : ℕ) * (N.factorial * N : ℝ)⁻¹) ≤ ε ^ N * 2 := by
          gcongr
      _ = _ := by ring
  have hQ : ‖Qp‖ ≤ SQ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hε.le hε1)
  have hPQ := poly_mul_trunc_norm_le N n73d_t69c_p (n73d_t69c_q N) (x := (ε : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hε1)
  rw [Complex.norm_real, Real.norm_of_nonneg hε.le] at hPQ
  have hb3 : ‖((Mf : ℝ) : ℂ) * (((e5 : ℂ) - Pp) * Qp + (Pp * Qp - Bp))‖ ≤
      (2 * SQ + SP * SQ) * ε ^ N * Mf := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hMf.le]
    have : ‖((e5 : ℂ) - Pp) * Qp + (Pp * Qp - Bp)‖ ≤ 2 * ε ^ N * SQ + SP * SQ * ε ^ N := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hPQ)
      rw [norm_mul]; gcongr
    calc Mf * ‖_‖ ≤ Mf * (2 * ε ^ N * SQ + SP * SQ * ε ^ N) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := norm_add₃_le
    _ ≤ (2 * π * BX * (N + 1).factorial / n73d_t69_C0 + 36 * N.factorial * (1 + |K1|)) *
          ε ^ N * Mf + 4 * |K3| * 2 ^ N * ε ^ N * Mf + (2 * SQ + SP * SQ) * ε ^ N * Mf := by
        gcongr
    _ = _ := by ring

/-! ### Theorem 69 (b) -/

lemma n73d_t69c_div {W S : ℂ} {M C x : ℝ} (hM : 0 < M) (h : ‖W - (M : ℂ) * S‖ ≤ C * x * M) :
    ‖W / (M : ℂ) - S‖ ≤ C * x := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show W / (M : ℂ) - S = (W - (M : ℂ) * S) / (M : ℂ) by field_simp, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ hM]
  exact h

/-- `ρ̂₀` normalised: `∫h/(M_r(ε)g(u₀)) = Σ_{j<N} q_{N,j}εʲ + O(εᴺ)`. -/
lemma n73d_t69c_rhoexp (N : ℕ) (hN : 1 ≤ N) : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
    ‖(((∫ u : ℝ, n73d_t69_h x u) : ℝ) : ℂ) /
        ((n73d_t69c_Mr x * n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) -
      ∑ k ∈ Finset.range N, n73d_t69c_q N k * (1 * (x : ℂ)) ^ k‖ ≤ C * x ^ N := by
  obtain ⟨ε₃, hε₃, K3, hK3⟩ := n73d_t69c_laplace N hN
  have hg0 := n73d_t69_g_pos n73d_t69_u0
  have hg0c : ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  refine ⟨K3 * 2 ^ N / n73d_t69_g n73d_t69_u0, ε₃, hε₃, fun x hx hx3 ↦ ?_⟩
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have hMr : 0 < n73d_t69c_Mr x := by
    have := Real.pi_pos
    unfold n73d_t69c_Mr; positivity
  refine n73d_t69c_div (by positivity) ?_
  have e : ((n73d_t69c_Mr x * n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) *
      ∑ k ∈ Finset.range N, n73d_t69c_q N k * (1 * (x : ℂ)) ^ k =
      ((n73d_t69c_Mr x : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N, n73d_t69c_lc N k * ((2 * x : ℝ) : ℂ) ^ k := by
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [n73d_t69c_q]
    push_cast
    field_simp
    ring
  rw [e]
  refine (hK3 x hx hx3).trans (le_of_eq ?_)
  field_simp
  ring

/-- The normalised Laplace coefficients are independent of the order: `q_{N,j} = q_{j+1,j}`. -/
lemma n73d_t69c_q_eq {N j : ℕ} (hj : j < N) : n73d_t69c_q N j = n73d_t69c_q (j + 1) j := by
  obtain ⟨C, x₁, hx₁, h⟩ := n73d_t69c_rhoexp N (by omega)
  obtain ⟨C', x₁', hx₁', h'⟩ := n73d_t69c_rhoexp (j + 1) (by omega)
  have h2 : ∀ x : ℝ, 0 < x → x ≤ min x₁ 1 →
      ‖(((∫ u : ℝ, n73d_t69_h x u) : ℝ) : ℂ) /
          ((n73d_t69c_Mr x * n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) -
        ∑ k ∈ Finset.range N, n73d_t69c_q N k * (1 * (x : ℂ)) ^ k‖ ≤ |C| * x ^ (j + 1) := by
    intro x hx hxm
    refine (h x hx (hxm.trans (min_le_left _ _))).trans ?_
    calc C * x ^ N ≤ |C| * x ^ N :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * x ^ (j + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hx.le (hxm.trans (min_le_right _ _)) (by omega)) (abs_nonneg C)
  exact apu_coeff_eq (L := N) (L' := j + 1) (n := j + 1) (by omega) le_rfl one_ne_zero
    (lt_min hx₁ one_pos) hx₁' h2 h' j (Nat.lt_succ_self j)

/-- The coefficients `a_k` of the Laplace expansion `1 + Σ_{k≥1} a_kεᵏ` at `u₀ = log ϕ` of
`∫ exp(f(u)/(2ε) + Σ_{n even ≥ 2} β_nε^{n−1}Li_{2−n}(−e^u))·g(u) du`, normalised by its leading
term: `a_k = q_{k+1,k} = c_k·2ᵏ/g(u₀)`, `c_k = lao_coeff` of the all-orders Laplace method at
order `k + 1` (`t = 2ε`; the amplitude is `g·ã_m(β_{2j+2}Li_{−2j})`, `n73d_t69c_a`). -/
def n73d_t69c_lapc (k : ℕ) : ℂ := n73d_t69c_q (k + 1) k

/-- `b_k = Σ_{i+j=k} p_i a_j`: the Cauchy product of the coefficients `p_i = (−5/24)ⁱ/i!` of
`e^{−5ε/24}` with the Laplace coefficients `a_j` (`n73d_t69c_lapc`). -/
def n73d_t69c_b (k : ℕ) : ℂ := polyMulCoeff (k + 1) n73d_t69c_p n73d_t69c_lapc k

lemma n73d_t69c_lapc_zero : n73d_t69c_lapc 0 = 1 := by
  have hg0c : ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (n73d_t69_g_pos n73d_t69_u0).ne'
  rw [n73d_t69c_lapc, n73d_t69c_q, n73d_t69c_lc0 1 le_rfl]
  simp [hg0c]

lemma n73d_t69c_b_zero : n73d_t69c_b 0 = 1 := by
  rw [n73d_t69c_b, polyMulCoeff_zero le_rfl, n73d_t69c_lapc_zero]
  simp [n73d_t69c_p]

lemma n73d_t69c_pmc_congr {N k : ℕ} (hk : k < N) (p q q' : ℕ → ℂ)
    (hq : ∀ j ≤ k, q j = q' j) : polyMulCoeff N p q k = polyMulCoeff (k + 1) p q' k := by
  have hs : (Finset.range N ×ˢ Finset.range N).filter (fun ij ↦ ij.1 + ij.2 = k) =
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ij ↦ ij.1 + ij.2 = k) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rw [polyMulCoeff, polyMulCoeff, hs]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  rw [hq ij.2 (by omega)]

lemma n73d_t69c_b_eq {N k : ℕ} (hk : k < N) :
    polyMulCoeff N n73d_t69c_p (n73d_t69c_q N) k = n73d_t69c_b k :=
  n73d_t69c_pmc_congr hk _ _ _ fun j hj ↦ n73d_t69c_q_eq (by omega)

/-- **Theorem 69 (b)** (v74): the complete asymptotic expansion
`W(−e^{−ε}) = C₀e^{π²/(20ε)}·(Σ_{k=0}^{K} b_kεᵏ + O(ε^{K+1}))` for every `K ≥ 0`, where
`Σ b_kεᵏ = e^{−5ε/24}·(1 + Σ_{k≥1} a_kεᵏ)`: `b_k = Σ_{i+j=k} ((−5/24)ⁱ/i!)·a_j`
(`n73d_t69c_b`), `a₀ = 1`, and the `a_k` are the coefficients of the Laplace expansion at
`u₀ = log ϕ` of `∫ exp(f(u)/(2ε) + Σ_{n even ≥ 2} β_nε^{n−1}Li_{2−n}(−e^u))·g(u) du`
(`n73d_t69c_lapc`, normalised by the leading term).

Scope: without hypotheses (Theorem 68, Lemma P42 and Lemma P106 are formalised); the proof is
that of the v130 addendum, with the all-orders Laplace method `n63_a_lemmaP337` (Lemma P337 of
v248) in place of the substitution `v = (u − u₀)(2h(u))^{1/2}` of Step 2. The `a_k` are the
coefficients `lao_coeff` of that method (`t = 2ε`, the exponential expanded by `n63_g_ampc`) at
order `k + 1`; they do not depend on the order (`n73d_t69c_q_eq`). The remark `a_k ∈ ℚ(√5)` of
v74 §2 is not part of the statement.
[formalises: v74 Theorem 69 (b)] -/
theorem n73d_theorem69b : n73d_t69c_b 0 = 1 ∧ n73d_t69c_lapc 0 = 1 ∧
    (∀ k, n73d_t69c_b k = ∑ ij ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1) with
      ij.1 + ij.2 = k, n73d_t69c_p ij.1 * n73d_t69c_lapc ij.2) ∧
    ∀ K : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (K + 1), n73d_t69c_b k * (ε : ℂ) ^ k‖ ≤
        C * ε ^ (K + 1) * (n73d_t69_C0 * rexp (π ^ 2 / (20 * ε))) := by
  refine ⟨n73d_t69c_b_zero, n73d_t69c_lapc_zero, fun k ↦ rfl, fun K ↦ ?_⟩
  obtain ⟨C, ε₀, hε₀, hb⟩ := n73d_t69c_expN (K + 1) (by omega)
  refine ⟨C, ε₀, hε₀, fun ε hε hεm ↦ ?_⟩
  have e : ∑ k ∈ Finset.range (K + 1), n73d_t69c_b k * (ε : ℂ) ^ k =
      ∑ k ∈ Finset.range (K + 1),
        polyMulCoeff (K + 1) n73d_t69c_p (n73d_t69c_q (K + 1)) k * (ε : ℂ) ^ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [n73d_t69c_b_eq (Finset.mem_range.1 hk)]
  rw [e]
  exact hb ε hε hεm

/-- **Theorem 69** (v74), parts (a) and (b).

Scope: as in `n73d_theorem69a` and `n73d_theorem69b`.
[formalises: v74 Theorem 69] -/
theorem n73d_theorem69 :
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) -
          ((n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) : ℝ) : ℂ)‖ ≤
        C * ε * (n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)))) ∧
    n73d_t69c_b 0 = 1 ∧ n73d_t69c_lapc 0 = 1 ∧
    (∀ k, n73d_t69c_b k = ∑ ij ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1) with
      ij.1 + ij.2 = k, n73d_t69c_p ij.1 * n73d_t69c_lapc ij.2) ∧
    ∀ K : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) - ((n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (K + 1), n73d_t69c_b k * (ε : ℂ) ^ k‖ ≤
        C * ε ^ (K + 1) * (n73d_t69_C0 * rexp (π ^ 2 / (20 * ε))) :=
  ⟨n73d_theorem69a, n73d_theorem69b⟩

end MockTheta.N73
