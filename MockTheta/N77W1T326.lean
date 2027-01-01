module

public import MockTheta.N77V2P395
public import MockTheta.N77V3T326
public import QSeries.Analytic.SectorGevreyZero
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v283 Theorem 326 by the maximum modulus route, given Lemma P395 (2)

The text's proof of Theorem 326 from Lemmas P395 (2), P396, P397 and P398, without v24
Theorem 17 (`N21.n21_thm17`, `N21.n21_Mk_eq`):

* `n77_w1_P395two`: the statement of Lemma P395 (2) (all-orders expansions of
  `2e^{s/120}φ₀(−e^{−s})`, `−2e^{49s/120}φ₁(−e^{−s})` with coefficients `b_{j,m}`);
* `n77_w1_mu_eq_of`: step 2 of the proof, `μ_{j,m} = 2^m b_{j,m}`, from Lemma P398 (3),
  Lemma P395 (2) at `s = 2t`, Lemma P397 on the ray `x = it/(2π)` and uniqueness of asymptotic
  expansions (`QSeries.Analytic.apu_coeff_eq`);
* `n77_w1_zero_of`: steps 3 and 4, `M_j = B_j` on the open sector `S_D` (Watson's uniqueness,
  `QSeries.Analytic.eq_zero_of_gevrey_sector`, with the Gevrey bounds of Lemmas P396 (3) and P397);
* `n77_w1_t326_of` (tagged): Theorem 326 on `−180° < arg t < 90°`, by the identity theorem from
  `S_D`.
-/

@[expose] public section

open Complex Set Filter Topology Asymptotics QSeries.Analytic MockTheta.N6 MockTheta.N16
  MockTheta.N21 MockTheta.N62
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- The statement of v283 Lemma P395 (2). -/
def n77_w1_P395two : Prop := ∀ N : ℕ,
    (fun s : ℝ ↦ 2 * (cexp (s / 120) * n6_c101_phi0 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 0 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N) ∧
    (fun s : ℝ ↦ -2 * (cexp (49 * s / 120) * n6_c101_phi1 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 1 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N)

/-! ### Step 2: the coefficients -/

lemma n77_w1_bound_of_isBigO {f : ℝ → ℂ} {N : ℕ} (h : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ → ‖f x‖ ≤ C * x ^ N := by
  obtain ⟨C, hC⟩ := h.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hC⟩ := hC
  refine ⟨C, ε / 2, by positivity, fun x hx hxε ↦ ?_⟩
  have := hC (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; linarith) (show 0 < x from hx)
  rwa [Real.norm_of_nonneg (pow_nonneg hx.le N)] at this

lemma n77_w1_tendsto_two : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_⟩
  · have h := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [mul_zero] at h; exact h
  · change 0 < 2 * t; positivity

lemma n77_w1_two_pow (N : ℕ) : (fun t : ℝ ↦ (2 * t) ^ N) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ N :=
  IsBigO.of_bound (2 ^ N) (Eventually.of_forall fun t ↦ by rw [mul_pow, norm_mul, norm_pow,
    Real.norm_ofNat])

lemma n77_w1_sum_two (j : Fin 2) (N : ℕ) (t : ℝ) :
    ∑ m ∈ Finset.range N, (n77_v2_b j m : ℂ) * ((2 * t : ℝ) : ℂ) ^ m =
      ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * (t : ℂ) ^ m :=
  Finset.sum_congr rfl fun m _ ↦ by push_cast; ring

lemma n77_w1_s_t_xt (t : ℝ) : n62_s_t (n77_v1_xt t) = t := by
  rw [show n62_s_t (n77_v1_xt t) = n16_t (n77_v1_xt t) by simp [n62_s_t, n16_t],
    n77_v1_t_xt]

lemma n77_w1_arg_xt {t : ℝ} (ht : 0 < t) : arg (n77_v1_xt t) = π / 2 := by
  rw [show n77_v1_xt t = ((t / (2 * π) : ℝ) : ℂ) * I by simp [n77_v1_xt]; ring,
    arg_real_mul _ (by positivity), arg_I]

lemma n77_w1_xt_ne {t : ℝ} (ht : 0 < t) : n77_v1_xt t ≠ 0 := fun h ↦ by
  have := n77_v1_xt_im ht; rw [h] at this; simp at this

/-- On the ray `x = it/(2π)` the cut-plane functions are the kernel integrals of Lemma P398. -/
lemma n77_w1_M_xt {t : ℝ} (ht : 0 < t) :
    n77_v3_M1 (n77_v1_xt t) = n21_Mk (n77_v1_xt t) 0 ∧
      n77_v3_M0 (n77_v1_xt t) = n21_Mk (n77_v1_xt t) 1 := by
  have hx := n77_v1_xt_im ht
  obtain ⟨h1, h2⟩ := n21_delta_spec hx
  exact n77_v3_M_upper hx h1 h2

/-- Lemma P397 on the ray `x = it/(2π)`, `0 < t ≤ t₁`. -/
lemma n77_w1_p397_ray : ∃ A B t₁ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
    ∀ K : ℕ,
      ‖n77_v3_M1 (n77_v1_xt t) - ∑ k ∈ Finset.range K, n77_v3_mu1 k * ((1 : ℂ) * t) ^ k‖ ≤
        A * K ! * B ^ K * t ^ K ∧
      ‖n77_v3_M0 (n77_v1_xt t) - ∑ k ∈ Finset.range K, n77_v3_mu0 k * ((1 : ℂ) * t) ^ k‖ ≤
        A * K ! * B ^ K * t ^ K := by
  obtain ⟨-, -, A, B, t₁, hA, hB, ht₁, h⟩ := n77_v3_p397
  refine ⟨A, B, t₁, hA, hB, ht₁, fun t ht htt K ↦ ?_⟩
  have hpi := Real.pi_pos
  have harg := n77_w1_arg_xt ht
  have hst := n77_w1_s_t_xt t
  have hn : ‖n62_s_t (n77_v1_xt t)‖ = t := by rw [hst, Complex.norm_real, Real.norm_of_nonneg ht.le]
  obtain ⟨h1, h0⟩ := h (n77_v1_xt t) (n77_w1_xt_ne ht)
    (by rw [harg, n77_m9_deg]; push_cast; nlinarith)
    (by rw [harg, n77_m9_deg]; push_cast; nlinarith) (by rw [hn]; exact htt) K
  rw [hn, hst, mul_pow] at h1 h0
  simp only [one_mul]
  exact ⟨by linarith, by linarith⟩

/-- **Step 2 of the proof of Theorem 326**: `μ_{j,m} = 2^m b_{j,m}`, given Lemma P395 (2). -/
theorem n77_w1_mu_eq_of (hP : n77_w1_P395two) (m : ℕ) :
    n77_v3_mu0 m = 2 ^ m * (n77_v2_b 0 m : ℂ) ∧ n77_v3_mu1 m = 2 ^ m * (n77_v2_b 1 m : ℂ) := by
  set N := m + 1
  obtain ⟨A, B, t₁, hA, hB, ht₁, hR⟩ := n77_w1_p397_ray
  obtain ⟨P0, P1⟩ := n77_v1_p398_three
  have hE := n77_v2_expsmall N
  have hT := n77_w1_tendsto_two
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_nhdsWithin_of_forall fun t ht ↦ ht
  obtain ⟨Q0, Q1⟩ := hP N
  have hQ0 := (Q0.comp_tendsto hT).trans (n77_w1_two_pow N)
  have hQ1 := (Q1.comp_tendsto hT).trans (n77_w1_two_pow N)
  -- the expansions from Lemmas P398 (3) and P395 (2)
  have hb0 : (fun t : ℝ ↦ n77_v3_M0 (n77_v1_xt t) -
      ∑ k ∈ Finset.range N, 2 ^ k * (n77_v2_b 0 k : ℂ) * ((1 : ℂ) * t) ^ k) =O[𝓝[>] 0]
        fun t : ℝ ↦ t ^ N := by
    refine ((P0.trans hE).add hQ0).congr' (hev.mono fun t ht ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, one_mul]
    rw [(n77_w1_M_xt ht).2, n77_w1_sum_two,
      show cexp (((2 * t : ℝ) : ℂ) / 120) = cexp ((t : ℂ) / 60) by congr 1; push_cast; ring,
      show cexp (-((2 * t : ℝ) : ℂ)) = cexp (-(2 * (t : ℂ))) by congr 1; push_cast; ring]
    ring
  have hb1 : (fun t : ℝ ↦ n77_v3_M1 (n77_v1_xt t) -
      ∑ k ∈ Finset.range N, 2 ^ k * (n77_v2_b 1 k : ℂ) * ((1 : ℂ) * t) ^ k) =O[𝓝[>] 0]
        fun t : ℝ ↦ t ^ N := by
    refine ((P1.trans hE).add hQ1).congr' (hev.mono fun t ht ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, one_mul]
    rw [(n77_w1_M_xt ht).1, n77_w1_sum_two,
      show cexp (49 * ((2 * t : ℝ) : ℂ) / 120) = cexp (49 * (t : ℂ) / 60) by
        congr 1; push_cast; ring,
      show cexp (-((2 * t : ℝ) : ℂ)) = cexp (-(2 * (t : ℂ))) by congr 1; push_cast; ring]
    ring
  obtain ⟨C0, x0, hx0, hC0⟩ := n77_w1_bound_of_isBigO hb0
  obtain ⟨C1, x1, hx1, hC1⟩ := n77_w1_bound_of_isBigO hb1
  have hm : m < N := Nat.lt_succ_self m
  constructor
  · exact apu_coeff_eq (F := fun t : ℝ ↦ n77_v3_M0 (n77_v1_xt t)) le_rfl le_rfl one_ne_zero ht₁ hx0
      (fun t ht htt ↦ by
        have := (hR t ht htt N).2
        calc _ ≤ A * N ! * B ^ N * t ^ N := this
          _ = _ := rfl) hC0 m hm
  · exact apu_coeff_eq (F := fun t : ℝ ↦ n77_v3_M1 (n77_v1_xt t)) le_rfl le_rfl one_ne_zero ht₁ hx1
      (fun t ht htt ↦ (hR t ht htt N).1) hC1 m hm

/-! ### Steps 3 and 4: Watson's uniqueness on `S_D` and the identity theorem -/

lemma n77_w1_t_eq (x : ℂ) : n16_t x = n62_s_t x := by simp [n16_t, n62_s_t]

lemma n77_w1_norm_t (x : ℂ) : ‖n16_t x‖ = 2 * π * ‖x‖ := by
  rw [n16_t, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]

/-- `arg t = arg x − π/2` for `t = −2πix`, `−π/2 < arg x`. -/
lemma n77_w1_arg_t {x : ℂ} (hx : x ≠ 0) (h1 : -(π / 2) < arg x) :
    arg (n16_t x) = arg x - π / 2 := by
  have hpi := Real.pi_pos
  have hI : cexp (-(π / 2 : ℂ) * I) = -I := by
    rw [show -(π / 2 : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have e : n16_t x = ((2 * π * ‖x‖ : ℝ) : ℂ) * cexp ((arg x - π / 2 : ℝ) * I) := by
    calc n16_t x = ((2 * π * ‖x‖ : ℝ) : ℂ) * (cexp (arg x * I) * (-I)) := by
          conv_lhs => rw [n16_t, ← norm_mul_exp_arg_mul_I x]
          push_cast; ring
      _ = _ := by
          rw [← hI, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e]
  exact arg_real_mul_exp (by positivity) (by linarith) (by linarith [arg_le_pi x])

/-- Steps 3 and 4 for one `j`: a function `M` holomorphic on the `x`-cut plane with the Gevrey-1
expansion `Σ 2^k b_{j,k}tᵏ` on `S_D` equals `B̃_j(t)` on `−180° < arg t < 90°`. -/
theorem n77_w1_eq_Bc_of {Mf : ℂ → ℂ} (j : Fin 2) (hM : DifferentiableOn ℂ Mf slitPlane)
    {A B t₁ : ℝ} (hA : 0 < A) (hB : 0 < B) (ht₁ : 0 < t₁)
    (hR : ∀ x : ℂ, x ≠ 0 → n77_m9_deg (-72) ≤ arg x → arg x ≤ n77_m9_deg 138 →
      ‖n62_s_t x‖ ≤ t₁ → ∀ K : ℕ,
        ‖Mf x - ∑ k ∈ Finset.range K, 2 ^ k * (n77_v2_b j k : ℂ) * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K)
    {x : ℂ} (hx : 0 < x.re ∨ 0 < x.im) : Mf x = n77_v2_Bc j (n16_t x) := by
  have hpi := Real.pi_pos
  set α := n77_m9_deg (-72)
  set β := n77_m9_deg 138
  have hα : α = -(2 * π / 5) := by simp only [α, n77_m9_deg]; push_cast; ring
  have hβ : β = 23 * π / 30 := by simp only [β, n77_m9_deg]; push_cast; ring
  set θ₀ := 9 * π / 10
  obtain ⟨Mb, hMb, hBc⟩ := n77_v2_p396_three (θ₀ := θ₀) (by positivity)
    (by simp only [θ₀]; linarith)
  set D := 20 / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2)
  have hD : 0 < D := by
    have : 0 < Real.sin ((π - θ₀) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by simp only [θ₀]; linarith) (by simp only [θ₀]; linarith)
    positivity
  set r := t₁ / (2 * π)
  have hr : 0 < r := by positivity
  set g : ℂ → ℂ := fun y ↦ Mf y - n77_v2_Bc j (n16_t y)
  have hsec : ∀ y : ℂ, y ≠ 0 → α ≤ arg y → arg y ≤ β →
      n16_t y ∈ slitPlane ∧ |arg (n16_t y)| ≤ θ₀ ∧ y ∈ slitPlane := by
    intro y hy h1 h2
    have ha := n77_w1_arg_t hy (by rw [hα] at h1; linarith)
    have ht0 : n16_t y ≠ 0 := by
      rw [← norm_pos_iff, n77_w1_norm_t]; have := norm_pos_iff.2 hy; positivity
    refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [ha]; rw [hβ] at h2; linarith, ht0⟩, ?_,
      mem_slitPlane_iff_arg.2 ⟨by rw [hβ] at h2; linarith, hy⟩⟩
    rw [ha, abs_le]; rw [hα] at h1; rw [hβ] at h2
    constructor <;> simp only [θ₀] <;> linarith
  have hT : Differentiable ℂ n16_t := by unfold n16_t; fun_prop
  have hgd : ∀ y : ℂ, y ≠ 0 → α ≤ arg y → arg y ≤ β → DifferentiableAt ℂ g y := by
    intro y hy h1 h2
    obtain ⟨hts, -, hys⟩ := hsec y hy h1 h2
    exact (hM.differentiableAt (isOpen_slitPlane.mem_nhds hys)).sub
      (((n77_v2_Bc_diffOn j).differentiableAt (isOpen_slitPlane.mem_nhds hts)).comp y (hT y))
  have hzero : ∀ y ∈ openSector r α β, g y = 0 := by
    refine eq_zero_of_gevrey_sector (A := A + Mb) (B := max B D * (2 * π))
      (by rw [hα]; linarith) (by rw [hβ]; linarith) (by rw [hα, hβ]; linarith) hr (by positivity)
      (fun y hy h1 h2 _ ↦ hgd y hy h1 h2) (fun y hy h1 h2 hyr K ↦ ?_)
    obtain ⟨hts, hθ, -⟩ := hsec y hy h1 h2
    have hnt : ‖n16_t y‖ ≤ t₁ := by
      rw [n77_w1_norm_t]; simp only [r] at hyr; rw [le_div_iff₀ (by positivity)] at hyr; linarith
    have h1' := hR y hy h1 h2 (by rw [← n77_w1_t_eq]; exact hnt) K
    have h2' := hBc j (n16_t y) hts hθ K
    rw [← n77_w1_t_eq] at h1'
    have hsplit : g y = (Mf y - ∑ k ∈ Finset.range K, 2 ^ k * (n77_v2_b j k : ℂ) * n16_t y ^ k) -
        (n77_v2_Bc j (n16_t y) -
          ∑ m ∈ Finset.range K, 2 ^ m * (n77_v2_b j m : ℂ) * n16_t y ^ m) := by
      simp only [g]; ring
    rw [hsplit]
    have hBD : B * ‖n16_t y‖ ≤ max B D * (2 * π) * ‖y‖ := by
      rw [n77_w1_norm_t]
      have := le_max_left B D
      have := norm_nonneg y
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (norm_nonneg y))
        (sub_nonneg.2 (le_max_left B D))]
    have hDD : 20 * ‖n16_t y‖ / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2) ≤
        max B D * (2 * π) * ‖y‖ := by
      rw [show 20 * ‖n16_t y‖ / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2) =
        D * ‖n16_t y‖ by simp only [D]; ring, n77_w1_norm_t]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (norm_nonneg y))
        (sub_nonneg.2 (le_max_right B D))]
    calc _ ≤ ‖Mf y - ∑ k ∈ Finset.range K, 2 ^ k * (n77_v2_b j k : ℂ) * n16_t y ^ k‖ +
          ‖n77_v2_Bc j (n16_t y) -
            ∑ m ∈ Finset.range K, 2 ^ m * (n77_v2_b j m : ℂ) * n16_t y ^ m‖ := norm_sub_le _ _
      _ ≤ A * K ! * (B * ‖n16_t y‖) ^ K + Mb * K ! *
          (20 * ‖n16_t y‖ / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2)) ^ K := add_le_add h1' h2'
      _ ≤ A * K ! * (max B D * (2 * π) * ‖y‖) ^ K + Mb * K ! * (max B D * (2 * π) * ‖y‖) ^ K := by
          gcongr
      _ = (A + Mb) * K ! * (max B D * (2 * π) * ‖y‖) ^ K := by ring
  -- identity theorem from `S_D`
  have hU := n77_v3_dom_open
  have hcomp : AnalyticOnNhd ℂ (fun y ↦ n77_v2_Bc j (n16_t y)) n77_v3_dom :=
    ((n77_v2_Bc_diffOn j).comp hT.differentiableOn fun y hy ↦ n77_v3_dom_tslit hy).analyticOnNhd
      hU
  have hMa : AnalyticOnNhd ℂ Mf n77_v3_dom :=
    (hM.mono fun y hy ↦ n77_v3_dom_slit hy).analyticOnNhd hU
  set x₁ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hx₁ : x₁ ∈ openSector r α β := by
    have hp : (0 : ℝ) < r / 2 := by positivity
    have harg : arg x₁ = 0 := arg_ofReal_of_nonneg hp.le
    refine ⟨by simp only [x₁]; exact_mod_cast hp.ne', by rw [harg, hα]; linarith,
      by rw [harg, hβ]; linarith, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]; linarith
  have hx₁D : x₁ ∈ n77_v3_dom := Or.inl (show 0 < x₁.re by
    simp only [x₁, Complex.ofReal_re]; positivity)
  have hev : Mf =ᶠ[𝓝 x₁] fun y ↦ n77_v2_Bc j (n16_t y) :=
    Filter.mem_of_superset ((isOpen_openSector (by rw [hβ]; linarith)).mem_nhds hx₁)
      fun y hy ↦ sub_eq_zero.1 (hzero y hy)
  exact hMa.eqOn_of_preconnected_of_eventuallyEq hcomp n77_v3_dom_conn hx₁D hev hx

/-- **v283 Theorem 326 on `−180° < arg t < 90°`, given Lemma P395 (2)**: `M₀(t) = B₀(t)` and
`M₁(t) = B₁(t)` for all `x` with `Re x > 0` or `Im x > 0` (`t = −2πix`), with `B_j` continued as in
Lemma P396 (1).

Scope: as in `n77_v2_t326` (`M_j = n77_v3_M0`, `n77_v3_M1`, `B_j = n77_v2_Bc j`, corrected range),
but proved by the text's route: `μ_{j,m} = 2^m b_{j,m}` from Lemmas P397, P398 (3) and P395 (2)
(`n77_w1_mu_eq_of`), then Watson's uniqueness on `S_D`
(`QSeries.Analytic.eq_zero_of_gevrey_sector`: Phragmén–Lindelöf in strip coordinates, which
replaces the text's maximum modulus argument on the truncated sector) and the identity theorem;
v24 Theorem 17 (`N21.n21_thm17`) is not used. Lemma P395 (2) is a hypothesis.
[formalises: v283 Theorem 326 (given Lemma P395 part 2)] -/
theorem n77_w1_t326_of (hP : n77_w1_P395two) {x : ℂ} (hx : 0 < x.re ∨ 0 < x.im) :
    n77_v3_M0 x = n77_v2_Bc 0 (n16_t x) ∧ n77_v3_M1 x = n77_v2_Bc 1 (n16_t x) := by
  obtain ⟨-, -, A, B, t₁, hA, hB, ht₁, h⟩ := n77_v3_p397
  constructor
  · refine n77_w1_eq_Bc_of 0 n77_v3_M0_diff hA hB ht₁ (fun y hy h1 h2 ht K ↦ ?_) hx
    have := (h y hy h1 h2 ht K).2
    simpa only [(n77_w1_mu_eq_of hP _).1] using this
  · refine n77_w1_eq_Bc_of 1 n77_v3_M1_diff hA hB ht₁ (fun y hy h1 h2 ht K ↦ ?_) hx
    have := (h y hy h1 h2 ht K).1
    simpa only [(n77_w1_mu_eq_of hP _).2] using this

end MockTheta.N77
