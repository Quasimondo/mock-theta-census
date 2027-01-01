module

public import MockTheta.N76AT272
public import MockTheta.N62OT11
public import MockTheta.N51T10Fin
import Mathlib.Tactic

/-!
# v248 Theorem 272 (2): `ψ₁*`, `ψ₀*` at even and odd roots of unity to all orders, and Theorem 272

Notation of `N51T10`, `N62OT11`, `N76AT272`: real `x = 1/X`, `t = −2πix` (`n51_t`),
`Lead(x) = 3^{−1/4}(1/(2x))^{1/2}e^{Cl/(2πx)}e^{i(2π/3 − π/(6x))}` (`n51_Lead`),
`s̄_k = n76_a_sb N k`, `s̄⁽⁰⁾_k = n76_a_sb0 N k`.

* `n76_a_core`: the algebra: if `S = u·(P·J + P·I₊ − w·P·I₋)` with `|P·J| ≤ B`, `|I₊| ≤ C|M_d|`,
  `I₋ = c₋·M_g·(Σ_{k<N} c_k t^k + O(x^N))` and `u·e^{t/6}Σ c_k t^k = Σ s_k t^k + O(x^N)`, then
  `S = w·c₋·Lead·(Σ s_k t^k + O(x^N))`;
* `n76_a_real_grow`, `n76_a_real_est`: Theorem 271 (1) at real `x` and the resulting estimate
  of the three-integral combinations;
* `n76_a_sb_one`: `−2πi·s̄₁ = π√3/27 − πi/2`, `−2πi·s̄⁽⁰⁾₁ = π√3/27 + πi/6`;
* `n76_a_t272_two` (tagged): v248 Theorem 272 (2);
* `n76_a_t272` (tagged): v248 Theorem 272, parts (1) and (2).
-/

@[expose] public section

open Complex Set Filter Topology Metric Finset MockTheta.Z9 QSeries.Modular QSeries.Analytic
open scoped Real Nat ComplexConjugate QTheory

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N47 MockTheta.N49
  MockTheta.N51 MockTheta.N54 MockTheta.N62 MockTheta.N63 MockTheta.N68

/-- `x^N·e^{Cl/(2πx)} ≥ 1/((2π)^N N!)`. -/
lemma n76_a_exp_ge (N : ℕ) {x : ℝ} (hx : 0 < x) :
    1 / ((2 * π) ^ N * (N ! : ℝ)) ≤ x ^ N * Real.exp (n51_Cl / (2 * π * x)) := by
  have hpi := Real.pi_pos
  have hy : 1 / (2 * π * x) ≤ n51_Cl / (2 * π * x) := by gcongr; exact n51_Cl_ge
  have hCl : 0 < n51_Cl := by linarith [n51_Cl_ge]
  have h1 := Real.pow_div_factorial_le_exp (x := n51_Cl / (2 * π * x)) (by positivity) N
  have h2 : (1 / (2 * π * x)) ^ N / (N ! : ℝ) ≤ (n51_Cl / (2 * π * x)) ^ N / (N ! : ℝ) := by
    gcongr
  have e : x ^ N * ((1 / (2 * π * x)) ^ N / (N ! : ℝ)) = 1 / ((2 * π) ^ N * (N ! : ℝ)) := by
    rw [div_pow, mul_pow, one_pow]; field_simp
  rw [← e]
  gcongr
  exact h2.trans h1

/-- `e^{−Cl/(πx)} ≤ N!·π^N·x^N`. -/
lemma n76_a_exp_le (N : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(n51_Cl / (π * x))) ≤ (N ! : ℝ) * π ^ N * x ^ N := by
  have hpi := Real.pi_pos
  have hy : 1 / (π * x) ≤ n51_Cl / (π * x) := by gcongr; exact n51_Cl_ge
  have hCl : 0 < n51_Cl := by linarith [n51_Cl_ge]
  have h1 := Real.pow_div_factorial_le_exp (x := n51_Cl / (π * x)) (by positivity) N
  have h2 : (1 / (π * x)) ^ N / (N ! : ℝ) ≤ Real.exp (n51_Cl / (π * x)) :=
    (by gcongr : (1 / (π * x)) ^ N / (N ! : ℝ) ≤ (n51_Cl / (π * x)) ^ N / (N ! : ℝ)).trans h1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hf : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
  have e : (1 / (π * x)) ^ N / (N ! : ℝ) * ((N ! : ℝ) * π ^ N * x ^ N) = 1 := by
    rw [div_pow, mul_pow, one_pow]; field_simp
  calc (1 : ℝ) = (1 / (π * x)) ^ N / (N ! : ℝ) * ((N ! : ℝ) * π ^ N * x ^ N) := e.symm
    _ ≤ Real.exp (n51_Cl / (π * x)) * ((N ! : ℝ) * π ^ N * x ^ N) := by gcongr
    _ = _ := by ring

/-- **The algebra of Theorem 272 (2).** -/
lemma n76_a_core (N : ℕ) {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (_hD : 0 ≤ D) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ∀ (Pj Ip Im cm u w : ℂ) (c s : ℕ → ℂ),
      ‖cm‖ = 1 → ‖u‖ = 1 → ‖w‖ ≤ 1 → ‖Pj‖ ≤ B → ‖Ip‖ ≤ C * ‖n51_Md x‖ →
      ‖Im - cm * n51_Mg x * ∑ k ∈ range N, c k * n51_t x ^ k‖ ≤ C * x ^ N * ‖n51_Mg x‖ →
      ‖u * cexp (n51_t x / 6) * ∑ k ∈ range N, c k * n51_t x ^ k -
        ∑ k ∈ range N, s k * n51_t x ^ k‖ ≤ D * x ^ N →
      ‖u * (Pj + n33_P x * Ip - w * (n33_P x * Im)) -
        w * cm * n51_Lead x * ∑ k ∈ range N, s k * n51_t x ^ k‖ ≤ K * x ^ N * ‖n51_Lead x‖ := by
  have hpi := Real.pi_pos
  set kN : ℝ := 1 / ((2 * π) ^ N * (N ! : ℝ)) with hkN
  have hkN0 : 0 < kN := by positivity
  refine ⟨B * (3 : ℝ) ^ (1 / 4 : ℝ) / kN + C * ((N ! : ℝ) * π ^ N) + C + D,
    fun x hx hx2 Pj Ip Im cm u w c s hcm hu hw hPj hIp hIm hT ↦ ?_⟩
  set L := n51_Lead x
  set E6 := cexp (n51_t x / 6)
  set Sc := ∑ k ∈ range N, c k * n51_t x ^ k
  set Ss := ∑ k ∈ range N, s k * n51_t x ^ k
  have hPMg := n51_PMg hx
  have hPMd := n51_PMd hx
  have hE6 : ‖E6‖ = 1 := n51_norm_exp_t6 x
  have hE := n51_norm_exp_two_Cl x
  have hxN := pow_nonneg hx.le N
  have hLn : 0 ≤ ‖L‖ := norm_nonneg _
  have hPMgn : ‖n33_P x * n51_Mg x‖ = ‖L‖ := by
    rw [hPMg, norm_mul, norm_neg, hE6, mul_one]
  have hPMdn : ‖n33_P x * n51_Md x‖ = ‖L‖ * Real.exp (-(n51_Cl / (π * x))) := by
    rw [hPMd, norm_mul, norm_mul, norm_mul, norm_neg, hE6, hE, mul_one]
    have : ‖cexp (π * I / 6)‖ = 1 := by
      rw [show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [this, mul_one]
  -- `|L| ≥ 3^{−1/4}·e^{Cl/(2πx)}`
  have hLge : kN ≤ x ^ N * (‖L‖ * (3 : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1 := n76_a_exp_ge N hx
    rw [n51_norm_Lead]
    have hs : 1 ≤ Real.sqrt (1 / (2 * x)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ (by positivity)]
      linarith
    have h3 : (3 : ℝ) ^ (-(1 / 4) : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc kN ≤ x ^ N * Real.exp (n51_Cl / (2 * π * x)) := h1
      _ ≤ x ^ N * (Real.sqrt (1 / (2 * x)) * Real.exp (n51_Cl / (2 * π * x))) := by
        gcongr; nlinarith [Real.exp_pos (n51_Cl / (2 * π * x))]
      _ = x ^ N * (Real.sqrt (1 / (2 * x)) * Real.exp (n51_Cl / (2 * π * x))) *
          ((3 : ℝ) ^ (-(1 / 4) : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) := by rw [h3, mul_one]
      _ = _ := by ring
  have e : u * (Pj + n33_P x * Ip - w * (n33_P x * Im)) - w * cm * L * Ss =
      u * Pj + u * (n33_P x * Ip) - u * w * (n33_P x * (Im - cm * n51_Mg x * Sc)) +
        w * cm * L * (u * E6 * Sc - Ss) := by
    linear_combination (-(u * w * cm * Sc)) * hPMg
  rw [e]
  have b1 : ‖u * Pj‖ ≤ B * (3 : ℝ) ^ (1 / 4 : ℝ) / kN * x ^ N * ‖L‖ := by
    rw [norm_mul, hu, one_mul]
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc ‖Pj‖ ≤ B := hPj
      _ ≤ B * (x ^ N * (‖L‖ * (3 : ℝ) ^ (1 / 4 : ℝ))) / kN := by
        rw [le_div_iff₀ hkN0]; exact mul_le_mul_of_nonneg_left hLge hB
      _ = _ := by ring
  have b2 : ‖u * (n33_P x * Ip)‖ ≤ C * ((N ! : ℝ) * π ^ N) * x ^ N * ‖L‖ := by
    rw [norm_mul, hu, one_mul, norm_mul]
    calc ‖n33_P x‖ * ‖Ip‖ ≤ ‖n33_P x‖ * (C * ‖n51_Md x‖) := by gcongr
      _ = C * ‖n33_P x * n51_Md x‖ := by rw [norm_mul]; ring
      _ = C * (‖L‖ * Real.exp (-(n51_Cl / (π * x)))) := by rw [hPMdn]
      _ ≤ C * (‖L‖ * ((N ! : ℝ) * π ^ N * x ^ N)) := by
        gcongr; exact n76_a_exp_le N hx
      _ = _ := by ring
  have b3 : ‖u * w * (n33_P x * (Im - cm * n51_Mg x * Sc))‖ ≤ C * x ^ N * ‖L‖ := by
    rw [norm_mul, norm_mul, hu, one_mul, norm_mul]
    calc ‖w‖ * (‖n33_P x‖ * ‖Im - cm * n51_Mg x * Sc‖)
        ≤ 1 * (‖n33_P x‖ * (C * x ^ N * ‖n51_Mg x‖)) := by gcongr
      _ = C * x ^ N * ‖n33_P x * n51_Mg x‖ := by rw [norm_mul]; ring
      _ = _ := by rw [hPMgn]
  have b4 : ‖w * cm * L * (u * E6 * Sc - Ss)‖ ≤ D * x ^ N * ‖L‖ := by
    rw [norm_mul, norm_mul, norm_mul, hcm, mul_one]
    calc ‖w‖ * ‖L‖ * ‖u * E6 * Sc - Ss‖ ≤ 1 * ‖L‖ * (D * x ^ N) := by gcongr
      _ = _ := by ring
  have htri : ‖u * Pj + u * (n33_P x * Ip) - u * w * (n33_P x * (Im - cm * n51_Mg x * Sc)) +
      w * cm * L * (u * E6 * Sc - Ss)‖ ≤ ‖u * Pj‖ + ‖u * (n33_P x * Ip)‖ +
        ‖u * w * (n33_P x * (Im - cm * n51_Mg x * Sc))‖ +
        ‖w * cm * L * (u * E6 * Sc - Ss)‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  linarith [htri, b1, b2, b3, b4]

/-- The two growing expansions of Theorem 271 (1) at real `x` (`n68_s_half` at `arg x = 0`). -/
lemma n76_a_real_grow {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x (-(1 / (2 * z9_b x))) - 1 * n51_Mg x *
          ∑ k ∈ range N, n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) k * n51_t x ^ k‖ ≤
        C * x ^ N * ‖n51_Mg x‖ ∧
      ‖n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) * n51_Mg x *
          ∑ k ∈ range N, n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k * n51_t x ^ k‖ ≤
        C * x ^ N * ‖n51_Mg x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_half (δ := π / 18) (by positivity) (by linarith) hN
  refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have harg : arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx.le
  obtain ⟨g1, g2⟩ := h x hx0 (by rw [hn]; exact hxx) (by rw [harg]) (by rw [harg]; positivity)
  have hM : n68_s_Mh x = n51_Mg x := by rw [n68_s_Mh]; exact n51_G6_eq hx
  have ht : (-2 * π * I * (x : ℂ)) = n51_t x := rfl
  rw [hM, hn, ht, neg_div] at g1
  rw [hM, hn, ht] at g2
  exact ⟨by rw [one_mul]; exact g1, g2⟩

/-- **The estimate behind Theorem 272 (2)** at real `x`: for `|a| ≤ 1`, `|w| ≤ 1`,
`P·[J + a·I₊ − w·I₋] = w·Lead·(Σ_{k<N} s̄_k t^k + O(x^N))` and
`e^{πix}P·[J₀ + a·I₀₊ − w·I₀₋] = w·e^{2πi/3}·Lead·(Σ_{k<N} s̄⁽⁰⁾_k t^k + O(x^N))`, with
`I₊ = I(1/(2b))`, `I₋ = I(−1/(2b))`, `I₀± = I(b ± 1/(2b))` and the `J` of the same arguments. -/
lemma n76_a_real_est {N : ℕ} (hN : 1 ≤ N) :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ a w : ℂ, ‖a‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) +
          n33_P x * (a * n29_FI (π / 18) x (1 / (2 * z9_b x))) -
          w * (n33_P x * n29_FI (π / 18) x (-(1 / (2 * z9_b x)))) -
          w * n51_Lead x * ∑ k ∈ range N, n76_a_sb N k * n51_t x ^ k‖ ≤
        K * x ^ N * ‖n51_Lead x‖ ∧
      ‖cexp (π * I * x) * (n33_P x * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) +
          n33_P x * (a * n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x))) -
          w * (n33_P x * n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)))) -
          w * cexp (2 * π * I / 3) * n51_Lead x *
            ∑ k ∈ range N, n76_a_sb0 N k * n51_t x ^ k‖ ≤
        K * x ^ N * ‖n51_Lead x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨Cg, xg, hxg, hg⟩ := n76_a_real_grow hN
  obtain ⟨C6, x6, hx6, h6⟩ := n51_thm6 (δ := π / 18) (by positivity) (by linarith)
  obtain ⟨D₁, hD₁, hT₁⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) j)
    (l₁ := ((-1 / 24 : ℚ) : ℂ)) (l₂ := ((5 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  obtain ⟨D₃, hD₃, hT₃⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) j)
    (l₁ := ((-7 / 24 : ℚ) : ℂ)) (l₂ := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  set C : ℝ := |Cg| + |C6| + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨K, hK⟩ := n76_a_core N zero_le_one hC0 (by positivity : 0 ≤ (D₁ + D₃) * (2 * π) ^ N)
  refine ⟨K, min (min xg x6) (1 / (4 * π)), lt_min (lt_min hxg hx6) (by positivity),
    fun x hx hxx a w ha hw ↦ ?_⟩
  have hxg' : x ≤ xg := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx6' : x ≤ x6 := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx4 : x ≤ 1 / (4 * π) := hxx.trans (min_le_right _ _)
  have hx2 : x ≤ 1 / 2 := by
    refine hx4.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
  have hx14 : x ≤ 1 / 4 := by
    refine hx4.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
  have hx1 : x ≤ 1 := by linarith
  obtain ⟨g1, g2⟩ := hg x hx hxg'
  obtain ⟨-, -, d1, d0⟩ := h6 x hx hx6'
  have htn : ‖n51_t x‖ = 2 * π * x := by
    rw [n51_t, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hpi.le]; norm_num
  have ht1 : ‖n51_t x‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx4; nlinarith
  have htN : ‖n51_t x‖ ^ N = (2 * π) ^ N * x ^ N := by rw [htn, mul_pow]
  have hxN := pow_nonneg hx.le N
  have hmono : ∀ (Cj : ℝ) (y : ℂ), |Cj| ≤ C → Cj * x ^ N * ‖y‖ ≤ C * x ^ N * ‖y‖ :=
    fun Cj y h ↦ by gcongr; exact (le_abs_self _).trans h
  -- the decaying integrals are `O(|Md|)`
  have hdec : ∀ (F c : ℂ), ‖c‖ = 1 → ‖F - c * n51_Md x‖ ≤ C6 * x * ‖n51_Md x‖ →
      ‖a * F‖ ≤ C * ‖n51_Md x‖ := by
    intro F c hc hF
    have h1 : ‖F‖ ≤ (|C6| + 1) * ‖n51_Md x‖ := by
      have := norm_sub_norm_le F (c * n51_Md x)
      rw [norm_mul, hc, one_mul] at this
      have : C6 * x * ‖n51_Md x‖ ≤ |C6| * ‖n51_Md x‖ := by
        have : C6 * x ≤ |C6| := by
          calc C6 * x ≤ |C6| * x := by gcongr; exact le_abs_self _
            _ ≤ |C6| * 1 := by gcongr
            _ = _ := mul_one _
        gcongr
      nlinarith
    rw [norm_mul]
    calc ‖a‖ * ‖F‖ ≤ 1 * ((|C6| + 1) * ‖n51_Md x‖) := by gcongr
      _ ≤ C * ‖n51_Md x‖ := by
        rw [one_mul, hC]; gcongr; linarith [abs_nonneg Cg]
  have hu1 : ‖cexp (2 * π * I / 3)‖ = 1 := n76_a_unit_pos
  have hu2 : ‖cexp (-(2 * π * I / 3))‖ = 1 := n76_a_unit_neg
  have hpix : ‖cexp (π * I * x)‖ = 1 := by
    rw [show (π : ℂ) * I * x = ((π * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hc : ∀ (c s : ℕ → ℂ), (∀ k < N, c k = s k) →
      ∑ k ∈ range N, c k * n51_t x ^ k = ∑ k ∈ range N, s k * n51_t x ^ k :=
    fun c s h ↦ Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.1 hk)]
  have T₁ := hT₁ (n51_t x) ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).1] at T₁
  have T₃ := hT₃ (n51_t x) ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).2.2.1] at T₃
  have hE1 : cexp ((((-1 / 24 : ℚ) : ℂ) + ((5 / 24 : ℚ) : ℂ)) * n51_t x) =
      1 * cexp (n51_t x / 6) := by
    rw [one_mul]; congr 1; push_cast; ring
  have hE3 : cexp ((((-7 / 24 : ℚ) : ℂ) + ((-1 / 24 : ℚ) : ℂ)) * n51_t x) =
      cexp (π * I * x) * cexp (n51_t x / 6) := by
    rw [← Complex.exp_add]; congr 1; rw [n51_t]; push_cast; ring
  rw [hE1] at T₁
  rw [hE3] at T₃
  have hD1 : D₁ * ‖n51_t x‖ ^ N ≤ (D₁ + D₃) * (2 * π) ^ N * x ^ N := by
    rw [htN]; have := pow_pos (by positivity : (0 : ℝ) < 2 * π) N
    nlinarith [mul_nonneg (mul_nonneg hD₃ this.le) hxN]
  have hD3 : D₃ * ‖n51_t x‖ ^ N ≤ (D₁ + D₃) * (2 * π) ^ N * x ^ N := by
    rw [htN]; have := pow_pos (by positivity : (0 : ℝ) < 2 * π) N
    nlinarith [mul_nonneg (mul_nonneg hD₁ this.le) hxN]
  constructor
  · have hb := hK x hx hx2 (n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)))
      (a * n29_FI (π / 18) x (1 / (2 * z9_b x))) (n29_FI (π / 18) x (-(1 / (2 * z9_b x))))
      1 1 w _ (n76_a_sb N) (by simp) (by simp) hw
      ((n51_PJ_bounds hx hx14).1)
      (hdec _ 1 (by simp) (by rw [one_mul]; exact d1))
      (g1.trans (hmono _ _ (by rw [hC]; linarith [abs_nonneg C6])))
      (T₁.trans hD1)
    simpa only [one_mul, mul_one] using hb
  · have hb := hK x hx hx2 (n33_P x * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)))
      (a * n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)))
      (n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)))
      (cexp (2 * π * I / 3)) (cexp (π * I * x)) w _ (n76_a_sb0 N) hu1 hpix hw
      ((n51_PJ_bounds hx hx14).2)
      (hdec _ _ hu2 d0)
      (g2.trans (hmono _ _ (by rw [hC]; linarith [abs_nonneg C6])))
      (T₃.trans hD3)
    simpa only [mul_assoc] using hb

/-- `−2πi·s̄₁ = π√3/27 − πi/2` and `−2πi·s̄⁽⁰⁾₁ = π√3/27 + πi/6` (`N ≥ 2`). -/
lemma n76_a_sb_one {N : ℕ} (hN : 2 ≤ N) :
    -2 * π * I * n76_a_sb N 1 = π * Real.sqrt 3 / 27 - π * I / 2 ∧
    -2 * π * I * n76_a_sb0 N 1 = π * Real.sqrt 3 / 27 + π * I / 6 := by
  obtain ⟨h0, h1⟩ := n76_a_beta01 hN
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · rw [n76_a_sb, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, h0, h1, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, pow_one, Nat.factorial_one, mul_one]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  · rw [n76_a_sb0, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, h0, h1, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, pow_one, Nat.factorial_one, mul_one, map_one, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat]
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-- **v248 Theorem 272 (2)**: `ψ₁*`, `ψ₀*` at even and odd roots of unity to all orders. For
every `N ≥ 1` there are `K`, `X₀` such that, with `x = 1/X`, `t = −2πi/X` (`n51_t x`) and
`Lead(x) = 3^{−1/4}(X/2)^{1/2}e^{Cl·X/(2π)}e^{2πi/3 − iπX/6}` (`n51_Lead x`):
for even `X = 2M ≥ X₀`, `ψ₁*(e^{2πi/X}) = Lead·(Σ_{k<N} s̄_k t^k + O(X^{−N}))` and
`ψ₀*(e^{2πi/X}) = e^{2πi/3}·Lead·(Σ_{k<N} s̄⁽⁰⁾_k t^k + O(X^{−N}))` (the finite sums of
v20 Theorem 9); for odd `X ≥ X₀` the radial limits are `A/3`, `A₀/3` (v21 Theorem 11) and
`A/3 = ⅓·Lead·(Σ_{k<N} s̄_k t^k + O(X^{−N}))`,
`A₀/3 = ⅓·e^{2πi/3}·Lead·(Σ s̄⁽⁰⁾_k t^k + O(X^{−N}))`;
and `−2πi·s̄₁ = π√3/27 − πi/2`, `−2πi·s̄⁽⁰⁾₁ = π√3/27 + πi/6`.

Scope: `s̄_k = n76_a_sb N k`, `s̄⁽⁰⁾_k = n76_a_sb0 N k` (`e^{5t/24}β(t)`, `e^{−t/24}conj(β)(−t)`);
`O(X^{−N})` is written `K/X^N` relative to `|Lead|`; the even sums are those of `n51_thm10`, the
odd values `n62_o_A X / 3`, `n62_o_A0 X / 3` with their radial limits as in `n62_o_thm12`.
The proof is the text's: Theorem 271 (1) at real `x` (`n68_s_half`), v19 Theorem 6 at real `x`
for the decaying integrals and Lemma J of v23 (`n51_PJ_bounds`).
[formalises: v248 Theorem 272 (2)] -/
theorem n76_a_t272_two {N : ℕ} (hN : 1 ≤ N) :
    ∃ K : ℝ, ∃ X₀ : ℕ,
      (∀ M : ℕ, X₀ ≤ 2 * M →
        ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n -
          n51_Lead (1 / (2 * M)) * ∑ k ∈ range N, n76_a_sb N k * n51_t (1 / (2 * M)) ^ k‖ ≤
          K / (2 * M) ^ N * ‖n51_Lead (1 / (2 * M))‖ ∧
        ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n -
          cexp (2 * π * I / 3) * n51_Lead (1 / (2 * M)) *
            ∑ k ∈ range N, n76_a_sb0 N k * n51_t (1 / (2 * M)) ^ k‖ ≤
          K / (2 * M) ^ N * ‖n51_Lead (1 / (2 * M))‖) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X →
        Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A X / 3)) ∧
        Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A0 X / 3)) ∧
        ‖n62_o_A X / 3 - 1 / 3 * n51_Lead (1 / X) *
            ∑ k ∈ range N, n76_a_sb N k * n51_t (1 / X) ^ k‖ ≤
          K / X ^ N * ‖n51_Lead (1 / X)‖ ∧
        ‖n62_o_A0 X / 3 - 1 / 3 * cexp (2 * π * I / 3) * n51_Lead (1 / X) *
            ∑ k ∈ range N, n76_a_sb0 N k * n51_t (1 / X) ^ k‖ ≤
          K / X ^ N * ‖n51_Lead (1 / X)‖) ∧
      (2 ≤ N → -2 * π * I * n76_a_sb N 1 = π * Real.sqrt 3 / 27 - π * I / 2 ∧
        -2 * π * I * n76_a_sb0 N 1 = π * Real.sqrt 3 / 27 + π * I / 6) := by
  obtain ⟨K, x₁, hx₁, hK⟩ := n76_a_real_est hN
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (1 / x₁)
  have h1n : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have h3n : ‖(1 / 3 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
  have h3m : ‖(-(1 / 3) : ℂ)‖ ≤ 1 := by rw [norm_neg]; exact h3n
  -- `x = 1/Y ≤ x₁` for `Y ≥ X₀ + 1`
  have hsmall : ∀ Y : ℝ, (X₀ : ℝ) + 1 ≤ Y → 0 < 1 / Y ∧ 1 / Y ≤ x₁ := by
    intro Y hY
    have hY0 : 0 < Y := by have := Nat.cast_nonneg (α := ℝ) X₀; linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hY0]
    rw [div_lt_iff₀ hx₁] at hX₀
    nlinarith
  have hKN : ∀ Y : ℝ, K * (1 / Y) ^ N = K / Y ^ N := fun Y ↦ by
    rw [div_pow, one_pow, mul_one_div]
  refine ⟨K, X₀ + 1, fun M hM ↦ ?_, fun X hX hXX ↦ ?_, n76_a_sb_one⟩
  · have hM0 : 0 < M := by omega
    have hMr : (X₀ : ℝ) + 1 ≤ 2 * M := by exact_mod_cast hM
    obtain ⟨hx, hxx⟩ := hsmall _ hMr
    obtain ⟨T1, T0⟩ := n51_thm9_cast hM0
    obtain ⟨b1, b0⟩ := hK _ hx hxx 1 1 h1n h1n
    rw [hKN] at b1 b0
    constructor
    · convert b1 using 2
      rw [T1]; ring
    · convert b0 using 2
      rw [T0]; ring
  · have hXr : (X₀ : ℝ) + 1 ≤ X := by exact_mod_cast hXX
    obtain ⟨hx, hxx⟩ := hsmall _ hXr
    obtain ⟨T1, T0⟩ := n62_o_ident hX
    obtain ⟨b1, b0⟩ := hK _ hx hxx (-(1 / 3)) (1 / 3) h3m h3n
    rw [hKN] at b1 b0
    refine ⟨(n62_o_thm11 hX).1, (n62_o_thm11 hX).2.2.1, ?_, ?_⟩
    · convert b1 using 2
      rw [T1]; ring
    · convert b0 using 2
      rw [T0]; ring

/-- **v248 Theorem 272**: the forward laws to all orders inside the sector (part (1),
`n76_a_t272_one`) and at even and odd roots of unity (part (2), `n76_a_t272_two`).

Scope: as in the parts: part (1) on `0 < arg x ≤ 10°` with `Im x > 0` and `O(|t|^N)` written
`C·|x|^N`; part (2) with the finite sums of v20 Theorem 9 (even `X`) and the radial limits
`A/3`, `A₀/3` of v21 Theorem 11 (odd `X`), errors `K/X^N` relative to `|Lead|`.
[formalises: v248 Theorem 272] -/
theorem n76_a_t272 {N : ℕ} (hN : 1 ≤ N) :
    type_of% (n76_a_t272_one hN) ∧ type_of% (n76_a_t272_two hN) :=
  ⟨n76_a_t272_one hN, n76_a_t272_two hN⟩

end MockTheta.N76
