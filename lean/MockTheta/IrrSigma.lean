module

public import MockTheta.IrrSigmaReal
public import MockTheta.IrrTotientOdd
public import MockTheta.IrrSigmaSeries
import Mathlib.Tactic

/-!
# v239, Theorem 252: `μ(σ*(1/b)) ≤ 1025π²/(525π² − 1622)`, `|b| ≥ 2`

Assembly of the proof of v239: `σ*(q) = −2q G_0(q; q²)` (`IrrSigmaSeries`), so with
`ξ = G_0(1/b; 1/b²)` and the integers of `perM2` (`IrrSigmaReal`, `δ = 2`, `k = ⌊3M/2⌋`),
`(−b q_M) σ*(1/b) − 2p_M = 2𝓛_M`. The degree of `g_{M,k} = ∏_{d ≤ M odd} Φ_d^{min(ν_d(k), 2⌊M/d⌋)}`
is exactly `k² − Σ_{M < d ≤ 2k odd} φ(d) − Σ_{M/2 < d ≤ (2k−1)/5 odd} φ(d)`: from
`Σ_{d odd} ν_d(k) φ(d) = k²`, `ν_d(k) = 1` for `M < d ≤ 2k`, `ν_d(k) ≤ 2⌊M/d⌋` for `2d ≤ M`, and
`ν_d(k) = 3 > 2` exactly for `M/2 < d ≤ (2k−1)/5` (the jumps of v239's step function `f`). With
`Σ_{d ≤ n odd} φ(d) ~ 2n²/π²` this gives `deg g/M² → 9/4 − 811/(50π²) = C`; `D_2/M² → 29/4`,
`(E_2 − D_2)/M² → 3`; Lemma P321 (c) with `a_M = M² log |b|`, `α = 29/4 − C`, `β = 3 + C`.

(v239's divisor runs over all odd `d ≤ 2M + 1` with `N_d = min(⌊(M+1)/d⌋ + ⌊M/d⌋, ν_d(k))`;
ours drops `d > M` and uses `2⌊M/d⌋`, which changes the degree by `O(M)`.)
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-! ### The degree of `g_{M,k}` -/

lemma sum_odd_split (f : ℕ → ℝ) {a c : ℕ} (h : a ≤ c) :
    ∑ d ∈ (Icc 1 c).filter Odd, f d =
      ∑ d ∈ (Icc 1 a).filter Odd, f d + ∑ d ∈ (Icc (a + 1) c).filter Odd, f d := by
  rw [sum_filter, sum_filter, sum_filter, ← Ico_add_one_right_eq_Icc,
    ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
    sum_Ico_consecutive _ (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ c + 1)]

/-- `ν_d(k) = 1` for odd `d` with `M < d ≤ 2k`, `2k ≤ 3M`. -/
lemma nuO_eq_one {M k d : ℕ} (hd : Odd d) (h1 : M < d) (h2 : d ≤ 2 * k) (hk : 2 * k ≤ 3 * M) :
    nuO d k = 1 := by
  obtain ⟨e, rfl⟩ := hd
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- For odd `d ≤ M` (`2k ≤ 3M`): `ν_d(k) = n_d + [M < 2d ∧ 5d ≤ 2k − 1]`. -/
lemma nuO_eq_nd2 {M k d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ M) (hk : 2 * k ≤ 3 * M) :
    nuO d k = nd2 M k d + if M < 2 * d ∧ 5 * d ≤ 2 * k - 1 then 1 else 0 := by
  have hd0 : 0 < d := h1
  unfold nd2 nuO
  by_cases hM : 2 * d ≤ M
  · rw [ite_eq_right (by omega), add_zero]
    have hn : 2 ≤ M / d := (Nat.le_div_iff_mul_le hd0).2 (by linarith)
    have hdm := Nat.div_add_mod M d
    have hr := Nat.mod_lt M hd0
    have : (2 * k + d - 1) / (2 * d) < 2 * (M / d) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : 2 * k + d - 1 ≤ 3 * M + d := by omega
      nlinarith
    exact (min_eq_left (by omega)).symm
  · have hq : M / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hq]
    have hlt : (2 * k + d - 1) / (2 * d) < 4 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    by_cases hw : 5 * d ≤ 2 * k - 1
    · rw [ite_eq_left ⟨by omega, hw⟩]
      have : 3 ≤ (2 * k + d - 1) / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      omega
    · rw [ite_eq_right (by omega), add_zero]
      have : (2 * k + d - 1) / (2 * d) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      omega

/-- The exact degree of `g_{M,k}` at `k = ⌊3M/2⌋`, `M ≥ 4`. -/
lemma natDegree_gM2_eq {M : ℕ} (hM : 4 ≤ M) :
    ((gM2 M (kM M)).natDegree : ℝ) = (kM M : ℝ) ^ 2 - (PhiO (2 * kM M) - PhiO M) -
      (PhiO ((2 * kM M - 1) / 5) - PhiO (M / 2)) := by
  set k := kM M
  obtain ⟨h2k, h3k⟩ := kM_bounds M
  have hall : ∑ d ∈ (Icc 1 (2 * k)).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      (k : ℝ) ^ 2 := by exact_mod_cast sum_nuO_totient k
  rw [sum_odd_split _ (show M ≤ 2 * k by omega)] at hall
  have hhigh : ∑ d ∈ (Icc (M + 1) (2 * k)).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      PhiO (2 * k) - PhiO M := by
    rw [PhiO, PhiO, sum_odd_split _ (show M ≤ 2 * k by omega), add_sub_cancel_left]
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdI, hodd⟩ := mem_filter.1 hd
    obtain ⟨a1, a2⟩ := mem_Icc.1 hdI
    rw [nuO_eq_one hodd (by omega) a2 h2k]; simp
  have hlow : ∑ d ∈ (Icc 1 M).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      ∑ d ∈ (Icc 1 M).filter Odd, ((nd2 M k d * d.totient : ℕ) : ℝ) +
        ∑ d ∈ (Icc 1 M).filter Odd,
          (if M < 2 * d ∧ 5 * d ≤ 2 * k - 1 then (d.totient : ℝ) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdI, hodd⟩ := mem_filter.1 hd
    obtain ⟨a1, a2⟩ := mem_Icc.1 hdI
    rw [nuO_eq_nd2 a1 a2 h2k]
    split_ifs <;> push_cast <;> ring
  have hwin : ∑ d ∈ (Icc 1 M).filter Odd,
      (if M < 2 * d ∧ 5 * d ≤ 2 * k - 1 then (d.totient : ℝ) else 0) =
      PhiO ((2 * k - 1) / 5) - PhiO (M / 2) := by
    rw [PhiO, PhiO, sum_odd_split _ (show M / 2 ≤ (2 * k - 1) / 5 by omega),
      add_sub_cancel_left, ← sum_filter, filter_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc, Nat.odd_iff]
    omega
  rw [natDegree_gM2, Nat.cast_sum]
  linarith

/-! ### Asymptotics -/

lemma tendsto_div_of_abs_le (f : ℕ → ℕ) (L c : ℝ) (h : ∀ M, |(f M : ℝ) - L * M| ≤ c) :
    Tendsto (fun M : ℕ ↦ (f M : ℝ) / M) atTop (𝓝 L) := by
  have hc : Tendsto (fun M : ℕ ↦ c * (1 / (M : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_inv_M.const_mul c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hc
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.norm_eq_abs, show (f M : ℝ) / M - L = ((f M : ℝ) - L * M) / M by field_simp,
    abs_div, abs_of_pos hM', mul_one_div]
  exact div_le_div_of_nonneg_right (h M) hM'.le

lemma tendsto_PhiO_comp (f : ℕ → ℕ) (L : ℝ) (hf : Tendsto f atTop atTop)
    (hL : Tendsto (fun M : ℕ ↦ (f M : ℝ) / M) atTop (𝓝 L)) :
    Tendsto (fun M : ℕ ↦ PhiO (f M) / (M : ℝ) ^ 2) atTop (𝓝 (2 / π ^ 2 * L ^ 2)) := by
  refine ((tendsto_PhiO.comp hf).mul (hL.pow 2)).congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with M h1 h2
  have : (f M : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have : (M : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  simp only [Function.comp]
  field_simp

lemma tendsto_of_abs_le (f : ℕ → ℕ) {L c : ℝ} (hL : 0 < L) (h : ∀ M, |(f M : ℝ) - L * M| ≤ c) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro n
  obtain ⟨N, hN⟩ := exists_nat_gt ((n + c) / L)
  filter_upwards [eventually_ge_atTop N] with M hM
  have h1 := (abs_le.1 (h M)).1
  have h2 : (N : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : n + c < L * M := by
    rw [div_lt_iff₀ hL] at hN; nlinarith
  exact_mod_cast (show (n : ℝ) ≤ f M by linarith)

/-- `C_{σ*} = 9/4 − 811/(50π²)`. -/
noncomputable def Csig : ℝ := 9 / 4 - 811 / (50 * π ^ 2)

lemma tendsto_G2 : Tendsto (fun M : ℕ ↦ ((gM2 M (kM M)).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
    (𝓝 Csig) := by
  have hk : ∀ M, |((2 * kM M : ℕ) : ℝ) - 3 * M| ≤ 1 := fun M ↦ by
    obtain ⟨a, b⟩ := kM_bounds M
    rw [abs_le]; constructor
    · have : (3 * M : ℝ) ≤ 2 * kM M + 1 := by exact_mod_cast b
      push_cast; linarith
    · have : (2 * kM M : ℝ) ≤ 3 * M := by exact_mod_cast a
      push_cast; linarith
  have hw : ∀ M, |(((2 * kM M - 1) / 5 : ℕ) : ℝ) - 3 / 5 * M| ≤ 2 := fun M ↦ by
    obtain ⟨a, b⟩ := kM_bounds M
    have e1 := Nat.div_add_mod (2 * kM M - 1) 5
    have e2 := Nat.mod_lt (2 * kM M - 1) (show 0 < 5 by norm_num)
    have i1 : 5 * ((2 * kM M - 1) / 5) ≤ 3 * M := by omega
    have i2 : 3 * M ≤ 5 * ((2 * kM M - 1) / 5) + 6 := by omega
    have r1 : (5 * (((2 * kM M - 1) / 5 : ℕ) : ℝ)) ≤ 3 * M := by exact_mod_cast i1
    have r2 : (3 * M : ℝ) ≤ 5 * (((2 * kM M - 1) / 5 : ℕ) : ℝ) + 6 := by exact_mod_cast i2
    rw [abs_le]; constructor <;> linarith
  have hh : ∀ M, |((M / 2 : ℕ) : ℝ) - 1 / 2 * M| ≤ 1 := fun M ↦ by
    have i1 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
    have i2 : M ≤ 2 * (M / 2) + 1 := by omega
    have r1 : (2 * ((M / 2 : ℕ) : ℝ)) ≤ M := by exact_mod_cast i1
    have r2 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast i2
    rw [abs_le]; constructor <;> linarith
  have hid : ∀ M : ℕ, |((M : ℕ) : ℝ) - 1 * M| ≤ 0 := fun M ↦ by simp
  have t2k := tendsto_PhiO_comp _ 3 (tendsto_of_abs_le _ (by norm_num) hk)
    (tendsto_div_of_abs_le _ _ _ hk)
  have tM := tendsto_PhiO_comp (fun M ↦ M) 1 (tendsto_of_abs_le _ (by norm_num) hid)
    (tendsto_div_of_abs_le _ _ _ hid)
  have tw := tendsto_PhiO_comp _ (3 / 5) (tendsto_of_abs_le _ (by norm_num) hw)
    (tendsto_div_of_abs_le _ _ _ hw)
  have th := tendsto_PhiO_comp _ (1 / 2) (tendsto_of_abs_le _ (by norm_num) hh)
    (tendsto_div_of_abs_le _ _ _ hh)
  have hr := tendsto_kM_div
  have hlim := ((hr.pow 2).sub (t2k.sub tM)).sub (tw.sub th)
  have e : (3 / 2 : ℝ) ^ 2 - (2 / π ^ 2 * 3 ^ 2 - 2 / π ^ 2 * 1 ^ 2) -
      (2 / π ^ 2 * (3 / 5) ^ 2 - 2 / π ^ 2 * (1 / 2) ^ 2) = Csig := by
    have : π ^ 2 ≠ 0 := by positivity
    rw [Csig]; field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [natDegree_gM2_eq hM]
  field_simp

lemma tendsto_D2 : Tendsto (fun M : ℕ ↦ (D2 M (kM M) : ℝ) / (M : ℝ) ^ 2) atTop
    (𝓝 (29 / 4)) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hlim := ((((tendsto_const_nhds (x := (2 : ℝ))).add (hs.const_mul 3)).add
    (hr.const_mul 2)).add (hr.pow 2)).add ((hr.mul hs).const_mul 2)
  have e : 2 + 3 * 0 + 2 * (3 / 2) + (3 / 2 : ℝ) ^ 2 + 2 * (3 / 2 * 0) = 29 / 4 := by norm_num
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [D2]; push_cast; rw [choose_two_succ_real]
  field_simp
  ring

lemma tendsto_E2mD2 : Tendsto (fun M : ℕ ↦ ((E2 M (kM M) : ℝ) - D2 M (kM M)) / (M : ℝ) ^ 2)
    atTop (𝓝 3) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hlim := (((hr.const_mul 2).add ((hr.mul hs).const_mul 2)).add hs).add (hs.mul hs)
  have e : 2 * (3 / 2) + 2 * (3 / 2 * 0) + 0 + 0 * 0 = (3 : ℝ) := by norm_num
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [E2_eq]; push_cast
  field_simp
  ring

lemma Dp2_real {M : ℕ} (hM : 4 ≤ M) :
    (Dp2 M : ℝ) = D2 M (kM M) - (gM2 M (kM M)).natDegree := by
  have h := natDegree_gM2_eq hM
  have hle : (gM2 M (kM M)).natDegree ≤ D2 M (kM M) := by
    have h1 : PhiO M ≤ PhiO (2 * kM M) := by
      rw [PhiO, PhiO, sum_odd_split _ (show M ≤ 2 * kM M by have := kM_bounds M; omega)]
      have : 0 ≤ ∑ d ∈ (Icc (M + 1) (2 * kM M)).filter Odd, (d.totient : ℝ) :=
        sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    have h2 : PhiO (M / 2) ≤ PhiO ((2 * kM M - 1) / 5) := by
      rw [PhiO, PhiO, sum_odd_split _ (show M / 2 ≤ (2 * kM M - 1) / 5 by
        have := kM_bounds M; omega)]
      have : 0 ≤ ∑ d ∈ (Icc (M / 2 + 1) ((2 * kM M - 1) / 5)).filter Odd, (d.totient : ℝ) :=
        sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    have h3 : ((gM2 M (kM M)).natDegree : ℝ) ≤ (D2 M (kM M) : ℝ) := by
      rw [h, D2]; push_cast
      nlinarith [(Nat.cast_nonneg (kM M) : (0 : ℝ) ≤ kM M), (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
        (Nat.cast_nonneg ((kM M + 1).choose 2) : (0 : ℝ) ≤ _), choose_two_succ_real (kM M)]
    exact_mod_cast h3
  rw [Dp2, Nat.cast_sub hle]

lemma tendsto_Dp2 : Tendsto (fun M : ℕ ↦ (Dp2 M : ℝ) / (M : ℝ) ^ 2) atTop
    (𝓝 (29 / 4 - Csig)) := by
  refine (tendsto_D2.sub tendsto_G2).congr' ?_
  filter_upwards [eventually_ge_atTop 4] with M hM
  rw [Dp2_real hM]; ring

lemma tendsto_Dp2E : Tendsto (fun M : ℕ ↦ ((Dp2 M : ℝ) - E2 M (kM M)) / (M : ℝ) ^ 2) atTop
    (𝓝 (-(3 + Csig))) := by
  refine (tendsto_E2mD2.add tendsto_G2).neg.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with M hM
  rw [Dp2_real hM]; ring

/-- The error term `(c_M + log (1024(M+1)) + log B + log 32)/M² → 0` at `δ = 2`. -/
noncomputable def errM2 (B : ℝ) (M : ℕ) : ℝ :=
  (cM2 M + log (1024 * (M + 1)) + log B + log 32) / (M : ℝ) ^ 2

lemma tendsto_errM2 (B : ℝ) : Tendsto (fun M ↦ errM2 B M) atTop (𝓝 0) := by
  have h0 := tendsto_errM B
  have hs := tendsto_inv_M
  have hlog : Tendsto (fun M : ℕ ↦ log M / M) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun M : ℕ ↦ (cM2 M - cM M) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have hr := tendsto_kM_div
    have := ((hs.add hlog).const_mul 4).sub ((hr.mul (hs.add hlog)).const_mul 2)
    rw [add_zero, mul_zero, mul_zero, mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [cM, cM2]; field_simp
  have := h0.add h1
  rw [add_zero] at this
  refine this.congr fun M ↦ ?_
  rw [errM, errM2]; ring

/-- **Theorem 252** of v239: for every integer `b` with `|b| ≥ 2`, Cohen's
`σ*(1/b) = 2 Σ_{n ≥ 1} (−1)ⁿ b^{−n²}/(1/b; 1/b²)_n` is irrational and its irrationality exponent
is at most `1025π²/(525π² − 1622) = 2.8420…`.

[formalises: v239 Theorem 252]

Both signs of `b` (v239 states `b ≥ 2`; `b ≤ −2` is v243's extension). `IrrExpLe ξ m` is
`μ(ξ) ≤ m` in the form `|ξ − p/q| ≥ q^{−(m+ε)}` for all large `q`. -/
theorem theorem252 (b : ℤ) (hb : 2 ≤ |b|) :
    Irrational (sigmaStar (b : ℝ)⁻¹) ∧
      IrrExpLe (sigmaStar (b : ℝ)⁻¹) (1025 * π ^ 2 / (525 * π ^ 2 - 1622)) := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hx : |x| ≤ 1 / 2 := xb_le hb
  set B : ℝ := |(b : ℝ)| with hBdef
  have hBpos : 0 < B := absb_pos hb
  have hB2 : 2 ≤ B := by rw [hBdef, ← Int.cast_abs]; exact_mod_cast hb
  have hbx : (b : ℝ) * x = 1 := mul_inv_cancel₀ (abs_pos.1 hBpos)
  have hlogb : 0 < log B := log_pos (by linarith)
  set ξ := Gs (x ^ 2) x
  rw [sigmaStar_eq hx]
  classical
  set qS : ℕ → ℤ := fun M ↦ if h : 3 ≤ M then (perM2 hb h).choose else 0
  set pS : ℕ → ℤ := fun M ↦ if h : 3 ≤ M then (perM2 hb h).choose_spec.choose else 0
  have hspec : ∀ M (h : 3 ≤ M), (qS M : ℝ) * ξ - pS M ≠ 0 ∧
      |(qS M : ℝ)| ≤ 1024 * (M + 1) * exp (Dp2 M * log B + cM2 M) ∧
      |(qS M : ℝ) * ξ - pS M| ≤ 32 * exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B + cM2 M) ∧
      exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B - cM2 M) / 24 ≤ |(qS M : ℝ) * ξ - pS M| := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perM2 hb h).choose_spec.choose_spec
  set Q' : ℕ → ℤ := fun M ↦ -(b * qS M)
  set P' : ℕ → ℤ := fun M ↦ 2 * pS M
  have hLeq : ∀ M, (Q' M : ℝ) * (-2 * x * ξ) - P' M = 2 * ((qS M : ℝ) * ξ - pS M) := by
    intro M; simp only [Q', P']; push_cast
    linear_combination (2 * (qS M : ℝ) * ξ) * hbx
  set α : ℝ := 29 / 4 - Csig
  set β : ℝ := 3 + Csig
  have hπ : 9 < π ^ 2 := by nlinarith [pi_gt_three]
  have hπ0 : 0 < π ^ 2 := by positivity
  have hC : 811 / (50 * π ^ 2) < 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hα : 0 ≤ α := by
    simp only [α, Csig]; have : 0 < 811 / (50 * π ^ 2) := by positivity
    linarith
  have hβ : 0 < β := by simp only [β, Csig]; linarith
  have hμ : 1 + α / β = 1025 * π ^ 2 / (525 * π ^ 2 - 1622) := by
    have h1 : 525 * π ^ 2 - 1622 ≠ 0 := by nlinarith
    have hβ' : β = (525 * π ^ 2 - 1622) / (100 * π ^ 2) := by
      simp only [β, Csig]; field_simp; ring
    have hαβ : α + β = 41 / 4 := by simp only [α, β]; ring
    rw [show 1 + α / β = (α + β) / β by field_simp [hβ.ne']; ring, hαβ, hβ']
    field_simp; ring
  rw [← hμ]
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log B
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hlogb
  have hapos : ∀ M, 3 ≤ M → 0 < a M := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    simp only [a]; positivity
  have hmul : ∀ M, 3 ≤ M → ∀ u e : ℝ,
      a M * (u / (M : ℝ) ^ 2 + e / log B) = u * log B + e * (M : ℝ) ^ 2 := by
    intro M hM u e
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [a]; field_simp
  have herr := tendsto_errM2 B
  have hM2 : ∀ M : ℕ, 3 ≤ M → (M : ℝ) ^ 2 ≠ 0 := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    positivity
  have hl1024 : ∀ M : ℕ, 0 ≤ log (1024 * ((M : ℝ) + 1)) := fun M ↦ log_nonneg (by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith)
  refine criterion (P := P') (Q := Q') ha hα hβ ?_ ?_ ?_ ?_ ?_
  · -- `a_{M+1} ≤ (1 + ε) a_M`
    intro ε hε
    have h1 : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add tendsto_inv_M).pow 2
    rw [add_zero, one_pow] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [a]; push_cast
    have e : ((M : ℝ) + 1) ^ 2 = (1 + 1 / (M : ℝ)) ^ 2 * (M : ℝ) ^ 2 := by field_simp
    rw [e]
    have : 0 < (M : ℝ) ^ 2 * log B := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 3] with M hM
    rw [hLeq]; exact mul_ne_zero two_ne_zero (hspec M hM).1
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (Dp2 M : ℝ) / (M : ℝ) ^ 2 + errM2 B M / log B) atTop
        (𝓝 (α + 0 / log B)) := tendsto_Dp2.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, hq, -, -⟩ := hspec M hM
    have hkey := hmul M hM (Dp2 M) (errM2 B M)
    have hle : (Dp2 M : ℝ) * log B + errM2 B M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    calc |(Q' M : ℝ)| = B * |(qS M : ℝ)| := by
          simp only [Q']; push_cast; rw [abs_neg, abs_mul]
      _ ≤ B * (1024 * (M + 1) * exp (Dp2 M * log B + cM2 M)) := by gcongr
      _ = exp (log B + log (1024 * (M + 1)) + (Dp2 M * log B + cM2 M)) := by
          rw [show log B + log (1024 * ((M : ℝ) + 1)) + (Dp2 M * log B + cM2 M) =
              (Dp2 M * log B + cM2 M) + log (B * (1024 * ((M : ℝ) + 1))) by
                rw [log_mul hBpos.ne' (by positivity)]; ring,
            Real.exp_add (Dp2 M * log B + cM2 M), Real.exp_log (by positivity)]
          ring
      _ ≤ exp ((Dp2 M : ℝ) * log B + errM2 B M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp, errM2, div_mul_cancel₀ _ (hM2 M hM)]
          have : 0 ≤ log (32 : ℝ) := log_nonneg (by norm_num)
          linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp2 M : ℝ) - E2 M (kM M)) / (M : ℝ) ^ 2 + errM2 B M / log B)
        atTop (𝓝 (-β + 0 / log B)) := tendsto_Dp2E.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((Dp2 M : ℝ) - E2 M (kM M)) (errM2 B M)
    have hle : ((Dp2 M : ℝ) - E2 M (kM M)) * log B + errM2 B M * (M : ℝ) ^ 2 ≤
        -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    rw [hLeq, abs_mul, abs_two]
    calc 2 * |(qS M : ℝ) * ξ - pS M|
        ≤ 2 * (32 * exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B + cM2 M)) := by gcongr
      _ = exp (log 64 + (((Dp2 M : ℝ) - E2 M (kM M)) * log B + cM2 M)) := by
          rw [Real.exp_add (log 64), Real.exp_log (by norm_num)]; ring
      _ ≤ exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B + errM2 B M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp, errM2, div_mul_cancel₀ _ (hM2 M hM)]
          have : log (64 : ℝ) = log 32 + log 2 := by
            rw [← log_mul (by norm_num) (by norm_num)]; norm_num
          have : log (2 : ℝ) ≤ log B := log_le_log (by norm_num) hB2
          have := hl1024 M
          linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp2 M : ℝ) - E2 M (kM M)) / (M : ℝ) ^ 2 + -errM2 B M / log B)
        atTop (𝓝 (-β + -0 / log B)) := tendsto_Dp2E.add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((Dp2 M : ℝ) - E2 M (kM M)) (-errM2 B M)
    have hle : -((β + ε) * a M) ≤
        ((Dp2 M : ℝ) - E2 M (kM M)) * log B + -errM2 B M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    rw [hLeq, abs_mul, abs_two]
    refine le_trans ?_ (le_trans hLl (by linarith [abs_nonneg ((qS M : ℝ) * ξ - pS M)]))
    calc exp (-((β + ε) * a M))
        ≤ exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B + -errM2 B M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log 24 + (((Dp2 M : ℝ) - E2 M (kM M)) * log B - cM2 M)) := by
          rw [Real.exp_le_exp, errM2, neg_mul, div_mul_cancel₀ _ (hM2 M hM)]
          have : 0 ≤ log B := hlogb.le
          have : log (24 : ℝ) ≤ log 32 := log_le_log (by norm_num) (by norm_num)
          have := hl1024 M
          linarith
      _ = exp (((Dp2 M : ℝ) - E2 M (kM M)) * log B - cM2 M) / 24 := by
          rw [Real.exp_add (-log 24), Real.exp_neg, Real.exp_log (by norm_num)]; ring

end MockTheta.V239
