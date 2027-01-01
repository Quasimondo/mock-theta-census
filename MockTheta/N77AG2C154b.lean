module

public import MockTheta.N77AG2Pair
import Mathlib.Tactic

/-!
# v285 Corollary 154 (2) and the whole Corollary 154

The two-term asymptotic of `g(n)` (`n77_ag2_g_two`), its second form with the phase
`ψ(√n) = √(Vn) + 3π/8 − κ_g/√n`, and the sign pattern: natural density `1` of `g(n)g(n+1) < 0`
(with the bound `O(√N)` for the exceptions), the location `s_m + Δ_g + O(1/m)` of the sign
changes of `(−1)ⁿg(n)`, the three-consecutive lemma, and the same-sign pairs at
`⌊s_m + Δ_g⌋` (`n77_ag2_C154b`); with Corollary 154 (1) (`n77_ag1_C154a`) the whole corollary
(`n77_ag2_C154`).
-/

@[expose] public section

open Real Set Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N71 MockTheta.V224

lemma n77_ag2_g_eq {n : ℕ} (hn : 1 ≤ n) :
    (zf_g n : ℝ) = (-1) ^ n * n77_ag2_A n * n77_ag2_u n := by
  have hA := n77_ag2_A_pos hn
  rw [n77_ag2_u]; field_simp
  have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [this, mul_one]

/-- `g(n)g(n+1) = −A(n)A(n+1)u(n)u(n+1)`. -/
lemma n77_ag2_gg {n : ℕ} (hn : 1 ≤ n) :
    (zf_g n : ℝ) * zf_g (n + 1) =
      -(n77_ag2_A n * n77_ag2_A (n + 1)) * (n77_ag2_u n * n77_ag2_u (n + 1)) := by
  rw [n77_ag2_g_eq hn, n77_ag2_g_eq (by omega : 1 ≤ n + 1), pow_succ]
  have hsq : ((-1 : ℝ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; simp
  linear_combination (-(n77_ag2_A n * n77_ag2_A (n + 1)) * (n77_ag2_u n * n77_ag2_u (n + 1))) *
    hsq

lemma n77_ag2_gg_neg_iff {n : ℕ} (hn : 1 ≤ n) :
    (zf_g n : ℝ) * zf_g (n + 1) < 0 ↔ 0 < n77_ag2_u n * n77_ag2_u (n + 1) := by
  have h := mul_pos (n77_ag2_A_pos hn) (n77_ag2_A_pos (by omega : 1 ≤ n + 1))
  rw [n77_ag2_gg hn, neg_mul]
  constructor
  · intro h1; by_contra h2; push Not at h2; nlinarith
  · intro h1; nlinarith

lemma n77_ag2_gg_pos_iff {n : ℕ} (hn : 1 ≤ n) :
    0 < (zf_g n : ℝ) * zf_g (n + 1) ↔ n77_ag2_u n * n77_ag2_u (n + 1) < 0 := by
  have h := mul_pos (n77_ag2_A_pos hn) (n77_ag2_A_pos (by omega : 1 ≤ n + 1))
  rw [n77_ag2_gg hn, neg_mul]
  constructor
  · intro h1; by_contra h2; push Not at h2; nlinarith
  · intro h1; nlinarith

/-- `D_m ≥ (m − 1)²`. -/
lemma n77_ag2_D_ge_sq {m : ℕ} (hm : 1 ≤ m) : ((m : ℝ) - 1) ^ 2 ≤ n77_ag2_D m := by
  have hV := n71_c_V_bounds
  have hV0 := n71_f_Vpos
  have hd := n77_ab2_Delta_bounds
  have hp := Real.pi_gt_three
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : ((m : ℝ) - 1) ^ 2 ≤ ((m : ℝ) - 3 / 8) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (5 / 8 : ℝ) ^ 2 ≤ ((m : ℝ) - 3 / 8) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h3 : 8 * ((m : ℝ) - 3 / 8) ^ 2 ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / Vcl := by
    rw [le_div_iff₀ hV0]
    have h8 : 8 * Vcl ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg ((m : ℝ) - 3 / 8))]
  unfold n77_ag2_D; nlinarith

/-- At most five naturals in `[D − 2, D + 2]`. -/
lemma n77_ag2_card_five (D : ℝ) (N : ℕ) :
    ((Finset.range N).filter (fun n : ℕ ↦ D - 2 ≤ n ∧ (n : ℝ) ≤ D + 2)).card ≤ 5 := by
  set a := ⌈D - 2⌉₊
  have hsub : (Finset.range N).filter (fun n : ℕ ↦ D - 2 ≤ n ∧ (n : ℝ) ≤ D + 2) ⊆
      Finset.Icc a (a + 4) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_Icc]
    refine ⟨Nat.ceil_le.2 hn.2.1, ?_⟩
    have h1 : D - 2 ≤ a := Nat.le_ceil _
    have : (n : ℝ) ≤ a + 4 := by linarith [hn.2.2]
    exact_mod_cast this
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]; omega

/-- **Density**: `#{n < N : g(n)g(n+1) ≥ 0} ≤ C(√N + 1)`. -/
theorem n77_ag2_density : ∃ C : ℝ, ∀ N : ℕ,
    (((Finset.range N).filter (fun n ↦ ¬ ((zf_g n : ℝ) * zf_g (n + 1) < 0))).card : ℝ) ≤
      C * (√(N : ℝ) + 1) := by
  obtain ⟨K, N₀, hN₀, hu⟩ := n77_ag2_u_approx
  obtain ⟨Cl, Nl, hloc⟩ := n77_ag2_loc n77_ag2_u K N₀ hu
  set N₂ := max (max Nl N₀) (⌈Cl ^ 2⌉₊ + 1)
  refine ⟨N₂ + 25, fun N ↦ ?_⟩
  set S := (Finset.range N).filter (fun n ↦ ¬ ((zf_g n : ℝ) * zf_g (n + 1) < 0))
  set M := ⌊√((N : ℝ) + 2)⌋₊ + 2
  set T : ℕ → Finset ℕ := fun m ↦
    (Finset.range N).filter (fun n : ℕ ↦ n77_ag2_D m - 2 ≤ n ∧ (n : ℝ) ≤ n77_ag2_D m + 2)
  have hsub : S ⊆ Finset.range N₂ ∪ (Finset.range M).biUnion T := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_union]
    by_cases hn2 : n < N₂
    · left; exact Finset.mem_range.2 hn2
    right
    push Not at hn2
    have hnl : Nl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn2
    have hn1 : 1 ≤ n := le_trans hN₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      hn2)
    have hnC : Cl ^ 2 < n := by
      have := Nat.le_ceil (Cl ^ 2)
      have h2 : (⌈Cl ^ 2⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn2
      linarith
    have huu : n77_ag2_u n * n77_ag2_u (n + 1) ≤ 0 := by
      by_contra h; push Not at h; exact hn.2 ((n77_ag2_gg_neg_iff hn1).2 h)
    obtain ⟨m, hm1, hl, hr⟩ := hloc n hnl huu
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hCs : Cl / √(n : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 h0)]
      rcases le_or_gt Cl 0 with h | h
      · linarith [Real.sqrt_nonneg (n : ℝ)]
      · exact Real.le_sqrt_of_sq_le hnC.le
    have hDm := n77_ag2_D_ge_sq hm1
    have hnN : (n : ℝ) < N := by exact_mod_cast hn.1
    rw [Finset.mem_biUnion]
    refine ⟨m, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hsq : ((m : ℝ) - 1) ^ 2 ≤ N + 2 := by linarith
      have h1 : (m : ℝ) - 1 ≤ √((N : ℝ) + 2) := Real.le_sqrt_of_sq_le hsq
      have h2 : √((N : ℝ) + 2) < ⌊√((N : ℝ) + 2)⌋₊ + 1 := Nat.lt_floor_add_one _
      have : (m : ℝ) < M := by simp only [M]; push_cast; linarith
      exact_mod_cast this
    · simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨hn.1, by linarith, by linarith⟩
  have hcard : (S.card : ℝ) ≤ N₂ + 5 * M := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.range N₂) ((Finset.range M).biUnion T)
    have h3 : ((Finset.range M).biUnion T).card ≤ 5 * M := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ m ∈ Finset.range M, (T m).card ≤ ∑ _m ∈ Finset.range M, 5 :=
            Finset.sum_le_sum fun m _ ↦ n77_ag2_card_five _ N
        _ = 5 * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    rw [Finset.card_range] at h2
    have : S.card ≤ N₂ + 5 * M := by omega
    exact_mod_cast this
  have hM : (M : ℝ) ≤ √(N : ℝ) + 4 := by
    simp only [M]; push_cast
    have h1 : (⌊√((N : ℝ) + 2)⌋₊ : ℝ) ≤ √((N : ℝ) + 2) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : √((N : ℝ) + 2) ≤ √(N : ℝ) + 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N), Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hN₂ : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ √(N : ℝ) := Real.sqrt_nonneg _
  calc (S.card : ℝ) ≤ N₂ + 5 * M := hcard
    _ ≤ N₂ + 5 * (√(N : ℝ) + 4) := by gcongr
    _ ≤ (N₂ + 25) * (√(N : ℝ) + 1) := by nlinarith

/-- **Natural density `1`** of `{n : g(n)g(n+1) < 0}`. -/
theorem n77_ag2_density_one : Tendsto (fun N : ℕ ↦
    (((Finset.range N).filter (fun n ↦ (zf_g n : ℝ) * zf_g (n + 1) < 0)).card : ℝ) / N)
    atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := n77_ag2_density
  set bad : ℕ → ℝ := fun N ↦
    (((Finset.range N).filter (fun n ↦ ¬ ((zf_g n : ℝ) * zf_g (n + 1) < 0))).card : ℝ)
  have hsplit : ∀ N : ℕ, 1 ≤ N →
      (((Finset.range N).filter (fun n ↦ (zf_g n : ℝ) * zf_g (n + 1) < 0)).card : ℝ) / N =
        1 - bad N / N := by
    intro N hN
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range N) (fun n ↦ (zf_g n : ℝ) * zf_g (n + 1) < 0)
    rw [Finset.card_range] at h
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [bad]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN0.ne']
    exact_mod_cast h
  have hlim0 : Tendsto (fun N : ℕ ↦ C * ((√(N : ℝ))⁻¹ + (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add h2).const_mul C
  have hbad : Tendsto (fun N : ℕ ↦ bad N / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
    · exact Eventually.of_forall fun N ↦ by positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
      have e : C * ((√(N : ℝ))⁻¹ + (N : ℝ)⁻¹) = C * (√(N : ℝ) + 1) / N := by
        field_simp
        linear_combination (-C) * Real.mul_self_sqrt hN0.le
      rw [e]
      exact div_le_div_of_nonneg_right (hC N) hN0.le
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hsplit N hN).symm

/-- **Location of the sign changes of `(−1)ⁿg(n)`**: if `g(n)g(n+1) ≥ 0` (`n ≥ N`), then
`n − C/m ≤ s_m + Δ_g ≤ n + 1 + C/m` for some `m ≥ 1`. -/
theorem n77_ag2_changes : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (zf_g n : ℝ) * zf_g (n + 1) →
    ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) - C / m ≤ n77_ag2_D m ∧ n77_ag2_D m ≤ n + 1 + C / m := by
  obtain ⟨K, N₀, hN₀, hu⟩ := n77_ag2_u_approx
  obtain ⟨Cl, Nl, hloc⟩ := n77_ag2_loc n77_ag2_u K N₀ hu
  refine ⟨3 * |Cl|, max (max Nl N₀) (⌈Cl ^ 2⌉₊ + 1), fun n hn hgg ↦ ?_⟩
  have hnl : Nl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans hN₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hnC : Cl ^ 2 < n := by
    have := Nat.le_ceil (Cl ^ 2)
    have h2 : (⌈Cl ^ 2⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have huu : n77_ag2_u n * n77_ag2_u (n + 1) ≤ 0 := by
    by_contra h; push Not at h
    have := (n77_ag2_gg_pos_iff hn1).1 (lt_of_le_of_ne hgg ?_)
    · linarith
    · intro h0
      have h1 := (n77_ag2_gg_neg_iff hn1).2 h
      linarith
  obtain ⟨m, hm1, hl, hr⟩ := hloc n hnl huu
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have hCs : |Cl| / √(n : ℝ) ≤ 1 := by
    rw [div_le_one hs0]
    exact Real.abs_le_sqrt hnC.le
  have hCl : Cl / √(n : ℝ) ≤ |Cl| / √(n : ℝ) := by gcongr; exact le_abs_self Cl
  -- `m ≤ 3√n`
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hDm := n77_ag2_D_ge_sq hm1
  have hmn : (m : ℝ) ≤ 3 * √(n : ℝ) := by
    have hsq : ((m : ℝ) - 1) ^ 2 ≤ 3 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have h1 : (m : ℝ) - 1 ≤ √(3 * (n : ℝ)) := Real.le_sqrt_of_sq_le hsq
    have h2 : √(3 * (n : ℝ)) ≤ 2 * √(n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this hs0.le
    have h3 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
    linarith
  have hconv : |Cl| / √(n : ℝ) ≤ 3 * |Cl| / m := by
    rw [div_le_div_iff₀ hs0 hm0]
    nlinarith [abs_nonneg Cl]
  exact ⟨m, hm1, by linarith, by linarith⟩

/-- **Same-sign pairs at `⌊s_m + Δ_g⌋`**: for `m ≥ M₀` with `s_m + Δ_g` at distance `> 0.11`
from `ℤ`, `g(n)g(n+1) > 0` for `n = ⌊s_m + Δ_g⌋`. -/
theorem n77_ag2_same_sign : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (∀ k : ℤ, 0.11 < |n77_ag2_D m - k|) →
    0 < (zf_g ⌊n77_ag2_D m⌋₊ : ℝ) * zf_g (⌊n77_ag2_D m⌋₊ + 1) := by
  obtain ⟨K, N₀, hN₀, hu⟩ := n77_ag2_u_approx
  obtain ⟨M₀, hM⟩ := n77_ag2_pair n77_ag2_u K N₀ hu
  refine ⟨max M₀ 2, fun m hm hd ↦ ?_⟩
  have hm2 : 2 ≤ m := le_of_max_le_right hm
  have hD : (m : ℝ) ≤ n77_ag2_D m := n77_ag2_D_ge_m (by omega)
  have hn1 : 1 ≤ ⌊n77_ag2_D m⌋₊ := by
    refine Nat.le_floor ?_
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    push_cast; linarith
  exact (n77_ag2_gg_pos_iff hn1).2 (hM m (le_of_max_le_left hm) hd)

/-- **Infinitely many same-sign pairs**. -/
theorem n77_ag2_inf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < (zf_g n : ℝ) * zf_g (n + 1) := by
  intro N
  obtain ⟨M₀, hM⟩ := n77_ag2_same_sign
  set m := max M₀ (N + 1)
  have hm1 : M₀ ≤ m := le_max_left _ _
  have hm2 : N + 1 ≤ m := le_max_right _ _
  obtain ⟨i, -, hi⟩ := n77_ag2_three m
  refine ⟨⌊n77_ag2_D (m + i)⌋₊, ?_, hM (m + i) (by omega) hi⟩
  have hD : ((m + i : ℕ) : ℝ) ≤ n77_ag2_D (m + i) := n77_ag2_D_ge_m (by omega)
  refine Nat.le_floor ?_
  have : (N : ℝ) + 1 ≤ ((m + i : ℕ) : ℝ) := by
    have : N + 1 ≤ m + i := by omega
    exact_mod_cast this
  linarith

/-- **v285 Corollary 154 (2)**: with `C₀ = (V/(6π²))^{1/4}`, `A(n) = C₀n^{−3/4}e^{√(Vn)}`,
`κ_g = 17√(3V)/432 − 3/(16√V)`, `Δ_g = 2κ_g/√V`, `s_m = π²(m − 3/8)²/V`:
`g(n) = (−1)ⁿA(n)[(1 + κ_g/√n)sin(√(Vn) + 3π/8) − (κ_g/√n)cos(√(Vn) + 3π/8) + O(1/n)]`, the
bracket is `(1 + κ_g/√n)sin(√(Vn) + 3π/8 − κ_g/√n) + O(1/n)`; `g(n)g(n+1) < 0` on a set of natural
density `1`; the sign changes of `(−1)ⁿg(n)` lie at `s_m + Δ_g + O(1/m)`; among three
consecutive `m` one has `dist(s_m + Δ_g, ℤ) > 0.11`, and then (for large `m`)
`g(n)g(n+1) > 0` at `n = ⌊s_m + Δ_g⌋`; so there are infinitely many same-sign pairs.

Scope: `g = zf_g`, `A = n77_ag2_A`, the first bracket `n77_ag2_br`, `κ_g = n77_ab2_kappa`,
`s_m + Δ_g = n77_ag2_D m`; the `O(1/n)` is written as `O(n^{−7/4}e^{√(Vn)})` outside the bracket;
density `1` is the limit of the proportion of `n < N` (with the bound `C(√N + 1)` for the
exceptions); "the sign changes lie at `s_m + Δ_g + O(1/m)`" is: `g(n)g(n+1) ≥ 0` implies
`n − C/m ≤ s_m + Δ_g ≤ n + 1 + C/m` for some `m ≥ 1`.
[formalises: v285 Corollary 154 (2)] -/
theorem n77_ag2_C154b :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * n77_ag2_br n)| ≤
        K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n)))) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * ((1 + n77_ab2_kappa / √(n : ℝ)) *
        Real.sin (√(Vcl * n) + 3 * π / 8 - n77_ab2_kappa / √(n : ℝ))))| ≤
        K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n)))) ∧
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun n ↦ (zf_g n : ℝ) * zf_g (n + 1) < 0)).card : ℝ) / N)
      atTop (𝓝 1) ∧
    (∃ C : ℝ, ∀ N : ℕ,
      (((Finset.range N).filter (fun n ↦ ¬ ((zf_g n : ℝ) * zf_g (n + 1) < 0))).card : ℝ) ≤
        C * (√(N : ℝ) + 1)) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (zf_g n : ℝ) * zf_g (n + 1) →
      ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) - C / m ≤ n77_ag2_D m ∧ n77_ag2_D m ≤ n + 1 + C / m) ∧
    (∀ m : ℕ, ∃ i < 3, ∀ k : ℤ, 0.11 < |n77_ag2_D (m + i) - k|) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (∀ k : ℤ, 0.11 < |n77_ag2_D m - k|) →
      0 < (zf_g ⌊n77_ag2_D m⌋₊ : ℝ) * zf_g (⌊n77_ag2_D m⌋₊ + 1)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < (zf_g n : ℝ) * zf_g (n + 1)) := by
  refine ⟨n77_ag2_g_two, ?_, n77_ag2_density_one, n77_ag2_density, n77_ag2_changes,
    n77_ag2_three, n77_ag2_same_sign, n77_ag2_inf⟩
  obtain ⟨K, N, h⟩ := n77_ag2_g_two
  have hk := n77_ag2_kappa_abs
  refine ⟨K + 3 * n77_ab2_kappa ^ 2 * n77_ag2_C0, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hg := h n (le_of_max_le_left hn)
  set ε := n77_ab2_kappa / √(n : ℝ)
  have hε : |ε| ≤ 1 := by
    simp only [ε]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 h0), div_le_one (Real.sqrt_pos.2 h0)]
    have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
    linarith
  have ht := n77_ag2_trig (√(Vcl * n) + 3 * π / 8) ε hε
  have hε2 : ε ^ 2 = n77_ab2_kappa ^ 2 / n := by
    simp only [ε]; rw [div_pow, Real.sq_sqrt h0.le]
  have hA := n77_ag2_A_pos hn1
  have hdiff : |(-1) ^ n * (n77_ag2_A n * n77_ag2_br n) -
      (-1) ^ n * (n77_ag2_A n * ((1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8 - ε)))| ≤
        3 * n77_ab2_kappa ^ 2 * n77_ag2_C0 * ((n : ℝ) ^ (-(7 / 4 : ℝ)) *
          Real.exp (√(Vcl * n))) := by
    rw [← mul_sub, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_pos hA, abs_sub_comm]
    have hbr : n77_ag2_br n = (1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8) -
        ε * Real.cos (√(Vcl * n) + 3 * π / 8) := rfl
    rw [hbr]
    have hsc : (n : ℝ) ^ (-(7 / 4 : ℝ)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) / n := by
      rw [show (-(3 / 4 : ℝ)) = -(7 / 4) + 1 by norm_num, Real.rpow_add_one h0.ne']; field_simp
    calc n77_ag2_A n * |(1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8 - ε) -
          ((1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8) -
            ε * Real.cos (√(Vcl * n) + 3 * π / 8))|
        ≤ n77_ag2_A n * (3 * ε ^ 2) := by gcongr
      _ = _ := by rw [hε2, hsc, n77_ag2_A]; field_simp
  have := abs_sub_le (zf_g n : ℝ) ((-1) ^ n * (n77_ag2_A n * n77_ag2_br n))
    ((-1) ^ n * (n77_ag2_A n * ((1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8 - ε))))
  linarith

/-- **v285 Corollary 154** (both parts): (1) as `n77_ag1_C154a`, (2) as `n77_ag2_C154b`.

Scope: as `n77_ag1_C154a` and `n77_ag2_C154b`.
[formalises: v285 Corollary 154] -/
theorem n77_ag2_C154 :
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n77_ag1_Yg n ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n77_ag1_Yg n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        n77_ag1_Yg n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)))) ∧
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * n77_ag2_br n)| ≤
        K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n)))) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * ((1 + n77_ab2_kappa / √(n : ℝ)) *
        Real.sin (√(Vcl * n) + 3 * π / 8 - n77_ab2_kappa / √(n : ℝ))))| ≤
        K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n)))) ∧
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun n ↦ (zf_g n : ℝ) * zf_g (n + 1) < 0)).card : ℝ) / N)
      atTop (𝓝 1) ∧
    (∃ C : ℝ, ∀ N : ℕ,
      (((Finset.range N).filter (fun n ↦ ¬ ((zf_g n : ℝ) * zf_g (n + 1) < 0))).card : ℝ) ≤
        C * (√(N : ℝ) + 1)) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (zf_g n : ℝ) * zf_g (n + 1) →
      ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) - C / m ≤ n77_ag2_D m ∧ n77_ag2_D m ≤ n + 1 + C / m) ∧
    (∀ m : ℕ, ∃ i < 3, ∀ k : ℤ, 0.11 < |n77_ag2_D (m + i) - k|) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (∀ k : ℤ, 0.11 < |n77_ag2_D m - k|) →
      0 < (zf_g ⌊n77_ag2_D m⌋₊ : ℝ) * zf_g (⌊n77_ag2_D m⌋₊ + 1)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < (zf_g n : ℝ) * zf_g (n + 1))) :=
  ⟨n77_ag1_C154a, n77_ag2_C154b⟩

end MockTheta.N77
