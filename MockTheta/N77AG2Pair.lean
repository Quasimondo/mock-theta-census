module

public import MockTheta.N77AG2Sign
import Mathlib.Tactic

/-!
# Same-sign pairs at `⌊D_m⌋`

`n77_ag2_pair`: for a sequence `u` with `|u(n) − (1 + κ_g/√n)sin ψ(√n)| ≤ K/n` (`n ≥ N₀`), if `m`
is large and `D_m = s_m + Δ_g` is at distance `> 0.11` from `ℤ`, then with `n = ⌊D_m⌋`,
`ψ(√n) ∈ [(m − 1)π + c/√n, mπ − c/√n]` and `ψ(√(n+1)) ∈ [mπ + c/√n, (m + 1)π − c/√n]`, so
`u(n)u(n+1) < 0`.
-/

@[expose] public section

open Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N71

/-- `7/8 ≤ 1 + κ_g/y` for `y ≥ 1`. -/
lemma n77_ag2_one_add_kappa {y : ℝ} (hy : 1 ≤ y) : 7 / 8 ≤ 1 + n77_ab2_kappa / y := by
  have : |n77_ab2_kappa / y| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < y by linarith), div_le_iff₀ (by linarith)]
    nlinarith [n77_ag2_kappa_abs, abs_nonneg n77_ab2_kappa]
  linarith [(abs_le.1 this).1]

/-- From `σ sin θ ≥ δ` to `σu > 0`: `|u − (1 + κ_g/y)sin θ| ≤ e` with `(7/8)δ > e`, `|σ| = 1`. -/
lemma n77_ag2_pos_of {σ u θ y δ e : ℝ} (hσ : |σ| = 1) (hy : 1 ≤ y) (hδ : 0 ≤ δ)
    (hs : δ ≤ σ * Real.sin θ) (hu : |u - (1 + n77_ab2_kappa / y) * Real.sin θ| ≤ e)
    (he : e < 7 / 8 * δ) : 0 < σ * u := by
  have h' : |σ * u - (1 + n77_ab2_kappa / y) * (σ * Real.sin θ)| ≤ e := by
    rw [show σ * u - (1 + n77_ab2_kappa / y) * (σ * Real.sin θ) =
      σ * (u - (1 + n77_ab2_kappa / y) * Real.sin θ) by ring, abs_mul, hσ, one_mul]
    exact hu
  have h1 := n77_ag2_one_add_kappa hy
  have hl : 7 / 8 * δ ≤ (1 + n77_ab2_kappa / y) * (σ * Real.sin θ) :=
    mul_le_mul h1 hs hδ (by linarith)
  linarith [(abs_le.1 h').1]

-- the proof has many elementary steps, so it needs more than the default heartbeats
set_option maxHeartbeats 1000000 in
/-- **Same-sign pairs**: for `m ≥ M₀` with `D_m` at distance `> 0.11` from `ℤ`,
`u(⌊D_m⌋)u(⌊D_m⌋ + 1) < 0`. -/
theorem n77_ag2_pair (u : ℕ → ℝ) (K : ℝ) (N₀ : ℕ)
    (hu : ∀ n : ℕ, N₀ ≤ n → |u n - (1 + n77_ab2_kappa / √(n : ℝ)) *
      Real.sin (n77_ag2_psi (√(n : ℝ)))| ≤ K / n) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (∀ k : ℤ, 0.11 < |n77_ag2_D m - k|) →
      u ⌊n77_ag2_D m⌋₊ * u (⌊n77_ag2_D m⌋₊ + 1) < 0 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set Z : ℝ := 400 * (|K| + 1)
  have hZ : 400 ≤ Z := by simp only [Z]; linarith [abs_nonneg K]
  set N₁ := max N₀ ⌈Z ^ 2⌉₊
  refine ⟨max 4 (N₁ + 1), fun m hm hdist ↦ ?_⟩
  have hm4 : 4 ≤ m := le_of_max_le_left hm
  have hmN : N₁ + 1 ≤ m := le_of_max_le_right hm
  have hm1 : 1 ≤ m := by omega
  set D := n77_ag2_D m
  have hDm : (m : ℝ) ≤ D := n77_ag2_D_ge_m hm1
  have hD4 : 4 ≤ D := le_trans (by exact_mod_cast hm4) hDm
  set n := ⌊D⌋₊
  have hn1 : (n : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hn2 : D < n + 1 := Nat.lt_floor_add_one D
  have hdn : 0.11 < D - n := by
    have := hdist n; push_cast at this; rwa [abs_of_nonneg (by linarith)] at this
  have hdn' : 0.11 < n + 1 - D := by
    have := hdist (n + 1); push_cast at this
    rw [abs_of_neg (by linarith)] at this; linarith
  have hnN : N₁ ≤ n := by
    have : (N₁ : ℝ) + 1 ≤ m := by exact_mod_cast hmN
    have : (N₁ : ℝ) < n + 1 := by linarith
    exact_mod_cast (show (N₁ : ℝ) ≤ n by
      have h := (show N₁ < n + 1 by exact_mod_cast this); exact_mod_cast Nat.lt_succ_iff.1 h)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnZ : Z ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hnN)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set z := √(n : ℝ)
  set z' := √((n : ℝ) + 1)
  set w := √D
  have hz2 : z ^ 2 = n := Real.sq_sqrt hn0
  have hz'2 : z' ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hw2 : w ^ 2 = D := Real.sq_sqrt (by linarith)
  have hzZ : Z ≤ z := Real.le_sqrt_of_sq_le hnZ
  have hzw : z < w := Real.sqrt_lt_sqrt hn0 (by linarith)
  have hwz' : w < z' := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hw2' : 2 ≤ w := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hD4
  have hz'w : z' ≤ 2 * w := by
    have : z' ^ 2 ≤ (2 * w) ^ 2 := by rw [hz'2, mul_pow, hw2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  have hF := n77_ag2_psi_D hm1
  have hw3 : 1 / (32 * w ^ 3) ≤ 1 / (128 * w) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : 4 ≤ w ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hF1, hF2⟩ := abs_le.1 hF
  -- `n`: `θ ∈ [(m − 1)π + d₁, mπ − d₁]`, `d₁ = 0.01/w`
  have hA1 : (w - z) * (2 * w) ≥ 0.11 := by
    have : (w - z) * (w + z) = D - n := by rw [← hz2, ← hw2]; ring
    nlinarith
  have hA2 : w - z ≤ 1 / 2 := by
    have : (w - z) * (w + z) = D - n := by rw [← hz2, ← hw2]; ring
    have hwz : 2 ≤ w + z := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    nlinarith
  have hs1 := n77_ag2_psi_sub (show 1 ≤ z by linarith) hzw.le
  have hθ1 : n77_ag2_psi z - m * π ≤ -(0.01 / w) := by
    have h55 : 0.055 / w ≤ w - z := by rw [div_le_iff₀ (by linarith)]; linarith
    have : 1 / (128 * w) = (1 / 128) / w := by field_simp
    have h1 : 1 / (128 * w) + 0.01 / w ≤ 0.055 / w / 2 := by
      rw [this, ← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hθ2 : -(π - 0.01 / w) ≤ n77_ag2_psi z - m * π := by
    have : 0.01 / w ≤ 0.005 := by rw [div_le_iff₀ (by linarith)]; linarith
    have : 1 / (128 * w) ≤ 1 / 128 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hsin1 := n77_ag2_sin_sign (y := n77_ag2_psi z) (d := 0.01 / w) ((m : ℤ) - 1)
    (by positivity) (by push_cast; linarith) (by push_cast; linarith)
  -- `n + 1`: `θ′ ∈ [mπ + d₂, (m + 1)π − d₂]`, `d₂ = 0.01/z′`
  have hB1 : (z' - w) * (2 * z') ≥ 0.11 := by
    have : (z' - w) * (z' + w) = n + 1 - D := by rw [← hz'2, ← hw2]; ring
    nlinarith
  have hB2 : z' - w ≤ 1 / 2 := by
    have : (z' - w) * (z' + w) = n + 1 - D := by rw [← hz'2, ← hw2]; ring
    nlinarith
  have hs2 := n77_ag2_psi_sub (show 1 ≤ w by linarith) hwz'.le
  have hz'0 : 0 < z' := by linarith
  have hθ3 : 0.01 / z' ≤ n77_ag2_psi z' - m * π := by
    have h55 : 0.055 / z' ≤ z' - w := by rw [div_le_iff₀ hz'0]; linarith
    have h128 : 1 / (128 * w) ≤ 1 / (64 * z') := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have h1 : 1 / (64 * z') + 0.01 / z' ≤ 0.055 / z' / 2 := by
      have : 1 / (64 * z') = (1 / 64) / z' := by field_simp
      rw [this, ← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hθ4 : n77_ag2_psi z' - m * π ≤ π - 0.01 / z' := by
    have : 0.01 / z' ≤ 0.005 := by rw [div_le_iff₀ hz'0]; linarith
    have : 1 / (128 * w) ≤ 1 / 128 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hsin2 := n77_ag2_sin_sign (y := n77_ag2_psi z') (d := 0.01 / z') (m : ℤ)
    (by positivity) (by push_cast; linarith) (by push_cast; linarith)
  -- signs
  set σ := (-1 : ℝ) ^ (m : ℤ)
  have hσ : |σ| = 1 := by simp only [σ]; rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have hσσ : σ * σ = 1 := by simp only [σ]; rw [← mul_zpow]; norm_num
  have hσ1 : (-1 : ℝ) ^ ((m : ℤ) - 1) = -σ := by
    simp only [σ]; rw [zpow_sub_one₀ (by norm_num)]; norm_num
  rw [hσ1] at hsin1
  have hK : ∀ y : ℝ, Z ≤ y → K / y ^ 2 < 7 / 8 * (2 / π * (0.005 / y)) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have e : 7 / 8 * (2 / π * (0.005 / y)) * y ^ 2 = 7 / 8 * (2 / π * 0.005) * y := by
      field_simp
    rw [e]
    have h1 : 0.0027 ≤ 7 / 8 * (2 / π * 0.005) := by
      rw [show 7 / 8 * (2 / π * 0.005) = 0.00875 / π by ring, le_div_iff₀ hπ]
      linarith [Real.pi_lt_d2]
    have h2 : K ≤ |K| := le_abs_self K
    have h3 : 400 * (|K| + 1) ≤ y := hy
    nlinarith
  have hp1 : 0 < -σ * u n := by
    refine n77_ag2_pos_of (by rw [abs_neg]; exact hσ) (show 1 ≤ z by linarith) (by positivity)
      hsin1 (hu n hnN₀) ?_
    have hw2z : 0.01 / w ≥ 0.005 / z := by
      rw [ge_iff_le, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have := hK z hzZ
    rw [hz2] at this
    calc K / n < 7 / 8 * (2 / π * (0.005 / z)) := this
      _ ≤ 7 / 8 * (2 / π * (0.01 / w)) := by gcongr
  have hp2 : 0 < σ * u (n + 1) := by
    have h := hu (n + 1) (by omega)
    push_cast at h
    refine n77_ag2_pos_of hσ (show 1 ≤ z' by linarith) (by positivity) hsin2 h ?_
    have := hK z' (by linarith)
    rw [hz'2] at this
    calc K / ((n : ℝ) + 1) < 7 / 8 * (2 / π * (0.005 / z')) := this
      _ ≤ 7 / 8 * (2 / π * (0.01 / z')) := by gcongr; norm_num
  have := mul_pos hp1 hp2
  have e : -σ * u n * (σ * u (n + 1)) = -(u n * u (n + 1)) := by
    rw [show -σ * u n * (σ * u (n + 1)) = -((σ * σ) * (u n * u (n + 1))) by ring, hσσ, one_mul]
  linarith

end MockTheta.N77
