module

public import MockTheta.N77AG2Two
import Mathlib.Tactic

/-!
# The sign pattern of a sequence `u(n) = (1 + κ_g/√n)sin ψ(√n) + O(1/n)`

`ψ(z) = √V·z + 3π/8 − κ_g/z`, `D_m = s_m + Δ_g = π²(m − 3/8)²/V + Δ_g`. For any real sequence `u`
with `|u(n) − (1 + κ_g/√n)sin ψ(√n)| ≤ K/n` for `n ≥ N₀`:

* `n77_ag2_loc`: if `u(n)u(n+1) ≤ 0` (`n` large) then `n − C/√n ≤ D_m ≤ n + 1 + C/√n` for some
  `m ≥ 1`;
* `n77_ag2_pair`: if `m` is large and `D_m` is at distance `> 0.11` from `ℤ`, then
  `u(⌊D_m⌋)u(⌊D_m⌋ + 1) < 0`;
* `n77_ag2_three`: among `D_m, D_{m+1}, D_{m+2}` one is at distance `> 0.11` from `ℤ`
  (second difference `2π²/V`, `dist(2π²/V, ℤ) > 0.44`).

Tools: `ψ(z′) − ψ(z) = (z′ − z)(√V + κ_g/(zz′)) ∈ [(z′ − z)/2, 2(z′ − z)]` (`n77_ag2_psi_sub`),
`|ψ(√D_m) − mπ| ≤ 1/(32D_m^{3/2})` (`n77_ag2_psi_D`, exact algebra from `Δ_g = 2κ_g/√V`), and
`(−1)^k sin y ≥ 2d/π` on `[kπ + d, kπ + π − d]` (`n77_ag2_sin_sign`).
-/

@[expose] public section

open Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N71

/-- `D_m = s_m + Δ_g = π²(m − 3/8)²/V + Δ_g`. -/
def n77_ag2_D (m : ℕ) : ℝ := π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / Vcl + n77_ab2_Delta

lemma n77_ag2_a_bounds : 1 ≤ √Vcl ∧ √Vcl ≤ 1.01 := by
  have hV := n71_c_V_bounds
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  · rw [Real.sqrt_le_left (by norm_num)]; linarith

/-- `ψ(z′) − ψ(z) ∈ [(z′ − z)/2, 2(z′ − z)]` for `1 ≤ z ≤ z′`. -/
lemma n77_ag2_psi_sub {z z' : ℝ} (hz : 1 ≤ z) (hzz : z ≤ z') :
    (z' - z) / 2 ≤ n77_ag2_psi z' - n77_ag2_psi z ∧
      n77_ag2_psi z' - n77_ag2_psi z ≤ 2 * (z' - z) := by
  have hz0 : 0 < z := by linarith
  have hz'0 : 0 < z' := by linarith
  have e : n77_ag2_psi z' - n77_ag2_psi z =
      (z' - z) * (√Vcl + n77_ab2_kappa / (z * z')) := by
    unfold n77_ag2_psi; field_simp; ring
  have hq : |n77_ab2_kappa / (z * z')| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < z * z' by positivity),
      div_le_iff₀ (by positivity)]
    have : 1 ≤ z * z' := by nlinarith
    nlinarith [n77_ag2_kappa_abs, abs_nonneg n77_ab2_kappa]
  have ha := n77_ag2_a_bounds
  rw [e]
  have hd : 0 ≤ z' - z := by linarith
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  constructor <;> nlinarith

lemma n77_ag2_psi_mono {z z' : ℝ} (hz : 1 ≤ z) (hzz : z ≤ z') :
    n77_ag2_psi z ≤ n77_ag2_psi z' := by
  have := (n77_ag2_psi_sub hz hzz).1; linarith

/-- `D_m ≥ 3` for `m ≥ 1`. -/
lemma n77_ag2_D_ge {m : ℕ} (hm : 1 ≤ m) : 3 ≤ n77_ag2_D m := by
  have hV := n71_c_V_bounds
  have hV0 := n71_f_Vpos
  have hd := n77_ab2_Delta_bounds
  have hp := Real.pi_gt_three
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (5 / 8 : ℝ) ^ 2 ≤ ((m : ℝ) - 3 / 8) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have h2 : 3.3 ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / Vcl := by
    rw [le_div_iff₀ hV0]; nlinarith
  unfold n77_ag2_D; linarith

/-- `D` is increasing on `m ≥ 1`. -/
lemma n77_ag2_D_mono {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : n77_ag2_D m ≤ n77_ag2_D m' := by
  have hV0 := n71_f_Vpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  unfold n77_ag2_D
  have : ((m : ℝ) - 3 / 8) ^ 2 ≤ ((m' : ℝ) - 3 / 8) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  gcongr

/-- `D_m ≥ m` for `m ≥ 1`, so `D_m → ∞`. -/
lemma n77_ag2_D_ge_m {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ≤ n77_ag2_D m := by
  have hV := n71_c_V_bounds
  have hV0 := n71_f_Vpos
  have hd := n77_ab2_Delta_bounds
  have hp := Real.pi_gt_three
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 8 * ((m : ℝ) - 3 / 8) ^ 2 ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / Vcl := by
    rw [le_div_iff₀ hV0]
    have hq := sq_nonneg ((m : ℝ) - 3 / 8)
    have h8 : 8 * Vcl ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h8 hq]
  unfold n77_ag2_D; nlinarith

/-- **`ψ` at `√D_m`**: `|ψ(√D_m) − mπ| ≤ 1/(32(√D_m)³)`. -/
lemma n77_ag2_psi_D {m : ℕ} (hm : 1 ≤ m) :
    |n77_ag2_psi (√(n77_ag2_D m)) - m * π| ≤ 1 / (32 * √(n77_ag2_D m) ^ 3) := by
  have hD := n77_ag2_D_ge hm
  have hV0 := n71_f_Vpos
  have ha := n77_ag2_a_bounds
  set a := √Vcl
  have ha0 : 0 < a := by linarith
  have ha2 : a ^ 2 = Vcl := Real.sq_sqrt hV0.le
  set w := √(n77_ag2_D m)
  have hw2 : w ^ 2 = n77_ag2_D m := Real.sq_sqrt (by linarith)
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  set κ := n77_ab2_kappa
  set P := ((m : ℝ) - 3 / 8) * π
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hP : 0 < P := by have := Real.pi_pos; simp only [P]; nlinarith
  have hΔ : n77_ab2_Delta = 2 * κ / a := by rw [n77_ab2_Delta_eq]
  -- `a²w² = P² + 2κa`
  have hsq : a ^ 2 * w ^ 2 = P ^ 2 + 2 * κ * a := by
    rw [hw2, n77_ag2_D, hΔ, ← ha2]; simp only [P]; field_simp
  obtain ⟨S, hSd⟩ : ∃ S, S = a * w + P := ⟨_, rfl⟩
  have hS : 0 < S := by rw [hSd]; positivity
  have hprod : S * (a * w - P) = 2 * κ * a := by rw [hSd]; nlinarith
  set T := n77_ag2_psi w - m * π
  have hT : T = a * w - κ / w - P := by
    simp only [T, n77_ag2_psi, P]; ring
  have hTw : T * w = (a * w - P) * w - κ := by rw [hT]; field_simp; ring
  have hTe : T * (S ^ 2 * w) = 2 * κ ^ 2 * a := by
    linear_combination S ^ 2 * hTw + (w * S + κ) * hprod + (-(κ * S)) * hSd
  have hTv : T = 2 * κ ^ 2 * a / (S ^ 2 * w) := by
    rw [eq_div_iff (by positivity)]; exact hTe
  rw [hTv, abs_of_nonneg (by positivity)]
  have hk := n77_ag2_kappa_abs
  have hk2 : κ ^ 2 ≤ 1 / 64 := by
    have := abs_le.1 hk; nlinarith
  have hSw : a * w ≤ S := by rw [hSd]; linarith
  have hS2 : (a * w) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hSw 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw3 : 0 < w ^ 3 := by positivity
  have h1 : a ^ 2 * w ^ 3 ≤ S ^ 2 * w := by
    have := mul_le_mul_of_nonneg_right hS2 hw0.le
    calc a ^ 2 * w ^ 3 = (a * w) ^ 2 * w := by ring
      _ ≤ _ := this
  have h2 : a * w ^ 3 ≤ a ^ 2 * w ^ 3 := by
    have : a ≤ a ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hw3.le
  have h3 : 64 * κ ^ 2 * (a * w ^ 3) ≤ a * w ^ 3 := by
    have := mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ a * w ^ 3)
    linarith
  nlinarith

/-- `(−1)^k sin y ≥ 2d/π` on `[kπ + d, kπ + π − d]`, `0 ≤ d ≤ π/2`. -/
lemma n77_ag2_sin_sign {y d : ℝ} (k : ℤ) (hd0 : 0 ≤ d) (h1 : k * π + d ≤ y)
    (h2 : y ≤ k * π + π - d) : 2 / π * d ≤ (-1 : ℝ) ^ k * Real.sin y := by
  have hπ := Real.pi_pos
  set t := y - k * π
  have hy : Real.sin y = (-1 : ℝ) ^ k * Real.sin t := by
    rw [show y = t + k * π by simp only [t]; ring, Real.sin_add_int_mul_pi]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_zpow]; norm_num
  rw [hy, ← mul_assoc, hsq, one_mul]
  have ht1 : d ≤ t := by simp only [t]; linarith
  have ht2 : t ≤ π - d := by simp only [t]; linarith
  rcases le_total t (π / 2) with h | h
  · have := Real.mul_le_sin (by linarith) h
    have : 2 / π * d ≤ 2 / π * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
    linarith
  · have := Real.mul_le_sin (x := π - t) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    have : 2 / π * d ≤ 2 / π * (π - t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- The second difference `D_{m+2} − 2D_{m+1} + D_m = 2π²/V`. -/
lemma n77_ag2_D_second (m : ℕ) :
    n77_ag2_D (m + 2) - 2 * n77_ag2_D (m + 1) + n77_ag2_D m = 2 * π ^ 2 / Vcl := by
  unfold n77_ag2_D; push_cast; ring

/-- **Three consecutive**: one of `D_m, D_{m+1}, D_{m+2}` is at distance `> 0.11` from `ℤ`. -/
theorem n77_ag2_three (m : ℕ) : ∃ i < 3, ∀ k : ℤ, 0.11 < |n77_ag2_D (m + i) - k| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k0, h0⟩ := hcon 0 (by norm_num)
  obtain ⟨k1, h1⟩ := hcon 1 (by norm_num)
  obtain ⟨k2, h2⟩ := hcon 2 (by norm_num)
  have hs := n77_ag2_D_second m
  have hd := (n77_ab2_two_pi_sq_div_V).2.2 (k2 - 2 * k1 + k0)
  rw [abs_le] at h0 h1 h2
  rw [lt_abs] at hd
  simp only [add_zero] at h0
  push_cast at hd
  rcases hd with hd | hd <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

-- the proof is long (two steps, four cases), so it needs more than the default heartbeats
set_option maxHeartbeats 1000000 in
/-- **Location of the sign changes**: for `u` as in the module docstring, if `u(n)u(n+1) ≤ 0`
(`n ≥ N`) then `n − C/√n ≤ D_m ≤ n + 1 + C/√n` for some `m ≥ 1`. -/
theorem n77_ag2_loc (u : ℕ → ℝ) (K : ℝ) (N₀ : ℕ)
    (hu : ∀ n : ℕ, N₀ ≤ n → |u n - (1 + n77_ab2_kappa / √(n : ℝ)) *
      Real.sin (n77_ag2_psi (√(n : ℝ)))| ≤ K / n) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u n * u (n + 1) ≤ 0 →
      ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) - C / √(n : ℝ) ≤ n77_ag2_D m ∧
        n77_ag2_D m ≤ n + 1 + C / √(n : ℝ) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set c : ℝ := 2 * π * (|K| + 1)
  have hc : 0 < c := by positivity
  refine ⟨12 * c + 1, max (max N₀ 25) ⌈c⌉₊, fun n hn huu ↦ ?_⟩
  have hnN : N₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn25 : 25 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hnc : c ≤ n := (Nat.le_ceil c).trans (by exact_mod_cast le_of_max_le_right hn)
  have h0 : (25 : ℝ) ≤ n := by exact_mod_cast hn25
  set z := √(n : ℝ)
  set z' := √((n : ℝ) + 1)
  have hz2 : z ^ 2 = n := Real.sq_sqrt (by linarith)
  have hz'2 : z' ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hz5 : 5 ≤ z := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt h0
  have hzz' : z ≤ z' := Real.sqrt_le_sqrt (by linarith)
  set d := c / n
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by rw [div_le_one (by linarith)]; exact hnc
  set θ := n77_ag2_psi z
  set θ' := n77_ag2_psi z'
  have hθθ : θ ≤ θ' := n77_ag2_psi_mono (by linarith) hzz'
  -- **Step 1**: a multiple of `π` in `[θ − d, θ′ + d]`
  have hk : ∃ k : ℤ, θ - d ≤ k * π ∧ k * π ≤ θ' + d := by
    by_contra hno
    push Not at hno
    set k := ⌊(θ - d) / π⌋
    have hk1 : (k : ℝ) * π ≤ θ - d := by
      have := Int.floor_le ((θ - d) / π); rwa [le_div_iff₀ hπ] at this
    have hk2 : θ - d < ((k : ℝ) + 1) * π := by
      have := Int.lt_floor_add_one ((θ - d) / π); rwa [div_lt_iff₀ hπ] at this
    have hk1' : (k : ℝ) * π + d ≤ θ := by
      rcases hk1.lt_or_eq with h | h
      · linarith
      · exfalso; have := hno k (by linarith); linarith
    have hk2' : θ' ≤ (k : ℝ) * π + π - d := by
      have := hno (k + 1) (by push_cast; linarith)
      push_cast at this; linarith
    have hs1 := n77_ag2_sin_sign k hd0.le hk1' (by linarith)
    have hs2 := n77_ag2_sin_sign k hd0.le (by linarith) hk2'
    set σ := (-1 : ℝ) ^ k
    have hσ : |σ| = 1 := by simp only [σ]; rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hσσ : σ * σ = 1 := by simp only [σ]; rw [← mul_zpow]; norm_num
    have he : ∀ y : ℝ, 1 ≤ y → 7 / 8 ≤ 1 + n77_ab2_kappa / y := fun y hy ↦ by
      have : |n77_ab2_kappa / y| ≤ 1 / 8 := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < y by linarith), div_le_iff₀ (by linarith)]
        nlinarith [n77_ag2_kappa_abs, abs_nonneg n77_ab2_kappa]
      linarith [(abs_le.1 this).1]
    have hd2 : 2 / π * d = 4 * (|K| + 1) / n := by
      simp only [d, c]; field_simp; ring
    have hp1 : 0 < σ * u n := by
      have h := hu n hnN
      have h' : |σ * u n - (1 + n77_ab2_kappa / z) * (σ * Real.sin θ)| ≤ K / n := by
        rw [show σ * u n - (1 + n77_ab2_kappa / z) * (σ * Real.sin θ) =
          σ * (u n - (1 + n77_ab2_kappa / z) * Real.sin θ) by ring, abs_mul, hσ, one_mul]
        exact h
      have hl : (7 / 8) * (2 / π * d) ≤ (1 + n77_ab2_kappa / z) * (σ * Real.sin θ) :=
        mul_le_mul (he z (by linarith)) hs1 (by positivity) (by linarith [he z (by linarith)])
      have hK : K / n ≤ |K| / n := by gcongr; exact le_abs_self K
      rw [hd2] at hl
      have : 7 / 8 * (4 * (|K| + 1) / n) - |K| / n > 0 := by
        rw [show 7 / 8 * (4 * (|K| + 1) / n) - |K| / n = (2.5 * |K| + 3.5) / n by ring]
        positivity
      linarith [(abs_le.1 h').1]
    have hp2 : 0 < σ * u (n + 1) := by
      have h := hu (n + 1) (by omega)
      push_cast at h
      have h' : |σ * u (n + 1) - (1 + n77_ab2_kappa / z') * (σ * Real.sin θ')| ≤
          K / (n + 1) := by
        rw [show σ * u (n + 1) - (1 + n77_ab2_kappa / z') * (σ * Real.sin θ') =
          σ * (u (n + 1) - (1 + n77_ab2_kappa / z') * Real.sin θ') by ring, abs_mul, hσ,
          one_mul]
        exact h
      have hz'1 : 1 ≤ z' := by linarith
      have hl : (7 / 8) * (2 / π * d) ≤ (1 + n77_ab2_kappa / z') * (σ * Real.sin θ') :=
        mul_le_mul (he z' hz'1) hs2 (by positivity) (by linarith [he z' hz'1])
      have hK : K / (n + 1) ≤ |K| / n := by
        calc K / (n + 1) ≤ |K| / (n + 1) := by gcongr; exact le_abs_self K
          _ ≤ |K| / n := by gcongr; linarith
      rw [hd2] at hl
      have : 7 / 8 * (4 * (|K| + 1) / n) - |K| / n > 0 := by
        rw [show 7 / 8 * (4 * (|K| + 1) / n) - |K| / n = (2.5 * |K| + 3.5) / n by ring]
        positivity
      linarith [(abs_le.1 h').1]
    have : 0 < u n * u (n + 1) := by
      have := mul_pos hp1 hp2
      calc 0 < σ * u n * (σ * u (n + 1)) := this
        _ = u n * u (n + 1) := by rw [show σ * u n * (σ * u (n + 1)) =
            (σ * σ) * (u n * u (n + 1)) by ring, hσσ, one_mul]
    linarith
  -- **Step 2**: from `kπ` to `D_m`
  obtain ⟨k, hk1, hk2⟩ := hk
  have hθpos : 0 < θ - d := by
    simp only [θ, n77_ag2_psi]
    have ha := n77_ag2_a_bounds
    have : |n77_ab2_kappa / z| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < z by linarith), div_le_iff₀ (by linarith)]
      nlinarith [n77_ag2_kappa_abs, abs_nonneg n77_ab2_kappa]
    nlinarith [(abs_le.1 this).2]
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k * π := by linarith
    have : (0 : ℝ) < k := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  set m := k.toNat
  have hmk : ((m : ℤ) : ℝ) = k := by simp only [m]; rw [Int.toNat_of_nonneg hk0.le]
  have hm1 : 1 ≤ m := by simp only [m]; omega
  have hmR : (m : ℝ) = k := by exact_mod_cast hmk
  refine ⟨m, hm1, ?_, ?_⟩
  · have hD := n77_ag2_D_ge hm1
    set w := √(n77_ag2_D m)
    have hw2 : w ^ 2 = n77_ag2_D m := Real.sq_sqrt (by linarith)
    have hw1 : 1 ≤ w := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hF := n77_ag2_psi_D hm1
    rw [hmR] at hF
    rcases le_total z w with hzw | hwz
    · have : (n : ℝ) ≤ n77_ag2_D m := by rw [← hz2, ← hw2]; nlinarith
      have : 0 ≤ (12 * c + 1) / z := by positivity
      linarith
    · have hs := (n77_ag2_psi_sub hw1 hwz).1
      have hw3 : 1 / (32 * w ^ 3) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_le_pow_left₀
          (by norm_num : (0 : ℝ) ≤ 1) hw1 3]
      have hFw := (abs_le.1 hF).1
      have hzw1 : z - w ≤ 2 * d + 1 / 16 := by linarith
      have hwz2 : z / 2 ≤ w := by linarith
      have hw3' : 1 / (32 * w ^ 3) ≤ 1 / (4 * z ^ 3) := by
        have : (z / 2) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by linarith) hwz2 3
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hzw2 : z - w ≤ 2 * d + 1 / (2 * z ^ 3) := by
        have : 1 / (2 * z ^ 3) = 2 * (1 / (4 * z ^ 3)) := by field_simp; ring
        linarith
      have hdz : d * z ^ 2 = c := by simp only [d]; rw [hz2]; field_simp
      have hdiff : (n : ℝ) - n77_ag2_D m = (z - w) * (z + w) := by rw [← hz2, ← hw2]; ring
      have hb : (z - w) * (z + w) ≤ (2 * d + 1 / (2 * z ^ 3)) * (2 * z) :=
        mul_le_mul hzw2 (by linarith) (by linarith) (by positivity)
      have hfin : (2 * d + 1 / (2 * z ^ 3)) * (2 * z) ≤ (12 * c + 1) / z := by
        have hz0 : z ≠ 0 := by positivity
        have e : (2 * d + 1 / (2 * z ^ 3)) * (2 * z) = (4 * (d * z ^ 2) + 1 / z) / z := by
          field_simp; ring
        rw [e, hdz]
        have : 1 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  · have hD := n77_ag2_D_ge hm1
    set w := √(n77_ag2_D m)
    have hw2 : w ^ 2 = n77_ag2_D m := Real.sq_sqrt (by linarith)
    have hw1 : 1 ≤ w := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hF := n77_ag2_psi_D hm1
    rw [hmR] at hF
    rcases le_total w z' with hwz | hzw
    · have : n77_ag2_D m ≤ n + 1 := by rw [← hz'2, ← hw2]; nlinarith
      have : 0 ≤ (12 * c + 1) / z := by positivity
      linarith
    · have hz'1 : 1 ≤ z' := by linarith
      have hs := (n77_ag2_psi_sub hz'1 hzw).1
      have hw3 : 1 / (32 * w ^ 3) ≤ 1 / (32 * z' ^ 3) := by
        have : z' ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by linarith) hzw 3
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hFw := (abs_le.1 hF).2
      have hwz1 : w - z' ≤ 1 / (16 * z' ^ 3) + 2 * d := by
        have : 1 / (16 * z' ^ 3) = 2 * (1 / (32 * z' ^ 3)) := by field_simp; ring
        linarith
      have hz'3 : 1 / (16 * z' ^ 3) ≤ 1 := by
        have h1 : 1 ≤ z' ^ 3 := one_le_pow₀ hz'1
        have h2 : (0 : ℝ) < 16 * z' ^ 3 := by linarith only [h1]
        exact (div_le_one h2).2 (by linarith only [h1])
      have hwz3 : w + z' ≤ 3 * z' := by linarith only [hwz1, hz'3, hd1, hzz', hz5]
      have hdz : d ≤ 2 * c / z' ^ 2 := by
        simp only [d]; rw [hz'2, div_le_div_iff₀ (by linarith) (by linarith)]
        have := mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * n by linarith) hc.le
        linarith
      have hdiff : n77_ag2_D m - (n + 1) = (w - z') * (w + z') := by rw [← hz'2, ← hw2]; ring
      have hb : (w - z') * (w + z') ≤ (1 / (16 * z' ^ 3) + 2 * (2 * c / z' ^ 2)) * (3 * z') :=
        mul_le_mul (by linarith) hwz3 (by linarith) (by positivity)
      have hfin : (1 / (16 * z' ^ 3) + 2 * (2 * c / z' ^ 2)) * (3 * z') ≤ (12 * c + 1) / z := by
        rw [show (1 / (16 * z' ^ 3) + 2 * (2 * c / z' ^ 2)) * (3 * z') =
          (3 / (16 * z') + 12 * c) / z' by field_simp; ring]
        have h316 : 3 / (16 * z') ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc (3 / (16 * z') + 12 * c) / z' ≤ (1 + 12 * c) / z' :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (12 * c + 1) / z := by
              rw [add_comm]
              exact div_le_div_of_nonneg_left (by positivity) (by linarith) hzz'
      linarith

end MockTheta.N77
