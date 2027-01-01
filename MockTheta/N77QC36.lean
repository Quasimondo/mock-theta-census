module

public import MockTheta.N74BC36
import Mathlib.Tactic

/-!
# v169 Corollary 36 whole: the error bound of the cut sum

`N74BC36` proves the decomposition `𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m)` and the limits.
Here the remaining clause: at `q = ζe^{−t}` the sum cut after `m < J` has the error
`O(t^{ν(J)−5/2}·e^{π²/(15N²t)})` (Lemma P162 (b), (d) through Theorem 161 (i)), and the whole
corollary.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.N69 MockTheta.V189 MockTheta.K159
open QSeries.Analytic

/-- `−E_m·t ≤ 1/2 − √t·m` for `E_m = (m² + dm)/2`, `d ≥ 1` odd. -/
lemma n77_qq_exp_le {d : ℤ} (hd : Odd d) (hd1 : 1 ≤ d) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    -((n74_b_Em 1 d m : ℝ) * t) ≤ 1 / 2 - Real.sqrt t * m := by
  have had : Even (1 - d) := by
    obtain ⟨k, hk⟩ := hd; exact ⟨-k, by omega⟩
  have h2 := n74_b_two_Em had m
  have h2r : 2 * (n74_b_Em 1 d m : ℝ) = (m : ℝ) ^ 2 + d * m := by
    exact_mod_cast (by simpa using h2)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hs := Real.sq_sqrt ht.le
  have hE : (m : ℝ) ^ 2 / 2 ≤ n74_b_Em 1 d m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  nlinarith [sq_nonneg (Real.sqrt t * m - 1), mul_le_mul_of_nonneg_right hE ht.le]

/-- **v169 Corollary 36, the error bound.** For odd `d ≥ 1`, even `e = 2l ≥ 0` and `J ≥ 0`, at
`q = ζe^{−t}` (`ζ` primitive of even order `N = 2M`) there are `C, t₀ > 0` with
`|𝔉_C(d, e) − Σ_{m<J} q^{m(m+d)/2}(−q)_m·Φ(e + 2m)| ≤ C·t^{ν(J)−5/2}·e^{π²/(15N²t)}` for
`0 < t ≤ t₀`, `ν(J) = ⌊(J + M)/N⌋`. -/
theorem n77_qq_cor36_err {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {d : ℤ} (hd : Odd d) (hd1 : 1 ≤ d) (l J : ℕ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 - ∑ m ∈ range J, (ζ * cexp (-t)) ^ n74_b_Em 1 d m *
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m * n74_a_Phi ζ t (l + m)‖ ≤
        C * t ^ (((J + M) / (2 * M) : ℕ) - 5 / 2 : ℝ) * Real.exp (n74_a_H M / t) := by
  obtain ⟨⟨c, Cs, t₁, hc, ht₁, h161⟩, -⟩ := n74_a_T161 hζ hM
  obtain ⟨-, ⟨hb1, -⟩, -⟩ := n69_c_lemmaP162 hζ hM
  obtain ⟨hdec, -⟩ := n74_b_corollary36 hζ hM hd l
  set ν := (J + M) / (2 * M)
  set C₀ := n69_c_C0 (2 * M)
  have hC₀ : 0 ≤ C₀ := n69_c_C0_nonneg _
  refine ⟨C₀ * (2 ^ J * (J : ℝ) ^ ν) * |Cs| * (2 * Real.exp (1 / 2)),
    min (min t₁ 1) (1 / ((2 * M : ℕ) : ℝ)), lt_min (lt_min ht₁ one_pos) (by positivity),
    fun t ht htt ↦ ?_⟩
  have ht1' : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hNt : ((2 * M : ℕ) : ℝ) * t ≤ 1 := by
    have := htt.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨-, hk⟩ := h161 t ht ht1'
  set q := ζ * cexp (-t)
  set B := |Cs| / t ^ 2 * Real.exp (n74_a_H M / t)
  have hB0 : 0 ≤ B := by positivity
  have hΦ : ∀ m : ℕ, ‖n74_a_Phi ζ t ((l : ℤ) + m)‖ ≤ B := fun m ↦ by
    have := (hk (l + m)).2.2
    push_cast at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _)
      (by positivity)) (Real.exp_pos _).le
  set P := ‖qPochhammer (-q) q J‖
  have hPJ : P ≤ 2 ^ J * (J : ℝ) ^ ν * t ^ ν := by
    rw [mul_assoc, ← mul_pow]; exact hb1 t ht J
  set a : ℕ → ℂ := fun m ↦ q ^ n74_b_Em 1 d m * qPochhammer (-q) q m * n74_a_Phi ζ t (l + m)
  set s := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 ht1
  have hterm : ∀ (K : ℕ) (m : ℕ), K ≤ m →
      ‖a m‖ ≤ C₀ * ‖qPochhammer (-q) q K‖ * B * Real.exp (1 / 2) * Real.exp (-s) ^ m := by
    intro K m hKm
    simp only [a]
    rw [norm_mul, norm_mul, n74_a_norm_zpow hζ hM]
    have h1 := n69_c_negPoch_le_C0 hζ hM ht (by exact_mod_cast hNt) hKm
    have h2 : Real.exp (-((n74_b_Em 1 d m : ℝ) * t)) ≤ Real.exp (1 / 2) * Real.exp (-s) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ((n77_qq_exp_le hd hd1 ht m).trans (le_of_eq ?_))
      ring
    calc Real.exp (-((n74_b_Em 1 d m : ℝ) * t)) * ‖qPochhammer (-q) q m‖ *
          ‖n74_a_Phi ζ t (l + m)‖
        ≤ (Real.exp (1 / 2) * Real.exp (-s) ^ m) * (C₀ * ‖qPochhammer (-q) q K‖) * B := by
          gcongr
          · exact hΦ m
      _ = _ := by ring
  have hρ0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hsa : Summable a :=
    Summable.of_norm_bounded (hgeo.mul_left _) fun m ↦ hterm 0 m (Nat.zero_le m)
  have hdec' : n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 = ∑' m, a m := hdec t ht ht1
  rw [hdec', ← hsa.sum_add_tsum_nat_add J, add_sub_cancel_left]
  have hsJ : Summable (fun m ↦ a (m + J)) := (summable_nat_add_iff J).2 hsa
  have hbd : ∀ m : ℕ, ‖a (m + J)‖ ≤ C₀ * P * B * Real.exp (1 / 2) * Real.exp (-s) ^ m := by
    intro m
    refine (hterm J (m + J) (by omega)).trans ?_
    have hP0 : 0 ≤ C₀ * P * B * Real.exp (1 / 2) := by positivity
    rw [pow_add]
    calc C₀ * P * B * Real.exp (1 / 2) * (Real.exp (-s) ^ m * Real.exp (-s) ^ J)
        ≤ C₀ * P * B * Real.exp (1 / 2) * (Real.exp (-s) ^ m * 1) := by
          gcongr; exact pow_le_one₀ hρ0 hρ1.le
      _ = _ := by ring
  have h1s := n55d_one_sub_exp_ge hs0 hs1
  have hsum : ∑' m : ℕ, ‖a (m + J)‖ ≤ C₀ * P * B * Real.exp (1 / 2) * (2 / s) := by
    refine (hsJ.norm.tsum_le_tsum hbd (hgeo.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    gcongr
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hs0]
    linarith
  refine (norm_tsum_le_tsum_norm hsJ.norm).trans (hsum.trans ?_)
  -- the arithmetic of the constants
  have hrp : t ^ ((ν : ℝ) - 5 / 2) = t ^ ν / (t ^ 2 * s) := by
    rw [Real.rpow_sub ht, Real.rpow_natCast, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      Real.rpow_add ht]
    show _ = t ^ ν / (t ^ 2 * Real.sqrt t)
    rw [Real.sqrt_eq_rpow]
    norm_cast
  rw [hrp]
  have hCP : C₀ * P ≤ C₀ * (2 ^ J * (J : ℝ) ^ ν * t ^ ν) := mul_le_mul_of_nonneg_left hPJ hC₀
  calc C₀ * P * B * Real.exp (1 / 2) * (2 / s)
      ≤ C₀ * (2 ^ J * (J : ℝ) ^ ν * t ^ ν) * B * Real.exp (1 / 2) * (2 / s) := by gcongr
    _ = C₀ * (2 ^ J * (J : ℝ) ^ ν) * |Cs| * (2 * Real.exp (1 / 2)) * (t ^ ν / (t ^ 2 * s)) *
          Real.exp (n74_a_H M / t) := by
        simp only [B]; field_simp

/-- **v169 Corollary 36.** For odd `d ≥ 1` and even `e = 2l ≥ 0`:
`𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m)`; at `q = ζe^{−t}`, `ζ` primitive of even order
`N = 2M`, the sum cut after `m < J` has the error `O(t^{ν(J)−5/2}e^{π²/(15N²t)})` and
`𝔉_C(d, e)/E → Σ_{m<M} ζ^{m(m+d)/2}(−ζ; ζ)_m·Λ_{e+2m}(ζ)`; at `q = −1`,
`𝔉_C(d, e)/f₀ → Λ_e/Λ₀ = 1, −φ, 1/φ` for `e = 0, 2, 4`.

Scope: `𝔉_C(d, e) = n74_b_f ζ t 1 1 1 1 2 d e (−1) 1` and `Φ`, `E`, `Λ`, `f₀` as in
`N74.n74_b_corollary36`; `ν(J) = ⌊(J + M)/N⌋` as in Lemma P162 (b); the decomposition for
`0 < t ≤ 1`, the error bound for `0 < t ≤ t₀`. Nothing of the statement is left out.
[formalises: v169 Corollary 36] -/
theorem n77_qq_corollary36 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {d : ℤ} (hd : Odd d) (hd1 : 1 ≤ d) (l : ℕ) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 =
      ∑' m : ℕ, (ζ * cexp (-t)) ^ n74_b_Em 1 d m *
        qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m * n74_a_Phi ζ t (l + m)) ∧
    (∀ J : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 - ∑ m ∈ range J, (ζ * cexp (-t)) ^ n74_b_Em 1 d m *
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m * n74_a_Phi ζ t (l + m)‖ ≤
        C * t ^ (((J + M) / (2 * M) : ℕ) - 5 / 2 : ℝ) * Real.exp (n74_a_H M / t)) ∧
    Tendsto (fun t ↦ n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (∑ m ∈ range M, ζ ^ n74_b_Em 1 d m * qPochhammer (-ζ) ζ m *
        n74_a_Lam M ζ (l + m))) ∧
    (Tendsto (fun t ↦ n74_b_f (-1) t 1 1 1 1 2 d (2 * l) (-1) 1 / n74_a_Phi (-1) t 0)
      (𝓝[>] 0) (𝓝 (n74_a_Lam 1 (-1) l / n74_a_Lam 1 (-1) 0)) ∧
      n74_a_Lam 1 (-1) 0 / n74_a_Lam 1 (-1) 0 = 1 ∧
      n74_a_Lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
      n74_a_Lam 1 (-1) 2 / n74_a_Lam 1 (-1) 0 = (Real.goldenRatio : ℂ)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := n74_b_corollary36 hζ hM hd l
  exact ⟨h1, fun J ↦ n77_qq_cor36_err hζ hM hd hd1 l J, h2, h3⟩

end MockTheta.N77
