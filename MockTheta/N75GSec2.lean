module

public import MockTheta.N75GSec
public import MockTheta.N71FMinus
import Mathlib.Tactic

/-!
# The two sectors at `q = ±i` give `C⁽⁴⁾_{J₄(n)}(n)` (v219, proof of Theorem 232)

`n75_g_sectors`: given Lemma P273 (c) (`n75_g_H273c`), with `t = t_n`, `λ = √15`:
`|(1/2π)(∫_{|θ−π/2|≤λt} + ∫_{|θ−3π/2|≤λt})θ₄(q)𝒪(q)q^{−n}dθ − C⁽⁴⁾_{J₄(n)}(n)| ≤
C·t^{−k}e^{x*/t}`, `q = e^{−t+iθ}`, `x* = V/16 + 4V/65`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44
  MockTheta.N48

/-- The side `0 ≤ σ ≤ λ`. -/
lemma n75_g_side_plus {D : ℝ} {k : ℕ} {K : ℝ} (hD0 : 0 ≤ D)
    (hK : ∀ j : ℕ, ‖n48_dp227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j ∧
      ‖n48_dm227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j)
    {n : ℕ} (hn : 2 ≤ n) (h : n75_g_Cut (n71_f_t n) n (n75_b2_J4 n))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15) {ε E : ℂ}
    (hO : oeF (I * cexp (-n44_tau (n71_f_t n) σ)) =
      cexp (I * Vcl / (8 * n44_tau (n71_f_t n) σ)) *
        (∑ j ∈ range (n75_b2_J4 n), n48_dp227 j * n44_tau (n71_f_t n) σ ^ j + ε) + E)
    (hε : ‖ε‖ ≤ D / n71_f_t n ^ k * n75_g_W (n71_f_t n) σ (n75_b2_J4 n))
    (hE : ‖E‖ ≤ D * n71_f_t n ^ (-D) * Real.exp (Vcl / (32 * n71_f_t n))) :
    ‖n71_f2_G (n71_f_t n) n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) *
        ∑ j ∈ range (n75_b2_J4 n), n48_dp227 j *
          n60d_g (I * ((Vcl / 8 : ℝ) : ℂ)) n j (n44_tau (n71_f_t n) σ)‖ ≤
      √π * (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
        (1 / n71_f_t n) ^ (k + 4 + ⌈D⌉₊) * Real.exp (n75_b3_xs / n71_f_t n) := by
  have e1 : ((1 : ℝ) : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ)) = I * ((Vcl / 8 : ℝ) : ℂ) := by
    push_cast; ring
  have hσa : |σ| ≤ √15 := by rw [abs_of_nonneg hσ0]; exact hσ
  have h := n75_g_side_pt (s := 1) hD0 hK hn h (Or.inl rfl) (by linarith) hσa
    (ε := ε) (E := E) (by
      rw [e1, hO]; simp only [if_pos]
      congr 2; push_cast; ring) hε hE
  simpa only [e1, if_pos] using h

/-- The side `−λ ≤ σ ≤ 0`. -/
lemma n75_g_side_minus {D : ℝ} {k : ℕ} {K : ℝ} (hD0 : 0 ≤ D)
    (hK : ∀ j : ℕ, ‖n48_dp227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j ∧
      ‖n48_dm227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j)
    {n : ℕ} (hn : 2 ≤ n) (h : n75_g_Cut (n71_f_t n) n (n75_b2_J4 n))
    {σ : ℝ} (hσ0 : -√15 ≤ σ) (hσ : σ ≤ 0) {ε E : ℂ}
    (hO : oeF (I * cexp (-n44_tau (n71_f_t n) σ)) =
      cexp (-(I * Vcl) / (8 * n44_tau (n71_f_t n) σ)) *
        (∑ j ∈ range (n75_b2_J4 n), n48_dm227 j * n44_tau (n71_f_t n) σ ^ j + ε) + E)
    (hε : ‖ε‖ ≤ D / n71_f_t n ^ k * n75_g_W (n71_f_t n) σ (n75_b2_J4 n))
    (hE : ‖E‖ ≤ D * n71_f_t n ^ (-D) * Real.exp (Vcl / (32 * n71_f_t n))) :
    ‖n71_f2_G (n71_f_t n) n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) *
        ∑ j ∈ range (n75_b2_J4 n), n48_dm227 j *
          n60d_g (-(I * ((Vcl / 8 : ℝ) : ℂ))) n j (n44_tau (n71_f_t n) σ)‖ ≤
      √π * (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
        (1 / n71_f_t n) ^ (k + 4 + ⌈D⌉₊) * Real.exp (n75_b3_xs / n71_f_t n) := by
  have e1 : ((-1 : ℝ) : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ)) = -(I * ((Vcl / 8 : ℝ) : ℂ)) := by
    push_cast; ring
  have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
  have hσa : |σ| ≤ √15 := by rw [abs_of_nonpos hσ]; linarith
  have h := n75_g_side_pt (s := -1) hD0 hK hn h (Or.inr rfl) (by linarith) hσa
    (ε := ε) (E := E) (by
      rw [e1, hO]; simp only [if_neg hne]
      congr 2; push_cast; ring) hε hE
  simpa only [e1, if_neg hne] using h

/-- `M + conj M = C⁽⁴⁾_J(n)` for `M = (−i)ⁿ√π·½(1 − i)·Σ_{j<J}(d⁺_j𝔅⁺_j + d⁻_j𝔅⁻_j)`. -/
lemma n75_g_main (J n : ℕ) :
    let M : ℂ := (-I) ^ n * (((√π : ℝ) : ℂ) * ((1 - I) / 2)) *
      ((∑ j ∈ range J, n48_dp227 j * n60d_B (I * ((Vcl / 8 : ℝ) : ℂ)) n j) +
        ∑ j ∈ range J, n48_dm227 j * n60d_B (-(I * ((Vcl / 8 : ℝ) : ℂ))) n j)
    M + starRingEnd ℂ M = (n75_b2_C4 J n : ℂ) := by
  intro M
  rw [Complex.add_conj, n75_b2_C4]
  have e : M = (((√π / 2 : ℝ)) : ℂ) * ((-I) ^ n * (1 - I) * ∑ j ∈ range J,
      (N48.n48_dp227 j * n60d_B (I * ((Vcl / 8 : ℝ) : ℂ)) n j +
        N48.n48_dm227 j * n60d_B (-(I * ((Vcl / 8 : ℝ) : ℂ))) n j)) := by
    simp only [M, ← Finset.sum_add_distrib]; push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  push_cast
  ring

/-- **The sectors at `q = ±i` with the cut `J₄(n)`**, given Lemma P273 (c). -/
theorem n75_g_sectors (H : n75_g_H273c) : ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖(2 * π : ℂ)⁻¹ * ((∫ θ in (π / 2 - √15 * n71_f_t n)..(π / 2 + √15 * n71_f_t n),
        n60d_F (n71_f_t n) n θ) +
      ∫ θ in (3 * π / 2 - √15 * n71_f_t n)..(3 * π / 2 + √15 * n71_f_t n),
        n60d_F (n71_f_t n) n θ) - (n75_b2_C4 (n75_b2_J4 n) n : ℂ)‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) := by
  obtain ⟨t₀, ht₀, D, k, hD0, hT⟩ := n75_g_T227u H
  obtain ⟨K, hK⟩ := n75_g_d_bound H
  have hKp : ∀ j : ℕ, ‖n48_dp227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j := fun j ↦ (hK j).1
  have hKm : ∀ j : ℕ, ‖n48_dm227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j := fun j ↦ (hK j).2
  set Cp := √π * (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1)))
  set kp := k + 4 + ⌈D⌉₊
  set CH := (2 * π)⁻¹ * (2 * Real.exp 1 + 1) * (K * (1 + Real.exp 1))
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hKp 0); simpa using this
  have hCp : 0 ≤ Cp := by positivity
  have hCH : 0 ≤ CH := by positivity
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (lt_min ht₀ (by norm_num : (0 : ℝ) < 0.004))
  refine ⟨2 * (√π * CH * 2 + 8 * Cp), kp + 3, max N₀ 2, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  set t := n71_f_t n with htdef
  set J := n75_b2_J4 n with hJdef
  have ht : 0 < t := n71_f_t_pos hn1
  have htt : t ≤ t₀ := htε.trans (min_le_left _ _)
  have hts : t ≤ 0.004 := htε.trans (min_le_right _ _)
  have hcut : n75_g_Cut t n J := ⟨ht, hts, n71_f_nt hn1, n75_g_J4_le hn1, n75_g_J4_gt hn1⟩
  have hJ1 : 1 ≤ J := hcut.one_le_J
  have h1t := hcut.one_le_inv
  set X := Real.exp (n75_b3_xs / t)
  have hX0 : 0 < X := Real.exp_pos _
  -- the pointwise bounds
  set cp : ℂ := ((√π : ℝ) : ℂ) * ((1 - I) / 2)
  set Ap : ℂ := I * ((Vcl / 8 : ℝ) : ℂ)
  set Am : ℂ := -(I * ((Vcl / 8 : ℝ) : ℂ))
  set G := n71_f2_G t n
  have hGc : Continuous G := n71_f2_continuous_G ht n
  set mP : ℝ → ℂ := fun σ ↦ cp * ∑ j ∈ range J, n48_dp227 j * n60d_g Ap n j (n44_tau t σ)
  set mM : ℝ → ℂ := fun σ ↦ cp * ∑ j ∈ range J, n48_dm227 j * n60d_g Am n j (n44_tau t σ)
  have hgc : ∀ (A : ℂ) (j : ℕ), Continuous fun σ : ℝ ↦ n60d_g A n j (n44_tau t σ) :=
    fun A j ↦ n75_g_continuous_g_line A n j ht
  have hmP : Continuous mP :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hgc Ap j))
  have hmM : Continuous mM :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hgc Am j))
  have hptP : ∀ σ, 0 ≤ σ → σ ≤ √15 → ‖G σ - mP σ‖ ≤ Cp * (1 / t) ^ kp * X := by
    intro σ h0 h1
    have := (hT t σ J ht htt hJ1).1 h0 h1
    obtain ⟨ε, E, hO, hε, hE⟩ := this
    exact n75_g_side_plus hD0 hK hn2 hcut h0 h1 hO hε hE
  have hptM : ∀ σ, -√15 ≤ σ → σ ≤ 0 → ‖G σ - mM σ‖ ≤ Cp * (1 / t) ^ kp * X := by
    intro σ h0 h1
    obtain ⟨ε, E, hO, hε, hE⟩ := (hT t σ J ht htt hJ1).2 h0 h1
    exact n75_g_side_minus hD0 hK hn2 hcut h0 h1 hO hε hE
  -- the integrals
  have h15 : (0 : ℝ) < √15 := by positivity
  have h154 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set RP := ∫ σ in (0 : ℝ)..√15, (G σ - mP σ)
  set RM := ∫ σ in (-√15)..0, (G σ - mM σ)
  have hRP : ‖RP‖ ≤ Cp * (1 / t) ^ kp * X * (√15 - 0) :=
    n71_f_int_le h15.le fun σ h0 h1 ↦ hptP σ h0 h1
  have hRM : ‖RM‖ ≤ Cp * (1 / t) ^ kp * X * (0 - -√15) :=
    n71_f_int_le (by linarith) fun σ h0 h1 ↦ hptM σ h0 h1
  set SP := ∑ j ∈ range J, n48_dp227 j *
    ∫ σ in (0 : ℝ)..√15, n60d_g Ap n j ((t : ℂ) * (1 + σ * I))
  set SM := ∑ j ∈ range J, n48_dm227 j *
    ∫ σ in (-√15)..0, n60d_g Am n j ((t : ℂ) * (1 + σ * I))
  have hintP : ∀ a b : ℝ, ∫ σ in a..b, mP σ = cp * ∑ j ∈ range J, n48_dp227 j *
      ∫ σ in a..b, n60d_g Ap n j ((t : ℂ) * (1 + σ * I)) := by
    intro a b
    simp only [mP]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun j _ ↦ ((hgc Ap j).const_mul _).intervalIntegrable _ _)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; rfl
  have hintM : ∀ a b : ℝ, ∫ σ in a..b, mM σ = cp * ∑ j ∈ range J, n48_dm227 j *
      ∫ σ in a..b, n60d_g Am n j ((t : ℂ) * (1 + σ * I)) := by
    intro a b
    simp only [mM]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun j _ ↦ ((hgc Am j).const_mul _).intervalIntegrable _ _)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; rfl
  have hGP : ∫ σ in (0 : ℝ)..√15, G σ = cp * SP + RP := by
    simp only [RP, SP]
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _) (hmP.intervalIntegrable _ _),
      hintP]
    ring
  have hGM : ∫ σ in (-√15)..0, G σ = cp * SM + RM := by
    simp only [RM, SM]
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _) (hmM.intervalIntegrable _ _),
      hintM]
    ring
  have hsplit : ∫ σ in (-√15)..√15, G σ = (∫ σ in (-√15)..0, G σ) + ∫ σ in (0 : ℝ)..√15, G σ :=
    (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)).symm
  set I1 := ∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ
  have hI1 : I1 = (t : ℂ) * ((-I) ^ n * ∫ σ in (-√15)..√15, G σ) := n71_f2_sector_eq ht n
  have hI2 := n71_f2_sector_conj t n
  -- the Hankel parts
  set BP := ∑ j ∈ range J, n48_dp227 j * n60d_B Ap n j
  set BM := ∑ j ∈ range J, n48_dm227 j * n60d_B Am n j
  have hHP : ‖((t / (2 * π) : ℝ) : ℂ) * SP - BP‖ ≤ CH * (1 / t) ^ 3 * X :=
    n75_g_hankel hKp Ap 0 √15 (Or.inl ⟨rfl, rfl, rfl⟩) n hn2
  have hHM : ‖((t / (2 * π) : ℝ) : ℂ) * SM - BM‖ ≤ CH * (1 / t) ^ 3 * X :=
    n75_g_hankel hKm Am (-√15) 0 (Or.inr ⟨rfl, rfl, rfl⟩) n hn2
  set M := (-I) ^ n * cp * (BP + BM)
  have hM : M + starRingEnd ℂ M = (n75_b2_C4 J n : ℂ) := n75_g_main J n
  set Err := (-I) ^ n * (cp * (((t / (2 * π) : ℝ) : ℂ) * SP - BP) +
    cp * (((t / (2 * π) : ℝ) : ℂ) * SM - BM) + (2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM))
  have hZ : (2 * π : ℂ)⁻¹ * I1 = M + Err := by
    rw [hI1, hsplit, hGP, hGM]
    simp only [M, Err]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hconj : starRingEnd ℂ ((2 * π : ℂ)⁻¹ * I1) = (2 * π : ℂ)⁻¹ * starRingEnd ℂ I1 := by
    rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hexpr : (2 * π : ℂ)⁻¹ * (I1 + starRingEnd ℂ I1) - (n75_b2_C4 J n : ℂ) =
      Err + starRingEnd ℂ Err := by
    rw [mul_add, ← hconj, hZ, map_add, ← hM]; ring
  -- the error
  have hcp : ‖cp‖ ≤ √π := by
    simp only [cp]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : ‖(1 - I : ℂ) / 2‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num)]
      exact (norm_sub_le _ _).trans (by simp; norm_num)
    calc √π * ‖(1 - I : ℂ) / 2‖ ≤ √π * 1 := by gcongr
      _ = √π := mul_one _
  have h2π : ‖(2 * π : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have ht1 : t ≤ 1 := by linarith
  have hp3 : (1 / t) ^ 3 ≤ (1 / t) ^ (kp + 3) := pow_le_pow_right₀ h1t (by omega)
  have hpk : t * (1 / t) ^ kp ≤ (1 / t) ^ (kp + 3) := by
    calc t * (1 / t) ^ kp ≤ 1 * (1 / t) ^ kp := by gcongr
      _ = (1 / t) ^ kp := one_mul _
      _ ≤ _ := pow_le_pow_right₀ h1t (by omega)
  have hErr : ‖Err‖ ≤ (√π * CH * 2 + 8 * Cp) * (1 / t) ^ (kp + 3) * X := by
    simp only [Err]
    rw [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
    have hR : ‖(t : ℂ) * RP‖ + ‖(t : ℂ) * RM‖ ≤ 8 * Cp * (1 / t) ^ (kp + 3) * X := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hRP' : ‖RP‖ ≤ Cp * (1 / t) ^ kp * X * 4 := by
        refine hRP.trans ?_; gcongr; linarith
      have hRM' : ‖RM‖ ≤ Cp * (1 / t) ^ kp * X * 4 := by
        refine hRM.trans ?_; gcongr; linarith
      have e1 : t * (Cp * (1 / t) ^ kp * X * 4) = 4 * Cp * (t * (1 / t) ^ kp) * X := by ring
      have e2 : 4 * Cp * (t * (1 / t) ^ kp) * X ≤ 4 * Cp * (1 / t) ^ (kp + 3) * X := by gcongr
      have := mul_le_mul_of_nonneg_left hRP' ht.le
      have := mul_le_mul_of_nonneg_left hRM' ht.le
      linarith
    have h1 : ‖cp * (((t / (2 * π) : ℝ) : ℂ) * SP - BP)‖ ≤ √π * (CH * (1 / t) ^ 3 * X) := by
      rw [norm_mul]; exact mul_le_mul hcp hHP (norm_nonneg _) (Real.sqrt_nonneg _)
    have h2 : ‖cp * (((t / (2 * π) : ℝ) : ℂ) * SM - BM)‖ ≤ √π * (CH * (1 / t) ^ 3 * X) := by
      rw [norm_mul]; exact mul_le_mul hcp hHM (norm_nonneg _) (Real.sqrt_nonneg _)
    have h3 : ‖(2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖ ≤
        8 * Cp * (1 / t) ^ (kp + 3) * X := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) h2π).trans ?_
      exact (norm_add_le _ _).trans hR
    have h4 : √π * (CH * (1 / t) ^ 3 * X) ≤ √π * (CH * (1 / t) ^ (kp + 3) * X) := by gcongr
    calc ‖cp * (((t / (2 * π) : ℝ) : ℂ) * SP - BP) + cp * (((t / (2 * π) : ℝ) : ℂ) * SM - BM) +
          (2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖
        ≤ ‖cp * (((t / (2 * π) : ℝ) : ℂ) * SP - BP)‖ +
          ‖cp * (((t / (2 * π) : ℝ) : ℂ) * SM - BM)‖ +
          ‖(2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖ := norm_add₃_le
      _ ≤ √π * (CH * (1 / t) ^ 3 * X) + √π * (CH * (1 / t) ^ 3 * X) +
          8 * Cp * (1 / t) ^ (kp + 3) * X := add_le_add (add_le_add h1 h2) h3
      _ ≤ √π * (CH * (1 / t) ^ (kp + 3) * X) + √π * (CH * (1 / t) ^ (kp + 3) * X) +
          8 * Cp * (1 / t) ^ (kp + 3) * X := by linarith
      _ = _ := by ring
  rw [hI2, hexpr]
  calc ‖Err + starRingEnd ℂ Err‖ ≤ ‖Err‖ + ‖starRingEnd ℂ Err‖ := norm_add_le _ _
    _ = 2 * ‖Err‖ := by rw [Complex.norm_conj]; ring
    _ ≤ 2 * ((√π * CH * 2 + 8 * Cp) * (1 / t) ^ (kp + 3) * X) := by gcongr
    _ = _ := by ring

end MockTheta.N75
