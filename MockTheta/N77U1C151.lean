module

public import MockTheta.N77U1P392
public import MockTheta.Theorem242
import Mathlib.Tactic

/-!
# v282 Corollary 151: radial limits of `f(z; q) − B₀(z; q)` at even roots of unity

For `ζ` primitive of order `2k` and `q = ζe^{−t}`, `t → 0⁺`:
`f(z; q) − B₀(z; q) → −(2ζ/z)Σ_{n<k}(ζ/z)ⁿζ^{n(n+1)/2}(−ζ; ζ)_n`. We prove this for `|z| ≥ 1`
(`n77_u1_cor151`): then `w = q/z` has `|w| ≤ 1` and the terms of `F(w; q)` with `n ≥ k` are
dominated uniformly by the bounds of `v231` Theorem 242. For small `|z|` the statement is false
(numerically, `z = 0.1`, `ζ = −1`: `f − B₀` is unbounded as `t → 0⁺`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.V231

/-- `(1 + mt/δ)^{m−1} ≤ 16/15` for `0 < t ≤ δ/(16m²)` (as in `theorem242`). -/
lemma n77_u1_ht16 {m : ℕ} (hm0 : 0 < m) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (htt : t ≤ δ / (16 * m ^ 2)) : (1 + m * t / δ) ^ (m - 1) ≤ 16 / 15 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hx : m * t / δ ≤ 1 / (16 * m) := by
    rw [div_le_div_iff₀ hδ (by positivity)]
    have := mul_le_mul_of_nonneg_left htt (by positivity : (0 : ℝ) ≤ 16 * m ^ 2)
    field_simp at this
    nlinarith
  have h0 : 0 ≤ m * t / δ := by positivity
  have h1 : (1 + m * t / δ) ^ (m - 1) ≤ (1 + m * t / δ) ^ m :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)
  have h2 : (1 + m * t / δ) ^ m ≤ Real.exp (m * (m * t / δ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m * t / δ)]) m
  have h3 : Real.exp (m * (m * t / δ)) ≤ Real.exp (1 / 16) := by
    refine Real.exp_le_exp.2 ?_
    calc (m : ℝ) * (m * t / δ) ≤ m * (1 / (16 * m)) := by gcongr
      _ = 1 / 16 := by field_simp
  have h4 : Real.exp (1 / 16) ≤ 16 / 15 := by
    have := Real.add_one_le_exp (-(1 / 16))
    have hx : Real.exp (1 / 16) * Real.exp (-(1 / 16)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 16)]
  linarith

lemma n77_u1_zq {h m : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) : ‖zeta h m‖ = 1 :=
  norm_eq_one_of_pow_eq_one (zeta_prim hm0 hh).pow_eq_one hm0.ne'

lemma n77_u1_pochN_le {q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖pochN q n‖ ≤ 2 ^ n := by
  rw [pochN, norm_prod]
  calc _ ≤ ∏ _k ∈ range n, (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg q) hq (n := k + 1)]
    _ = 2 ^ n := by rw [prod_const, card_range]

lemma n77_u1_pochN_zero {h m : ℕ} (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {n : ℕ}
    (hn : m / 2 ≤ n) : pochN (zeta h m) n = 0 := by
  rw [pochN]
  have h2 : 0 < m / 2 := by obtain ⟨r, rfl⟩ := hm; omega
  refine prod_eq_zero (i := m / 2 - 1) (mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel h2, zeta_half hm0 hm hh]
  ring

/-- **Radial limit of `F(cq; q)`** at an even root of unity for `|c| ≤ 1`:
`F(cq; q) → Σ_{n<m/2}(cζ)ⁿζ^{n(n+1)/2}(−ζ; ζ)_n` as `q = ζe^{−t}`, `t → 0⁺`. -/
theorem n77_u1_radial (m : ℕ) (hm0 : 0 < m) (hm : Even m) {h : ℕ} (hh : h.Coprime m) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    Tendsto (fun t : ℝ ↦ Fz (c * (zeta h m * cexp (-t))) (zeta h m * cexp (-t))) (𝓝[>] 0)
      (𝓝 (∑ n ∈ range (m / 2),
        (c * zeta h m) ^ n * zeta h m ^ (n * (n + 1) / 2) * pochN (zeta h m) n)) := by
  obtain ⟨δ, hδ, hδm⟩ := exists_delta hm0
  obtain ⟨s, hs0, hs1, hsn⟩ := floor_geom hm0
  have hn1 := n77_u1_zq hm0 hh
  set ζ := zeta h m
  set K₁ : ℝ := m / 2 * 4 ^ m * (5 / 2) * (10 / 9)
  set t₀ : ℝ := δ / (16 * m ^ 2)
  have ht₀ : 0 < t₀ := by positivity
  set bound : ℕ → ℝ := fun n ↦ (if n < m / 2 then (2 : ℝ) ^ n else 0) + t₀ * K₁ * s ^ n
  have hsum : Summable bound := by
    refine Summable.add ?_ ((summable_geometric_of_lt_one hs0 hs1).mul_left _)
    refine summable_of_ne_finset_zero (s := range (m / 2)) fun n hn ↦ ?_
    have : ¬ n < m / 2 := by simpa using hn
    simp [this]
  have hlim : ∀ n : ℕ, (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      if n < m / 2 then (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n else 0 := fun n ↦ by
    split_ifs with hn
    · rfl
    · rw [n77_u1_pochN_zero hm0 hm hh (by omega), mul_zero]
  have hg : ∑' n : ℕ, (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      ∑ n ∈ range (m / 2), (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n := by
    rw [tsum_eq_sum (s := range (m / 2)) fun n hn ↦ ?_]
    have : ¬ n < m / 2 := by simpa using hn
    rw [hlim n]; simp [this]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_) ?_
  · have hcont : Continuous fun t : ℝ ↦
        (c * (ζ * cexp (-t))) ^ n * (ζ * cexp (-t)) ^ (n * (n + 1) / 2) *
          pochN (ζ * cexp (-t)) n := by
      simp only [pochN]
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht n
    obtain ⟨ht0, htt⟩ := ht
    have hq : ζ * cexp (-t) = ζ * (Real.exp (-t) : ℂ) := by
      rw [ofReal_exp]; push_cast; ring_nf
    have he1 : Real.exp (-t) ≤ 1 := by
      have := Real.exp_le_exp.2 (show -t ≤ 0 by linarith); rwa [Real.exp_zero] at this
    have hqn : ‖ζ * (Real.exp (-t) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact he1
    simp only [hq]
    set q := ζ * (Real.exp (-t) : ℂ)
    have hsplit : ‖(c * q) ^ n * q ^ (n * (n + 1) / 2) * pochN q n‖ ≤
        ‖(1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * pochN q n‖ := by
      rw [one_pow, one_mul, mul_assoc, norm_mul _ (_ * _), mul_pow, norm_mul (c ^ n)]
      have h1 : ‖c ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
      have h2 : ‖q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqn
      have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      nlinarith [norm_nonneg (q ^ (n * (n + 1) / 2) * pochN q n)]
    refine hsplit.trans ?_
    by_cases hn : n < m / 2
    · rw [one_pow, one_mul, norm_mul, norm_pow]
      have h1 : ‖q‖ ^ (n * (n + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hqn
      have h2 := n77_u1_pochN_le hqn n
      simp only [bound, hn, ite_true]
      have : 0 ≤ t₀ * K₁ * s ^ n := by positivity
      nlinarith [norm_nonneg (pochN q n)]
    · have ht16 := n77_u1_ht16 hm0 hδ ht0 htt.le
      have := tail_term_le hm0 hm hh hδ hδm ht0 ht16 hsn (z := 1) (by simp) (n := n) (by omega)
      simp only [bound, hn, ite_false, zero_add]
      refine this.trans ?_
      change t * K₁ * s ^ n ≤ t₀ * K₁ * s ^ n
      have hK : 0 ≤ K₁ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htt.le hK) (by positivity)

lemma n77_u1_F_eq_Fz (q w : ℂ) : n21_F q w = Fz w q := by
  rw [n21_F, Fz]
  refine tsum_congr fun n ↦ ?_
  rw [n77_u1_negpoch, pochN]
  ring

/-- **v282 Corollary 151, for `|z| ≥ 1`.** Let `k ≥ 1`, `gcd(h, 2k) = 1`, `ζ = e^{2πih/(2k)}`
and `|z| ≥ 1`. As `q = ζe^{−t}`, `t → 0⁺`,
`f(z; q) − B₀(z; q) → −(2ζ/z)Σ_{n=0}^{k−1}(ζ/z)ⁿζ^{n(n+1)/2}(−ζ; ζ)_n`.

Scope: only `|z| ≥ 1`; the text claims all `z ∈ ℂ*`, which is false for small `|z|` (e.g.
`z = 0.1`, `ζ = −1`: `f − B₀` is unbounded as `t → 0⁺`). `f = n77_u1_f`, `B₀ = n77_u1_B0`.
[formalises: v282 Corollary 151 (for |z| ≥ 1)] -/
theorem n77_u1_cor151 (k : ℕ) (hk : 1 ≤ k) {h : ℕ} (hh : h.Coprime (2 * k)) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    Tendsto (fun t : ℝ ↦ n77_u1_f z (zeta h (2 * k) * cexp (-t)) -
        n77_u1_B0 z (zeta h (2 * k) * cexp (-t))) (𝓝[>] 0)
      (𝓝 (-(2 * zeta h (2 * k) / z) * ∑ n ∈ range k, (zeta h (2 * k) / z) ^ n *
        zeta h (2 * k) ^ (n * (n + 1) / 2) * (-zeta h (2 * k); zeta h (2 * k))_n)) := by
  have hm0 : 0 < 2 * k := by omega
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  have hc : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  have hn1 := n77_u1_zq hm0 hh
  set ζ := zeta h (2 * k)
  have hR := n77_u1_radial (2 * k) hm0 (even_two_mul k) hh hc
  rw [show 2 * k / 2 = k by omega] at hR
  have hq : Tendsto (fun t : ℝ ↦ ζ * cexp (-t)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ ↦ ζ * cexp (-t) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hT := ((hq.const_mul (-2)).div_const z).mul hR
  have hval : -2 * ζ / z * ∑ n ∈ range k, (z⁻¹ * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      -(2 * ζ / z) * ∑ n ∈ range k, (ζ / z) ^ n * ζ ^ (n * (n + 1) / 2) * (-ζ; ζ)_n := by
    rw [show -2 * ζ / z = -(2 * ζ / z) by ring]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    rw [n77_u1_negpoch, pochN, div_eq_inv_mul]
  rw [hval] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  set q := ζ * cexp (-t)
  have hnq : ‖q‖ = Real.exp (-t) := by
    rw [norm_mul, hn1, one_mul, norm_exp]; simp
  have hq1 : ‖q‖ < 1 := by
    rw [hnq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnq; exact (Real.exp_pos _).ne' hnq.symm
  have := (n77_u1_lemmaP392_1 hq0 hq1 hz0).2.2.1
  rw [this, n77_u1_F_eq_Fz, show q / z = z⁻¹ * q by ring]
  ring

end MockTheta.N77
