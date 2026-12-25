module

public import QSeries.Analytic.SinBernoulli
public import QSeries.Analytic.FaddeevLeading
import Mathlib.Tactic

/-!
# The Laurent expansion of `1/sinh u` with a remainder bound for complex `u`

Notation: `B_n(x) = (Polynomial.bernoulli n).eval x`, `sb_ch j = B_{2j}(½)·4^j/(2j)!` (the Taylor
coefficients of `u/sinh u`, `QSeries.Analytic.sb_ch`).

* `n63_f_sinh_taylor`: `|sinh u − Σ_{k<K} u^{2k+1}/(2k+1)!| ≤ |u|^{2K+1}e^{|u|}` for complex `u`;
* `n63_f_u_div_sinh`: `|u/sinh u − Σ_{j<K} sb_ch j·u^{2j}| ≤ A_K|u|^{2K}` for `0 < |u| ≤ 1`;
* `n63_f_inv_sinh`: for `K ≥ 1`, `L > 0` there is `C_{K,L}` with
  `|1/sinh u − Σ_{j<K} sb_ch j·u^{2j}/u| ≤ C_{K,L}|u|^{2K−1}` for all complex `u ≠ 0` with
  `|u| ≤ 1` or `|u| ≤ L·|Re u|` (the complex counterpart of `sb_inv_sinh`).
-/

@[expose] public section

open Finset
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

/-- `Σ_{m<2K+1} (uᵐ − (−u)ᵐ)/m! = 2·Σ_{k<K} u^{2k+1}/(2k+1)!` in `ℂ`. -/
lemma n63_f_sum_odd (u : ℂ) (K : ℕ) :
    ∑ m ∈ range (2 * K + 1), (u ^ m / (m.factorial : ℂ) - (-u) ^ m / (m.factorial : ℂ)) =
      2 * ∑ k ∈ range K, u * (((1 / (2 * k + 1)! : ℝ) : ℂ) * (u ^ 2) ^ k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have e1 : (-u) ^ (2 * K + 1) = -u ^ (2 * K + 1) := by
      rw [pow_succ, pow_mul, pow_succ u, pow_mul]; ring
    have e2 : (-u) ^ (2 * K + 1 + 1) = u ^ (2 * K + 1 + 1) := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul, pow_mul]; ring
    rw [e1, e2, ← pow_mul]
    rw [show u ^ (2 * K + 1) = u * u ^ (2 * K) by ring]
    push_cast
    ring

/-- `|sinh u − Σ_{k<K} u^{2k+1}/(2k+1)!| ≤ |u|^{2K+1}e^{|u|}` for complex `u`. -/
theorem n63_f_sinh_taylor (u : ℂ) (K : ℕ) :
    ‖Complex.sinh u - ∑ k ∈ range K, u * (((1 / (2 * k + 1)! : ℝ) : ℂ) * (u ^ 2) ^ k)‖ ≤
      ‖u‖ ^ (2 * K + 1) * Real.exp ‖u‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp u (2 * K + 1)
  have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) (2 * K + 1)
  rw [norm_neg] at h2
  have e : Complex.sinh u - ∑ k ∈ range K, u * (((1 / (2 * k + 1)! : ℝ) : ℂ) * (u ^ 2) ^ k) =
      ((Complex.exp u - ∑ m ∈ range (2 * K + 1), u ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-u) - ∑ m ∈ range (2 * K + 1), (-u) ^ m / (m.factorial : ℂ))) / 2 := by
    rw [Complex.sinh]
    have := n63_f_sum_odd u K
    rw [sum_sub_distrib] at this
    linear_combination (1 / 2 : ℂ) * this
  rw [e, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- `|u/sinh u − Σ_{j<K} B_{2j}(½)4^j/(2j)!·u^{2j}| ≤ A_K|u|^{2K}` for complex `0 < |u| ≤ 1`. -/
theorem n63_f_u_div_sinh (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 →
      Complex.sinh u ≠ 0 ∧
      ‖u / Complex.sinh u - ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)‖ ≤ A * ‖u‖ ^ (2 * K) := by
  obtain ⟨Q, hQ⟩ := sb_poly_dvd_gen (s := fun k ↦ 1 / (2 * k + 1)!) sb_rec_sinh K
  set P := ∑ j ∈ range K, Polynomial.C (sb_ch j) * Polynomial.X ^ j with hP
  set T := ∑ k ∈ range K, Polynomial.C ((fun k : ℕ ↦ (1 / (2 * k + 1)! : ℝ)) k) *
    Polynomial.X ^ k with hT
  set Qc := Q.map Complex.ofRealHom
  set Pc := P.map Complex.ofRealHom
  obtain ⟨CQ, hCQ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (Qc.continuous (R := ℂ)).continuousOn
  obtain ⟨CP, hCP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (Pc.continuous (R := ℂ)).continuousOn
  set B := max CQ 0 + max CP 0 * Real.exp 1 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨9 / 7 * B, by positivity, fun u h0 h1 ↦ ?_⟩
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 h0
  set y := u ^ 2 with hy
  have hys : y ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hy, norm_pow]
    exact pow_le_one₀ hu0.le h1
  have hev := congrArg (Polynomial.eval y ∘ Polynomial.map Complex.ofRealHom) hQ
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at hev
  have hPe : Pc.eval y = ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j) := by
    simp only [Pc, hP, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hy, ← pow_mul]; rfl
  have hTe : u * (T.map Complex.ofRealHom).eval y =
      ∑ k ∈ range K, u * (((1 / (2 * k + 1)! : ℝ) : ℂ) * (u ^ 2) ^ k) := by
    simp only [hT, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_sum]
    rfl
  have hgu := n63_f_sinh_taylor u K
  rw [← hTe] at hgu
  rw [← hPe]
  set p := Pc.eval y
  set q := Qc.eval y
  set ρ := Complex.sinh u - u * (T.map Complex.ofRealHom).eval y with hρ
  have hs := norm_sinh_sub_self_le h1
  have hS : 7 / 9 * ‖u‖ ≤ ‖Complex.sinh u‖ := by
    have := norm_sub_norm_le u (u - Complex.sinh u)
    rw [sub_sub_cancel, norm_sub_rev] at this
    nlinarith [pow_le_one₀ hu0.le h1 (n := 2)]
  have hg0 : Complex.sinh u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS; nlinarith
  refine ⟨hg0, ?_⟩
  have hgp : 0 < ‖Complex.sinh u‖ := norm_pos_iff.2 hg0
  have key : u / Complex.sinh u - p = (-(u * y ^ K * q) - p * ρ) / Complex.sinh u := by
    field_simp
    rw [hρ]
    linear_combination (-u) * hev
  have hq : ‖q‖ ≤ max CQ 0 := (hCQ y hys).trans (le_max_left _ _)
  have hp : ‖p‖ ≤ max CP 0 := (hCP y hys).trans (le_max_left _ _)
  have hyK : ‖y ^ K‖ = ‖u‖ ^ (2 * K) := by rw [hy, ← pow_mul, norm_pow]
  have huK : ‖u‖ ^ (2 * K + 1) = ‖u‖ * ‖u‖ ^ (2 * K) := by rw [pow_succ]; ring
  have he : Real.exp ‖u‖ ≤ Real.exp 1 := Real.exp_le_exp.2 h1
  have hnum : ‖-(u * y ^ K * q) - p * ρ‖ ≤ ‖u‖ * ‖u‖ ^ (2 * K) * B := by
    calc ‖-(u * y ^ K * q) - p * ρ‖ ≤ ‖u * y ^ K * q‖ + ‖p * ρ‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ ‖u‖ * ‖u‖ ^ (2 * K) * max CQ 0 + max CP 0 * (‖u‖ * ‖u‖ ^ (2 * K) * Real.exp 1) := by
          rw [norm_mul, norm_mul, norm_mul, hyK]
          gcongr
          calc ‖ρ‖ ≤ ‖u‖ ^ (2 * K + 1) * Real.exp ‖u‖ := hgu
            _ ≤ ‖u‖ * ‖u‖ ^ (2 * K) * Real.exp 1 := by rw [huK]; gcongr
      _ = _ := by rw [hB]; ring
  rw [key, norm_div, div_le_iff₀ hgp]
  refine hnum.trans ?_
  calc ‖u‖ * ‖u‖ ^ (2 * K) * B = 7 / 9 * ‖u‖ * (9 / 7 * B * ‖u‖ ^ (2 * K)) := by ring
    _ ≤ ‖Complex.sinh u‖ * (9 / 7 * B * ‖u‖ ^ (2 * K)) := by gcongr
    _ = _ := by ring

/-- **The Laurent expansion of `1/sinh` in a double sector**: for every `K ≥ 1` and `L > 0` there
is `C_{K,L} ≥ 0` with `sinh u ≠ 0` and
`|1/sinh u − Σ_{j<K} B_{2j}(½)·4^j/(2j)!·u^{2j}/u| ≤ C_{K,L}·|u|^{2K−1}` for all complex `u ≠ 0`
with `|u| ≤ 1` or `|u| ≤ L·|Re u|`. -/
theorem n63_f_inv_sinh {K : ℕ} (hK : 1 ≤ K) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ L * |u.re|) →
      Complex.sinh u ≠ 0 ∧
      ‖1 / Complex.sinh u - ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j) / u‖ ≤
        C * ‖u‖ ^ (2 * K - 1) := by
  obtain ⟨A, hA0, hA⟩ := n63_f_u_div_sinh K
  set S := ∑ j ∈ range K, |sb_ch j| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨max A (L + S), le_max_of_le_left hA0, fun u h0 hcone ↦ ?_⟩
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 h0
  have hsum : ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j) / u =
      (∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)) / u := by rw [sum_div]
  rw [hsum]
  have hK1 : 2 * K = 2 * K - 1 + 1 := by omega
  rcases le_or_gt ‖u‖ 1 with h1 | h1
  · obtain ⟨hs0, h⟩ := hA u h0 h1
    refine ⟨hs0, ?_⟩
    have e : 1 / Complex.sinh u - (∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)) / u =
        (u / Complex.sinh u - ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)) / u := by
      field_simp
    rw [e, norm_div, div_le_iff₀ hu0]
    have hp : ‖u‖ ^ (2 * K) = ‖u‖ ^ (2 * K - 1) * ‖u‖ := by rw [← pow_succ, ← hK1]
    calc _ ≤ A * ‖u‖ ^ (2 * K) := h
      _ = A * ‖u‖ ^ (2 * K - 1) * ‖u‖ := by rw [hp]; ring
      _ ≤ max A (L + S) * ‖u‖ ^ (2 * K - 1) * ‖u‖ := by gcongr; exact le_max_left _ _
  · have hpow : 1 ≤ ‖u‖ ^ (2 * K - 1) := one_le_pow₀ h1.le
    have hre : ‖u‖ ≤ L * |u.re| := hcone.resolve_left (not_le.2 h1)
    have hsh : 1 / L ≤ ‖Complex.sinh u‖ := by
      have h3 := norm_sinh_ge u
      have h4 : |u.re| ≤ (Real.exp |u.re| - Real.exp (-|u.re|)) / 2 := by
        have := Real.self_le_sinh_iff.2 (abs_nonneg u.re)
        rwa [Real.sinh_eq] at this
      have h5 : 1 / L ≤ |u.re| := by
        rw [div_le_iff₀ hL]; linarith
      linarith
    have hs0 : Complex.sinh u ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hsh; have := one_div_pos.2 hL; linarith
    refine ⟨hs0, ?_⟩
    have hinv : ‖1 / Complex.sinh u‖ ≤ L := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 hs0)]
      rw [div_le_iff₀ hL] at hsh; linarith
    have hterm : ∀ j ∈ range K, ‖(sb_ch j : ℂ) * u ^ (2 * j)‖ / ‖u‖ ≤
        |sb_ch j| * ‖u‖ ^ (2 * K - 1) := by
      intro j hj
      have hjK : j < K := mem_range.1 hj
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
      gcongr
      rw [div_le_iff₀ hu0, ← pow_succ, ← hK1]
      exact pow_le_pow_right₀ h1.le (by omega)
    have hT : ‖(∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)) / u‖ ≤ S * ‖u‖ ^ (2 * K - 1) := by
      rw [norm_div, hS, sum_mul, div_le_iff₀ hu0]
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j hj ↦ ?_
      have := hterm j hj
      rwa [div_le_iff₀ hu0] at this
    calc _ ≤ ‖1 / Complex.sinh u‖ + ‖(∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j)) / u‖ :=
          norm_sub_le _ _
      _ ≤ L * ‖u‖ ^ (2 * K - 1) + S * ‖u‖ ^ (2 * K - 1) := by
          gcongr
          nlinarith
      _ = (L + S) * ‖u‖ ^ (2 * K - 1) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end QSeries.Analytic
