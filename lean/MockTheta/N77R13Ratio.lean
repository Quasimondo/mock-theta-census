module

public import MockTheta.N77R12Prod
import Mathlib.Tactic

/-!
# v281 Lemma P391: `F_r(z)/(q; q)_∞` away from `z = 0`

At an odd cusp, with `w = 2k²tz` in the cone `Re W ≥ (3/10)|W|`, `|W| ≥ ε`, and `|t|` small:

  `F_r(W/(2k²t))/(q; q)_∞ = (2kt/2π)^{1/2}·exp(H(W)/(2k²t) − (r + n + 3/2)W/(2k) − t·c_r
      + Λ_r(W) + E)`,   `|E| ≤ C|t|`   (`n77_r13_ratio`),

with `H(W) = π²/6 − Li₂(e^{−W}) − W²/4` (`n77_r13_H`) and
`Λ_r(W) = Σ_{b≤k}(½ − b/k) log(1 − η^b x) − Σ_{b<k}(½ − b/k) log(1 − η^b) − Σ_{b≤r} log(1 − η^b x)`,
`x = e^{−W/k}`, `η = ζ²` (`n77_r13_Lam`). It combines the numerator `n77_r12_num`, the
denominator `n77_r12_den`, Dedekind's `η` for `(e^{−2kt}; e^{−2kt})_∞` (`n77_r12_eta_Q`) and the
finite product `(xq; q)_r`, whose factors are `(1 − η^b x)(1 + O(|t|))`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `H(W) = π²/6 − Li₂(e^{−W}) − W²/4`. -/
def n77_r13_H (W : ℂ) : ℂ := ((π ^ 2 / 6 : ℝ) : ℂ) - li2 (cexp (-W)) - W ^ 2 / 4

/-- `Λ_r(W)`: the `O(1)` part of the exponent of `F_r/(q; q)_∞`. -/
def n77_r13_Lam (h : ℤ) (k r : ℕ) (W : ℂ) : ℂ :=
  ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
      Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) -
    ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) * Complex.log (1 - n77_r12_eta h k ^ (j + 1)) -
    ∑ i ∈ range r, Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (i + 1))

/-- One factor of the finite product: `1 − ae^{−s} = exp(log(1 − a) + log(1 + u))`,
`|u| ≤ |s|/δ`. -/
lemma n77_r13_factor {a s : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : ‖a‖ ≤ 1) (hs : 0 ≤ s.re)
    (hg : δ ≤ ‖1 - a‖) (hsm : ‖s‖ / δ ≤ 1 / 2) :
    ∃ u : ℂ, ‖u‖ ≤ ‖s‖ / δ ∧ 1 - a * cexp (-s) =
      cexp (Complex.log (1 - a) + Complex.log (1 + u)) := by
  have h1 : 1 - a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hg; linarith
  refine ⟨a * (1 - cexp (-s)) / (1 - a), ?_, ?_⟩
  · rw [norm_div, norm_mul, div_le_div_iff₀ (norm_pos_iff.2 h1) hδ]
    have := n77_r11_norm_one_sub_exp_le hs
    calc ‖a‖ * ‖1 - cexp (-s)‖ * δ ≤ 1 * ‖s‖ * δ := by gcongr
      _ ≤ ‖s‖ * ‖1 - a‖ := by rw [one_mul]; gcongr
  · have hu : ‖a * (1 - cexp (-s)) / (1 - a)‖ ≤ 1 / 2 := by
      refine le_trans ?_ hsm
      rw [norm_div, norm_mul, div_le_div_iff₀ (norm_pos_iff.2 h1) hδ]
      have := n77_r11_norm_one_sub_exp_le hs
      calc ‖a‖ * ‖1 - cexp (-s)‖ * δ ≤ 1 * ‖s‖ * δ := by gcongr
        _ ≤ ‖s‖ * ‖1 - a‖ := by rw [one_mul]; gcongr
    have h2 : 1 + a * (1 - cexp (-s)) / (1 - a) ≠ 0 := by
      intro h0
      have : ‖a * (1 - cexp (-s)) / (1 - a)‖ = 1 := by
        rw [show a * (1 - cexp (-s)) / (1 - a) = -1 by linear_combination h0, norm_neg, norm_one]
      linarith
    rw [Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2]
    field_simp
    ring

/-- **`F_r/(q; q)_∞` away from `w = 0`.** -/
theorem n77_r13_ratio {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < d₀ → ∀ n r : ℕ, r < k →
      ∀ W : ℂ, 3 / 10 * ‖W‖ ≤ W.re → ε ≤ ‖W‖ → ∃ E : ℂ, ‖E‖ ≤ C * ‖t‖ ∧
        n77_r12_F h k n r t (W / (2 * k ^ 2 * t)) /
            qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) =
          ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) * cexp (n77_r13_H W / (2 * k ^ 2 * t) -
            ((r : ℂ) + n + 3 / 2) * W / (2 * k) - t * (n77_r12_c n r : ℂ) +
              n77_r13_Lam h k r W + E) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨C1, hC1, hnum⟩ := n77_r12_num hk hc hε
  obtain ⟨C2, hC2, hden⟩ := n77_r12_den hk hc
  obtain ⟨C3, hC3, heta⟩ := n77_r12_eta_Q hk0
  obtain ⟨δ, hδ, -, hgap⟩ := n77_r12_num_gap hk hc hε
  refine ⟨C1 + C2 + k / 12 + C3 + k * (3 / 2 * (2 * k / δ)), by positivity,
    min (1 / k) (δ / (4 * k)), lt_min (by positivity) (by positivity),
    fun t ht htd n r hr W hW hWε ↦ ?_⟩
  have htre := n77_r10_Sec_re ht
  have ht0 : t ≠ 0 := ht.1
  have htk : ‖t‖ < 1 / k := htd.trans_le (min_le_left _ _)
  have htδ : ‖t‖ < δ / (4 * k) := htd.trans_le (min_le_right _ _)
  set x := cexp (-(W / k)) with hxdef
  set q := n77_r12_q h k t with hqdef
  have hx : ‖x‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos,
      show (W / k) = ((1 / k : ℝ) : ℂ) * W by push_cast; ring, re_ofReal_mul]
    exact mul_nonneg (by positivity) (le_trans (by positivity) hW)
  have hq1 : ‖q‖ < 1 := n77_r12_norm_q_lt h k htre
  obtain ⟨E1, hE1, hN⟩ := hnum t ht W hW hWε
  obtain ⟨E2, hE2, hD⟩ := hden t ht
  obtain ⟨L, hL, hEt⟩ := heta t ht htk
  -- the finite product
  have hfac : ∀ i : ℕ, ∃ u : ℂ, i < r → ‖u‖ ≤ 2 * k * ‖t‖ / δ ∧
      1 - x * q * q ^ i =
        cexp (Complex.log (1 - x * n77_r12_eta h k ^ (i + 1)) + Complex.log (1 + u)) := by
    intro i
    by_cases hi : i < r
    · have hs : 0 ≤ (2 * t * ((i + 1 : ℕ) : ℂ)).re := by
        rw [show (2 * t * ((i + 1 : ℕ) : ℂ)) = ((2 * (i + 1 : ℕ) : ℝ) : ℂ) * t by push_cast; ring,
          re_ofReal_mul]; positivity
      have hsn : ‖2 * t * ((i + 1 : ℕ) : ℂ)‖ ≤ 2 * k * ‖t‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
        have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
        nlinarith [norm_nonneg t]
      have hg := hgap t ht W hW hWε i (by omega) 0 le_rfl
      simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hg
      have hsm : ‖2 * t * ((i + 1 : ℕ) : ℂ)‖ / δ ≤ 1 / 2 := by
        rw [div_le_iff₀ hδ]
        have : 2 * k * ‖t‖ ≤ δ / 2 := by
          rw [lt_div_iff₀ (by positivity)] at htδ; nlinarith
        linarith
      obtain ⟨u, hu, he⟩ := n77_r13_factor hδ
        (by rw [norm_mul, norm_pow, n77_r12_norm_eta, one_pow, mul_one]; exact hx) hs hg hsm
      refine ⟨u, fun _ ↦ ⟨hu.trans (by gcongr), ?_⟩⟩
      rw [← he, mul_assoc, ← pow_succ', hqdef, n77_r12_q_pow, hxdef]
      ring_nf
    · exact ⟨0, fun h' ↦ absurd h' hi⟩
  choose u hu using hfac
  have hP : qPochhammer (x * q) q r = cexp (∑ i ∈ range r,
      (Complex.log (1 - x * n77_r12_eta h k ^ (i + 1)) + Complex.log (1 + u i))) := by
    rw [Complex.exp_sum, qPochhammer]
    exact prod_congr rfl fun i hi ↦ (hu i (mem_range.1 hi)).2
  have hsplit := qPochhammerInf_eq_qPochhammer_mul (x * q) hq1 r
  rw [hP, hN] at hsplit
  have hF : n77_r12_F h k n r t (W / (2 * k ^ 2 * t)) =
      cexp (-(t * ((k : ℂ) ^ 2 * (W / (2 * k ^ 2 * t)) ^ 2 / 2 +
        k * ((r : ℂ) + n + 3 / 2) * (W / (2 * k ^ 2 * t)) + (n77_r12_c n r : ℂ)))) *
      qPochhammerInf (x * q * q ^ r) q := by
    rw [n77_r12_F, ← hqdef, mul_assoc x, ← pow_succ']
    congr 3
    rw [hxdef]; congr 2
    have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    field_simp
  have hR : qPochhammerInf (x * q * q ^ r) q = cexp ((-(li2 (cexp (-W)) / (k * (2 * k * t))) +
      ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
        Complex.log (1 - x * n77_r12_eta h k ^ (j + 1)) + E1) -
      ∑ i ∈ range r,
        (Complex.log (1 - x * n77_r12_eta h k ^ (i + 1)) + Complex.log (1 + u i))) := by
    rw [Complex.exp_sub, hsplit]; field_simp
  -- the square root factor is nonzero
  have hS : ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h0
    exfalso; apply ht0
    have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · simpa [hk0'] using h0
    · exact absurd h0 hp
  have hQ : qPochhammerInf (cexp (-(2 * k * t))) (cexp (-(2 * k * t))) =
      cexp (-(π ^ 2 / (6 * (2 * k * t))) + 2 * k * t / 24 + L) /
        ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) := by
    rw [← hEt]; field_simp
  set E : ℂ := E1 - E2 - 2 * k * t / 24 - L - ∑ i ∈ range r, Complex.log (1 + u i) with hEdef
  refine ⟨E, ?_, ?_⟩
  · -- the error bound
    have hlog : ‖∑ i ∈ range r, Complex.log (1 + u i)‖ ≤ k * (3 / 2 * (2 * k / δ)) * ‖t‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ i ∈ range r, ‖Complex.log (1 + u i)‖ ≤ 3 / 2 * (2 * k / δ) * ‖t‖ := by
        intro i hi
        have hui := (hu i (mem_range.1 hi)).1
        have hu2 : ‖u i‖ ≤ 1 / 2 := by
          refine hui.trans ?_
          rw [div_le_iff₀ hδ]
          rw [lt_div_iff₀ (by positivity)] at htδ; nlinarith
        refine (norm_log_one_add_half_le_self hu2).trans ?_
        rw [show 3 / 2 * (2 * k / δ) * ‖t‖ = 3 / 2 * (2 * k * ‖t‖ / δ) by ring]
        gcongr
      calc ∑ i ∈ range r, ‖Complex.log (1 + u i)‖ ≤ ∑ _i ∈ range r, 3 / 2 * (2 * k / δ) * ‖t‖ :=
            sum_le_sum hb
        _ = r * (3 / 2 * (2 * k / δ) * ‖t‖) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ k * (3 / 2 * (2 * k / δ) * ‖t‖) := by
            gcongr
        _ = _ := by ring
    have h24 : ‖2 * k * t / 24‖ = k / 12 * ‖t‖ := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
        Complex.norm_ofNat]; ring
    calc ‖E‖ ≤ ‖E1‖ + ‖E2‖ + ‖2 * k * t / 24‖ + ‖L‖ +
          ‖∑ i ∈ range r, Complex.log (1 + u i)‖ := by
          rw [hEdef]
          have h1 := norm_sub_le (E1 - E2 - 2 * k * t / 24 - L)
            (∑ i ∈ range r, Complex.log (1 + u i))
          have h2 := norm_sub_le (E1 - E2 - 2 * k * t / 24) L
          have h3 := norm_sub_le (E1 - E2) (2 * k * t / 24)
          have h4 := norm_sub_le E1 E2
          linarith
      _ ≤ C1 * ‖t‖ + C2 * ‖t‖ + k / 12 * ‖t‖ + C3 * ‖t‖ + k * (3 / 2 * (2 * k / δ)) * ‖t‖ := by
          rw [h24]; gcongr
      _ = _ := by ring
  · -- the identity
    rw [hF, hR, hD, hQ]
    have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [div_eq_iff (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (Complex.exp_ne_zero _) hS)),
      ← Complex.exp_add]
    rw [show ∀ Y Dx Et : ℂ, ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) * cexp Y *
        (cexp Dx * (cexp Et / ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ))) = cexp (Y + Dx + Et) by
      intro Y Dx Et; rw [Complex.exp_add, Complex.exp_add]; field_simp]
    congr 1
    rw [n77_r13_H, n77_r13_Lam, hEdef, ← hxdef, sum_add_distrib]
    push_cast
    field_simp
    ring

end MockTheta.N77
