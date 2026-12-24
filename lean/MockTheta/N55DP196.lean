module

public import QSeries.Analytic.OddRootRadial
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v191 Lemma P196: the terms of Rogers' false theta function at roots of odd order

`a_m(q) = (−1)^m q^{m(m+1)/2}/(−q; q)_m`. At `q = ζe^{−t}`, `ζ` a primitive root of unity of
odd order `N`, `|a_m| ≤ C·1.3^{−⌊m/N⌋}` for all `m ≥ 0` and all small `t > 0`.

The proof is the block domination of `QSeries.Analytic.oddRoot_dom` (blocks of `N` consecutive
factors of `(−q; q)_m` have modulus `≥ (7/8)(1 + e^{−tN²i})`) with the triangular exponent
`m(m + 1)/2` in place of `m²`; it gives the ratio `4/7 < 1/1.3`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N55

/-- `a_m(q) = (−1)^m q^{m(m+1)/2}/(−q; q)_m`, the terms of Rogers' false theta function. -/
def n55d_am (q : ℂ) (m : ℕ) : ℂ := (-1) ^ m * q ^ (m * (m + 1) / 2) / qPochhammer (-q) q m

lemma n55d_tri_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma n55d_tri_step (m I : ℕ) :
    m * (I + 1) * (m * (I + 1) + 1) / 2 = m * I * (m * I + 1) / 2 + m * m * I +
      m * (m + 1) / 2 := by
  have h1 := n55d_tri_two (m * (I + 1))
  have h2 := n55d_tri_two (m * I)
  have h3 := n55d_tri_two m
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  rw [h1, show 2 * (m * I * (m * I + 1) / 2 + m * m * I + m * (m + 1) / 2) =
    2 * (m * I * (m * I + 1) / 2) + 2 * (m * m * I) + 2 * (m * (m + 1) / 2) by ring, h2, h3]
  ring

lemma n55d_tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- `ρ^{T(mI)} ≤ (4/7)^I Π_{i<I} (7/8)(1 + ρ^{m²i})`, `T(n) = n(n+1)/2`. -/
lemma n55d_pow_tri_le_blocks {m : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (I : ℕ) :
    ρ ^ (m * I * (m * I + 1) / 2) ≤
      (4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (1 * m * m * i)) * (7 / 8)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    set x := ρ ^ (m * m * I) with hx
    have hx0 : 0 ≤ x := pow_nonneg h0 _
    have hx1 : x ≤ 1 := pow_le_one₀ h0 h1
    have e1 : ρ ^ (m * (I + 1) * (m * (I + 1) + 1) / 2) =
        ρ ^ (m * I * (m * I + 1) / 2) * (x * ρ ^ (m * (m + 1) / 2)) := by
      rw [n55d_tri_step, hx, ← pow_add, ← pow_add, add_assoc]
    have e2 : ρ ^ (1 * m * m * I) = x := by rw [one_mul]
    have hρm : ρ ^ (m * (m + 1) / 2) ≤ 1 := pow_le_one₀ h0 h1
    have hstep : x * ρ ^ (m * (m + 1) / 2) ≤ 4 / 7 * ((1 + x) * (7 / 8)) := by
      have : x * ρ ^ (m * (m + 1) / 2) ≤ x := mul_le_of_le_one_right hx0 hρm
      nlinarith
    rw [e1, prod_range_succ, pow_succ, e2]
    have hP : 0 ≤ ∏ i ∈ range I, ((1 + ρ ^ (1 * m * m * i)) * (7 / 8)) :=
      prod_nonneg fun i _ ↦ by positivity
    calc ρ ^ (m * I * (m * I + 1) / 2) * (x * ρ ^ (m * (m + 1) / 2))
        ≤ ((4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (1 * m * m * i)) * (7 / 8))) *
          (4 / 7 * ((1 + x) * (7 / 8))) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by ring

/-- Block domination with the triangular exponent: `ρ^{n(n+1)/2} c^m ≤ (4/7)^{⌊n/m⌋}|P_n(ρ)|`,
`P_n(ρ) = Π_{j<n}(1 + (ρζ)^{j+1})`, for `1 − c/(8m(m + 2)) ≤ ρ ≤ 1`. -/
lemma n55d_dom {ζ : ℂ} {m : ℕ} {c : ℝ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m)
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ}
    (hρ : 1 - c / (8 * m * (1 * m + 1 + 1)) ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    ρ ^ (n * (n + 1) / 2) * c ^ m ≤ (4 / 7) ^ (n / m) * ‖oddRootProd ζ 1 1 ρ n‖ := by
  have hm0 := hm.pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hζm := hζ.pow_eq_one
  have hK : (0 : ℝ) < 8 * m * (1 * m + 1 + 1) := by positivity
  have h0 : 0 ≤ ρ := by
    have : c / (8 * m * (1 * m + 1 + 1)) ≤ 1 := by
      rw [div_le_iff₀ hK]; nlinarith
    linarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  set ε := ((1 : ℕ) * m + (1 : ℕ)) * (1 - ρ) / c with hεd
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have hεm : m * ε ≤ 1 / 8 := by
    have h2 : (1 - ρ) * (8 * m * (1 * m + 1 + 1)) ≤ c := by
      rw [← le_div_iff₀ hK]; linarith
    rw [hεd, ← mul_div_assoc, div_le_iff₀ hc0]
    push_cast
    nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hpow : 7 / 8 ≤ (1 - ε) ^ m := by
    have h := one_add_mul_le_pow (a := -ε) (by linarith) m
    have e : (1 : ℝ) + -ε = 1 - ε := by ring
    rw [e] at h
    linarith
  set I := n / m with hI
  have hnI : n = m * I + n % m := by
    have := Nat.div_add_mod n m
    rw [← hI] at this
    omega
  have hsplit : oddRootProd ζ 1 1 ρ n = oddRootProd ζ 1 1 ρ (m * I) *
      ∏ x ∈ range (n % m), oddRootFac ζ 1 1 ρ (m * I + x) := by
    conv_lhs => rw [hnI]
    rw [oddRootProd, prod_range_add]; rfl
  have htail : c ^ m ≤ ‖∏ x ∈ range (n % m), oddRootFac ζ 1 1 ρ (m * I + x)‖ :=
    (pow_le_pow_of_le_one hc0.le hc1 (Nat.mod_lt n hm0).le).trans
      (gap_pow_le_norm_prod hζm hc0.le hc h0 (fun x ↦ m * I + x) _)
  have hblocks : ∏ i ∈ range I, ((1 + ρ ^ (1 * m * m * i)) * (7 / 8)) ≤
      ‖oddRootProd ζ 1 1 ρ (m * I)‖ := by
    rw [oddRootProd_blocks, norm_prod]
    refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    refine le_trans ?_ (norm_block_ge hζ hm (Nat.coprime_one_left m) hc0 hc h0 h1 hε1 i)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hρk : ρ ^ (n * (n + 1) / 2) ≤ ρ ^ (m * I * (m * I + 1) / 2) :=
    pow_le_pow_of_le_one h0 h1 (n55d_tri_mono (Nat.mul_div_le n m))
  rw [hsplit, norm_mul, ← mul_assoc]
  refine mul_le_mul ?_ htail (by positivity) (by positivity)
  calc ρ ^ (n * (n + 1) / 2) ≤ ρ ^ (m * I * (m * I + 1) / 2) := hρk
    _ ≤ (4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (1 * m * m * i)) * (7 / 8)) :=
        n55d_pow_tri_le_blocks h0 h1 I
    _ ≤ _ := mul_le_mul_of_nonneg_left hblocks (by positivity)

lemma n55d_qPoch_eq (ζ : ℂ) (ρ : ℝ) (n : ℕ) :
    qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) n = oddRootProd ζ 1 1 ρ n := by
  unfold qPochhammer oddRootProd oddRootFac
  refine prod_congr rfl fun j _ ↦ ?_
  rw [one_mul, pow_succ]; ring

/-- The form with the ratio `4/7`. -/
theorem n55d_P196_four_sevenths {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : Odd N) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ m : ℕ,
      ‖n55d_am (ζ * cexp (-t)) m‖ ≤ C * (4 / 7) ^ (m / N) := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_gap_one_add hN
  have hN0 := hN.pos
  have hK : (0 : ℝ) < 8 * N * (1 * N + 1 + 1) := by positivity
  refine ⟨c / (8 * N * (1 * N + 1 + 1)), by positivity, (c ^ N)⁻¹, fun t ht htt m ↦ ?_⟩
  set ρ := Real.exp (-t) with hρ
  have hq : ζ * cexp (-t) = (ρ : ℂ) * ζ := by
    rw [hρ, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρlo : 1 - c / (8 * N * (1 * N + 1 + 1)) ≤ ρ := by
    have := Real.add_one_le_exp (-t); rw [hρ]; linarith
  have hdom := n55d_dom hζ hN hc0 hc1 hc hρlo hρ1 m
  have hP0 : 0 < ‖oddRootProd ζ 1 1 ρ m‖ :=
    norm_pos_iff.2 (oddRootProd_ne_zero hζ.pow_eq_one hc0 hc hρ0 m)
  have hnum : ‖(-1 : ℂ) ^ m * ((ρ : ℂ) * ζ) ^ (m * (m + 1) / 2)‖ = ρ ^ (m * (m + 1) / 2) := by
    rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      hζ.norm'_eq_one hN0.ne', mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  rw [n55d_am, hq, n55d_qPoch_eq, norm_div, hnum, div_le_iff₀ hP0]
  have hcN : 0 < c ^ N := pow_pos hc0 N
  calc ρ ^ (m * (m + 1) / 2) = ρ ^ (m * (m + 1) / 2) * c ^ N / c ^ N := by
        rw [mul_div_cancel_right₀ _ hcN.ne']
    _ ≤ (4 / 7) ^ (m / N) * ‖oddRootProd ζ 1 1 ρ m‖ / c ^ N :=
        div_le_div_of_nonneg_right hdom hcN.le
    _ = _ := by ring

/-- **Lemma P196** (v191): let `N` be odd and `ζ` a primitive `N`-th root of unity. There are
`t₀ > 0` and `C` such that `|a_m(ζe^{−t})| ≤ C·1.3^{−⌊m/N⌋}` for all `m ≥ 0` and `0 < t ≤ t₀`,
where `a_m(q) = (−1)^m q^{m(m+1)/2}/(−q; q)_m`.

Scope: as in the text; `1.3^{−⌊m/N⌋}` is written `(10/13)^{⌊m/N⌋}`. The proof gives the
ratio `4/7` (`n55d_P196_four_sevenths`), with `t₀ = c/(8N(N + 2))`, `c` the minimum of
`|1 + yw|` over `y ≥ 0` and `N`-th roots of unity `w`, and `C = c^{−N}`.
[formalises: v191 Lemma P196] -/
theorem n55d_lemmaP196 {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : Odd N) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ m : ℕ,
      ‖n55d_am (ζ * cexp (-t)) m‖ ≤ C * (10 / 13) ^ (m / N) := by
  obtain ⟨t₀, ht₀, C, h⟩ := n55d_P196_four_sevenths hζ hN
  refine ⟨t₀, ht₀, C, fun t ht htt m ↦ (h t ht htt m).trans ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans ((h t ht htt 0).trans (by simp))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hC

end MockTheta.N55
