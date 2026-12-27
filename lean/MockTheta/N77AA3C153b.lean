module

public import MockTheta.N77AA3T327
public import MockTheta.N77AA1C153b
import Mathlib.Tactic

/-!
# v284 Corollary 153 (b): the single-saddle point `(m, h, z) = (3, 1, e^{iπ/3})`

`A₊(1/3; e^{iπ/3}) = 0`, `A₋ ≠ 0` (`n77_aa1_C153b_alg`), and Theorem 327 (b) then gives
`|B(e^{iπ/3}; e^{2πi/3}e^{−t})| = (2π/(9t√3))^{1/2}|𝔤(e^{2πi/9})A₋|e^{−π²/(27t)}(1 + O(t))`;
symmetrically at `(3, 2, e^{−iπ/3})` with `A₋ = 0`, `A₊ ≠ 0`.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 MockTheta.N9 MockTheta.Z2 MockTheta.V189

/-- `𝔤(y) ≠ 0` when `y ≠ 0` and `y^m ≠ −1`. -/
lemma n77_aa3_g_ne {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℂ}
    (hy0 : y ≠ 0) (hym : y ^ m ≠ -1) : zf_g m ζ y ≠ 0 := by
  have hcp : ∀ (x : ℂ) (s : ℂ), x ≠ 0 → x ^ s ≠ 0 := fun x s hx ↦ by
    rw [cpow_def_of_ne_zero hx]; exact Complex.exp_ne_zero _
  unfold zf_g
  refine mul_ne_zero (hcp _ _ hy0) (prod_ne_zero_iff.2 fun ρ _ ↦ hcp _ _ ?_)
  refine div_ne_zero (fun h ↦ hym ?_) (zf_one_add_root_ne hζ hodd _)
  have e : ζ ^ (ρ + 1) * y = -1 := by linear_combination h
  have := congrArg (· ^ m) e
  rw [mul_pow, ← pow_mul, mul_comm (ρ + 1), pow_mul, hζ.pow_eq_one, one_pow, one_mul,
    hodd.neg_one_pow] at this
  exact this

/-- `‖Y‖ = ‖G‖(1 + δ)` with `|δ| ≤ ‖Y − uG‖/‖G‖` for `|u| = 1`. -/
lemma n77_aa3_dev {Y G u : ℂ} (hu : ‖u‖ = 1) (hG : G ≠ 0) :
    ‖Y‖ = ‖G‖ * (1 + (‖Y‖ - ‖G‖) / ‖G‖) ∧ |(‖Y‖ - ‖G‖) / ‖G‖| ≤ ‖Y - u * G‖ / ‖G‖ := by
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG
  refine ⟨by field_simp; ring, ?_⟩
  rw [abs_div, abs_of_pos hGn]
  gcongr
  have h := abs_norm_sub_norm_le Y (u * G)
  rwa [norm_mul, hu, one_mul] at h

/-- At a point `z^m = −1` where one of `A_±` vanishes, `|B|` has no oscillating factor. -/
theorem n77_aa3_single {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) (hzm : z ^ m = -1) (yp ym : ℂ)
    (hyp : yp = cexp (-(2 * π * I / (3 * m)))) (hym : ym = cexp (2 * π * I / (3 * m)))
    (y₁ y₂ : ℂ) (h12 : (y₁ = yp ∧ y₂ = ym) ∨ (y₁ = ym ∧ y₂ = yp))
    (hW : zf_Wc m ζ z y₁ 0 = 0) (hG : zf_g m ζ y₂ * zf_Wc m ζ z y₂ 0 ≠ 0) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
      ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ =
        √(2 * π / ((m : ℝ) ^ 2 * t * √3)) * ‖zf_g m ζ y₂ * zf_Wc m ζ z y₂ 0‖ *
          Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) * (1 + δ) := by
  obtain ⟨C, t₀, ht₀, h⟩ := n77_aa3_T327b_aux hodd hζ hz hzm
  set G := zf_g m ζ y₂ * zf_Wc m ζ z y₂ 0 with hGd
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG
  refine ⟨2 * |C| / ‖G‖, t₀, ht₀, fun t ht htt ↦ ?_⟩
  obtain ⟨ep, em, hep, hem, hB⟩ := h t ht htt
  rw [← hyp, ← hym] at hB
  set s := √(2 * π / ((m : ℝ) ^ 2 * t * √3))
  set E := Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t))
  set a := Cl2 (π / 3) / ((m : ℝ) ^ 2 * t) + π / 12
  set b := -(Cl2 (π / 3) / ((m : ℝ) ^ 2 * t)) - π / 12
  have hC : ‖ep‖ + ‖em‖ ≤ 2 * |C| * t := by
    have := le_abs_self C; nlinarith
  have hn : ∀ c : ℝ, ‖cexp ((c : ℂ) * I)‖ = 1 := fun c ↦ Complex.norm_exp_ofReal_mul_I c
  -- the bracket `Y`
  obtain ⟨Y, u, hu, hBY, hYG⟩ : ∃ Y u : ℂ, ‖u‖ = 1 ∧
      Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        (s : ℂ) * (E : ℂ) * Y ∧ ‖Y - u * G‖ ≤ ‖ep‖ + ‖em‖ := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      refine ⟨_, cexp ((b : ℂ) * I), hn b, hB, ?_⟩
      rw [hW, mul_zero, zero_add]
      have : cexp ((a : ℂ) * I) * ep + cexp ((b : ℂ) * I) * (G + em) -
          cexp ((b : ℂ) * I) * G = cexp ((a : ℂ) * I) * ep + cexp ((b : ℂ) * I) * em := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hn, hn, one_mul, one_mul]
    · subst h1 h2
      refine ⟨_, cexp ((a : ℂ) * I), hn a, hB, ?_⟩
      rw [hW, mul_zero, zero_add]
      have : cexp ((a : ℂ) * I) * (G + ep) + cexp ((b : ℂ) * I) * em -
          cexp ((a : ℂ) * I) * G = cexp ((a : ℂ) * I) * ep + cexp ((b : ℂ) * I) * em := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hn, hn, one_mul, one_mul]
  obtain ⟨hY1, hY2⟩ := n77_aa3_dev (Y := Y) hu hG
  refine ⟨(‖Y‖ - ‖G‖) / ‖G‖, hY2.trans ?_, ?_⟩
  · rw [div_le_iff₀ hGn]
    have : 2 * |C| / ‖G‖ * t * ‖G‖ = 2 * |C| * t := by field_simp
    linarith
  · rw [hBY, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc s * E * ‖Y‖ = s * E * (‖G‖ * (1 + (‖Y‖ - ‖G‖) / ‖G‖)) := by rw [← hY1]
      _ = _ := by ring

lemma n77_aa3_zeta2_eq : cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) = n77_aa1_om ^ 12 := by
  rw [n77_aa1_om_pow]; congr 1; push_cast; ring

lemma n77_aa3_zbar_eq : cexp (-(π * I / 3)) = -n77_aa1_om ^ 6 := by
  rw [n77_aa1_om_pow, show -(π * I / 3) = ((6 : ℕ) : ℂ) * π * I / 9 + -(π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- `A₋(2/3; e^{−iπ/3}) = 0`. -/
theorem n77_aa3_Aminus_zero2 :
    zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
      (cexp (2 * π * I / 9)) 0 = 0 := by
  rw [n77_aa3_zeta2_eq, n77_aa3_zbar_eq, n77_aa1_ym_eq]
  simp only [zf_Wc, sum_range_succ, range_zero, sum_empty, zf_cc, zero_mul,
    zpow_zero, mul_one, zero_add]
  set w := n77_aa1_om
  have h := n77_aa1_phi18
  linear_combination (w ^ 86 + w ^ 83 - w ^ 77 - w ^ 74 + w ^ 72 + w ^ 69 + w ^ 68 + w ^ 65 -
    w ^ 63 - w ^ 59 + w ^ 57 - w ^ 56 + w ^ 54 + w ^ 50 - w ^ 48 + w ^ 47 + w ^ 46 - w ^ 45 +
    w ^ 43 - w ^ 41 + w ^ 39 - w ^ 38 - w ^ 37 + w ^ 36 - w ^ 34 + w ^ 32 - w ^ 30 + w ^ 29 -
    w ^ 27 - w ^ 23 + w ^ 21 - w ^ 20 + w ^ 18 - w ^ 12 - w ^ 9 + w ^ 3 + 1) * h

/-- `A₊(2/3; e^{−iπ/3}) = −ω¹³ + ω¹⁵ − ω¹⁶ + 1` (the conjugate of `A₋(1/3; e^{iπ/3})`). -/
theorem n77_aa3_Aplus_eq2 :
    zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
      (cexp (-(2 * π * I / 9))) 0 =
      -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 := by
  rw [n77_aa3_zeta2_eq, n77_aa3_zbar_eq, n77_aa1_yp_eq]
  simp only [zf_Wc, sum_range_succ, range_zero, sum_empty, zf_cc, zero_mul,
    zpow_zero, mul_one, zero_add]
  set w := n77_aa1_om
  have h := n77_aa1_phi18
  linear_combination (w ^ 106 + w ^ 103 - w ^ 97 - w ^ 94 + w ^ 88 - w ^ 87 + w ^ 85 - w ^ 84 -
    w ^ 79 + w ^ 78 - w ^ 76 - w ^ 72 + w ^ 70 - w ^ 69 + w ^ 67 + w ^ 63 - w ^ 61 + w ^ 60 -
    w ^ 58 + w ^ 56 - w ^ 54 + w ^ 53 + w ^ 52 - w ^ 51 + w ^ 49 - w ^ 47 + w ^ 45 - w ^ 44 -
    w ^ 43 + w ^ 42 - w ^ 40 - w ^ 36 + w ^ 34 - w ^ 33 + w ^ 31 + w ^ 27 - w ^ 25 + w ^ 24 -
    w ^ 22 + w ^ 19 - w ^ 18 + 2 * w ^ 16 - w ^ 15 + w ^ 13) * h

/-- `−ω¹³ + ω¹⁵ − ω¹⁶ + 1 ≠ 0`: its real part is `> ½`. -/
theorem n77_aa3_Aplus_ne2 : -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 ≠ 0 := by
  have hπ := Real.pi_pos
  have hre : ∀ k : ℕ, (n77_aa1_om ^ k).re = Real.cos (k * π / 9) := fun k ↦ by
    rw [n77_aa1_om_pow, show (k : ℂ) * π * I / 9 = ((k * π / 9 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  intro h
  have h1 := congrArg Complex.re h
  simp only [add_re, sub_re, neg_re, one_re, zero_re, hre] at h1
  push_cast at h1
  have c13 : Real.cos (13 * π / 9) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have c15 : Real.cos (15 * π / 9) = 1 / 2 := by
    rw [show 15 * π / 9 = -(π / 3) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg,
      Real.cos_pi_div_three]
  have c16 : Real.cos (16 * π / 9) ≤ 1 := Real.cos_le_one _
  linarith

lemma n77_aa3_y9_pow (s : ℝ) (hs : s = 1 ∨ s = -1) :
    cexp ((s : ℂ) * (2 * π * I / 9)) ^ 3 ≠ -1 := by
  rw [← Complex.exp_nat_mul]
  intro h
  have h1 := congrArg Complex.re h
  rw [show ((3 : ℕ) : ℂ) * ((s : ℂ) * (2 * π * I / 9)) = ((s * (2 * π / 3) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re] at h1
  have hc : Real.cos (2 * π / 3) = -(1 / 2) := z10_cos_two_pi_div_three
  rcases hs with hs | hs <;> subst hs
  · rw [one_mul, hc] at h1; norm_num at h1
  · rw [neg_one_mul, Real.cos_neg, hc] at h1; norm_num at h1

/-- **Corollary 153 (b)** of v284. At `(m, h, z) = (3, 1, e^{iπ/3})` (`ζ = e^{2πi/3}`,
`z³ = −1`): `A₊(1/3; e^{iπ/3}) = 0` while `A₋(1/3; e^{iπ/3}) = −ω⁵ + ω³ − ω² + 1 ≠ 0`
(`ω = e^{iπ/9}`), and `|B(e^{iπ/3}; e^{2πi/3}e^{−t})| = (2π/(9t√3))^{1/2}|𝔤(e^{2πi/9})A₋|
e^{−π²/(27t)}(1 + O(t))`; symmetrically at `(3, 2, e^{−iπ/3})`: `A₋ = 0`,
`A₊ = −ω¹³ + ω¹⁵ − ω¹⁶ + 1 ≠ 0` and the same law with `𝔤(e^{−2πi/9})A₊`.

Scope: `A_±` is `zf_Wc 3 ζ z y_± 0`, `𝔤` is `zf_g`; "decays monotonically without oscillation"
is formalised as the modulus law `|B| = (…)e^{−π²/(27t)}(1 + δ)`, `|δ| ≤ Ct` (no oscillating
factor), not as a monotonicity statement; also `𝔤(y_∓)A_∓ ≠ 0` is proved.
[formalises: v284 Corollary 153 (b)] -/
theorem n77_aa3_C153b :
    (zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
        (cexp (-(2 * π * I / 9))) 0 = 0 ∧
      zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
        (cexp (2 * π * I / 9)) 0 = -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ∧
      -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ≠ 0 ∧
      zf_g 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (2 * π * I / 9)) *
        zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
          (cexp (2 * π * I / 9)) 0 ≠ 0 ∧
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
        ‖Fz (cexp (π * I / 3)) (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ))) +
          1 / (2 * cexp (π * I / 3)) * n9_f1z (cexp (π * I / 3))
            (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ)))‖ =
          √(2 * π / (9 * t * √3)) *
            ‖zf_g 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (2 * π * I / 9)) *
              zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
                (cexp (2 * π * I / 9)) 0‖ * Real.exp (-(π ^ 2 / (27 * t))) * (1 + δ)) ∧
    (zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
        (cexp (2 * π * I / 9)) 0 = 0 ∧
      zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
        (cexp (-(2 * π * I / 9))) 0 = -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 ∧
      -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 ≠ 0 ∧
      zf_g 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(2 * π * I / 9))) *
        zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
          (cexp (-(2 * π * I / 9))) 0 ≠ 0 ∧
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
        ‖Fz (cexp (-(π * I / 3)))
            (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ))) +
          1 / (2 * cexp (-(π * I / 3))) * n9_f1z (cexp (-(π * I / 3)))
            (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ)))‖ =
          √(2 * π / (9 * t * √3)) *
            ‖zf_g 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(2 * π * I / 9))) *
              zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
                (cexp (-(2 * π * I / 9))) 0‖ * Real.exp (-(π ^ 2 / (27 * t))) * (1 + δ)) := by
  have hodd : Odd 3 := by decide
  have hζ1 := Complex.isPrimitiveRoot_exp_of_coprime 1 3 (by norm_num) (by norm_num)
  have hζ2 := Complex.isPrimitiveRoot_exp_of_coprime 2 3 (by norm_num) (by norm_num)
  have hz1 : ‖cexp (π * I / 3)‖ = 1 := by
    rw [show π * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz2 : ‖cexp (-(π * I / 3))‖ = 1 := by
    rw [show -(π * I / 3) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz1m : cexp (π * I / 3) ^ 3 = -1 := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (π * I / 3) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hz2m : cexp (-(π * I / 3)) ^ 3 = -1 := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (-(π * I / 3)) = -(π * I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hyp : cexp (-(2 * π * I / 9)) = cexp (-(2 * π * I / (3 * ((3 : ℕ) : ℂ)))) := by
    congr 1; push_cast; ring
  have hym : cexp (2 * π * I / 9) = cexp (2 * π * I / (3 * ((3 : ℕ) : ℂ))) := by
    congr 1; push_cast; ring
  have hyp3 : cexp (-(2 * π * I / 9)) ^ 3 ≠ -1 := by
    have := n77_aa3_y9_pow (-1) (Or.inr rfl)
    rwa [show ((-1 : ℝ) : ℂ) * (2 * π * I / 9) = -(2 * π * I / 9) by push_cast; ring] at this
  have hym3 : cexp (2 * π * I / 9) ^ 3 ≠ -1 := by
    have := n77_aa3_y9_pow 1 (Or.inl rfl)
    rwa [show ((1 : ℝ) : ℂ) * (2 * π * I / 9) = 2 * π * I / 9 by push_cast; ring] at this
  have hG1 := mul_ne_zero (n77_aa3_g_ne hodd hζ1 (Complex.exp_ne_zero _) hym3)
    (n77_aa1_Aminus_eq ▸ n77_aa1_Aminus_ne)
  have hG2 := mul_ne_zero (n77_aa3_g_ne hodd hζ2 (Complex.exp_ne_zero _) hyp3)
    (n77_aa3_Aplus_eq2 ▸ n77_aa3_Aplus_ne2)
  have hconv : ∀ t : ℝ, √(2 * π / (((3 : ℕ) : ℝ) ^ 2 * t * √3)) = √(2 * π / (9 * t * √3)) ∧
      Real.exp (-(π ^ 2 / 3) / (((3 : ℕ) : ℝ) ^ 2 * t)) = Real.exp (-(π ^ 2 / (27 * t))) :=
    fun t ↦ ⟨by norm_num, by congr 1; push_cast; ring⟩
  refine ⟨⟨n77_aa1_Aplus_zero, n77_aa1_Aminus_eq, n77_aa1_Aminus_ne, hG1, ?_⟩,
    ⟨n77_aa3_Aminus_zero2, n77_aa3_Aplus_eq2, n77_aa3_Aplus_ne2, hG2, ?_⟩⟩
  · obtain ⟨C, t₀, ht₀, h⟩ := n77_aa3_single hodd hζ1 hz1 hz1m _ _ hyp hym _ _
      (Or.inl ⟨rfl, rfl⟩) n77_aa1_Aplus_zero hG1
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨δ, hδ, hB⟩ := h t ht htt
    rw [(hconv t).1, (hconv t).2] at hB
    exact ⟨δ, hδ, hB⟩
  · obtain ⟨C, t₀, ht₀, h⟩ := n77_aa3_single hodd hζ2 hz2 hz2m _ _ hyp hym _ _
      (Or.inr ⟨rfl, rfl⟩) n77_aa3_Aminus_zero2 hG2
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨δ, hδ, hB⟩ := h t ht htt
    rw [(hconv t).1, (hconv t).2] at hB
    exact ⟨δ, hδ, hB⟩

end MockTheta.N77
