module

public import MockTheta.N21B
public import MockTheta.Z2Rogers
public import QSeries.Analytic.OddRootPochhammer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v260 Lemma P353: the dual series near a root of unity of odd order

`h` odd, `p₀` a primitive `h`-th root of unity, `p = p₀e^{−τ}` with `Re τ > 0`, `|Im τ| ≤ K|τ|²`
and `|τ|` small. Then

* (a) `|(p; p²)ₙ| ≤ C|τ|` for all `n ≥ (h + 1)/2`
  (`QSeries.Analytic.norm_qPochhammer_near_oddRoot_le`);
* (b) `|𝒲(T; p) − 𝒲_{[h]}(T; p)| ≤ C′|τ|^{1/2}` for `|T| ≤ e^{Re τ}`, where
  `𝒲(T; p) = Σ_{n≥0} (−T)ⁿp^{n(n+1)}(p; p²)ₙ` is `N21.n21_W p T` and `𝒲_{[h]}` its cut after
  `n = (h − 1)/2`, `Z2.zf_W h p T`.

The tail of `𝒲` is bounded by `C|τ|·Σ_n e^{−n²Re τ}` and `e^{−n²ρ} ≤ e·e^{−2n√ρ}`.
-/

@[expose] public section

open Complex Finset MockTheta.Z2 MockTheta.N21 QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.N50

/-- `𝒲_{[h]}(T; p) = Σ_{k ≤ (h−1)/2} (−T)ᵏp^{k²+k}(p; p²)_k`, the first terms of `𝒲(T; p)`. -/
lemma n50_p353_zf_W_eq (h : ℕ) (p T : ℂ) :
    zf_W h p T = ∑ k ∈ range ((h - 1) / 2 + 1), (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [zf_c, neg_pow]; ring

/-- `e^{−n²ρ} ≤ e·(e^{−2√ρ})ⁿ`. -/
lemma n50_p353_exp_neg_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    Real.exp (-((n : ℝ) ^ 2 * ρ)) ≤ Real.exp 1 * Real.exp (-(2 * √ρ)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := Real.sq_sqrt hρ
  nlinarith [sq_nonneg ((n : ℝ) * √ρ - 1)]

/-- The tail of `𝒲`: if `|p| = e^{−ρ}`, `ρ > 0`, `|(p; p²)ₙ| ≤ B` for `n ≥ (h + 1)/2` and
`|T| ≤ e^ρ`, then `|𝒲(T; p) − 𝒲_{[h]}(T; p)| ≤ B·e/(1 − e^{−2√ρ})`. -/
lemma n50_p353_tail {h : ℕ} {p : ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (hpn : ‖p‖ = Real.exp (-ρ))
    (hB : ∀ n, (h + 1) / 2 ≤ n → ‖(p; p ^ 2)_n‖ ≤ B) {T : ℂ} (hT : ‖T‖ ≤ Real.exp ρ) :
    ‖n21_W p T - zf_W h p T‖ ≤ B * Real.exp 1 * (1 - Real.exp (-(2 * √ρ)))⁻¹ := by
  have hp1 : ‖p‖ < 1 := by rw [hpn]; exact Real.exp_lt_one_iff.2 (by linarith)
  set f : ℕ → ℂ := fun k ↦ (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k with hf
  set L := (h - 1) / 2 + 1 with hL
  have hs : Summable f := (n21_summable_W hp1 T).1
  have hsplit := hs.sum_add_tsum_nat_add L
  have hdiff : n21_W p T - zf_W h p T = ∑' k : ℕ, f (k + L) := by
    rw [n50_p353_zf_W_eq, n21_W, ← hsplit]
    ring
  rw [hdiff]
  set u := Real.exp (-(2 * √ρ)) with hu
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < √ρ := Real.sqrt_pos.2 hρ
    linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB L (by omega))
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hu0 hu1).mul_left
    (B * Real.exp 1)) fun k ↦ ?_
  set n := k + L with hn
  have hnL : (h + 1) / 2 ≤ n := by omega
  have hTp : ‖T‖ ^ n * ‖p‖ ^ (n ^ 2 + n) ≤ Real.exp (-((n : ℝ) ^ 2 * ρ)) := by
    calc ‖T‖ ^ n * ‖p‖ ^ (n ^ 2 + n) ≤ Real.exp ρ ^ n * Real.exp (-ρ) ^ (n ^ 2 + n) := by
          rw [hpn]; gcongr
      _ = Real.exp (-((n : ℝ) ^ 2 * ρ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
  have hg := n50_p353_exp_neg_sq_le hρ.le n
  have hun : u ^ n ≤ u ^ k := pow_le_pow_of_le_one hu0 hu1.le (by omega)
  calc ‖f n‖ = ‖T‖ ^ n * ‖p‖ ^ (n ^ 2 + n) * ‖(p; p ^ 2)_n‖ := by
        simp only [hf, norm_mul, norm_pow, norm_neg]
    _ ≤ Real.exp (-((n : ℝ) ^ 2 * ρ)) * B :=
        mul_le_mul hTp (hB n hnL) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ (Real.exp 1 * u ^ n) * B := by gcongr
    _ ≤ (Real.exp 1 * u ^ k) * B := by gcongr
    _ = B * Real.exp 1 * u ^ k := by ring

/-- **v260 Lemma P353** (the dual series near a root of unity of odd order). Let `h ≥ 1` be odd,
`p₀` a primitive `h`-th root of unity, `K ≥ 0`. There are `τ₀ > 0` and `C`, `C′` depending on `h`
and `K` only such that for every `τ` with `Re τ > 0`, `|Im τ| ≤ K|τ|²`, `|τ| ≤ τ₀`, and
`p = p₀e^{−τ}`: (a) `|(p; p²)ₙ| ≤ C|τ|` for all `n ≥ (h + 1)/2`; (b)
`|𝒲(T; p) − 𝒲_{[h]}(T; p)| ≤ C′|τ|^{1/2}` for all `|T| ≤ e^{Re τ}`.

[formalises: v260 Lemma P353]

Scope: `𝒲(T; p)` is `n21_W p T` (the `tsum`), `𝒲_{[h]}(T; p)` is `zf_W h p T`; `τ₀` is explicit,
`1/(2h(2K + 1))`, and `C′ = 6C`. The proof of (a) (in `QSeries.Analytic`) compares each block of
`h` factors with `1 − V^h` as a polynomial in `V = p^{2hi}`, instead of the logarithms, the
lower bound (iii) and the near/far splitting of the text. -/
theorem n50_p353 {h : ℕ} {p₀ : ℂ} (hp : IsPrimitiveRoot p₀ h) (hodd : Odd h) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ τ₀ > 0, ∃ C C' : ℝ, ∀ τ : ℂ, 0 < τ.re → |τ.im| ≤ K * ‖τ‖ ^ 2 → ‖τ‖ ≤ τ₀ →
      (∀ n, (h + 1) / 2 ≤ n → ‖(p₀ * cexp (-τ); (p₀ * cexp (-τ)) ^ 2)_n‖ ≤ C * ‖τ‖) ∧
      ∀ T : ℂ, ‖T‖ ≤ Real.exp τ.re →
        ‖n21_W (p₀ * cexp (-τ)) T - zf_W h (p₀ * cexp (-τ)) T‖ ≤ C' * √‖τ‖ := by
  have hh : 0 < h := hodd.pos
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨C, hC0, hC⟩ := norm_qPochhammer_near_oddRoot_le hp hodd hK
  refine ⟨1 / (2 * h * (2 * K + 1)), by positivity, C, 6 * C,
    fun τ hre him ht ↦ ⟨hC τ hre him ht, fun T hT ↦ ?_⟩⟩
  set t := ‖τ‖ with htdef
  set ρ := τ.re with hρdef
  have ht0 : 0 ≤ t := norm_nonneg τ
  have hden : (2 * h : ℝ) ≤ 2 * h * (2 * K + 1) := by nlinarith
  have ht1 : t ≤ 1 := by
    refine ht.trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have htK : t ≤ 1 / (2 * K + 1) := by
    refine ht.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  have htρ : t ≤ 2 * ρ := by
    have := norm_le_two_mul_abs_re_of_abs_im_le hK him htK
    rwa [abs_of_pos hre] at this
  have hpn : ‖p₀ * cexp (-τ)‖ = Real.exp (-ρ) := by
    rw [norm_mul, hp.norm'_eq_one hh.ne', one_mul, Complex.norm_exp, neg_re]
  have htail := n50_p353_tail (h := h) hre hpn (hC τ hre him ht) hT
  -- `1/(1 − e^{−2√ρ}) ≤ 1 + 1/(2√ρ)` and `t(1 + 1/(2√ρ)) ≤ 2√t`
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hre
  have hgeo := one_div_one_sub_exp_neg_le (s := 2 * √ρ) (by positivity)
  rw [one_div] at hgeo
  have hst : √t ^ 2 = t := Real.sq_sqrt ht0
  have hsρ2 : √ρ ^ 2 = ρ := Real.sq_sqrt hre.le
  have hst0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have h1 : t ≤ √t := by nlinarith
  have h2 : t * (1 / (2 * √ρ)) ≤ √t := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : √t ≤ 2 * √ρ := by nlinarith
    nlinarith
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc _ ≤ C * t * Real.exp 1 * (1 - Real.exp (-(2 * √ρ)))⁻¹ := htail
    _ ≤ C * t * Real.exp 1 * (1 + 1 / (2 * √ρ)) := by gcongr
    _ = C * Real.exp 1 * (t + t * (1 / (2 * √ρ))) := by ring
    _ ≤ C * 3 * (√t + √t) := by gcongr
    _ = 6 * C * √t := by ring

end MockTheta.N50
