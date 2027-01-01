module

public import MockTheta.N77AA3T327
public import MockTheta.N77AA3F1Smooth
import Mathlib.Tactic

/-!
# v284 Corollary 153 (a): the all-orders perturbative antiquantum identity

On `a₀ < |α| ≤ ½`: `t ↦ f₁(z; ζe^{−t})` is `C^∞` on `[0, t₀]` with termwise derivatives
(`n77_aa3_seg`), `B(z; ζe^{−t}) = O(t^{−1/2}e^{Φ*(|α|)/(m²t)})` with `Φ*(|α|) < 0`
(Theorem 327), hence `F(z; ζe^{−t}) = −(1/(2z))Σ_{k<K} f₁⁽ᵏ⁾(z; ζ)tᵏ/k! + O(tᴷ)`.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real ContDiff

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 MockTheta.N9 MockTheta.N44 MockTheta.V189
  MockTheta.Z2 QSeries.Analytic

/-- The termwise `k`-th derivative `f₁⁽ᵏ⁾(z; ζ) = Σ_n u_n⁽ᵏ⁾(0)` at `t = 0`. -/
def n77_aa3_f1D (z ζ : ℂ) (k : ℕ) : ℂ := ∑' n, iteratedDeriv k (n77_aa3_U z ζ n) 0

/-- `t^{−1/2}e^{−c/t} ≤ ((K + 1)!/c^{K+1})·tᴷ` for `0 < t ≤ 1`. -/
lemma n77_aa3_exp_small {c : ℝ} (hc : 0 < c) (K : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    1 / √t * Real.exp (-c / t) ≤ (K + 1).factorial / c ^ (K + 1) * t ^ K := by
  have hx : 0 ≤ c / t := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c / t) hx (K + 1)
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hf : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : Real.exp (-c / t) = (Real.exp (c / t))⁻¹ := by rw [← Real.exp_neg, neg_div]
  rw [div_pow, div_le_iff₀ hf] at h1
  have hE : 0 < Real.exp (c / t) := Real.exp_pos _
  rw [he, one_div, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  have htK : t ^ (K + 1) = t ^ K * t := pow_succ t K
  have hsq : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
  have hcK : 0 < c ^ (K + 1) := by positivity
  have htK0 : 0 < t ^ K := by positivity
  rw [htK] at h1
  -- `c^{K+1} ≤ (K+1)!·t^{K+1}·e^{c/t}` and `t ≤ √t`
  have hts : t ≤ √t := by nlinarith
  calc (1 : ℝ) = c ^ (K + 1) / c ^ (K + 1) := (div_self hcK.ne').symm
    _ ≤ (K + 1).factorial * (t ^ K * t) * Real.exp (c / t) / c ^ (K + 1) := by
        gcongr
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
    _ ≤ (K + 1).factorial * (t ^ K * √t) * Real.exp (c / t) / c ^ (K + 1) := by gcongr
    _ = _ := by field_simp

/-- `B(z; ζe^{−t}) = O(t^{−1/2}e^{Φ*(|α|)/(m²t)})` on `|α| ≤ ½` (Theorem 327). -/
lemma n77_aa3_B_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα1 : -(1 / 2) < α) (hα2 : α ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ = 1)
    (hzm : z ^ m = cexp (2 * π * I * α)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ ≤
        C / √t * Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  rcases lt_or_eq_of_le hα2 with hlt | heq
  · have hα : |α| < 1 / 2 := abs_lt.2 ⟨hα1, hlt⟩
    obtain ⟨w, hw, hw1⟩ := z10_w_exists hα
    obtain ⟨⟨C, t₀, ht₀, hmain⟩, hΦ, -⟩ := n77_aa3_T327a hodd hζ hα hw hw1 hz hzm
    set β := (1 + 2 * w) / (1 + w)
    have hβ : β ≠ 0 := by
      have hn : ‖cexp (-(2 * π * I * α))‖ = 1 := by
        rw [show -(2 * π * I * α) = ((-(2 * π * α) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      intro h
      rcases div_eq_zero_iff.1 h with h1 | h1
      · have : w = -1 / 2 := by linear_combination h1 / 2
        rw [← hw, this] at hn
        norm_num at hn
      · have : w = -1 := by linear_combination h1
        rw [← hw, this] at hn
        norm_num at hn
    set G := zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0
    refine ⟨√(2 * π / ((m : ℝ) ^ 2 * ‖β‖)) * (‖G‖ + |C| * t₀), t₀, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨e, he, hB⟩ := hmain t ht htt
    rw [hB, norm_mul, norm_mul]
    have hT : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hp : ‖(2 * π / ((m : ℂ) ^ 2 * t * β)) ^ (1 / 2 : ℂ)‖ =
        √(2 * π / ((m : ℝ) ^ 2 * ‖β‖)) / √t := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_div' _ ht.le]
      congr 1
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hπ.le, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      field_simp
    have hE : ‖cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t))‖ =
        Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) := by
      rw [Complex.norm_exp, show (m : ℂ) ^ 2 * (t : ℂ) = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) by
        push_cast; ring, div_ofReal_re, hΦ]
    rw [hp, hE]
    have hGe : ‖G + e‖ ≤ ‖G‖ + |C| * t₀ := by
      refine (norm_add_le _ _).trans ?_
      have : C * t ≤ |C| * t₀ := (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le).trans
        (mul_le_mul_of_nonneg_left htt (abs_nonneg C))
      linarith
    have h0 : 0 ≤ √(2 * π / ((m : ℝ) ^ 2 * ‖β‖)) / √t := by positivity
    calc √(2 * π / ((m : ℝ) ^ 2 * ‖β‖)) / √t * Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) *
          ‖G + e‖ ≤ √(2 * π / ((m : ℝ) ^ 2 * ‖β‖)) / √t *
            Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) * (‖G‖ + |C| * t₀) := by gcongr
      _ = _ := by ring
  · subst heq
    have hzm' : z ^ m = -1 := by
      rw [hzm, show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
    obtain ⟨C, t₀, ht₀, hmain⟩ := n77_aa3_T327b_aux hodd hζ hz hzm'
    set Gp := zf_g m ζ (cexp (-(2 * π * I / (3 * m)))) *
      zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0
    set Gm := zf_g m ζ (cexp (2 * π * I / (3 * m))) * zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0
    refine ⟨√(2 * π / ((m : ℝ) ^ 2 * √3)) * (‖Gp‖ + ‖Gm‖ + 2 * (|C| * t₀)), t₀, ht₀,
      fun t ht htt ↦ ?_⟩
    obtain ⟨ep, em, hep, hem, hB⟩ := hmain t ht htt
    rw [hB, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), n44_Phi_half, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hs : √(2 * π / ((m : ℝ) ^ 2 * t * √3)) = √(2 * π / ((m : ℝ) ^ 2 * √3)) / √t := by
      rw [← Real.sqrt_div' _ ht.le]; congr 1; field_simp
    rw [hs]
    have hCt : C * t ≤ |C| * t₀ := (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le).trans
        (mul_le_mul_of_nonneg_left htt (abs_nonneg C))
    have hn : ∀ c : ℝ, ‖cexp ((c : ℂ) * I)‖ = 1 := fun c ↦ Complex.norm_exp_ofReal_mul_I c
    have hX : ‖cexp (((Cl2 (π / 3) / ((m : ℝ) ^ 2 * t) + π / 12 : ℝ) : ℂ) * I) * (Gp + ep) +
        cexp (((-(Cl2 (π / 3) / ((m : ℝ) ^ 2 * t)) - π / 12 : ℝ) : ℂ) * I) * (Gm + em)‖ ≤
        ‖Gp‖ + ‖Gm‖ + 2 * (|C| * t₀) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hn, hn, one_mul, one_mul]
      have := norm_add_le Gp ep
      have := norm_add_le Gm em
      linarith
    have h0 : 0 ≤ √(2 * π / ((m : ℝ) ^ 2 * √3)) / √t *
        Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) := by positivity
    calc _ ≤ √(2 * π / ((m : ℝ) ^ 2 * √3)) / √t * Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) *
          (‖Gp‖ + ‖Gm‖ + 2 * (|C| * t₀)) := mul_le_mul_of_nonneg_left hX h0
      _ = _ := by ring

/-- `Φ*(|α|) < 0` on `a₀ < |α| ≤ ½`. -/
lemma n77_aa3_Phi_neg {α : ℝ} (hα1 : -(1 / 2) < α) (hα2 : α ≤ 1 / 2) (ha0 : z10_a0 < |α|) :
    n44_Phi |α| < 0 := by
  rcases lt_or_eq_of_le hα2 with hlt | heq
  · have hα : |α| < 1 / 2 := abs_lt.2 ⟨hα1, hlt⟩
    rw [n44_Phi_of_lt hα, ← z10_Phi_abs hα]
    exact (z10_Phi_sign hα).2.2.2 ha0
  · subst heq
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), n44_Phi_half]
    have := Real.pi_pos
    have : 0 < π ^ 2 := by positivity
    linarith

/-- **Corollary 153 (a)** of v284 (all-orders perturbative antiquantum identity). Let `m` be odd,
`ζ` a primitive `m`-th root of unity, `|z| = 1`, `z^m = e^{2πiα}` with `−½ < α ≤ ½` and
`a₀ < |α|`. Then there is `t₀ > 0` with `t ↦ f₁(z; ζe^{−t})` in `C^∞([0, t₀])`, its derivatives
within `[0, t₀]` being the termwise derivatives `Σ_n u_n⁽ᵏ⁾(t)` (absolutely convergent),
`u_n(τ) = z^{−n}q^{n²+n}/(−q; q)_n`, `q = ζe^{−τ}`; `Φ*(|α|) < 0`;
`B(z; ζe^{−t}) = O(t^{−1/2}e^{Φ*(|α|)/(m²t)})`; and for every `K`,
`F(z; ζe^{−t}) = −(1/(2z))Σ_{k<K} f₁⁽ᵏ⁾(z; ζ)tᵏ/k! + O(tᴷ)`, `f₁⁽ᵏ⁾(z; ζ) = Σ_n u_n⁽ᵏ⁾(0)`.

Scope: `ζ` is any primitive `m`-th root of unity (`ζ = e^{2πih/m}`, `gcd(h, m) = 1`); `z` is
given with `‖z‖ = 1` and `z^m = e^{2πiα}`; `Φ*(|α|)` is `n44_Phi |α|` (`= −π²/3` at `α = ½`)
and `a₀` is `z10_a0`; `C^∞([0, t₀])` is `ContDiffOn ℝ ∞` on `Icc 0 t₀` with `iteratedDerivWithin`,
and the termwise derivatives are complex derivatives of `u_n` at real points; the O-terms are
explicit bounds for `0 < t ≤ t₀`; all `K ≥ 0` are allowed. The proof of smoothness uses Cauchy
estimates on discs of radius `~1/n²` instead of the logarithmic-derivative induction of the text.
[formalises: v284 Corollary 153 (a)] -/
theorem n77_aa3_C153a {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα1 : -(1 / 2) < α) (hα2 : α ≤ 1 / 2) (ha0 : z10_a0 < |α|) {z : ℂ} (hz : ‖z‖ = 1)
    (hzm : z ^ m = cexp (2 * π * I * α)) :
    (∃ t₀ : ℝ, 0 < t₀ ∧
      ContDiffOn ℝ ∞ (fun t : ℝ ↦ n9_f1z z (ζ * cexp (-(t : ℂ)))) (Icc 0 t₀) ∧
      ∀ k : ℕ, ∀ t ∈ Icc 0 t₀, Summable (fun n ↦ ‖iteratedDeriv k (n77_aa3_U z ζ n) (t : ℂ)‖) ∧
        iteratedDerivWithin k (fun t : ℝ ↦ n9_f1z z (ζ * cexp (-(t : ℂ)))) (Icc 0 t₀) t =
          ∑' n, iteratedDeriv k (n77_aa3_U z ζ n) (t : ℂ)) ∧
    n44_Phi |α| < 0 ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ ≤
        C / √t * Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t))) ∧
    ∀ K : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) - -(1 / (2 * z)) *
        ∑ k ∈ range K, ((k.factorial : ℝ)⁻¹ * t ^ k) • n77_aa3_f1D z ζ k‖ ≤ C * t ^ K := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨t₁, ht₁, W, ρ, M, hd⟩ := n77_aa3_seg hodd hζ hz
  obtain ⟨hS, hI, hC, -⟩ := hd.tower ht₁
  have hΦ := n77_aa3_Phi_neg hα1 hα2 ha0
  obtain ⟨CB, t₂, ht₂, hB⟩ := n77_aa3_B_bound hodd hζ hα1 hα2 hz hzm
  refine ⟨⟨t₁, ht₁, hC, fun k t ht ↦ ⟨?_, hI k t ht⟩⟩, hΦ, ⟨CB, t₂, ht₂, hB⟩, fun K ↦ ?_⟩
  · exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hd.norm_le k n ht)
      ((hd.summ k).mul_left _)
  obtain ⟨CT, hT⟩ := hd.taylor ht₁ K
  set c := -n44_Phi |α| / (m : ℝ) ^ 2 with hcd
  have hc : 0 < c := by rw [hcd]; apply div_pos (by linarith) (by positivity)
  set t₀ := min (min t₁ t₂) 1
  have ht₀ : 0 < t₀ := lt_min (lt_min ht₁ ht₂) one_pos
  refine ⟨|CB| * ((K + 1).factorial / c ^ (K + 1)) + |CT| / 2, t₀, ht₀, fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ 1 := htt.trans (min_le_right _ _)
  set f := n9_f1z z (ζ * cexp (-(t : ℂ)))
  set S := ∑ k ∈ range K, ((k.factorial : ℝ)⁻¹ * t ^ k) • n77_aa3_f1D z ζ k
  set Bt := Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * f
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hz]; exact one_pos
  have e : Fz z (ζ * cexp (-(t : ℂ))) - -(1 / (2 * z)) * S = Bt - 1 / (2 * z) * (f - S) := by
    simp only [Bt]; ring
  rw [e]
  have hfS : ‖f - S‖ ≤ CT * t ^ K := by
    have := hT t ⟨ht.le, ht1⟩
    simp only [sub_zero, ofReal_zero] at this
    exact this
  have hBt : ‖Bt‖ ≤ CB / √t * Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) := hB t ht ht2
  have hex : n44_Phi |α| / ((m : ℝ) ^ 2 * t) = -c / t := by
    rw [hcd]; field_simp
  rw [hex] at hBt
  have hes := n77_aa3_exp_small hc K ht ht3
  have hn2 : ‖1 / (2 * z)‖ = 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hz, mul_one]
  have hB2 : ‖Bt‖ ≤ |CB| * ((K + 1).factorial / c ^ (K + 1)) * t ^ K := by
    calc ‖Bt‖ ≤ CB / √t * Real.exp (-c / t) := hBt
      _ ≤ |CB| * (1 / √t * Real.exp (-c / t)) := by
          rw [div_eq_mul_one_div, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CB| * ((K + 1).factorial / c ^ (K + 1) * t ^ K) :=
          mul_le_mul_of_nonneg_left hes (abs_nonneg _)
      _ = _ := by ring
  have htK : 0 ≤ t ^ K := by positivity
  calc ‖Bt - 1 / (2 * z) * (f - S)‖ ≤ ‖Bt‖ + ‖1 / (2 * z)‖ * ‖f - S‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ |CB| * ((K + 1).factorial / c ^ (K + 1)) * t ^ K + 1 / 2 * (|CT| * t ^ K) := by
        rw [hn2]
        gcongr
        exact hfS.trans (mul_le_mul_of_nonneg_right (le_abs_self _) htK)
    _ = _ := by ring

end MockTheta.N77
