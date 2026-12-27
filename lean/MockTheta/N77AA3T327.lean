module

public import MockTheta.N77AA3T327b
import Mathlib.Tactic

/-!
# v284 Theorem 327: exact asymptotics of the bilateral series on the whole unit circle

* `n77_aa3_T327a`: the generic case `|α| < ½` (with the modulus form `|B| = …(1 + O(t))`);
* `n77_aa3_m1`: the closed form at `m = 1`, `z = −1`;
* `n77_aa3_T327b`: the antipodal case `z^m = −1` with the closed form at `m = 1`;
* `n77_aa3_T327`: both parts.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44
  MockTheta.N9 MockTheta.Z2

/-- **Theorem 327 (a)** of v284 (generic case `|α| < ½`). Let `m` be odd, `ζ` a primitive `m`-th
root of unity, `|z| = 1`, `z^m = e^{2πiα}` with `|α| < ½`, `w` the root of `w² + w = e^{−2πiα}`
with `|w| < 1`, `X* = −log w`, `y = e^{−X*/m}`, `β = (1 + 2w)/(1 + w)`, `T = m²t`. As `t → 0⁺`,
`B(z; ζe^{−t}) = F(z; ζe^{−t}) + f₁(z; ζe^{−t})/(2z) = (2π/(Tβ))^{1/2}e^{V_α(X*)/T}(𝔤(y)A(h/m; z)
+ O(t))`, where `Re V_α(X*) = Φ*(|α|)`; and whenever `𝔤(y)A(h/m; z) ≠ 0`,
`|B(z; ζe^{−t})| = (2π/(T|β|))^{1/2}|𝔤(y)A(h/m; z)|e^{Φ*(|α|)/T}(1 + O(t))`.

Scope: `ζ` is any primitive `m`-th root of unity (the text: `e^{2πih/m}`, `gcd(h, m) = 1`) and
`z` any point of the unit circle with `z^m = e^{2πiα}`; `B` is `Fz z q + n9_f1z z q/(2z)`,
`V_α` is `z10_V`, `X*` is `z10_Xs w`, `𝔤` is `zf_g` and `A(h/m; z)` is `zf_Wc m ζ z y 0` with
principal powers; `Φ*` is `n44_Phi`, so the decay on `a₀ < |α| < ½` follows with v231
Lemma P302 (b) (`n44_P302_b`); the O-terms are explicit bounds `C·t` for `0 < t ≤ t₀`.
[formalises: v284 Theorem 327 (a)] -/
theorem n77_aa3_T327a {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * α)) :
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
      Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 + e)) ∧
    (z10_V α (z10_Xs w)).re = n44_Phi |α| ∧
    (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 ≠ 0 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
        ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ =
          √(2 * π / ((m : ℝ) ^ 2 * t * ‖(1 + 2 * w) / (1 + w)‖)) *
            ‖zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0‖ *
            Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) * (1 + δ)) := by
  obtain ⟨C, t₀, ht₀, hmain⟩ := n77_aa3_T327a_aux hodd hζ hα hw hw1 hz hzm
  obtain ⟨hΦ, -⟩ := n77_aa3_Phi_gt hα hw hw1
  refine ⟨⟨C, t₀, ht₀, hmain⟩, hΦ, fun hG ↦ ?_⟩
  set G := zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 with hGd
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG
  refine ⟨C / ‖G‖, t₀, ht₀, fun t ht htt ↦ ?_⟩
  obtain ⟨e, he, hB⟩ := hmain t ht htt
  have hm := hodd.pos
  set β := (1 + 2 * w) / (1 + w)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  refine ⟨(‖G + e‖ - ‖G‖) / ‖G‖, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hGn, div_le_iff₀ hGn]
    have := abs_norm_sub_norm_le (G + e) G
    rw [add_sub_cancel_left] at this
    have h2 : C / ‖G‖ * t * ‖G‖ = C * t := by field_simp
    linarith
  · rw [hB, norm_mul, norm_mul, hTc, Complex.norm_exp, div_ofReal_re, ← hΦ]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow]
    have hn : ‖2 * π / (((T : ℝ) : ℂ) * β)‖ = 2 * π / (T * ‖β‖) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hT.le, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    rw [hn]
    have : ‖G‖ * (1 + (‖G + e‖ - ‖G‖) / ‖G‖) = ‖G + e‖ := by field_simp; ring
    set δ := (‖G + e‖ - ‖G‖) / ‖G‖
    calc √(2 * π / (T * ‖β‖)) * Real.exp ((z10_V α (z10_Xs w)).re / T) * ‖G + e‖ =
        √(2 * π / (T * ‖β‖)) * Real.exp ((z10_V α (z10_Xs w)).re / T) * (‖G‖ * (1 + δ)) := by
          rw [this]
      _ = _ := by ring

/-- `1 + e^{∓2πi/3} = e^{∓πi/3}`. -/
lemma n77_aa3_one_add_exp (s : ℝ) (hs : s = 1 ∨ s = -1) :
    1 + cexp (((s * (2 * π / 3)) : ℝ) * I) = cexp (((s * (π / 3)) : ℝ) * I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := z10_cos_two_pi_div_three
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rcases hs with hs | hs <;> subst hs
  · simp only [one_mul]; rw [h1, h2, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg]
    rw [h1, h2, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring

/-- `𝔤(e^{∓2πi/3}) = 2^{−1/2}e^{∓πi/2}` at `m = 1`. -/
lemma n77_aa3_g1 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    zf_g 1 1 (cexp (((s * -(2 * π / 3)) : ℝ) * I)) =
      ((√(1 / 2) : ℝ) : ℂ) * cexp (((s * -(π / 2)) : ℝ) * I) := by
  have hπ := Real.pi_pos
  have hs' : s ^ 2 = 1 := by rcases hs with hs | hs <;> subst hs <;> norm_num
  have habs : |s| = 1 := by rcases hs with hs | hs <;> subst hs <;> norm_num
  have h1 := n77_aa3_one_add_exp (-s) (by rcases hs with hs | hs <;> subst hs <;> norm_num)
  rw [show -s * (2 * π / 3) = s * -(2 * π / 3) by ring,
    show -s * (π / 3) = s * -(π / 3) by ring] at h1
  unfold zf_g
  simp only [prod_range_one, zero_add, pow_one, one_mul, Nat.cast_one, div_one]
  have e1 : cexp (((s * -(2 * π / 3)) : ℝ) * I) =
      ((1 : ℝ) : ℂ) * cexp (((s * -(2 * π / 3)) : ℝ) * I) := by push_cast; ring
  have e2 : (1 + cexp (((s * -(2 * π / 3)) : ℝ) * I)) / (1 + 1) =
      ((1 / 2 : ℝ) : ℂ) * cexp (((s * -(π / 3)) : ℝ) * I) := by
    rw [h1]; push_cast; ring
  have hb1 : -π < s * -(2 * π / 3) := by
    rcases hs with hs | hs <;> subst hs <;> linarith
  have hb2 : s * -(2 * π / 3) ≤ π := by
    rcases hs with hs | hs <;> subst hs <;> linarith
  have hb3 : -π < s * -(π / 3) := by
    rcases hs with hs | hs <;> subst hs <;> linarith
  have hb4 : s * -(π / 3) ≤ π := by
    rcases hs with hs | hs <;> subst hs <;> linarith
  have cp1 := n77_aa3_cpow_polar (r := 1) one_pos hb1 hb2
  have cp2 := n77_aa3_cpow_polar (r := 1 / 2) (by norm_num) hb3 hb4
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring] at cp1 cp2
  rw [show (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, e2, e1, cp1, cp2,
    Real.sqrt_one, ofReal_one, one_mul, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `e^{iθ} + e^{−iθ} = 2cos θ`. -/
lemma n77_aa3_exp_add_exp (θ : ℝ) :
    cexp ((θ : ℂ) * I) + cexp (((-θ : ℝ) : ℂ) * I) = 2 * ((Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf

set_option maxHeartbeats 1000000 in
-- the closed form is unfolded in one context
/-- The case `m = 1`, `z = −1` of Theorem 327 (b):
`F(−1; e^{−t}) − f₁(−1; e^{−t})/2 =
2(π/(t√3))^{1/2}e^{−π²/(3t)}(cos(Cl₂(π/3)/t − 5π/12) + O(t))`. -/
theorem n77_aa3_m1 : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
    Fz (-1) (cexp (-(t : ℂ))) - 1 / 2 * n9_f1z (-1) (cexp (-(t : ℂ))) =
      2 * ((√(π / (t * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / t) : ℝ) : ℂ) *
        (((Real.cos (Cl2 (π / 3) / t - 5 * π / 12)) : ℝ) + e) := by
  obtain ⟨C, t₀, ht₀, h⟩ := n77_aa3_T327b_aux (m := 1) odd_one IsPrimitiveRoot.one (z := -1)
    (by simp) (by simp)
  refine ⟨2 * |C|, t₀, ht₀, fun t ht htt ↦ ?_⟩
  obtain ⟨ep, em, hep, hem, hB⟩ := h t ht htt
  have hy1 : cexp (-(2 * π * I / (3 * ((1 : ℕ) : ℂ)))) =
      cexp ((((1 : ℝ) * -(2 * π / 3)) : ℝ) * I) := by congr 1; push_cast; ring
  have hy2 : cexp (2 * π * I / (3 * ((1 : ℕ) : ℂ))) =
      cexp ((((-1 : ℝ) * -(2 * π / 3)) : ℝ) * I) := by congr 1; push_cast; ring
  have hW : ∀ y : ℂ, zf_Wc 1 1 (-1) y 0 = 1 := fun y ↦ by simp [zf_Wc, zf_cc]
  rw [hy1, hy2, n77_aa3_g1 1 (Or.inl rfl), n77_aa3_g1 (-1) (Or.inr rfl), hW, hW] at hB
  simp only [Nat.cast_one, one_pow, one_mul, mul_one] at hB
  set c : ℝ := √(1 / 2) with hcd
  have hc : 1 / 2 ≤ c := by
    rw [hcd, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc0 : 0 < c := by linarith
  set θ := Cl2 (π / 3) / t - 5 * π / 12 with hθd
  set X := cexp (((Cl2 (π / 3) / t + π / 12 : ℝ) : ℂ) * I) * ep +
    cexp (((-(Cl2 (π / 3) / t) - π / 12 : ℝ) : ℂ) * I) * em with hXd
  have hsq : √(π / (t * √3)) = √(2 * π / (t * √3)) * c := by
    rw [hcd, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  refine ⟨X / (2 * c), ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ (by simp; positivity)]
    have h2 : ‖(2 : ℂ) * (c : ℂ)‖ = 2 * c := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    rw [h2]
    have hX : ‖X‖ ≤ ‖ep‖ + ‖em‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul]
    have : C * t ≤ |C| * t := by gcongr; exact le_abs_self C
    nlinarith [norm_nonneg X]
  · have hB' : Fz (-1) (cexp (-(t : ℂ))) - 1 / 2 * n9_f1z (-1) (cexp (-(t : ℂ))) =
        Fz (-1) (cexp (-(t : ℂ))) + 1 / (2 * -1) * n9_f1z (-1) (cexp (-(t : ℂ))) := by ring
    rw [hB', hB, hsq]
    have e1 : cexp (((Cl2 (π / 3) / t + π / 12 : ℝ) : ℂ) * I) *
        cexp (((-(π / 2)) : ℝ) * I) = cexp ((θ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; rw [hθd]; push_cast; ring
    have e2 : cexp (((-(Cl2 (π / 3) / t) - π / 12 : ℝ) : ℂ) * I) *
        cexp ((((π / 2)) : ℝ) * I) = cexp (((-θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; rw [hθd]; push_cast; ring
    have hc2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have e4 : ((-1 * -(π / 2) : ℝ) : ℂ) = (((π / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e4]
    have key : cexp (((Cl2 (π / 3) / t + π / 12 : ℝ) : ℂ) * I) *
          ((c : ℂ) * cexp (((-(π / 2)) : ℝ) * I) + ep) +
        cexp (((-(Cl2 (π / 3) / t) - π / 12 : ℝ) : ℂ) * I) *
          ((c : ℂ) * cexp ((((π / 2)) : ℝ) * I) + em) =
        (c : ℂ) * (cexp ((θ : ℂ) * I) + cexp (((-θ : ℝ) : ℂ) * I)) + X := by
      rw [← e1, ← e2, hXd]; ring
    rw [key, n77_aa3_exp_add_exp]
    push_cast
    field_simp

/-- **Theorem 327 (b)** of v284 (antipodal case `α = ½`, `z^m = −1`). For odd `m`, `ζ` a
primitive `m`-th root of unity, `|z| = 1`, `z^m = −1`, `T = m²t`, `y_± = e^{∓2πi/(3m)}`,
`A_± = A(h/m; z)` at `y = y_±`: as `t → 0⁺`, `B(z; ζe^{−t}) = (2π/(T√3))^{1/2}e^{−π²/(3T)}
[e^{iCl₂(π/3)/T + iπ/12}(𝔤(y₊)A₊ + O(t)) + e^{−iCl₂(π/3)/T − iπ/12}(𝔤(y₋)A₋ + O(t))]`; at
`m = 1`, `z = −1`: `ψ₁*(e^{−t}) − f₁*(e^{−t})/2 = 2(π/(t√3))^{1/2}e^{−π²/(3t)}
(cos(Cl₂(π/3)/t − 5π/12) + O(t))`.

Scope: as in `n77_aa3_T327a`; `ψ₁*(q) − f₁*(q)/2` is read as `B(−1; q) = F(−1; q) − f₁(−1; q)/2`
(`Fz (−1) q − n9_f1z (−1) q/2`); the O-terms are explicit bounds `C·t` (complex) for
`0 < t ≤ t₀`.
[formalises: v284 Theorem 327 (b)] -/
theorem n77_aa3_T327b :
    (∀ {m : ℕ}, Odd m → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ m → ∀ {z : ℂ}, ‖z‖ = 1 → z ^ m = -1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ ep em : ℂ, ‖ep‖ ≤ C * t ∧
        ‖em‖ ≤ C * t ∧
        Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
          ((√(2 * π / ((m : ℝ) ^ 2 * t * √3)) : ℝ) : ℂ) *
            ((Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
            (cexp (((Cl2 (π / 3) / ((m : ℝ) ^ 2 * t) + π / 12 : ℝ) : ℂ) * I) *
                (zf_g m ζ (cexp (-(2 * π * I / (3 * m)))) *
                  zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 + ep) +
              cexp (((-(Cl2 (π / 3) / ((m : ℝ) ^ 2 * t)) - π / 12 : ℝ) : ℂ) * I) *
                (zf_g m ζ (cexp (2 * π * I / (3 * m))) *
                  zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 + em))) ∧
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
      Fz (-1) (cexp (-(t : ℂ))) - 1 / 2 * n9_f1z (-1) (cexp (-(t : ℂ))) =
        2 * ((√(π / (t * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / t) : ℝ) : ℂ) *
          (((Real.cos (Cl2 (π / 3) / t - 5 * π / 12)) : ℝ) + e) :=
  ⟨fun hodd _ hζ _ hz hzm ↦ n77_aa3_T327b_aux hodd hζ hz hzm, n77_aa3_m1⟩

/-- **Theorem 327** of v284: (a) `n77_aa3_T327a` and (b) `n77_aa3_T327b`.

Scope: as in `n77_aa3_T327a` and `n77_aa3_T327b`.
[formalises: v284 Theorem 327] -/
theorem n77_aa3_T327 :
    (∀ {m : ℕ}, Odd m → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ m → ∀ {α : ℝ}, |α| < 1 / 2 →
      ∀ {w : ℂ}, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
      ∀ {z : ℂ}, ‖z‖ = 1 → z ^ m = cexp (2 * π * I * α) →
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
        Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
          (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
            cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
            (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 + e)) ∧
      (z10_V α (z10_Xs w)).re = n44_Phi |α| ∧
      (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 ≠ 0 →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
          ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ =
            √(2 * π / ((m : ℝ) ^ 2 * t * ‖(1 + 2 * w) / (1 + w)‖)) *
              ‖zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0‖ *
              Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t)) * (1 + δ))) ∧
    (∀ {m : ℕ}, Odd m → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ m → ∀ {z : ℂ}, ‖z‖ = 1 → z ^ m = -1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ ep em : ℂ, ‖ep‖ ≤ C * t ∧
        ‖em‖ ≤ C * t ∧
        Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
          ((√(2 * π / ((m : ℝ) ^ 2 * t * √3)) : ℝ) : ℂ) *
            ((Real.exp (-(π ^ 2 / 3) / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
            (cexp (((Cl2 (π / 3) / ((m : ℝ) ^ 2 * t) + π / 12 : ℝ) : ℂ) * I) *
                (zf_g m ζ (cexp (-(2 * π * I / (3 * m)))) *
                  zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 + ep) +
              cexp (((-(Cl2 (π / 3) / ((m : ℝ) ^ 2 * t)) - π / 12 : ℝ) : ℂ) * I) *
                (zf_g m ζ (cexp (2 * π * I / (3 * m))) *
                  zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 + em))) ∧
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
      Fz (-1) (cexp (-(t : ℂ))) - 1 / 2 * n9_f1z (-1) (cexp (-(t : ℂ))) =
        2 * ((√(π / (t * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / t) : ℝ) : ℂ) *
          (((Real.cos (Cl2 (π / 3) / t - 5 * π / 12)) : ℝ) + e) :=
  ⟨fun hodd _ hζ _ hα _ hw hw1 _ hz hzm ↦ n77_aa3_T327a hodd hζ hα hw hw1 hz hzm,
    n77_aa3_T327b⟩

end MockTheta.N77
