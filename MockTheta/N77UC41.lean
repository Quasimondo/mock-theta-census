module

public import MockTheta.N77TC41
public import MockTheta.Dilog
import Mathlib.Tactic

/-!
# v176 Corollary 41: the value `1/240` for the 14 functions of Theorem 168

The 14 census functions of the class "neither" in the family `((−q), 1/(−q); +, +)` have the
forms `(1, −1, 2)` and `(1, −1, 3)`. For them `H_odd(U, V) = −Q(U, V) + B(U) − B(V)` is
`H_odd` of Theorem 169 for the swapped form `(c, −1, 1)`, so `max H_odd = k₁(v₁)` with
`v₁ = log φ` (`v = log(1 + e^{−v})` is `e^v = φ`), and `k₁(log φ) = −log²φ/2 + Li₂(−1/φ) + π²/12
= π²/60` by `Li₂(−1/φ) = log²φ/2 − π²/15` (duplication and reflection at `1/φ`). With
Theorem 168: `t·log f → π²/60`, so `κ(1) = (π²/60)/(4π²) = 1/240`, the census value.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75 MockTheta.K159 MockTheta.V189 MockTheta.N55

/-- `H_odd` for `((−q), 1/(−q))` is `H_odd` for `(1/(−q), (−q))` with the variables swapped. -/
lemma n77_uu_H_swap (a b c : ℤ) (U V : ℝ) :
    n74_b_H 1 a b c (-1) 1 U V = n74_b_H 1 c b a 1 (-1) V U := by
  simp only [n74_b_H, n74_b_w, n74_b_Q, Nat.not_even_one, ite_false]
  push_cast; ring

lemma n77_uu_Hmax_swap (a b c : ℤ) :
    n74_b_Hmax 1 a b c (-1) 1 = n74_b_Hmax 1 c b a 1 (-1) := by
  unfold n74_b_Hmax
  rw [Set.image2_swap]
  simp only [n77_uu_H_swap]

/-- `v₁ = log φ`. -/
lemma n77_uu_vc_one : n74_b_vc 1 = Real.log Real.goldenRatio := by
  obtain ⟨-, hv⟩ := n74_b_vc_spec (c := 1) one_pos
  rw [n55c_g_one] at hv
  push_cast at hv
  rw [one_mul] at hv
  set v := n74_b_vc 1
  set L := Real.log Real.goldenRatio
  have hφ := Real.goldenRatio_pos
  have hL : L = Real.log (1 + Real.exp (-L)) := by
    have h1 : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
      have h2 : (Real.goldenRatio - 1) * Real.goldenRatio = 1 := by
        nlinarith [Real.goldenRatio_sq]
      rw [← eq_inv_of_mul_eq_one_left h2]; ring
    rw [Real.exp_neg, Real.exp_log hφ, h1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : Real.log (1 + Real.exp (-L)) < Real.log (1 + Real.exp (-v)) :=
      Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.2 (neg_lt_neg h)])
    linarith
  · have : Real.log (1 + Real.exp (-v)) < Real.log (1 + Real.exp (-L)) :=
      Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.2 (neg_lt_neg h)])
    linarith

/-- `Li₂(−1/φ) = log²φ/2 − π²/15`. -/
lemma n77_uu_Li2_neg_inv_gold :
    Li2R (-Real.goldenRatio⁻¹) = Real.log Real.goldenRatio ^ 2 / 2 - π ^ 2 / 15 := by
  set φ := Real.goldenRatio
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hi : φ⁻¹ = φ - 1 := by field_simp; nlinarith [Real.goldenRatio_sq]
  have hi0 : 0 < φ⁻¹ := inv_pos.2 hφ0
  have hi1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have e1 := Li2R_reflection hi0 hi1
  have h1 : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by rw [hi]; nlinarith [Real.goldenRatio_sq]
  rw [h1, Real.log_pow, Real.log_inv] at e1
  have e3 := Li2R_dup (x := φ⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  have e4 := Li2R_inv_gold
  push_cast at e1 e3
  nlinarith [e1, e3, e4]

/-- `k₁(v₁) = k₁(log φ) = π²/60`. -/
lemma n77_uu_kc_one : n74_b_kc 1 (n74_b_vc 1) = π ^ 2 / 60 := by
  rw [n77_uu_vc_one, n74_b_kc, n74_b_B_eq (Real.log_nonneg Real.one_lt_goldenRatio.le),
    Real.exp_neg, Real.exp_log Real.goldenRatio_pos, n77_uu_Li2_neg_inv_gold]
  push_cast; ring

/-- `max H_odd = π²/60` for the forms `(1, −1, 2)`, `(1, −1, 3)` and `F₁ = (−q)_m`,
`F₂ = 1/(−q)_n`. -/
lemma n77_uu_Hmax168 {c : ℤ} (hc : c = 2 ∨ c = 3) :
    n74_b_Hmax 1 1 (-1) c (-1) 1 = π ^ 2 / 60 := by
  rw [n77_uu_Hmax_swap]
  have hf : (c, (-1 : ℤ), (1 : ℤ)) ∈ n75_d_forms := by
    rcases hc with rfl | rfl <;> simp [n75_d_forms]
  obtain ⟨ha, hc1, -, hh⟩ := n75_j_cor47.1 _ _ _ hf
  rw [n74_b_Hmax1 ha hc1 hh, n77_uu_kc_one]

/-- The 14 functions of the class "neither" in the family `((−q), 1/(−q); +, +)`: the forms
`(1, −1, 2)`, `(1, −1, 3)`, and the census cell at `q = 1`: `1/240` (`c = 2`), `20/4801`
(`c = 3`). -/
lemma n77_uu_all168 : n77_tt_census.all (fun x ↦ !(n77_tt_f168 x && x.cls == 1) ||
    (x.a == 1 && x.b == -1 && (x.c == 2 || x.c == 3) && x.s₁ == 1 && x.s₂ == 1 &&
      x.cells.contains (0, 1, (if x.c == 2 then 1 else 20), (if x.c == 2 then 240 else 4801))))
      = true := by
  decide +kernel

/-- **v176 Corollary 41, the value `1/240`.** Each of the 14 census functions of the class
"neither" in the family `((−q), 1/(−q); +, +)` (Theorem 168) has the form `(1, −1, 2)` or
`(1, −1, 3)`, is positive at `q = e^{−t}`, and `t·log f → max H_odd = π²/60`; so
`κ(1) = (π²/60)/(4π²) = 1/240`. The census cell at `q = 1` is `1/240` for the six functions
with `c = 2`; for the eight with `c = 3` the census recorded `20/4801` (within `10⁻⁶` of
`1/240`, a fit with a large denominator).

Scope: the functions are `n74_b_f 1 t 1 1 a b c d e (−1) 1` (`F₁ = (−q)_m`, `F₂ = 1/(−q)_n`)
with the parameters of the census table `n77_tt_census`; `max H_odd` is `n74_b_Hmax 1`.
[formalises: v176 Corollary 41 (given the census table, the value 1/240)] -/
theorem n77_uu_cor41_240 :
    ∀ x ∈ n77_tt_census, n77_tt_f168 x = true → x.cls = 1 →
      x.a = 1 ∧ x.b = -1 ∧ (x.c = 2 ∨ x.c = 3) ∧ (x.c = 2 → (0, 1, 1, 240) ∈ x.cells) ∧
      (x.c = 3 → (0, 1, 20, 4801) ∈ x.cells) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f 1 t 1 1 x.a x.b x.c x.d x.e (-1) 1 =
        (‖n74_b_f 1 t 1 1 x.a x.b x.c x.d x.e (-1) 1‖ : ℂ) ∧
        0 < ‖n74_b_f 1 t 1 1 x.a x.b x.c x.d x.e (-1) 1‖) ∧
      n74_b_Hmax 1 x.a x.b x.c (-1) 1 = π ^ 2 / 60 ∧
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t 1 1 x.a x.b x.c x.d x.e (-1) 1‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / 60)) ∧
      π ^ 2 / 60 / (4 * π ^ 2) = 1 / 240 := by
  intro x hx h168 hcls
  have h1 := List.all_eq_true.1 n77_uu_all168 x hx
  simp only [h168, hcls, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, -⟩, -⟩, hcell⟩ := h1
  have hc' : x.c = 2 ∨ x.c = 3 := hc
  have hH : n74_b_Hmax 1 x.a x.b x.c (-1) 1 = π ^ 2 / 60 := by
    rw [ha, hb]; exact n77_uu_Hmax168 hc'
  have hpd : x.b ^ 2 < x.a * x.c := by rw [ha, hb]; rcases hc' with h | h <;> rw [h] <;> norm_num
  obtain ⟨hpos, -, hlog⟩ := n74_b_theorem168 (a := x.a) (b := x.b) (c := x.c) x.d x.e
    (by rw [ha]; norm_num) (by rcases hc' with h | h <;> rw [h] <;> norm_num) hpd
    (Or.inr rfl) (Or.inl rfl)
  refine ⟨ha, hb, hc', fun h ↦ by simpa [h] using hcell, fun h ↦ by simpa [h] using hcell,
    hpos, hH, hH ▸ hlog, ?_⟩
  have : π ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **v176 Corollary 41, with the census table.** `n77_tt_cor41` (the analytic part, the census
counts, the statements for every census function of the families of Theorems 176, 177, 169 and
with two factors `1/(−q)`) together with `n77_uu_cor41_240`: the 14 functions of the class
"neither" of Theorem 168 have `t·log f → π²/60`, so `κ(1) = 1/240`.

Scope: as in `n77_tt_cor41` and `n77_uu_cor41_240`. Not formalised: that the exponents
`k₂(v₂)/(4π²) = 0.0024569`, `k₃(v₃)/(4π²) = 0.0017469` (and `0.0286958` at `q = −1`) are not
rational; this is not proved in the text either (v173, Remark 2 of §4, says so), and it is a
question about dilogarithm values at algebraic numbers that is open.
[formalises: v176 Corollary 41 (given the census table, except irrationality)] -/
theorem n77_uu_cor41 : type_of% n77_tt_cor41 ∧ type_of% n77_uu_cor41_240 :=
  ⟨n77_tt_cor41, n77_uu_cor41_240⟩

end MockTheta.N77
