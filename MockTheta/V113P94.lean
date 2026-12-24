module

public import MockTheta.V115P96
import Mathlib.Tactic

/-!
# v113 Lemma P94: the double sum `G(x)` and the function `ℱ`

Formal setting: `p = X` (`pp`) in `K⸨X⸩`, `Q = p²`. `ℱ(y) = Σ_r y^r p^{r²+r}/(p³; p²)_r`,
`w_s = p^{s(s+1)/2}/(p²; p²)_s`, `G(x) = Σ_{r,s} x^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r(p²; p²)_s)`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V113

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

lemma ve_vp3 : Valued.v ((pp : K⸨X⸩) ^ 3) < 1 := by
  rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num

lemma ve_v_c3 (n : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 3; pp ^ 2)_n) = 1 :=
  valuation_qPochhammer ve_vp3 V115.ve_vp2 n

lemma ve_c3_ne (n : ℕ) : (((pp : K⸨X⸩) ^ 3; pp ^ 2)_n) ≠ 0 := by
  intro h; have := ve_v_c3 (K := K) n; rw [h, map_zero] at this; exact zero_ne_one this

/-- The terms of `ℱ(y)`. -/
noncomputable def ve_Ft (y : K⸨X⸩) (r : ℕ) : K⸨X⸩ :=
  y ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r) / ((pp ^ 3; pp ^ 2)_r)

/-- `ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r`. -/
noncomputable def ve_F (y : K⸨X⸩) : K⸨X⸩ := ∑' r : ℕ, ve_Ft y r

lemma ve_hasSum_F {y : K⸨X⸩} {m : ℕ} (hy : Valued.v y ≤ exp (m : ℤ)) :
    HasSum (ve_Ft y) (ve_F y) :=
  (LaurentSeries.summable_of_valuation_le ((m : ℤ) ^ 2) fun r ↦ by
    rw [ve_Ft, map_div₀, ve_v_c3, div_one, map_mul, map_pow, v_pp_pow]
    calc _ ≤ exp (m : ℤ) ^ r * exp (-((r ^ 2 + r : ℕ) : ℤ)) := by gcongr
      _ ≤ _ := by
        rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]; push_cast; nlinarith).hasSum

lemma ve_v_one_sub' : Valued.v (1 - (pp : K⸨X⸩)) = 1 := V115.ve_v_one_sub

lemma ve_v_inv_pow (s : ℕ) : Valued.v (((pp : K⸨X⸩) ^ s)⁻¹) = exp (s : ℤ) := by
  rw [map_inv₀, v_pp_pow, ← exp_neg, neg_neg]

/-- Lemma P94 (ii): `ℱ(y) = (1 − p) + p(1 + yp)·ℱ(yp²)`. -/
lemma ve_F_rec {y : K⸨X⸩} {m : ℕ} (hy : Valued.v y ≤ exp (m : ℤ)) :
    ve_F y = (1 - pp) + pp * (1 + y * pp) * ve_F (y * pp ^ 2) := by
  have hy2 : Valued.v (y * (pp : K⸨X⸩) ^ 2) ≤ exp (m : ℤ) := by
    rw [map_mul]; exact mul_le_of_le_one_right' V115.ve_vp2 |>.trans hy
  have h1 := ve_hasSum_F hy
  have h2 := ve_hasSum_F hy2
  have hd := h1.sub (h2.mul_left (pp : K⸨X⸩))
  rw [← hasSum_nat_add_iff' 1] at hd
  have e : ∀ k : ℕ, ve_Ft y (k + 1) - pp * ve_Ft (y * pp ^ 2) (k + 1) =
      y * pp ^ 2 * ve_Ft (y * pp ^ 2) k := fun k ↦ by
    have hne : (1 : K⸨X⸩) - pp ^ 3 * (pp ^ 2) ^ k ≠ 0 := by
      intro h
      have := v_one_sub (K := K) (k := 2 * k + 3) (by omega)
      rw [show (pp : K⸨X⸩) ^ (2 * k + 3) = pp ^ 3 * (pp ^ 2) ^ k by ring, h, map_zero] at this
      exact zero_ne_one this
    have hc := ve_c3_ne (K := K) k
    rw [ve_Ft, ve_Ft, ve_Ft, qPochhammer_succ']
    field_simp
    ring
  have h0 : ve_Ft y 0 - pp * ve_Ft (y * pp ^ 2) 0 = 1 - pp := by simp [ve_Ft]
  simp only [Finset.sum_range_one, h0] at hd
  have := hd.unique ((h2.mul_left (y * pp ^ 2)).congr_fun fun k ↦ e k)
  linear_combination this

lemma ve_tri2 (s : ℕ) : s * (s + 1) / 2 * 2 = s * (s + 1) :=
  Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self s))

lemma ve_ineq (r s : ℕ) : r + s + r * s ≤ r ^ 2 + r + s * (s + 1) / 2 := by
  have h := ve_tri2 s
  rcases le_or_gt s r with hsr | hrs
  · have := V115.ve_le_tri s; nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, s = r + d + 1 := ⟨s - r - 1, by omega⟩
    set T := (r + d + 1) * (r + d + 1 + 1) / 2
    have h2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
    nlinarith [Nat.zero_le (d * d)]

/-- The terms of `G(x)`. -/
noncomputable def ve_Gt (x : K⸨X⸩) (n : ℕ × ℕ) : K⸨X⸩ :=
  x ^ n.1 * (pp : K⸨X⸩) ^ (n.1 ^ 2 + n.1) * pp ^ (n.2 * (n.2 + 1) / 2) *
    ((pp : K⸨X⸩) ^ (n.1 * n.2))⁻¹ / (((pp : K⸨X⸩) ^ 3; pp ^ 2)_n.1 * ((pp ^ 2; pp ^ 2)_n.2))

/-- `G(x) = Σ_{r,s≥0} x^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r(p²; p²)_s)`. -/
noncomputable def ve_G (x : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ × ℕ, ve_Gt x n

lemma ve_summable_G {x : K⸨X⸩} (hx : Valued.v x ≤ 1) : Summable (ve_Gt x) :=
  V115.ve_summable_prod fun n ↦ by
    rw [ve_Gt, map_div₀]
    simp only [map_mul]
    rw [V115.ve_v_c2, ve_v_c3, mul_one, div_one, map_pow, v_pp_pow, v_pp_pow, ve_v_inv_pow]
    calc _ ≤ 1 ^ n.1 * exp (-((n.1 ^ 2 + n.1 : ℕ) : ℤ)) *
          exp (-((n.2 * (n.2 + 1) / 2 : ℕ) : ℤ)) * exp ((n.1 * n.2 : ℕ) : ℤ) := by gcongr
      _ ≤ _ := by
        rw [one_pow, one_mul, ← exp_add, ← exp_add, exp_le_exp]
        have := ve_ineq n.1 n.2
        have h : ((n.1 + n.2 + n.1 * n.2 : ℕ) : ℤ) ≤
            ((n.1 ^ 2 + n.1 + n.2 * (n.2 + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at h ⊢; linarith

/-- `G(x) = Σ_s w_s·ℱ(xp^{−s})`. -/
lemma ve_G_rows {x : K⸨X⸩} (hx : Valued.v x ≤ 1) :
    HasSum (fun s : ℕ ↦ V115.ve_w s * ve_F (x * ((pp : K⸨X⸩) ^ s)⁻¹)) (ve_G x) := by
  have hs := ve_summable_G hx
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  refine hsw.prod_fiberwise fun s ↦ ?_
  have hy : Valued.v (x * ((pp : K⸨X⸩) ^ s)⁻¹) ≤ exp (s : ℤ) := by
    rw [map_mul, ve_v_inv_pow]; exact mul_le_of_le_one_left' hx
  refine ((ve_hasSum_F hy).mul_left (V115.ve_w s)).congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [ve_Gt, ve_Ft, V115.ve_w, mul_pow, inv_pow, ← pow_mul, mul_comm s r]
  ring

/-- `ω(Q^{3/4−t/2}; Q) = Σ_s Q^{s²/4+3s/4−ts/2}/(Q)_s`, in `p = Q^{1/2}`. -/
noncomputable def ve_ωA (t : ℕ) : K⸨X⸩ :=
  ∑' s : ℕ, (pp : K⸨X⸩) ^ (s * (s + 3) / 2) * (((pp : K⸨X⸩) ^ t)⁻¹) ^ s / ((pp ^ 2; pp ^ 2)_s)

/-- `A_t = Q^{t²/2−t/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}` of v111 (`j = 1`), in `p`. -/
noncomputable def ve_A (t : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (t ^ 2 - t) * ve_ωA t / ((pp ^ 3; pp ^ 2)_(t - 1))

lemma ve_hasSum_ωA (t : ℕ) : HasSum (fun s : ℕ ↦ (pp : K⸨X⸩) ^ (s * (s + 3) / 2) *
    (((pp : K⸨X⸩) ^ t)⁻¹) ^ s / ((pp ^ 2; pp ^ 2)_s)) (ve_ωA t) :=
  (LaurentSeries.summable_of_valuation_le ((t : ℤ) ^ 2) fun s ↦ by
    rw [map_div₀, V115.ve_v_c2, div_one, map_mul, v_pp_pow, map_pow, ve_v_inv_pow,
      ← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul, V115.ve_tri3]
    have h := ve_tri2 s
    generalize s * (s + 1) / 2 = T at h ⊢
    have h' : ((T * 2 : ℕ) : ℤ) = ((s * (s + 1) : ℕ) : ℤ) := by rw [h]
    push_cast at h' ⊢; nlinarith).hasSum

lemma ve_A_rows {x : K⸨X⸩} (hx : Valued.v x ≤ 1) :
    HasSum (fun r : ℕ ↦ x ^ r * ve_A (K := K) (r + 1)) (ve_G x) := by
  refine (ve_summable_G hx).hasSum.prod_fiberwise fun r ↦ ?_
  convert (ve_hasSum_ωA (K := K) (r + 1)).mul_left (x ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r) /
    ((pp ^ 3; pp ^ 2)_r)) using 1
  · funext s
    rw [ve_Gt, V115.ve_tri3, pow_add, inv_pow, ← pow_mul, show (r + 1) * s = r * s + s by ring,
      pow_add]
    have := pp_ne_zero (K := K)
    field_simp
    ring
  · rw [ve_A, show (r + 1) ^ 2 - (r + 1) = r ^ 2 + r by
      rw [show (r + 1) ^ 2 = r ^ 2 + r + (r + 1) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel]
    ring

/-! ### (iii): the split along the recurrence of `ℱ` -/

/-- `c₀ = c₁ = 0`, `c_{s+2} = (1 − p) + (p + εp^{−s})c_s`. -/
noncomputable def ve_c (ε : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => 0
  | 1 => 0
  | s + 2 => (1 - pp) + (pp + ε * ((pp : K⸨X⸩) ^ s)⁻¹) * ve_c ε s

/-- `α_ε = Σ_l ε^l p^{l²+2l}(−εp; p²)_l/(p²; p²)_{2l}`. -/
noncomputable def ve_αt (ε : K⸨X⸩) (l : ℕ) : K⸨X⸩ :=
  ε ^ l * (pp : K⸨X⸩) ^ (l ^ 2 + 2 * l) * (-ε * pp; (pp : K⸨X⸩) ^ 2)_l /
    ((pp ^ 2; pp ^ 2)_(2 * l))

/-- `β_ε = Σ_l ε^l p^{l²+3l+1}(−εp²; p²)_l/(p²; p²)_{2l+1}`. -/
noncomputable def ve_βt (ε : K⸨X⸩) (l : ℕ) : K⸨X⸩ :=
  ε ^ l * (pp : K⸨X⸩) ^ (l ^ 2 + 3 * l + 1) * (-ε * pp ^ 2; (pp : K⸨X⸩) ^ 2)_l /
    ((pp ^ 2; pp ^ 2)_(2 * l + 1))

noncomputable def ve_α (ε : K⸨X⸩) : K⸨X⸩ := ∑' l, ve_αt ε l
noncomputable def ve_β (ε : K⸨X⸩) : K⸨X⸩ := ∑' l, ve_βt ε l

/-- `γ_ε = Σ_s w_s c_s`. -/
noncomputable def ve_γ (ε : K⸨X⸩) : K⸨X⸩ := ∑' s, V115.ve_w s * ve_c ε s

/-- `V_s = ℱ(εp^{−s})`. -/
noncomputable def ve_V (ε : K⸨X⸩) (s : ℕ) : K⸨X⸩ := ve_F (ε * ((pp : K⸨X⸩) ^ s)⁻¹)

lemma ve_v_eps {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : Valued.v ε = 1 := (V115.ve_eps hε).2

lemma ve_V_rec {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    ve_V ε (s + 2) = (1 - pp) + (pp + ε * ((pp : K⸨X⸩) ^ s)⁻¹) * ve_V ε s := by
  have hy : Valued.v (ε * ((pp : K⸨X⸩) ^ (s + 2))⁻¹) ≤ exp ((s + 2 : ℕ) : ℤ) := by
    rw [map_mul, ve_v_eps hε, one_mul, ve_v_inv_pow]
  have hp := pp_ne_zero (K := K)
  have e : ε * ((pp : K⸨X⸩) ^ (s + 2))⁻¹ * pp ^ 2 = ε * (pp ^ s)⁻¹ := by
    field_simp; ring
  rw [ve_V, ve_F_rec hy, e, ve_V]
  congr 2
  field_simp; ring

lemma ve_V_even {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    ve_V ε (2 * l) = (∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i))⁻¹)) * ve_V ε 0 +
      ve_c ε (2 * l) := by
  induction l with
  | zero => simp [ve_c]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, ve_V_rec hε, ih, prod_range_succ, ve_c]
    ring

lemma ve_V_odd {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    ve_V ε (2 * l + 1) =
      (∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i + 1))⁻¹)) * ve_V ε 1 +
      ve_c ε (2 * l + 1) := by
  induction l with
  | zero => simp [ve_c]
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, ve_V_rec hε, ih, prod_range_succ, ve_c]
    ring

lemma ve_a_closed {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    (pp : K⸨X⸩) ^ (l ^ 2) * ∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i))⁻¹) =
      ε ^ l * pp ^ l * (-ε * pp; (pp : K⸨X⸩) ^ 2)_l := by
  have hp := pp_ne_zero (K := K)
  induction l with
  | zero => simp
  | succ l ih =>
    have key : ∀ P f : K⸨X⸩, (pp : K⸨X⸩) ^ ((l + 1) ^ 2) * (P * f) =
        (pp ^ (l ^ 2) * P) * (pp ^ (2 * l + 1) * f) := fun _ _ ↦ by ring
    rw [prod_range_succ, qPochhammer_succ', key, ih]
    rcases hε with rfl | rfl <;> · field_simp; ring

lemma ve_b_closed {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    (pp : K⸨X⸩) ^ (l ^ 2) * ∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i + 1))⁻¹) =
      ε ^ l * (-ε * pp ^ 2; (pp : K⸨X⸩) ^ 2)_l := by
  have hp := pp_ne_zero (K := K)
  induction l with
  | zero => simp
  | succ l ih =>
    have key : ∀ P f : K⸨X⸩, (pp : K⸨X⸩) ^ ((l + 1) ^ 2) * (P * f) =
        (pp ^ (l ^ 2) * P) * (pp ^ (2 * l + 1) * f) := fun _ _ ↦ by ring
    rw [prod_range_succ, qPochhammer_succ', key, ih]
    rcases hε with rfl | rfl <;> · field_simp; ring

lemma ve_wa {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    V115.ve_w (2 * l) * ∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i))⁻¹) = ve_αt ε l := by
  have hp := pp_ne_zero (K := K)
  have h := ve_a_closed hε l
  rw [mul_comm] at h
  rw [eq_div_of_mul_eq (pow_ne_zero _ hp) h, V115.ve_w, ve_αt,
    show 2 * l * (2 * l + 1) = 2 * (l * (2 * l + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]
  have := V115.ve_c2_ne (K := K) (2 * l)
  field_simp
  ring

lemma ve_wb {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    V115.ve_w (2 * l + 1) * ∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i + 1))⁻¹) =
      ve_βt ε l := by
  have hp := pp_ne_zero (K := K)
  have h := ve_b_closed hε l
  rw [mul_comm] at h
  rw [eq_div_of_mul_eq (pow_ne_zero _ hp) h, V115.ve_w, ve_βt,
    show (2 * l + 1) * (2 * l + 1 + 1) = 2 * ((2 * l + 1) * (l + 1)) by ring,
    Nat.mul_div_cancel_left _ two_pos]
  have := V115.ve_c2_ne (K := K) (2 * l + 1)
  field_simp
  ring

lemma ve_summable_α {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : Summable (ve_αt ε) :=
  LaurentSeries.summable_of_valuation_le 0 fun l ↦ by
    have h1 : Valued.v (-ε * (pp : K⸨X⸩)) ≤ 1 := by
      rw [map_mul, Valuation.map_neg, ve_v_eps hε, one_mul]; exact V115.ve_vp.le
    rw [ve_αt, map_div₀, V115.ve_v_c2, div_one, map_mul, map_mul, map_pow, ve_v_eps hε,
      one_pow, one_mul, v_pp_pow, add_zero]
    calc _ ≤ exp (-((l ^ 2 + 2 * l : ℕ) : ℤ)) * 1 := by
          gcongr; exact valuation_qPochhammer_le h1 V115.ve_vp2 l
      _ ≤ _ := by rw [mul_one, exp_le_exp, neg_le_neg_iff, Nat.cast_le]; nlinarith

lemma ve_summable_β {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : Summable (ve_βt ε) :=
  LaurentSeries.summable_of_valuation_le 0 fun l ↦ by
    have h1 : Valued.v (-ε * (pp : K⸨X⸩) ^ 2) ≤ 1 := by
      rw [map_mul, Valuation.map_neg, ve_v_eps hε, one_mul]; exact V115.ve_vp2
    rw [ve_βt, map_div₀, V115.ve_v_c2, div_one, map_mul, map_mul, map_pow, ve_v_eps hε,
      one_pow, one_mul, v_pp_pow, add_zero]
    calc _ ≤ exp (-((l ^ 2 + 3 * l + 1 : ℕ) : ℤ)) * 1 := by
          gcongr; exact valuation_qPochhammer_le h1 V115.ve_vp2 l
      _ ≤ _ := by rw [mul_one, exp_le_exp, neg_le_neg_iff, Nat.cast_le]; nlinarith

/-- Lemma P94 (iii): `G(ε) = α_ε·ℱ(ε) + β_ε·ℱ(ε/p) + γ_ε`, all three series convergent.

Scope: formal, in `K⸨X⸩` with `p = X`, `ε = ±1`. [formalises: v113 Lemma P94 (iii)] -/
theorem lemmaP94_iii {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    Summable (ve_αt ε) ∧ Summable (ve_βt ε) ∧
      Summable (fun s ↦ V115.ve_w s * ve_c ε s) ∧
      ve_G ε = ve_α ε * ve_F ε + ve_β ε * ve_F (ε / pp) + ve_γ ε := by
  have hG : HasSum (fun s ↦ V115.ve_w s * ve_V ε s) (ve_G ε) := ve_G_rows (ve_v_eps hε).le
  have hE := (hG.summable.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum
  have hO := (hG.summable.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun l : ℕ ↦ 2 * l + 1)).hasSum
  have hα := (ve_summable_α hε).hasSum
  have hβ := (ve_summable_β hε).hasSum
  have hcE : HasSum (fun l ↦ V115.ve_w (2 * l) * ve_c ε (2 * l))
      (∑' l, V115.ve_w (2 * l) * ve_V ε (2 * l) - ve_α ε * ve_V ε 0) :=
    (hE.sub (hα.mul_right (ve_V ε 0))).congr_fun fun l ↦ by
      simp only [Function.comp_apply]
      rw [ve_V_even hε l, ← ve_wa hε l]; ring
  have hcO : HasSum (fun l ↦ V115.ve_w (2 * l + 1) * ve_c ε (2 * l + 1))
      (∑' l, V115.ve_w (2 * l + 1) * ve_V ε (2 * l + 1) - ve_β ε * ve_V ε 1) :=
    (hO.sub (hβ.mul_right (ve_V ε 1))).congr_fun fun l ↦ by
      simp only [Function.comp_apply]
      rw [ve_V_odd hε l, ← ve_wb hε l]; ring
  have hc := HasSum.even_add_odd (f := fun s ↦ V115.ve_w s * ve_c ε s) hcE hcO
  have hGG := hG.unique (HasSum.even_add_odd hE hO)
  simp only [Function.comp_def] at hGG
  refine ⟨ve_summable_α hε, ve_summable_β hε, hc.summable, ?_⟩
  have e0 : ve_V ε 0 = ve_F ε := by simp [ve_V]
  have e1 : ve_V ε 1 = ve_F (ε / pp) := by simp [ve_V, div_eq_mul_inv]
  rw [ve_γ, hc.tsum_eq, hGG, ve_α, ve_β, ← e0, ← e1]
  ring

/-! ### (i), (ii), (iv) -/

lemma ve_exists_bound (y : K⸨X⸩) : ∃ m : ℕ, Valued.v y ≤ exp (m : ℤ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  · have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hy
    refine ⟨(log (Valued.v y)).toNat, ?_⟩
    calc Valued.v y = exp (log (Valued.v y)) := (exp_log h0).symm
      _ ≤ _ := exp_le_exp.mpr (Int.self_le_toNat _)

/-- Lemma P94 (ii): `ℱ(y) = (1 − p) + p(1 + yp)·ℱ(yp²)`.

Scope: formal, in `K⸨X⸩` with `p = X`, for every `y ∈ K⸨X⸩`.
[formalises: v113 Lemma P94 (ii)] -/
theorem lemmaP94_ii (y : K⸨X⸩) :
    HasSum (ve_Ft y) (ve_F y) ∧ ve_F y = (1 - pp) + pp * (1 + y * pp) * ve_F (y * pp ^ 2) := by
  obtain ⟨m, hm⟩ := ve_exists_bound y
  exact ⟨ve_hasSum_F hm, ve_F_rec hm⟩

open Matrix in
/-- Lemma P94 (i): `S₊ = Σ_{t≥1} A_t = G(1)`, `S₋ = Σ_{t≥1} (−1)^t A_t = −G(−1)`,
`G(ε) = Σ_s w_s·ℱ(εp^{−s})`, and the exponent of `G` in `Q = p²` is `½nᵀAn + (r/2 + s/4)`
with `A = (1, −½; −½, ½)`, the inverse of `(2, 2; 2, 4)`.

Scope: formal, in `K⸨X⸩` with `p = X = Q^{1/2}`; `ω(Q^{3/4−t/2}; Q)` is written out as the
series `Σ_s Q^{s²/4+3s/4−ts/2}/(Q)_s` (in `p`), the sums over `t ≥ 1` with `t = r + 1`;
`ε = ±1`. [formalises: v113 Lemma P94 (i)] -/
theorem lemmaP94_i :
    HasSum (fun r : ℕ ↦ ve_A (K := K) (r + 1)) (ve_G 1) ∧
      HasSum (fun r : ℕ ↦ (-1) ^ (r + 1) * ve_A (K := K) (r + 1)) (-ve_G (-1)) ∧
      (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
        HasSum (fun s : ℕ ↦ V115.ve_w s * ve_F (ε * ((pp : K⸨X⸩) ^ s)⁻¹)) (ve_G ε)) ∧
      (!![1, -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ) * !![2, 2; 2, 4] = 1 ∧
      ∀ r s : ℚ, (r ^ 2 + r - r * s + s * (s + 1) / 2) / 2 =
        1 / 2 * (![r, s] ⬝ᵥ ((!![1, -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ
          ![r, s])) + (r / 2 + s / 4) := by
  refine ⟨?_, ?_, fun ε hε ↦ ve_G_rows (ve_v_eps hε).le, ?_, fun r s ↦ ?_⟩
  · simpa using ve_A_rows (K := K) (x := 1) (by simp)
  · have h := (ve_A_rows (K := K) (x := -1) (by simp)).neg
    exact h.congr_fun fun r ↦ by ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `ν(q) = Σ_{n≥0} q^{n²+n}/(−q; q²)_{n+1}`. -/
noncomputable def ve_ν (q : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, q ^ (n ^ 2 + n) / ((-q; q ^ 2)_(n + 1))

/-- `ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n`. -/
noncomputable def ve_ψ (q : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, q ^ ((n + 1) ^ 2) / ((q; q ^ 2)_(n + 1))

lemma ve_c1_succ (n : ℕ) : ((pp : K⸨X⸩); pp ^ 2)_(n + 1) = (1 - pp) * ((pp ^ 3; pp ^ 2)_n) := by
  rw [qPochhammer_add (n := n) (k := 1), show (pp : K⸨X⸩) * (pp ^ 2) ^ 1 = pp ^ 3 by ring]
  simp [qPochhammer]

/-- Lemma P94 (iv): `ℱ(1) = (1 − p)ν(−p)`, `ℱ(1/p) = (1 − p)(1 + 2ψ(p))`, `ℱ(−1/p) = 1 − p`.

Scope: formal, in `K⸨X⸩` with `p = X`. [formalises: v113 Lemma P94 (iv)] -/
theorem lemmaP94_iv :
    ve_F (1 : K⸨X⸩) = (1 - pp) * ve_ν (-pp) ∧
      ve_F ((pp : K⸨X⸩)⁻¹) = (1 - pp) * (1 + 2 * ve_ψ pp) ∧
      ve_F (-(pp : K⸨X⸩)⁻¹) = 1 - pp := by
  have hp := pp_ne_zero (K := K)
  have h1p : (1 : K⸨X⸩) - pp ≠ 0 := by
    intro h; have := ve_v_one_sub' (K := K); rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨?_, ?_, ?_⟩
  · rw [ve_ν, ← tsum_mul_left, ← ((lemmaP94_ii 1).1).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hev : (-(pp : K⸨X⸩)) ^ (n ^ 2 + n) = pp ^ (n ^ 2 + n) := by
      rw [show n ^ 2 + n = n * (n + 1) by ring]; exact Even.neg_pow (Nat.even_mul_succ_self n) _
    have hc := ve_c3_ne (K := K) n
    rw [ve_Ft, neg_neg, neg_sq, ve_c1_succ, hev]
    field_simp
    ring
  · have h := (lemmaP94_ii ((pp : K⸨X⸩)⁻¹)).2
    have hψ : ve_F (pp : K⸨X⸩) =
        (1 - pp) * pp⁻¹ * ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) ^ 2) / ((pp; pp ^ 2)_(n + 1)) := by
      rw [ve_F, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hc := ve_c3_ne (K := K) n
      rw [ve_Ft, ve_c1_succ]; field_simp; ring
    rw [h, show (pp : K⸨X⸩)⁻¹ * pp ^ 2 = pp by field_simp, ve_ψ, hψ]
    field_simp
    ring
  · rw [(lemmaP94_ii _).2]
    field_simp
    ring

/-- The series `ν(−p)` and `ψ(p)` converge. -/
lemma ve_summable_νψ :
    Summable (fun n : ℕ ↦ (-(pp : K⸨X⸩)) ^ (n ^ 2 + n) / ((-(-pp); (-(pp : K⸨X⸩)) ^ 2)_(n + 1)))
      ∧ Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) ^ 2) / ((pp; pp ^ 2)_(n + 1))) := by
  have hp := pp_ne_zero (K := K)
  have h1p : (1 : K⸨X⸩) - pp ≠ 0 := by
    intro h; have := ve_v_one_sub' (K := K); rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨((lemmaP94_ii 1).1.summable.mul_left (1 - pp)⁻¹).congr fun n ↦ ?_,
    ((lemmaP94_ii pp).1.summable.mul_left (pp / (1 - pp))).congr fun n ↦ ?_⟩
  · have hev : (-(pp : K⸨X⸩)) ^ (n ^ 2 + n) = pp ^ (n ^ 2 + n) := by
      rw [show n ^ 2 + n = n * (n + 1) by ring]; exact Even.neg_pow (Nat.even_mul_succ_self n) _
    have hc := ve_c3_ne (K := K) n
    rw [ve_Ft, neg_neg, neg_sq, ve_c1_succ, hev, one_pow]
    field_simp
  · have hc := ve_c3_ne (K := K) n
    rw [ve_Ft, ve_c1_succ]; field_simp; ring

/-- Lemma P94, all of (i)–(iv), with the convergence of every series in them.

Scope: formal, in `K⸨X⸩` with `p = X = Q^{1/2}`, `ε = ±1`; `ω(Q^{3/4−t/2}; Q)` written out as
its series in `p`. [formalises: v113 Lemma P94] -/
theorem lemmaP94 :
    (HasSum (fun r : ℕ ↦ ve_A (K := K) (r + 1)) (ve_G 1) ∧
      HasSum (fun r : ℕ ↦ (-1) ^ (r + 1) * ve_A (K := K) (r + 1)) (-ve_G (-1)) ∧
      (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
        HasSum (fun s : ℕ ↦ V115.ve_w s * ve_F (ε * ((pp : K⸨X⸩) ^ s)⁻¹)) (ve_G ε)) ∧
      (!![1, -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ) * !![2, 2; 2, 4] = 1 ∧
      ∀ r s : ℚ, (r ^ 2 + r - r * s + s * (s + 1) / 2) / 2 =
        1 / 2 * (dotProduct ![r, s] ((!![1, -1 / 2; -1 / 2, 1 / 2] :
          Matrix (Fin 2) (Fin 2) ℚ).mulVec ![r, s])) + (r / 2 + s / 4)) ∧
    (∀ y : K⸨X⸩, HasSum (ve_Ft y) (ve_F y) ∧
      ve_F y = (1 - pp) + pp * (1 + y * pp) * ve_F (y * pp ^ 2)) ∧
    (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
      Summable (ve_αt ε) ∧ Summable (ve_βt ε) ∧
      Summable (fun s ↦ V115.ve_w s * ve_c ε s) ∧
      ve_G ε = ve_α ε * ve_F ε + ve_β ε * ve_F (ε / pp) + ve_γ ε) ∧
    (Summable (fun n : ℕ ↦ (-(pp : K⸨X⸩)) ^ (n ^ 2 + n) /
        ((-(-pp); (-(pp : K⸨X⸩)) ^ 2)_(n + 1))) ∧
      Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) ^ 2) / ((pp; pp ^ 2)_(n + 1))) ∧
      ve_F (1 : K⸨X⸩) = (1 - pp) * ve_ν (-pp) ∧
      ve_F ((pp : K⸨X⸩)⁻¹) = (1 - pp) * (1 + 2 * ve_ψ pp) ∧
      ve_F (-(pp : K⸨X⸩)⁻¹) = 1 - pp) :=
  ⟨lemmaP94_i, lemmaP94_ii, fun _ hε ↦ lemmaP94_iii hε,
    ⟨ve_summable_νψ.1, ve_summable_νψ.2, lemmaP94_iv⟩⟩

end MockTheta.V113
