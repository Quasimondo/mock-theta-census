module

public import MockTheta.LemmaP237e
import Mathlib.Tactic

/-!
# v209: Lemma P237 (c), the `K₀`-series

For `U`, `V` as the `K₀`-series of Zwegers' `Φ` (`Uk`, `Vk` of `MockTheta.LemmaP237e`): the weights
`ρ_A`, `ρ_A^⊥` as conditions on `X = 4p·r₁`, `Y = 4p′·r₂`; `Q ≠ 0` on every class not in `ℤ²`
(`√(pp′) ∉ ℚ`); the cases of weight `½` that cannot occur; absolute convergence, the number of
terms of a frequency `m` (`O(√|m|)`), and exponential decay as `v → ∞`. The estimates use
`K₀(t) ≤ ½·√(2π/t)·e^{−t}` (from `cosh y ≥ 1 + y²/2`) and `|Q(r)| ≥ |r|²/8` on the support of
`w = ρ_A + ρ_A^⊥`. With this file all of Lemma P237 is formalised (`lemmaP237`).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section
namespace MockTheta.V209
open MockTheta.ZwegersS

variable {k : ℕ}

/-! ### Lemma P237 (c): the weights in `X`, `Y` -/

/-- `X = 4p·r₁`. -/
def Xr (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * N1 k * r.1
/-- `Y = 4p′·r₂`. -/
def Yr (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * N2 k * r.2

/-- `[a < b] + ½·[a = b]`. -/
def half3 (a b : ℝ) : ℝ := if a < b then 1 else if a = b then 1 / 2 else 0

/-- `w = [p′|X| > p|Y|] + ½·[p′|X| = p|Y|] + [|X| < |Y|] + ½·[|X| = |Y|]`. -/
def wXY (k : ℕ) (X Y : ℝ) : ℝ :=
  half3 ((2 * k + 2) * |Y|) ((2 * k + 1) * |X|) + half3 |X| |Y|

lemma half3_congr {a b c d : ℝ} (h1 : a < b ↔ c < d) (h2 : a = b ↔ c = d) :
    half3 a b = half3 c d := by
  simp only [half3, h1, h2]

lemma sgn_half (t : ℝ) : (1 - sgn t) / 2 = half3 t 0 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [sgn_negv h, half3, h]
  · simp [sgn_zero, half3]
  · simp [sgn_pos h, half3, not_lt.2 h.le, h.ne']

lemma half3_nonneg (a b : ℝ) : 0 ≤ half3 a b := by
  unfold half3; split_ifs <;> norm_num

lemma half3_le_one (a b : ℝ) : half3 a b ≤ 1 := by
  unfold half3; split_ifs <;> norm_num

lemma half3_ne_zero {a b : ℝ} (h : half3 a b ≠ 0) : a ≤ b := by
  unfold half3 at h; split_ifs at h with h1 h2
  · exact h1.le
  · exact h2.le
  · exact absurd rfl h

lemma half3_cmul {c : ℝ} (hc : 0 < c) (t : ℝ) : half3 (c * t) 0 = half3 t 0 :=
  half3_congr (by constructor <;> intro h <;> nlinarith) (by
    constructor <;> intro h
    · exact (mul_eq_zero.1 h).resolve_left hc.ne'
    · rw [h, mul_zero])

lemma absY (r : ℝ × ℝ) : (2 * k + 2) * |Yr k r| = 4 * (2 * k + 1) * (2 * k + 2) * |r.2| := by
  rw [Yr, abs_mul, abs_of_pos (by have := N2_pos k; positivity), N2_eq]; ring

lemma absX (r : ℝ × ℝ) : (2 * k + 1) * |Xr k r| = 4 * (2 * k + 1) * (2 * k + 2) * |r.1| := by
  rw [Xr, abs_mul, abs_of_pos (by have := N1_pos k; positivity), N1_eq]; ring

/-- `ρ_A(r) = 1, ½, 0` for `p′|X| >, =, < p|Y|`. -/
lemma rhoA_eq (r : ℝ × ℝ) : rhoA k r = half3 ((2 * k + 2) * |Yr k r|) ((2 * k + 1) * |Xr k r|) := by
  have hab : 0 < 2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) := by
    have := sqp_pos k; have := sqp'_pos k; positivity
  have e3 : BB k r (hypc k (Th k)) * BB k r (hypc k (-Th k)) =
      ((2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ)) * (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ))) *
        (r.2 ^ 2 - r.1 ^ 2) := by
    rw [BB_hypc, BB_hypc, gg_Th, gg_mTh]; ring
  have hc : 0 < 4 * (2 * (k : ℝ) + 1) * (2 * k + 2) := by positivity
  rw [rhoA, e3, sgn_half, half3_cmul (by positivity), absY, absX]
  refine half3_congr ?_ ?_
  · rw [sub_neg, sq_lt_sq]; constructor <;> intro h <;> nlinarith
  · rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]
    constructor <;> intro h
    · rw [h]
    · exact mul_left_cancel₀ hc.ne' h

/-- `ρ_A^⊥(r) = 1, ½, 0` for `|X| <, =, > |Y|`. -/
lemma rhoP_eq (r : ℝ × ℝ) : rhoP k r = half3 |Xr k r| |Yr k r| := by
  have e4 : BB k r (1, -1) * BB k r (1, 1) = (1 / 4) * (Xr k r ^ 2 - Yr k r ^ 2) := by
    simp only [Bf, Xr, Yr]; ring
  rw [rhoP, e4, sgn_half, half3_cmul (by norm_num)]
  refine half3_congr ?_ ?_
  · rw [sub_neg, sq_lt_sq]
  · rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

lemma rho_eq_wXY (r : ℝ × ℝ) : rhoA k r + rhoP k r = wXY k (Xr k r) (Yr k r) := by
  rw [rhoA_eq, rhoP_eq, wXY]

/-! ### The classes `(X₀/(4p), Y₀/(4p′))` -/

lemma pt_od (X Y : ℤ) (n : ℤ × ℤ) :
    pt (od k X Y) n = od k (X + (8 * k + 8) * n.1) (Y + (8 * k + 4) * n.2) := by
  simp only [pt, od, N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma Xr_od (X Y : ℤ) : Xr k (od k X Y) = X := by
  simp only [Xr, od]; field_simp [(N1_pos k).ne']

lemma Yr_od (X Y : ℤ) : Yr k (od k X Y) = Y := by
  simp only [Yr, od]; field_simp [(N2_pos k).ne']

lemma ev_eq_od (α β : ℤ) : ev k α β = od k (2 * α) (2 * β) := by
  simp only [ev, od]; push_cast; ext <;> simp <;> field_simp

/-- `(2k + 1)X² ≠ (2k + 2)Y²` for `Y ≠ 0`: `(2k + 1)(2k + 2)` is not a square. -/
lemma no_zero_Q' (X Y : ℤ) (hY0 : (Y : ℝ) ≠ 0) :
    (2 * k + 1 : ℝ) * (X : ℝ) ^ 2 ≠ (2 * k + 2) * (Y : ℝ) ^ 2 := by
  intro h
  have hns : ¬ IsSquare ((2 * k + 1) * (2 * k + 2) : ℕ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r (2 * k + 1) with h1 | h1
    · have := Nat.mul_self_le_mul_self h1; nlinarith
    · have h1 : 2 * k + 2 ≤ r := h1
      have := Nat.mul_self_le_mul_self h1; nlinarith
  have hirr := irrational_sqrt_natCast_iff (n := (2 * k + 1) * (2 * k + 2)) |>.2 hns
  have hsq : √(((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * |(Y : ℝ)| = |(2 * k + 1) * (X : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    congr 1; push_cast; linear_combination (2 * (k : ℝ) + 1) * h.symm
  apply hirr.ne_rat (|(2 * k + 1) * (X : ℚ)| / |(Y : ℚ)|)
  push_cast at hsq ⊢
  rw [eq_div_iff (abs_pos.2 hY0).ne', hsq]

/-- `Q ≠ 0` at the rational points `(X/(4p), Y/(4p′)) ≠ 0`. -/
lemma QQ_od_ne (X Y : ℤ) (h : ¬ (X = 0 ∧ Y = 0)) : QQ k (od k X Y) ≠ 0 := by
  rw [QQ_od]
  intro h0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (2 * k + 1 : ℝ) * (X : ℝ) ^ 2 = (2 * k + 2) * (Y : ℝ) ^ 2 := by
    field_simp at h0; linarith
  by_cases hY : Y = 0
  · subst hY
    have : (X : ℝ) ^ 2 = 0 := by
      have hk1 : (0 : ℝ) < 2 * k + 1 := by positivity
      push_cast at e
      nlinarith [sq_nonneg (X : ℝ)]
    exact h ⟨by exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this, rfl⟩
  · exact no_zero_Q' X Y (by exact_mod_cast hY) e

/-- A class `(X₀/(4p), Y₀/(4p′))` not in `ℤ²`: the lattice points of its coset are not `0`. -/
lemma od_shift_ne (X Y : ℤ) (hx : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y)) (n : ℤ × ℤ) :
    ¬ (X + (8 * k + 8) * n.1 = 0 ∧ Y + (8 * k + 4) * n.2 = 0) := by
  rintro ⟨h1, h2⟩
  exact hx ⟨⟨-n.1, by linarith⟩, ⟨-n.2, by linarith⟩⟩

lemma QQ_ne_cls (X Y : ℤ) (hx : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y)) (n : ℤ × ℤ) :
    QQ k (pt (od k X Y) n) ≠ 0 := by
  rw [pt_od]; exact QQ_od_ne _ _ (od_shift_ne X Y hx n)

/-- For an odd class `p′|X| ≠ p|Y|`. -/
lemma odd_no_tie (X Y : ℤ) (hX : Odd X) (n : ℤ × ℤ) :
    (2 * k + 2) * |Yr k (pt (od k X Y) n)| ≠ (2 * k + 1) * |Xr k (pt (od k X Y) n)| := by
  rw [pt_od, Xr_od, Yr_od]
  have hX' : Odd (X + (8 * k + 8) * n.1) :=
    hX.add_even ⟨(4 * k + 4) * n.1, by ring⟩
  intro h
  rw [← Int.cast_abs, ← Int.cast_abs] at h
  have h' : (2 * k + 2) * |Y + (8 * k + 4) * n.2| = (2 * k + 1) * |X + (8 * k + 8) * n.1| := by
    exact_mod_cast h
  have ho : Odd ((2 * (k : ℤ) + 1) * |X + (8 * k + 8) * n.1|) :=
    (odd_2n1 k).mul (odd_abs.2 hX')
  have he : Even ((2 * (k : ℤ) + 2) * |Y + (8 * k + 4) * n.2|) :=
    ⟨(k + 1) * |Y + (8 * k + 4) * n.2|, by ring⟩
  rw [h'] at he
  exact (Int.not_even_iff_odd.2 ho) he

/-- For an even class with `β` odd and `0 ≤ α ≤ p − 1`: `p′|X| ≠ p|Y|`. -/
lemma even_no_tie (α β : ℤ) (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1) (n : ℤ × ℤ) :
    (2 * k + 2) * |Yr k (pt (ev k α β) n)| ≠ (2 * k + 1) * |Xr k (pt (ev k α β) n)| := by
  rw [ev_eq_od, pt_od, Xr_od, Yr_od]
  set a := α + (4 * k + 4) * n.1
  set b := β + (4 * k + 2) * n.2
  have hb : Odd b := hβ.add_even ⟨(2 * k + 1) * n.2, by ring⟩
  intro h
  rw [← Int.cast_abs, ← Int.cast_abs] at h
  have h2 : (2 * k + 2) * |2 * β + (8 * k + 4) * n.2| =
      (2 * k + 1) * |2 * α + (8 * k + 8) * n.1| := by
    exact_mod_cast h
  have e1 : 2 * β + (8 * k + 4) * n.2 = 2 * b := by simp only [b]; ring
  have e2 : 2 * α + (8 * k + 8) * n.1 = 2 * a := by simp only [a]; ring
  rw [e1, e2, abs_mul, abs_mul, abs_two] at h2
  have h' : (2 * k + 1) * |a| = (2 * k + 2) * |b| := by linarith
  have hcop : IsCoprime (2 * (k : ℤ) + 2) (2 * k + 1) := ⟨1, -1, by ring⟩
  have hd : (2 * (k : ℤ) + 2) ∣ |a| :=
    hcop.dvd_of_dvd_mul_left ⟨|b|, by linarith⟩
  have hda : (2 * (k : ℤ) + 2) ∣ α := by
    have := (dvd_abs _ _).1 hd
    have e : α = a - (2 * k + 2) * (2 * n.1) := by simp only [a]; ring
    rw [e]; exact this.sub (dvd_mul_right _ _)
  obtain ⟨c, hc⟩ := hda
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have ha : a = (2 * k + 2) * (2 * n.1) := by simp only [a]; rw [hc, hc0]; ring
  rw [ha, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * k + 2)] at h'
  rw [abs_mul, abs_two] at h'
  have hb' : |b| = 2 * ((2 * k + 1) * |n.1|) := by
    have := mul_left_cancel₀ (by positivity : (2 * (k : ℤ) + 2) ≠ 0)
      (show (2 * k + 2) * |b| = (2 * k + 2) * (2 * ((2 * k + 1) * |n.1|)) by linarith)
    exact this
  exact (Int.not_even_iff_odd.2 (odd_abs.2 hb)) ⟨(2 * k + 1) * |n.1|, by rw [hb']; ring⟩

/-- For an even class, `|X| = |Y|` only if `α ≡ β (mod 2)`. -/
lemma even_tie_parity (α β : ℤ) (n : ℤ × ℤ)
    (h : |Xr k (pt (ev k α β) n)| = |Yr k (pt (ev k α β) n)|) : Even (α - β) := by
  rw [ev_eq_od, pt_od, Xr_od, Yr_od] at h
  rw [← Int.cast_abs, ← Int.cast_abs] at h
  have h' : |2 * α + (8 * k + 8) * n.1| = |2 * β + (8 * k + 4) * n.2| := by exact_mod_cast h
  rcases abs_eq_abs.1 h' with e | e
  · exact ⟨(2 * k + 1) * n.2 - (2 * k + 2) * n.1, by linarith⟩
  · exact ⟨-β - (2 * k + 1) * n.2 - (2 * k + 2) * n.1, by linarith⟩

/-! ### Convergence, the number of terms of a frequency, decay -/

lemma absXr (r : ℝ × ℝ) : |Xr k r| = (8 * k + 8) * |r.1| := by
  rw [Xr, abs_mul, N1_eq, abs_of_pos (by positivity)]; ring

lemma absYr (r : ℝ × ℝ) : |Yr k r| = (8 * k + 4) * |r.2| := by
  rw [Yr, abs_mul, N2_eq, abs_of_pos (by positivity)]; ring

lemma cosh_ge (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h := Real.cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring, Real.cosh_sq] at h
  have := sq_le_sinh_sq (y / 2)
  nlinarith

lemma K0_nonneg (t : ℝ) : 0 ≤ K0 t :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le

/-- `K₀(t) ≤ ½·√(2π/t)·e^{−t}`. -/
lemma K0_le {t : ℝ} (ht : 0 < t) : K0 t ≤ √(π / (t / 2)) / 2 * Real.exp (-t) := by
  have hg : Integrable (fun y : ℝ ↦ Real.exp (-t) * Real.exp (-(t / 2) * y ^ 2))
      (volume.restrict (Ioi 0)) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).integrableOn
  calc K0 t ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t / 2) * y ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hg
          (ae_of_all _ fun y ↦ ?_)
        simp only; rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [cosh_ge y]
    _ = √(π / (t / 2)) / 2 * Real.exp (-t) := by
        rw [integral_const_mul, integral_gaussian_Ioi]; ring

/-- On the support of `w`: `|Q(r)| ≥ |r|²/8`. -/
lemma QQ_ge_of_w (r : ℝ × ℝ) (hw : rhoA k r + rhoP k r ≠ 0) :
    (r.1 ^ 2 + r.2 ^ 2) / 8 ≤ |QQ k r| := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hQ : QQ k r = (2 * k + 2) * r.1 ^ 2 - (2 * k + 1) * r.2 ^ 2 := by
    simp only [Qf, N1_eq, N2_eq]; ring
  rw [rhoA_eq, rhoP_eq] at hw
  by_cases hA : half3 ((2 * k + 2) * |Yr k r|) ((2 * k + 1) * |Xr k r|) = 0
  · rw [hA, zero_add] at hw
    have h := half3_ne_zero hw
    rw [absXr, absYr] at h
    have ha : |r.1| ≤ |r.2| := by nlinarith [abs_nonneg r.1, abs_nonneg r.2]
    have h2 : ((8 * k + 8) * |r.1|) ^ 2 ≤ ((8 * k + 4) * |r.2|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at h2
    have h3 : r.1 ^ 2 ≤ r.2 ^ 2 := sq_le_sq.2 ha
    rw [hQ, abs_of_nonpos (by nlinarith)]
    nlinarith
  · have h := half3_ne_zero hA
    rw [absX, absY] at h
    have ha : |r.2| ≤ |r.1| := le_of_mul_le_mul_left h (by positivity)
    have h3 : r.2 ^ 2 ≤ r.1 ^ 2 := sq_le_sq.2 ha
    rw [hQ, abs_of_nonneg (by nlinarith)]
    nlinarith

lemma w_nonneg (r : ℝ × ℝ) : 0 ≤ rhoA k r + rhoP k r := by
  rw [rhoA_eq, rhoP_eq]; exact add_nonneg (half3_nonneg _ _) (half3_nonneg _ _)

lemma w_le_two (r : ℝ × ℝ) : rhoA k r + rhoP k r ≤ 2 := by
  rw [rhoA_eq, rhoP_eq]; linarith [half3_le_one ((2 * k + 2) * |Yr k r|) ((2 * k + 1) * |Xr k r|),
    half3_le_one |Xr k r| |Yr k r|]

/-- One term of the `K₀`-series, without `√v`: `w(r)·K₀(2π|Q(r)|v) ≤ C·e^{−(πv/4)|r|²}`. -/
lemma term_le {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (r : ℝ × ℝ) (hr : ε ≤ r.1 ^ 2 + r.2 ^ 2) :
    (rhoA k r + rhoP k r) * K0 (2 * π * |QQ k r| * v) ≤
      √(8 / (ε * v)) * Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
  by_cases hw : rhoA k r + rhoP k r = 0
  · rw [hw, zero_mul]; positivity
  have hQ := QQ_ge_of_w r hw
  have hQ0 : 0 < |QQ k r| := lt_of_lt_of_le (by linarith) hQ
  have ht : 0 < 2 * π * |QQ k r| * v := by positivity
  have hK := K0_le ht
  have h1 : √(π / (2 * π * |QQ k r| * v / 2)) ≤ √(8 / (ε * v)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [show 2 * π * |QQ k r| * v / 2 = π * (|QQ k r| * v) by ring, ← div_div,
      div_self Real.pi_ne_zero]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : Real.exp (-(2 * π * |QQ k r| * v)) ≤ Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π * v)
    nlinarith
  calc (rhoA k r + rhoP k r) * K0 (2 * π * |QQ k r| * v)
      ≤ 2 * (√(π / (2 * π * |QQ k r| * v / 2)) / 2 * Real.exp (-(2 * π * |QQ k r| * v))) :=
        mul_le_mul (w_le_two r) hK (K0_nonneg _) (by norm_num)
    _ ≤ √(8 / (ε * v)) * Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
        have := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
        linarith

/-- With `√v`, for `v ≥ 1`: `√v·w(r)·K₀(2π|Q(r)|v) ≤ e^{−2πμ(v−1)}·μ^{−1/2}·e^{−(π/4)|r|²}`,
`μ = ε/8`. -/
lemma term_le_decay {ε v : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) (r : ℝ × ℝ)
    (hr : ε ≤ r.1 ^ 2 + r.2 ^ 2) :
    √v * ((rhoA k r + rhoP k r) * K0 (2 * π * |QQ k r| * v)) ≤
      Real.exp (-(2 * π * (ε / 8) * (v - 1))) *
        (1 / √(ε / 8) * Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2))) := by
  have hv0 : 0 < v := by linarith
  by_cases hw : rhoA k r + rhoP k r = 0
  · rw [hw, zero_mul, mul_zero]; positivity
  have hQ := QQ_ge_of_w r hw
  have hμ : ε / 8 ≤ |QQ k r| := le_trans (by linarith) hQ
  have hQ0 : 0 < |QQ k r| := lt_of_lt_of_le (by positivity) hμ
  have ht : 0 < 2 * π * |QQ k r| * v := by positivity
  have hK := K0_le ht
  have hs : √v * √(π / (2 * π * |QQ k r| * v / 2)) = 1 / √|QQ k r| := by
    rw [← Real.sqrt_mul hv0.le, show v * (π / (2 * π * |QQ k r| * v / 2)) = 1 / |QQ k r| by
      field_simp, Real.sqrt_div' _ hQ0.le, Real.sqrt_one]
  have h1 : 1 / √|QQ k r| ≤ 1 / √(ε / 8) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hμ)
  have h2 : Real.exp (-(2 * π * |QQ k r| * v)) ≤
      Real.exp (-(2 * π * (ε / 8) * (v - 1))) * Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 := mul_le_mul_of_nonneg_left hμ (by nlinarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * π * (v - 1))
    have e2 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π)
    nlinarith
  calc √v * ((rhoA k r + rhoP k r) * K0 (2 * π * |QQ k r| * v))
      ≤ √v * (2 * (√(π / (2 * π * |QQ k r| * v / 2)) / 2 * Real.exp (-(2 * π * |QQ k r| * v)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (w_le_two r) hK (K0_nonneg _) (by norm_num))
          (Real.sqrt_nonneg _)
    _ = 1 / √|QQ k r| * Real.exp (-(2 * π * |QQ k r| * v)) := by rw [← hs]; ring
    _ ≤ 1 / √(ε / 8) * (Real.exp (-(2 * π * (ε / 8) * (v - 1))) *
          Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- A class `(X₀/(4p), Y₀/(4p′))` not in `ℤ²` stays away from `0`. -/
lemma cls_eps (X Y : ℤ) (hx : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y)) (n : ℤ × ℤ) :
    1 / (8 * k + 8 : ℝ) ^ 2 ≤ (pt (od k X Y) n).1 ^ 2 + (pt (od k X Y) n).2 ^ 2 := by
  rw [pt_od]
  set a := X + (8 * k + 8) * n.1
  set b := Y + (8 * k + 4) * n.2
  have hab := od_shift_ne X Y hx n
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : 1 ≤ a ^ 2 + b ^ 2 := by
      by_contra h
      have : a ^ 2 + b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    exact_mod_cast this
  simp only [od, N1_eq, N2_eq]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
  have e1 : (2 * (4 * k + 4) : ℝ) = 8 * k + 8 := by ring
  have e2 : (2 * (4 * k + 2) : ℝ) = 8 * k + 4 := by ring
  rw [e1, e2]
  have hb : (b : ℝ) ^ 2 / (8 * k + 4) ^ 2 * (8 * k + 8) ^ 2 ≥ (b : ℝ) ^ 2 := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (sq_nonneg _)
  have ha : (a : ℝ) ^ 2 / (8 * k + 8) ^ 2 * (8 * k + 8) ^ 2 = (a : ℝ) ^ 2 := by
    field_simp
  nlinarith

/-- A term of `U_x`. -/
def uTerm (k : ℕ) (x : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
    (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) * cexp (2 * π * I * QQ k (pt x n) * τ.re)

/-- A term of `V_x`. -/
def vTerm (k : ℕ) (x : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) *
    (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) * cexp (2 * π * I * QQ k (pt x n) * τ.re)

lemma Uk_eq_tsum (x : ℝ × ℝ) (τ : ℂ) : Uk k x τ = (√τ.im : ℂ) * ∑' n, uTerm k x τ n := rfl
lemma Vk_eq_tsum (x : ℝ × ℝ) (τ : ℂ) : Vk k x τ = (√τ.im : ℂ) * ∑' n, vTerm k x τ n := rfl

lemma norm_cexp_freq (Q u : ℝ) : ‖cexp (2 * π * I * Q * u)‖ = 1 := by
  rw [show (2 * π * I * Q * u : ℂ) = ((2 * π * Q * u : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_uTerm (x : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ‖uTerm k x τ n‖ =
    (rhoA k (pt x n) + rhoP k (pt x n)) * K0 (2 * π * |QQ k (pt x n)| * τ.im) := by
  rw [uTerm, norm_mul, norm_mul, norm_mul, norm_cexp_freq, norm_zpow, norm_neg, norm_one,
    one_zpow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (w_nonneg _), abs_of_nonneg (K0_nonneg _)]; ring

lemma norm_vTerm (x : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ‖vTerm k x τ n‖ =
    (rhoA k (pt x n) + rhoP k (pt x n)) * K0 (2 * π * |QQ k (pt x n)| * τ.im) := by
  rw [vTerm, norm_mul, norm_mul, norm_cexp_freq, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (w_nonneg _), abs_of_nonneg (K0_nonneg _)]; ring

lemma pt_sq (x : ℝ × ℝ) (n : ℤ × ℤ) : (pt x n).1 ^ 2 + (pt x n).2 ^ 2 =
    (1 * (n.1 : ℝ) + x.1) ^ 2 + (1 * (n.2 : ℝ) + x.2) ^ 2 := by
  simp only [pt, Prod.fst_add, Prod.snd_add]; ring

/-- Absolute convergence on a coset that stays away from `0`. -/
lemma summable_w {x : ℝ × ℝ} {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v)
    (hx : ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2) :
    Summable fun n : ℤ × ℤ ↦
      (rhoA k (pt x n) + rhoP k (pt x n)) * K0 (2 * π * |QQ k (pt x n)| * v) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (w_nonneg _) (K0_nonneg _))
    (fun n ↦ ?_) ((summable_gauss2 (δ := v / 4) (by positivity) one_ne_zero one_ne_zero
      x.1 x.2).mul_left (√(8 / (ε * v))))
  have := term_le (k := k) hε hv (pt x n) (hx n)
  rwa [pt_sq] at this

/-- The terms of frequency `m` in the support of `w`: finitely many, at most `4√(8|m|) + 2`. -/
def freqSet (k : ℕ) (x : ℝ × ℝ) (m : ℝ) : Set (ℤ × ℤ) :=
  {n | rhoA k (pt x n) + rhoP k (pt x n) ≠ 0 ∧ QQ k (pt x n) = m}

lemma freqSet_card (x : ℝ × ℝ) (m : ℝ) :
    (freqSet k x m).Finite ∧ ((freqSet k x m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2 := by
  set R := √(8 * |m|)
  set a : ℤ := ⌈-R - x.1⌉
  set b : ℤ := ⌊R - x.1⌋
  let T : Finset (ℤ × Bool) := Finset.Icc a b ×ˢ Finset.univ
  let f : ℤ × ℤ → ℤ × Bool := fun n ↦ (n.1, decide (0 ≤ (pt x n).2))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmaps : ∀ n ∈ freqSet k x m, f n ∈ (T : Set (ℤ × Bool)) := by
    rintro n ⟨hw, hm⟩
    have hQ := QQ_ge_of_w _ hw
    rw [hm] at hQ
    have h1 : |(pt x n).1| ≤ R := Real.abs_le_sqrt (by nlinarith [sq_nonneg (pt x n).2])
    have h1' := abs_le.1 h1
    simp only [pt, Prod.fst_add] at h1'
    simp only [T, f, Finset.coe_product, Finset.coe_Icc, Finset.coe_univ, Set.mem_prod,
      Set.mem_Icc, Set.mem_univ, and_true]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hinj : InjOn f (freqSet k x m) := by
    rintro n ⟨_, hm⟩ n' ⟨_, hm'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨h1, h2⟩ := he
    have hQ : ∀ n : ℤ × ℤ, QQ k (pt x n) =
        (2 * k + 2) * (pt x n).1 ^ 2 - (2 * k + 1) * (pt x n).2 ^ 2 := fun n ↦ by
      simp only [Qf, N1_eq, N2_eq]; ring
    have e1 : (pt x n).1 = (pt x n').1 := by simp only [pt, Prod.fst_add, h1]
    have e2 : (pt x n).2 ^ 2 = (pt x n').2 ^ 2 := by
      have := hm.trans hm'.symm
      rw [hQ, hQ, e1] at this
      have h0 : (0 : ℝ) < 2 * k + 1 := by positivity
      nlinarith
    have e3 : (pt x n).2 = (pt x n').2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
      · exact h
      · by_cases hp : 0 ≤ (pt x n).2
        · have := h2.1 hp; linarith
        · have : ¬ 0 ≤ (pt x n').2 := fun h' ↦ hp (h2.2 h'); linarith
    simp only [pt, Prod.snd_add] at e3
    exact Prod.ext h1 (by exact_mod_cast add_left_cancel e3)
  have hfin : (T : Set (ℤ × Bool)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin, ?_⟩
  have hc := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Finset.card_univ,
    Fintype.card_bool] at hc
  have hab : ((b + 1 - a : ℤ) : ℝ) ≤ 2 * R + 1 := by
    push_cast
    have := Int.floor_le (R - x.1); have := Int.le_ceil (-R - x.1); linarith
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ht : (((b + 1 - a).toNat : ℕ) : ℝ) ≤ 2 * R + 1 := by
    rcases le_or_gt 0 (b + 1 - a) with h | h
    · rw [show (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h]; exact hab
    · rw [Int.toNat_of_nonpos h.le]; push_cast; linarith
  calc ((freqSet k x m).ncard : ℝ) ≤ (((b + 1 - a).toNat * 2 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 4 * R + 2 := by push_cast; linarith

/-- The coefficient of `e(mu)` is a sum over `freqSet` of numbers `w(r)·(±1)` with `|w| ≤ 2`. -/
lemma coeff_le (x : ℝ × ℝ) (m : ℝ) (F : Finset (ℤ × ℤ)) (hF : (F : Set (ℤ × ℤ)) ⊆ freqSet k x m)
    (s : ℤ × ℤ → ℝ) (hs : ∀ n, |s n| ≤ 1) :
    |∑ n ∈ F, (rhoA k (pt x n) + rhoP k (pt x n)) * s n| ≤ 8 * √(8 * |m|) + 4 := by
  have h := freqSet_card (k := k) x m
  have hc : (F.card : ℝ) ≤ (freqSet k x m).ncard := by
    rw [← Set.ncard_coe_finset]; exact_mod_cast Set.ncard_le_ncard hF h.1
  calc |∑ n ∈ F, (rhoA k (pt x n) + rhoP k (pt x n)) * s n|
      ≤ ∑ n ∈ F, |(rhoA k (pt x n) + rhoP k (pt x n)) * s n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ F, (2 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [abs_mul, abs_of_nonneg (w_nonneg _)]
        nlinarith [w_le_two (k := k) (pt x n), w_nonneg (k := k) (pt x n), hs n, abs_nonneg (s n)]
    _ = 2 * F.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 8 * √(8 * |m|) + 4 := by linarith [h.2]

/-- Exponential decay: `|U_x(τ)|, |V_x(τ)| ≤ C·e^{−δv}` for `v ≥ 1`. -/
lemma decay_UV {x : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ τ : ℂ, 1 ≤ τ.im →
      ‖Uk k x τ‖ ≤ C * Real.exp (-δ * τ.im) ∧ ‖Vk k x τ‖ ≤ C * Real.exp (-δ * τ.im) := by
  set μ := ε / 8
  set G : ℤ × ℤ → ℝ := fun n ↦ 1 / √μ * Real.exp (-π * (1 / 4) * ((pt x n).1 ^ 2 + (pt x n).2 ^ 2))
  have hG : Summable G := by
    have := (summable_gauss2 (δ := 1 / 4) (by norm_num) one_ne_zero one_ne_zero x.1 x.2).mul_left
      (1 / √μ)
    refine this.congr fun n ↦ ?_
    simp only [G, pt_sq]
  refine ⟨Real.exp (2 * π * μ) * ∑' n, G n, 2 * π * μ, by positivity, fun τ hτ ↦ ?_⟩
  have hv0 : 0 < τ.im := by linarith
  have key : ∀ (t : ℤ × ℤ → ℂ), (∀ n, ‖t n‖ =
      (rhoA k (pt x n) + rhoP k (pt x n)) * K0 (2 * π * |QQ k (pt x n)| * τ.im)) →
      ‖(√τ.im : ℂ) * ∑' n, t n‖ ≤ Real.exp (2 * π * μ) * (∑' n, G n) *
        Real.exp (-(2 * π * μ) * τ.im) := by
    intro t ht
    have hs : Summable fun n ↦ ‖t n‖ := by
      simp only [ht]; exact summable_w hε hv0 hx
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √τ.im * ‖∑' n, t n‖ ≤ √τ.im * ∑' n, ‖t n‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (Real.sqrt_nonneg _)
      _ = ∑' n, √τ.im * ‖t n‖ := (tsum_mul_left).symm
      _ ≤ ∑' n, Real.exp (-(2 * π * μ * (τ.im - 1))) * G n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) (hs.mul_left _) (hG.mul_left _)
          rw [ht]; exact term_le_decay hε hτ _ (hx n)
      _ = _ := by
          rw [tsum_mul_left, show -(2 * π * μ * (τ.im - 1)) = 2 * π * μ + -(2 * π * μ) * τ.im by
            ring, Real.exp_add]; ring
  exact ⟨key _ (norm_uTerm x τ), key _ (norm_vTerm x τ)⟩

/-- **Lemma P237 (c)**: the weights, `Q ≠ 0`, the series, the cases that do not occur, and
convergence, the size of the coefficients and decay.

Scope: for every `k`. A class is `(X₀/(4p), Y₀/(4p′))` with integers `X₀`, `Y₀` (`od k X₀ Y₀`;
the even class `a = (α/(2p), β/(2p′))` is `ev k α β = od k (2α) (2β)`), not in `ℤ²`
(`¬ (8k + 8 ∣ X₀ ∧ 8k + 4 ∣ Y₀)`); `X = 4p·r₁`, `Y = 4p′·r₂` (`Xr`, `Yr`), `[a < b] + ½[a = b]`
is `half3 a b`. `ρ_A` is taken with `c₁ = c(T)`, `c₂ = c(−T)` on the hyperbola of `hypPath`,
`ρ_A^⊥` with `(1, −1)`, `(1, 1)`; `U`, `V` are `Uk`, `Vk`, `K₀` by its integral. The odd-class
statement needs only `X₀` odd. Convergence is absolute (the norms of the terms are summable);
`|U_x(τ)|, |V_x(τ)| ≤ C·e^{−δv}` for `v ≥ 1`. For the coefficients: for each `m` the lattice points
of the support of `w` with `Q(r) = m` are finite in number, at most `4√(8|m|) + 2` (for every
`x ∈ ℝ²`), and a sum of `w(r)·(±1)` over them is at most `8√(8|m|) + 4` (`coeff_le`); the
regrouping of the series by frequencies is not stated.

[formalises: v209 Lemma P237 (c)] -/
theorem lemmaP237_c :
    (∀ r : ℝ × ℝ, rhoA k r = half3 ((2 * k + 2) * |Yr k r|) ((2 * k + 1) * |Xr k r|) ∧
      rhoP k r = half3 |Xr k r| |Yr k r|) ∧
    (∀ X Y : ℤ, ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y) → ∀ n : ℤ × ℤ,
      QQ k (pt (od k X Y) n) ≠ 0) ∧
    (∀ (x : ℝ × ℝ) (τ : ℂ),
      Uk k x τ = (√τ.im : ℂ) * ∑' n : ℤ × ℤ, (wXY k (Xr k (pt x n)) (Yr k (pt x n)) : ℂ) *
        (-1 : ℂ) ^ (n.1 + n.2) * (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) *
          cexp (2 * π * I * QQ k (pt x n) * τ.re) ∧
      Vk k x τ = (√τ.im : ℂ) * ∑' n : ℤ × ℤ, (wXY k (Xr k (pt x n)) (Yr k (pt x n)) : ℂ) *
        (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) * cexp (2 * π * I * QQ k (pt x n) * τ.re)) ∧
    (∀ X Y : ℤ, Odd X → ∀ n : ℤ × ℤ,
      (2 * k + 2) * |Yr k (pt (od k X Y) n)| ≠ (2 * k + 1) * |Xr k (pt (od k X Y) n)|) ∧
    (∀ α β : ℤ, Odd β → 0 ≤ α → α ≤ 2 * k + 1 → ∀ n : ℤ × ℤ,
      (2 * k + 2) * |Yr k (pt (ev k α β) n)| ≠ (2 * k + 1) * |Xr k (pt (ev k α β) n)|) ∧
    (∀ (α β : ℤ) (n : ℤ × ℤ),
      |Xr k (pt (ev k α β) n)| = |Yr k (pt (ev k α β) n)| → Even (α - β)) ∧
    (∀ X Y : ℤ, ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y) → ∀ τ : ℂ, 0 < τ.im →
      Summable (fun n ↦ ‖uTerm k (od k X Y) τ n‖) ∧ Summable (fun n ↦ ‖vTerm k (od k X Y) τ n‖)) ∧
    (∀ (x : ℝ × ℝ) (m : ℝ),
      (freqSet k x m).Finite ∧ ((freqSet k x m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2) ∧
    (∀ X Y : ℤ, ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y) →
      ∃ C δ : ℝ, 0 < δ ∧ ∀ τ : ℂ, 1 ≤ τ.im →
        ‖Uk k (od k X Y) τ‖ ≤ C * Real.exp (-δ * τ.im) ∧
          ‖Vk k (od k X Y) τ‖ ≤ C * Real.exp (-δ * τ.im)) := by
  have hε : (0 : ℝ) < 1 / (8 * k + 8) ^ 2 := by positivity
  refine ⟨fun r ↦ ⟨rhoA_eq r, rhoP_eq r⟩, QQ_ne_cls, fun x τ ↦ ⟨?_, ?_⟩, odd_no_tie,
    fun α β hβ h0 h1 n ↦ even_no_tie α β hβ h0 h1 n, even_tie_parity,
    fun X Y hx τ hτ ↦ ⟨?_, ?_⟩, freqSet_card, fun X Y hx ↦ decay_UV hε (cls_eps X Y hx)⟩
  · simp only [Uk, rho_eq_wXY]
  · simp only [Vk, rho_eq_wXY]
  · simp only [norm_uTerm]; exact summable_w hε hτ (cls_eps X Y hx)
  · simp only [norm_vTerm]; exact summable_w hε hτ (cls_eps X Y hx)

/-- **Lemma P237**, (a)–(e).

Scope: as in its parts, for every `k`, with `Φ̂` along the hyperbola `hypPath k` (parts (a), (b),
(d) hold along any symmetric path, `lemmaP237_a`, `lemmaP237_b`, `lemmaP237_d`); the statements are
those of `lemmaP237_a`, `lemmaP237_b`, `lemmaP237_c`, `lemmaP237_d`, `lemmaP237_e_full`.

[formalises: v209 Lemma P237] -/
theorem lemmaP237 :
    type_of% (lemmaP237_a (hypPath k)) ∧ type_of% (lemmaP237_b (hypPath k)) ∧
      type_of% (lemmaP237_c (k := k)) ∧ type_of% (lemmaP237_d (hypPath k)) ∧
        type_of% (lemmaP237_e_full (k := k)) :=
  ⟨lemmaP237_a _, lemmaP237_b _, lemmaP237_c, lemmaP237_d _, lemmaP237_e_full⟩

end MockTheta.V209

end

end
