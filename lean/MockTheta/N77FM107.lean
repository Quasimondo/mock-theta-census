module

public import MockTheta.N76CM107
public import QSeries.Ball.Scaled
public import QSeries.Ball.Pi128
import Mathlib.Tactic

/-!
# v261 Observation M107 (a): the zero counts at scale `2¹²⁸`, for every `Q = e^{2πij/h}`

The check of `N76.n76_m107_chk` (Newton discs on certified balls) at the scale `2¹²⁸` of
`QSeries.Ball.Scaled` in place of `2⁶⁴`, and for `Q = e^{2πij/h}`, `gcd(j, h) = 1`, in place of
`e^{2πi/h}` only: `n77_f_q_chk`, sound by `n77_f_q_of_chk`. The general lemmas (Newton's
inclusion, counting with disjoint discs, the cleared polynomial) are those of `N76CM107`.
-/

@[expose] public section

open Polynomial Finset Complex QSeries.Ball QSeries.Ball.CBall
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

/-! ### Balls -/

/-- The ball of `2πi/h`. -/
def n77_f_q_x0 (h : ℕ) : CBall := divInt (mulI (add piB128 piB128)) h

/-- The product at scale `2¹²⁸`. -/
def n77_f_q_mul (x y : CBall) : CBall := mulS0 S128 x y

/-- Powers of a ball. -/
def n77_f_q_pw (Qb : CBall) : ℕ → CBall
  | 0 => oneS S128
  | k + 1 => n77_f_q_mul (n77_f_q_pw Qb k) Qb

/-- `∏_{i < k} (1 − Q^{d − i})` as a ball. -/
def n77_f_q_tp (Qb : CBall) (d : ℕ) : ℕ → CBall
  | 0 => oneS S128
  | k + 1 => n77_f_q_mul (n77_f_q_tp Qb d k) (add (oneS S128) (neg (n77_f_q_pw Qb (d - k))))

/-- The balls of the coefficients `β_m`. -/
def n77_f_q_bl (h : ℕ) (Qb : CBall) : List CBall :=
  (List.range ((h - 1) / 2 + 1)).map fun m ↦
    n77_f_q_mul (n77_f_q_pw Qb (m ^ 2 % h)) (n77_f_q_tp Qb ((h - 1) / 2) ((h - 1) / 2 - m))

/-- Horner's scheme for the value and the derivative. -/
def n77_f_q_hb (x : CBall) : List CBall → CBall × CBall
  | [] => (zero, zero)
  | b :: l => (add b (n77_f_q_mul (n77_f_q_hb x l).1 x),
      add (n77_f_q_hb x l).1 (n77_f_q_mul (n77_f_q_hb x l).2 x))

/-- Upper bound `U/S128` for the norm on a ball. -/
def n77_f_q_U (y : CBall) : ℤ := nab y.re + nab y.im + y.rad

/-- Lower bound `L/S128` for the norm on a ball. -/
def n77_f_q_L (y : CBall) : ℤ := max (nab y.re) (nab y.im) - y.rad

/-- The disc at the centre `p/S128`: `(re, im, R)`, radius `R/S128 = d U/L` rounded up. -/
def n77_f_q_disc (bl : List CBall) (d : ℕ) (p : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1, p.2, (d * n77_f_q_U (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).1 * S128) /
    n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2 + 1)

/-- Newton's condition at the centre `p/S128`. -/
def n77_f_q_ok1 (bl : List CBall) (d : ℕ) (p : ℤ × ℤ) : Bool :=
  decide (0 < n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2 ∧
    0 ≤ (n77_f_q_disc bl d p).2.2 ∧
    d * n77_f_q_U (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).1 * S128 ≤
      (n77_f_q_disc bl d p).2.2 * n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2)

/-- The disc lies in `|x| < 1`. -/
def n77_f_q_ins (a : ℤ × ℤ × ℤ) : Bool :=
  decide (a.2.2 < S128 ∧ a.1 ^ 2 + a.2.1 ^ 2 < (S128 - a.2.2) ^ 2)

/-- The disc lies in `|x| > 1`. -/
def n77_f_q_out (a : ℤ × ℤ × ℤ) : Bool := decide ((S128 + a.2.2) ^ 2 < a.1 ^ 2 + a.2.1 ^ 2)

/-- Two discs are disjoint. -/
def n77_f_q_sep (a b : ℤ × ℤ × ℤ) : Bool :=
  decide ((a.2.2 + b.2.2) ^ 2 < (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2)

/-- The discs for the centres `cs`. -/
def n77_f_q_D (h : ℕ) (Qb : CBall) (cs : List (ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  cs.map (n77_f_q_disc (n77_f_q_bl h Qb) ((h - 1) / 2))

/-- The check for `h` with the ball `Qb` of `Q`. -/
def n77_f_q_chkB (h k : ℕ) (Qb : CBall) (cs : List (ℤ × ℤ)) : Bool :=
  (decide (cs.length = (h - 1) / 2)).and ((cs.all (n77_f_q_ok1 (n77_f_q_bl h Qb)
    ((h - 1) / 2))).and
      ((decide ((n77_f_q_D h Qb cs).Pairwise fun a b ↦ n77_f_q_sep a b = true)).and
      (((n77_f_q_D h Qb cs).all fun a ↦ (n77_f_q_ins a).or (n77_f_q_out a)).and
        (decide (((n77_f_q_D h Qb cs).filter n77_f_q_ins).length = k)))))

/-- The check for `h`, `j`: `k` zeros of `P_{h, e^{2πij/h}}` in `|x| < 1`, from the centres
`cs` (at scale `2¹²⁸`). -/
def n77_f_q_chk (h j k : ℕ) (cs : List (ℤ × ℤ)) : Bool :=
  Option.any (fun Qb ↦ n77_f_q_chkB h k (n77_f_q_pw Qb j) cs) (expB8S S128 130 (n77_f_q_x0 h))

/-! ### Soundness -/

lemma n77_f_q_mem_mul {z w : ℂ} {x y : CBall} (hz : MemS S128 z x) (hw : MemS S128 w y) :
    MemS S128 (z * w) (n77_f_q_mul x y) := mem_mulS0 S128_pos hz hw

lemma n77_f_q_mem_pw {Q : ℂ} {Qb : CBall} (hQ : MemS S128 Q Qb) :
    ∀ k, MemS S128 (Q ^ k) (n77_f_q_pw Qb k)
  | 0 => by simpa [n77_f_q_pw] using mem_oneS S128_pos
  | k + 1 => by rw [pow_succ]; exact n77_f_q_mem_mul (n77_f_q_mem_pw hQ k) hQ

lemma n77_f_q_mem_tp {Q : ℂ} {Qb : CBall} (hQ : MemS S128 Q Qb) (d : ℕ) : ∀ k,
    MemS S128 (∏ i ∈ range k, (1 - Q ^ (d - i))) (n77_f_q_tp Qb d k)
  | 0 => by simpa [n77_f_q_tp] using mem_oneS S128_pos
  | k + 1 => by
    rw [prod_range_succ, sub_eq_add_neg]
    exact n77_f_q_mem_mul (n77_f_q_mem_tp hQ d k)
      (mem_addS (mem_oneS S128_pos) (mem_negS (n77_f_q_mem_pw hQ _)))

lemma n77_f_q_mem_hb {x : ℂ} {xb : CBall} (hx : MemS S128 x xb) : ∀ {zs : List ℂ} {bs : List CBall},
    List.Forall₂ (MemS S128) zs bs →
      MemS S128 ((n76_m107_ofL zs).eval x) (n77_f_q_hb xb bs).1 ∧
      MemS S128 ((derivative (n76_m107_ofL zs)).eval x) (n77_f_q_hb xb bs).2
  | [], [], _ => by simp [n76_m107_ofL, n77_f_q_hb, mem_zeroS]
  | z :: zs, b :: bs, h => by
    rw [List.forall₂_cons] at h
    obtain ⟨ih1, ih2⟩ := n77_f_q_mem_hb hx h.2
    refine ⟨?_, ?_⟩
    · have := mem_addS h.1 (n77_f_q_mem_mul ih1 hx)
      simpa [n76_m107_ofL, n77_f_q_hb, mul_comm] using this
    · have := mem_addS ih1 (n77_f_q_mem_mul ih2 hx)
      simpa [n76_m107_ofL, n77_f_q_hb, derivative_mul, mul_comm] using this

lemma n77_f_q_normU {w : ℂ} {y : CBall} (hw : MemS S128 w y) : ‖w‖ ≤ (n77_f_q_U y : ℝ) / S128 := by
  have h1 := norm_cs_le S128_pos y
  push_cast at h1
  have h2 := norm_le_norm_add_norm_sub' w (y.cs S128)
  unfold MemS at hw
  simp only [n77_f_q_U, Int.cast_add]
  rw [add_div]
  linarith

lemma n77_f_q_normL {w : ℂ} {y : CBall} (hw : MemS S128 w y) : (n77_f_q_L y : ℝ) / S128 ≤ ‖w‖ := by
  have hS := rs_pos S128_pos
  have h2 := norm_sub_norm_le (y.cs S128) (y.cs S128 - w)
  rw [sub_sub_cancel, norm_sub_rev] at h2
  unfold MemS at hw
  have hc : ((max (nab y.re) (nab y.im) : ℤ) : ℝ) / S128 ≤ ‖y.cs S128‖ := by
    rw [div_le_iff₀ hS]
    rcases le_total (nab y.re) (nab y.im) with h | h
    · rw [max_eq_right h, nab_cast]
      have := abs_im_le_norm (y.cs S128)
      simp only [cs] at this
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at this
      exact this
    · rw [max_eq_left h, nab_cast]
      have := abs_re_le_norm (y.cs S128)
      simp only [cs] at this
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at this
      exact this
  simp only [n77_f_q_L, Int.cast_sub]
  rw [sub_div]
  linarith

/-- The centre of a disc. -/
noncomputable def n77_f_q_cen (a : ℤ × ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ) / S128, (a.2.1 : ℝ) / S128⟩

lemma n77_f_q_norm_cen_sq (a : ℤ × ℤ × ℤ) :
    ‖n77_f_q_cen a‖ ^ 2 = ((a.1 ^ 2 + a.2.1 ^ 2 : ℤ) : ℝ) / (S128 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [n77_f_q_cen]
  push_cast
  ring

/-- Soundness of the data of a check. -/
lemma n77_f_q_of_data {h k : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h) {Q : ℂ}
    (hQp : IsPrimitiveRoot Q h) {Qb : CBall} (hQ : MemS S128 Q Qb) (hlen : cs.length = (h - 1) / 2)
    (hok : ∀ p ∈ cs, n77_f_q_ok1 (n77_f_q_bl h Qb) ((h - 1) / 2) p = true)
    (hpw : (n77_f_q_D h Qb cs).Pairwise fun a b ↦ n77_f_q_sep a b = true)
    (hio : ∀ a ∈ n77_f_q_D h Qb cs, n77_f_q_ins a = true ∨ n77_f_q_out a = true)
    (hk : ((n77_f_q_D h Qb cs).filter n77_f_q_ins).length = k) :
    ((n76_m107_P h Q).roots.filter fun z ↦ ‖z‖ < 1).card = k := by
  have hh := hodd.pos
  have hS := rs_pos S128_pos
  set d := (h - 1) / 2 with hd
  set bl := n77_f_q_bl h Qb
  set D := n77_f_q_D h Qb cs
  -- the cleared polynomial
  set zs := (List.range (d + 1)).map (n76_m107_beta h Q)
  set Pt := n76_m107_ofL zs
  have hclear : C ((Q; Q)_d) * n76_m107_P h Q = Pt := n76_m107_clear hQp hodd
  have hκ : (Q; Q)_d ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro i hi
    have hi := mem_range.1 hi
    rw [sub_ne_zero, ← pow_succ']
    intro e
    have := Nat.le_of_dvd (by omega) (hQp.dvd_of_pow_eq_one _ e.symm)
    omega
  have hroots : Pt.roots = (n76_m107_P h Q).roots := by
    rw [← hclear, roots_C_mul _ hκ]
  have hQ0 : Q ≠ 0 := hQp.ne_zero hh.ne'
  have hsum : Pt = ∑ m ∈ range (d + 1), C (n76_m107_beta h Q m) * X ^ m :=
    n76_m107_ofL_range _ _
  have hβd : n76_m107_beta h Q d ≠ 0 := by
    unfold n76_m107_beta
    rw [← hd, Nat.sub_self, range_zero, prod_empty, mul_one]
    exact pow_ne_zero _ hQ0
  have hcd : Pt.coeff d = n76_m107_beta h Q d := by
    rw [hsum, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp
  have hdeg : Pt.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcd ▸ hβd)
    rw [hsum]
    refine (natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hm))
  have hPt0 : Pt ≠ 0 := by
    intro e
    rw [e, coeff_zero] at hcd
    exact hβd hcd.symm
  -- the balls of the coefficients
  have hzs : List.Forall₂ (MemS S128) zs bl := by
    simp only [zs, bl, n77_f_q_bl, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun m _ ↦ ?_
    exact n77_f_q_mem_mul (n77_f_q_mem_pw hQ _) (n77_f_q_mem_tp hQ _ _)
  rw [← hroots]
  have hcount := n76_m107_count (P := Pt) n77_f_q_cen (fun a ↦ (a.2.2 : ℝ) / S128) n77_f_q_ins D
    (by simp only [hdeg, D, n77_f_q_D, List.length_map, hlen]) ?_ ?_ ?_
  · rw [hcount, hk]
  · -- a zero in every disc
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have h1 := hok p hp
    simp only [n77_f_q_ok1, decide_eq_true_eq] at h1
    obtain ⟨hL, hR0, hUL⟩ := h1
    have hx : MemS S128 (n77_f_q_cen (n77_f_q_disc bl d p)) ⟨p.1, p.2, 0⟩ := by
      simp [MemS, n77_f_q_cen, n77_f_q_disc, CBall.cs]
    obtain ⟨hv, hdv⟩ := n77_f_q_mem_hb hx hzs
    have hU := n77_f_q_normU hv
    have hLb := n77_f_q_normL hdv
    refine n76_m107_newton hPt0 ?_ ?_
    · rw [hdeg]
      set U := n77_f_q_U (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).1
      set L := n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2
      set R := (n77_f_q_disc bl d p).2.2
      have hUL' : (d : ℝ) * U * S128 ≤ R * L := by exact_mod_cast hUL
      have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
      calc (d : ℝ) * ‖Pt.eval _‖ ≤ d * (U / S128) := by gcongr
        _ = d * U * S128 / S128 ^ 2 := by field_simp
        _ ≤ R * L / S128 ^ 2 := by gcongr
        _ = R / S128 * (L / S128) := by field_simp
        _ ≤ R / S128 * ‖(derivative Pt).eval _‖ := by gcongr
    · intro e
      rw [e, norm_zero] at hLb
      have : (0 : ℝ) < (n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2 : ℝ) / S128 := by
        have : (0 : ℝ) < (n77_f_q_L (n77_f_q_hb ⟨p.1, p.2, 0⟩ bl).2 : ℝ) := by exact_mod_cast hL
        positivity
      linarith
  · -- disjoint discs
    refine hpw.imp fun {a b} hab ↦ ?_
    simp only [n77_f_q_sep, decide_eq_true_eq] at hab
    have hsq : (((a.2.2 + b.2.2 : ℤ) : ℝ) / S128) ^ 2 < ‖n77_f_q_cen a - n77_f_q_cen b‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      simp only [n77_f_q_cen, sub_re, sub_im]
      rw [div_lt_iff₀ (by positivity)]
      have : (((a.2.2 + b.2.2) ^ 2 : ℤ) : ℝ) <
          (((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast hab
      push_cast at this ⊢
      field_simp
      nlinarith
    have := abs_lt_of_sq_lt_sq' hsq (norm_nonneg _)
    push_cast at this
    rw [← add_div]
    linarith [this.2]
  · -- inside or outside
    intro a ha
    have hio' := hio a ha
    have hn := n77_f_q_norm_cen_sq a
    refine ⟨fun hin ↦ ?_, fun hin ↦ ?_⟩
    · simp only [n77_f_q_ins, decide_eq_true_eq] at hin
      obtain ⟨h1, h2⟩ := hin
      have hpos : (0 : ℝ) < S128 - a.2.2 := by
        have : (a.2.2 : ℝ) < S128 := by exact_mod_cast h1
        linarith
      have hsq : ‖n77_f_q_cen a‖ ^ 2 < ((S128 - a.2.2 : ℝ) / S128) ^ 2 := by
        rw [hn, div_pow]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        exact_mod_cast h2
      have := abs_lt_of_sq_lt_sq hsq (by positivity)
      rw [abs_of_nonneg (norm_nonneg _)] at this
      rw [sub_div, div_self hS.ne'] at this
      linarith
    · have hout : n77_f_q_out a = true := by
        rcases hio' with h | h
        · rw [hin] at h; exact absurd h Bool.false_ne_true
        · exact h
      simp only [n77_f_q_out, decide_eq_true_eq] at hout
      have hsq : (((S128 + a.2.2 : ℤ) : ℝ) / S128) ^ 2 < ‖n77_f_q_cen a‖ ^ 2 := by
        rw [hn, div_pow]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        exact_mod_cast hout
      have := abs_lt_of_sq_lt_sq' hsq (norm_nonneg _)
      push_cast at this
      rw [add_div, div_self hS.ne'] at this
      linarith [this.2]

/-- **Soundness**: a successful check gives the number of zeros of `P_{h,Q}`, `Q = e^{2πij/h}`,
in `|x| < 1`. -/
theorem n77_f_q_of_chk {h j k : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h) (hj : j.Coprime h)
    (hc : n77_f_q_chk h j k cs = true) :
    ((n76_m107_P h (cexp (2 * Real.pi * I * j / h))).roots.filter fun z ↦ ‖z‖ < 1).card = k := by
  have hh := hodd.pos
  obtain ⟨Qb, hE, hc⟩ := n76_m107_any hc
  have hQ1 : MemS S128 (cexp (2 * Real.pi * I / h)) Qb := by
    have hx : MemS S128 (I * (Real.pi + Real.pi) / ((h : ℤ) : ℂ)) (n77_f_q_x0 h) :=
      mem_divIntS S128_pos (mem_mulIS (mem_addS mem_piB128 mem_piB128)) (by exact_mod_cast hh)
    have he : 2 * Real.pi * I / h = I * (Real.pi + Real.pi) / ((h : ℤ) : ℂ) := by
      push_cast
      ring
    rw [he]
    exact mem_expB8S S128_pos hx hE
  have hQe : cexp (2 * Real.pi * I * j / h) = cexp (2 * Real.pi * I / h) ^ j := by
    rw [← Complex.exp_nat_mul, show (j : ℂ) * (2 * Real.pi * I / h) = 2 * Real.pi * I * j / h by
      ring]
  have hQ := n77_f_q_mem_pw hQ1 j
  rw [← hQe] at hQ
  have hQp : IsPrimitiveRoot (cexp (2 * Real.pi * I * j / h)) h := by
    rw [hQe]; exact (Complex.isPrimitiveRoot_exp h hh.ne').pow_of_coprime j hj
  simp only [n77_f_q_chkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hlen, hok, hpw, hio, hk⟩ := hc
  exact n77_f_q_of_data hodd hQp hQ hlen hok hpw (fun a ha ↦ by simpa using hio a ha) hk

end MockTheta.N77
