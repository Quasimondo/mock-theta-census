module

public import MockTheta.N77FM107
import Mathlib.Tactic

/-!
# v261 Observation M107 (b), (c): all zeros of `P_{h,Q}` in certified discs

The Newton discs of `N77.n77_f_q_chk` (centres at scale `2¹²⁸`) give more than the count: if
the `d = (h − 1)/2` discs are pairwise disjoint and each contains a zero, then every zero of
`P_{h,Q}` lies in exactly one disc (`n77_uu_uniq_aux`, `n77_uu_of_chk`). On top of this, checks
in integer arithmetic for the mirror distances `|x·x̄′ − 1|` of pairs of zeros (lower bounds for
all pairs, upper bounds for one pair), for `|x|`, and for the distance to a ball.
-/

@[expose] public section

open Polynomial Finset Complex QSeries.Ball QSeries.Ball.CBall
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

/-! ### Disjoint discs, one zero each -/

/-- If `|R| = |D|`, the discs of `D` are pairwise disjoint and each contains an element of `R`,
then every element of `R` lies in a disc of `D` that contains no other element of `R`. -/
lemma n77_uu_uniq_aux {α : Type*} (c : α → ℂ) (ρ : α → ℝ) :
    ∀ (D : List α) (R : Multiset ℂ), R.card = D.length →
      (∀ a ∈ D, ∃ z ∈ R, ‖z - c a‖ ≤ ρ a) →
      D.Pairwise (fun a b ↦ ρ a + ρ b < ‖c a - c b‖) →
      ∀ z ∈ R, ∃ a ∈ D, ‖z - c a‖ ≤ ρ a ∧ ∀ w ∈ R, ‖w - c a‖ ≤ ρ a → w = z
  | [], R, hR, _, _ => by
    intro z hz
    rw [List.length_nil, Multiset.card_eq_zero] at hR
    simp [hR] at hz
  | a :: D, R, hR, hroot, hpw => by
    classical
    obtain ⟨z₀, hz₀R, hz₀⟩ := hroot a List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    have hdis : ∀ b ∈ D, ∀ w, ‖w - c a‖ ≤ ρ a → ‖w - c b‖ ≤ ρ b → False := by
      intro b hb w h1 h2
      have h3 := hpw.1 b hb
      have h4 := norm_sub_le_norm_sub_add_norm_sub (c a) w (c b)
      rw [norm_sub_rev (c a) w] at h4
      linarith
    have hR' : (R.erase z₀).card = D.length := by
      rw [Multiset.card_erase_of_mem hz₀R, hR]
      simp
    have hroot' : ∀ b ∈ D, ∃ z ∈ R.erase z₀, ‖z - c b‖ ≤ ρ b := by
      intro b hb
      obtain ⟨z, hzR, hz⟩ := hroot b (List.mem_cons_of_mem _ hb)
      have hne : z ≠ z₀ := fun e ↦ hdis b hb z (e ▸ hz₀) hz
      exact ⟨z, (Multiset.mem_erase_of_ne hne).2 hzR, hz⟩
    have ih := n77_uu_uniq_aux c ρ D (R.erase z₀) hR' hroot' hpw.2
    have hmem : ∀ w ∈ R, w ≠ z₀ → w ∈ R.erase z₀ :=
      fun w hw hne ↦ (Multiset.mem_erase_of_ne hne).2 hw
    intro z hz
    by_cases hzz : z = z₀
    · subst hzz
      refine ⟨a, List.mem_cons_self, hz₀, fun w hw hwa ↦ ?_⟩
      by_contra hne
      obtain ⟨b, hb, hwb, -⟩ := ih w (hmem w hw hne)
      exact hdis b hb w hwa hwb
    · obtain ⟨b, hb, hzb, huniq⟩ := ih z (hmem z hz hzz)
      refine ⟨b, List.mem_cons_of_mem _ hb, hzb, fun w hw hwb ↦ ?_⟩
      have hne : w ≠ z₀ := fun e ↦ hdis b hb w (e ▸ hz₀) hwb
      exact huniq w (hmem w hw hne) hwb

/-! ### A zero in each Newton disc -/

/-- The radius of a disc. -/
noncomputable def n77_uu_rad (a : ℤ × ℤ × ℤ) : ℝ := (a.2.2 : ℝ) / S128

/-- Newton's condition at a centre gives a zero of `P_{h,Q}` in its disc. -/
lemma n77_uu_root_disc {h : ℕ} (hodd : Odd h) {Q : ℂ} (hQp : IsPrimitiveRoot Q h) {Qb : CBall}
    (hQ : MemS S128 Q Qb) {p : ℤ × ℤ}
    (hok : n77_f_q_ok1 (n77_f_q_bl h Qb) ((h - 1) / 2) p = true) :
    ∃ z ∈ (n76_m107_P h Q).roots,
      ‖z - n77_f_q_cen (n77_f_q_disc (n77_f_q_bl h Qb) ((h - 1) / 2) p)‖ ≤
        n77_uu_rad (n77_f_q_disc (n77_f_q_bl h Qb) ((h - 1) / 2) p) := by
  have hh := hodd.pos
  have hS := rs_pos S128_pos
  set d := (h - 1) / 2 with hd
  set bl := n77_f_q_bl h Qb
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
  have hzs : List.Forall₂ (MemS S128) zs bl := by
    simp only [zs, bl, n77_f_q_bl, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun m _ ↦ ?_
    exact n77_f_q_mem_mul (n77_f_q_mem_pw hQ _) (n77_f_q_mem_tp hQ _ _)
  rw [← hroots]
  simp only [n77_f_q_ok1, decide_eq_true_eq] at hok
  obtain ⟨hL, hR0, hUL⟩ := hok
  have hx : MemS S128 (n77_f_q_cen (n77_f_q_disc bl d p)) ⟨p.1, p.2, 0⟩ := by
    simp [MemS, n77_f_q_cen, n77_f_q_disc, CBall.cs]
  obtain ⟨hv, hdv⟩ := n77_f_q_mem_hb hx hzs
  have hU := n77_f_q_normU hv
  have hLb := n77_f_q_normL hdv
  refine n76_m107_newton hPt0 ?_ ?_
  · rw [hdeg]
    unfold n77_uu_rad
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

/-! ### The check -/

/-- The discs: `d` centres, Newton's condition at each, pairwise disjoint, and the property
`prop` of the list of discs. -/
def n77_uu_chkB (h : ℕ) (Qb : CBall) (cs : List (ℤ × ℤ))
    (prop : CBall → List (ℤ × ℤ × ℤ) → Bool) : Bool :=
  (decide (cs.length = (h - 1) / 2)).and ((cs.all (n77_f_q_ok1 (n77_f_q_bl h Qb)
    ((h - 1) / 2))).and
      ((decide ((n77_f_q_D h Qb cs).Pairwise fun a b ↦ n77_f_q_sep a b = true)).and
        (prop Qb (n77_f_q_D h Qb cs))))

/-- The check for `Q = e^{2πij/h}`. -/
def n77_uu_chk (h j : ℕ) (cs : List (ℤ × ℤ)) (prop : CBall → List (ℤ × ℤ × ℤ) → Bool) :
    Bool :=
  Option.any (fun Qb ↦ n77_uu_chkB h (n77_f_q_pw Qb j) cs prop) (expB8S S128 130 (n77_f_q_x0 h))

/-- The polynomial `P_{h,Q}` for `Q = e^{2πij/h}`. -/
noncomputable def n77_uu_P (h j : ℕ) : Polynomial ℂ := n76_m107_P h (cexp (2 * Real.pi * I * j / h))

/-- A zero `z` is in the disc `a`. -/
def n77_uu_In (z : ℂ) (a : ℤ × ℤ × ℤ) : Prop := ‖z - n77_f_q_cen a‖ ≤ n77_uu_rad a

/-- **Soundness**: the discs `D` with `prop D` contain exactly the zeros of `P_{h,Q}`, one each. -/
theorem n77_uu_of_chk {h j : ℕ} {cs : List (ℤ × ℤ)} {prop : CBall → List (ℤ × ℤ × ℤ) → Bool}
    (hodd : Odd h) (hj : j.Coprime h) (hc : n77_uu_chk h j cs prop = true) :
    ∃ (Qb : CBall) (D : List (ℤ × ℤ × ℤ)), MemS S128 (cexp (2 * Real.pi * I * j / h)) Qb ∧
      prop Qb D = true ∧ (∀ a ∈ D, 0 ≤ a.2.2) ∧
      D.Pairwise (fun a b ↦ n77_f_q_sep a b = true) ∧
      (∀ a ∈ D, ∃ z ∈ (n77_uu_P h j).roots, n77_uu_In z a) ∧
      ∀ z ∈ (n77_uu_P h j).roots, ∃ a ∈ D, n77_uu_In z a ∧
        ∀ w ∈ (n77_uu_P h j).roots, n77_uu_In w a → w = z := by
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
  simp only [n77_uu_chkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hlen, hok, hpw, hprop⟩ := hc
  set D := n77_f_q_D h (n77_f_q_pw Qb j) cs
  have hroot : ∀ a ∈ D, ∃ z ∈ (n77_uu_P h j).roots, n77_uu_In z a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact n77_uu_root_disc hodd hQp hQ (hok p hp)
  have hnn : ∀ a ∈ D, 0 ≤ a.2.2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have := hok p hp
    simp only [n77_f_q_ok1, decide_eq_true_eq] at this
    exact this.2.1
  refine ⟨_, D, hQ, hprop, hnn, hpw, hroot, ?_⟩
  -- the degree of `P_{h,Q}` is `d`
  have hcard : (n77_uu_P h j).roots.card = D.length := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    simp only [D, n77_f_q_D, List.length_map, hlen]
    -- the degree of `P`
    set Q := cexp (2 * Real.pi * I * j / h)
    have hclear : C ((Q; Q)_((h - 1) / 2)) * n76_m107_P h Q =
        n76_m107_ofL ((List.range ((h - 1) / 2 + 1)).map (n76_m107_beta h Q)) :=
      n76_m107_clear hQp hodd
    have hκ : (Q; Q)_((h - 1) / 2) ≠ 0 := by
      rw [qPochhammer, prod_ne_zero_iff]
      intro i hi
      have hi := mem_range.1 hi
      rw [sub_ne_zero, ← pow_succ']
      intro e
      have := Nat.le_of_dvd (by omega) (hQp.dvd_of_pow_eq_one _ e.symm)
      omega
    have hQ0 : Q ≠ 0 := hQp.ne_zero hh.ne'
    have hβd : n76_m107_beta h Q ((h - 1) / 2) ≠ 0 := by
      unfold n76_m107_beta
      rw [Nat.sub_self, range_zero, prod_empty, mul_one]
      exact pow_ne_zero _ hQ0
    have hsum := n76_m107_ofL_range (n76_m107_beta h Q) ((h - 1) / 2 + 1)
    have hcd : (n76_m107_ofL ((List.range ((h - 1) / 2 + 1)).map (n76_m107_beta h Q))).coeff
        ((h - 1) / 2) = n76_m107_beta h Q ((h - 1) / 2) := by
      rw [hsum, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [sum_ite_eq]
      simp
    have hdeg : (n76_m107_ofL ((List.range ((h - 1) / 2 + 1)).map
        (n76_m107_beta h Q))).natDegree = (h - 1) / 2 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcd ▸ hβd)
      rw [hsum]
      refine (natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_)
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hm))
    rw [← hdeg, ← hclear, natDegree_C_mul hκ]
    rfl
  have hpw' : D.Pairwise (fun a b ↦ n77_uu_rad a + n77_uu_rad b <
      ‖n77_f_q_cen a - n77_f_q_cen b‖) := by
    refine hpw.imp fun {a b} hab ↦ ?_
    simp only [n77_f_q_sep, decide_eq_true_eq] at hab
    have hS := rs_pos S128_pos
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
    unfold n77_uu_rad
    rw [← add_div]
    linarith [this.2]
  exact n77_uu_uniq_aux n77_f_q_cen n77_uu_rad D _ hcard hroot hpw'

/-! ### Mirror distances, norms and distances, in integers -/

/-- `S²·Re(c_a·c̄_b − 1)`. -/
def n77_uu_W1 (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 - S128 ^ 2

/-- `S²·Im(c_a·c̄_b − 1)`. -/
def n77_uu_W2 (a b : ℤ × ℤ × ℤ) : ℤ := a.2.1 * b.1 - a.1 * b.2.1

/-- `S²` times the error bound for `x·ȳ − c_a·c̄_b`. -/
def n77_uu_E (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.2.2 * (nab b.1 + nab b.2.1 + b.2.2) + (nab a.1 + nab a.2.1) * b.2.2

/-- `h·|x·ȳ − 1| ≥ p/q` for `x` in the disc `a`, `y` in the disc `b`. -/
def n77_uu_lo (h p q : ℤ) (a b : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ q * h * n77_uu_E a b + p * S128 ^ 2 ∧
    (q * h * n77_uu_E a b + p * S128 ^ 2) ^ 2 ≤
      (q * h) ^ 2 * (n77_uu_W1 a b ^ 2 + n77_uu_W2 a b ^ 2))

/-- `h·|x·ȳ − 1| ≤ u/v` for `x` in the disc `a`, `y` in the disc `b`. -/
def n77_uu_up (h u v : ℤ) (a b : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ u * S128 ^ 2 - v * h * n77_uu_E a b ∧
    (v * h) ^ 2 * (n77_uu_W1 a b ^ 2 + n77_uu_W2 a b ^ 2) ≤
      (u * S128 ^ 2 - v * h * n77_uu_E a b) ^ 2)

/-- `|x| ≥ p/q` on the disc `a`. -/
def n77_uu_nlo (p q : ℤ) (a : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ p * S128 + q * a.2.2 ∧ (p * S128 + q * a.2.2) ^ 2 ≤ q ^ 2 * (a.1 ^ 2 + a.2.1 ^ 2))

/-- `|x| ≤ p/q` on the disc `a`. -/
def n77_uu_nhi (p q : ℤ) (a : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ p * S128 - q * a.2.2 ∧ q ^ 2 * (a.1 ^ 2 + a.2.1 ^ 2) ≤ (p * S128 - q * a.2.2) ^ 2)

/-- `h·|x − y| ≤ u/v` for `x` in the disc `a` and `y` in the ball `yb`. -/
def n77_uu_dist (yb : CBall) (h u v : ℤ) (a : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ u * S128 - v * h * (a.2.2 + yb.rad) ∧
    (v * h) ^ 2 * ((a.1 - yb.re) ^ 2 + (a.2.1 - yb.im) ^ 2) ≤
      (u * S128 - v * h * (a.2.2 + yb.rad)) ^ 2)

lemma n77_uu_norm_cen (a : ℤ × ℤ × ℤ) :
    ‖n77_f_q_cen a‖ ≤ ((nab a.1 + nab a.2.1 : ℤ) : ℝ) / S128 := by
  have hS := rs_pos S128_pos
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [n77_f_q_cen, Int.cast_add, nab_cast, abs_div, abs_of_pos hS, add_div, le_refl]

lemma n77_uu_cen_sq (a : ℤ × ℤ × ℤ) :
    (S128 * ‖n77_f_q_cen a‖ : ℝ) ^ 2 = ((a.1 ^ 2 + a.2.1 ^ 2 : ℤ) : ℝ) := by
  have hS := rs_pos S128_pos
  rw [mul_pow, n77_f_q_norm_cen_sq]
  field_simp

lemma n77_uu_w_sq (a b : ℤ × ℤ × ℤ) :
    ((S128 : ℝ) ^ 2 * ‖n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b) - 1‖) ^ 2 =
      ((n77_uu_W1 a b ^ 2 + n77_uu_W2 a b ^ 2 : ℤ) : ℝ) := by
  have hS := rs_pos S128_pos
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [n77_f_q_cen, n77_uu_W1, n77_uu_W2, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    one_re, one_im]
  push_cast
  field_simp
  ring

lemma n77_uu_err {x y : ℂ} {a b : ℤ × ℤ × ℤ} (hx : n77_uu_In x a) (hy : n77_uu_In y b)
    (hb : 0 ≤ b.2.2) :
    ‖x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)‖ ≤
      (n77_uu_E a b : ℝ) / S128 ^ 2 := by
  have hS := rs_pos S128_pos
  unfold n77_uu_In n77_uu_rad at hx hy
  have e : x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b) =
      (x - n77_f_q_cen a) * (starRingEnd ℂ) y +
        n77_f_q_cen a * (starRingEnd ℂ) (y - n77_f_q_cen b) := by
    rw [map_sub]; ring
  have hy1 : ‖y‖ ≤ ((nab b.1 + nab b.2.1 : ℤ) : ℝ) / S128 + (b.2.2 : ℝ) / S128 :=
    (norm_le_norm_add_norm_sub' y (n77_f_q_cen b)).trans (add_le_add (n77_uu_norm_cen b) hy)
  have hb' : (0 : ℝ) ≤ (b.2.2 : ℝ) / S128 := by
    have : (0 : ℝ) ≤ b.2.2 := by exact_mod_cast hb
    positivity
  rw [e]
  calc _ ≤ ‖x - n77_f_q_cen a‖ * ‖y‖ + ‖n77_f_q_cen a‖ * ‖y - n77_f_q_cen b‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    _ ≤ (a.2.2 : ℝ) / S128 * (((nab b.1 + nab b.2.1 : ℤ) : ℝ) / S128 + (b.2.2 : ℝ) / S128) +
        ((nab a.1 + nab a.2.1 : ℤ) : ℝ) / S128 * ((b.2.2 : ℝ) / S128) := by
        exact add_le_add (mul_le_mul hx hy1 (norm_nonneg _) ((norm_nonneg _).trans hx))
          (mul_le_mul (n77_uu_norm_cen a) hy (norm_nonneg _)
            ((norm_nonneg _).trans (n77_uu_norm_cen a)))
    _ = (n77_uu_E a b : ℝ) / S128 ^ 2 := by
        unfold n77_uu_E
        push_cast
        field_simp

lemma n77_uu_lo_sound {h p q : ℤ} {a b : ℤ × ℤ × ℤ} (hq : 0 < q) (hh : 0 < h)
    (hb : 0 ≤ b.2.2) (hc : n77_uu_lo h p q a b = true) {x y : ℂ} (hx : n77_uu_In x a)
    (hy : n77_uu_In y b) : (p : ℝ) / q ≤ h * ‖x * (starRingEnd ℂ) y - 1‖ := by
  have hS := rs_pos S128_pos
  simp only [n77_uu_lo, decide_eq_true_eq] at hc
  obtain ⟨hK0, hK⟩ := hc
  set n := ‖n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b) - 1‖
  have hK0' : (0 : ℝ) ≤ ((q * h * n77_uu_E a b + p * S128 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hK0
  have hK' : ((q * h * n77_uu_E a b + p * S128 ^ 2 : ℤ) : ℝ) ^ 2 ≤
      ((q * h : ℤ) : ℝ) ^ 2 * ((n77_uu_W1 a b ^ 2 + n77_uu_W2 a b ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hK
  have hqh : (0 : ℝ) < ((q * h : ℤ) : ℝ) := by exact_mod_cast mul_pos hq hh
  rw [← n77_uu_w_sq, ← mul_pow] at hK'
  have h1 := (pow_le_pow_iff_left₀ hK0' (by positivity) two_ne_zero).1 hK'
  have h2 := n77_uu_err hx hy hb
  have h3 : n ≤ ‖x * (starRingEnd ℂ) y - 1‖ +
      ‖x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub
      (n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)) (x * (starRingEnd ℂ) y) 1
    rw [norm_sub_rev (n77_f_q_cen a * _) (x * _)] at this
    linarith
  push_cast at h1 hqh
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [div_le_iff₀ hq']
  set m := ‖x * (starRingEnd ℂ) y - 1‖
  set e := ‖x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)‖
  have hSe : (S128 : ℝ) ^ 2 * e ≤ n77_uu_E a b := by
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hqh0 : (0 : ℝ) ≤ q * h := by positivity
  have h5 : (p : ℝ) * S128 ^ 2 ≤ (q * h * m) * S128 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hqh0 (sq_nonneg (S128 : ℝ))),
      mul_le_mul_of_nonneg_left hSe hqh0]
  have := le_of_mul_le_mul_right h5 (by positivity)
  linarith

lemma n77_uu_up_sound {h u v : ℤ} {a b : ℤ × ℤ × ℤ} (hv : 0 < v) (hh : 0 < h)
    (hb : 0 ≤ b.2.2) (hc : n77_uu_up h u v a b = true) {x y : ℂ} (hx : n77_uu_In x a)
    (hy : n77_uu_In y b) : h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (u : ℝ) / v := by
  have hS := rs_pos S128_pos
  simp only [n77_uu_up, decide_eq_true_eq] at hc
  obtain ⟨hK0, hK⟩ := hc
  set n := ‖n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b) - 1‖
  have hK0' : (0 : ℝ) ≤ ((u * S128 ^ 2 - v * h * n77_uu_E a b : ℤ) : ℝ) := by exact_mod_cast hK0
  have hK' : ((v * h : ℤ) : ℝ) ^ 2 * ((n77_uu_W1 a b ^ 2 + n77_uu_W2 a b ^ 2 : ℤ) : ℝ) ≤
      ((u * S128 ^ 2 - v * h * n77_uu_E a b : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hK
  have hvh : (0 : ℝ) < ((v * h : ℤ) : ℝ) := by exact_mod_cast mul_pos hv hh
  rw [← n77_uu_w_sq, ← mul_pow] at hK'
  have h1 := (pow_le_pow_iff_left₀ (by positivity) hK0' two_ne_zero).1 hK'
  have h2 := n77_uu_err hx hy hb
  have h3 : ‖x * (starRingEnd ℂ) y - 1‖ ≤ n +
      ‖x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (x * (starRingEnd ℂ) y)
      (n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)) 1
    linarith
  push_cast at h1 hvh
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [le_div_iff₀ hv']
  set m := ‖x * (starRingEnd ℂ) y - 1‖
  set e := ‖x * (starRingEnd ℂ) y - n77_f_q_cen a * (starRingEnd ℂ) (n77_f_q_cen b)‖
  have hSe : (S128 : ℝ) ^ 2 * e ≤ n77_uu_E a b := by
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hvh0 : (0 : ℝ) ≤ v * h := by positivity
  have h5 : (h * m * v) * S128 ^ 2 ≤ (u : ℝ) * S128 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hvh0 (sq_nonneg (S128 : ℝ))),
      mul_le_mul_of_nonneg_left hSe hvh0]
  exact le_of_mul_le_mul_right h5 (by positivity)

lemma n77_uu_nlo_sound {p q : ℤ} {a : ℤ × ℤ × ℤ} (hq : 0 < q) (hc : n77_uu_nlo p q a = true)
    {x : ℂ} (hx : n77_uu_In x a) : (p : ℝ) / q ≤ ‖x‖ := by
  have hS := rs_pos S128_pos
  simp only [n77_uu_nlo, decide_eq_true_eq] at hc
  obtain ⟨hK0, hK⟩ := hc
  have hK0' : (0 : ℝ) ≤ ((p * S128 + q * a.2.2 : ℤ) : ℝ) := by exact_mod_cast hK0
  have hK' : ((p * S128 + q * a.2.2 : ℤ) : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 * ((a.1 ^ 2 + a.2.1 ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hK
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← n77_uu_cen_sq, ← mul_pow] at hK'
  have h1 := (pow_le_pow_iff_left₀ hK0' (by positivity) two_ne_zero).1 hK'
  unfold n77_uu_In n77_uu_rad at hx
  have h2 := norm_sub_norm_le (n77_f_q_cen a) x
  rw [norm_sub_rev] at h2
  push_cast at h1
  rw [div_le_iff₀ hq']
  rw [le_div_iff₀ hS] at hx
  have : (p : ℝ) * S128 ≤ ‖x‖ * q * S128 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hq'.le hS.le),
      mul_le_mul_of_nonneg_left hx hq'.le]
  exact le_of_mul_le_mul_right this hS

lemma n77_uu_nhi_sound {p q : ℤ} {a : ℤ × ℤ × ℤ} (hq : 0 < q) (hc : n77_uu_nhi p q a = true)
    {x : ℂ} (hx : n77_uu_In x a) : ‖x‖ ≤ (p : ℝ) / q := by
  have hS := rs_pos S128_pos
  simp only [n77_uu_nhi, decide_eq_true_eq] at hc
  obtain ⟨hK0, hK⟩ := hc
  have hK0' : (0 : ℝ) ≤ ((p * S128 - q * a.2.2 : ℤ) : ℝ) := by exact_mod_cast hK0
  have hK' : (q : ℝ) ^ 2 * ((a.1 ^ 2 + a.2.1 ^ 2 : ℤ) : ℝ) ≤
      ((p * S128 - q * a.2.2 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hK
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← n77_uu_cen_sq, ← mul_pow] at hK'
  have h1 := (pow_le_pow_iff_left₀ (by positivity) hK0' two_ne_zero).1 hK'
  unfold n77_uu_In n77_uu_rad at hx
  have h2 := norm_le_norm_add_norm_sub' x (n77_f_q_cen a)
  push_cast at h1
  rw [le_div_iff₀ hq']
  rw [le_div_iff₀ hS] at hx
  have : ‖x‖ * q * S128 ≤ (p : ℝ) * S128 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hq'.le hS.le),
      mul_le_mul_of_nonneg_left hx hq'.le]
  exact le_of_mul_le_mul_right this hS

lemma n77_uu_dist_sound {yb : CBall} {h u v : ℤ} {a : ℤ × ℤ × ℤ} (hv : 0 < v) (hh : 0 < h)
    (hc : n77_uu_dist yb h u v a = true) {x y : ℂ} (hx : n77_uu_In x a) (hy : MemS S128 y yb) :
    h * ‖x - y‖ ≤ (u : ℝ) / v := by
  have hS := rs_pos S128_pos
  simp only [n77_uu_dist, decide_eq_true_eq] at hc
  obtain ⟨hK0, hK⟩ := hc
  set K := u * S128 - v * h * (a.2.2 + yb.rad)
  have hK0' : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
  have hK' : ((v * h : ℤ) : ℝ) ^ 2 * (((a.1 - yb.re) ^ 2 + (a.2.1 - yb.im) ^ 2 : ℤ) : ℝ) ≤
      (K : ℝ) ^ 2 := by exact_mod_cast hK
  have hvh : (0 : ℝ) < ((v * h : ℤ) : ℝ) := by exact_mod_cast mul_pos hv hh
  have hc2 : (S128 * ‖n77_f_q_cen a - yb.cs S128‖ : ℝ) ^ 2 =
      (((a.1 - yb.re) ^ 2 + (a.2.1 - yb.im) ^ 2 : ℤ) : ℝ) := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [n77_f_q_cen, CBall.cs, sub_re, sub_im]
    push_cast
    field_simp
  rw [← hc2, ← mul_pow] at hK'
  have h1 := (pow_le_pow_iff_left₀ (by positivity) hK0' two_ne_zero).1 hK'
  unfold n77_uu_In n77_uu_rad at hx
  unfold MemS at hy
  have h2 : ‖x - y‖ ≤ ‖x - n77_f_q_cen a‖ + ‖n77_f_q_cen a - yb.cs S128‖ + ‖y - yb.cs S128‖ := by
    have e1 := norm_sub_le_norm_sub_add_norm_sub x (n77_f_q_cen a) y
    have e2 := norm_sub_le_norm_sub_add_norm_sub (n77_f_q_cen a) (yb.cs S128) y
    rw [norm_sub_rev (yb.cs S128) y] at e2
    linarith
  simp only [K] at h1
  push_cast at h1 hvh
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [le_div_iff₀ hv']
  rw [le_div_iff₀ hS] at hx hy
  have hvh0 : (0 : ℝ) ≤ v * h := by positivity
  have : (h * ‖x - y‖ * v) * S128 ≤ (u : ℝ) * S128 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hvh0 hS.le)]
  exact le_of_mul_le_mul_right this hS

/-! ### The properties used in M107 (b), (c) -/

/-- All pairs of discs: `h·|x·ȳ − 1| ≥ p/q`. -/
def n77_uu_allLo (h p q : ℤ) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  D.all fun a ↦ D.all fun b ↦ n77_uu_lo h p q a b

/-- One pair of discs: `h·|x·ȳ − 1| ≤ u/v`. -/
def n77_uu_anyUp (h u v : ℤ) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  D.any fun a ↦ D.any fun b ↦ n77_uu_up h u v a b

/-- One disc with `h·|x|² − 1| ≤ u₁/v₁`, all pairs of different discs `≥ u₂/v₂`. -/
def n77_uu_selfMin (h u₁ v₁ u₂ v₂ : ℤ) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  (D.any fun a ↦ n77_uu_up h u₁ v₁ a a) &&
    D.all fun b ↦ D.all fun c ↦ b == c || n77_uu_lo h u₂ v₂ b c

/-- A pair of discs with `h·|x·ȳ − 1| ≤ u₁/v₁`, `|x| ∈ [l₁, m₁]`, `|y| ∈ [l₂, m₂]` (as
fractions), and `h·||z|² − 1| ≥ u₂/v₂` on every disc. -/
def n77_uu_pairMin (h u₁ v₁ u₂ v₂ : ℤ) (l₁ m₁ l₂ m₂ : ℤ × ℤ) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  (D.any fun b ↦ D.any fun c ↦ n77_uu_up h u₁ v₁ b c && n77_uu_nlo l₁.1 l₁.2 b &&
    n77_uu_nhi m₁.1 m₁.2 b && n77_uu_nlo l₂.1 l₂.2 c && n77_uu_nhi m₂.1 m₂.2 c) &&
    D.all fun a ↦ n77_uu_lo h u₂ v₂ a a

/-- One disc with `|x| ∈ [l, m]` and `h·|x − y| ≤ u/v` (`y` in the ball `yb`); every other disc
lies in `|z| ≥ 1.04` or in `|z| ≤ 0.96`. -/
def n77_uu_near (yb : CBall) (h u v : ℤ) (l m : ℤ × ℤ) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  D.any fun a ↦ n77_uu_nlo l.1 l.2 a && n77_uu_nhi m.1 m.2 a && n77_uu_dist yb h u v a &&
    D.all fun b ↦ b == a || n77_uu_nlo 104 100 b || n77_uu_nhi 96 100 b

section Sound

variable {R : Multiset ℂ} {D : List (ℤ × ℤ × ℤ)}

lemma n77_uu_allLo_sound {h p q : ℤ} (hq : 0 < q) (hh : 0 < h) (hnn : ∀ a ∈ D, 0 ≤ a.2.2)
    (hcov : ∀ z ∈ R, ∃ a ∈ D, n77_uu_In z a ∧ ∀ w ∈ R, n77_uu_In w a → w = z)
    (hc : n77_uu_allLo h p q D = true) :
    ∀ x ∈ R, ∀ y ∈ R, (p : ℝ) / q ≤ h * ‖x * (starRingEnd ℂ) y - 1‖ := by
  intro x hx y hy
  obtain ⟨a, ha, hxa, -⟩ := hcov x hx
  obtain ⟨b, hb, hyb, -⟩ := hcov y hy
  simp only [n77_uu_allLo, List.all_eq_true] at hc
  exact n77_uu_lo_sound hq hh (hnn b hb) (hc a ha b hb) hxa hyb

lemma n77_uu_anyUp_sound {h u v : ℤ} (hv : 0 < v) (hh : 0 < h) (hnn : ∀ a ∈ D, 0 ≤ a.2.2)
    (hroot : ∀ a ∈ D, ∃ z ∈ R, n77_uu_In z a) (hc : n77_uu_anyUp h u v D = true) :
    ∃ x ∈ R, ∃ y ∈ R, h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (u : ℝ) / v := by
  simp only [n77_uu_anyUp, List.any_eq_true] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  obtain ⟨x, hx, hxa⟩ := hroot a ha
  obtain ⟨y, hy, hyb⟩ := hroot b hb
  exact ⟨x, hx, y, hy, n77_uu_up_sound hv hh (hnn b hb) hab hxa hyb⟩

lemma n77_uu_selfMin_sound {h u₁ v₁ u₂ v₂ : ℤ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hh : 0 < h)
    (hnn : ∀ a ∈ D, 0 ≤ a.2.2) (hroot : ∀ a ∈ D, ∃ z ∈ R, n77_uu_In z a)
    (hcov : ∀ z ∈ R, ∃ a ∈ D, n77_uu_In z a ∧ ∀ w ∈ R, n77_uu_In w a → w = z)
    (hc : n77_uu_selfMin h u₁ v₁ u₂ v₂ D = true) :
    ∃ z ∈ R, h * ‖z * (starRingEnd ℂ) z - 1‖ ≤ (u₁ : ℝ) / v₁ ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (u₂ : ℝ) / v₂ ≤ h * ‖x * (starRingEnd ℂ) y - 1‖ := by
  simp only [n77_uu_selfMin, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨a, ha, haa⟩, hall⟩ := hc
  obtain ⟨z, hz, hza⟩ := hroot a ha
  refine ⟨z, hz, n77_uu_up_sound hv₁ hh (hnn a ha) haa hza hza, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨b, hb, hxb, hub⟩ := hcov x hx
  obtain ⟨c, hc, hyc, -⟩ := hcov y hy
  rcases hall b hb c hc with e | e
  · subst e
    exact absurd (hub y hy hyc).symm hxy
  · exact n77_uu_lo_sound hv₂ hh (hnn c hc) e hxb hyc

lemma n77_uu_pairMin_sound {h u₁ v₁ u₂ v₂ : ℤ} {l₁ m₁ l₂ m₂ : ℤ × ℤ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (hh : 0 < h) (h1 : 0 < l₁.2) (h2 : 0 < m₁.2) (h3 : 0 < l₂.2) (h4 : 0 < m₂.2)
    (hnn : ∀ a ∈ D, 0 ≤ a.2.2) (hroot : ∀ a ∈ D, ∃ z ∈ R, n77_uu_In z a)
    (hcov : ∀ z ∈ R, ∃ a ∈ D, n77_uu_In z a ∧ ∀ w ∈ R, n77_uu_In w a → w = z)
    (hc : n77_uu_pairMin h u₁ v₁ u₂ v₂ l₁ m₁ l₂ m₂ D = true) :
    ∃ x ∈ R, ∃ y ∈ R, h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (u₁ : ℝ) / v₁ ∧
      (l₁.1 : ℝ) / l₁.2 ≤ ‖x‖ ∧ ‖x‖ ≤ (m₁.1 : ℝ) / m₁.2 ∧
      (l₂.1 : ℝ) / l₂.2 ≤ ‖y‖ ∧ ‖y‖ ≤ (m₂.1 : ℝ) / m₂.2 ∧
      ∀ z ∈ R, (u₂ : ℝ) / v₂ ≤ h * ‖z * (starRingEnd ℂ) z - 1‖ := by
  simp only [n77_uu_pairMin, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨b, hb, c, hc, ⟨⟨⟨⟨hup, hb1⟩, hb2⟩, hc1⟩, hc2⟩⟩, hall⟩ := hc
  obtain ⟨x, hx, hxb⟩ := hroot b hb
  obtain ⟨y, hy, hyc⟩ := hroot c hc
  refine ⟨x, hx, y, hy, n77_uu_up_sound hv₁ hh (hnn c hc) hup hxb hyc,
    n77_uu_nlo_sound h1 hb1 hxb, n77_uu_nhi_sound h2 hb2 hxb, n77_uu_nlo_sound h3 hc1 hyc,
    n77_uu_nhi_sound h4 hc2 hyc, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, hza, -⟩ := hcov z hz
  exact n77_uu_lo_sound hv₂ hh (hnn a ha) (hall a ha) hza hza

lemma n77_uu_near_sound {yb : CBall} {h u v : ℤ} {l m : ℤ × ℤ} (hv : 0 < v) (hh : 0 < h)
    (hl : 0 < l.2) (hm : 0 < m.2) {y : ℂ} (hy : MemS S128 y yb)
    (hroot : ∀ a ∈ D, ∃ z ∈ R, n77_uu_In z a)
    (hcov : ∀ z ∈ R, ∃ a ∈ D, n77_uu_In z a ∧ ∀ w ∈ R, n77_uu_In w a → w = z)
    (hc : n77_uu_near yb h u v l m D = true) :
    ∃ z ∈ R, (l.1 : ℝ) / l.2 ≤ ‖z‖ ∧ ‖z‖ ≤ (m.1 : ℝ) / m.2 ∧ h * ‖z - y‖ ≤ (u : ℝ) / v ∧
      ∀ w ∈ R, w ≠ z → (104 : ℝ) / 100 ≤ ‖w‖ ∨ ‖w‖ ≤ (96 : ℝ) / 100 := by
  simp only [n77_uu_near, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨a, ha, ⟨⟨hl1, hm1⟩, hd⟩, hall⟩ := hc
  obtain ⟨z, hz, hza⟩ := hroot a ha
  refine ⟨z, hz, n77_uu_nlo_sound hl hl1 hza, n77_uu_nhi_sound hm hm1 hza,
    n77_uu_dist_sound hv hh hd hza hy, fun w hw hwz ↦ ?_⟩
  obtain ⟨b, hb, hwb, hub⟩ := hcov w hw
  rcases hall b hb with (e | e) | e
  · subst e
    exact absurd (hub z hz hza).symm hwz
  · have := n77_uu_nlo_sound (p := 104) (q := 100) (by norm_num) e hwb
    push_cast at this
    exact Or.inl this
  · have := n77_uu_nhi_sound (p := 96) (q := 100) (by norm_num) e hwb
    push_cast at this
    exact Or.inr this

end Sound

end MockTheta.N77
