module

public import QSeries.Ball.Dilog
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ`: the principal square root and the principal logarithm

On top of `QSeries.Ball.Dilog` (for `expA`):

* `sqrtB q s`: a ball of the principal square root `z^{1/2}` for every `z` of the ball `q`,
  centred at a candidate `s` with `Re s > 0` (`mem_sqrtB`): `|z^{1/2} − s| ≤ |z − s²|/Re s`,
  since `Re z^{1/2} ≥ 0`; `sqrtNewton` computes a candidate by Newton steps;
* `logB w l`: a ball of the principal `log z` for every `z` of the ball `w`, centred at a
  candidate `l` with `|Im l| ≤ 2` (`mem_logB`): with `v = z·e^{−l} − 1`, `|v| ≤ 1/2`, one has
  `log z = l + log(1 + v)` and `|log(1 + v)| ≤ 3|v|/2`; `logNewton` computes a candidate;
* `realB x₀ x₁`: a ball of every real `a` with `x₀ ≤ a·S ≤ x₁` (`mem_realB`);
* `expC`: `e^z` on a wide ball as `e^c·e^h` (`mem_expC`), and `li2eC`, the variant of `li2eB`
  with `expC` (`mem_li2eC`).
-/

@[expose] public section

open Complex

namespace QSeries.Ball

open CBall

/-! ### Point balls and real intervals -/

/-- The ball of radius `0` about `(re + im·i)/S`. -/
def ptB (re im : ℤ) : CBall := ⟨re, im, 0⟩

lemma mem_ptB (re im : ℤ) : Mem (ptB re im).c (ptB re im) := by
  unfold Mem; simp [ptB]

/-- A ball of the real interval `[x₀/S, x₁/S]`. -/
def realB (x0 x1 : ℤ) : CBall := ⟨(x0 + x1) / 2, 0, (x1 - x0) / 2 + 2⟩

lemma mem_realB {x0 x1 : ℤ} {a : ℝ} (h0 : (x0 : ℝ) ≤ a * S) (h1 : a * S ≤ x1) :
    Mem (a : ℂ) (realB x0 x1) := by
  have hS := S_pos
  unfold Mem realB
  obtain ⟨f1, f2⟩ := fdiv_bounds (x0 + x1) 2 (by norm_num)
  obtain ⟨g1, g2⟩ := fdiv_bounds (x1 - x0) 2 (by norm_num)
  push_cast at f1 f2 g1 g2
  have e : (a : ℂ) - (⟨(x0 + x1) / 2, 0, (x1 - x0) / 2 + 2⟩ : CBall).c =
      ((a - (((x0 + x1) / 2 : ℤ) : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c]
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have k : |a * S - (((x0 + x1) / 2 : ℤ) : ℝ)| ≤ (((x1 - x0) / 2 + 2 : ℤ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have e2 : a - (((x0 + x1) / 2 : ℤ) : ℝ) / S = (a * S - (((x0 + x1) / 2 : ℤ) : ℝ)) / S := by
    field_simp
  rw [e2, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right k hS.le

/-! ### Square roots -/

/-- Newton steps `s ← (s + q/s)/2` on scaled integers (a candidate only). -/
def sqrtNewton (qr qi : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, s => s
  | n + 1, s =>
    let n2 := s.1 ^ 2 + s.2 ^ 2
    if n2 = 0 then s
    else sqrtNewton qr qi n ((s.1 + (qr * s.1 + qi * s.2) * S / n2) / 2,
      (s.2 + (qi * s.1 - qr * s.2) * S / n2) / 2)

/-- The radius of `sqrtB`: `r₁ = ⌊E·S/s₁⌋ + 1`, and `min(r₁, ⌊E·S/(2m − r₁)⌋ + 1)` if
`2m > r₁`. -/
def sqrtRad (E s1 m : ℤ) : ℤ :=
  if 0 < 2 * m - (E * S / s1 + 1) then
    min (E * S / s1 + 1) (E * S / (2 * m - (E * S / s1 + 1)) + 1)
  else E * S / s1 + 1

/-- A ball of `z^{1/2}` for `z` in `q`, centred at `s` (`none` unless `Re s > 0`): radius
`r₁ = E/Re s` with `E ≥ |z − s²|`, improved to `E/(2|s| − r₁)` when `2|s| > r₁`. -/
def sqrtB (q : CBall) (s : ℤ × ℤ) : Option CBall :=
  if 0 < s.1 then
    some ⟨s.1, s.2, sqrtRad (nab (add (mul (ptB s.1 s.2) (ptB s.1 s.2)) (neg q)).re +
      nab (add (mul (ptB s.1 s.2) (ptB s.1 s.2)) (neg q)).im +
      (add (mul (ptB s.1 s.2) (ptB s.1 s.2)) (neg q)).rad) (s.1) (normLo (ptB s.1 s.2))⟩
  else none

lemma half_cpow_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rw [one_div]; exact_mod_cast this

lemma half_cpow_re_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [one_div, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _

lemma sqrtRad_spec {δ : ℝ} {E s1 m : ℤ} (hs : 0 < s1) (h1 : δ * ((s1 : ℝ) / S) ≤ (E : ℝ) / S)
    (h2 : ∀ r : ℤ, δ ≤ (r : ℝ) / S → δ * (((2 * m - r : ℤ) : ℝ) / S) ≤ (E : ℝ) / S) :
    δ ≤ (sqrtRad E s1 m : ℝ) / S := by
  have hS := S_pos
  have hs1 : (0 : ℝ) < s1 := by exact_mod_cast hs
  have hr1 : δ ≤ ((E * S / s1 + 1 : ℤ) : ℝ) / S := by
    obtain ⟨-, f2⟩ := fdiv_bounds (E * S) s1 hs
    have : δ ≤ (E : ℝ) / s1 := by
      have k : δ * ((s1 : ℝ) / S) * (S / s1) ≤ (E : ℝ) / S * (S / s1) := by gcongr
      have e1 : δ * ((s1 : ℝ) / S) * (S / s1) = δ := by field_simp
      have e2 : (E : ℝ) / S * (S / s1) = (E : ℝ) / s1 := by field_simp
      linarith
    push_cast at f2 ⊢
    rw [le_div_iff₀ hS]
    have : (E : ℝ) / s1 * S = (E : ℝ) * S / s1 := by ring
    nlinarith
  unfold sqrtRad
  split_ifs with hm
  · rcases min_choice (E * S / s1 + 1) (E * S / (2 * m - (E * S / s1 + 1)) + 1) with h | h <;>
      rw [h]
    · exact hr1
    · have hk := h2 _ hr1
      have hm' : (0 : ℝ) < ((2 * m - (E * S / s1 + 1) : ℤ) : ℝ) := by exact_mod_cast hm
      obtain ⟨-, f2⟩ := fdiv_bounds (E * S) (2 * m - (E * S / s1 + 1)) hm
      set M : ℝ := ((2 * m - (E * S / s1 + 1) : ℤ) : ℝ)
      have : δ ≤ (E : ℝ) / M := by
        have k : δ * (M / S) * (S / M) ≤ (E : ℝ) / S * (S / M) := by gcongr
        have e1 : δ * (M / S) * (S / M) = δ := by field_simp
        have e2 : (E : ℝ) / S * (S / M) = (E : ℝ) / M := by field_simp
        linarith
      rw [Int.cast_add, Int.cast_one, le_div_iff₀ hS]
      rw [Int.cast_mul] at f2
      have : (E : ℝ) / M * S = (E : ℝ) * S / M := by ring
      nlinarith
  · exact hr1

lemma mem_sqrtB {z : ℂ} {q y : CBall} (hz : Mem z q) {s : ℤ × ℤ} (h : sqrtB q s = some y) :
    Mem (z ^ (1 / 2 : ℂ)) y := by
  unfold sqrtB at h
  split_ifs at h with hs
  cases h
  have hS := S_pos
  set σ := (ptB s.1 s.2).c with hσ
  set e := add (mul (ptB s.1 s.2) (ptB s.1 s.2)) (neg q)
  set E := nab e.re + nab e.im + e.rad
  have he : Mem (σ * σ + -z) e := mem_add (mem_mul (mem_ptB _ _) (mem_ptB _ _)) (mem_neg hz)
  have hE : ‖σ * σ + -z‖ ≤ (E : ℝ) / S := absLe_spec he (by simp [absLe, E])
  set T := z ^ (1 / 2 : ℂ)
  have hT2 : T ^ 2 = z := half_cpow_sq z
  have hTre := half_cpow_re_nonneg z
  have hσre : σ.re = (s.1 : ℝ) / S := by simp [σ, ptB, c]
  have hsum : (s.1 : ℝ) / S ≤ ‖σ + T‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re, ← hσre]; linarith
  have hfac : ‖σ * σ + -z‖ = ‖T - σ‖ * ‖σ + T‖ := by
    have : (T - σ) * (σ + T) = -(σ * σ + -z) := by rw [← hT2]; ring
    rw [← norm_mul, this, norm_neg]
  unfold Mem
  have hc : (⟨s.1, s.2, sqrtRad E s.1 (normLo (ptB s.1 s.2))⟩ : CBall).c = σ := rfl
  rw [hc]
  refine sqrtRad_spec hs ?_ ?_
  · calc ‖T - σ‖ * ((s.1 : ℝ) / S) ≤ ‖T - σ‖ * ‖σ + T‖ := by gcongr
      _ ≤ _ := by rw [← hfac]; exact hE
  · intro r hr
    have hlo := normLo_le (ptB s.1 s.2)
    have k : ((2 * normLo (ptB s.1 s.2) - r : ℤ) : ℝ) / S ≤ ‖σ + T‖ := by
      have : ‖(2 : ℂ) * σ‖ ≤ ‖σ + T‖ + ‖T - σ‖ := by
        have := norm_add_le (σ + T) (-(T - σ))
        rw [norm_neg] at this
        convert this using 2; ring
      rw [norm_mul, Complex.norm_two] at this
      push_cast
      rw [sub_div, mul_div_assoc]
      linarith
    rcases le_or_gt ((2 * normLo (ptB s.1 s.2) - r : ℤ) : ℝ) 0 with hn | hn
    · have : ((2 * normLo (ptB s.1 s.2) - r : ℤ) : ℝ) / S ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hn hS.le
      have h0 : 0 ≤ (E : ℝ) / S := le_trans (norm_nonneg _) hE
      nlinarith [norm_nonneg (T - σ)]
    · calc ‖T - σ‖ * (((2 * normLo (ptB s.1 s.2) - r : ℤ) : ℝ) / S) ≤ ‖T - σ‖ * ‖σ + T‖ := by
            gcongr
        _ ≤ _ := by rw [← hfac]; exact hE

/-! ### Logarithms -/

/-- Newton steps `l ← l + w·e^{−l} − 1` on the centres (a candidate only). -/
def logNewton (w : CBall) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, l => l
  | n + 1, l =>
    match expA (ptB (-l.1) (-l.2)) with
    | none => l
    | some e =>
      let u := mul (ptB w.re w.im) (ptB e.re e.im)
      logNewton w n (l.1 + u.re - S, l.2 + u.im)

/-- A ball of `log z` for `z` in `w`, centred at `l` (`none` unless `|Im l| ≤ 2` and
`|z·e^{−l} − 1| ≤ 1/2` on the ball); radius `3E/2` for `E ≥ |z·e^{−l} − 1|`. -/
def logB (w : CBall) (l : ℤ × ℤ) : Option CBall :=
  (expA (ptB (-l.1) (-l.2))).bind fun e ↦
    if 2 * (nab (add (mul w e) (neg one)).re + nab (add (mul w e) (neg one)).im +
        (add (mul w e) (neg one)).rad) ≤ S ∧ nab l.2 ≤ 2 * S then
      some ⟨l.1, l.2, 3 * (nab (add (mul w e) (neg one)).re + nab (add (mul w e) (neg one)).im +
        (add (mul w e) (neg one)).rad) / 2 + 1⟩
    else none

lemma mem_logB {z : ℂ} {w y : CBall} (hz : Mem z w) {l : ℤ × ℤ} (h : logB w l = some y) :
    Mem (Complex.log z) y ∧ z ≠ 0 := by
  unfold logB at h
  have hS := S_pos
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  · split_ifs at h with hc
    cases h
    obtain ⟨hE2, hl2⟩ := hc
    set lc := (ptB l.1 l.2).c with hlc
    have hneg : (ptB (-l.1) (-l.2)).c = -lc := by
      apply Complex.ext <;> simp [lc, ptB, c, neg_div]
    have hem : Mem (cexp (-lc)) e := by
      have := mem_expA (mem_ptB (-l.1) (-l.2)) he
      rwa [hneg] at this
    set u := add (mul w e) (neg one)
    set E := nab u.re + nab u.im + u.rad
    have hu : Mem (z * cexp (-lc) + -1) u := mem_add (mem_mul hz hem) (mem_neg mem_one)
    set v := z * cexp (-lc) + -1 with hv
    have hvE : ‖v‖ ≤ (E : ℝ) / S := absLe_spec hu (by simp [absLe, E])
    have hEh : (E : ℝ) / S ≤ 1 / 2 := by
      rw [div_le_iff₀ hS]
      have : ((2 * E : ℤ) : ℝ) ≤ S := by exact_mod_cast hE2
      push_cast at this; linarith
    have hv2 : ‖v‖ ≤ 1 / 2 := hvE.trans hEh
    have hlog := Complex.norm_log_one_add_half_le_self hv2
    have hz0 : z ≠ 0 := by
      intro h0
      have : v = -1 := by rw [hv, h0]; simp
      rw [this, norm_neg, norm_one] at hv2
      norm_num at hv2
    have h1v : 1 + v = z * cexp (-lc) := by rw [hv]; ring
    have h1v0 : 1 + v ≠ 0 := by rw [h1v]; exact mul_ne_zero hz0 (Complex.exp_ne_zero _)
    have hexp : cexp (lc + Complex.log (1 + v)) = z := by
      rw [Complex.exp_add, Complex.exp_log h1v0, h1v, mul_comm z, ← mul_assoc,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    have hlcim : |lc.im| ≤ 2 := by
      have : lc.im = (l.2 : ℝ) / S := by simp [lc, ptB, c]
      rw [this, abs_div, abs_of_pos hS, div_le_iff₀ hS, ← nab_cast]
      have : ((nab l.2 : ℤ) : ℝ) ≤ ((2 * S : ℤ) : ℝ) := by exact_mod_cast hl2
      push_cast at this; linarith
    have hlim : |(Complex.log (1 + v)).im| ≤ 3 / 4 := by
      refine (Complex.abs_im_le_norm _).trans (hlog.trans ?_)
      linarith
    have hpi := Real.pi_gt_three
    have hx : Complex.log z = lc + Complex.log (1 + v) := by
      rw [← hexp, Complex.log_exp]
      · rw [add_im]; linarith [abs_le.1 hlcim, abs_le.1 hlim]
      · rw [add_im]; linarith [abs_le.1 hlcim, abs_le.1 hlim]
    refine ⟨?_, hz0⟩
    unfold Mem
    have hc : (⟨l.1, l.2, 3 * E / 2 + 1⟩ : CBall).c = lc := rfl
    rw [hc, hx, add_sub_cancel_left]
    refine hlog.trans ?_
    obtain ⟨-, f2⟩ := fdiv_bounds (3 * E) 2 (by norm_num)
    push_cast at f2 ⊢
    rw [le_div_iff₀ hS]
    have : ‖v‖ * S ≤ E := by rwa [le_div_iff₀ hS] at hvE
    nlinarith [norm_nonneg v]

/-! ### Exponentials of wide balls -/

/-- `e^z` on a ball as `e^c·e^h` (centre `c`, `|h| ≤ rad`): much tighter than `expA` on wide
balls. -/
def expC (x : CBall) : Option CBall :=
  (expA (ptB x.re x.im)).bind fun a ↦ (expA ⟨0, 0, x.rad⟩).map fun b ↦ mul a b

lemma mem_expC {z : ℂ} {x y : CBall} (hz : Mem z x) (h : expC x = some y) : Mem (cexp z) y := by
  unfold expC at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 : Mem x.c (ptB x.re x.im) := by
    have : (ptB x.re x.im).c = x.c := rfl
    rw [← this]; exact mem_ptB _ _
  have h2 : Mem (z - x.c) ⟨0, 0, x.rad⟩ := by
    have e : (⟨0, 0, x.rad⟩ : CBall).c = 0 := by apply Complex.ext <;> simp [c]
    unfold Mem; rw [e, sub_zero]; exact hz
  have := mem_mul (mem_expA h1 ha) (mem_expA h2 hb)
  rwa [← Complex.exp_add, add_sub_cancel] at this

/-- `li2B` with the geometric tail at `ρ = |centre| + rad` (sharper than a fixed `ρ`). -/
def li2Bauto (e : CBall) (N : ℕ) : Option CBall := li2B e (normHi e + e.rad + 1) N

/-- `li2eB` with `expC` in place of `expA` and `li2Bauto` in place of `li2B`. -/
def li2eC (wB : CBall) (N : ℕ) : Option CBall :=
  if 0 ≤ wB.im - wB.rad then (expC (mulI wB)).bind fun e ↦ li2Bauto e N
  else if wB.im + wB.rad < 0 then
    (expC (neg (mulI wB))).bind fun e ↦ (li2Bauto e N).map fun L ↦ li2eReflB wB L
  else
    ((expC (mulI wB)).bind fun e ↦ li2Bauto e N).bind fun a ↦
      ((expC (neg (mulI wB))).bind fun e ↦ (li2Bauto e N).map fun L ↦ li2eReflB wB L).map
        fun b ↦ hull a b

lemma mem_li2eC_up {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : 0 ≤ w.im) {N : ℕ}
    (h : ((expC (mulI wB)).bind fun e ↦ li2Bauto e N) = some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hz := mem_expC (mem_mulI hw) he
  have hz1 : ‖cexp (I * w)‖ ≤ 1 := by
    rw [norm_exp_I_mul]; exact Real.exp_le_one_iff.2 (by linarith)
  simp only [li2e, him, ↓reduceIte]
  exact mem_li2B hz hz1 h

lemma mem_li2eC_dn {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : w.im < 0) {N : ℕ}
    (h : ((expC (neg (mulI wB))).bind fun e ↦ (li2Bauto e N).map fun L ↦ li2eReflB wB L) =
      some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hz := mem_expC (mem_neg (mem_mulI hw)) he
  have hz1 : ‖cexp (-(I * w))‖ ≤ 1 := by
    rw [norm_exp_neg_I_mul]; exact Real.exp_le_one_iff.2 him.le
  simp only [li2e, not_le.2 him, ↓reduceIte]
  exact mem_li2eReflB hw (mem_li2B hz hz1 hL)

theorem mem_li2eC {w : ℂ} {wB y : CBall} (hw : Mem w wB) {N : ℕ}
    (h : li2eC wB N = some y) : Mem (li2e w) y := by
  have hS := S_pos
  obtain ⟨hlo, hhi⟩ := im_bounds_of_mem hw
  unfold li2eC at h
  split_ifs at h with h1 h2
  · refine mem_li2eC_up hw ?_ h
    have : (0 : ℝ) ≤ ((wB.im - wB.rad : ℤ) : ℝ) := by exact_mod_cast h1
    exact (div_nonneg this hS.le).trans hlo
  · refine mem_li2eC_dn hw ?_ h
    have : ((wB.im + wB.rad : ℤ) : ℝ) < 0 := by exact_mod_cast h2
    exact hhi.trans_lt (div_neg_of_neg_of_pos this hS)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases le_or_gt 0 w.im with hi | hi
    · exact mem_hull_left (mem_li2eC_up hw hi ha) b
    · exact mem_hull_right a (mem_li2eC_dn hw hi hb)

end QSeries.Ball
