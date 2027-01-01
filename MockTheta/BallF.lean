module

public import MockTheta.Ball
import Mathlib.Tactic

/-!
# Ball arithmetic for `f = A₀ − Φ` and `f′` on balls

Extends `MockTheta/Ball.lean`: the series `Σ z^{j+1}/(j+1)^e` with its geometric tail (`e = 2`
for `Li₂`, `e = 1` for `−log(1 − z)`), `f(w) = A₀ − Φ(w)` and `f′(w) = w + (i/2)·log(1 − e^{iw})`
for `w` in a ball, polynomials, `i·z`, `z̄`, rationals, `u₀ = i·log φ`.
-/

@[expose] public section

open Complex Finset

namespace MockTheta.Ball

open B

/-! ### Small operations -/

def mulI (x : B) : B := ⟨-x.im, x.re, x.rad⟩

lemma mem_mulI {z : ℂ} {x : B} (hz : Mem z x) : Mem (I * z) (mulI x) := by
  unfold Mem at *
  have hc : (mulI x).c = I * x.c := by apply Complex.ext <;> simp [mulI, c, neg_div]
  rw [hc, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  simpa [mulI] using hz

def conjB (x : B) : B := ⟨x.re, -x.im, x.rad⟩

lemma mem_conj {z : ℂ} {x : B} (hz : Mem z x) : Mem ((starRingEnd ℂ) z) (conjB x) := by
  unfold Mem at *
  have hc : (conjB x).c = (starRingEnd ℂ) x.c := by
    apply Complex.ext <;> simp [conjB, c, neg_div]
  rw [hc, ← map_sub, Complex.norm_conj]
  simpa [conjB] using hz

/-- The rational `p/q` (`q > 0`). -/
def ofRat (p q : ℤ) : B := ⟨p * S / q, 0, 1⟩

lemma mem_ofRat (p : ℤ) {q : ℤ} (hq : 0 < q) : Mem ((p : ℂ) / q) (ofRat p q) := by
  unfold Mem
  have hS := S_pos
  obtain ⟨h1, h2⟩ := fdiv_bounds (p * S) q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (p : ℂ) / q - (ofRat p q).c = (((p : ℝ) / q - ((p * S / q : ℤ) : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ofRat, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have e : (p : ℝ) / q = ((p * S : ℤ) : ℝ) / q / S := by push_cast; field_simp
  rw [e]
  simp only [ofRat, Int.cast_one]
  constructor
  · rw [← sub_div, le_div_iff₀ hS]
    have : -(1 / (S : ℝ)) * S = -1 := by field_simp
    linarith
  · rw [← sub_div, div_le_div_iff_of_pos_right hS]; linarith

/-! ### Series `Σ z^{j+1}/(j+1)^e` -/

/-- One step of `serT`. -/
def serStep (x : B) (k : ℤ) (e : ℕ) (m : ℕ) (p : B × B) : B × B :=
  (mulG p.1 x (nab p.1.re + nab p.1.im) k, add p.2 (divInt p.1 (((m : ℤ) + 1) ^ e)))

/-- `(z^{m+1}, Σ_{j<m} z^{j+1}/(j+1)^e)` as balls. -/
def serT (x : B) (k : ℤ) (e : ℕ) : ℕ → B × B
  | 0 => (x, zero)
  | m + 1 => serStep x k e m (serT x k e m)

lemma serT_succ (x : B) (k : ℤ) (e m : ℕ) :
    serT x k e (m + 1) = serStep x k e m (serT x k e m) := rfl

lemma mem_serT {z : ℂ} {x : B} (hz : Mem z x) {k : ℤ} (hk : ‖x.c‖ ≤ (k : ℝ) / S) (e m : ℕ) :
    Mem (z ^ (m + 1)) (serT x k e m).1 ∧
      Mem (∑ j ∈ range m, z ^ (j + 1) / ((j : ℂ) + 1) ^ e) (serT x k e m).2 := by
  induction m with
  | zero => exact ⟨by simpa [serT] using hz, by simpa [serT] using mem_zero⟩
  | succ m ih =>
    rw [serT_succ]
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact mem_mulG ih.1 hz (norm_c_le _) hk
    · rw [sum_range_succ]
      have := mem_divInt ih.1 (d := ((m : ℤ) + 1) ^ e) (by positivity)
      push_cast at this
      exact mem_add ih.2 this

lemma ser_tail {a : ℕ → ℂ} {L : ℂ} (h : HasSum a L) {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb : ∀ j, ‖a j‖ ≤ ρ ^ (j + 1)) (N : ℕ) :
    ‖L - ∑ j ∈ range N, a j‖ ≤ ρ ^ (N + 1) / (1 - ρ) := by
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one h0 hρ).mul_left (ρ ^ (N + 1))
  refine (tsum_of_norm_bounded hg fun i ↦ ?_).trans (le_of_eq (by ring))
  refine (hb _).trans (le_of_eq ?_)
  ring

lemma norm_ser_term_le (z : ℂ) (e j : ℕ) : ‖z ^ (j + 1) / ((j : ℂ) + 1) ^ e‖ ≤ ‖z‖ ^ (j + 1) := by
  rw [norm_div, norm_pow, norm_pow]
  have h1 : 1 ≤ ‖(j : ℂ) + 1‖ := by
    rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos _
  exact div_le_self (by positivity) (one_le_pow₀ h1)

/-- `Σ_{j≥0} z^{j+1}/(j+1)^e` on a ball inside `‖z‖ ≤ ρ/S < 1`: `N` terms and the tail. -/
def serB (x : B) (ρ : ℤ) (N e : ℕ) : Option B :=
  if 0 ≤ x.rad ∧ x.rad ≤ ρ ∧ ρ < S ∧ x.re ^ 2 + x.im ^ 2 ≤ (ρ - x.rad) ^ 2 then
    some ⟨(serT x (ρ - x.rad) e N).2.re, (serT x (ρ - x.rad) e N).2.im,
      (serT x (ρ - x.rad) e N).2.rad + powUp ρ (N + 1) * S / (S - ρ) + 1⟩
  else none

lemma mem_serB {z : ℂ} {x y : B} (hz : Mem z x) {ρ : ℤ} {N e : ℕ} {L : ℂ}
    (hL : ‖z‖ < 1 → HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1) ^ e) L)
    (h : serB x ρ N e = some y) : Mem L y := by
  unfold serB at h
  split_ifs at h with hc
  cases h
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρ0 : 0 ≤ ρ := hr0.trans hr1
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
  have hcn : ‖x.c‖ ≤ ((ρ - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((ρ - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((ρ - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr3
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have hzn : ‖z‖ ≤ (ρ : ℝ) / S := by
    have := norm_add_le (z - x.c) x.c
    rw [sub_add_cancel] at this
    unfold Mem at hz
    have e : ((ρ - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = (ρ : ℝ) / S := by
      push_cast; ring
    linarith
  have hρ1 : (ρ : ℝ) / S < 1 := by rw [div_lt_one hS]; exact hρS
  have ht := ser_tail (hL (hzn.trans_lt hρ1)) (by positivity) hρ1
    (fun j ↦ (norm_ser_term_le z e j).trans (pow_le_pow_left₀ (norm_nonneg _) hzn _)) N
  have hp := powUp_ge hρ0 (N + 1)
  have hd : (0 : ℤ) < S - ρ := by omega
  obtain ⟨-, hq⟩ := fdiv_bounds (powUp ρ (N + 1) * S) (S - ρ) hd
  have htail : ((ρ : ℝ) / S) ^ (N + 1) / (1 - ρ / S) ≤
      (((powUp ρ (N + 1) * S / (S - ρ) : ℤ) : ℝ) + 1) / S := by
    have hd' : (0 : ℝ) < S - ρ := by linarith
    calc ((ρ : ℝ) / S) ^ (N + 1) / (1 - ρ / S) ≤ (powUp ρ (N + 1) : ℝ) / S / (1 - ρ / S) := by
          gcongr
      _ = ((powUp ρ (N + 1) * S : ℤ) : ℝ) / ((S - ρ : ℤ) : ℝ) / S := by
          push_cast; field_simp
      _ ≤ _ := by gcongr
  have hT := (mem_serT hz (by exact_mod_cast hcn) e N).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖L - (serT x (ρ - x.rad) e N).2.c‖ ≤
        ‖L - ∑ j ∈ range N, z ^ (j + 1) / ((j : ℂ) + 1) ^ e‖ +
        ‖∑ j ∈ range N, z ^ (j + 1) / ((j : ℂ) + 1) ^ e - (serT x (ρ - x.rad) e N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((powUp ρ (N + 1) * S / (S - ρ) : ℤ) : ℝ) + 1) / S +
          ((serT x (ρ - x.rad) e N).2.rad : ℝ) / S :=
        add_le_add (ht.trans htail) hT
    _ = _ := by push_cast; ring

/-! ### `f` and `f′` on a ball -/

/-- `f(w) = A₀ − Φ(w)` for `w` in the ball `x`. -/
def fBall (x : B) (ρ : ℤ) (N : ℕ) : Option B :=
  (expB8 (mulI x)).bind fun e ↦ (serB e ρ N 2).map fun L ↦
    add (add A0B (divInt (mul x x) 2)) (neg (divInt L 2))

lemma mem_fBall {w : ℂ} {x y : B} (hw : Mem w x) {ρ : ℤ} {N : ℕ} (h : fBall x ρ N = some y) :
    Mem ((V210.A0 : ℂ) - V210.Phi w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hE := mem_expB8 (mem_mulI hw) he
  have hLi := mem_serB hE (fun h1 ↦ (V210.summable_Li2 h1).hasSum) hL
  have := mem_add (mem_add mem_A0 (mem_divInt (mem_mul hw hw) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLi (d := 2) (by norm_num)))
  convert this using 1
  simp only [V210.Phi, V210.Li2]
  push_cast
  ring

/-- `f′(w) = w + (i/2)·log(1 − e^{iw})`. -/
noncomputable def fD (w : ℂ) : ℂ := w + I / 2 * Complex.log (1 - cexp (I * w))

/-- `f′(w)` for `w` in the ball `x`. -/
def fDBall (x : B) (ρ : ℤ) (N : ℕ) : Option B :=
  (expB8 (mulI x)).bind fun e ↦ (serB e ρ N 1).map fun L ↦ add x (neg (divInt (mulI L) 2))

lemma mem_fDBall {w : ℂ} {x y : B} (hw : Mem w x) {ρ : ℤ} {N : ℕ} (h : fDBall x ρ N = some y) :
    Mem (fD w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hE := mem_expB8 (mem_mulI hw) he
  have hLg := mem_serB hE (L := -Complex.log (1 - cexp (I * w)))
    (fun h1 ↦ by simpa using Complex.hasSum_taylorSeries_neg_log' h1) hL
  have := mem_add hw (mem_neg (mem_divInt (mem_mulI hLg) (d := 2) (by norm_num)))
  convert this using 1
  simp only [fD]
  push_cast
  ring

/-! ### Polynomials -/

/-- `c₀ + c₁s + ⋯` by Horner's rule. -/
noncomputable def polyC (cs : List ℂ) (s : ℂ) : ℂ := cs.foldr (fun c acc ↦ c + acc * s) 0

def polyB (cs : List B) (x : B) : B := cs.foldr (fun c acc ↦ add c (mul acc x)) zero

lemma mem_polyB {z : ℂ} {x : B} (hz : Mem z x) (cs : List B) (hc : ∀ c ∈ cs, 0 ≤ c.rad) :
    Mem (polyC (cs.map B.c) z) (polyB cs x) := by
  induction cs with
  | nil => simpa [polyC, polyB] using mem_zero
  | cons a cs ih =>
    simp only [polyC, polyB, List.map_cons, List.foldr_cons] at ih ⊢
    have ha : Mem a.c a := by
      unfold Mem; rw [sub_self, norm_zero]
      exact div_nonneg (by exact_mod_cast hc a (by simp)) S_pos.le
    exact mem_add ha (mem_mul (ih fun c h ↦ hc c (by simp [h])) hz)

end MockTheta.Ball
