module

public import MockTheta.N74KG
public import QSeries.Ball.Series
public import QSeries.Ball.PowNorm
public import QSeries.Ball.Dilog
import Mathlib.Tactic

/-!
# Ball enclosures of `g₁`, `g₂` and of logarithms on the ray `α = 9/10` (Lemma P103 there)

A copy of `MockTheta.N74KBall` for the ray `arg x = ε = π/2 − 9/10` (`α = 9/10 = 0.9` in the
notation of v116): `s = sin ε = cos(9/10)` (`n77_l9_k_s`), `z = t̂ = e^{−9i/10}` (`n77_l9_k_z`, its
ball computed by `expB8`), `|z| = 1`, so `1/z = z̄`. The closed forms of `MockTheta.N74KG`,

  `g₁(b) = Re[(π²/6 − Li₂(e^{−bz}))·z̄]`,  `g₂(a) = Re[(−π²/12 − Li₂(−e^{−az}))·z̄]`,

are evaluated in the ball arithmetic of `QSeries.Ball` (scale `2⁶⁴`, checked by the kernel) at
points `n/U`, `U = 20480`: `e^{−(n/U)w}` as `(e^{−(n/(Uk))w})^k` (`n77_l9_k_eB`), `Li₂` by `N`
terms of its series and the geometric tail (`QSeries.Ball.serB`). The check
`n77_l9_k_inB (n77_l9_k_g1B n k N) lo hi` returns `true` only if the computed enclosure lies in
`[lo, hi]/S`; `n77_l9_k_g1B_spec` gives the real inequality. `n77_l9_k_IB` encloses
`∫₀^x D = (π²/6 − Li₂(e^{−sx}))/s` (with a ball of `1/s`). `n77_l9_k_Lok n L` checks
`s·(n/U)·e^{L/S} ≥ 1`, i.e. `−log(s·n/U) ≤ L/S` (`n77_l9_k_Lok_spec`).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball QSeries.Ball.CBall
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N74

/-- `s = cos(9/10) = sin ε` on the ray `arg x = ε = π/2 − 9/10` (`α = 9/10` in v116). -/
def n77_l9_k_s : ℝ := Real.cos (9 / 10)

/-- `z = t̂ = sin ε − i·cos ε = e^{−9i/10}`. -/
def n77_l9_k_z : ℂ := ⟨n77_l9_k_s, -Real.sin (9 / 10)⟩

lemma n77_l9_k_z_eq : n77_l9_k_z = cexp (I * (((-9 : ℤ) : ℂ) / ((10 : ℤ) : ℂ))) := by
  have e : I * (((-9 : ℤ) : ℂ) / ((10 : ℤ) : ℂ)) = ((-(9 / 10) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]; rfl

lemma n77_l9_k_s_pos : 0 < n77_l9_k_s := by
  unfold n77_l9_k_s
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
  linarith [Real.pi_gt_three]

lemma n77_l9_k_z_re : n77_l9_k_z.re = n77_l9_k_s := rfl

lemma n77_l9_k_sq : n77_l9_k_s ^ 2 + Real.sin (9 / 10) ^ 2 = 1 := by
  unfold n77_l9_k_s; rw [add_comm]; exact Real.sin_sq_add_cos_sq _

lemma n77_l9_k_inv_z : n77_l9_k_z⁻¹ = conj n77_l9_k_z := by
  have h : conj n77_l9_k_z * n77_l9_k_z = 1 := by
    apply Complex.ext <;> simp [n77_l9_k_z] <;> nlinarith [n77_l9_k_sq]
  have hz : n77_l9_k_z ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- The ball of `−9i/10`. -/
def n77_l9_k_X : CBall := mulI (ofRat (-9) 10)

/-- The ball of `z` (computed by `expB8`). -/
def n77_l9_k_zB : CBall := ⟨11466679998355661950, -14449831027947996710, 2844⟩

lemma n77_l9_k_zB_chk : (match expB8 n77_l9_k_X with
    | some T => T.re == n77_l9_k_zB.re && T.im == n77_l9_k_zB.im && T.rad == n77_l9_k_zB.rad
    | none => false) = true := by
  decide +kernel

lemma n77_l9_k_expB8_X : expB8 n77_l9_k_X = some n77_l9_k_zB := by
  have h := n77_l9_k_zB_chk
  revert h
  rcases expB8 n77_l9_k_X with _ | ⟨a, b, c⟩
  · simp
  · simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl

lemma n77_l9_k_mem_zB : Mem n77_l9_k_z n77_l9_k_zB := by
  rw [n77_l9_k_z_eq]
  exact mem_expB8 (mem_mulI (mem_ofRat (-9) (by norm_num))) n77_l9_k_expB8_X

/-- The real part on a ball. -/
lemma n77_l9_k_re_of_mem {w : ℂ} {T : CBall} (h : Mem w T) :
    ((T.re - T.rad : ℤ) : ℝ) / S ≤ w.re ∧ w.re ≤ ((T.re + T.rad : ℤ) : ℝ) / S := by
  unfold Mem at h
  have hS := S_pos
  have h1 := Complex.abs_re_le_norm (w - T.c)
  have h2 : (w - T.c).re = w.re - (T.re : ℝ) / S := by simp [c]
  rw [h2] at h1
  have h3 := h1.trans h
  rw [abs_le] at h3
  push_cast
  constructor
  · rw [sub_div]; linarith
  · rw [add_div]; linarith

/-- Lower bound of `s`, scaled by `S`. -/
def n77_l9_k_sLo : ℤ := 11466679998355661950 - 2844

/-- Upper bound of `s`, scaled by `S`. -/
def n77_l9_k_sHi : ℤ := 11466679998355661950 + 2844

lemma n77_l9_k_s_bounds :
    (n77_l9_k_sLo : ℝ) / S ≤ n77_l9_k_s ∧ n77_l9_k_s ≤ (n77_l9_k_sHi : ℝ) / S := by
  have h := n77_l9_k_re_of_mem n77_l9_k_mem_zB
  rw [n77_l9_k_z_re] at h
  exact h

/-- The ball of `s`. -/
def n77_l9_k_sB : CBall := ⟨11466679998355661950, 0, 2844⟩

lemma n77_l9_k_mem_sB : Mem (n77_l9_k_s : ℂ) n77_l9_k_sB := by
  have h := n77_l9_k_mem_zB
  unfold Mem at h ⊢
  have e : (n77_l9_k_s : ℂ) - n77_l9_k_sB.c = (((n77_l9_k_z - n77_l9_k_zB.c).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n77_l9_k_sB, n77_l9_k_zB, c, n77_l9_k_z]
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa [n77_l9_k_sB, n77_l9_k_zB] using h

/-- The ball of `1/s` (computed by `invB`). -/
def n77_l9_k_isB : CBall := ⟨29675753310438194298, 0, 7363⟩

lemma n77_l9_k_isB_chk : (match invB n77_l9_k_sB with
    | some T => T.re == n77_l9_k_isB.re && T.im == n77_l9_k_isB.im &&
        T.rad == n77_l9_k_isB.rad
    | none => false) = true := by
  decide +kernel

lemma n77_l9_k_mem_isB : Mem ((n77_l9_k_s : ℂ)⁻¹) n77_l9_k_isB := by
  have h := n77_l9_k_isB_chk
  have hi : invB n77_l9_k_sB = some n77_l9_k_isB := by
    revert h
    rcases invB n77_l9_k_sB with _ | ⟨a, b, c⟩
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  exact (mem_invB n77_l9_k_mem_sB hi).1

/-- `U = 20480`: the points of the tables are `n/U`. -/
def n77_l9_k_U : ℤ := 20480

lemma n77_l9_k_U_pos : 0 < n77_l9_k_U := by norm_num [n77_l9_k_U]

/-- The ball of `e^{−(n/U)w}` from a ball `X` of `w`: `(e^{−(n/(Uk))w})^k`. -/
def n77_l9_k_eB (X : CBall) (n : ℤ) (k : ℕ) : Option CBall :=
  (expB8 (mul (ofRat (-n) (n77_l9_k_U * k)) X)).map fun e ↦ powB e k

lemma n77_l9_k_mem_eB {w : ℂ} {X : CBall} (hX : Mem w X) {n : ℤ} {k : ℕ} (hk : 0 < k) {E : CBall}
    (h : n77_l9_k_eB X n k = some E) :
    Mem (cexp (-((((n : ℝ) / n77_l9_k_U : ℝ) : ℂ) * w))) E := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq : 0 < n77_l9_k_U * (k : ℤ) := mul_pos n77_l9_k_U_pos (by exact_mod_cast hk)
  have h1 := mem_expB8 (mem_mul (mem_ofRat (-n) hq) hX) he
  have h2 := mem_powB h1 k
  rw [← Complex.exp_nat_mul] at h2
  convert h2 using 2
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hU : (n77_l9_k_U : ℂ) ≠ 0 := by exact_mod_cast n77_l9_k_U_pos.ne'
  push_cast
  field_simp

/-- `Li_e(w)` on a ball `W` (`Li₂` for `e = 2`), `N` terms and the tail. -/
def n77_l9_k_serB (W : CBall) (N e : ℕ) : Option CBall := serB W (sqrtUp W + W.rad + 1) N e

lemma n77_l9_k_polylog_two (w : ℂ) : polylogSeries 2 w = Li2 w := rfl

/-- `π²/6` and `π²/12` as balls. -/
def n77_l9_k_P6 : CBall := divInt (mul piB piB) 6

/-- `π²/12`. -/
def n77_l9_k_P12 : CBall := divInt (mul piB piB) 12

lemma n77_l9_k_mem_P6 : Mem ((π : ℂ) ^ 2 / 6) n77_l9_k_P6 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 6) (by norm_num)
  rw [sq]; exact_mod_cast this

lemma n77_l9_k_mem_P12 : Mem ((π : ℂ) ^ 2 / 12) n77_l9_k_P12 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 12) (by norm_num)
  rw [sq]; exact_mod_cast this

lemma n77_l9_k_div_z (w : ℂ) : w / n77_l9_k_z = w * conj n77_l9_k_z := by
  rw [div_eq_mul_inv, n77_l9_k_inv_z]

/-! ### `g₁`, `g₂` -/

/-- The ball of `(π²/6 − Li₂(e^{−bz}))·z̄`, `b = n/U`. -/
def n77_l9_k_g1B (n : ℤ) (k N : ℕ) : Option CBall :=
  (n77_l9_k_eB n77_l9_k_zB n k).bind fun W ↦
    (n77_l9_k_serB W N 2).map fun L ↦ mul (add n77_l9_k_P6 (neg L)) (conjB n77_l9_k_zB)

/-- The ball of `(−π²/12 − Li₂(−e^{−az}))·z̄`, `a = n/U`. -/
def n77_l9_k_g2B (n : ℤ) (k N : ℕ) : Option CBall :=
  (n77_l9_k_eB n77_l9_k_zB n k).bind fun W ↦
    (n77_l9_k_serB (neg W) N 2).map fun L ↦ mul (add (neg n77_l9_k_P12) (neg L)) (conjB n77_l9_k_zB)

/-- The check `lo ≤ T.re − T.rad`, `T.re + T.rad ≤ hi`. -/
def n77_l9_k_inB (o : Option CBall) (lo hi : ℤ) : Bool :=
  match o with
  | some T => decide (lo ≤ T.re - T.rad ∧ T.re + T.rad ≤ hi)
  | none => false

lemma n77_l9_k_inB_spec {o : Option CBall} {lo hi : ℤ} (h : n77_l9_k_inB o lo hi = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : (lo : ℝ) / S ≤ w.re ∧ w.re ≤ (hi : ℝ) / S := by
  cases ho : o with
  | none => rw [ho] at h; simp [n77_l9_k_inB] at h
  | some T =>
    rw [ho] at h
    simp only [n77_l9_k_inB, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := n77_l9_k_re_of_mem (hw T ho)
    have hS := S_pos
    constructor
    · refine le_trans ?_ h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) hS.le
    · refine h2.trans ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) hS.le

theorem n77_l9_k_g1B_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n77_l9_k_inB (n77_l9_k_g1B n k N) lo hi = true) :
    (lo : ℝ) / S ≤ n74_k_g1 n77_l9_k_z ((n : ℝ) / n77_l9_k_U) ∧
      n74_k_g1 n77_l9_k_z ((n : ℝ) / n77_l9_k_U) ≤ (hi : ℝ) / S := by
  have hb : (0 : ℝ) ≤ (n : ℝ) / n77_l9_k_U :=
    div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n77_l9_k_U_pos.le)
  rw [n74_k_g1_eq (by rw [n77_l9_k_z_re]; exact n77_l9_k_s_pos) hb, n77_l9_k_div_z]
  refine n77_l9_k_inB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := n77_l9_k_mem_eB n77_l9_k_mem_zB (n := (n : ℤ)) hk hW
  have h2 := mem_serB_polylog h1 hL
  rw [n77_l9_k_polylog_two] at h2
  have h3 := mem_mul (mem_add n77_l9_k_mem_P6 (mem_neg h2)) (mem_conj n77_l9_k_mem_zB)
  convert h3 using 3

theorem n77_l9_k_g2B_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n77_l9_k_inB (n77_l9_k_g2B n k N) lo hi = true) :
    (lo : ℝ) / S ≤ n74_k_g2 n77_l9_k_z ((n : ℝ) / n77_l9_k_U) ∧
      n74_k_g2 n77_l9_k_z ((n : ℝ) / n77_l9_k_U) ≤ (hi : ℝ) / S := by
  have hb : (0 : ℝ) ≤ (n : ℝ) / n77_l9_k_U :=
    div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n77_l9_k_U_pos.le)
  rw [n74_k_g2_eq (by rw [n77_l9_k_z_re]; exact n77_l9_k_s_pos) hb, n77_l9_k_div_z]
  refine n77_l9_k_inB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := mem_neg (n77_l9_k_mem_eB n77_l9_k_mem_zB (n := (n : ℤ)) hk hW)
  have h2 := mem_serB_polylog h1 hL
  rw [n77_l9_k_polylog_two] at h2
  have h3 := mem_mul (mem_add (mem_neg n77_l9_k_mem_P12) (mem_neg h2)) (mem_conj n77_l9_k_mem_zB)
  convert h3 using 3

/-! ### `∫D` -/

/-- The ball of `(π²/6 − Li₂(e^{−sx}))/s`, `x = n/U`. -/
def n77_l9_k_IB (n : ℤ) (k N : ℕ) : Option CBall :=
  (n77_l9_k_eB n77_l9_k_sB n k).bind fun Y ↦
    (n77_l9_k_serB Y N 2).map fun L ↦ mul (add n77_l9_k_P6 (neg L)) n77_l9_k_isB

lemma n77_l9_k_exp_real (u : ℝ) :
    cexp (-((u : ℂ) * (n77_l9_k_s : ℂ))) = ((Real.exp (-(n77_l9_k_s * u)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf

theorem n77_l9_k_IB_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n77_l9_k_inB (n77_l9_k_IB n k N) lo hi = true) :
    ∫ u in (0 : ℝ)..((n : ℝ) / n77_l9_k_U), n74_k_D n77_l9_k_s u ≤ (hi : ℝ) / S := by
  set x : ℝ := (n : ℝ) / n77_l9_k_U
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n77_l9_k_U_pos.le)
  have hs := n77_l9_k_s_pos
  have hI : ∫ u in (0 : ℝ)..x, n74_k_D n77_l9_k_s u =
      (((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((x : ℂ) * (n77_l9_k_s : ℂ))))) *
        (n77_l9_k_s : ℂ)⁻¹).re := by
    rw [n74_k_intD_eq hs hx, n77_l9_k_exp_real]
    have hr := (n74_k_Li2_real (x := Real.exp (-(n77_l9_k_s * x))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith))).1
    have e : (n77_l9_k_s : ℂ)⁻¹ = ((1 / n77_l9_k_s : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.re_mul_ofReal]
    simp only [sub_re, div_re]
    norm_num [Complex.normSq, ← Complex.ofReal_pow]
    ring
  rw [hI]
  refine (n77_l9_k_inB_spec h fun T hT ↦ ?_).2
  obtain ⟨Y, hY, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := n77_l9_k_mem_eB n77_l9_k_mem_sB (n := (n : ℤ)) hk hY
  have h2 := mem_serB_polylog h1 hL
  rw [n77_l9_k_polylog_two] at h2
  exact mem_mul (mem_add n77_l9_k_mem_P6 (mem_neg h2)) n77_l9_k_mem_isB

/-! ### Logarithms -/

/-- The ball of `s·(n/U)·e^{L/S}`, with `e^{L/S} = (e^{L/(2S)})²`. -/
def n77_l9_k_LB (n L : ℤ) : Option CBall :=
  (expB8 (divInt ⟨L, 0, 0⟩ 2)).map fun E ↦ mul (mul n77_l9_k_sB (ofRat n n77_l9_k_U)) (mul E E)

/-- The check `T.re − T.rad ≥ S` (the real part is `≥ 1`). -/
def n77_l9_k_geB (o : Option CBall) : Bool :=
  match o with
  | some T => decide (S ≤ T.re - T.rad)
  | none => false

lemma n77_l9_k_geB_spec {o : Option CBall} (h : n77_l9_k_geB o = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : 1 ≤ w.re := by
  have hS := S_pos
  cases ho : o with
  | none => rw [ho] at h; simp [n77_l9_k_geB] at h
  | some T =>
    rw [ho] at h
    simp only [n77_l9_k_geB, decide_eq_true_eq] at h
    have h3 := (n77_l9_k_re_of_mem (hw T ho)).1
    refine le_trans ?_ h3
    have hc : ((S : ℤ) : ℝ) ≤ ((T.re - T.rad : ℤ) : ℝ) := Int.cast_le.2 h
    rw [le_div_iff₀ hS, one_mul]; exact hc

/-- The check `s·(n/U)·e^{L/S} ≥ 1`, i.e. `−log(s·n/U) ≤ L/S`. -/
def n77_l9_k_Lok (n L : ℤ) : Bool := n77_l9_k_geB (n77_l9_k_LB n L)

lemma n77_l9_k_mem_int (L : ℤ) : Mem ((L : ℂ) / (S : ℂ)) ⟨L, 0, 0⟩ := by
  unfold Mem
  have : (L : ℂ) / (S : ℂ) - (⟨L, 0, 0⟩ : CBall).c = 0 := by
    apply Complex.ext <;> simp [c]
  rw [this, norm_zero]; simp

theorem n77_l9_k_Lok_spec {n : ℕ} (hn : 0 < n) {L : ℤ} (h : n77_l9_k_Lok n L = true) :
    -Real.log (n77_l9_k_s * ((n : ℝ) / n77_l9_k_U)) ≤ (L : ℝ) / S := by
  set x : ℝ := n77_l9_k_s * ((n : ℝ) / n77_l9_k_U)
  have hx : 0 < x := mul_pos n77_l9_k_s_pos (div_pos (by exact_mod_cast hn)
    (by exact_mod_cast n77_l9_k_U_pos))
  have e : ((n77_l9_k_s : ℂ) * (((n : ℤ) : ℂ) / (n77_l9_k_U : ℂ)) * cexp ((L : ℂ) / (S : ℂ))) =
      ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ) := by
    simp only [x]; push_cast; ring
  have h4 := n77_l9_k_geB_spec h (w := ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ)) fun T hT ↦ by
    obtain ⟨E, hE, hTE⟩ := Option.map_eq_some_iff.1 hT
    have h0 := mem_expB8 (mem_divInt (n77_l9_k_mem_int L) (d := 2) (by norm_num)) hE
    have h1 := mem_mul h0 h0
    rw [← Complex.exp_add, ← two_mul] at h1
    have e2 : (2 : ℂ) * ((L : ℂ) / (S : ℂ) / ((2 : ℤ) : ℂ)) = (L : ℂ) / (S : ℂ) := by
      push_cast; ring
    rw [e2] at h1
    have h2 := mem_mul (mem_mul n77_l9_k_mem_sB (mem_ofRat (n : ℤ) n77_l9_k_U_pos)) h1
    rw [hTE, e] at h2
    exact h2
  rw [Complex.ofReal_re] at h4
  have h5 := Real.log_le_log one_pos h4
  rw [Real.log_one, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  linarith

end MockTheta.N77
