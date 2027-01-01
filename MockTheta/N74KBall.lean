module

public import MockTheta.N74KG
public import QSeries.Ball.Series
public import QSeries.Ball.PowNorm
import Mathlib.Tactic

/-!
# Ball enclosures of `g₁`, `g₂` and of logarithms on the ray `tan ε = ½` (for v122 Lemma P103)

On the ray `tan ε = ½`: `s = sin ε = 5^{−1/2}` (`n74_k_s`), `z = t̂ = (1 − 2i)/√5` (`n74_k_z`),
`|z| = 1`, so `1/z = z̄`. The closed forms of `MockTheta.N74KG`,

  `g₁(b) = Re[(π²/6 − Li₂(e^{−bz}))·z̄]`,  `g₂(a) = Re[(−π²/12 − Li₂(−e^{−az}))·z̄]`,

are evaluated in the ball arithmetic of `QSeries.Ball` (scale `2⁶⁴`, checked by the kernel) at
points `n/U`, `U = 20480`: `e^{−(n/U)w}` as `(e^{−(n/(Uk))w})^k` (`n74_k_eB`), `Li₂` by `N`
terms of its series and the geometric tail (`QSeries.Ball.serB`). The check
`n74_k_inB (n74_k_g1B n k N) lo hi` returns `true` only if the computed enclosure lies in
`[lo, hi]/S`; `n74_k_g1B_spec` gives the real inequality. `n74_k_IB` encloses
`∫₀^x D = 5s·(π²/6 − Li₂(e^{−sx}))`. `n74_k_Lok n L` checks
`s·(n/U)·e^{L/S} ≥ 1`, i.e. `−log(s·n/U) ≤ L/S` (`n74_k_Lok_spec`).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball QSeries.Ball.CBall
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N74

open MockTheta.V210

/-- `s = sin(arctan ½) = 5^{−1/2}`. -/
def n74_k_s : ℝ := 1 / √5

/-- `z = t̂ = sin ε − i·cos ε = (1 − 2i)/√5` on the ray `tan ε = ½`. -/
def n74_k_z : ℂ := ⟨n74_k_s, -2 * n74_k_s⟩

lemma n74_k_s_pos : 0 < n74_k_s := by unfold n74_k_s; positivity

lemma n74_k_z_re : n74_k_z.re = n74_k_s := rfl

lemma n74_k_s_sq : n74_k_s ^ 2 = 1 / 5 := by
  unfold n74_k_s; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma n74_k_inv_z : n74_k_z⁻¹ = conj n74_k_z := by
  have h : conj n74_k_z * n74_k_z = 1 := by
    apply Complex.ext <;> simp [n74_k_z] <;> nlinarith [n74_k_s_sq]
  have hz : n74_k_z ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- `⌊2⁶⁴/√5⌋`. -/
def n74_k_sR : ℤ := 8249634742471189717

lemma n74_k_s_bounds : (n74_k_sR : ℝ) / S ≤ n74_k_s ∧ n74_k_s ≤ ((n74_k_sR : ℝ) + 1) / S := by
  have hS := S_pos
  have h5 : 0 < √5 := by positivity
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold n74_k_s
  constructor
  · rw [div_le_div_iff₀ hS h5, one_mul]
    have h1 : ((n74_k_sR : ℝ) * √5) ^ 2 ≤ (S : ℝ) ^ 2 := by
      rw [mul_pow, hsq]; simp only [n74_k_sR, S]; norm_num
    exact (pow_le_pow_iff_left₀ (by simp only [n74_k_sR]; positivity) hS.le
      (by norm_num)).1 h1
  · rw [div_le_div_iff₀ h5 hS, one_mul]
    have h1 : (S : ℝ) ^ 2 ≤ (((n74_k_sR : ℝ) + 1) * √5) ^ 2 := by
      rw [mul_pow, hsq]; simp only [n74_k_sR, S]; norm_num
    exact (pow_le_pow_iff_left₀ hS.le (by simp only [n74_k_sR]; positivity)
      (by norm_num)).1 h1

/-- The ball of `s`. -/
def n74_k_sB : CBall := ⟨n74_k_sR, 0, 1⟩

/-- The ball of `z`. -/
def n74_k_zB : CBall := ⟨n74_k_sR, -2 * n74_k_sR, 3⟩

lemma n74_k_mem_sB : Mem (n74_k_s : ℂ) n74_k_sB := by
  obtain ⟨h1, h2⟩ := n74_k_s_bounds
  have hS := S_pos
  unfold Mem
  have : (n74_k_s : ℂ) - n74_k_sB.c = ((n74_k_s - n74_k_sR / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n74_k_sB, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [n74_k_sB, Int.cast_one]
  constructor
  · have : (0 : ℝ) ≤ n74_k_s - n74_k_sR / S := by linarith
    have : (0 : ℝ) ≤ 1 / S := by positivity
    linarith
  · rw [add_div] at h2; linarith

lemma n74_k_mem_zB : Mem n74_k_z n74_k_zB := by
  obtain ⟨h1, h2⟩ := n74_k_s_bounds
  have hS := S_pos
  unfold Mem
  set e : ℝ := n74_k_s - n74_k_sR / S
  have he0 : 0 ≤ e := by simp only [e]; linarith
  have he1 : e ≤ 1 / S := by simp only [e]; rw [add_div] at h2; linarith
  have : n74_k_z - n74_k_zB.c = ⟨e, -2 * e⟩ := by
    apply Complex.ext <;> simp [n74_k_z, n74_k_zB, c, e]; ring
  rw [this]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [n74_k_zB, Int.cast_ofNat, abs_of_nonneg he0, abs_mul, abs_neg,
    abs_two]
  have : (3 : ℝ) / S = 3 * (1 / S) := by ring
  linarith

/-- `U = 20480`: the points of the tables are `n/U`. -/
def n74_k_U : ℤ := 20480

lemma n74_k_U_pos : 0 < n74_k_U := by norm_num [n74_k_U]

/-- The ball of `e^{−(n/U)w}` from a ball `X` of `w`: `(e^{−(n/(Uk))w})^k`. -/
def n74_k_eB (X : CBall) (n : ℤ) (k : ℕ) : Option CBall :=
  (expB8 (mul (ofRat (-n) (n74_k_U * k)) X)).map fun e ↦ powB e k

lemma n74_k_mem_eB {w : ℂ} {X : CBall} (hX : Mem w X) {n : ℤ} {k : ℕ} (hk : 0 < k) {E : CBall}
    (h : n74_k_eB X n k = some E) :
    Mem (cexp (-((((n : ℝ) / n74_k_U : ℝ) : ℂ) * w))) E := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq : 0 < n74_k_U * (k : ℤ) := mul_pos n74_k_U_pos (by exact_mod_cast hk)
  have h1 := mem_expB8 (mem_mul (mem_ofRat (-n) hq) hX) he
  have h2 := mem_powB h1 k
  rw [← Complex.exp_nat_mul] at h2
  convert h2 using 2
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hU : (n74_k_U : ℂ) ≠ 0 := by exact_mod_cast n74_k_U_pos.ne'
  push_cast
  field_simp

/-- `Li_e(w)` on a ball `W` (`Li₂` for `e = 2`), `N` terms and the tail. -/
def n74_k_serB (W : CBall) (N e : ℕ) : Option CBall := serB W (sqrtUp W + W.rad + 1) N e

lemma n74_k_polylog_two (w : ℂ) : polylogSeries 2 w = Li2 w := rfl

/-- `π²/6` and `π²/12` as balls. -/
def n74_k_P6 : CBall := divInt (mul piB piB) 6

/-- `π²/12`. -/
def n74_k_P12 : CBall := divInt (mul piB piB) 12

lemma n74_k_mem_P6 : Mem ((π : ℂ) ^ 2 / 6) n74_k_P6 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 6) (by norm_num)
  rw [sq]; exact_mod_cast this

lemma n74_k_mem_P12 : Mem ((π : ℂ) ^ 2 / 12) n74_k_P12 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 12) (by norm_num)
  rw [sq]; exact_mod_cast this

/-- The real part on a ball. -/
lemma n74_k_re_of_mem {w : ℂ} {T : CBall} (h : Mem w T) :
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

lemma n74_k_div_z (w : ℂ) : w / n74_k_z = w * conj n74_k_z := by
  rw [div_eq_mul_inv, n74_k_inv_z]

/-! ### `g₁`, `g₂` -/

/-- The ball of `(π²/6 − Li₂(e^{−bz}))·z̄`, `b = n/U`. -/
def n74_k_g1B (n : ℤ) (k N : ℕ) : Option CBall :=
  (n74_k_eB n74_k_zB n k).bind fun W ↦
    (n74_k_serB W N 2).map fun L ↦ mul (add n74_k_P6 (neg L)) (conjB n74_k_zB)

/-- The ball of `(−π²/12 − Li₂(−e^{−az}))·z̄`, `a = n/U`. -/
def n74_k_g2B (n : ℤ) (k N : ℕ) : Option CBall :=
  (n74_k_eB n74_k_zB n k).bind fun W ↦
    (n74_k_serB (neg W) N 2).map fun L ↦ mul (add (neg n74_k_P12) (neg L)) (conjB n74_k_zB)

/-- The check `lo ≤ T.re − T.rad`, `T.re + T.rad ≤ hi`. -/
def n74_k_inB (o : Option CBall) (lo hi : ℤ) : Bool :=
  match o with
  | some T => decide (lo ≤ T.re - T.rad ∧ T.re + T.rad ≤ hi)
  | none => false

lemma n74_k_inB_spec {o : Option CBall} {lo hi : ℤ} (h : n74_k_inB o lo hi = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : (lo : ℝ) / S ≤ w.re ∧ w.re ≤ (hi : ℝ) / S := by
  cases ho : o with
  | none => rw [ho] at h; simp [n74_k_inB] at h
  | some T =>
    rw [ho] at h
    simp only [n74_k_inB, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := n74_k_re_of_mem (hw T ho)
    have hS := S_pos
    constructor
    · refine le_trans ?_ h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) hS.le
    · refine h2.trans ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) hS.le

theorem n74_k_g1B_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n74_k_inB (n74_k_g1B n k N) lo hi = true) :
    (lo : ℝ) / S ≤ n74_k_g1 n74_k_z ((n : ℝ) / n74_k_U) ∧
      n74_k_g1 n74_k_z ((n : ℝ) / n74_k_U) ≤ (hi : ℝ) / S := by
  have hb : (0 : ℝ) ≤ (n : ℝ) / n74_k_U :=
    div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n74_k_U_pos.le)
  rw [n74_k_g1_eq (by rw [n74_k_z_re]; exact n74_k_s_pos) hb, n74_k_div_z]
  refine n74_k_inB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := n74_k_mem_eB n74_k_mem_zB (n := (n : ℤ)) hk hW
  have h2 := mem_serB_polylog h1 hL
  rw [n74_k_polylog_two] at h2
  have h3 := mem_mul (mem_add n74_k_mem_P6 (mem_neg h2)) (mem_conj n74_k_mem_zB)
  convert h3 using 3

theorem n74_k_g2B_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n74_k_inB (n74_k_g2B n k N) lo hi = true) :
    (lo : ℝ) / S ≤ n74_k_g2 n74_k_z ((n : ℝ) / n74_k_U) ∧
      n74_k_g2 n74_k_z ((n : ℝ) / n74_k_U) ≤ (hi : ℝ) / S := by
  have hb : (0 : ℝ) ≤ (n : ℝ) / n74_k_U :=
    div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n74_k_U_pos.le)
  rw [n74_k_g2_eq (by rw [n74_k_z_re]; exact n74_k_s_pos) hb, n74_k_div_z]
  refine n74_k_inB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := mem_neg (n74_k_mem_eB n74_k_mem_zB (n := (n : ℤ)) hk hW)
  have h2 := mem_serB_polylog h1 hL
  rw [n74_k_polylog_two] at h2
  have h3 := mem_mul (mem_add (mem_neg n74_k_mem_P12) (mem_neg h2)) (mem_conj n74_k_mem_zB)
  convert h3 using 3

/-! ### `∫D` -/

/-- The ball of `5s·(π²/6 − Li₂(e^{−sx}))`, `x = n/U`. -/
def n74_k_IB (n : ℤ) (k N : ℕ) : Option CBall :=
  (n74_k_eB n74_k_sB n k).bind fun Y ↦
    (n74_k_serB Y N 2).map fun L ↦ mul (add n74_k_P6 (neg L)) (mul (ofRat 5 1) n74_k_sB)

lemma n74_k_exp_real (u : ℝ) :
    cexp (-((u : ℂ) * (n74_k_s : ℂ))) = ((Real.exp (-(n74_k_s * u)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf

theorem n74_k_IB_spec {n : ℕ} {k N : ℕ} (hk : 0 < k) {lo hi : ℤ}
    (h : n74_k_inB (n74_k_IB n k N) lo hi = true) :
    ∫ u in (0 : ℝ)..((n : ℝ) / n74_k_U), n74_k_D n74_k_s u ≤ (hi : ℝ) / S := by
  set x : ℝ := (n : ℝ) / n74_k_U
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n74_k_U_pos.le)
  have hs := n74_k_s_pos
  have hinv : 1 / n74_k_s = 5 * n74_k_s := by
    have := n74_k_s_sq; field_simp; nlinarith
  have hI : ∫ u in (0 : ℝ)..x, n74_k_D n74_k_s u =
      (((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((x : ℂ) * (n74_k_s : ℂ))))) *
        (((5 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (n74_k_s : ℂ))).re := by
    rw [n74_k_intD_eq hs hx, n74_k_exp_real]
    have hr := (n74_k_Li2_real (x := Real.exp (-(n74_k_s * x))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith))).1
    have e : ((5 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (n74_k_s : ℂ) = ((5 * n74_k_s : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.re_mul_ofReal]
    simp only [sub_re, div_re]
    rw [← hinv]
    norm_num [Complex.normSq, ← Complex.ofReal_pow]
    ring
  rw [hI]
  refine (n74_k_inB_spec h fun T hT ↦ ?_).2
  obtain ⟨Y, hY, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := n74_k_mem_eB n74_k_mem_sB (n := (n : ℤ)) hk hY
  have h2 := mem_serB_polylog h1 hL
  rw [n74_k_polylog_two] at h2
  exact mem_mul (mem_add n74_k_mem_P6 (mem_neg h2)) (mem_mul (mem_ofRat 5 one_pos) n74_k_mem_sB)

/-! ### Logarithms -/

/-- The ball of `s·(n/U)·e^{L/S}`, with `e^{L/S} = (e^{L/(2S)})²`. -/
def n74_k_LB (n L : ℤ) : Option CBall :=
  (expB8 (divInt ⟨L, 0, 0⟩ 2)).map fun E ↦ mul (mul n74_k_sB (ofRat n n74_k_U)) (mul E E)

/-- The check `T.re − T.rad ≥ S` (the real part is `≥ 1`). -/
def n74_k_geB (o : Option CBall) : Bool :=
  match o with
  | some T => decide (S ≤ T.re - T.rad)
  | none => false

lemma n74_k_geB_spec {o : Option CBall} (h : n74_k_geB o = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : 1 ≤ w.re := by
  have hS := S_pos
  cases ho : o with
  | none => rw [ho] at h; simp [n74_k_geB] at h
  | some T =>
    rw [ho] at h
    simp only [n74_k_geB, decide_eq_true_eq] at h
    have h3 := (n74_k_re_of_mem (hw T ho)).1
    refine le_trans ?_ h3
    have hc : ((S : ℤ) : ℝ) ≤ ((T.re - T.rad : ℤ) : ℝ) := Int.cast_le.2 h
    rw [le_div_iff₀ hS, one_mul]; exact hc

/-- The check `s·(n/U)·e^{L/S} ≥ 1`, i.e. `−log(s·n/U) ≤ L/S`. -/
def n74_k_Lok (n L : ℤ) : Bool := n74_k_geB (n74_k_LB n L)

lemma n74_k_mem_int (L : ℤ) : Mem ((L : ℂ) / (S : ℂ)) ⟨L, 0, 0⟩ := by
  unfold Mem
  have : (L : ℂ) / (S : ℂ) - (⟨L, 0, 0⟩ : CBall).c = 0 := by
    apply Complex.ext <;> simp [c]
  rw [this, norm_zero]; simp

theorem n74_k_Lok_spec {n : ℕ} (hn : 0 < n) {L : ℤ} (h : n74_k_Lok n L = true) :
    -Real.log (n74_k_s * ((n : ℝ) / n74_k_U)) ≤ (L : ℝ) / S := by
  set x : ℝ := n74_k_s * ((n : ℝ) / n74_k_U)
  have hx : 0 < x := mul_pos n74_k_s_pos (div_pos (by exact_mod_cast hn)
    (by exact_mod_cast n74_k_U_pos))
  have e : ((n74_k_s : ℂ) * (((n : ℤ) : ℂ) / (n74_k_U : ℂ)) * cexp ((L : ℂ) / (S : ℂ))) =
      ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ) := by
    simp only [x]; push_cast; ring
  have h4 := n74_k_geB_spec h (w := ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ)) fun T hT ↦ by
    obtain ⟨E, hE, hTE⟩ := Option.map_eq_some_iff.1 hT
    have h0 := mem_expB8 (mem_divInt (n74_k_mem_int L) (d := 2) (by norm_num)) hE
    have h1 := mem_mul h0 h0
    rw [← Complex.exp_add, ← two_mul] at h1
    have e2 : (2 : ℂ) * ((L : ℂ) / (S : ℂ) / ((2 : ℤ) : ℂ)) = (L : ℂ) / (S : ℂ) := by
      push_cast; ring
    rw [e2] at h1
    have h2 := mem_mul (mem_mul n74_k_mem_sB (mem_ofRat (n : ℤ) n74_k_U_pos)) h1
    rw [hTE, e] at h2
    exact h2
  rw [Complex.ofReal_re] at h4
  have h5 := Real.log_le_log one_pos h4
  rw [Real.log_one, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  linarith

end MockTheta.N74
