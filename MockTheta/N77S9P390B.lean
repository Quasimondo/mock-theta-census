module

public import MockTheta.N74KG
public import QSeries.Ball.Series
public import QSeries.Ball.PowNorm
public import QSeries.Ball.Dilog
import Mathlib.Tactic

/-!
# Ball enclosures of `g₁`, `g₂`, `D`, `∫D` uniformly on a ball of `z` (v281 Lemma P390)

The tables of `MockTheta.N77K9KBall` for a single ray, made uniform in the direction: for a ball
`zB` containing `z` with `|z| = 1` and `Re z > 0` (in v281, `z = t̂ = sin ε − i·cos ε` for all `ε`
of a band), the closed forms of `MockTheta.N74KG`,

  `g₁(b) = Re[(π²/6 − Li₂(e^{−bz}))·z̄]`,  `g₂(a) = Re[(−π²/12 − Li₂(−e^{−az}))·z̄]`,

are evaluated in the ball arithmetic of `QSeries.Ball` at the points `n/U`, `U = 20480`, and the
upper end of the enclosure is compared with a claimed bound (`n77_s9_g1B_spec`,
`n77_s9_g2B_spec`). For a lower bound `σ = sN/S` of `Re z`: `n77_s9_Lok_spec` certifies
`−log(σ·n/U) ≤ L/S`, and `n77_s9_IB_spec` bounds `∫₀^h D(σ, u) du = (π²/6 − Li₂(e^{−σh}))/σ`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball QSeries.Ball.CBall
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N74

/-- `U = 20480`: the points of the tables are `n/U`. -/
def n77_s9_U : ℤ := 20480

lemma n77_s9_U_pos : 0 < n77_s9_U := by norm_num [n77_s9_U]

/-- `x = n/U` as a real. -/
def n77_s9_pt (n : ℕ) : ℝ := (n : ℝ) / n77_s9_U

/-- The ball of `e^{−(n/U)w}` from a ball `X` of `w`: `(e^{−(n/(Uk))w})^k`. -/
def n77_s9_eB (X : CBall) (n : ℤ) (k : ℕ) : Option CBall :=
  (expB8 (mul (ofRat (-n) (n77_s9_U * k)) X)).map fun e ↦ powB e k

lemma n77_s9_mem_eB {w : ℂ} {X : CBall} (hX : Mem w X) {n : ℤ} {k : ℕ} (hk : 0 < k) {E : CBall}
    (h : n77_s9_eB X n k = some E) :
    Mem (cexp (-((((n : ℝ) / n77_s9_U : ℝ) : ℂ) * w))) E := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq : 0 < n77_s9_U * (k : ℤ) := mul_pos n77_s9_U_pos (by exact_mod_cast hk)
  have h1 := mem_expB8 (mem_mul (mem_ofRat (-n) hq) hX) he
  have h2 := mem_powB h1 k
  rw [← Complex.exp_nat_mul] at h2
  convert h2 using 2
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hU : (n77_s9_U : ℂ) ≠ 0 := by exact_mod_cast n77_s9_U_pos.ne'
  push_cast
  field_simp

/-- `Li_e(w)` on a ball `W`, `N` terms and the geometric tail. -/
def n77_s9_serB (W : CBall) (N e : ℕ) : Option CBall := serB W (sqrtUp W + W.rad + 1) N e

lemma n77_s9_polylog_two (w : ℂ) : polylogSeries 2 w = Li2 w := rfl

/-- `π²/6` as a ball. -/
def n77_s9_P6 : CBall := divInt (mul piB piB) 6

/-- `π²/12` as a ball. -/
def n77_s9_P12 : CBall := divInt (mul piB piB) 12

lemma n77_s9_mem_P6 : Mem ((π : ℂ) ^ 2 / 6) n77_s9_P6 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 6) (by norm_num)
  rw [sq]; exact_mod_cast this

lemma n77_s9_mem_P12 : Mem ((π : ℂ) ^ 2 / 12) n77_s9_P12 := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 12) (by norm_num)
  rw [sq]; exact_mod_cast this

/-- The ball of `(π²/6 − Li₂(e^{−bz}))·z̄`, `b = n/U`, `z ∈ zB`. -/
def n77_s9_g1B (zB : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (n77_s9_eB zB n k).bind fun W ↦
    (n77_s9_serB W N 2).map fun L ↦ mul (add n77_s9_P6 (neg L)) (conjB zB)

/-- The ball of `(−π²/12 − Li₂(−e^{−az}))·z̄`, `a = n/U`, `z ∈ zB`. -/
def n77_s9_g2B (zB : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (n77_s9_eB zB n k).bind fun W ↦
    (n77_s9_serB (neg W) N 2).map fun L ↦ mul (add (neg n77_s9_P12) (neg L)) (conjB zB)

/-- The check `T.re + T.rad ≤ hi` (the real part is at most `hi/S`). -/
def n77_s9_hiB (o : Option CBall) (hi : ℤ) : Bool :=
  match o with
  | some T => decide (T.re + T.rad ≤ hi)
  | none => false

/-- The real part on a ball. -/
lemma n77_s9_re_of_mem {w : ℂ} {T : CBall} (h : Mem w T) :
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

/-- The imaginary part on a ball. -/
lemma n77_s9_im_of_mem {w : ℂ} {T : CBall} (h : Mem w T) :
    ((T.im - T.rad : ℤ) : ℝ) / S ≤ w.im ∧ w.im ≤ ((T.im + T.rad : ℤ) : ℝ) / S := by
  unfold Mem at h
  have hS := S_pos
  have h1 := Complex.abs_im_le_norm (w - T.c)
  have h2 : (w - T.c).im = w.im - (T.im : ℝ) / S := by simp [c]
  rw [h2] at h1
  have h3 := h1.trans h
  rw [abs_le] at h3
  push_cast
  constructor
  · rw [sub_div]; linarith
  · rw [add_div]; linarith

lemma n77_s9_hiB_spec {o : Option CBall} {hi : ℤ} (h : n77_s9_hiB o hi = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : w.re ≤ (hi : ℝ) / S := by
  cases ho : o with
  | none => rw [ho] at h; simp [n77_s9_hiB] at h
  | some T =>
    rw [ho] at h
    simp only [n77_s9_hiB, decide_eq_true_eq] at h
    have h2 := (n77_s9_re_of_mem (hw T ho)).2
    refine h2.trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

lemma n77_s9_pt_nonneg (n : ℕ) : 0 ≤ n77_s9_pt n :=
  div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n77_s9_U_pos.le)

theorem n77_s9_g1B_spec {z : ℂ} {zB : CBall} (hz : Mem z zB) (hzi : z⁻¹ = conj z)
    (hzr : 0 < z.re) {n : ℕ} {k N : ℕ} (hk : 0 < k) {hi : ℤ}
    (h : n77_s9_hiB (n77_s9_g1B zB n k N) hi = true) :
    n74_k_g1 z (n77_s9_pt n) ≤ (hi : ℝ) / S := by
  rw [n74_k_g1_eq hzr (n77_s9_pt_nonneg n), div_eq_mul_inv, hzi]
  refine n77_s9_hiB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := n77_s9_mem_eB hz (n := (n : ℤ)) hk hW
  have h2 := mem_serB_polylog h1 hL
  rw [n77_s9_polylog_two] at h2
  have h3 := mem_mul (mem_add n77_s9_mem_P6 (mem_neg h2)) (mem_conj hz)
  convert h3 using 2
  simp [n77_s9_pt, sub_eq_add_neg]

theorem n77_s9_g2B_spec {z : ℂ} {zB : CBall} (hz : Mem z zB) (hzi : z⁻¹ = conj z)
    (hzr : 0 < z.re) {n : ℕ} {k N : ℕ} (hk : 0 < k) {hi : ℤ}
    (h : n77_s9_hiB (n77_s9_g2B zB n k N) hi = true) :
    n74_k_g2 z (n77_s9_pt n) ≤ (hi : ℝ) / S := by
  rw [n74_k_g2_eq hzr (n77_s9_pt_nonneg n), div_eq_mul_inv, hzi]
  refine n77_s9_hiB_spec h fun T hT ↦ ?_
  obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h1 := mem_neg (n77_s9_mem_eB hz (n := (n : ℤ)) hk hW)
  have h2 := mem_serB_polylog h1 hL
  rw [n77_s9_polylog_two] at h2
  have h3 := mem_mul (mem_add (mem_neg n77_s9_mem_P12) (mem_neg h2)) (mem_conj hz)
  convert h3 using 2
  simp [n77_s9_pt, sub_eq_add_neg]

/-! ### `∫D` and logarithms at a lower bound `σ = sN/S` of `Re z` -/

/-- The exact ball of `σ = sN/S`. -/
def n77_s9_sB (sN : ℤ) : CBall := ⟨sN, 0, 0⟩

lemma n77_s9_mem_sB (sN : ℤ) : Mem (((sN : ℝ) / S : ℝ) : ℂ) (n77_s9_sB sN) := by
  unfold Mem
  have : (((sN : ℝ) / S : ℝ) : ℂ) - (n77_s9_sB sN).c = 0 := by
    apply Complex.ext <;> simp [c, n77_s9_sB]
  rw [this, norm_zero]; simp [n77_s9_sB]

/-- The ball of `(π²/6 − Li₂(e^{−σh}))/σ`, `h = n/U`. -/
def n77_s9_IB (sN : ℤ) (n : ℤ) (k N : ℕ) : Option CBall :=
  (invB (n77_s9_sB sN)).bind fun iS ↦ (n77_s9_eB (n77_s9_sB sN) n k).bind fun Y ↦
    (n77_s9_serB Y N 2).map fun L ↦ mul (add n77_s9_P6 (neg L)) iS

theorem n77_s9_IB_spec {sN : ℤ} (hs : 0 < sN) {n : ℕ} {k N : ℕ} (hk : 0 < k) {hi : ℤ}
    (h : n77_s9_hiB (n77_s9_IB sN n k N) hi = true) :
    ∫ u in (0 : ℝ)..(n77_s9_pt n), n74_k_D ((sN : ℝ) / S) u ≤ (hi : ℝ) / S := by
  set x : ℝ := n77_s9_pt n
  set σ : ℝ := (sN : ℝ) / S
  have hx : 0 ≤ x := n77_s9_pt_nonneg n
  have hσ : 0 < σ := div_pos (by exact_mod_cast hs) S_pos
  have hI : ∫ u in (0 : ℝ)..x, n74_k_D σ u =
      (((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((x : ℂ) * (σ : ℂ))))) * (σ : ℂ)⁻¹).re := by
    rw [n74_k_intD_eq hσ hx]
    have ee : cexp (-((x : ℂ) * (σ : ℂ))) = ((Real.exp (-(σ * x)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; ring_nf
    rw [ee]
    have hr := (n74_k_Li2_real (x := Real.exp (-(σ * x))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith))).1
    have e : (σ : ℂ)⁻¹ = ((1 / σ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.re_mul_ofReal]
    simp only [sub_re, div_re]
    norm_num [Complex.normSq, ← Complex.ofReal_pow]
    ring
  rw [hI]
  refine n77_s9_hiB_spec h fun T hT ↦ ?_
  obtain ⟨iS, hiS, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨Y, hY, hT⟩ := Option.bind_eq_some_iff.1 hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
  have h0 := (mem_invB (n77_s9_mem_sB sN) hiS).1
  have h1 := n77_s9_mem_eB (n77_s9_mem_sB sN) (n := (n : ℤ)) hk hY
  have h2 := mem_serB_polylog h1 hL
  rw [n77_s9_polylog_two] at h2
  exact mem_mul (mem_add n77_s9_mem_P6 (mem_neg h2)) h0

/-- The ball of `σ·(n/U)·e^{L/S}`, with `e^{L/S} = (e^{L/(2S)})²`. -/
def n77_s9_LB (sN : ℤ) (n L : ℤ) : Option CBall :=
  (expB8 (divInt ⟨L, 0, 0⟩ 2)).map fun E ↦ mul (mul (n77_s9_sB sN) (ofRat n n77_s9_U)) (mul E E)

/-- The check `T.re − T.rad ≥ S` (the real part is `≥ 1`). -/
def n77_s9_geB (o : Option CBall) : Bool :=
  match o with
  | some T => decide (S ≤ T.re - T.rad)
  | none => false

lemma n77_s9_geB_spec {o : Option CBall} (h : n77_s9_geB o = true) {w : ℂ}
    (hw : ∀ T, o = some T → Mem w T) : 1 ≤ w.re := by
  have hS := S_pos
  cases ho : o with
  | none => rw [ho] at h; simp [n77_s9_geB] at h
  | some T =>
    rw [ho] at h
    simp only [n77_s9_geB, decide_eq_true_eq] at h
    have h3 := (n77_s9_re_of_mem (hw T ho)).1
    refine le_trans ?_ h3
    have hc : ((S : ℤ) : ℝ) ≤ ((T.re - T.rad : ℤ) : ℝ) := Int.cast_le.2 h
    rw [le_div_iff₀ hS, one_mul]; exact hc

/-- The check `σ·(n/U)·e^{L/S} ≥ 1`, i.e. `−log(σ·n/U) ≤ L/S`. -/
def n77_s9_Lok (sN : ℤ) (n L : ℤ) : Bool := n77_s9_geB (n77_s9_LB sN n L)

lemma n77_s9_mem_int (L : ℤ) : Mem ((L : ℂ) / (S : ℂ)) ⟨L, 0, 0⟩ := by
  unfold Mem
  have : (L : ℂ) / (S : ℂ) - (⟨L, 0, 0⟩ : CBall).c = 0 := by
    apply Complex.ext <;> simp [c]
  rw [this, norm_zero]; simp

theorem n77_s9_Lok_spec {sN : ℤ} (hs : 0 < sN) {n : ℕ} (hn : 0 < n) {L : ℤ}
    (h : n77_s9_Lok sN n L = true) :
    -Real.log ((sN : ℝ) / S * n77_s9_pt n) ≤ (L : ℝ) / S := by
  set x : ℝ := (sN : ℝ) / S * n77_s9_pt n
  have hx : 0 < x := mul_pos (div_pos (by exact_mod_cast hs) S_pos) (div_pos
    (by exact_mod_cast hn) (by exact_mod_cast n77_s9_U_pos))
  have e : ((((sN : ℝ) / S : ℝ) : ℂ) * (((n : ℤ) : ℂ) / (n77_s9_U : ℂ)) *
      cexp ((L : ℂ) / (S : ℂ))) = ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ) := by
    simp only [x, n77_s9_pt]; push_cast; ring
  have h4 := n77_s9_geB_spec h (w := ((x * Real.exp ((L : ℝ) / S) : ℝ) : ℂ)) fun T hT ↦ by
    obtain ⟨E, hE, hTE⟩ := Option.map_eq_some_iff.1 hT
    have h0 := mem_expB8 (mem_divInt (n77_s9_mem_int L) (d := 2) (by norm_num)) hE
    have h1 := mem_mul h0 h0
    rw [← Complex.exp_add, ← two_mul] at h1
    have e2 : (2 : ℂ) * ((L : ℂ) / (S : ℂ) / ((2 : ℤ) : ℂ)) = (L : ℂ) / (S : ℂ) := by
      push_cast; ring
    rw [e2] at h1
    have h2 := mem_mul (mem_mul (n77_s9_mem_sB sN) (mem_ofRat (n : ℤ) n77_s9_U_pos)) h1
    rw [hTE, e] at h2
    exact h2
  rw [Complex.ofReal_re] at h4
  have h5 := Real.log_le_log one_pos h4
  rw [Real.log_one, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  linarith

end MockTheta.N77
