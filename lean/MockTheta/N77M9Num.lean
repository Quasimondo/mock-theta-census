module

public import QSeries.Ball.SqrtLog
public import QSeries.Ball.Dilog
public import MockTheta.N77M9P377a
import Mathlib.Tactic

/-!
# Ball enclosures for the margins of v276 Lemma P377 (3)

Kernel-checked enclosures (`QSeries.Ball`, `decide +kernel`) of `cos`, `sin` at integer degrees
`θ_k = kπ/180` and of `τ_α`, `λ_α`, `M_α`, `K_α` (`MockTheta.N77M9P377a`) at `α = θ_k`,
`0 < k < 90`, and the two margin forms of the proof of Lemma P377 (3):

* `n77_m9_qR A g u a ι μ = A·sin(θ_g − θ_u) − ι(θ_a)·cos θ_g − μ(θ_a)·|sin θ_g|` (the quadratic
  margins, `ι ∈ {τ, ½|sin|}`, `μ ∈ {0, M, K}`), `n77_m9_qOK_sound`;
* `n77_m9_lR g c σ κ = 2πc·cos θ_g + σ·log 2·|sin θ_g| − κ` (the linear margins, `c, κ` rational),
  `n77_m9_lOK_sound`.
-/

@[expose] public section

open Complex QSeries.Ball CBall
open scoped Real

namespace MockTheta.N77

/-! ### Balls of real numbers -/

/-- The real part of a ball. -/
def n77_m9_reB (x : CBall) : CBall := ⟨x.re, 0, x.rad⟩

/-- The imaginary part of a ball. -/
def n77_m9_imB (x : CBall) : CBall := ⟨x.im, 0, x.rad⟩

/-- `|r|` for a real `r` in the ball. -/
def n77_m9_absB (x : CBall) : CBall := ⟨nab x.re, 0, x.rad⟩

/-- `max(p, q)` for reals `p`, `q` in the two balls. -/
def n77_m9_maxB (x y : CBall) : CBall := ⟨max x.re y.re, 0, max x.rad y.rad⟩

lemma n77_m9_re_dist {r : ℝ} {x : CBall} (h : Mem (r : ℂ) x) :
    |r - (x.re : ℝ) / S| ≤ (x.rad : ℝ) / S := by
  unfold Mem at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  simp [c]

lemma n77_m9_mem_of_dist {r : ℝ} {a ρ : ℤ} (h : |r - (a : ℝ) / S| ≤ (ρ : ℝ) / S) :
    Mem (r : ℂ) ⟨a, 0, ρ⟩ := by
  unfold Mem
  have e : (r : ℂ) - (⟨a, 0, ρ⟩ : CBall).c = ((r - (a : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c]
  rw [e, Complex.norm_real, Real.norm_eq_abs]; exact h

lemma n77_m9_mem_reB {z : ℂ} {x : CBall} (h : Mem z x) : Mem (z.re : ℂ) (n77_m9_reB x) := by
  apply n77_m9_mem_of_dist
  unfold Mem at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  simp [c]

lemma n77_m9_mem_imB {z : ℂ} {x : CBall} (h : Mem z x) : Mem (z.im : ℂ) (n77_m9_imB x) := by
  apply n77_m9_mem_of_dist
  unfold Mem at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
  simp [c]

lemma n77_m9_mem_absB {r : ℝ} {x : CBall} (h : Mem (r : ℂ) x) :
    Mem ((|r| : ℝ) : ℂ) (n77_m9_absB x) := by
  have h1 := n77_m9_re_dist h
  apply n77_m9_mem_of_dist
  have hS := S_pos
  have e : ((nab x.re : ℤ) : ℝ) / S = |(x.re : ℝ) / S| := by
    rw [nab_cast, abs_div, abs_of_pos hS]
  rw [e]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans h1

lemma n77_m9_mem_maxB {p q : ℝ} {x y : CBall} (hp : Mem (p : ℂ) x) (hq : Mem (q : ℂ) y) :
    Mem ((max p q : ℝ) : ℂ) (n77_m9_maxB x y) := by
  have h1 := n77_m9_re_dist hp
  have h2 := n77_m9_re_dist hq
  apply n77_m9_mem_of_dist
  have hS := S_pos
  have e1 : ((max x.re y.re : ℤ) : ℝ) / S = max ((x.re : ℝ) / S) ((y.re : ℝ) / S) := by
    rw [Int.cast_max, max_div_div_right hS.le]
  have e2 : ((max x.rad y.rad : ℤ) : ℝ) / S = max ((x.rad : ℝ) / S) ((y.rad : ℝ) / S) := by
    rw [Int.cast_max, max_div_div_right hS.le]
  rw [e1, e2]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max h1 h2)

/-- The bounds of a real number in a ball. -/
lemma n77_m9_bounds {r : ℝ} {x : CBall} (h : Mem (r : ℂ) x) :
    ((x.re - x.rad : ℤ) : ℝ) / S ≤ r ∧ r ≤ ((x.re + x.rad : ℤ) : ℝ) / S := by
  have h1 := abs_le.1 (n77_m9_re_dist h)
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [h1.1, h1.2]

/-- A real number in a ball whose lower end is `≥ 0` is `≥ 0`. -/
lemma n77_m9_nonneg {r : ℝ} {x : CBall} (h : Mem (r : ℂ) x) (h0 : 0 ≤ x.re - x.rad) : 0 ≤ r := by
  have := (n77_m9_bounds h).1
  have hS := S_pos
  have : (0 : ℝ) ≤ ((x.re - x.rad : ℤ) : ℝ) / S := div_nonneg (by exact_mod_cast h0) hS.le
  linarith

/-! ### Angles in degrees -/

/-- `θ_k = kπ/180`. -/
noncomputable def n77_m9_deg (k : ℤ) : ℝ := k * π / 180

/-- A ball of `e^{iθ_k}`. -/
def n77_m9_eB (k : ℤ) : Option CBall := expC (mulI (mul (ofRat k 180) piB))

lemma n77_m9_mem_eB {k : ℤ} {y : CBall} (h : n77_m9_eB k = some y) :
    Mem (cexp ((n77_m9_deg k : ℝ) * I)) y := by
  have := mem_expC (mem_mulI (mem_mul (mem_ofRat k (by norm_num : (0 : ℤ) < 180)) mem_pi)) h
  convert this using 2
  simp only [n77_m9_deg]; push_cast; ring

lemma n77_m9_mem_cos {k : ℤ} {y : CBall} (h : n77_m9_eB k = some y) :
    Mem (Real.cos (n77_m9_deg k) : ℂ) (n77_m9_reB y) := by
  have := n77_m9_mem_reB (n77_m9_mem_eB h)
  rwa [Complex.exp_ofReal_mul_I_re] at this

lemma n77_m9_mem_sin {k : ℤ} {y : CBall} (h : n77_m9_eB k = some y) :
    Mem (Real.sin (n77_m9_deg k) : ℂ) (n77_m9_imB y) := by
  have := n77_m9_mem_imB (n77_m9_mem_eB h)
  rwa [Complex.exp_ofReal_mul_I_im] at this

/-! ### `τ`, `λ`, `M`, `K` -/

/-- A ball of `log 2`. -/
def n77_m9_log2B : Option CBall := logB (ofRat 2 1) (logNewton (ofRat 2 1) 12 (0, 0))

lemma n77_m9_mem_log2 {y : CBall} (h : n77_m9_log2B = some y) : Mem (Real.log 2 : ℂ) y := by
  have := (mem_logB (mem_ofRat 2 (by norm_num : (0 : ℤ) < 1)) h).1
  rw [Complex.ofReal_log (by norm_num)]
  convert this using 2; push_cast; ring

/-- A ball of `1/π`. -/
def n77_m9_ipiB : Option CBall := invB piB

lemma n77_m9_mem_ipi {y : CBall} (h : n77_m9_ipiB = some y) : Mem ((π⁻¹ : ℝ) : ℂ) y := by
  have := (mem_invB mem_pi h).1
  push_cast; exact this

/-- The exponent ball `−c·π·cot θ_k` (`c = 1` for `τ`, `c = ½` for `λ`, as `n/d`). -/
def n77_m9_cotB (k : ℤ) : Option CBall :=
  (n77_m9_eB k).bind fun y ↦ (invB (n77_m9_imB y)).map fun is ↦ mul (n77_m9_reB y) is

lemma n77_m9_mem_cot {k : ℤ} {z : CBall} (h : n77_m9_cotB k = some z) :
    Mem ((Real.cos (n77_m9_deg k) / Real.sin (n77_m9_deg k) : ℝ) : ℂ) z := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨is, his, rfl⟩ := Option.map_eq_some_iff.1 h
  have := mem_mul (n77_m9_mem_cos hy) (mem_invB (n77_m9_mem_sin hy) his).1
  rw [Complex.ofReal_div, div_eq_mul_inv]; exact this

/-- A ball of `τ_{θ_k}`. -/
def n77_m9_tauB (k : ℤ) : Option CBall :=
  (n77_m9_eB k).bind fun y ↦ (n77_m9_cotB k).bind fun ct ↦
    (expC (neg (mul piB ct))).map fun E ↦ divInt (mul (n77_m9_imB y) E) 2

lemma n77_m9_deg_pos {k : ℤ} (h0 : 0 < k) (h1 : k < 90) :
    0 < n77_m9_deg k ∧ n77_m9_deg k < π / 2 := by
  have hpi := Real.pi_pos
  have : (0 : ℝ) < k := by exact_mod_cast h0
  have : (k : ℝ) < 90 := by exact_mod_cast h1
  unfold n77_m9_deg; constructor
  · positivity
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

lemma n77_m9_abs_deg {k : ℤ} (h0 : 0 < k) (h1 : k < 90) :
    |n77_m9_deg k| = n77_m9_deg k ∧ |Real.sin (n77_m9_deg k)| = Real.sin (n77_m9_deg k) ∧
      0 < Real.sin (n77_m9_deg k) := by
  obtain ⟨a, b⟩ := n77_m9_deg_pos h0 h1
  have hs : 0 < Real.sin (n77_m9_deg k) :=
    Real.sin_pos_of_pos_of_lt_pi a (by linarith [Real.pi_pos])
  exact ⟨abs_of_pos a, abs_of_pos hs, hs⟩

lemma n77_m9_mem_tau {k : ℤ} (h0 : 0 < k) (h1 : k < 90) {z : CBall}
    (h : n77_m9_tauB k = some z) : Mem (n77_m9_tauA (n77_m9_deg k) : ℂ) z := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ct, hct, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
  have hEm := mem_expC (mem_neg (mem_mul mem_pi (n77_m9_mem_cot hct))) hE
  have := mem_divInt (mem_mul (n77_m9_mem_sin hy) hEm) (d := 2) (by norm_num)
  obtain ⟨ha, hs, -⟩ := n77_m9_abs_deg h0 h1
  unfold n77_m9_tauA n77_m9_cotA
  rw [ha, hs]
  convert this using 1
  push_cast; ring

/-- A ball of `λ_{θ_k}`. -/
def n77_m9_lamB (k : ℤ) : Option CBall :=
  (n77_m9_cotB k).bind fun ct ↦ (expC (neg (divInt (mul piB ct) 2))).bind fun E ↦
    logB (add one (neg E)) (logNewton (add one (neg E)) 12 (0, 0))

lemma n77_m9_mem_lam {k : ℤ} (h0 : 0 < k) (h1 : k < 90) {z : CBall}
    (h : n77_m9_lamB k = some z) : Mem (n77_m9_lamA (n77_m9_deg k) : ℂ) z := by
  obtain ⟨ct, hct, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  have hEm := mem_expC (mem_neg (mem_divInt (mem_mul mem_pi (n77_m9_mem_cot hct))
    (d := 2) (by norm_num))) hE
  have hL := (mem_logB (mem_add mem_one (mem_neg hEm)) h).1
  obtain ⟨ha, -, hs⟩ := n77_m9_abs_deg h0 h1
  obtain ⟨hp0, hp1⟩ := n77_m9_deg_pos h0 h1
  have hc : 0 < Real.cos (n77_m9_deg k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp1⟩
  have hcot : 0 ≤ Real.cos (n77_m9_deg k) / Real.sin (n77_m9_deg k) := (div_pos hc hs).le
  have hle : Real.exp (-(π / 2 * (Real.cos (n77_m9_deg k) / Real.sin (n77_m9_deg k)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := Real.pi_pos; nlinarith)
  unfold n77_m9_lamA n77_m9_cotA
  rw [ha, Complex.ofReal_log (by linarith)]
  convert hL using 2
  push_cast; ring_nf

/-- A ball of `M_{θ_k} = 2|λ|·sin θ_k/π`. -/
def n77_m9_MB (k : ℤ) : Option CBall :=
  (n77_m9_eB k).bind fun y ↦ (n77_m9_lamB k).bind fun l ↦ n77_m9_ipiB.map fun ip ↦
    mul (mul (ofRat 2 1) (n77_m9_absB l)) (mul (n77_m9_imB y) ip)

lemma n77_m9_mem_M {k : ℤ} (h0 : 0 < k) (h1 : k < 90) {z : CBall}
    (h : n77_m9_MB k = some z) : Mem (n77_m9_MA (n77_m9_deg k) : ℂ) z := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ip, hip, rfl⟩ := Option.map_eq_some_iff.1 h
  have := mem_mul (mem_mul (mem_ofRat 2 (by norm_num : (0 : ℤ) < 1))
    (n77_m9_mem_absB (n77_m9_mem_lam h0 h1 hl))) (mem_mul (n77_m9_mem_sin hy) (n77_m9_mem_ipi hip))
  obtain ⟨-, hs, -⟩ := n77_m9_abs_deg h0 h1
  unfold n77_m9_MA
  rw [hs]
  convert this using 1
  push_cast; ring

/-- A ball of `K_{θ_k} = max(1/√2, 2(log 2 − λ)·sin θ_k/π)` (`1/√2 = sin 45°`). -/
def n77_m9_KB (k : ℤ) : Option CBall :=
  (n77_m9_eB 45).bind fun y45 ↦ (n77_m9_eB k).bind fun y ↦ (n77_m9_lamB k).bind fun l ↦
    n77_m9_log2B.bind fun l2 ↦ n77_m9_ipiB.map fun ip ↦
      n77_m9_maxB (n77_m9_imB y45)
        (mul (mul (ofRat 2 1) (add l2 (neg l))) (mul (n77_m9_imB y) ip))

lemma n77_m9_inv_sqrt2 : (1 / √2 : ℝ) = Real.sin (n77_m9_deg 45) := by
  rw [show n77_m9_deg 45 = π / 4 by unfold n77_m9_deg; push_cast; ring, Real.sin_pi_div_four]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  linarith

lemma n77_m9_mem_K {k : ℤ} (h0 : 0 < k) (h1 : k < 90) {z : CBall}
    (h : n77_m9_KB k = some z) : Mem (n77_m9_KA (n77_m9_deg k) : ℂ) z := by
  obtain ⟨y45, hy45, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l2, hl2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ip, hip, rfl⟩ := Option.map_eq_some_iff.1 h
  have h2 := mem_mul (mem_mul (mem_ofRat 2 (by norm_num : (0 : ℤ) < 1))
    (mem_add (n77_m9_mem_log2 hl2) (mem_neg (n77_m9_mem_lam h0 h1 hl))))
    (mem_mul (n77_m9_mem_sin hy) (n77_m9_mem_ipi hip))
  obtain ⟨-, hs, -⟩ := n77_m9_abs_deg h0 h1
  have h2' : Mem ((2 * (Real.log 2 - n77_m9_lamA (n77_m9_deg k)) * |Real.sin (n77_m9_deg k)| / π :
      ℝ) : ℂ) (mul (mul (ofRat 2 1) (add l2 (neg l))) (mul (n77_m9_imB y) ip)) := by
    rw [hs]; convert h2 using 1; push_cast; ring
  have := n77_m9_mem_maxB (n77_m9_mem_sin hy45) h2'
  unfold n77_m9_KA
  rw [n77_m9_inv_sqrt2]
  exact this

/-! ### The margins -/

/-- `ι(θ_a)`: `τ` (code `0`) or `½|sin|` (code `1`). -/
noncomputable def n77_m9_iota (ik : ℕ) (a : ℤ) : ℝ :=
  if ik = 0 then n77_m9_tauA (n77_m9_deg a) else |Real.sin (n77_m9_deg a)| / 2

/-- `μ(θ_a)`: `0` (code `0`), `M` (code `1`) or `K` (code `2`). -/
noncomputable def n77_m9_mu (mk : ℕ) (a : ℤ) : ℝ :=
  if mk = 0 then 0 else if mk = 1 then n77_m9_MA (n77_m9_deg a) else n77_m9_KA (n77_m9_deg a)

/-- The quadratic margin form `A·sin(θ_g − θ_u) − ι(θ_a)·cos θ_g − μ(θ_a)·|sin θ_g|`. -/
noncomputable def n77_m9_qR (A g u a : ℤ) (ik mk : ℕ) : ℝ :=
  A * Real.sin (n77_m9_deg g - n77_m9_deg u) - n77_m9_iota ik a * Real.cos (n77_m9_deg g) -
    n77_m9_mu mk a * |Real.sin (n77_m9_deg g)|

/-- The ball of `ι(θ_a)`. -/
def n77_m9_iotaB (ik : ℕ) (a : ℤ) : Option CBall :=
  if ik = 0 then n77_m9_tauB a else (n77_m9_eB a).map fun y ↦ divInt (n77_m9_absB (n77_m9_imB y)) 2

/-- The ball of `μ(θ_a)`. -/
def n77_m9_muB (mk : ℕ) (a : ℤ) : Option CBall :=
  if mk = 0 then some zero else if mk = 1 then n77_m9_MB a else n77_m9_KB a

lemma n77_m9_mem_iota {ik : ℕ} {a : ℤ} (h0 : 0 < a) (h1 : a < 90) {z : CBall}
    (h : n77_m9_iotaB ik a = some z) : Mem (n77_m9_iota ik a : ℂ) z := by
  unfold n77_m9_iotaB at h; unfold n77_m9_iota
  split_ifs at h ⊢ with hk
  · exact n77_m9_mem_tau h0 h1 h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have := mem_divInt (n77_m9_mem_absB (n77_m9_mem_sin hy)) (d := 2) (by norm_num)
    push_cast; exact this

lemma n77_m9_mem_mu {mk : ℕ} {a : ℤ} (h0 : 0 < a) (h1 : a < 90) {z : CBall}
    (h : n77_m9_muB mk a = some z) : Mem (n77_m9_mu mk a : ℂ) z := by
  unfold n77_m9_muB at h; unfold n77_m9_mu
  split_ifs at h ⊢ with hk hk'
  · cases h; push_cast; exact mem_zero
  · exact n77_m9_mem_M h0 h1 h
  · exact n77_m9_mem_K h0 h1 h

/-- The ball of the quadratic margin. -/
def n77_m9_qB (A g u a : ℤ) (ik mk : ℕ) : Option CBall :=
  (n77_m9_eB (g - u)).bind fun e1 ↦ (n77_m9_eB g).bind fun eg ↦ (n77_m9_iotaB ik a).bind
    fun io ↦ (n77_m9_muB mk a).map fun mu ↦
      add (add (mul (ofRat A 1) (n77_m9_imB e1)) (neg (mul io (n77_m9_reB eg))))
        (neg (mul mu (n77_m9_absB (n77_m9_imB eg))))

/-- The check of a quadratic margin: the ball exists and its lower end is `≥ 0`. -/
def n77_m9_qOK (A g u a : ℤ) (ik mk : ℕ) : Bool :=
  (n77_m9_qB A g u a ik mk).any fun y ↦ decide (0 ≤ y.re - y.rad)

theorem n77_m9_qOK_sound {A g u a : ℤ} {ik mk : ℕ} (h0 : 0 < a) (h1 : a < 90)
    (h : n77_m9_qOK A g u a ik mk = true) : 0 ≤ n77_m9_qR A g u a ik mk := by
  unfold n77_m9_qOK at h
  obtain ⟨y, hy, hpos⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨e1, he1, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨eg, heg, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨io, hio, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨mu, hmu, hy⟩ := Option.map_eq_some_iff.1 hy
  have hm := mem_add (mem_add (mem_mul (mem_ofRat A (by norm_num : (0 : ℤ) < 1))
      (n77_m9_mem_sin he1)) (mem_neg (mem_mul (n77_m9_mem_iota h0 h1 hio)
        (n77_m9_mem_cos heg)))) (mem_neg (mem_mul (n77_m9_mem_mu h0 h1 hmu)
          (n77_m9_mem_absB (n77_m9_mem_sin heg))))
  rw [hy] at hm
  have hm' : Mem (n77_m9_qR A g u a ik mk : ℂ) y := by
    convert hm using 1
    unfold n77_m9_qR
    rw [show n77_m9_deg g - n77_m9_deg u = n77_m9_deg (g - u) by
      unfold n77_m9_deg; push_cast; ring]
    push_cast; ring
  exact n77_m9_nonneg hm' (of_decide_eq_true hpos)

/-- The linear margin form `2πc·cos θ_g + σ·log 2·|sin θ_g| − κ`, `c = cn/cd`, `κ = kn/kd`. -/
noncomputable def n77_m9_lR (g cn cd σ kn kd : ℤ) : ℝ :=
  2 * π * ((cn : ℝ) / cd) * Real.cos (n77_m9_deg g) +
    σ * Real.log 2 * |Real.sin (n77_m9_deg g)| - (kn : ℝ) / kd

/-- The ball of the linear margin. -/
def n77_m9_lB (g cn cd σ kn kd : ℤ) : Option CBall :=
  (n77_m9_eB g).bind fun eg ↦ n77_m9_log2B.map fun l2 ↦
    add (add (mul (mul (mul (ofRat 2 1) piB) (ofRat cn cd)) (n77_m9_reB eg))
      (mul (mul (ofRat σ 1) l2) (n77_m9_absB (n77_m9_imB eg)))) (neg (ofRat kn kd))

/-- The check of a linear margin. -/
def n77_m9_lOK (g cn cd σ kn kd : ℤ) : Bool :=
  decide (0 < cd ∧ 0 < kd) &&
  (n77_m9_lB g cn cd σ kn kd).any fun y ↦ decide (0 ≤ y.re - y.rad)

theorem n77_m9_lOK_sound {g cn cd σ kn kd : ℤ} (h : n77_m9_lOK g cn cd σ kn kd = true) :
    0 ≤ n77_m9_lR g cn cd σ kn kd := by
  unfold n77_m9_lOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  obtain ⟨hcd, hkd⟩ := of_decide_eq_true hd
  obtain ⟨y, hy, hpos⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨eg, heg, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨l2, hl2, hy⟩ := Option.map_eq_some_iff.1 hy
  have hm := mem_add (mem_add (mem_mul (mem_mul (mem_mul (mem_ofRat 2
      (by norm_num : (0 : ℤ) < 1)) mem_pi) (mem_ofRat cn hcd)) (n77_m9_mem_cos heg))
      (mem_mul (mem_mul (mem_ofRat σ (by norm_num : (0 : ℤ) < 1)) (n77_m9_mem_log2 hl2))
        (n77_m9_mem_absB (n77_m9_mem_sin heg)))) (mem_neg (mem_ofRat kn hkd))
  rw [hy] at hm
  have hm' : Mem (n77_m9_lR g cn cd σ kn kd : ℂ) y := by
    convert hm using 1
    unfold n77_m9_lR
    push_cast; ring
  exact n77_m9_nonneg hm' (of_decide_eq_true hpos)

end MockTheta.N77
