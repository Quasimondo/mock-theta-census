module

public import MockTheta.N55BLemmaP23
public import MockTheta.N55BLemmaP24
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# v66 Proposition M₂ and Theorem 51: the law of `𝔪(−R)` under `u ↦ −1/u`

Notation of v66: `Im u > 0`, `R = e^{πiu}`, `P = e^{−πi/u}`, `R^a = e^{πiau}`,
`P^a = e^{−πia/u}`, `c(u) = (−iu)^{−1/2}`. The two instances of the sum `a(v; q)` of Lemma P24
(`MockTheta.N55.n55b_a`): `s₁ = (u + 1)/2` (`q = −R`) and `s₂ = (u − 1)/(2u)` (`q = −P`),

  `𝒜(w) = i·a(w; −R)`,  `ℬ(w) = a(w/u; −P)`   (`n55b_calA`, `n55b_calB`),

`Θ(−R) = Σ_n (−R)^{n(n−1)/2}`, `Θ(−P)` (`n27_e_Th0 s₁`, `n27_e_Th0 s₂`).

* `n55b_corollary`: the Corollary of v66 §2 (the shift relations of `𝒜`, `ℬ`);
* `n55b_J2`: (J″) `P^{1/8}·Θ(−P) = (−iu)^{1/2}·R^{1/8}·Θ(−R)`, from the eta transformation;
* `n55b_propositionM2`: Proposition M₂,
  `K(w) = −i·R^{−1/8}·𝒜(w)/(√2·Θ(−R)) + (−2iu)^{−1/2}·P^{−1/8}·e^{2πiw²/u}·ℬ(w)/Θ(−P)`;
* `n55b_theorem51`: Theorem 51, `R^{−1/8}·𝔪(−R) + c(u)·P^{−1/8}·𝔪(−P) = N₂(u)`.

The proof of Proposition M₂ follows the text for the functional equations of
`D = K − F` (`F` the right side). For the poles: `ϑ(w) = j(−e^{2πiw}; −R)` has simple zeros on
the pole set `½ + ℤ + ℤs₁`; `ϑ·𝒜` and `ϑ₂·ℬ` (`ϑ₂(w) = j(−e^{2πiw/u}; −P)`, same zeros) are
entire (numerators of Appell–Lerch sums), and `ϑ = ϑ₂·T` with `T` entire. So `E = ϑ·D`
extends to an entire function with `E(w + 1) = −E(w)`, `E(w + u) = R·E(w)`; then
`e^{−πiw}E(w)` is doubly periodic, hence constant, and `E(½) = 0` because the residues of `F`
at `½` cancel (Corollary (iii) and (J″), as in the text). So `D = 0`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N55

open QSeries.AppellLerch QSeries.Modular MockTheta.N14 MockTheta.N27

variable {u w : ℂ}

/-! ### The two instances -/

/-- `s₁ = (u + 1)/2`, so that `e^{2πis₁} = −R`. -/
def n55b_s1 (u : ℂ) : ℂ := (u + 1) / 2

/-- `s₂ = (u − 1)/(2u)`, so that `e^{2πis₂} = −P`. -/
def n55b_s2 (u : ℂ) : ℂ := (u - 1) / (2 * u)

/-- `𝒜(w) = i·a(w; −R)` (v66 §2). -/
def n55b_calA (u w : ℂ) : ℂ := I * n55b_a (n55b_s1 u) w

/-- `ℬ(w) = a(w/u; −P)` (v66 §2). -/
def n55b_calB (u w : ℂ) : ℂ := n55b_a (n55b_s2 u) (w / u)

lemma n55b_u_ne_zero (hu : 0 < u.im) : u ≠ 0 := fun h ↦ by simp [h] at hu

lemma n55b_s1_im (hu : 0 < u.im) : 0 < (n55b_s1 u).im := by
  rw [n55b_s1]; simpa using hu

lemma n55b_s2_eq (hu : 0 < u.im) : n55b_s2 u = 1 / 2 + (-1 / u) / 2 := by
  have := n55b_u_ne_zero hu
  rw [n55b_s2]; field_simp; ring

lemma n55b_s2_im (hu : 0 < u.im) : 0 < (n55b_s2 u).im := by
  rw [n55b_s2_eq hu]
  have := mordell_inv_im hu
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im]
  simpa using this

lemma n55b_q1 (u : ℂ) : cexp (2 * π * I * n55b_s1 u) = -cexp (π * I * u) := by
  rw [n55b_s1]; exact cexp_eq_neg (by ring)

lemma n55b_q2 (hu : 0 < u.im) : cexp (2 * π * I * n55b_s2 u) = -cexp (-(π * I / u)) := by
  rw [n55b_s2_eq hu]; exact cexp_eq_neg (by ring)

/-- `n55b_off s₁ w ↔ n55b_off s₂ (w/u)`: the pole sets of `𝒜` and `ℬ` agree. -/
lemma n55b_off_iff (hu : 0 < u.im) :
    n55b_off (n55b_s1 u) w ↔ n55b_off (n55b_s2 u) (w / u) := by
  have hu0 := n55b_u_ne_zero hu
  constructor
  · intro h m n e
    refine h (1 - m - n) (2 * m + n - 1) ?_
    have e' : w = u * (m + n * n55b_s2 u - 1 / 2) := by
      rw [← show w / u = m + n * n55b_s2 u - 1 / 2 by linear_combination e]; field_simp
    rw [e', n55b_s2, n55b_s1]; field_simp; push_cast; ring
  · intro h m n e
    refine h (m + n) (-(2 * m + n - 1)) ?_
    have e' : w = m + n * n55b_s1 u - 1 / 2 := by linear_combination e
    rw [e', n55b_s2, n55b_s1]; field_simp; push_cast; ring

/-! ### The Corollary of v66 §2 -/

theorem n55b_calA_add_one (u w : ℂ) : n55b_calA u (w + 1) = -n55b_calA u w := by
  rw [n55b_calA, n55b_calA, n55b_a_add_one]; ring

theorem n55b_calA_add_u (hu : 0 < u.im) (hw : n55b_off (n55b_s1 u) w) :
    n55b_calA u w + cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * n55b_calA u (w + u) =
      I * n27_e_Th0 (n55b_s1 u) * (cexp (-(π * I * w)) +
        cexp (-(π * I * u)) * cexp (-(3 * π * I * w))) := by
  have hs := n55b_s1_im hu
  have e0 : w + u = w + 2 * n55b_s1 u - 1 := by rw [n55b_s1]; ring
  have h1 : n55b_a (n55b_s1 u) (w + 2 * n55b_s1 u - 1) =
      -n55b_a (n55b_s1 u) (w + 2 * n55b_s1 u) := by
    have := n55b_a_add_one (n55b_s1 u) (w + 2 * n55b_s1 u - 1)
    rw [sub_add_cancel] at this
    linear_combination this
  have h2 := n55b_a_add_two_s hs hw
  have q1 : n27_e_qp (n55b_s1 u) 1 = -cexp (π * I * u) := by
    rw [n27_e_qp, ← n55b_q1]; congr 1; ring
  have q2 : n27_e_qp (n55b_s1 u) 2 = cexp (π * I * u) ^ 2 := by
    rw [n27_e_qp, n55b_s1, show (2 : ℂ) * π * I * 2 * ((u + 1) / 2) =
      (π * I * u + π * I * u) + 2 * π * I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one, Complex.exp_add, sq]
  rw [n55b_calA, n55b_calA, e0, h1, h2, q1, q2]
  have f1 : cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * cexp (π * I * u) *
      cexp (π * I * w) = cexp (-(π * I * u)) * cexp (-(3 * π * I * w)) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have f2 : cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * cexp (π * I * u) ^ 2 *
      cexp (3 * π * I * w) = cexp (-(π * I * w)) := by
    rw [← Complex.exp_nat_mul]; simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have f3 : cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * cexp (π * I * u) ^ 2 *
      cexp (4 * π * I * w) = 1 := by
    rw [← Complex.exp_nat_mul]; simp only [← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  linear_combination (I * n27_e_Th0 (n55b_s1 u)) * f1 + (I * n27_e_Th0 (n55b_s1 u)) * f2 -
    I * n55b_a (n55b_s1 u) w * f3

theorem n55b_calB_add_u (hu : 0 < u.im) (w : ℂ) : n55b_calB u (w + u) = -n55b_calB u w := by
  rw [n55b_calB, n55b_calB, show (w + u) / u = w / u + 1 by field_simp [n55b_u_ne_zero hu],
    n55b_a_add_one]

theorem n55b_calB_add_one (hu : 0 < u.im) (hw : n55b_off (n55b_s2 u) (w / u)) :
    n55b_calB u (w + 1) = -(cexp (-(π * I / u)) ^ 2 * cexp (-(4 * π * I * w / u)) *
      n55b_calB u w) + (cexp (-(π * I / u)) ^ 2 * cexp (-(3 * π * I * w / u)) +
        cexp (-(π * I / u)) * cexp (-(π * I * w / u))) * n27_e_Th0 (n55b_s2 u) := by
  have hu0 := n55b_u_ne_zero hu
  have hs := n55b_s2_im hu
  have e0 : (w + 1) / u = w / u - 2 * n55b_s2 u + 1 := by rw [n55b_s2]; field_simp; ring
  have h2 := n55b_a_sub_two_s hs hw
  have q1 : n27_e_qp (n55b_s2 u) 1 = -cexp (-(π * I / u)) := by
    rw [n27_e_qp, ← n55b_q2 hu]; congr 1; ring
  have q2 : n27_e_qp (n55b_s2 u) 2 = cexp (-(π * I / u)) ^ 2 := by
    rw [n27_e_qp, n55b_s2, show (2 : ℂ) * π * I * 2 * ((u - 1) / (2 * u)) =
      (-(π * I / u) + -(π * I / u)) + 2 * π * I by field_simp; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, sq]
  rw [n55b_calB, n55b_calB, e0, n55b_a_add_one, h2, q1, q2]
  have g1 : cexp (-(4 * π * I * (w / u))) = cexp (-(4 * π * I * w / u)) := by
    congr 1; ring
  have g2 : cexp (-(3 * π * I * (w / u))) = cexp (-(3 * π * I * w / u)) := by
    congr 1; ring
  have g3 : cexp (-(π * I * (w / u))) = cexp (-(π * I * w / u)) := by
    congr 1; ring
  rw [g1, g2, g3]
  ring

/-- **Corollary** (v66 §2, the shift relations; not a node of `docs/results-graph.json`):
(i) `𝒜(w + 1) = −𝒜(w)`, `𝒜(w) + e^{−4πiw}R^{−2}·𝒜(w + u) = i·Θ(−R)·[e^{−πiw} + R^{−1}e^{−3πiw}]`;
(ii) `ℬ(w + u) = −ℬ(w)`, `ℬ(w + 1) = −P²e^{−4πiw/u}·ℬ(w) + [P²e^{−3πiw/u} + P·e^{−πiw/u}]·Θ(−P)`.
The relations with a shift of the series index hold off the pole set `½ + ℤ + ℤs₁`. -/
theorem n55b_corollary (hu : 0 < u.im) :
    (∀ w, n55b_calA u (w + 1) = -n55b_calA u w) ∧
    (∀ w, n55b_off (n55b_s1 u) w → n55b_calA u w + cexp (-(4 * π * I * w)) *
      cexp (-(2 * π * I * u)) * n55b_calA u (w + u) = I * n27_e_Th0 (n55b_s1 u) *
        (cexp (-(π * I * w)) + cexp (-(π * I * u)) * cexp (-(3 * π * I * w)))) ∧
    (∀ w, n55b_calB u (w + u) = -n55b_calB u w) ∧
    (∀ w, n55b_off (n55b_s1 u) w → n55b_calB u (w + 1) = -(cexp (-(π * I / u)) ^ 2 *
      cexp (-(4 * π * I * w / u)) * n55b_calB u w) + (cexp (-(π * I / u)) ^ 2 *
        cexp (-(3 * π * I * w / u)) + cexp (-(π * I / u)) * cexp (-(π * I * w / u))) *
          n27_e_Th0 (n55b_s2 u)) :=
  ⟨n55b_calA_add_one u, fun _ hw ↦ n55b_calA_add_u hu hw, n55b_calB_add_u hu,
    fun _ hw ↦ n55b_calB_add_one hu ((n55b_off_iff hu).1 hw)⟩

/-! ### (J″): the transformation of `Θ(−R)` -/

/-- `η`-type product `E(x) = e^{2πix/24}·(e^{2πix}; e^{2πix})∞`. -/
def n55b_E (x : ℂ) : ℂ := qOf (x / 24) * qPochhammerInf (qOf x) (qOf x)

lemma n55b_E_dual {x : ℂ} (hx : 0 < x.im) :
    n55b_E (-1 / x) = (-I * x) ^ (1 / 2 : ℂ) * n55b_E x := by
  rw [n55b_E, n55b_E]; exact qPochhammerInf_self_dual hx

lemma n55b_E_ne_zero {x : ℂ} (hx : 0 < x.im) : n55b_E x ≠ 0 :=
  mul_ne_zero (qOf_ne_zero _) (QSeries.AppellLerch.qPochhammerInf_self_ne_zero
    (norm_qOf_lt_one hx))

/-- `(r; −r)∞²·(−r; −r)∞·(r²; r²)∞ = (r; r)∞·(r⁴; r⁴)∞`. -/
lemma n55b_prod {r : ℂ} (hr : ‖r‖ < 1) :
    qPochhammerInf r (-r) ^ 2 * qPochhammerInf (-r) (-r) * qPochhammerInf (r ^ 2) (r ^ 2) =
      qPochhammerInf r r * qPochhammerInf (r ^ 4) (r ^ 4) := by
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg]
  have hr2 : ‖r ^ 2‖ < 1 := QSeries.AppellLerch.norm_sq_lt_one hr
  have e1 := QSeries.AppellLerch.qPochhammerInf_even_mul_odd hr' r
  have e2 := QSeries.AppellLerch.qPochhammerInf_even_mul_odd hr' (-r)
  have e3 := QSeries.AppellLerch.qPochhammerInf_even_mul_odd hr r
  have e4 := QSeries.AppellLerch.qPochhammerInf_even_mul_odd hr2 (r ^ 2)
  have m1 := QSeries.AppellLerch.qPochhammerInf_mul_neg hr2 r
  have m2 := QSeries.AppellLerch.qPochhammerInf_mul_neg hr2 (r ^ 2)
  rw [show (-r) ^ 2 = r ^ 2 by ring, show r * -r = -r ^ 2 by ring] at e1
  rw [show (-r) ^ 2 = r ^ 2 by ring, show -r * -r = r ^ 2 by ring] at e2
  rw [show r * r = r ^ 2 by ring] at e3
  rw [show (r ^ 2) ^ 2 = r ^ 4 by ring, show r ^ 2 * r ^ 2 = r ^ 4 by ring] at e4
  rw [show (r ^ 2) ^ 2 = r ^ 4 by ring] at m1 m2
  rw [e4] at m2
  rw [e1, e2, e3, e4]
  set A := qPochhammerInf r (r ^ 2)
  set B := qPochhammerInf (-r ^ 2) (r ^ 2)
  set Dd := qPochhammerInf (r ^ 2) (r ^ 4)
  set Ff := qPochhammerInf (r ^ 4) (r ^ 4)
  linear_combination (A * B ^ 2 * Dd ^ 2 * Ff ^ 2) * m1 + (A * Dd * (B * Dd * Ff + Ff)) * m2

/-- `e^{πiσ/8}·j(−1; −e^{πiσ})·E(σ) = 2·E(σ/2)·E(2σ)`, i.e. `R^{1/8}Θ(−R) = 2η(σ/2)η(2σ)/η(σ)`
for `R = e^{πiσ}`. -/
lemma n55b_Theta_eta {σ : ℂ} (hσ : 0 < σ.im) :
    cexp (π * I * σ / 8) * jTheta (-qOf (σ / 2)) (-1) * n55b_E σ =
      2 * n55b_E (σ / 2) * n55b_E (2 * σ) := by
  have hσ2 : 0 < (σ / 2).im := by simpa using hσ
  set r := qOf (σ / 2) with hr
  have hrn : ‖r‖ < 1 := norm_qOf_lt_one hσ2
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg]
  have h2 : qOf σ = r ^ 2 := by
    rw [hr, qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : qOf (2 * σ) = r ^ 4 := by
    rw [hr, qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hj := QSeries.AppellLerch.jTheta_neg_one hr'
  rw [neg_neg] at hj
  have hp := n55b_prod hrn
  have ec : cexp (π * I * σ / 8) * qOf (σ / 24) = qOf (σ / 2 / 24) * qOf (2 * σ / 24) := by
    simp only [qOf, ← Complex.exp_add]; congr 1; ring
  rw [n55b_E, n55b_E, n55b_E, h2, h4, hj, ← hr]
  linear_combination (2 * qOf (σ / 24)) * cexp (π * I * σ / 8) * hp +
    2 * qPochhammerInf r r * qPochhammerInf (r ^ 4) (r ^ 4) * ec

lemma n55b_real_mul_cpow {c : ℝ} (hc : 0 ≤ c) (z r : ℂ) :
    ((c : ℂ) * z) ^ r = (c : ℂ) ^ r * z ^ r := by
  refine Complex.mul_cpow ?_ r
  rw [Complex.arg_ofReal_of_nonneg hc, zero_add]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- **(J″)** (v66 §3, classical): `P^{1/8}·Θ(−P) = (−iu)^{1/2}·R^{1/8}·Θ(−R)`. -/
theorem n55b_J2 (hu : 0 < u.im) :
    cexp (-(π * I / (8 * u))) * n27_e_Th0 (n55b_s2 u) =
      (-I * u) ^ (1 / 2 : ℂ) * (cexp (π * I * u / 8) * n27_e_Th0 (n55b_s1 u)) := by
  have hu0 := n55b_u_ne_zero hu
  have hv := mordell_inv_im hu
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have h2u : 0 < (2 * u).im := by simpa using hu
  have t1 : n27_e_Th0 (n55b_s1 u) = jTheta (-qOf (u / 2)) (-1) := by
    rw [n27_e_Th0_eq (n55b_s1_im hu), n55b_q1, qOf]; congr 3; ring
  have t2 : n27_e_Th0 (n55b_s2 u) = jTheta (-qOf ((-1 / u) / 2)) (-1) := by
    rw [n27_e_Th0_eq (n55b_s2_im hu), n55b_q2 hu, qOf]; congr 3; field_simp
  have a1 := n55b_Theta_eta hu
  have a2 := n55b_Theta_eta hv
  rw [show (-1 / u) / 2 = -1 / (2 * u) by field_simp, show 2 * (-1 / u) = -1 / (u / 2) by
    field_simp, n55b_E_dual hu, n55b_E_dual h2u, n55b_E_dual hu2,
    show (-1 / (2 * u)) = (-1 / u) / 2 by field_simp] at a2
  rw [t1, t2]
  have ec : cexp (π * I * (-1 / u) / 8) = cexp (-(π * I / (8 * u))) := by
    congr 1; field_simp
  rw [ec] at a2
  have hc2 : (-I * (2 * u)) ^ (1 / 2 : ℂ) * (-I * (u / 2)) ^ (1 / 2 : ℂ) =
      (-I * u) ^ (1 / 2 : ℂ) * (-I * u) ^ (1 / 2 : ℂ) := by
    rw [show -I * (2 * u) = ((2 : ℝ) : ℂ) * (-I * u) by push_cast; ring,
      show -I * (u / 2) = ((1 / 2 : ℝ) : ℂ) * (-I * u) by push_cast; ring,
      n55b_real_mul_cpow (by norm_num), n55b_real_mul_cpow (by norm_num)]
    have : ((2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
      rw [← Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]; norm_num
    linear_combination ((-I * u) ^ (1 / 2 : ℂ) * (-I * u) ^ (1 / 2 : ℂ)) * this
  have hc0 : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by simp) hu0))
  have hE := n55b_E_ne_zero hu
  apply mul_left_cancel₀ (mul_ne_zero hc0 hE)
  linear_combination a2 - (-I * u) ^ (1 / 2 : ℂ) * (-I * u) ^ (1 / 2 : ℂ) * a1 +
    2 * n55b_E (2 * u) * n55b_E (u / 2) * hc2

/-! ### Numerators: `ϑ·A` is entire -/

/-- `e^{πix}·Ŝ(e^{2πix})`, the numerator of `A(x)` (v65) for the theta function
`j(e^{2πix}; e^{2πiσ})`. -/
def n55b_NA (σ x : ℂ) : ℂ :=
  cexp (π * I * x) * alHat (cexp (2 * π * I * σ)) (-1) (cexp (2 * π * I * x))

lemma n55b_NA_diff {σ : ℂ} (hσ : 0 < σ.im) : Differentiable ℂ (n55b_NA σ) := by
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hA : Differentiable ℂ fun w ↦ alHat (cexp (2 * π * I * σ)) (-1) (cexp (2 * π * I * w)) :=
    fun w ↦ ((differentiableOn_alHat hq0 (n27_e_norm_lt_one hσ)
      (by norm_num : (-1 : ℂ) ≠ 0)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero (2 * π * I * w)))).comp w
      (f := fun w : ℂ ↦ cexp (2 * π * I * w)) (by fun_prop)
  unfold n55b_NA
  fun_prop

lemma n55b_th_mul_A {σ x : ℂ} (hσ : 0 < σ.im) (hx : ∀ m n : ℤ, x ≠ m + n * σ) :
    n27_e_th σ x * n27_e_A σ x = n55b_NA σ x := by
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hq := n27_e_norm_lt_one hσ
  have hu0 : cexp (2 * π * I * x) ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, -cexp (2 * π * I * x) * -1 ≠ cexp (2 * π * I * σ) ^ k := fun k ↦ by
    rw [neg_mul_neg, mul_one]; exact n27_e_u_ne hx k
  have hA := alHat_eq hq0 hq (neg_ne_zero.2 hu0) (by norm_num : (-1 : ℂ) ≠ 0) hxz
  rw [neg_mul_neg, mul_one] at hA
  rw [n27_e_th, n27_e_A_eq, n55b_NA, hA]
  ring

/-! ### Division by a function with simple zeros -/

/-- If `φ` is entire, its zeros are simple and `f` (entire) vanishes at them, then `f = φ·g`
with `g` entire. -/
lemma n55b_exists_div {f φ : ℂ → ℂ} (hf : Differentiable ℂ f) (hφ : Differentiable ℂ φ)
    (h : ∀ z, φ z = 0 → f z = 0 ∧ deriv φ z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = φ z * g z := by
  refine ⟨fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x, fun x0 ↦ ?_,
    fun x ↦ ?_⟩
  · by_cases h0 : φ x0 = 0
    · have hfx0 : f x0 = 0 := (h x0 h0).1
      have hnhds : (Set.univ : Set ℂ) ∈ 𝓝 x0 := Filter.univ_mem
      have hF : DifferentiableAt ℂ (dslope f x0) x0 :=
        ((Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn).differentiableAt
          hnhds
      have hΦ : DifferentiableAt ℂ (dslope φ x0) x0 :=
        ((Complex.differentiableOn_dslope hnhds).mpr hφ.differentiableOn).differentiableAt
          hnhds
      have hΦ0 : dslope φ x0 x0 ≠ 0 := by rw [dslope_same]; exact (h x0 h0).2
      have hev : ∀ᶠ x in 𝓝 x0, dslope φ x0 x ≠ 0 := hΦ.continuousAt.eventually_ne hΦ0
      have hcongr : (fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x) =ᶠ[𝓝 x0]
          fun x ↦ dslope f x0 x / dslope φ x0 x := by
        filter_upwards [hev] with x hx
        by_cases hxx : x = x0
        · subst hxx
          simp only [h0, ite_true, dslope_same]
        · have e1 := sub_smul_dslope φ x0 x
          have e2 := sub_smul_dslope f x0 x
          rw [h0, sub_zero, smul_eq_mul] at e1
          rw [hfx0, sub_zero, smul_eq_mul] at e2
          have hxs : x - x0 ≠ 0 := sub_ne_zero.mpr hxx
          have hφx : φ x ≠ 0 := by rw [← e1]; exact mul_ne_zero hxs hx
          simp only [hφx, ite_false]
          rw [← e1, ← e2]; field_simp
      exact (hF.div hΦ hΦ0).congr_of_eventuallyEq hcongr
    · have hev : ∀ᶠ x in 𝓝 x0, φ x ≠ 0 := (hφ x0).continuousAt.eventually_ne h0
      have hcongr : (fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x) =ᶠ[𝓝 x0]
          fun x ↦ f x / φ x := by
        filter_upwards [hev] with x hx
        simp only [hx, ite_false]
      exact ((hf x0).div (hφ x0) h0).congr_of_eventuallyEq hcongr
  · by_cases h0 : φ x = 0
    · simp only [h0, (h x h0).1, zero_mul]
    · simp only [h0, ite_false]
      field_simp

/-! ### The theta functions `ϑ`, `ϑ₂` -/

/-- `ϑ(w) = j(e^{2πi(w+½)}; e^{2πis₁}) = j(−e^{2πiw}; −R)`. -/
def n55b_th1 (u w : ℂ) : ℂ := n27_e_th (n55b_s1 u) (w + 1 / 2)

/-- `ϑ₂(w) = j(e^{2πi(w/u+½)}; e^{2πis₂}) = j(−e^{2πiw/u}; −P)`. -/
def n55b_th2 (u w : ℂ) : ℂ := n27_e_th (n55b_s2 u) (w / u + 1 / 2)

lemma n55b_th1_diff (hu : 0 < u.im) : Differentiable ℂ (n55b_th1 u) :=
  (n27_e_th_differentiable (n55b_s1_im hu)).comp (differentiable_id.add_const _)

lemma n55b_th2_diff (hu : 0 < u.im) : Differentiable ℂ (n55b_th2 u) :=
  (n27_e_th_differentiable (n55b_s2_im hu)).comp
    ((differentiable_id.div_const _).add_const _)

lemma n55b_th_ne {σ v : ℂ} (hσ : 0 < σ.im) (h : n55b_off σ v) : n27_e_th σ (v + 1 / 2) ≠ 0 :=
  jTheta_ne_zero (Complex.exp_ne_zero _) (n27_e_norm_lt_one hσ) (Complex.exp_ne_zero _)
    (n27_e_u_ne h)

lemma n55b_cexp_lat (σ : ℂ) (m n : ℤ) :
    cexp (2 * π * I * (m + n * σ)) = cexp (2 * π * I * σ) ^ n := by
  rw [n27_e_cexp_zpow, show 2 * π * I * (m + n * σ) = n * (2 * π * I * σ) + m * (2 * π * I) by
    ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n55b_th_zero {σ v : ℂ} (hσ : 0 < σ.im) (h : ¬ n55b_off σ v) :
    ∃ n : ℤ, cexp (2 * π * I * (v + 1 / 2)) = cexp (2 * π * I * σ) ^ n ∧
      n27_e_th σ (v + 1 / 2) = 0 := by
  simp only [n55b_off, not_forall, not_not] at h
  obtain ⟨m, n, e⟩ := h
  refine ⟨n, by rw [e, n55b_cexp_lat], ?_⟩
  rw [n27_e_th, e, n55b_cexp_lat]
  exact jTheta_zpow (Complex.exp_ne_zero _) (n27_e_norm_lt_one hσ) n

lemma n55b_th2_zero (hu : 0 < u.im) (z : ℂ) (hz : n55b_th2 u z = 0) :
    n55b_th1 u z = 0 ∧ deriv (n55b_th2 u) z ≠ 0 := by
  have hs1 := n55b_s1_im hu
  have hs2 := n55b_s2_im hu
  have hu0 := n55b_u_ne_zero hu
  have h2 : ¬ n55b_off (n55b_s2 u) (z / u) := fun h ↦ n55b_th_ne hs2 h hz
  have h1 : ¬ n55b_off (n55b_s1 u) z := fun h ↦ h2 ((n55b_off_iff hu).1 h)
  refine ⟨(n55b_th_zero hs1 h1).choose_spec.2, ?_⟩
  obtain ⟨n, hn, -⟩ := n55b_th_zero hs2 h2
  set q := cexp (2 * π * I * n55b_s2 u)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq := n27_e_norm_lt_one hs2
  have hg : HasDerivAt (fun z ↦ cexp (2 * π * I * (z / u + 1 / 2)))
      (cexp (2 * π * I * (z / u + 1 / 2)) * (2 * π * I * (1 / u))) z := by
    have : HasDerivAt (fun z : ℂ ↦ 2 * π * I * (z / u + 1 / 2)) (2 * π * I * (1 / u)) z := by
      have := ((hasDerivAt_id z).div_const u).add_const (1 / 2 : ℂ)
      simpa using this.const_mul (2 * π * I)
    exact this.cexp
  have hj : HasDerivAt (jTheta q) (deriv (jTheta q) (cexp (2 * π * I * (z / u + 1 / 2))))
      (cexp (2 * π * I * (z / u + 1 / 2))) :=
    (differentiableAt_jTheta hq (Complex.exp_ne_zero _)).hasDerivAt
  have hc := hj.comp z hg
  have e : n55b_th2 u = jTheta q ∘ fun z ↦ cexp (2 * π * I * (z / u + 1 / 2)) := by
    funext z; rfl
  rw [e, hc.deriv, hn]
  refine mul_ne_zero (deriv_jTheta_zpow_ne_zero hq0 hq n) (mul_ne_zero (zpow_ne_zero _ hq0) ?_)
  exact mul_ne_zero n27_e_two_pi_I_ne_zero (one_div_ne_zero hu0)

lemma n55b_th1_add_one (u w : ℂ) : n55b_th1 u (w + 1) = n55b_th1 u w := by
  rw [n55b_th1, n55b_th1, show w + 1 + 1 / 2 = w + 1 / 2 + 1 by ring, n27_e_th_add_one]

lemma n55b_th1_add_u (hu : 0 < u.im) (w : ℂ) :
    n55b_th1 u (w + u) = -(n55b_th1 u w / (cexp (π * I * u) * cexp (2 * π * I * w) ^ 2)) := by
  have hs := n55b_s1_im hu
  have e : w + u + 1 / 2 = w + 1 / 2 + n55b_s1 u + n55b_s1 u - 1 := by
    rw [n55b_s1]; ring
  rw [n55b_th1, n55b_th1, e]
  have h1 := n27_e_th_add_one (n55b_s1 u) (w + 1 / 2 + n55b_s1 u + n55b_s1 u - 1)
  rw [sub_add_cancel] at h1
  rw [← h1, n27_e_th_add_sigma hs, n27_e_th_add_sigma hs]
  have ex : cexp (2 * π * I * (w + 1 / 2)) = -cexp (2 * π * I * w) := n55b_cexp_two_half w
  have exs : cexp (2 * π * I * (w + 1 / 2 + n55b_s1 u)) =
      cexp (π * I * u) * cexp (2 * π * I * w) := by
    rw [mul_add, Complex.exp_add, ex, n55b_q1]; ring
  rw [ex, exs]
  have h0 : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have h0' : cexp (π * I * u) ≠ 0 := Complex.exp_ne_zero _
  generalize n27_e_th (n55b_s1 u) (w + 1 / 2) = t
  field_simp

/-! ### The right side `F` of Proposition M₂ and its functional equations -/

/-- The right side of Proposition M₂:
`F(w) = −i·R^{−1/8}·𝒜(w)/(√2·Θ(−R)) + (−2iu)^{−1/2}·P^{−1/8}·e^{2πiw²/u}·ℬ(w)/Θ(−P)`. -/
def n55b_F (u w : ℂ) : ℂ :=
  -I * cexp (-(π * I * u / 8)) * n55b_calA u w / ((√2 : ℝ) * n27_e_Th0 (n55b_s1 u)) +
    (-2 * I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / (8 * u)) * cexp (2 * π * I * w ^ 2 / u) *
      n55b_calB u w / n27_e_Th0 (n55b_s2 u)

lemma n55b_Th0_ne {σ : ℂ} (hσ : 0 < σ.im) : n27_e_Th0 σ ≠ 0 := n27_e_Th0_ne_zero hσ

theorem n55b_F_add_one (hu : 0 < u.im) (hw : n55b_off (n55b_s1 u) w) :
    n55b_F u w + n55b_F u (w + 1) = (-2 * I * u) ^ (-(1 / 2) : ℂ) *
      (cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) + cexp (2 * π * I * (w + 3 / 4) ^ 2 / u)) := by
  have hu0 := n55b_u_ne_zero hu
  have h2 := n55b_Th0_ne (n55b_s2_im hu)
  have hB := n55b_calB_add_one hu ((n55b_off_iff hu).1 hw)
  rw [n55b_F, n55b_F, n55b_calA_add_one, hB]
  set P := cexp (-(π * I / u))
  have f1 : cexp (2 * π * I * (w + 1) ^ 2 / u) * P ^ 2 * cexp (-(4 * π * I * w / u)) =
      cexp (2 * π * I * w ^ 2 / u) := by
    rw [sq P]; simp only [P, ← Complex.exp_add]; congr 1; field_simp; ring
  have f2 : cexp (π * I / (8 * u)) * cexp (2 * π * I * (w + 1) ^ 2 / u) * P ^ 2 *
      cexp (-(3 * π * I * w / u)) = cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) := by
    rw [sq P]; simp only [P, ← Complex.exp_add]; congr 1; field_simp; ring
  have f3 : cexp (π * I / (8 * u)) * cexp (2 * π * I * (w + 1) ^ 2 / u) * P *
      cexp (-(π * I * w / u)) = cexp (2 * π * I * (w + 3 / 4) ^ 2 / u) := by
    simp only [P, ← Complex.exp_add]; congr 1; field_simp; ring
  have hΘ : (n27_e_Th0 (n55b_s2 u))⁻¹ * n27_e_Th0 (n55b_s2 u) = 1 := inv_mul_cancel₀ h2
  set c := (-2 * I * u) ^ (-(1 / 2) : ℂ)
  linear_combination (-(c * cexp (π * I / (8 * u)) / n27_e_Th0 (n55b_s2 u) * n55b_calB u w)) * f1 +
    (c * (n27_e_Th0 (n55b_s2 u))⁻¹ * n27_e_Th0 (n55b_s2 u)) * f2 +
    (c * (n27_e_Th0 (n55b_s2 u))⁻¹ * n27_e_Th0 (n55b_s2 u)) * f3 +
    c * (cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) + cexp (2 * π * I * (w + 3 / 4) ^ 2 / u)) * hΘ

theorem n55b_F_add_u (hu : 0 < u.im) (hw : n55b_off (n55b_s1 u) w) :
    n55b_F u w + cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * n55b_F u (w + u) =
      ((√2 : ℝ) : ℂ)⁻¹ * (cexp (-(π * I * u / 8)) * cexp (-(π * I * w)) +
        cexp (-(9 * π * I * u / 8)) * cexp (-(3 * π * I * w))) := by
  have hu0 := n55b_u_ne_zero hu
  have h1 := n55b_Th0_ne (n55b_s1_im hu)
  have h2 := n55b_Th0_ne (n55b_s2_im hu)
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hA := n55b_calA_add_u hu hw
  rw [n55b_F, n55b_F, n55b_calB_add_u hu]
  have f1 : cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) *
      cexp (2 * π * I * (w + u) ^ 2 / u) = cexp (2 * π * I * w ^ 2 / u) := by
    simp only [← Complex.exp_add]; congr 1; field_simp; ring
  have f2 : cexp (-(π * I * u / 8)) * cexp (-(π * I * u)) = cexp (-(9 * π * I * u / 8)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hΘ : (n27_e_Th0 (n55b_s1 u))⁻¹ * n27_e_Th0 (n55b_s1 u) = 1 := inv_mul_cancel₀ h1
  have hI : I * I = -1 := I_mul_I
  set c := (-2 * I * u) ^ (-(1 / 2) : ℂ)
  set r := ((√2 : ℝ) : ℂ)
  set e8 := cexp (-(π * I * u / 8))
  set X := cexp (-(π * I * w)) + cexp (-(π * I * u)) * cexp (-(3 * π * I * w))
  linear_combination (-I * e8 / (r * n27_e_Th0 (n55b_s1 u))) * hA -
    (c * cexp (π * I / (8 * u)) / n27_e_Th0 (n55b_s2 u) * n55b_calB u w) * f1 +
    r⁻¹ * e8 * X * (-I * I) * hΘ - r⁻¹ * e8 * X * hI + r⁻¹ * cexp (-(3 * π * I * w)) * f2

/-! ### The cancellation of the residues at `w = ½` -/

lemma n55b_c_mul (hu : 0 < u.im) :
    (-2 * I * u) ^ (-(1 / 2) : ℂ) * u * ((√2 : ℝ) : ℂ) = I * (-I * u) ^ (1 / 2 : ℂ) := by
  have hu0 := n55b_u_ne_zero hu
  rw [show -2 * I * u = ((2 : ℝ) : ℂ) * (-I * u) by push_cast; ring,
    n55b_real_mul_cpow (by norm_num)]
  have h2 : ((2 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * ((√2 : ℝ) : ℂ) = 1 := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
      ← Real.rpow_add (by norm_num)]
    norm_num
  set a := (-I * u) ^ (1 / 2 : ℂ) with ha
  have ha0 : a ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by simp) hu0))
  have ha2 : a * a = -I * u := by
    rw [ha, ← Complex.cpow_add _ _ (mul_ne_zero (by simp) hu0)]; norm_num
  have hinv : (-I * u) ^ (-(1 / 2) : ℂ) = a⁻¹ := by rw [ha, Complex.cpow_neg]
  rw [hinv]
  field_simp
  linear_combination u * h2 - I * ha2 + u * I_sq

/-- The residues of `F` at `w = ½` cancel: `[κ₁ + κ₂·u]/(2πi) = 0` (v66 §3, by (J″)). -/
lemma n55b_res_cancel (hu : 0 < u.im) :
    -I * cexp (-(π * I * u / 8)) / ((√2 : ℝ) * n27_e_Th0 (n55b_s1 u)) *
        (I * (-I / (2 * π * I))) +
      (-2 * I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / (8 * u)) / n27_e_Th0 (n55b_s2 u) *
        cexp (2 * π * I * (1 / 2) ^ 2 / u) *
          (u * (-I * n27_e_qp (n55b_s2 u) (1 / 2) / (2 * π * I))) = 0 := by
  have hu0 := n55b_u_ne_zero hu
  have h1 := n55b_Th0_ne (n55b_s1_im hu)
  have h2 := n55b_Th0_ne (n55b_s2_im hu)
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hpi : (2 * π * I : ℂ) ≠ 0 := n27_e_two_pi_I_ne_zero
  have hQ : cexp (2 * π * I * (1 / 2) ^ 2 / u) * n27_e_qp (n55b_s2 u) (1 / 2) = I := by
    rw [n27_e_qp, ← Complex.exp_add, n55b_s2, show 2 * π * I * (1 / 2) ^ 2 / u +
      2 * π * I * (1 / 2) * ((u - 1) / (2 * u)) = π * I / 2 by field_simp; ring,
      cexp_pi_I_div_two]
  have hAB : cexp (-(π * I * u / 8)) * cexp (π * I * u / 8) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have hCD : cexp (π * I / (8 * u)) * cexp (-(π * I / (8 * u))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have hJ := n55b_J2 hu
  have hcu := n55b_c_mul hu
  generalize cexp (-(π * I * u / 8)) = A at hAB ⊢
  generalize cexp (π * I * u / 8) = B at hAB hJ ⊢
  generalize cexp (π * I / (8 * u)) = C at hCD ⊢
  generalize cexp (-(π * I / (8 * u))) = D at hCD hJ ⊢
  generalize cexp (2 * π * I * (1 / 2) ^ 2 / u) = Q at hQ ⊢
  generalize n27_e_qp (n55b_s2 u) (1 / 2) = Qp at hQ ⊢
  generalize n27_e_Th0 (n55b_s1 u) = T1 at h1 hJ ⊢
  generalize n27_e_Th0 (n55b_s2 u) = T2 at h2 hJ ⊢
  generalize (-2 * I * u) ^ (-(1 / 2) : ℂ) = c at hcu ⊢
  generalize (-I * u) ^ (1 / 2 : ℂ) = a at hJ hcu ⊢
  generalize ((√2 : ℝ) : ℂ) = r at hr hcu ⊢
  have hT2 : T2 = a * B * T1 * C := by linear_combination C * hJ - T2 * hCD
  have key : c * C * u * r * T1 = I * A * T2 := by
    rw [hT2]; linear_combination (C * T1) * hcu - (I * a * T1 * C) * hAB
  have hQ' : Qp = I / Q := by
    have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, zero_mul] at hQ; exact I_ne_zero hQ.symm
    field_simp; linear_combination hQ
  rw [hQ']
  have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, zero_mul] at hQ; exact I_ne_zero hQ.symm
  field_simp
  linear_combination (-I) * key

/-! ### Proposition M₂ -/

lemma n55b_K_diff (hu : 0 < u.im) : Differentiable ℂ (n55b_K u) := by
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have e : n55b_K u = fun w ↦ 1 / 4 * (mordellH (w - 1 / 4) (u / 2) +
      mordellH (w + 1 / 4) (u / 2)) := funext (n55b_K_eq hu)
  rw [e]
  have hh := differentiable_mordellH hu2
  exact ((hh.comp (differentiable_id.sub_const _)).add
    (hh.comp (differentiable_id.add_const _))).const_mul _

lemma n55b_zero_of_off {f : ℂ → ℂ} (hf : Continuous f) (σ : ℂ)
    (h : ∀ w, n55b_off σ w → f w = 0) (w : ℂ) : f w = 0 := by
  have hc : Continuous fun x ↦ f (x - 1 / 2) := hf.comp (continuous_id.sub continuous_const)
  have := n27_e_eq_zero_of_lat hc σ (fun x hx ↦ h (x - 1 / 2) (by
    intro m n e; exact hx m n (by rw [← e]; ring))) (w + 1 / 2)
  simpa using this

lemma n55b_off_add_u (hw : n55b_off (n55b_s1 u) w) : n55b_off (n55b_s1 u) (w + u) := by
  have e : w + u = w + n55b_s1 u + n55b_s1 u - 1 := by rw [n55b_s1]; ring
  rw [e]; exact n55b_off_sub_one (n55b_off_add_s (n55b_off_add_s hw))

lemma n55b_half_sub_s2 (hu : 0 < u.im) : (1 : ℂ) / 2 - n55b_s2 u = 1 / 2 / u := by
  have := n55b_u_ne_zero hu
  rw [n55b_s2]; field_simp; ring

lemma n55b_tendsto_div (hu : 0 < u.im) :
    Tendsto (fun w ↦ w / u) (𝓝[≠] (1 / 2)) (𝓝[≠] (1 / 2 - n55b_s2 u)) := by
  have hu0 := n55b_u_ne_zero hu
  rw [n55b_half_sub_s2 hu]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Continuous (fun w : ℂ ↦ w / u) := by fun_prop
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    intro h
    exact hw (by simpa [div_left_inj₀ hu0] using h)

theorem n55b_K_eq_F (hu : 0 < u.im) (w : ℂ) (hw : n55b_off (n55b_s1 u) w) :
    n55b_K u w = n55b_F u w := by
  have hs1 := n55b_s1_im hu
  have hs2 := n55b_s2_im hu
  have hu0 := n55b_u_ne_zero hu
  obtain ⟨T, hT, hTe⟩ := n55b_exists_div (n55b_th1_diff hu) (n55b_th2_diff hu)
    (n55b_th2_zero hu)
  set κ1 := -I * cexp (-(π * I * u / 8)) / ((√2 : ℝ) * n27_e_Th0 (n55b_s1 u)) with hκ1
  set κ2 := (-2 * I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / (8 * u)) / n27_e_Th0 (n55b_s2 u)
    with hκ2
  set N : ℂ → ℂ := fun w ↦ κ1 * n55b_NA (n55b_s1 u) (w + 1 / 2) +
    κ2 * cexp (2 * π * I * w ^ 2 / u) * T w * (-I * n55b_NA (n55b_s2 u) (w / u + 1 / 2))
    with hN
  have hNd : Differentiable ℂ N := by
    have h1 := (n55b_NA_diff hs1).comp (differentiable_id.add_const (1 / 2 : ℂ))
    have h2 := (n55b_NA_diff hs2).comp ((differentiable_id.div_const u).add_const (1 / 2 : ℂ))
    have h3 : Differentiable ℂ fun w : ℂ ↦ κ2 * cexp (2 * π * I * w ^ 2 / u) := by fun_prop
    exact (h1.const_mul κ1).add ((h3.mul hT).mul (h2.const_mul (-I)))
  have hKd := n55b_K_diff hu
  set E : ℂ → ℂ := fun w ↦ n55b_th1 u w * n55b_K u w - N w with hE
  have hEd : Differentiable ℂ E := ((n55b_th1_diff hu).mul hKd).sub hNd
  have hthF : ∀ w, n55b_off (n55b_s1 u) w → n55b_th1 u w * n55b_F u w = N w := by
    intro w hw
    have hA : n55b_th1 u w * n55b_calA u w = n55b_NA (n55b_s1 u) (w + 1 / 2) := by
      rw [n55b_th1, n55b_calA, n55b_a_eq, ← n55b_th_mul_A hs1 hw, ← mul_assoc I,
        show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul]
    have hB : n55b_th2 u w * n55b_calB u w = -I * n55b_NA (n55b_s2 u) (w / u + 1 / 2) := by
      rw [n55b_th2, n55b_calB, n55b_a_eq, ← n55b_th_mul_A hs2 ((n55b_off_iff hu).1 hw)]
      ring
    rw [hTe w] at hA ⊢
    simp only [hN, n55b_F]
    linear_combination κ1 * hA + κ2 * cexp (2 * π * I * w ^ 2 / u) * T w * hB
  have hEeq : ∀ w, n55b_off (n55b_s1 u) w →
      E w = n55b_th1 u w * (n55b_K u w - n55b_F u w) := by
    intro w hw
    simp only [hE]
    rw [mul_sub, hthF w hw]
  have hE1 : ∀ w, E (w + 1) = -E w := by
    intro w
    have hc : Continuous fun w ↦ E (w + 1) + E w :=
      (hEd.continuous.comp (continuous_id.add continuous_const)).add hEd.continuous
    have := n55b_zero_of_off hc (n55b_s1 u) (fun w hw ↦ by
      rw [hEeq _ (n55b_off_add_one hw), hEeq _ hw, n55b_th1_add_one]
      have a := n55b_K_add_one hu w
      have b := n55b_F_add_one hu hw
      linear_combination n55b_th1 u w * a - n55b_th1 u w * b) w
    linear_combination this
  have hEu : ∀ w, E (w + u) = cexp (π * I * u) * E w := by
    intro w
    have hc : Continuous fun w ↦ E (w + u) - cexp (π * I * u) * E w :=
      (hEd.continuous.comp (continuous_id.add continuous_const)).sub
        (continuous_const.mul hEd.continuous)
    have := n55b_zero_of_off hc (n55b_s1 u) (fun w hw ↦ by
      rw [hEeq _ (n55b_off_add_u hw), hEeq _ hw, n55b_th1_add_u hu, div_eq_mul_inv]
      have f : (cexp (π * I * u) * cexp (2 * π * I * w) ^ 2)⁻¹ =
          cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * cexp (π * I * u) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [sq]; simp only [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
      rw [f]
      have a := n55b_K_add_u hu w
      have b := n55b_F_add_u hu hw
      linear_combination (-(n55b_th1 u w) * cexp (π * I * u)) * a -
        (-(n55b_th1 u w) * cexp (π * I * u)) * b) w
    linear_combination this
  -- `e^{−πiw}E(w)` is doubly periodic, hence constant
  set H : ℂ → ℂ := fun w ↦ cexp (-(π * I * w)) * E w with hH
  have hHd : Differentiable ℂ H := fun w ↦
    ((Complex.differentiable_exp.comp (by fun_prop)) w).mul (hEd w)
  have hH1 : ∀ w, H (w + 1) = H w := fun w ↦ by
    simp only [hH, hE1]
    rw [show -(π * I * (w + 1)) = -(π * I * w) - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  have hHu : ∀ w, H (w + u) = H w := fun w ↦ by
    simp only [hH, hEu]
    have e : cexp (-(π * I * (w + u))) * cexp (π * I * u) = cexp (-(π * I * w)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination E w * e
  obtain ⟨C, hC⟩ := bounded_of_norm_periodic hHd.continuous hu (fun w ↦ by rw [hH1])
    (fun w ↦ by rw [hHu])
  have hconst : ∀ w w', H w = H w' := hHd.apply_eq_apply_of_bounded (by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩)
  -- `E(½) = 0`: the residues of `F` at `½` cancel
  have hth0 : n55b_th1 u (1 / 2) = 0 := by
    have hn : ¬ n55b_off (n55b_s1 u) (1 / 2) := fun h ↦ h 1 0 (by norm_num)
    exact (n55b_th_zero hs1 hn).choose_spec.2
  have hslope : Tendsto (fun w ↦ n55b_th1 u w / (w - 1 / 2)) (𝓝[≠] (1 / 2))
      (𝓝 (deriv (n55b_th1 u) (1 / 2))) := by
    have := hasDerivAt_iff_tendsto_slope.mp ((n55b_th1_diff hu) (1 / 2)).hasDerivAt
    refine this.congr' (Eventually.of_forall fun w ↦ ?_)
    rw [slope_def_field, hth0, sub_zero]
  have hD : Tendsto (fun w ↦ (w - 1 / 2) * (n55b_K u w - n55b_F u w)) (𝓝[≠] (1 / 2))
      (𝓝 0) := by
    have t1 : Tendsto (fun w ↦ (w - 1 / 2) * n55b_K u w) (𝓝[≠] (1 / 2)) (𝓝 0) := by
      have hc : Continuous fun w ↦ (w - 1 / 2) * n55b_K u w :=
        (continuous_id.sub continuous_const).mul hKd.continuous
      convert n55b_tendsto_cont hc (1 / 2) using 2
      simp
    have t2 := n55b_a_res_half hs1
    have t3 := (n55b_a_res_half_sub hs2).comp (n55b_tendsto_div hu)
    have t4 : Tendsto (fun w ↦ cexp (2 * π * I * w ^ 2 / u)) (𝓝[≠] (1 / 2))
        (𝓝 (cexp (2 * π * I * (1 / 2) ^ 2 / u))) := n55b_tendsto_cont (by fun_prop) _
    have hlim := t1.sub (((t2.const_mul I).const_mul κ1).add
      ((t4.const_mul κ2).mul (t3.const_mul u)))
    have hv : κ1 * (I * (-I / (2 * π * I))) + κ2 * cexp (2 * π * I * (1 / 2) ^ 2 / u) *
        (u * (-I * n27_e_qp (n55b_s2 u) (1 / 2) / (2 * π * I))) = 0 := n55b_res_cancel hu
    rw [hv, sub_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun w ↦ ?_)
    have e : u * (w / u - (1 / 2 - n55b_s2 u)) = w - 1 / 2 := by
      rw [n55b_half_sub_s2 hu]; field_simp
    simp only [Function.comp_apply, n55b_F, n55b_calA, n55b_calB]
    rw [← e]
    ring
  have hEhalf : E (1 / 2) = 0 := by
    have h1 : Tendsto E (𝓝[≠] (1 / 2)) (𝓝 (E (1 / 2))) := n55b_tendsto_cont hEd.continuous _
    have h2 : Tendsto E (𝓝[≠] (1 / 2)) (𝓝 (deriv (n55b_th1 u) (1 / 2) * 0)) := by
      refine (hslope.mul hD).congr' ?_
      filter_upwards [n55b_eventually_off hs1 (1 / 2), self_mem_nhdsWithin] with w hw hw0
      rw [hEeq w hw]
      have : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hw0
      rw [div_mul_eq_mul_div, div_eq_iff this]
      ring
    rw [mul_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hEw : E w = 0 := by
    have h := hconst w (1 / 2)
    simp only [hH, hEhalf, mul_zero, mul_eq_zero, Complex.exp_ne_zero, false_or] at h
    exact h
  rw [hEeq w hw] at hEw
  have hth : n55b_th1 u w ≠ 0 := n55b_th_ne hs1 hw
  exact sub_eq_zero.1 ((mul_eq_zero.1 hEw).resolve_left hth)

/-- **Proposition M₂** (v66 §3): for `Im u > 0` and all `w`,
`K(w) = −i·R^{−1/8}·𝒜(w)/(√2·Θ(−R)) + (−2iu)^{−1/2}·P^{−1/8}·e^{2πiw²/u}·ℬ(w)/Θ(−P)`.

Scope: `K = n55b_K u` (Lemma P23), `𝒜 = i·a(·; −R)`, `ℬ = a(·/u; −P)` the series of the text
(`n55b_calA`, `n55b_calB`), `Θ(−R) = n27_e_Th0 s₁`, `Θ(−P) = n27_e_Th0 s₂`, `R^a = e^{πiau}`,
`P^a = e^{−πia/u}`, principal value of `(−2iu)^{−1/2}`. The identity is stated for `w` off the
pole set `½ + ℤ + ℤ(u + 1)/2` (`n55b_off`), where the series define the right side `F(w)`
(`n55b_F`); the second clause says that `F(w) → K(w₀)` as `w → w₀` for every `w₀`, i.e. `F`
extends to the entire function `K` (the text's "for all w"). The proof removes the poles with
theta functions and uses the residue cancellation of the text only at `w = ½` (module
docstring). Not tagged: `v66 Proposition M₂` is not a node of `docs/results-graph.json`. -/
theorem n55b_propositionM2 (hu : 0 < u.im) :
    (∀ w, n55b_off (n55b_s1 u) w →
      n55b_K u w = -I * cexp (-(π * I * u / 8)) * n55b_calA u w /
          ((√2 : ℝ) * n27_e_Th0 (n55b_s1 u)) +
        (-2 * I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / (8 * u)) *
          cexp (2 * π * I * w ^ 2 / u) * n55b_calB u w / n27_e_Th0 (n55b_s2 u)) ∧
    ∀ w₀, Tendsto (n55b_F u) (𝓝[≠] w₀) (𝓝 (n55b_K u w₀)) := by
  refine ⟨fun w hw ↦ n55b_K_eq_F hu w hw, fun w₀ ↦ ?_⟩
  refine (n55b_tendsto_cont (n55b_K_diff hu).continuous w₀).congr' ?_
  filter_upwards [n55b_eventually_off (n55b_s1_im hu) w₀] with w hw
  exact n55b_K_eq_F hu w hw

/-! ### Theorem 51 -/

/-- `N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` (v66 notation; Lemma P11 (i) of v58). -/
def n55b_N2 (u : ℂ) : ℂ :=
  (√2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ),
    cexp (π * I * u * (w : ℂ) ^ 2 / 2) * cosh (π * w / 2) / cosh (π * w)

lemma n55b_mordellHKer_neg (z τ : ℂ) (x : ℝ) :
    mordellHKer z τ ((-x : ℝ) : ℂ) = mordellHKer (-z) τ x := by
  rw [mordellHKer, mordellHKer, Complex.ofReal_neg, show (π : ℂ) * -(x : ℂ) = -(π * x) by ring,
    Complex.cosh_neg]
  congr 2; ring

lemma n55b_ker_pair (u : ℂ) (x : ℝ) :
    mordellHKer (-(1 / 4)) (u / 2) x + mordellHKer (1 / 4) (u / 2) x =
      2 * (cexp (π * I * u * (x : ℂ) ^ 2 / 2) * cosh (π * x / 2) / cosh (π * x)) := by
  rw [mordellHKer, mordellHKer, ← add_div]
  have e1 : cexp (π * I * (u / 2) * (x : ℂ) ^ 2 - 2 * π * -(1 / 4) * x) =
      cexp (π * I * u * (x : ℂ) ^ 2 / 2) * cexp (π * x / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (π * I * (u / 2) * (x : ℂ) ^ 2 - 2 * π * (1 / 4) * x) =
      cexp (π * I * u * (x : ℂ) ^ 2 / 2) * cexp (-(π * x / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2, Complex.cosh.eq_1 (_ / 2)]
  ring

/-- `N₂(u) = √2·K(0)`. -/
theorem n55b_N2_eq (hu : 0 < u.im) : n55b_N2 u = (√2 : ℝ) * n55b_K u 0 := by
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have hi1 := integrable_mordellHKer (1 / 4 : ℂ) hu2
  have hi2 := integrable_mordellHKer (-(1 / 4) : ℂ) hu2
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi1.integrableOn hi1.integrableOn
  have hneg := integral_comp_neg_Ioi 0 (fun x : ℝ ↦ mordellHKer (1 / 4) (u / 2) x)
  rw [neg_zero] at hneg
  simp only [n55b_mordellHKer_neg] at hneg
  have hadd := integral_add hi2.integrableOn hi1.integrableOn (μ := volume.restrict (Set.Ioi 0))
  simp only [n55b_ker_pair] at hadd
  rw [integral_const_mul] at hadd
  have hK : n55b_K u 0 = 1 / 2 * mordellH (1 / 4) (u / 2) := by
    rw [n55b_K_eq hu, zero_sub, zero_add, mordellH_neg]; ring
  rw [hK, mordellH, ← hsplit, ← hneg, n55b_N2]
  linear_combination ((√2 : ℝ) : ℂ) / 2 * hadd

/-- `a(0; q) = Θ(q)·𝔪(q)`. -/
lemma n55b_a_zero {s : ℂ} (hs : 0 < s.im) :
    n55b_a s 0 = n27_e_Th0 s * n14_frakm (cexp (2 * π * I * s)) := by
  have hq0 : cexp (2 * π * I * s) ≠ 0 := Complex.exp_ne_zero _
  have h := hasSum_lambert_neg_one (two_ne_zero) hq0 (n27_e_norm_lt_one hs)
  rw [n27_e_Th0_eq hs, n14_frakm, ← h.tsum_eq, n55b_a]
  simp only [mul_zero, Complex.exp_zero, one_mul]
  refine tsum_congr fun n ↦ ?_
  rw [n27_e_qp_tri, n27_e_qp_int]

lemma n55b_sqrt2_c (hu : 0 < u.im) :
    ((√2 : ℝ) : ℂ) * (-2 * I * u) ^ (-(1 / 2) : ℂ) = (-I * u) ^ (-(1 / 2) : ℂ) := by
  have hu0 := n55b_u_ne_zero hu
  have h := n55b_c_mul hu
  set a := (-I * u) ^ (1 / 2 : ℂ) with ha
  have ha0 : a ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by simp) hu0))
  have ha2 : a * a = -I * u := by
    rw [ha, ← Complex.cpow_add _ _ (mul_ne_zero (by simp) hu0)]; norm_num
  rw [Complex.cpow_neg (-I * u), ← ha]
  have hu' : u = I * (a * a) := by rw [ha2]; ring_nf; rw [I_sq]; ring
  generalize (-2 * I * u) ^ (-(1 / 2) : ℂ) = c at h ⊢
  rw [hu'] at h
  field_simp
  have hI : I ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hI ha0)
  linear_combination h

/-- **Theorem 51** (v66 §4): for `Im u > 0`, `R = e^{πiu}`, `P = e^{−πi/u}`,
`R^{−1/8}·𝔪(−R) + c(u)·P^{−1/8}·𝔪(−P) = N₂(u)`.

Scope: as in the text, with `R^{−1/8} = e^{−πiu/8}`, `P^{−1/8} = e^{πi/(8u)}`,
`c(u) = (−iu)^{−1/2}` (principal value), `𝔪(q) = m(1, q, −1)` (`n14_frakm`) and
`N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` (`n55b_N2`; the text's notation section
takes this integral, Lemma P11 (i) of v58, as the definition of `N₂`; the period integral
`k₂·Π₂(−u)` of v57 is not formalised). Proof as in the text: Proposition M₂ at `w = 0`
(`n55b_propositionM2`), `a(0; q) = Θ(q)·𝔪(q)` and `N₂ = √2·K(0)`.
[formalises: v66 Theorem 51] -/
theorem n55b_theorem51 (hu : 0 < u.im) :
    cexp (-(π * I * u / 8)) * n14_frakm (-cexp (π * I * u)) +
        (-I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / (8 * u)) *
          n14_frakm (-cexp (-(π * I / u))) = n55b_N2 u := by
  have hs1 := n55b_s1_im hu
  have hs2 := n55b_s2_im hu
  have h0 : n55b_off (n55b_s1 u) 0 := by
    intro m n e
    have him := congrArg Complex.im e
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      zero_add, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero] at him
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.1 him.symm with h | h
      · exact h
      · exact absurd h hs1.ne'
    have hn' : n = 0 := by exact_mod_cast hn
    rw [hn', Int.cast_zero, zero_mul, add_zero, zero_add] at e
    have h2 : (2 : ℂ) * m = 1 := by rw [← e]; norm_num
    have h3 : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  have hM := n55b_K_eq_F hu 0 h0
  have hA : n55b_calA u 0 = I * (n27_e_Th0 (n55b_s1 u) * n14_frakm (-cexp (π * I * u))) := by
    rw [n55b_calA, n55b_a_zero hs1, n55b_q1]
  have hB : n55b_calB u 0 = n27_e_Th0 (n55b_s2 u) * n14_frakm (-cexp (-(π * I / u))) := by
    rw [n55b_calB, zero_div, n55b_a_zero hs2, n55b_q2 hu]
  have h1 := n55b_Th0_ne hs1
  have h2 := n55b_Th0_ne hs2
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hr2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [n55b_N2_eq hu, hM, n55b_F, hA, hB, ← n55b_sqrt2_c hu]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one]
  field_simp
  linear_combination cexp (-(π * I * u / 8)) * n14_frakm (-cexp (π * I * u)) * I_sq

end MockTheta.N55
