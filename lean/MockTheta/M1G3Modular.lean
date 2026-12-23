module

public import MockTheta.G3BoundaryThm
public import QSeries.Modular.ThetaQuotient
public import QSeries.Modular.ThetaCusp
public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# Modularity of the forms `M^±` of v238 (4.1)

For `a, A ∈ ℤ`, `b, B ≥ 1`, `δ ∈ ℤ` (`ε = (−1)^δ`) and `τ ∈ ℍ`, `q = e^{2πiτ}`, `σ = Bτ`,
`Q = q^B`, `x = ζ_b^a q^A`, `Q_h = ε e^{πiBτ}`, the form of v238 (4.1) is
`M(τ) = (Q; Q)_∞² j(Q_h, Q)² / (x j(xQ_h, Q)² j(x, Q))` (`m1_M`, built from `g3_Mf`). With
`α = A/B`, `β = a/b`:

* `m1_G_eq`: `G(τ) := e^{−πi(3α² − 3α)σ} M(τ) (Q; Q)_∞` equals
  `−(2π)⁻¹ e^{πi(3αβ + αδ − β + 1/2)} · thetaD(σ) Θ_{(−1/2, δ/2)}(σ)² /
  (Θ_{(α − 1/2, β + δ/2)}(σ)² Θ_{(α − 1, β)}(σ))`, a quotient of theta functions with
  characteristics and of `thetaD = −2πη³`;
* `m1_G_transform`: `G(γτ) = (cτ + d) G(τ)` for all `γ ∈ Γ(8B³b²)`;
* `m1_G_differentiableOn`, `m1_G_cusp`: `G` is holomorphic on `ℍ` and `(cτ + d)⁻¹ G(γτ)` is
  `O(e^{K Im τ})` at every cusp (when `j(xQ_h, Q) ≢ 0`; otherwise `G = 0`, `m1_G_degenerate`);
* `m1_modular`: the three properties together under the assumptions of Theorem 251;
* `m1_M_eq_H`, `m1_H_transform`, `m1_modular_half`: `M = q^{B(3α² − 3α + 1/12)/2} H` with
  `H = G/η(Bτ)` of weight `1/2` (multiplier of modulus 1 on `Γ(8B³b²)`, via `eta_transform`),
  holomorphic on `ℍ`, with moderate growth at every cusp;
* `m1_Mpm_eq`: on the ray `q = ζ_k^h e^{−t}` the functions `g3_Mpm (±1)` of Corollaries 103 and
  104 are `m1_M` at `τ = h/k + it/(2π)`, with `δ = 0` for `ε = 1` and `δ = 1` for `ε = −1`;
* `corollary103_modular`, `corollary104_modular`: v238 Corollary 103 and v242 Corollary 104 with
  the modularity of `M^±` (the limits from `MockTheta.G3`, cited hypotheses as there).

So `M^±(τ) = e^{πi(3α² − 3α)Bτ} G(τ) / (q^B; q^B)_∞` with `G` of weight 1 and trivial
multiplier on `Γ(8B³b²)`; as `(q^B; q^B)_∞ = q^{−B/24} η(Bτ)`, `M^±` transforms like
`1/η(Bτ)` (weight `1/2`) up to the factor `q^{B(3α² − 3α + 1/12)/2}`, a rational power of `q`.
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Analytic MockTheta.G3
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.M1

/-- `M(τ)` of v238 (4.1) as a function of `τ`, with `ε = (−1)^δ`. -/
def m1_M (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (τ : ℂ) : ℂ :=
  g3_Mf (g3_e ((a : ℝ) / b) * qOf τ ^ A) (qOf τ ^ B) ((-1 : ℂ) ^ δ * qOf (B * τ / 2))

/-- `α = A/B`. -/
def m1_α (A : ℤ) (B : ℕ) : ℂ := (A : ℂ) / B

/-- `G(τ) = e^{−πi(3α² − 3α)Bτ} M(τ) (q^B; q^B)_∞`. -/
def m1_G (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (τ : ℂ) : ℂ :=
  cexp (-(π * I * (3 * m1_α A B ^ 2 - 3 * m1_α A B) * (B * τ))) * m1_M δ a b A B τ *
    qPochhammerInf (qOf τ ^ B) (qOf τ ^ B)

/-- The theta quotient `thetaD(σ) Θ_{(−1/2, δ/2)}(σ)² / (Θ_{(α−1/2, β+δ/2)}(σ)² Θ_{(α−1, β)}(σ))`
at `σ = Bτ`. -/
def m1_F (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (τ : ℂ) : ℂ :=
  thetaD (B * τ) * thetaChar (-1 / 2) (δ / 2) (B * τ) ^ 2 /
    (thetaChar (m1_α A B - 1 / 2) ((a : ℂ) / b + δ / 2) (B * τ) ^ 2 *
      thetaChar (m1_α A B - 1) ((a : ℂ) / b) (B * τ))

/-- The constant `−(2π)⁻¹ e^{πi(3αβ + αδ − β + 1/2)}`. -/
def m1_C (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) : ℂ :=
  -(2 * (π : ℂ))⁻¹ * cexp (π * I * (3 * m1_α A B * (a / b) + m1_α A B * δ - a / b + 1 / 2))

lemma g3_j_eq_jtp (x Q : ℂ) : g3_j x Q = jtp x Q := by
  rw [g3_j, jtp]; ring

lemma exp_combine (Z E1 E2 E3 X0 W K : ℂ)
    (hK : Z + 2 * E1 - X0 - 2 * E2 - E3 + W = K) :
    cexp Z * cexp E1 ^ 2 * (cexp X0)⁻¹ * (cexp E2 ^ 2)⁻¹ * (cexp E3)⁻¹ * cexp W = cexp K := by
  rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← hK]
  congr 1

/-- **`G` is a constant times a theta quotient.** -/
theorem m1_G_eq (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B) {τ : ℂ}
    (hτ : 0 < τ.im) : m1_G δ a b A B τ = m1_C δ a b A B * m1_F δ a b A B τ := by
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  set σ : ℂ := B * τ with hσdef
  have hσ : 0 < σ.im := by
    rw [hσdef]; simpa using mul_pos (show (0 : ℝ) < B by exact_mod_cast hB) hτ
  set α := m1_α A B with hαdef
  set β : ℂ := (a : ℂ) / b with hβdef
  have hQ : qOf τ ^ B = qOf σ := by
    rw [hσdef, qOf, qOf, ← Complex.exp_nat_mul]; ring_nf
  have hx : g3_e ((a : ℝ) / b) * qOf τ ^ A = qOf (α * σ + β) := by
    rw [g3_e, qOf_zpow, qOf, ← Complex.exp_add]
    congr 1
    rw [hαdef, m1_α, hβdef, hσdef]; push_cast; field_simp; ring
  have hh : (-1 : ℂ) ^ δ * qOf (B * τ / 2) = qOf (1 / 2 * σ + δ / 2) := by
    rw [neg_one_zpow_eq, qOf, qOf, ← Complex.exp_add]; congr 1; ring
  have hxh : qOf (α * σ + β) * qOf (1 / 2 * σ + δ / 2) = qOf ((α + 1 / 2) * σ + (β + δ / 2)) := by
    rw [qOf, qOf, qOf, ← Complex.exp_add]; congr 1; ring
  have j1 := jtp_eq_thetaChar (1 / 2) (δ / 2) hσ
  have j2 := jtp_eq_thetaChar (α + 1 / 2) (β + δ / 2) hσ
  have j3 := jtp_eq_thetaChar α β hσ
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num] at j1
  rw [show α + 1 / 2 - 1 = α - 1 / 2 by ring] at j2
  have hP := qPochhammerInf_cube_eq_thetaD σ
  rw [m1_G, m1_M, g3_Mf, hQ, hx, hh, hxh, g3_j_eq_jtp, g3_j_eq_jtp, g3_j_eq_jtp, j1, j2, j3, m1_C,
    m1_F, ← hσdef, ← hβdef]
  set T1 := thetaChar (-1 / 2) (δ / 2) σ
  set T2 := thetaChar (α - 1 / 2) (β + δ / 2) σ
  set T3 := thetaChar (α - 1) β σ
  set P := qPochhammerInf (qOf σ) (qOf σ)
  set Z := -(π * I * (3 * α ^ 2 - 3 * α) * σ)
  set E1 := -(π * I * σ / 4 + π * I * (-1 / 2 * σ + δ / 2 + 1 / 2)) -
    π * I * (-1 / 2 * (δ / 2) + (-1 / 2) ^ 2 * σ)
  set E2 := -(π * I * σ / 4 + π * I * ((α - 1 / 2) * σ + (β + δ / 2) + 1 / 2)) -
    π * I * ((α - 1 / 2) * (β + δ / 2) + (α - 1 / 2) ^ 2 * σ)
  set E3 := -(π * I * σ / 4 + π * I * ((α - 1) * σ + β + 1 / 2)) -
    π * I * ((α - 1) * β + (α - 1) ^ 2 * σ)
  set X0 := 2 * π * I * (α * σ + β)
  rw [show qOf (α * σ + β) = cexp X0 from rfl]
  have hE := exp_combine Z E1 E2 E3 X0 (-(π * I * σ / 4))
    (π * I * (3 * α * β + α * δ - β + 1 / 2)) (by simp only [Z, E1, E2, E3, X0]; ring)
  calc cexp Z * (P ^ 2 * (cexp E1 * T1) ^ 2 /
        (cexp X0 * (cexp E2 * T2) ^ 2 * (cexp E3 * T3))) * P
      = (cexp Z * cexp E1 ^ 2 * (cexp X0)⁻¹ * (cexp E2 ^ 2)⁻¹ * (cexp E3)⁻¹) * P ^ 3 *
          (T1 ^ 2 / (T2 ^ 2 * T3)) := by ring
    _ = (cexp Z * cexp E1 ^ 2 * (cexp X0)⁻¹ * (cexp E2 ^ 2)⁻¹ * (cexp E3)⁻¹ *
          cexp (-(π * I * σ / 4))) * (-(2 * (π : ℂ))⁻¹) * (thetaD σ * T1 ^ 2 / (T2 ^ 2 * T3)) := by
        rw [hP]; ring
    _ = _ := by rw [hE]; ring

lemma m1_F_eq_prod (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B) (w : ℂ) :
    thetaD (B * w) ^ (1 : ℤ) * ∏ i : Fin 3,
      thetaChar ((![-(B * b), 2 * b * A - B * b, 2 * b * A - 2 * B * b] : Fin 3 → ℤ) i /
          ((2 * B * b : ℕ) : ℂ))
        ((![δ * B * b, 2 * B * a + δ * B * b, 2 * B * a] : Fin 3 → ℤ) i / ((2 * B * b : ℕ) : ℂ))
        (B * w) ^ (![2, -2, -1] : Fin 3 → ℤ) i = m1_F δ a b A B w := by
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : ((-(B * b : ℤ) : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = -1 / 2 := by
    push_cast; field_simp
  have e2 : ((2 * b * A - B * b : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = m1_α A B - 1 / 2 := by
    rw [m1_α]; push_cast; field_simp
  have e3 : ((2 * b * A - 2 * B * b : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = m1_α A B - 1 := by
    rw [m1_α]; push_cast; field_simp
  have f1 : ((δ * B * b : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = δ / 2 := by
    push_cast; field_simp
  have f2 : ((2 * B * a + δ * B * b : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = (a : ℂ) / b + δ / 2 := by
    push_cast; field_simp
  have f3 : ((2 * B * a : ℤ) : ℂ) / ((2 * B * b : ℕ) : ℂ) = (a : ℂ) / b := by
    push_cast; field_simp
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [e1, e2, e3, f1, f2, f3, m1_F, zpow_one]
  simp only [zpow_neg, zpow_ofNat]
  ring

/-- **`G` is a modular form of weight 1 for `Γ(8B³b²)` on `ℍ`**: `G(γτ) = (cτ + d) G(τ)`. -/
theorem m1_G_transform (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (8 * B ^ 3 * b ^ 2)) (τ : ℍ) :
    m1_G δ a b A B ((γ • τ : ℍ) : ℂ) = dnm γ τ * m1_G δ a b A B τ := by
  have hL : 0 < 2 * B * b := by positivity
  have hγ' : γ ∈ CongruenceSubgroup.Gamma (B * (2 * (2 * B * b) ^ 2)) := by
    convert hγ using 2; ring
  have h := thetaQuotient_transform hB hL Finset.univ
    ![-(B * b), 2 * b * A - B * b, 2 * b * A - 2 * B * b]
    ![δ * B * b, 2 * B * a + δ * B * b, 2 * B * a] ![2, -2, -1] 1
    (by simp [Fin.sum_univ_three]) hγ' τ
  rw [m1_F_eq_prod δ a hb A hB, m1_F_eq_prod δ a hb A hB, zpow_one] at h
  rw [m1_G_eq δ a hb A hB (γ • τ).im_pos, m1_G_eq δ a hb A hB τ.im_pos, h]
  ring

/-- **`G` is holomorphic** at every `τ ∈ ℍ` where `Θ_{(α−1/2, β+δ/2)}(Bτ)` and `Θ_{(α−1, β)}(Bτ)`
(equivalently `j(xQ_h, Q)` and `j(x, Q)`, by `jtp_eq_thetaChar`) do not vanish. -/
theorem m1_G_differentiableAt (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    {τ : ℂ} (hτ : 0 < τ.im)
    (h2 : thetaChar (m1_α A B - 1 / 2) ((a : ℂ) / b + δ / 2) (B * τ) ≠ 0)
    (h3 : thetaChar (m1_α A B - 1) ((a : ℂ) / b) (B * τ) ≠ 0) :
    DifferentiableAt ℂ (m1_G δ a b A B) τ := by
  have hBτ : ∀ w : ℂ, 0 < w.im → 0 < ((B : ℂ) * w).im := fun w hw ↦ by
    simpa using mul_pos (show (0 : ℝ) < B by exact_mod_cast hB) hw
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (B : ℂ) * w) τ := by fun_prop
  have hT : ∀ c d : ℂ, DifferentiableAt ℂ (fun w : ℂ ↦ thetaChar c d (B * w)) τ := fun c d ↦
    (differentiableAt_thetaChar c d (hBτ τ hτ)).comp τ hlin
  have hD : DifferentiableAt ℂ (fun w : ℂ ↦ thetaD (B * w)) τ :=
    (differentiableAt_thetaD (hBτ τ hτ)).comp τ hlin
  have hF : DifferentiableAt ℂ (m1_F δ a b A B) τ := by
    unfold m1_F
    exact (hD.mul ((hT _ _).pow 2)).div (((hT _ _).pow 2).mul (hT _ _))
      (mul_ne_zero (pow_ne_zero 2 h2) h3)
  refine (hF.const_mul (m1_C δ a b A B)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_im_pos.mem_nhds hτ] with w hw
  exact m1_G_eq δ a hb A hB hw

lemma g3_q_eq_qOf (h : ℤ) (k : ℕ) (t : ℝ) :
    g3_q h k t = qOf (h / k + I * t / (2 * π)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [g3_q, g3_e, qOf, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The forms `M^±` of Corollaries 103 and 104 are `m1_M`**: on the ray
`τ = h/k + it/(2π)` (`q = ζ_k^h e^{−t}`), `g3_Mpm 1 = m1_M 0` and `g3_Mpm (−1) = m1_M 1`. -/
theorem m1_Mpm_eq (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    g3_Mpm 1 a b A B h k t = m1_M 0 a b A B (h / k + I * t / (2 * π)) ∧
      g3_Mpm (-1) a b A B h k t = m1_M 1 a b A B (h / k + I * t / (2 * π)) := by
  obtain ⟨-, hkp, hBp, -⟩ := g3_kp_spec hk B
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkp0 : (g3_kp k B : ℂ) ≠ 0 := by
    intro h0; rw [← hkp] at hk0; push_cast at hk0; rw [h0, zero_mul] at hk0; exact hk0 rfl
  have hBk : (g3_Bp k B : ℂ) * k = B * g3_kp k B := by
    have hn : g3_Bp k B * k = B * g3_kp k B := by
      calc g3_Bp k B * k = g3_Bp k B * (g3_kp k B * Nat.gcd k B) := by rw [hkp]
        _ = (g3_Bp k B * Nat.gcd k B) * g3_kp k B := by ring
        _ = B * g3_kp k B := by rw [hBp]
    exact_mod_cast hn
  have hhalf : g3_qhalf B h k t = qOf (B * (h / k + I * t / (2 * π)) / 2) := by
    rw [g3_qhalf, g3_e, qOf, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    linear_combination (2 * π * h * I) * hBk
  simp only [g3_Mpm, m1_M, g3_q_eq_qOf, hhalf, zpow_zero, zpow_one, one_mul]
  exact ⟨trivial, trivial⟩

/-- Under the assumptions of Theorem 251 (`(a, b) = 1`, `B ∤ A` if `b = 1`), `x = ζ_b^a q^A` is
never in `Q^ℤ`: `A/B` and `a/b` are not both integers. -/
lemma m1_not_int {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    (hBA : b = 1 → ¬ (B : ℤ) ∣ A) (n m : ℤ) : ¬ ((A : ℝ) / B = n ∧ (a : ℝ) / b = m) := by
  rintro ⟨h1, h2⟩
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hA : A = B * n := by
    have : (A : ℝ) = B * n := by field_simp at h1; linarith
    exact_mod_cast this
  have ha : a = b * m := by
    have : (a : ℝ) = b * m := by field_simp at h2; linarith
    exact_mod_cast this
  have hb1 : b = 1 := by
    have hu : IsUnit (b : ℤ) := by
      rw [ha] at hab
      exact (IsCoprime.isUnit_of_dvd' hab ⟨m, by ring⟩ (dvd_refl _))
    rcases Int.isUnit_iff.1 hu with h | h
    · exact_mod_cast h
    · omega
  exact hBA hb1 ⟨n, hA⟩

/-- **`G` is holomorphic on `ℍ`** when `A/B, a/b` are not both integers and
`A/B + 1/2, a/b + δ/2` are not both integers (otherwise `j(xQ_h, Q) ≡ 0` and `M` is not
defined). -/
theorem m1_G_differentiableOn (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    (hx : ∀ n m : ℤ, ¬ ((A : ℝ) / B = n ∧ (a : ℝ) / b = m))
    (hxh : ∀ n m : ℤ, ¬ ((A : ℝ) / B + 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m)) :
    DifferentiableOn ℂ (m1_G δ a b A B) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hσ : 0 < ((B : ℂ) * τ).im := by
    simpa using mul_pos (show (0 : ℝ) < B by exact_mod_cast hB) (show 0 < τ.im from hτ)
  refine (m1_G_differentiableAt δ a hb A hB hτ ?_ ?_).differentiableWithinAt
  · have := thetaChar_sub_one_ne_zero _ _ hσ hxh
    convert this using 2 <;> simp [m1_α]; ring
  · have := thetaChar_sub_one_ne_zero _ _ hσ hx
    convert this using 2 <;> simp [m1_α]

lemma m1_F_eq_real (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (w : ℂ) :
    m1_F δ a b A B w = thetaD (B * w) * thetaChar ((-1 / 2 : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ) (B * w) ^ 2 /
      (thetaChar (((A : ℝ) / B - 1 / 2 : ℝ) : ℂ) (((a : ℝ) / b + δ / 2 : ℝ) : ℂ) (B * w) ^ 2 *
        thetaChar (((A : ℝ) / B - 1 : ℝ) : ℂ) (((a : ℝ) / b : ℝ) : ℂ) (B * w)) := by
  rw [m1_F, m1_α]; push_cast; rfl

/-- **`G` has moderate growth at every cusp**: for every `γ ∈ SL₂(ℤ)` the weight-1 slash
`(cτ + d)⁻¹ G(γτ)` is `O(e^{K Im τ})` as `Im τ → ∞` (uniformly in `Re τ`), under the
nonvanishing assumptions of `m1_G_differentiableOn`. -/
theorem m1_G_cusp (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    (hx : ∀ n m : ℤ, ¬ ((A : ℝ) / B = n ∧ (a : ℝ) / b = m))
    (hxh : ∀ n m : ℤ, ¬ ((A : ℝ) / B + 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m)) (γ : SL(2, ℤ)) :
    ∃ C K : ℝ, ∀ τ : ℍ, (B : ℝ) ≤ τ.im →
      ‖m1_G δ a b A B ((γ • τ : ℍ) : ℂ) / dnm γ τ‖ ≤ C * Real.exp (K * τ.im) := by
  have h2 : ∀ n m : ℤ, ¬ ((A : ℝ) / B - 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m) :=
    fun n m h ↦ hxh (n + 1) m ⟨by push_cast; linarith [h.1], h.2⟩
  have h3 : ∀ n m : ℤ, ¬ ((A : ℝ) / B - 1 = n ∧ (a : ℝ) / b = m) :=
    fun n m h ↦ hx (n + 1) m ⟨by push_cast; linarith [h.1], h.2⟩
  obtain ⟨C, K, hC⟩ := exists_thetaQuot_cusp_bound hB (-1 / 2) (δ / 2) ((A : ℝ) / B - 1 / 2)
    ((a : ℝ) / b + δ / 2) ((A : ℝ) / B - 1) ((a : ℝ) / b) h2 h3 γ
  refine ⟨‖m1_C δ a b A B‖ * C, K, fun τ hτ ↦ ?_⟩
  rw [m1_G_eq δ a hb A hB (γ • τ).im_pos, m1_F_eq_real, mul_div_assoc, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC τ hτ) (norm_nonneg _)

/-- In the degenerate case `A/B + 1/2, a/b + δ/2 ∈ ℤ` (where `j(xQ_h, Q) ≡ 0` and `M` is not
defined; Lean's `M` is `0` there), `G = 0` on `ℍ`. -/
lemma m1_G_degenerate (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B) {n m : ℤ}
    (h : (A : ℝ) / B + 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m) {τ : ℂ} (hτ : 0 < τ.im) :
    m1_G δ a b A B τ = 0 := by
  have hσ : 0 < ((B : ℂ) * τ).im := by
    simpa using mul_pos (show (0 : ℝ) < B by exact_mod_cast hB) hτ
  have e1 : (((A : ℝ) / B - 1 / 2 : ℝ) : ℂ) = ((n - 1 : ℤ) : ℂ) := by
    rw [show (A : ℝ) / B - 1 / 2 = ((n - 1 : ℤ) : ℝ) by push_cast; linarith [h.1]]; push_cast; rfl
  have e2 : (((a : ℝ) / b + δ / 2 : ℝ) : ℂ) = ((m : ℤ) : ℂ) := by
    rw [h.2]; push_cast; rfl
  rw [m1_G_eq δ a hb A hB hτ, m1_F_eq_real, e1, e2, thetaChar_intCast_eq_zero _ _ hσ]
  simp

/-- The bundled modularity statement for `M` with sign `(−1)^δ`: `G` transforms with weight 1 and
trivial multiplier under `Γ(8B³b²)`, is holomorphic on `ℍ`, and has moderate growth at every
cusp. -/
def m1_IsModular (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) : Prop :=
  (∀ γ ∈ CongruenceSubgroup.Gamma (8 * B ^ 3 * b ^ 2), ∀ τ : ℍ,
    m1_G δ a b A B ((γ • τ : ℍ) : ℂ) = dnm γ τ * m1_G δ a b A B τ) ∧
  DifferentiableOn ℂ (m1_G δ a b A B) {τ : ℂ | 0 < τ.im} ∧
  ∀ γ : SL(2, ℤ), ∃ C K : ℝ, ∀ τ : ℍ, (B : ℝ) ≤ τ.im →
    ‖m1_G δ a b A B ((γ • τ : ℍ) : ℂ) / dnm γ τ‖ ≤ C * Real.exp (K * τ.im)

/-- **Modularity of `M^±`** (Jang–Löbrich Lemma 3.1, as used in v238 (4.1)): under the
assumptions of Theorem 251, for every `δ` the function `G = e^{−πi(3α² − 3α)Bτ} M (q^B; q^B)_∞`
is a weakly holomorphic modular form of weight 1 for `Γ(8B³b²)` (`m1_IsModular`). -/
theorem m1_modular (δ a : ℤ) {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ}
    (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) : m1_IsModular δ a b A B := by
  have hx := m1_not_int hb hab A hB hBA
  refine ⟨fun γ hγ τ ↦ m1_G_transform δ a hb A hB hγ τ, ?_, fun γ ↦ ?_⟩
  · by_cases hxh : ∀ n m : ℤ, ¬ ((A : ℝ) / B + 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m)
    · exact m1_G_differentiableOn δ a hb A hB hx hxh
    · push Not at hxh
      obtain ⟨n, m, h⟩ := hxh
      exact (differentiableOn_const (0 : ℂ)).congr fun τ hτ ↦ m1_G_degenerate δ a hb A hB h hτ
  · by_cases hxh : ∀ n m : ℤ, ¬ ((A : ℝ) / B + 1 / 2 = n ∧ (a : ℝ) / b + δ / 2 = m)
    · exact m1_G_cusp δ a hb A hB hx hxh γ
    · push Not at hxh
      obtain ⟨n, m, h⟩ := hxh
      refine ⟨0, 0, fun τ _ ↦ ?_⟩
      rw [m1_G_degenerate δ a hb A hB h (γ • τ).im_pos]
      simp

/-- `M(τ) = e^{πi(3α² − 3α)Bτ} G(τ) / (q^B; q^B)_∞` on `ℍ`. -/
theorem m1_M_eq (δ a : ℤ) (b : ℕ) (A : ℤ) {B : ℕ} (hB : 0 < B) {τ : ℂ} (hτ : 0 < τ.im) :
    m1_M δ a b A B τ = cexp (π * I * (3 * m1_α A B ^ 2 - 3 * m1_α A B) * (B * τ)) *
      m1_G δ a b A B τ / qPochhammerInf (qOf τ ^ B) (qOf τ ^ B) := by
  have hq : ‖qOf τ ^ B‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_qOf_lt_one hτ) hB.ne'
  have hP : qPochhammerInf (qOf τ ^ B) (qOf τ ^ B) ≠ 0 := by
    refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
    have : ‖qOf τ ^ B * (qOf τ ^ B) ^ i‖ < 1 := by
      rw [norm_mul, norm_pow (qOf τ ^ B)]
      have := pow_le_one₀ (n := i) (norm_nonneg _) hq.le
      nlinarith [norm_nonneg (qOf τ ^ B), pow_nonneg (norm_nonneg (qOf τ ^ B)) i]
    rw [hi, norm_one] at this; exact lt_irrefl _ this
  rw [m1_G, eq_div_iff hP, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  simp


/-! ### Weight `1/2`: `H = G/η(Bτ)` -/

/-- `H(τ) = G(τ)/η(Bτ)`, so that `M = e^{πi(3α² − 3α + 1/12)Bτ} H` (`m1_M_eq_H`). -/
def m1_H (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (τ : ℂ) : ℂ :=
  m1_G δ a b A B τ / ModularForm.eta (B * τ)

lemma norm_eq_one_of_pow_24 {κ : ℂ} (h : κ ^ 24 = 1) : ‖κ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg κ) (by norm_num)).1 this

/-- `M = e^{πi(3α² − 3α + 1/12)Bτ} H(τ)` on `ℍ`: `M` is `H` up to a rational power of `q`. -/
theorem m1_M_eq_H (δ a : ℤ) (b : ℕ) (A : ℤ) {B : ℕ} (hB : 0 < B) {τ : ℂ} (hτ : 0 < τ.im) :
    m1_M δ a b A B τ =
      cexp (π * I * (3 * m1_α A B ^ 2 - 3 * m1_α A B + 1 / 12) * (B * τ)) * m1_H δ a b A B τ := by
  have hσ : 0 < ((B : ℂ) * τ).im := by
    simpa using mul_pos (show (0 : ℝ) < B by exact_mod_cast hB) hτ
  have hQ : qOf τ ^ B = qOf (B * τ) := by rw [qOf, qOf, ← Complex.exp_nat_mul]; ring_nf
  have hη := eta_eq_qPochhammerInf hσ
  have he := ModularForm.eta_ne_zero (show (B : ℂ) * τ ∈ UpperHalfPlane.upperHalfPlaneSet from hσ)
  rw [m1_M_eq δ a b A hB hτ, m1_H, hQ]
  have hP : qPochhammerInf (qOf (B * τ)) (qOf (B * τ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hη; exact he hη
  rw [hη]
  have hE : cexp (π * I * (3 * m1_α A B ^ 2 - 3 * m1_α A B + 1 / 12) * (B * τ)) =
      cexp (π * I * (3 * m1_α A B ^ 2 - 3 * m1_α A B) * (B * τ)) *
        cexp (2 * π * I * (B * τ) / 24) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hE]
  field_simp

/-- **`H` has weight `1/2`**: for `γ ∈ Γ(8B³b²)` there is `χ` with `‖χ‖ = 1` and
`H(γτ) = χ (cτ + d)^{1/2} H(τ)` (principal branch). -/
theorem m1_H_transform (δ a : ℤ) {b : ℕ} (hb : 0 < b) (A : ℤ) {B : ℕ} (hB : 0 < B)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (8 * B ^ 3 * b ^ 2)) :
    ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ τ : ℍ,
      m1_H δ a b A B ((γ • τ : ℍ) : ℂ) = χ * dnm γ τ ^ (1 / 2 : ℂ) * m1_H δ a b A B τ := by
  have hγ' : γ ∈ CongruenceSubgroup.Gamma (B * (8 * B ^ 2 * b ^ 2)) := by
    convert hγ using 2; ring
  have hdvd := dvd_of_mem_Gamma_mul hγ'
  obtain ⟨κ, hκ, hη⟩ := eta_transform (scaleSL B γ hdvd)
  have hκ1 := norm_eq_one_of_pow_24 hκ
  have hκ0 : κ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hκ1; exact zero_ne_one hκ1
  refine ⟨κ⁻¹, by rw [norm_inv, hκ1, inv_one], fun τ ↦ ?_⟩
  obtain ⟨hs, hd⟩ := scaleSL_smul B hB γ hdvd τ
  have h1 := hη (scaleH B hB τ)
  rw [hs, hd, coe_scaleH] at h1
  have hσ := (scaleH B hB τ).im_pos
  have he := ModularForm.eta_ne_zero hσ
  have hsq := sqrt_dnm_sq γ τ
  have hs0 : dnm γ τ ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq; exact dnm_ne_zero γ τ hsq.symm
  rw [m1_H, m1_H, h1, m1_G_transform δ a hb A hB hγ τ,
    show (B : ℂ) * (τ : ℂ) = ((scaleH B hB τ : ℍ) : ℂ) from rfl]
  set r := dnm γ τ ^ (1 / 2 : ℂ)
  rw [← hsq]
  field_simp


/-- The bundled weight-`1/2` statement for `H = G/η(Bτ)`: multiplier of modulus 1 on
`Γ(8B³b²)`, holomorphy on `ℍ`, and moderate growth of `(cτ + d)^{−1/2} H(γτ)` at every cusp. -/
def m1_IsModularHalf (δ a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) : Prop :=
  (∀ γ ∈ CongruenceSubgroup.Gamma (8 * B ^ 3 * b ^ 2), ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ τ : ℍ,
    m1_H δ a b A B ((γ • τ : ℍ) : ℂ) = χ * dnm γ τ ^ (1 / 2 : ℂ) * m1_H δ a b A B τ) ∧
  DifferentiableOn ℂ (m1_H δ a b A B) {τ : ℂ | 0 < τ.im} ∧
  ∀ γ : SL(2, ℤ), ∃ C K : ℝ, ∀ τ : ℍ, (B : ℝ) ≤ τ.im →
    ‖m1_H δ a b A B ((γ • τ : ℍ) : ℂ)‖ ≤ C * Real.exp (K * τ.im) * ‖dnm γ τ ^ (1 / 2 : ℂ)‖

/-- **Modularity of `M^±` in weight `1/2`** (Jang–Löbrich Lemma 3.1): under the assumptions of
Theorem 251, `H = q^{−B(3α² − 3α + 1/12)/2} M = G/η(Bτ)` satisfies `m1_IsModularHalf`. -/
theorem m1_modular_half (δ a : ℤ) {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ}
    (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) : m1_IsModularHalf δ a b A B := by
  obtain ⟨-, hdiff, hcusp⟩ := m1_modular δ a hb hab A hB hBA
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨fun γ hγ ↦ m1_H_transform δ a hb A hB hγ, ?_, fun γ ↦ ?_⟩
  · intro τ hτ
    have hσ : 0 < ((B : ℂ) * τ).im := by simpa using mul_pos hBpos (show 0 < τ.im from hτ)
    have he := ModularForm.eta_ne_zero (show (B : ℂ) * τ ∈ UpperHalfPlane.upperHalfPlaneSet from hσ)
    have hη : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (B * w)) τ :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hσ).comp τ (by fun_prop)
    exact ((hdiff τ hτ).differentiableAt (isOpen_im_pos.mem_nhds hτ)).div hη he
      |>.differentiableWithinAt
  · obtain ⟨C, K, hC⟩ := hcusp γ
    obtain ⟨γ', a', b', d', ha, hd, had, h00, h01, h10, h11⟩ := exists_hermite γ hB
    obtain ⟨κ, hκ, hη⟩ := eta_transform γ'
    have hκ1 := norm_eq_one_of_pow_24 hκ
    refine ⟨C * B * Real.exp 2, K + π * B / 12, fun τ hτ ↦ ?_⟩
    obtain ⟨hs, hdn⟩ := scale_smul_hermite ha hd h00 h01 h10 h11 τ
    set τ' := hermitePt a' b' d' ha hd τ
    have hy : τ'.im = a' * τ.im / d' := im_hermitePt a' b' d' ha hd τ
    have hB' : (B : ℝ) = a' * d' := by exact_mod_cast had.symm
    have ha1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha
    have hd1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd
    have hy0 := τ.im_pos
    have hy1 : 1 ≤ τ'.im := by
      rw [hy, le_div_iff₀ (by linarith)]; nlinarith
    have hy2 : τ'.im ≤ B * τ.im := by
      rw [hy, div_le_iff₀ (by linarith), hB']
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a') hy0.le)
        (by nlinarith : (0 : ℝ) ≤ (d' : ℝ) * d' - 1)]
    have hητ := hη τ'
    rw [← hs] at hητ
    set D := dnm γ τ
    set D'' := dnm γ' τ'
    set X := m1_G δ a b A B ((γ • τ : ℍ) : ℂ) / D
    have hX := hC τ hτ
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg X).trans hX
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    have hD0 : D ≠ 0 := dnm_ne_zero γ τ
    have hD''0 : D'' ≠ 0 := dnm_ne_zero γ' τ'
    have hG : m1_G δ a b A B ((γ • τ : ℍ) : ℂ) = D * X := by simp only [X]; field_simp
    set s := ‖D ^ (1 / 2 : ℂ)‖
    set s'' := ‖D'' ^ (1 / 2 : ℂ)‖
    have hs2 : s ^ 2 = ‖D‖ := by rw [← norm_pow, sqrt_dnm_sq]
    have hs2'' : s'' ^ 2 = ‖D''‖ := by rw [← norm_pow, sqrt_dnm_sq]
    have hDD : ‖D‖ = d' * ‖D''‖ := by
      rw [hdn, norm_mul, Complex.norm_intCast, abs_of_pos (by linarith)]
    have hs''0 : 0 < s'' := by
      have : 0 < ‖D''‖ := norm_pos_iff.2 hD''0
      by_contra h
      have h0 : s'' = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h0] at hs2''; linarith
    have hs0 : 0 ≤ s := norm_nonneg _
    have hdB : (d' : ℝ) ≤ B := by rw [hB']; nlinarith
    have hss : s ≤ B * s'' := by
      by_contra hc
      push Not at hc
      have h0 : (B * s'') ^ 2 < s ^ 2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
      have h1 : s ^ 2 = d' * s'' ^ 2 := by rw [hs2, hDD, hs2'']
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have h2 : (d' : ℝ) * s'' ^ 2 ≤ B ^ 2 * s'' ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      linarith [show (B * s'') ^ 2 = B ^ 2 * s'' ^ 2 by ring]
    have hDle : ‖D‖ ≤ B * s * s'' := by
      rw [← hs2]; nlinarith
    have hEη := norm_eta_ge (w := (τ' : ℂ)) hy1
    have hEpos : 0 < Real.exp (-2) * Real.exp (-(π * τ'.im / 12)) := by positivity
    have hEB : Real.exp (-2) * Real.exp (-(π * (B * τ.im) / 12)) ≤
        ‖ModularForm.eta (τ' : ℂ)‖ := by
      refine le_trans ?_ hEη
      gcongr
      exact hy2
    have hm : 0 < Real.exp (-2) * Real.exp (-(π * (B * τ.im) / 12)) := by positivity
    rw [m1_H, hητ, hG, norm_div, norm_mul, norm_mul, norm_mul, hκ1, one_mul]
    rw [div_le_iff₀ (mul_pos hs''0 (lt_of_lt_of_le hm hEB))]
    calc ‖D‖ * ‖X‖ ≤ (B * s * s'') * (C * Real.exp (K * τ.im)) := by gcongr
      _ = C * B * Real.exp 2 * Real.exp ((K + π * B / 12) * τ.im) * s *
          (s'' * (Real.exp (-2) * Real.exp (-(π * (B * τ.im) / 12)))) := by
          rw [show (K + π * B / 12) * τ.im = K * τ.im + π * (B * τ.im) / 12 by ring,
            Real.exp_add]
          have e1 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
          have e2 : Real.exp (π * (B * τ.im) / 12) * Real.exp (-(π * (B * τ.im) / 12)) = 1 := by
            rw [← Real.exp_add]; norm_num
          linear_combination (-(B * s * s'' * C * Real.exp (K * τ.im) *
            (Real.exp (π * (B * τ.im) / 12) * Real.exp (-(π * (B * τ.im) / 12))))) * e1 +
            (-(B * s * s'' * C * Real.exp (K * τ.im))) * e2
      _ ≤ _ := by gcongr

/-- **v238 Corollary 103**, with the modularity of `M^±`: the limits of `corollary103` (some
`M ∈ {0, M⁺, M⁻}` with `g₃(ζ_b^a q^A, q^B) − M(q) → F_{k′}^{Sch}(X₀; Q₀)`, `= G_{k′}(X₀; Q₀)`
when moreover `α ≠ 1/2`), where `M^± = g3_Mpm (±1)` are the functions `m1_M 0`, `m1_M 1` on the
ray `τ = h/k + it/(2π)` (`m1_Mpm_eq`), `M = q^{B(3α² − 3α + 1/12)/2} H` (`m1_M_eq_H`), and
`H = G/η(Bτ)` is a weakly holomorphic modular form of weight `1/2` for `Γ(8B³b²)`
(`m1_modular_half`); also `G` has weight 1 with trivial multiplier (`m1_M_eq`, `m1_modular`).

Scope: assumptions as in `corollary103`; the cited results of Jang–Löbrich used for the limits
are explicit hypotheses there (`g3_JL7`, `g3_JL25`); their Lemma 3.1 (modularity of `M^±`) is
proved. "Weakly holomorphic modular form of weight 1/2 (for some congruence subgroup and
multiplier) up to a rational power of `q`" (Jang–Löbrich Remark 2.1) is formalised as
`M^± = q^r H` with `r = B(3α² − 3α + 1/12)/2` and `H` holomorphic on `ℍ`,
`H(γτ) = χ(γ)(cτ + d)^{1/2}H(τ)` on `Γ(8B³b²)` with `‖χ(γ)‖ = 1` (principal square root; the
level is not optimised), and `‖H(γτ)‖ ≤ C e^{K Im τ} ‖(cτ + d)^{1/2}‖` for `Im τ ≥ B` at every
cusp `γ ∈ SL₂(ℤ)`. When `A/B + 1/2, a/b + δ/2 ∈ ℤ`, the form `M^{(−1)^δ}` has `j(xQ_h, Q) ≡ 0`
(undefined; `0` in Lean) and the statement is trivial for it. The remark on Rhoades'
Question 1.2 is not formalised.

[formalises: v238 Corollary 103] -/
theorem corollary103_modular :
    type_of% @MockTheta.G3.corollary103 ∧ type_of% @m1_Mpm_eq ∧ type_of% @m1_M_eq_H ∧
      type_of% @m1_modular_half ∧ type_of% @m1_M_eq ∧ type_of% @m1_modular :=
  ⟨MockTheta.G3.corollary103, @m1_Mpm_eq, @m1_M_eq_H, @m1_modular_half, @m1_M_eq, @m1_modular⟩

/-- **v242 Corollary 104**, with the modularity of `M^±`: the limits of `corollary104` at every
cusp, with `M` in the fixed set `{0, M⁺, M⁻, M⁺/2, M⁻/2}`, together with the modularity of `M^±`
in weight `1/2` up to a rational power of `q` (`m1_Mpm_eq`, `m1_M_eq_H`, `m1_modular_half`;
`M^±/2` are constant multiples), as in `corollary103_modular`.

Scope: assumptions as in `corollary104`; the cited results `g3_JL7`, `g3_JL25` of Jang–Löbrich
used for the limits are explicit hypotheses there; modularity as in `corollary103_modular`
(`M^± = q^r H`, `H` of weight `1/2` with a multiplier of modulus 1 on `Γ(8B³b²)`, holomorphic,
moderate growth at the cusps). The remark on Rhoades' Question 1.2 is not formalised.

[formalises: v242 Corollary 104] -/
theorem corollary104_modular :
    type_of% @MockTheta.G3.corollary104 ∧ type_of% @m1_Mpm_eq ∧ type_of% @m1_M_eq_H ∧
      type_of% @m1_modular_half ∧ type_of% @m1_M_eq ∧ type_of% @m1_modular :=
  ⟨@MockTheta.G3.corollary104, @m1_Mpm_eq, @m1_M_eq_H, @m1_modular_half, @m1_M_eq, @m1_modular⟩

end MockTheta.M1
