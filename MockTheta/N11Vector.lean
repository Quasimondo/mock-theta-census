module

public import MockTheta.N11Lost
public import QSeries.Identities.RogersFine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v236 Lemma P315 (a), (b): the bilateral vector of the fifth-order mock theta functions

With `q = e(x)`, `p = e(y/2)` (`qOf`), the series of `MockTheta/N6C101.lean` and

  `B(x) = (q^{11/60}(2ψ₁(q) + f₁(q)), q^{−1/60}(2ψ₀(q) + f₀(q)))` (`n11_B`),
  `D(y) = (2p^{−1/120}(φ₀(−p) + F₀(p) − 1), 2p^{71/120}(φ₁(−p)/p − F₁(p)))` (`n11_D`):

* `n11_B_eq`, `n11_D_eq`: by Watson's relations (`MockTheta/N12Watson.lean`) and the two Lost
  Notebook relations (`MockTheta/N11Lost.lean`), `B` and `D` are the vectors `trB`, `trD` of
  products of `θ₄`, `θ₂` and the Rogers–Ramanujan functions
  (`QSeries.Modular.RogersRamanujanVector`);
* `n11_p315_a`: `B(x) = (−2ix)^{−1/2} 𝒮 D(−1/x)` on the upper half-plane;
* `n11_B_add_one`, `n11_D_add_two`, `n11_oddCuspData`: the period laws
  `B(x + 1) = ΔB(x)`, `D(y + 2) = e(−3/8)Δ²D(y)`, `Δ = diag(e(11/60), e(−1/60))`;
* `n11_g_add_two_le`: `|φ₁(−p)/p − F₁(p) + 2| ≤ 12|p|` for `0 < |p| ≤ 1/4`.

Theorem 16 of v24 (the Mordell-integral laws of the single functions), on which the text of
Lemma P315 (a) rests, is not used: the Mordell integrals cancel in `2ψ + f`, which is a theta
function by Watson's relations.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix
open scoped QTheory Real

noncomputable section

namespace MockTheta.N11

open N6 N12 QSeries.Analytic QSeries.Modular

variable {q : ℂ}

/-! ### Consequences of Watson's relations -/

lemma n11_HB0 (hq : ‖q‖ < 1) : 2 * n6_c101_psi0 q + n6_c101_f0 q =
    n6_c101_theta4 q * n6_c101_G q + 4 * (q * ramPsi (q ^ 2) * n6_c101_H (q ^ 4)) := by
  linear_combination n12_watson_W0 hq + 2 * n12_watson_A0 hq + 4 * n11_lost0 hq

lemma n11_HB1 (hq : ‖q‖ < 1) : 2 * n6_c101_psi1 q + n6_c101_f1 q =
    4 * (ramPsi (q ^ 2) * n6_c101_G (q ^ 4)) - n6_c101_theta4 q * n6_c101_H q := by
  linear_combination -n12_watson_W1 hq + 2 * n12_watson_A1 hq + 4 * n11_lost1 hq

lemma n11_HD0 (hq : ‖q‖ < 1) : n6_c101_phi0 (-q ^ 2) + n6_c101_F0 (q ^ 2) - 1 =
    n6_c101_theta4 q * n6_c101_G q + q * ramPsi (q ^ 2) * n6_c101_H (q ^ 4) := by
  linear_combination n12_watson_W0 hq + n12_watson_A0 hq + n11_lost0 hq

lemma n11_HD1 (hq : ‖q‖ < 1) : n6_c101_phi1 (-q ^ 2) / q - q * n6_c101_F1 (q ^ 2) =
    n6_c101_theta4 q * n6_c101_H q - ramPsi (q ^ 2) * n6_c101_G (q ^ 4) := by
  linear_combination n12_watson_W1 hq - n12_watson_A1 hq - n11_lost1 hq

/-! ### The vectors -/

/-- `B(x) = (q^{11/60}(2ψ₁(q) + f₁(q)), q^{−1/60}(2ψ₀(q) + f₀(q)))`, `q = e(x)`. -/
def n11_B (x : ℂ) : Fin 2 → ℂ :=
  ![qOf (11 * x / 60) * (2 * n6_c101_psi1 (qOf x) + n6_c101_f1 (qOf x)),
    qOf (-x / 60) * (2 * n6_c101_psi0 (qOf x) + n6_c101_f0 (qOf x))]

/-- `φ₁(−p)/p − F₁(p)` (`= −2 + O(p)`). -/
def n11_g (p : ℂ) : ℂ := n6_c101_phi1 (-p) / p - n6_c101_F1 p

/-- `D(y) = (2p^{−1/120}(φ₀(−p) + F₀(p) − 1), 2p^{71/120}(φ₁(−p)/p − F₁(p)))`, `p = e(y/2)`. -/
def n11_D (y : ℂ) : Fin 2 → ℂ :=
  ![2 * qOf (-y / 240) * (n6_c101_phi0 (-qOf (y / 2)) + n6_c101_F0 (qOf (y / 2)) - 1),
    2 * qOf (71 * y / 240) * n11_g (qOf (y / 2))]

lemma n11_cexp_pow (w : ℂ) (k : ℕ) (v : ℂ) (hv : v = 2 * π * I * (k * w)) :
    cexp v = qOf w ^ k := by
  rw [hv, qOf_pow, qOf]

/-- `B` is the theta vector `trB`. -/
theorem n11_B_eq {x : ℂ} (hx : 0 < x.im) : n11_B x = trB x := by
  have hq := norm_qOf_lt_one hx
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = qOf (x / 60) := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := hE ▸ qOf_ne_zero _
  have cE : ∀ (k : ℕ) (v : ℂ), v = 2 * π * I * (k * (x / 60)) → cexp v = E ^ k :=
    fun k v hv ↦ hE ▸ n11_cexp_pow _ k v hv
  have c11 : cexp (2 * π * I * (11 * x) / 60) = E ^ 11 := cE 11 _ (by push_cast; ring)
  have c1 : cexp (-(2 * π * I * x / 60)) = E⁻¹ := by
    rw [Complex.exp_neg, cE 1 _ (by push_cast; ring), pow_one]
  have c4 : cexp (-(2 * π * I * (4 * x) / 60)) = (E ^ 4)⁻¹ := by
    rw [Complex.exp_neg, cE 4 _ (by push_cast; ring)]
  have c44 : cexp (2 * π * I * (11 * (4 * x)) / 60) = E ^ 44 := cE 44 _ (by push_cast; ring)
  have c15 : cexp (π * I * x / 2) = E ^ 15 := cE 15 _ (by push_cast; ring)
  have e11 : qOf (11 * x / 60) = E ^ 11 := by rw [qOf]; exact cE 11 _ (by push_cast; ring)
  have em1 : qOf (-x / 60) = E⁻¹ := by
    rw [qOf, show 2 * π * I * (-x / 60) = -(2 * π * I * x / 60) by ring, c1]
  have e60 : qOf x = E ^ 60 := by rw [qOf]; exact cE 60 _ (by push_cast; ring)
  have eq2 : qOf (2 * x) = qOf x ^ 2 := by rw [qOf_pow]; norm_num
  have eq4 : qOf (4 * x) = qOf x ^ 4 := by rw [qOf_pow]; norm_num
  have t4 : th4 x = n6_c101_theta4 (qOf x) := by rw [th4_eq hx, n6_c101_theta4]
  have t2 : th2 x = 2 * E ^ 15 * ramPsi (qOf x ^ 2) := by rw [th2_eq hx, eq2, c15]
  have gx : rrG x = E⁻¹ * n6_c101_G (qOf x) := by rw [rrG, n6_c101_G, c1]
  have hx1 : rrH x = E ^ 11 * n6_c101_H (qOf x) := by rw [rrH, n6_c101_H, c11]
  have g4 : rrG (4 * x) = (E ^ 4)⁻¹ * n6_c101_G (qOf x ^ 4) := by
    rw [rrG, n6_c101_G, eq4, c4]
  have h4 : rrH (4 * x) = E ^ 44 * n6_c101_H (qOf x ^ 4) := by
    rw [rrH, n6_c101_H, eq4, c44]
  have hB0 := n11_HB0 hq
  have hB1 := n11_HB1 hq
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = qOf x := ⟨_, rfl⟩
  rw [← hQ] at hB0 hB1 t4 t2 gx hx1 g4 h4 e60
  ext i
  fin_cases i
  · simp only [n11_B, trB, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [← hQ, hB1, t4, t2, g4, hx1, e11]
    field_simp
    ring
  · simp only [n11_B, trB, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [← hQ, hB0, t4, t2, gx, h4, em1]
    rw [show (4 : ℂ) * (Q * ramPsi (Q ^ 2) * n6_c101_H (Q ^ 4)) =
      4 * E ^ 60 * (ramPsi (Q ^ 2) * n6_c101_H (Q ^ 4)) by rw [← e60]; ring]
    field_simp
    ring

/-- `D` is the theta vector `trD`. -/
theorem n11_D_eq {y : ℂ} (hy : 0 < y.im) : n11_D y = trD y := by
  have hy4 : 0 < (y / 4).im := by
    have : (y / 4).im = y.im / 4 := by simp
    rw [this]; positivity
  have hu := norm_qOf_lt_one hy4
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = qOf (y / 240) := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := hE ▸ qOf_ne_zero _
  have cE : ∀ (k : ℕ) (v : ℂ), v = 2 * π * I * (k * (y / 240)) → cexp v = E ^ k :=
    fun k v hv ↦ hE ▸ n11_cexp_pow _ k v hv
  have c1 : cexp (-(2 * π * I * (y / 4) / 60)) = E⁻¹ := by
    rw [Complex.exp_neg, cE 1 _ (by push_cast; ring), pow_one]
  have c11 : cexp (2 * π * I * (11 * (y / 4)) / 60) = E ^ 11 := cE 11 _ (by push_cast; ring)
  have c44 : cexp (2 * π * I * (11 * y) / 60) = E ^ 44 := cE 44 _ (by push_cast; ring)
  have c4 : cexp (-(2 * π * I * y / 60)) = (E ^ 4)⁻¹ := by
    rw [Complex.exp_neg, cE 4 _ (by push_cast; ring)]
  have c15 : cexp (π * I * (y / 4) / 2) = E ^ 15 := cE 15 _ (by push_cast; ring)
  have em1 : qOf (-y / 240) = E⁻¹ := by
    rw [qOf, show 2 * π * I * (-y / 240) = -(2 * π * I * (1 * (y / 240))) by ring,
      Complex.exp_neg, cE 1 _ (by push_cast; ring), pow_one]
  have e71 : qOf (71 * y / 240) = E ^ 71 := by rw [qOf]; exact cE 71 _ (by push_cast; ring)
  have e60 : qOf (y / 4) = E ^ 60 := by rw [qOf]; exact cE 60 _ (by push_cast; ring)
  have ep : qOf (y / 2) = qOf (y / 4) ^ 2 := by rw [qOf_pow]; congr 1; push_cast; ring
  have ey : qOf y = qOf (y / 4) ^ 4 := by rw [qOf_pow]; congr 1; push_cast; ring
  have e24 : qOf (2 * (y / 4)) = qOf (y / 4) ^ 2 := by rw [qOf_pow]; norm_num
  have t4 : th4 (y / 4) = n6_c101_theta4 (qOf (y / 4)) := by rw [th4_eq hy4, n6_c101_theta4]
  have t2 : th2 (y / 4) = 2 * E ^ 15 * ramPsi (qOf (y / 4) ^ 2) := by
    rw [th2_eq hy4, e24, c15]
  have g1 : rrG (y / 4) = E⁻¹ * n6_c101_G (qOf (y / 4)) := by rw [rrG, n6_c101_G, c1]
  have h1 : rrH (y / 4) = E ^ 11 * n6_c101_H (qOf (y / 4)) := by rw [rrH, n6_c101_H, c11]
  have gy : rrG y = (E ^ 4)⁻¹ * n6_c101_G (qOf (y / 4) ^ 4) := by
    rw [rrG, n6_c101_G, ey, c4]
  have hy1 : rrH y = E ^ 44 * n6_c101_H (qOf (y / 4) ^ 4) := by
    rw [rrH, n6_c101_H, ey, c44]
  have hD0 := n11_HD0 hu
  have hD1 := n11_HD1 hu
  have hu0 := qOf_ne_zero (y / 4)
  obtain ⟨u, hu'⟩ : ∃ u : ℂ, u = qOf (y / 4) := ⟨_, rfl⟩
  rw [← hu'] at hD0 hD1 t4 t2 g1 h1 gy hy1 e60 hu0 ep
  have hg : n11_g (u ^ 2) = (n6_c101_theta4 u * n6_c101_H u -
      ramPsi (u ^ 2) * n6_c101_G (u ^ 4)) / u := by
    rw [← hD1, n11_g]; field_simp
  ext i
  fin_cases i
  · simp only [n11_D, trD, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [ep, hD0, t4, t2, g1, hy1, em1]
    rw [show u * ramPsi (u ^ 2) * n6_c101_H (u ^ 4) =
      E ^ 60 * (ramPsi (u ^ 2) * n6_c101_H (u ^ 4)) by rw [← e60]; ring]
    field_simp
  · simp only [n11_D, trD, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [ep, hg, t4, t2, h1, gy, e71, div_eq_mul_inv _ u, e60]
    field_simp

/-! ### Lemma P315 (a), (b) -/

/-- **Lemma P315 (a)** (v236), the exact `S`-law: for all `x` in the upper half-plane,
`B(x) = (−2ix)^{−1/2}·𝒮·D(−1/x)` (principal root), with
`B(x) = (q^{11/60}(2ψ₁(q) + f₁(q)), q^{−1/60}(2ψ₀(q) + f₀(q)))`, `q = e(x)`,
`D(y) = (2p^{−1/120}(φ₀(−p) + F₀(p) − 1), 2p^{71/120}(φ₁(−p)/p − F₁(p)))`, `p = e(y/2)`, and
`𝒮 = (2/√5)(cos(π/10), cos(3π/10); cos(3π/10), −cos(π/10))`.

Scope: `(π/t)^{1/2}` with `t = −2πix` is written `1/(−2ix)^{1/2}`; the powers of `q`, `p` are
`qOf` of the multiples of `x`, `y` (`n11_B`, `n11_D`); `𝒮` is `QSeries.Modular.rrS`
(`s₂ = cos(π/10)`, `s₁ = cos(3π/10)`). The proof does not use Theorem 16 of v24: it is by
Watson's relations, the two Lost Notebook relations and the `S`-laws of `θ₂`, `θ₄`, `G`, `H`.

[formalises: v236 Lemma P315 (a)] -/
theorem n11_p315_a {x : ℂ} (hx : 0 < x.im) :
    n11_B x = (1 / (-I * (2 * x)) ^ (1 / 2 : ℂ)) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D (-1 / x)) := by
  rw [n11_B_eq hx, n11_D_eq (im_neg_inv_pos hx), trB_S hx]

lemma n11_B_add_one (x : ℂ) :
    n11_B (x + 1) = (rrT : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_B x := by
  rw [rrT_mulVec]
  have e1 : qOf (11 * (x + 1) / 60) = cexp (2 * π * I * 11 / 60) * qOf (11 * x / 60) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; ring
  have e2 : qOf (-(x + 1) / 60) = cexp (-(2 * π * I / 60)) * qOf (-x / 60) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; ring
  ext i
  fin_cases i
  · simp only [n11_B, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [qOf_add_one, e1, mul_assoc]
  · simp only [n11_B, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [qOf_add_one, e2, mul_assoc]

lemma n11_D_add_two (y : ℂ) : n11_D (y + 2) = cexp (-(2 * π * I * 3 / 8)) •
    (((rrT * rrT : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D y) := by
  rw [unitary_mul_mulVec, rrT_mulVec, rrT_mulVec]
  have ep : qOf ((y + 2) / 2) = qOf (y / 2) := by
    rw [show (y + 2) / 2 = y / 2 + 1 by ring, qOf_add_one]
  have e1 : qOf (-(y + 2) / 240) = cexp (-(2 * π * I * 3 / 8)) *
      (cexp (2 * π * I * 11 / 60) * (cexp (2 * π * I * 11 / 60) * qOf (-y / 240))) := by
    rw [qOf, qOf, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have e2 : qOf (71 * (y + 2) / 240) = cexp (-(2 * π * I * 3 / 8)) *
      (cexp (-(2 * π * I / 60)) * (cexp (-(2 * π * I / 60)) * qOf (71 * y / 240))) := by
    rw [qOf, qOf, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← cexp_add_int_mul _ (-1)]
    congr 1; push_cast; ring
  ext i
  fin_cases i
  · simp only [n11_D, Fin.zero_eta, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [ep, e1]; ring
  · simp only [n11_D, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    rw [ep, e2]; ring

/-- The pair `(B, D)` obeys the laws of `OddCuspData` with weight exponent `1`. -/
theorem n11_oddCuspData : OddCuspData rrS rrT (rrT * rrT) 1 n11_B n11_D where
  T := fun x _ ↦ ⟨1, norm_one, by rw [one_smul, n11_B_add_one]⟩
  P := fun y _ ↦ ⟨cexp (-(2 * π * I * 3 / 8)), by
    rw [show -(2 * π * I * 3 / 8) = π * I * ((-3 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact norm_cexp_pi_I_real _, n11_D_add_two y⟩
  S := fun x hx ↦ ⟨_, norm_weight_half hx, n11_p315_a hx⟩

/-! ### The second entry of `D` near `p = 0` -/

lemma n11_tail_le {f : ℕ → ℂ} {A r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hA : 0 ≤ A)
    (hf : ∀ n, ‖f (n + 1)‖ ≤ A * r ^ (n + 2)) : ‖∑' n, f n - f 0‖ ≤ 2 * A * r ^ 2 := by
  have hg : HasSum (fun n : ℕ ↦ A * r ^ 2 * r ^ n) (A * r ^ 2 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n, ‖f (n + 1)‖ ≤ A * r ^ 2 * r ^ n := fun n ↦ by
    rw [mul_assoc, ← pow_add, add_comm 2 n]; exact hf n
  have hs : Summable fun n ↦ f (n + 1) := Summable.of_norm_bounded hg.summable hb
  rw [((summable_nat_add_iff 1).1 hs).tsum_eq_zero_add, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have h1 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ A * r ^ 2 := by positivity
  nlinarith

/-- `|φ₁(−p)/p − F₁(p) + 2| ≤ 12|p|` for `0 < |p| ≤ 1/4`. -/
theorem n11_g_add_two_le {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ ≤ 1 / 4) :
    ‖n11_g p + 2‖ ≤ 12 * ‖p‖ := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hpow : ∀ {a b : ℕ}, a ≤ b → ‖p‖ ^ b ≤ ‖p‖ ^ a := fun hab ↦
    pow_le_pow_of_le_one hpos.le (by linarith) hab
  -- `φ₁(−p) = −p + O(p²)`
  have h1 : ‖n6_c101_phi1 (-p) - -p‖ ≤ 2 * Real.exp 1 * ‖p‖ ^ 2 := by
    have := n11_tail_le (f := fun n ↦ (-p) ^ ((n + 1) ^ 2) * (-(-p); (-p) ^ 2)_n)
      (A := Real.exp 1) (r := ‖p‖) hpos.le (by linarith) (by positivity) fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg, mul_comm]
        have hq2 : ‖(-p) ^ 2‖ < 1 := by
          rw [norm_pow, norm_neg]; nlinarith
        have hb := norm_qPochhammer_le (-(-p)) hq2 (n + 1)
        have he : ‖-(-p)‖ / (1 - ‖(-p) ^ 2‖) ≤ 1 := by
          rw [norm_neg, norm_neg, norm_pow, norm_neg, div_le_one (by nlinarith)]
          nlinarith
        refine mul_le_mul (hb.trans (Real.exp_le_exp.2 he)) (hpow (by nlinarith))
          (by positivity) (by positivity)
    simpa [n6_c101_phi1] using this
  -- `F₁(p) = 1/(1 − p) + O(p²)`
  have h2 : ‖n6_c101_F1 p - 1 / (1 - p)‖ ≤ 2 * 4 * ‖p‖ ^ 2 := by
    have := n11_tail_le (f := fun n ↦ p ^ (2 * n ^ 2 + 2 * n) / (p; p ^ 2)_(n + 1))
      (A := 4) (r := ‖p‖) hpos.le (by linarith) (by norm_num) fun n ↦ by
        rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.2 fun h0 ↦ by
          have := QSeries.Identities.norm_qPochhammer_ge (c := p) (Q := p ^ 2) (by linarith)
            (by rw [norm_pow]; nlinarith) (n + 1 + 1)
          rw [h0, norm_zero] at this; linarith)]
        have hge := QSeries.Identities.norm_qPochhammer_ge (c := p) (Q := p ^ 2) (by linarith)
          (by rw [norm_pow]; nlinarith) (n + 1 + 1)
        calc ‖p‖ ^ (2 * (n + 1) ^ 2 + 2 * (n + 1)) ≤ ‖p‖ ^ (n + 2) := hpow (by nlinarith)
          _ = 4 * ‖p‖ ^ (n + 2) * (1 / 4) := by ring
          _ ≤ 4 * ‖p‖ ^ (n + 2) * ‖(p; p ^ 2)_(n + 1 + 1)‖ := by gcongr
    simpa [n6_c101_F1, qPochhammer, Finset.prod_range_one] using this
  have h3 : ‖1 / (1 - p) - 1‖ ≤ 2 * ‖p‖ := by
    have h1p : 1 / 2 ≤ ‖1 - p‖ := by
      have := norm_sub_norm_le (1 : ℂ) p
      rw [norm_one] at this; linarith
    have h1p0 : 1 - p ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [show 1 / (1 - p) - 1 = p / (1 - p) by field_simp; ring, norm_div,
      div_le_iff₀ (by linarith)]
    nlinarith
  have e : n11_g p + 2 = (n6_c101_phi1 (-p) - -p) / p - (n6_c101_F1 p - 1 / (1 - p)) -
      (1 / (1 - p) - 1) := by
    rw [n11_g]; field_simp; ring
  have h4 : ‖(n6_c101_phi1 (-p) - -p) / p‖ ≤ 2 * Real.exp 1 * ‖p‖ := by
    rw [norm_div, div_le_iff₀ hpos]; nlinarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [e]
  have t1 := norm_sub_le ((n6_c101_phi1 (-p) - -p) / p - (n6_c101_F1 p - 1 / (1 - p)))
    (1 / (1 - p) - 1)
  have t2 := norm_sub_le ((n6_c101_phi1 (-p) - -p) / p) (n6_c101_F1 p - 1 / (1 - p))
  have t3 : 2 * Real.exp 1 * ‖p‖ ≤ 6 * ‖p‖ := by nlinarith
  have t4 : 2 * 4 * ‖p‖ ^ 2 ≤ 2 * ‖p‖ := by nlinarith
  linarith

end MockTheta.N11
