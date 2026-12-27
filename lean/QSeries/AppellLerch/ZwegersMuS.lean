module

public import QSeries.AppellLerch.ZwegersThetaS
public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.Mordell
import Mathlib.Tactic

/-!
# Zwegers' `μ(u, v; τ)`: elliptic laws and the `S`-law (thesis, Propositions 1.4, 1.5)

For `Im τ > 0`, with Zwegers' `μ` (`zwMu`) and `ϑ` (`zwTheta`) of
`QSeries.AppellLerch.ZwegersMu`, and the Mordell integral `h` (`mordellH`):

* `zwMu_eq_alSum`: `μ(u, v) = −e^{πiu}/(ϑ(v)e^{2πiv})·Σ_r (−1)ʳq^{r(r−1)/2}bʳ/(1 − q^{r−1}a)`
  (`a = e^{2πiu}`, `b = e^{2πiv}`), the Hickerson–Mortenson sum `alSum (a/b) q b`;
* `zwMu_add_one`: `μ(u + 1, v) = −μ(u, v)`;
* `zwMu_add_tau`: `μ(u + τ, v) = −e^{2πi(u−v)+πiτ}μ(u, v) − ie^{πi(u−v)+3πiτ/4}`
  (Proposition 1.4 (2)), for `u, v ∉ ℤ + ℤτ`;
* `zwMu_T`: `μ(u, v; τ + 1) = e^{−πi/4}μ(u, v; τ)` (Proposition 1.5 (1));
* `zwMu_S`: **`μ(u, v; τ) + (−iτ)^{−1/2}e^{πi(u−v)²/τ}μ(u/τ, v/τ; −1/τ) = (1/2i)h(u − v; τ)`**
  (Proposition 1.5 (2)) for `u, v ∉ ℤ + ℤτ`.

The proof of the `S`-law follows Zwegers: the difference `D(u)` of the two sides satisfies the
homogeneous functional equations `D(u + 1) = −D(u)`, `D(u + τ) = −e^{2πi(u−v)+πiτ}D(u)`. The
poles are removed by multiplying with `ϑ(u; τ)`: `ϑ(u)μ(u, v)` is the entire function
`muNum u v τ` (built from `alHat`), and `ϑ(u; τ) = (i/√(−iτ))e^{−πiu²/τ}ϑ(u/τ; −1/τ)`. So
`E = ϑ·D` is entire with `E(u + 1) = E(u)`, `E(u + τ) = e^{−2πiv}E(u)`, and such a function
vanishes for `v ∉ ℤ + ℤτ` (`eq_zero_of_periodic_mul`, Liouville).
-/

@[expose] public section

open Complex Filter Topology Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Identities

/-! ### `μ` through the Hickerson–Mortenson sum -/

/-- `μ(u, v; τ) = −e^{πiu}/(ϑ(v)e^{2πiv})·alSum(e^{2πiu}/e^{2πiv}, e^{2πiτ}, e^{2πiv})`. -/
theorem zwMu_eq_alSum (u v τ : ℂ) :
    zwMu u v τ = -(cexp (π * I * u) / (zwTheta v τ * cexp (2 * π * I * v))) *
      alSum (cexp (2 * π * I * u) / cexp (2 * π * I * v)) (cexp (2 * π * I * τ))
        (cexp (2 * π * I * v)) := by
  have hb0 : cexp (2 * π * I * v) ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ n : ℤ, alTerm (cexp (2 * π * I * u) / cexp (2 * π * I * v))
      (cexp (2 * π * I * τ)) (cexp (2 * π * I * v)) (n + 1) =
      -cexp (2 * π * I * v) * ((-1) ^ n *
        cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
          (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))) := by
    intro n
    have hk : ((zTri n : ℤ) : ℂ) * 2 = n * (n + 1) := by exact_mod_cast zTri_mul_two n
    have p1 : cexp (2 * π * I * τ) ^ zTri n * cexp (2 * π * I * v) ^ n =
        cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := by
      rw [zw_cexp_zpow, zw_cexp_zpow, ← Complex.exp_add]
      congr 1; linear_combination (π * I * τ) * hk
    have p2 : cexp (2 * π * I * u) * cexp (2 * π * I * τ) ^ n =
        cexp (2 * π * I * n * τ + 2 * π * I * u) := by
      rw [zw_cexp_zpow, ← Complex.exp_add]; congr 1; ring
    rw [alTerm_add_one hb0, div_mul_cancel₀ _ hb0, mul_assoc ((-1 : ℂ) ^ n), p1, p2]
  rw [zwMu, alSum, ← (Equiv.addRight (1 : ℤ)).tsum_eq (alTerm _ _ _)]
  simp only [Equiv.coe_addRight]
  rw [tsum_congr key, tsum_mul_left]
  have hb : (cexp (2 * π * I * v))⁻¹ * cexp (2 * π * I * v) = 1 := inv_mul_cancel₀ hb0
  linear_combination (-(cexp (π * I * u) * (zwTheta v τ)⁻¹ * ∑' n : ℤ, (-1) ^ n *
    cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
      (1 - cexp (2 * π * I * n * τ + 2 * π * I * u)))) * hb

/-- `μ(u + 1, v) = −μ(u, v)`. -/
theorem zwMu_add_one (u v τ : ℂ) : zwMu (u + 1) v τ = -zwMu u v τ := by
  have e1 : cexp (π * I * (u + 1)) = -cexp (π * I * u) := by
    rw [show π * I * (u + 1) = π * I * u + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have e2 : ∀ n : ℤ, cexp (2 * π * I * n * τ + 2 * π * I * (u + 1)) =
      cexp (2 * π * I * n * τ + 2 * π * I * u) := fun n ↦ by
    rw [show 2 * π * I * n * τ + 2 * π * I * (u + 1) =
      (2 * π * I * n * τ + 2 * π * I * u) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [zwMu, zwMu, e1]
  simp_rw [e2]
  ring

/-- **Proposition 1.4 (2)**: `μ(u + τ, v) = −e^{2πi(u−v)+πiτ}μ(u, v) − ie^{πi(u−v)+3πiτ/4}`. -/
theorem zwMu_add_tau {u v τ : ℂ} (hτ : 0 < τ.im) (hu : ZwOff τ u) (hv : ZwOff τ v) :
    zwMu (u + τ) v τ = -cexp (2 * π * I * (u - v) + π * I * τ) * zwMu u v τ -
      I * cexp (π * I * (u - v) + 3 * π * I * τ / 4) := by
  have hq0 : cexp (2 * π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hq := zw_norm_q_lt_one hτ
  have hb0 : cexp (2 * π * I * v) ≠ 0 := Complex.exp_ne_zero _
  have ha0 : cexp (2 * π * I * u) ≠ 0 := Complex.exp_ne_zero _
  have hx0 : cexp (2 * π * I * u) / cexp (2 * π * I * v) ≠ 0 := div_ne_zero ha0 hb0
  have hxz : ∀ k : ℤ, cexp (2 * π * I * u) / cexp (2 * π * I * v) * cexp (2 * π * I * v) ≠
      cexp (2 * π * I * τ) ^ k := fun k ↦ by
    rw [div_mul_cancel₀ _ hb0]; exact zwOff_cexp_ne hu k
  have hS := alSum_q_mul hq0 hq hx0 hb0 hxz
  have hT := zwTheta_eq_jTheta v hτ
  have hJ : jTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * v)) ≠ 0 :=
    jTheta_ne_zero hq0 hq hb0 (zwOff_cexp_ne hv)
  have e1 : cexp (2 * π * I * (u + τ)) / cexp (2 * π * I * v) =
      cexp (2 * π * I * τ) * (cexp (2 * π * I * u) / cexp (2 * π * I * v)) := by
    rw [mul_div_assoc', ← Complex.exp_add]; ring_nf
  rw [zwMu_eq_alSum, zwMu_eq_alSum, e1, hS, hT]
  set A := cexp (π * I * u) with hA
  set B := cexp (π * I * v) with hB
  set Q := cexp (π * I * τ / 4) with hQ
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hB0 : B ≠ 0 := Complex.exp_ne_zero _
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have r1 : cexp (2 * π * I * u) = A ^ 2 := by
    rw [hA, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have r2 : cexp (2 * π * I * v) = B ^ 2 := by
    rw [hB, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have r3 : cexp (π * I * (u + τ)) = A * Q ^ 4 := by
    rw [hA, hQ, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have r4 : cexp (π * I * τ / 4 - π * I * v) = Q / B := by
    rw [hB, hQ, ← Complex.exp_sub]
  have r5 : cexp (2 * π * I * (u - v) + π * I * τ) = A ^ 2 / B ^ 2 * Q ^ 4 := by
    rw [hA, hB, hQ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  have r6 : cexp (π * I * (u - v) + 3 * π * I * τ / 4) = A / B * Q ^ 3 := by
    rw [hA, hB, hQ, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  have r7 : cexp (2 * π * I * τ) = Q ^ 8 := by
    rw [hQ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [r1, r2, r3, r4, r5, r6]
  rw [r2, r7] at hJ
  rw [r7]
  generalize jTheta (Q ^ 8) (B ^ 2) = J at hJ ⊢
  generalize alSum (A ^ 2 / B ^ 2) (Q ^ 8) (B ^ 2) = S
  field_simp
  rw [I_sq]
  ring

lemma zw_aux_T (e Q T S q : ℂ) (hQ : Q ≠ 0) (h4 : Q * q = 1) :
    e / (Q * T) * S = q * (e / T * S) := by
  have : q = Q⁻¹ := by rw [← mul_right_inj' hQ, h4, mul_inv_cancel₀ hQ]
  rw [this]; ring

/-- **Proposition 1.5 (1)**: `μ(u, v; τ + 1) = e^{−πi/4}μ(u, v; τ)`. -/
theorem zwMu_T (u v τ : ℂ) : zwMu u v (τ + 1) = cexp (-(π * I / 4)) * zwMu u v τ := by
  have e1 : ∀ n : ℤ, cexp (π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v) =
      cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := fun n ↦ by
    have hk : ((zTri n : ℤ) : ℂ) * 2 = n * (n + 1) := by exact_mod_cast zTri_mul_two n
    rw [show π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v =
      (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + (zTri n : ℂ) * (2 * π * I) by
      linear_combination (-(π * I)) * hk, Complex.exp_add _ ((zTri n : ℂ) * (2 * π * I)),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e2 : ∀ n : ℤ, cexp (2 * π * I * n * (τ + 1) + 2 * π * I * u) =
      cexp (2 * π * I * n * τ + 2 * π * I * u) := fun n ↦ by
    rw [show 2 * π * I * n * (τ + 1) + 2 * π * I * u =
      (2 * π * I * n * τ + 2 * π * I * u) + n * (2 * π * I) by ring,
      Complex.exp_add _ ((n : ℂ) * (2 * π * I)), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [zwMu, zwMu, zwTheta_T]
  simp_rw [e1, e2]
  have h4 : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact zw_aux_T _ _ _ _ _ (Complex.exp_ne_zero _) h4

/-! ### The entire function `ϑ(u)μ(u, v)` -/

/-- `ϑ(u; τ)·μ(u, v; τ)`, an entire function of `u` (`alHat` is `j(a)` times the sum). -/
def muNum (u v τ : ℂ) : ℂ :=
  I * cexp (π * I * τ / 4) / (zwTheta v τ * cexp (2 * π * I * v)) *
    alHat (cexp (2 * π * I * τ)) (cexp (2 * π * I * v)) (cexp (2 * π * I * u))

theorem differentiable_muNum {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Differentiable ℂ fun u ↦ muNum u v τ := by
  have hA : Differentiable ℂ fun u ↦
      alHat (cexp (2 * π * I * τ)) (cexp (2 * π * I * v)) (cexp (2 * π * I * u)) :=
    fun u ↦ ((differentiableOn_alHat (Complex.exp_ne_zero _) (zw_norm_q_lt_one hτ)
      (Complex.exp_ne_zero _)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero (2 * π * I * u)))).comp u
      (f := fun u : ℂ ↦ cexp (2 * π * I * u)) (by fun_prop)
  exact (differentiable_const _).mul hA

theorem zwTheta_mul_zwMu {u v τ : ℂ} (hτ : 0 < τ.im) (hu : ZwOff τ u) :
    zwTheta u τ * zwMu u v τ = muNum u v τ := by
  have hq0 : cexp (2 * π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hq := zw_norm_q_lt_one hτ
  have hb0 : cexp (2 * π * I * v) ≠ 0 := Complex.exp_ne_zero _
  have ha0 : cexp (2 * π * I * u) ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, cexp (2 * π * I * u) / cexp (2 * π * I * v) * cexp (2 * π * I * v) ≠
      cexp (2 * π * I * τ) ^ k := fun k ↦ by
    rw [div_mul_cancel₀ _ hb0]; exact zwOff_cexp_ne hu k
  have hH := alHat_eq hq0 hq (div_ne_zero ha0 hb0) hb0 hxz
  rw [div_mul_cancel₀ _ hb0] at hH
  have e : cexp (π * I * τ / 4 - π * I * u) * cexp (π * I * u) = cexp (π * I * τ / 4) := by
    rw [← Complex.exp_add]; ring_nf
  rw [zwTheta_eq_jTheta u hτ, zwMu_eq_alSum, muNum, hH]
  linear_combination (I * alSum (cexp (2 * π * I * u) / cexp (2 * π * I * v))
      (cexp (2 * π * I * τ)) (cexp (2 * π * I * v)) *
        jTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * u)) *
          (zwTheta v τ * cexp (2 * π * I * v))⁻¹) * e

/-! ### Uniqueness -/

/-- An entire function with `E(u + 1) = E(u)` and `E(u + τ) = e^{−2πiv}E(u)`, where
`v ∉ ℤ + ℤτ`, vanishes. -/
theorem eq_zero_of_periodic_mul {E : ℂ → ℂ} (hE : Differentiable ℂ E) {τ v : ℂ}
    (hτ : 0 < τ.im) (hv : ZwOff τ v) (h1 : ∀ u, E (u + 1) = E u)
    (h2 : ∀ u, E (u + τ) = cexp (-(2 * π * I * v)) * E u) (u : ℂ) : E u = 0 := by
  set α : ℝ := v.im / τ.im with hα
  set G : ℂ → ℂ := fun u ↦ cexp (2 * π * I * α * u) * E u with hG
  have hGd : Differentiable ℂ G := fun u ↦
    ((Complex.differentiable_exp.comp (by fun_prop)) u).mul (hE u)
  have n1 : ‖cexp (2 * π * I * α)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have n2 : ‖cexp (2 * π * I * α * τ) * cexp (-(2 * π * I * v))‖ = 1 := by
    rw [← Complex.exp_add, Complex.norm_exp, Real.exp_eq_one_iff]
    simp only [add_re, mul_re, mul_im, neg_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re,
      I_im]
    rw [hα]; field_simp; ring
  have hG1 : ∀ u, G (u + 1) = cexp (2 * π * I * α) * G u := fun u ↦ by
    simp only [hG, h1]
    rw [← mul_assoc, ← Complex.exp_add]; ring_nf
  have hG2 : ∀ u, G (u + τ) = (cexp (2 * π * I * α * τ) * cexp (-(2 * π * I * v))) * G u :=
    fun u ↦ by
      simp only [hG, h2]
      rw [show cexp (2 * π * I * α * τ) * cexp (-(2 * π * I * v)) *
        (cexp (2 * π * I * α * u) * E u) = cexp (2 * π * I * α * τ + 2 * π * I * α * u) *
          (cexp (-(2 * π * I * v)) * E u) by rw [Complex.exp_add]; ring]
      congr 2; ring
  obtain ⟨C, hC⟩ := bounded_of_norm_periodic hGd.continuous hτ
    (fun u ↦ by rw [hG1, norm_mul, n1, one_mul]) (fun u ↦ by rw [hG2, norm_mul, n2, one_mul])
  have hconst : ∀ a b, G a = G b := hGd.apply_eq_apply_of_bounded (by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩)
  have hG0 : G 0 = 0 := by
    by_contra h0
    have e1 : cexp (2 * π * I * α) = 1 := by
      have := hG1 0
      rw [zero_add, hconst 1 0] at this
      exact (mul_eq_right₀ h0).1 this.symm
    have e2 : cexp (2 * π * I * α * τ) * cexp (-(2 * π * I * v)) = 1 := by
      have := hG2 0
      rw [zero_add, hconst τ 0] at this
      exact (mul_eq_right₀ h0).1 this.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 e1
    have hαk : (α : ℂ) = k := by
      have := hk
      field_simp at this
      linear_combination this
    rw [← Complex.exp_add, Complex.exp_eq_one_iff] at e2
    obtain ⟨m, hm⟩ := e2
    refine hv (-m) k ?_
    rw [hαk] at hm
    have : (2 * π * I) * (v - (-(m : ℂ) + k * τ)) = 0 := by linear_combination -hm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h zw_two_pi_I_ne_zero
    · push_cast; linear_combination h
  have := hconst u 0
  rw [hG0] at this
  simpa [hG, Complex.exp_ne_zero] using this

/-! ### The `S`-law -/

section SLaw

variable {τ v : ℂ}

/-- The second term `(−iτ)^{−1/2}e^{πi(u−v)²/τ}μ(u/τ, v/τ; −1/τ)` of the `S`-law. -/
def muS2 (u v τ : ℂ) : ℂ :=
  1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) * zwMu (u / τ) (v / τ) (-1 / τ)

/-- `D(u) = (1/2i)h(u − v) − μ(u, v) − muS2`. -/
def muSD (u v τ : ℂ) : ℂ := -I / 2 * mordellH (u - v) τ - zwMu u v τ - muS2 u v τ

/-- The entire function `E = ϑ(u)·D(u)`. -/
def muSE (u v τ : ℂ) : ℂ :=
  zwTheta u τ * (-I / 2 * mordellH (u - v) τ) - muNum u v τ -
    1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
      (I / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * u ^ 2 / τ))) * muNum (u / τ) (v / τ) (-1 / τ)

lemma zw_sqrt_ne_zero (hτ : 0 < τ.im) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Ne, Complex.cpow_eq_zero_iff]; push Not
  exact fun h ↦ absurd h (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0)

theorem differentiable_muSE (hτ : 0 < τ.im) : Differentiable ℂ fun u ↦ muSE u v τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h1 := differentiable_zwTheta hτ
  have h2 : Differentiable ℂ fun u ↦ mordellH (u - v) τ :=
    (differentiable_mordellH hτ).comp (differentiable_id.sub_const _)
  have h3 := differentiable_muNum hτ v
  have h4 : Differentiable ℂ fun u ↦ muNum (u / τ) (v / τ) (-1 / τ) :=
    (differentiable_muNum (mordell_inv_im hτ) (v / τ)).comp (differentiable_id.div_const _)
  unfold muSE
  fun_prop

/-- `ϑ(u; τ) = (i/√(−iτ))e^{−πiu²/τ}ϑ(u/τ; −1/τ)`. -/
lemma zwTheta_eq_S (u : ℂ) (hτ : 0 < τ.im) :
    zwTheta u τ = I / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * u ^ 2 / τ)) *
      zwTheta (u / τ) (-1 / τ) := by
  have hs := zw_sqrt_ne_zero hτ
  rw [zwTheta_S u hτ]
  have e : cexp (-(π * I * u ^ 2 / τ)) * cexp (π * I * u ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [show I / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * u ^ 2 / τ)) *
      (-I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * zwTheta u τ) =
      -(I * I) * (((-I * τ) ^ (1 / 2 : ℂ))⁻¹ * (-I * τ) ^ (1 / 2 : ℂ)) *
        (cexp (-(π * I * u ^ 2 / τ)) * cexp (π * I * u ^ 2 / τ)) * zwTheta u τ by ring,
    I_mul_I, inv_mul_cancel₀ hs, e]
  ring

theorem muSE_eq (hτ : 0 < τ.im) {u : ℂ} (hu : ZwOff τ u) :
    muSE u v τ = zwTheta u τ * muSD u v τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hu' := zwOff_div hτ0 hu
  rw [muSE, muSD, muS2, ← zwTheta_mul_zwMu hτ hu,
    ← zwTheta_mul_zwMu (mordell_inv_im hτ) hu', zwTheta_eq_S u hτ]
  ring

theorem muSD_add_one (hτ : 0 < τ.im) (hv : ZwOff τ v) {u : ℂ} (hu : ZwOff τ u) :
    muSD (u + 1) v τ = -muSD u v τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs := zw_sqrt_ne_zero hτ
  have hτ' := mordell_inv_im hτ
  set w := (u + 1) / τ with hw
  have hw' : ZwOff (-1 / τ) w := zwOff_div hτ0 (zwOff_add_one hu)
  have hv' : ZwOff (-1 / τ) (v / τ) := zwOff_div hτ0 hv
  have hM := zwMu_add_tau hτ' hw' hv'
  have ew : w + -1 / τ = u / τ := by rw [hw]; field_simp; ring
  rw [ew] at hM
  have hH := mordellH_add_one (u - v) hτ
  rw [show u - v + 1 = u + 1 - v by ring] at hH
  rw [muSD, muSD, muS2, muS2, zwMu_add_one, ← hw]
  set X := cexp (2 * π * I * (w - v / τ) + π * I * (-1 / τ)) with hX
  set Y := cexp (π * I * (w - v / τ) + 3 * π * I * (-1 / τ) / 4) with hY
  have eX : cexp (π * I * (u + 1 - v) ^ 2 / τ) = X * cexp (π * I * (u - v) ^ 2 / τ) := by
    rw [hX, ← Complex.exp_add, hw]; congr 1; field_simp; ring
  have eY : cexp (π * I * (u - v) ^ 2 / τ) * Y = cexp (π * I * (u - v + 1 / 2) ^ 2 / τ) := by
    rw [hY, ← Complex.exp_add, hw]; congr 1; field_simp; ring
  linear_combination (-I / 2) * hH +
    (-(1 / (-I * τ) ^ (1 / 2 : ℂ)) * zwMu w (v / τ) (-1 / τ)) * eX +
    (-(1 / (-I * τ) ^ (1 / 2 : ℂ)) * cexp (π * I * (u - v) ^ 2 / τ)) * hM +
    (1 / (-I * τ) ^ (1 / 2 : ℂ) * I) * eY

theorem muSD_add_tau (hτ : 0 < τ.im) (hv : ZwOff τ v) {u : ℂ} (hu : ZwOff τ u) :
    muSD (u + τ) v τ = -cexp (2 * π * I * (u - v) + π * I * τ) * muSD u v τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hM := zwMu_add_tau hτ hu hv
  have hH := mordellH_add_tau (u - v) hτ
  rw [show u - v + τ = u + τ - v by ring] at hH
  have e1 : (u + τ) / τ = u / τ + 1 := by field_simp
  rw [muSD, muSD, muS2, muS2, e1, zwMu_add_one, hM]
  set P := cexp (2 * π * I * (u - v) + π * I * τ) with hP
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hPP : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0
  have eP : cexp (π * I * (u + τ - v) ^ 2 / τ) = cexp (π * I * (u - v) ^ 2 / τ) * P := by
    rw [hP, ← Complex.exp_add]; congr 1; field_simp; ring
  have eQ : cexp (-(2 * π * I * (u - v)) - π * I * τ) = P⁻¹ := by
    rw [hP, ← Complex.exp_neg]; congr 1; ring
  have eR : P * cexp (-(π * I * (u - v)) - π * I * τ / 4) =
      cexp (π * I * (u - v) + 3 * π * I * τ / 4) := by
    rw [hP, ← Complex.exp_add]; congr 1; ring
  rw [eQ] at hH
  linear_combination (-I / 2 * P) * hH + (I / 2 * mordellH (u + τ - v) τ) * hPP + (-I) * eR +
    (1 / (-I * τ) ^ (1 / 2 : ℂ) * zwMu (u / τ) (v / τ) (-1 / τ)) * eP

theorem muSE_add_one (hτ : 0 < τ.im) (hv : ZwOff τ v) (u : ℂ) :
    muSE (u + 1) v τ = muSE u v τ := by
  have hE := differentiable_muSE (v := v) hτ
  have hc : Continuous fun u ↦ muSE (u + 1) v τ - muSE u v τ :=
    (hE.continuous.comp (continuous_id.add continuous_const)).sub hE.continuous
  have := eq_zero_of_zwOff hc τ (fun u hu ↦ by
    rw [muSE_eq hτ (zwOff_add_one hu), muSE_eq hτ hu, muSD_add_one hτ hv hu, zwTheta_add_one]
    ring) u
  linear_combination this

theorem muSE_add_tau (hτ : 0 < τ.im) (hv : ZwOff τ v) (u : ℂ) :
    muSE (u + τ) v τ = cexp (-(2 * π * I * v)) * muSE u v τ := by
  have hE := differentiable_muSE (v := v) hτ
  have hc : Continuous fun u ↦ muSE (u + τ) v τ - cexp (-(2 * π * I * v)) * muSE u v τ :=
    (hE.continuous.comp (continuous_id.add continuous_const)).sub
      (continuous_const.mul hE.continuous)
  have := eq_zero_of_zwOff hc τ (fun u hu ↦ by
    rw [muSE_eq hτ (zwOff_add_tau hu), muSE_eq hτ hu, muSD_add_tau hτ hv hu,
      zwTheta_add_tau u hτ]
    have e : cexp (-(π * I * τ) - 2 * π * I * u) * cexp (2 * π * I * (u - v) + π * I * τ) =
        cexp (-(2 * π * I * v)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (zwTheta u τ * muSD u v τ) * e) u
  linear_combination this

/-- **Zwegers, Proposition 1.5 (2)** (the `S`-law of `μ`): for `Im τ > 0` and
`u, v ∉ ℤ + ℤτ`,
`μ(u, v; τ) + (−iτ)^{−1/2}e^{πi(u−v)²/τ}μ(u/τ, v/τ; −1/τ) = (1/2i)h(u − v; τ)`. -/
theorem zwMu_S (hτ : 0 < τ.im) {u : ℂ} (hu : ZwOff τ u) (hv : ZwOff τ v) :
    zwMu u v τ + 1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
      zwMu (u / τ) (v / τ) (-1 / τ) = -I / 2 * mordellH (u - v) τ := by
  have h0 := eq_zero_of_periodic_mul (differentiable_muSE (v := v) hτ) hτ hv
    (muSE_add_one hτ hv) (muSE_add_tau hτ hv) u
  rw [muSE_eq hτ hu] at h0
  have hD := (mul_eq_zero.1 h0).resolve_left (zwTheta_ne_zero hτ hu)
  rw [muSD, muS2] at hD
  linear_combination -hD

end SLaw

end QSeries.AppellLerch
