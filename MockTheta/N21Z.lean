module

public import MockTheta.N21AThm
public import MockTheta.N21CThm
public import MockTheta.N21B
import Mathlib.Tactic

/-!
# v12 Theorems A, B, C and v18 Theorem Z: the exact formula of the `z`-family

Notation of `N21Defs.lean`: `Im x > 0`, `b = x^{1/2}`, `q = e(x)`, `p = e(−1/(2x))`, Faddeev's
`Φ_b`, `g_u(y) = e^{−πiy²+2πuy}/Φ_b(y)`, the state integral `I(u) = ∫_L g_u` and the kernel
integral `J(u) = ∫_L g_u/(1 + e^{2πy/b})` over `L = e^{−iδ}ℝ`, `0 < δ < π/2 − arg b`.

* `n21_thmA` (v12 Theorem A): `J(u)` = residue sum + dual sum of state integrals, closing the
  contour on either side (proved in `N21AThm.lean` etc.).
* `n21_thmB` (v12 Theorem B): the three-term relations (B1), the dual sums (B2) as
  `𝒲`, `𝒢₀`, `𝒢₁` (from `N21B.lean`, `QSeries/Analytic/RecurrenceSum.lean`), and (B3).
* `n21_thmC` (v12 Theorem C): `I(u) = c·e^{−πiu²/2}·D(u)` (proved in `N21CThm.lean` on the
  lines parallel to `ib`, and carried to `L` by `n21_I_eq_Il`).
* `n21_thmZ` (v18 Theorem Z): the formulas (Z↑), (Z↓), the strip form, and `D` in terms of
  `H(·; q)`, `H(·; p²)`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

variable {x : ℂ} {δ : ℝ}

/-! ### Theorem C on `L` -/

/-- **Theorem C** of v12 (the kernel-free integral). For every `u ∈ ℂ`:
`I(u) = c·e^{−πi·u²/2}·D(u)`, with `c = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}` and
`D(u) = Σ_{k,n≥0} (−1)^{kn+n}e^{πiu(bk+n/b)}q^{k²/4}p^{n²/2+n}/((q; q)_k(p²; p²)_n)`.

[formalises: v12 Theorem C (the formula for I, without the four special values)]

Scope: `I(u)` is `n21_I x δ u`, the integral over `L = e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b`;
`c`, `D` are `n21_c`, `n21_D` (an unconditional sum over `ℕ × ℕ`; it converges absolutely,
`n21_D_eq_H`), with `q^{k²/4} = e(k²x/4)`, `p^{n²/2+n} = e((n²/2+n)(−1/x)/2)`. Not included: the
"in particular" clause, the values `I(±1/(2b))`, `I(b ± 1/(2b))` in terms of the bilinear forms
`𝓑₁, …, 𝓑₄` of v6 and `c·p^{1/8} = κ/(2P)`. The proof is not the one of the text: it uses one
Fourier transform of `Φ_b` (`n21_c_fourier`), Theorem 120 of v110 (`Z9.z9_theorem120_Gamma`)
and the inversion relation, on a line parallel to `ib` (`n21_Il_eq`). -/
theorem n21_thmC (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_I x δ u = n21_c x * cexp (-(π * I * u ^ 2 / 2)) * n21_D x u :=
  (n21_I_eq_Il hx hδ hδ' (ν := 1 / 4) (by norm_num) u).trans
    (n21_Il_eq hx u (by norm_num) (by norm_num))

/-! ### Theorem B -/

/-- (B2) of v12 for the state integrals. -/
theorem n21_B2 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
      n21_I x δ u *
        (n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x ^ 2) - 1) -
      n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x * n21_I x δ (u + 1 / z9_b x) *
        n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) ∧
    ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) =
      n21_I x δ u * n21_G0 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) -
      n21_I x δ (u + 1 / z9_b x) *
        n21_G1 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) :=
  ⟨n21_B2_up_of_B1 hx (fun v ↦ (n21_B1 hx hδ hδ' v).1) u (n21_thmA_up hx hδ hδ' u).1,
    n21_B2_down_of_B1 hx (fun v ↦ (n21_B1 hx hδ hδ' v).1) u (n21_thmA_down hx hδ hδ' u).1⟩

/-- The strip form of (B2). -/
theorem n21_B2_strip (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
      -(n21_I x δ (u - 1 / z9_b x) *
        n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x))) +
      n21_p x * (n21_p x * cexp (2 * π * I * u / z9_b x)) * n21_I x δ u *
        n21_W (n21_p x) (n21_p x ^ 2 * (n21_p x * cexp (2 * π * I * u / z9_b x))) :=
  n21_B2_strip_of_B1 hx (fun v ↦ (n21_B1 hx hδ hδ' v).1) u (n21_thmA_up hx hδ hδ' u).1

/-! ### The prefactor `P` -/

lemma n21_q_norm_lt (hx : 0 < x.im) : ‖qOf x‖ < 1 := norm_qOf_lt_one hx

lemma n21_P_ne (hx : 0 < x.im) : n21_P x ≠ 0 := by
  rw [n21_P]
  exact div_ne_zero (qPochhammerInf_neg_self_ne_zero (n21_q_norm_lt hx))
    (mul_ne_zero (mul_ne_zero (z9_b_ne_zero hx) (qOf_ne_zero _))
      (qPochhammerInf_self_sq_ne_zero (n21_p_norm_lt hx)))

/-- The constant of the residue sums: `i·b·q^{1/8}·(p; p²)_∞/(−q; q)_∞ = i/P`. -/
lemma n21_res_const (hx : 0 < x.im) :
    I * z9_b x * qOf (x / 8) * ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞) =
      I / n21_P x := by
  have h1 := qPochhammerInf_neg_self_ne_zero (n21_q_norm_lt hx)
  have h2 := qPochhammerInf_self_sq_ne_zero (n21_p_norm_lt hx)
  have h3 := z9_b_ne_zero hx
  have h4 := qOf_ne_zero (x / 8)
  rw [n21_P]
  field_simp

/-! ### Theorem Z -/

lemma n21_div_b_sq (hx : 0 < x.im) (a : ℂ) : a / z9_b x / z9_b x = a / x := by
  rw [div_div, ← sq, z9_b_sq hx]

/-- `(Z↑)`, `(Z↓)` in the variable `u`. -/
theorem n21_Z_u (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_F (qOf x) (cexp (2 * π * I * u * z9_b x)) =
      I * n21_P x * cexp (-(π * I * u * z9_b x)) *
        (n21_J x δ u + ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x)) ∧
    n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) =
      -(2 * I) * n21_P x * cexp (π * I * u * z9_b x) *
        (n21_J x δ u - ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x)) := by
  have hP := n21_P_ne hx
  have hc := n21_res_const hx
  have hup := (n21_thmA_up hx hδ hδ' u).2
  have hdown := (n21_thmA_down hx hδ hδ' u).2
  have e1 : cexp (-(π * I * u * z9_b x)) * cexp (π * I * u * z9_b x) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hup' : n21_J x δ u = -(I / n21_P x * cexp (π * I * u * z9_b x) *
      n21_F (qOf x) (cexp (2 * π * I * u * z9_b x))) -
      ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) := by
    rw [hup, ← hc]; ring
  have hdown' : n21_J x δ u = I / n21_P x * cexp (-(π * I * u * z9_b x)) / 2 *
      n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) +
      ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) := by
    rw [hdown, ← hc]; ring
  constructor
  · rw [hup']
    field_simp
    linear_combination n21_F (qOf x) (cexp (2 * π * I * u * z9_b x)) * I ^ 2 * e1 +
      n21_F (qOf x) (cexp (2 * π * I * u * z9_b x)) * Complex.I_sq
  · rw [hdown']
    field_simp
    linear_combination n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) * I ^ 2 * e1 +
      n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) * Complex.I_sq

/-! ### (B3) -/

/-- `F_a(p) = Σ_{n≥1} p^{2n²−n}/(p; p²)_n` (v5), written with `n = k + 1`. -/
def n21_Fa (p : ℂ) : ℂ := ∑' k : ℕ, p ^ (2 * k ^ 2 + 3 * k + 1) / (p; p ^ 2)_(k + 1)

/-- `F_b(p) = Σ_{n≥1} p^{2n²−3n+1}/(p; p²)_n` (v5), written with `n = k + 1`. -/
def n21_Fb (p : ℂ) : ℂ := ∑' k : ℕ, p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_(k + 1)

/-- `𝒢₁(1) = F_a(p)/p`. -/
lemma n21_G1_one {p : ℂ} (hp0 : p ≠ 0) : n21_G1 p 1 = n21_Fa p / p := by
  rw [n21_G1, n21_Fa, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [inv_one, one_pow, one_mul, eq_div_iff hp0, pow_succ p (2 * k ^ 2 + 3 * k),
    div_mul_eq_mul_div]

/-- `𝒢₀(1) = F_b(p) − F_a(p)`. -/
lemma n21_G0_one {p : ℂ} (hp : ‖p‖ < 1) : n21_G0 p 1 = n21_Fb p - n21_Fa p := by
  obtain ⟨C, hC⟩ := exists_norm_inv_qPochhammer_self_sq_le hp
  have hsa : Summable fun k : ℕ ↦ p ^ (2 * k ^ 2 + 3 * k + 1) / (p; p ^ 2)_(k + 1) := by
    have := summable_norm_pow_mul_pow_mul hp 1 (e := fun k ↦ 2 * k ^ 2 + 3 * k + 1)
      (fun k ↦ by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by nlinarith))) (fun k ↦ hC (k + 1))
    simpa only [one_pow, one_mul, div_eq_mul_inv] using Summable.of_norm this
  have hsb : Summable fun k : ℕ ↦ p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_(k + 1) := by
    have := summable_norm_pow_mul_pow_mul hp 1 (e := fun k ↦ 2 * k ^ 2 + k)
      (fun k ↦ by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by nlinarith))) (fun k ↦ hC (k + 1))
    simpa only [one_pow, one_mul, div_eq_mul_inv] using Summable.of_norm this
  rw [n21_G0, n21_Fa, n21_Fb, ← hsb.tsum_sub hsa]
  refine tsum_congr fun k ↦ ?_
  have h1 := qPochhammer_self_sq_ne_zero hp k
  have h2 := qPochhammer_self_sq_ne_zero hp (k + 1)
  have h3 : (p; p ^ 2)_(k + 1) = (p; p ^ 2)_k * (1 - p ^ (2 * k + 1)) := by
    rw [qPochhammer_succ', ← pow_mul, ← pow_succ']
  rw [inv_one, one_pow, one_mul, ← sub_div, eq_div_iff h2, div_mul_eq_mul_div, eq_comm,
    eq_div_iff h1, h3]
  ring

/-- `T = p·e^{2πiu/b} = 1` exactly for `u ∈ 1/(2b) + b·ℤ`. -/
lemma n21_T_eq_one_iff (hx : 0 < x.im) (u : ℂ) :
    n21_p x * cexp (2 * π * I * u / z9_b x) = 1 ↔
      ∃ n : ℤ, u = 1 / (2 * z9_b x) + z9_b x * n := by
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  have hx2 := z9_b_sq hx
  rw [n21_p_eq, ← Complex.exp_add, Complex.exp_eq_one_iff]
  generalize z9_b x = b at hb hx2 ⊢
  subst hx2
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn ⊢
    linear_combination hn
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp
    ring

/-- (B3) of v12: the dual sums at `T = 1`. -/
theorem n21_B3 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) {u : ℂ}
    (hT : n21_p x * cexp (2 * π * I * u / z9_b x) = 1) :
    ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
      n21_I x δ u * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) -
      n21_I x δ (u - 1 / z9_b x) * n21_W (n21_p x) 1 ∧
    ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) =
      n21_I x δ u * n21_Fb (n21_p x) - n21_I x δ (u - 1 / z9_b x) * n21_Fa (n21_p x) := by
  have hp0 := n21_p_ne x
  have bs := n21_B2_strip hx hδ hδ' u
  have bd := (n21_B2 hx hδ hδ' u).2
  have b1 := (n21_B1 hx hδ hδ' (u - 1 / z9_b x)).1
  have hexp := n21_exp_sub hx u 1
  simp only [Nat.cast_one, mul_one] at hexp
  rw [hexp, show u - 1 / z9_b x + 1 / z9_b x = u by ring,
    show u - 1 / z9_b x + 2 / z9_b x = u + 1 / z9_b x by ring] at b1
  have hE : cexp (2 * π * I * u / z9_b x) = (n21_p x)⁻¹ := eq_inv_of_mul_eq_one_right hT
  rw [hT] at bs bd
  rw [hE] at b1
  rw [n21_G0_one (n21_p_norm_lt hx), n21_G1_one hp0] at bd
  simp only [mul_one] at bs
  constructor
  · rw [bs]; ring
  · rw [bd, b1]
    field_simp
    ring

/-! ### Theorems A, B, Z -/

/-- **Theorem A** of v12 (kernel integral = one-sided sum + dual sum of kernel-free integrals).
For every `u ∈ ℂ`, with both sums over `m` absolutely convergent,
(A↑) `J(u) = −i·b·q^{1/8}·e^{πiub}·((p; p²)_∞/(−q; q)_∞)·Ψ(e^{2πiub}) − Σ_{m≥1} (−1)ᵐ·I(u − m/b)`,
(A↓) `J(u) = +i·b·q^{1/8}·e^{−πiub}·((p; p²)_∞/(2(−q; q)_∞))·Ψ̌(e^{−2πiub}) +
Σ_{m≥0} (−1)ᵐ·I(u + m/b)`.

[formalises: v12 Theorem A]

Scope: `I`, `J` are `n21_I x δ`, `n21_J x δ`, the integrals over `L = e^{−iδ}ℝ` for any
`0 < δ < π/2 − arg b`; `Ψ`, `Ψ̌` are `n21_F (qOf x)`, `n21_Fc (qOf x)`; `q^{1/8} = qOf (x/8)`;
the sum over `m ≥ 1` is written with `m + 1`, `m ≥ 0`. The contours of the proof
(`N21ALine.lean`, `N21AThm.lean`) are lattice-adapted (lines parallel to `ib`), not those of
the text. -/
theorem n21_thmA (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    (Summable (fun m : ℕ ↦ ‖n21_I x δ (u - (m + 1) / z9_b x)‖) ∧
      Summable (fun m : ℕ ↦ ‖n21_I x δ (u + m / z9_b x)‖)) ∧
    n21_J x δ u = -(I * z9_b x * qOf (x / 8) * cexp (π * I * u * z9_b x) *
        ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞) *
        n21_F (qOf x) (cexp (2 * π * I * u * z9_b x))) -
      ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) ∧
    n21_J x δ u = I * z9_b x * qOf (x / 8) * cexp (-(π * I * u * z9_b x)) *
        ((n21_p x; n21_p x ^ 2)_∞ / (2 * (-qOf x; qOf x)_∞)) *
        n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) +
      ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) :=
  ⟨⟨(n21_thmA_up hx hδ hδ' u).1, (n21_thmA_down hx hδ hδ' u).1⟩,
    (n21_thmA_up hx hδ hδ' u).2, (n21_thmA_down hx hδ hδ' u).2⟩

/-- **Theorem B** of v12 (the dual sums). For every `u ∈ ℂ`:
(B1) `I(u) = p⁻¹e^{2πiu/b}[I(u + 1/b) + p⁻¹I(u + 2/b)]`, and likewise
`I(u) = q^{1/2}e^{2πiub}[I(u + b) + q^{1/2}I(u + 2b)]`.
(B2) With `t = p·e^{2πiu/b}`: `Σ_{m≥1} (−1)ᵐI(u − m/b) = I(u)[𝒲(t/p²) − 1] − (t/p)I(u + 1/b)𝒲(t)`
and `Σ_{m≥0} (−1)ᵐI(u + m/b) = I(u)𝒢₀(t) − I(u + 1/b)𝒢₁(t)`.
(B3) If `t = 1`, that is `u ∈ 1/(2b) + b·ℤ`: `Σ_{m≥1} (−1)ᵐI(u − m/b) = I(u)·p·W₃(p) −
I(u − 1/b)·W(p)` and `Σ_{m≥0} (−1)ᵐI(u + m/b) = I(u)·F_b(p) − I(u − 1/b)·F_a(p)`.

[formalises: v12 Theorem B]

Scope: `I` is `n21_I x δ` for any `0 < δ < π/2 − arg b`; `𝒲`, `𝒢₀`, `𝒢₁` are `n21_W`,
`n21_G0`, `n21_G1` at the nome `n21_p x`; `W(p) = 𝒲(1)`, `W₃(p) = 𝒲(p²)` as in the notation of
v12 (termwise the series `G(−p)`, `G(−p³)` of v4); `F_a`, `F_b` of v5 are `n21_Fa`, `n21_Fb`;
`q^{1/2} = qOf (x/2)`; the sums over `m ≥ 1` are written with `m + 1`. The sums converge
absolutely (`n21_thmA`). -/
theorem n21_thmB (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    (n21_I x δ u = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
        (n21_I x δ (u + 1 / z9_b x) + (n21_p x)⁻¹ * n21_I x δ (u + 2 / z9_b x)) ∧
      n21_I x δ u = qOf (x / 2) * cexp (2 * π * I * u * z9_b x) *
        (n21_I x δ (u + z9_b x) + qOf (x / 2) * n21_I x δ (u + 2 * z9_b x))) ∧
    (∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
        n21_I x δ u *
          (n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x ^ 2) - 1) -
        n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x * n21_I x δ (u + 1 / z9_b x) *
          n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) ∧
      ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) =
        n21_I x δ u * n21_G0 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) -
        n21_I x δ (u + 1 / z9_b x) *
          n21_G1 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x))) ∧
    ((n21_p x * cexp (2 * π * I * u / z9_b x) = 1 ↔
        ∃ n : ℤ, u = 1 / (2 * z9_b x) + z9_b x * n) ∧
      (n21_p x * cexp (2 * π * I * u / z9_b x) = 1 →
        ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
          n21_I x δ u * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) -
          n21_I x δ (u - 1 / z9_b x) * n21_W (n21_p x) 1 ∧
        ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) =
          n21_I x δ u * n21_Fb (n21_p x) -
          n21_I x δ (u - 1 / z9_b x) * n21_Fa (n21_p x))) :=
  ⟨n21_B1 hx hδ hδ' u, n21_B2 hx hδ hδ' u, n21_T_eq_one_iff hx u,
    fun hT ↦ n21_B3 hx hδ hδ' hT⟩

/-- **Theorem Z** of v18 (the exact formula for `F(z)`, `z = e^{2πia}`, `u = a/b`). With
`ζ = e^{πia}`, `ζ̃ = e^{πia/x}`, `z̃ = ζ̃²`, `T = p·z̃`, for every `a ∈ ℂ`:
(Z↑) `F(z) = i·P·e^{−πia}·[J(a/b) + I(a/b)·(𝒲(T/p²) − 1) − (T/p)·I((a+1)/b)·𝒲(T)]`;
(Z↓) `F̌(1/z) = −2i·P·e^{πia}·[J(a/b) − I(a/b)·𝒢₀(T) + I((a+1)/b)·𝒢₁(T)]`;
(strip form) `F(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲(T) + p·T·I(a/b)·𝒲(p²T)]`;
`I(a/b) = c·e^{−πia²/(2x)}·D(a/b)` with `D(a/b) = H_e(ζ; q)·H(−ζ̃p; p²) + H_o(ζ; q)·H(ζ̃p; p²)`,
where `H(y; q) = Σ yᵐq^{m²/4}/(q; q)_m` and `H_e`, `H_o` are its even and odd parts in `y`.
Replacing `a` by `a ± 1` replaces `(ζ, ζ̃)` by `(−ζ, ζ̃·p^{∓1})`.

[formalises: v18 Theorem Z]

Scope: `F`, `F̌` are `n21_F (qOf x)`, `n21_Fc (qOf x)`; `I`, `J` are `n21_I x δ`, `n21_J x δ`
for any `0 < δ < π/2 − arg b`; `P`, `c`, `D` are `n21_P`, `n21_c`, `n21_D`; `H(·; q)`,
`H(·; p²)` are `n21_H x`, `n21_H (−1/x)`, `H_e`, `H_o` are `n21_He`, `n21_Ho`; `F̌(1/z)` is
written `F̌(e^{−2πia})`. -/
theorem n21_thmZ (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
      (n21_J x δ (a / z9_b x) + n21_I x δ (a / z9_b x) *
          (n21_W (n21_p x) (n21_p x * cexp (2 * π * I * a / x) / n21_p x ^ 2) - 1) -
        n21_p x * cexp (2 * π * I * a / x) / n21_p x * n21_I x δ ((a + 1) / z9_b x) *
          n21_W (n21_p x) (n21_p x * cexp (2 * π * I * a / x))) ∧
    n21_Fc (qOf x) (cexp (-(2 * π * I * a))) = -(2 * I) * n21_P x * cexp (π * I * a) *
      (n21_J x δ (a / z9_b x) -
        n21_I x δ (a / z9_b x) * n21_G0 (n21_p x) (n21_p x * cexp (2 * π * I * a / x)) +
        n21_I x δ ((a + 1) / z9_b x) *
          n21_G1 (n21_p x) (n21_p x * cexp (2 * π * I * a / x))) ∧
    n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
      (n21_J x δ (a / z9_b x) -
        n21_I x δ ((a - 1) / z9_b x) * n21_W (n21_p x) (n21_p x * cexp (2 * π * I * a / x)) +
        n21_p x * (n21_p x * cexp (2 * π * I * a / x)) * n21_I x δ (a / z9_b x) *
          n21_W (n21_p x) (n21_p x ^ 2 * (n21_p x * cexp (2 * π * I * a / x)))) ∧
    n21_I x δ (a / z9_b x) =
      n21_c x * cexp (-(π * I * a ^ 2 / (2 * x))) * n21_D x (a / z9_b x) ∧
    n21_D x (a / z9_b x) =
      n21_He x (cexp (π * I * a)) * n21_H (-1 / x) (-(cexp (π * I * a / x) * n21_p x)) +
      n21_Ho x (cexp (π * I * a)) * n21_H (-1 / x) (cexp (π * I * a / x) * n21_p x) ∧
    (cexp (π * I * (a + 1)) = -cexp (π * I * a) ∧
      cexp (π * I * (a + 1) / x) = cexp (π * I * a / x) * (n21_p x)⁻¹) ∧
    (cexp (π * I * (a - 1)) = -cexp (π * I * a) ∧
      cexp (π * I * (a - 1) / x) = cexp (π * I * a / x) * n21_p x) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have h1 : 2 * π * I * (a / z9_b x) * z9_b x = 2 * π * I * a := by field_simp
  have h2 : π * I * (a / z9_b x) * z9_b x = π * I * a := by field_simp
  have h3 : 2 * π * I * (a / z9_b x) / z9_b x = 2 * π * I * a / x := by
    rw [mul_div_assoc, n21_div_b_sq hx, mul_div_assoc]
  have h4 : a / z9_b x + 1 / z9_b x = (a + 1) / z9_b x := (add_div _ _ _).symm
  have h5 : a / z9_b x - 1 / z9_b x = (a - 1) / z9_b x := (sub_div _ _ _).symm
  have h6 : π * I * (a / z9_b x) / z9_b x = π * I * a / x := by
    rw [mul_div_assoc, n21_div_b_sq hx, mul_div_assoc]
  have h7 : π * I * (a / z9_b x) ^ 2 / 2 = π * I * a ^ 2 / (2 * x) := by
    rw [div_pow, z9_b_sq hx]; field_simp
  obtain ⟨zu, zd⟩ := n21_Z_u hx hδ hδ' (a / z9_b x)
  obtain ⟨bu, bd⟩ := n21_B2 hx hδ hδ' (a / z9_b x)
  have bs := n21_B2_strip hx hδ hδ' (a / z9_b x)
  have hC := n21_thmC hx hδ hδ' (a / z9_b x)
  have hD := (n21_D_eq_H hx (a / z9_b x)).2
  rw [h1, h2] at zu zd
  rw [h3, h4] at bu bd
  rw [h3, h5] at bs
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [zu, bu]; ring
  · rw [zd, bd]; ring
  · rw [zu, bs]; ring
  · rw [hC, h7]
  · rw [hD, h2, h6, mul_comm (n21_p x)]
  · rw [mul_add, Complex.exp_add, mul_one, Complex.exp_pi_mul_I, mul_neg_one]
  · rw [n21_p_eq, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; field_simp
  · rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_pi_mul_I, div_neg, div_one]
  · rw [n21_p_eq, ← Complex.exp_add]; congr 1; field_simp; ring

end MockTheta.N21
