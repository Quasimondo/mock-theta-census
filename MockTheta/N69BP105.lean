module

public import MockTheta.N69BPropQ
import Mathlib.Tactic

/-!
# v129 Lemma P105 below the axis: the residues of the kernel integrand for `Im x < 0`

For `Im x < 0` the kernel integral of Proposition E (v30) has the integrand
`f(y) = e^{−πiy² + 2πuy}/(Φ_b(y)·(1 + e^{2πy/b}))` with `Φ_b = Φ_{1/b}` (`Z9.z9_Phi x⁻¹`, the
product formula at the modulus `1/x`). Its poles `y_k = ib(k + ½)`, `k ∈ ℤ`, are simple, and with
`C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)`, `z = e^{2πiub}`:

  `Res_{y_k} f = C·zᵏq^{k(k+1)/2}(−q; q)_k`, `Res_{y_{−m−1}} f = C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)`.

* `n69_b_P105`: the residues as limits of `(y − y_k)·f(y)` (`Φ_b(y₀)` finite and not zero),
  and `n69_b_C_ne`: `C ≠ 0`;
* `n69_b_propQ_iv_whole`: Proposition Q (iv) of v30: neither residue sum converges;
* `n69_b_propQ_whole`: Proposition Q of v30, all four parts.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N69

open MockTheta.Z9 MockTheta.Z7 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54
  MockTheta.N58 QSeries.Modular QSeries.Analytic

/-- The kernel integrand below the axis: `e^{−πiy² + 2πuy}/(Φ_{1/b}(y)·(1 + e^{2πy/b}))`. -/
def n69_b_f (x u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) / (z9_Phi x⁻¹ y * (1 + cexp (2 * π * y / z9_b x)))

/-- The poles `y_k = ib(k + ½)` of the kernel. -/
def n69_b_yk (x : ℂ) (k : ℤ) : ℂ := I * z9_b x * (k + 1 / 2)

/-- `C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)`, `z^{1/2} = e^{πiub}`. -/
def n69_b_C (x u : ℂ) : ℂ :=
  -(z9_b x / (2 * π)) * cexp (π * I * x / 4) * cexp (π * I * u * z9_b x) /
    z9_Phi x⁻¹ (n69_b_yk x 0)

/-- `D_k = (−qᵏ; q⁻¹)_∞`, the value of the denominator of `Φ_{1/b}` at `y_k`. -/
def n69_b_Dk (x : ℂ) (k : ℤ) : ℂ :=
  qPochhammerInf (-cexp (2 * π * I * x * k)) (cexp (-(2 * π * I * x)))

section
variable {x : ℂ}

lemma n69_b_lower_facts (hx : x.im < 0) :
    x ≠ 0 ∧ 0 < (x⁻¹).im ∧ z9_b x ≠ 0 ∧ z9_b x ^ 2 = x ∧ z9_b x⁻¹ = (z9_b x)⁻¹ := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hb2 : z9_b x ^ 2 = x := z7_sqrt_sq hx0
  refine ⟨hx0, ?_, ?_, hb2, n69_b_b_inv hs⟩
  · rw [inv_im]; exact div_pos (neg_pos.mpr hx) (normSq_pos.mpr hx0)
  · intro h0; rw [h0] at hb2; simp at hb2; exact hx0 hb2.symm

lemma n69_b_norm_r (hx : x.im < 0) : ‖cexp (-(2 * π * I * x))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp; nlinarith [Real.pi_pos]

lemma n69_b_aN (hx : x.im < 0) (k : ℤ) :
    z9_aN x⁻¹ (n69_b_yk x k) = cexp (π * I * x⁻¹) := by
  obtain ⟨-, -, hb0, -, hbi⟩ := n69_b_lower_facts hx
  unfold z9_aN n69_b_yk
  rw [hbi, show 2 * π * (z9_b x)⁻¹ * (I * z9_b x * (k + 1 / 2)) = π * I + k * (2 * π * I) by
    field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

lemma n69_b_aD (hx : x.im < 0) (k : ℤ) :
    z9_aD x⁻¹ (n69_b_yk x k) = -cexp (2 * π * I * x * k) := by
  obtain ⟨hx0, -, hb0, hb2, hbi⟩ := n69_b_lower_facts hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, hb2]
  unfold z9_aD n69_b_yk
  rw [hbi, neg_mul, ← Complex.exp_add]
  congr 2
  rw [div_inv_eq_mul, div_inv_eq_mul]
  linear_combination (2 * π * I * (k + 1 / 2)) * hbb

lemma n69_b_D_eq (hx : x.im < 0) (k : ℤ) : z9_D x⁻¹ (n69_b_yk x k) = n69_b_Dk x k := by
  unfold z9_D n69_b_Dk z9_Qt
  rw [n69_b_aD hx, show -(2 * π * I / x⁻¹) = -(2 * π * I * x) by field_simp]

lemma n69_b_Dk_step (hx : x.im < 0) (k : ℤ) :
    n69_b_Dk x k = (1 + cexp (2 * π * I * x * k)) * n69_b_Dk x (k - 1) := by
  unfold n69_b_Dk
  rw [qPochhammerInf_eq_one_sub_mul _ (n69_b_norm_r hx), sub_neg_eq_add, neg_mul,
    ← Complex.exp_add]
  congr 4
  push_cast; ring

lemma n69_b_qk (x : ℂ) (k : ℕ) : cexp (2 * π * I * x * k) = qOf x ^ k := by
  rw [qOf, ← Complex.exp_nat_mul]; congr 1; ring

lemma n69_b_Dk_pos (hx : x.im < 0) (k : ℕ) :
    n69_b_Dk x k = (-qOf x; qOf x)_k * n69_b_Dk x 0 := by
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    have := n69_b_Dk_step hx ((k + 1 : ℕ) : ℤ)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring, ih] at this
    rw [this, qPochhammer_succ', show ((((k + 1 : ℕ) : ℤ) : ℂ)) = ((k + 1 : ℕ) : ℂ) by
      push_cast; ring, n69_b_qk]
    ring

lemma n69_b_tri2 (m : ℕ) : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := n69_b_tri m

lemma n69_b_Dk_neg (hx : x.im < 0) (m : ℕ) :
    2 * (-qOf x; qOf x)_m * n69_b_Dk x (-(m : ℤ) - 1) =
      qOf x ^ (m * (m + 1) / 2) * n69_b_Dk x 0 := by
  have hq0 : qOf x ≠ 0 := qOf_ne_zero _
  induction m with
  | zero =>
    have := n69_b_Dk_step hx 0
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, zero_sub] at this
    have h1 : (-qOf x; qOf x)_0 = 1 := by simp [qPochhammer]
    rw [h1, this, Nat.cast_zero, neg_zero, zero_sub,
      show (0 : ℕ) * (0 + 1) / 2 = 0 from rfl, pow_zero]
    ring
  | succ m ih =>
    have := n69_b_Dk_step hx (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 - 1 = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at this
    have hc : cexp (2 * π * I * x * ((-(m : ℤ) - 1 : ℤ) : ℂ)) = (qOf x ^ (m + 1))⁻¹ := by
      rw [← n69_b_qk, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hc] at this
    rw [qPochhammer_succ', n69_b_tri2, pow_add, mul_right_comm (qOf x ^ (m * (m + 1) / 2)),
      ← ih, this]
    field_simp
    ring

end

/-- **Lemma P105** of v129 for `Im x < 0`. `Φ_b(y₀)` (`= Φ_{1/b}(ib/2)`) is finite and not zero,
and the residues of `f(y) = e^{−πiy² + 2πuy}/(Φ_b(y)(1 + e^{2πy/b}))` at the poles
`y_k = ib(k + ½)` are `C·zᵏq^{k(k+1)/2}(−q; q)_k` (`k ≥ 0`) and
`C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)` (`k = −m − 1`), `C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)`,
`z = e^{2πiub}`, `z^{1/2} = e^{πiub}`, `q = e(x)`.

Scope: `Im x < 0` only (the text also covers `Im x > 0`); `Φ_b = Z9.z9_Phi x⁻¹` (the product
formula at the modulus `1/x`, as in the kernel integral `n28_Jline` of Proposition E below the
axis), `b = z9_b x`; "finite and not zero" is `D(y₀) ≠ 0`, `N(y₀) ≠ 0` for `Φ_b = N/D`; a residue
is the limit of `(y − y_k)·f(y)` as `y → y_k`, `y ≠ y_k` (so the poles are at most simple; they
are simple as the limits are not zero, `n69_b_C_ne`).
[formalises: v129 Lemma P105 (Im x < 0)] -/
theorem n69_b_P105 {x : ℂ} (hx : x.im < 0) (u : ℂ) :
    z9_D x⁻¹ (n69_b_yk x 0) ≠ 0 ∧ z9_N x⁻¹ (n69_b_yk x 0) ≠ 0 ∧
    (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n69_b_f x u y) (𝓝[≠] (n69_b_yk x k))
      (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
        (-qOf x; qOf x)_k)))) ∧
    (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n69_b_f x u y)
      (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
      (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
        qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))))) := by
  obtain ⟨hx0, hxi, hb0, hb2, hbi⟩ := n69_b_lower_facts hx
  have hr := n69_b_norm_r hx
  -- the numerator `N(y_k) = (e^{πi/x}; e^{2πi/x})_∞ ≠ 0`
  have hN : ∀ k : ℤ, z9_N x⁻¹ (n69_b_yk x k) ≠ 0 := by
    intro k
    unfold z9_N
    rw [n69_b_aN hx]
    refine qPochhammerInf_ne_zero _ (z9_norm_Q_lt_one hxi) fun i h ↦ ?_
    have h2 := congrArg norm h
    rw [z9_Q, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.norm_exp, norm_one,
      Real.exp_eq_one_iff] at h2
    have : (π * I * x⁻¹ + i * (2 * π * I * x⁻¹)).re = -(π * (2 * i + 1) * (x⁻¹).im) := by
      simp; ring
    rw [this] at h2
    have : 0 < π * (2 * i + 1) * (x⁻¹).im := by positivity
    linarith
  -- the denominator `D(y₀) = (−1; q⁻¹)_∞ ≠ 0`
  have hD0 : n69_b_Dk x 0 ≠ 0 := by
    unfold n69_b_Dk
    refine qPochhammerInf_ne_zero _ hr fun i h ↦ ?_
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero] at h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · norm_num at h
    · have h2 := congrArg norm h
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow] at h2
      have := pow_lt_one₀ (norm_nonneg _) hr hi.ne'
      linarith
  have hq0 : qOf x ≠ 0 := qOf_ne_zero _
  -- the residue at a simple pole
  have hres : ∀ k : ℤ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n69_b_f x u y)
      (𝓝[≠] (n69_b_yk x k))
      (𝓝 (cexp (-(π * I * n69_b_yk x k ^ 2) + 2 * π * u * n69_b_yk x k) *
        (n69_b_Dk x k / z9_N x⁻¹ (n69_b_yk x k)) * (-(z9_b x / (2 * π))))) := by
    intro k
    set y₀ := n69_b_yk x k
    set h : ℂ → ℂ := fun y ↦ 1 + cexp (2 * π * y / z9_b x)
    have hh0 : h y₀ = 0 := by
      simp only [h, y₀, n69_b_yk]
      rw [show 2 * π * (I * z9_b x * (k + 1 / 2)) / z9_b x = π * I + k * (2 * π * I) by
        field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      ring
    have hd : HasDerivAt h (-(2 * π / z9_b x)) y₀ := by
      have h1 : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) y₀ := by
        simpa using ((hasDerivAt_id y₀).const_mul (2 * π : ℂ)).div_const (z9_b x)
      have h2 : HasDerivAt h (cexp (2 * π * y₀ / z9_b x) * (2 * π / z9_b x)) y₀ :=
        (h1.cexp).const_add 1
      have he : cexp (2 * π * y₀ / z9_b x) = -1 := by
        have : h y₀ = 1 + cexp (2 * π * y₀ / z9_b x) := rfl
        rw [hh0] at this; linear_combination -this
      rw [he] at h2
      convert h2 using 1; ring
    have hslope := hd.tendsto_slope
    have hne : -(2 * π / z9_b x) ≠ 0 := by
      simp [hb0, Real.pi_ne_zero]
    have hinv := hslope.inv₀ hne
    have hG : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) *
        (z9_D x⁻¹ y / z9_N x⁻¹ y)) y₀ := by
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ((z9_differentiable_D hxi).continuous.continuousAt).div
        ((z9_differentiable_N hxi).continuous.continuousAt) (hN k)
    have hG' := hG.tendsto.mono_left (nhdsWithin_le_nhds (s := {y₀}ᶜ))
    have := hG'.mul hinv
    rw [n69_b_D_eq hx k, inv_neg, inv_div] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
    simp only [slope_def_field, hh0, sub_zero, n69_b_f, z9_Phi, h]
    rw [inv_div]
    field_simp
  have hy0 : n69_b_yk x 0 = I * z9_b x * (1 / 2) := by simp [n69_b_yk]
  have hC : n69_b_C x u = -(z9_b x / (2 * π)) * cexp (π * I * x / 4) *
      cexp (π * I * u * z9_b x) * (n69_b_Dk x 0 / z9_N x⁻¹ (n69_b_yk x 0)) := by
    unfold n69_b_C z9_Phi; rw [n69_b_D_eq hx 0]; field_simp
  -- the exponential at `y_k`
  have hexp : ∀ k : ℤ, -(π * I * n69_b_yk x k ^ 2) + 2 * π * u * n69_b_yk x k =
      π * I * x / 4 + (k * (k + 1) / 2) * (2 * π * I * x) + k * (2 * π * I * u * z9_b x) +
        π * I * u * z9_b x := by
    intro k
    unfold n69_b_yk
    rw [show -(π * I * (I * z9_b x * (k + 1 / 2)) ^ 2) = π * z9_b x ^ 2 * (k + 1 / 2) ^ 2 * I *
      (-(I * I)) by ring, I_mul_I, hb2]
    ring
  have hNk : ∀ k : ℤ, z9_N x⁻¹ (n69_b_yk x k) = z9_N x⁻¹ (n69_b_yk x 0) := by
    intro k; unfold z9_N; rw [n69_b_aN hx, n69_b_aN hx]
  refine ⟨by rw [n69_b_D_eq hx]; exact hD0, hN 0, fun k ↦ ?_, fun m ↦ ?_⟩
  · convert hres k using 2
    rw [hexp, hC, hNk (k : ℤ), n69_b_Dk_pos hx k]
    have e1 : cexp (((k : ℤ) : ℂ) * (((k : ℤ) : ℂ) + 1) / 2 * (2 * π * I * x)) =
        qOf x ^ (k * (k + 1) / 2) := by
      rw [qOf, ← Complex.exp_nat_mul]; congr 1
      have : ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * (k + 1) / 2 := by
        rw [Nat.cast_div (Nat.even_mul_succ_self k).two_dvd (by norm_num)]; push_cast; ring
      rw [this]; push_cast; ring
    have e2 : cexp (((k : ℤ) : ℂ) * (2 * π * I * u * z9_b x)) =
        cexp (2 * π * I * u * z9_b x) ^ k := by
      rw [← Complex.exp_nat_mul]; push_cast; ring_nf
    simp only [Complex.exp_add, e1, e2]
    ring
  · convert hres (-(m : ℤ) - 1) using 2
    rw [hexp, hC, hNk (-(m : ℤ) - 1)]
    have hq1 : 1 < ‖qOf x‖ := by
      rw [qOf, Complex.norm_exp, Real.one_lt_exp_iff]; simp; nlinarith [Real.pi_pos]
    have hP := n69_b_poch_ne hq1 m
    have hD := n69_b_Dk_neg hx m
    have hDm : n69_b_Dk x (-(m : ℤ) - 1) =
        qOf x ^ (m * (m + 1) / 2) * n69_b_Dk x 0 / (2 * (-qOf x; qOf x)_m) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hP), ← hD]; ring
    rw [hDm]
    have e1 : cexp ((((-(m : ℤ) - 1 : ℤ)) : ℂ) * ((((-(m : ℤ) - 1 : ℤ)) : ℂ) + 1) / 2 *
        (2 * π * I * x)) = qOf x ^ (m * (m + 1) / 2) := by
      rw [qOf, ← Complex.exp_nat_mul]; congr 1
      have : ((m * (m + 1) / 2 : ℕ) : ℂ) = (m : ℂ) * (m + 1) / 2 := by
        rw [Nat.cast_div (Nat.even_mul_succ_self m).two_dvd (by norm_num)]; push_cast; ring
      rw [this]; push_cast; ring
    have e2 : cexp ((((-(m : ℤ) - 1 : ℤ)) : ℂ) * (2 * π * I * u * z9_b x)) =
        cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) := by
      rw [← Complex.exp_int_mul]
    have e3 : qOf x ^ (m ^ 2 + m) = qOf x ^ (m * (m + 1) / 2) * qOf x ^ (m * (m + 1) / 2) := by
      rw [← pow_add]; congr 1
      have := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
      nlinarith
    simp only [Complex.exp_add, e1, e2, e3]
    field_simp

lemma n69_b_C_ne {x : ℂ} (hx : x.im < 0) (u : ℂ) : n69_b_C x u ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := n69_b_P105 hx u
  obtain ⟨-, -, hb0, -, -⟩ := n69_b_lower_facts hx
  unfold n69_b_C z9_Phi
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb0
    (mul_ne_zero two_ne_zero this))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
    (div_ne_zero h2 h1)

/-- **Proposition Q (iv)** of v30. For `Im x < 0` (`|q| > 1`) neither residue sum of the kernel
integral converges: the residues at the upper poles are `C` times the terms of
`F(z) = Σ zᵏq^{k(k+1)/2}(−q; q)_k`, those at the lower poles `C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)`
(Lemma P105 of v129, `n69_b_P105`), `C ≠ 0`, and both families tend to infinity in norm. -/
theorem n69_b_propQ_iv_whole {x : ℂ} (hx : x.im < 0) (u : ℂ) :
    n69_b_C x u ≠ 0 ∧
    (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n69_b_f x u y) (𝓝[≠] (n69_b_yk x k))
      (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
        (-qOf x; qOf x)_k)))) ∧
    (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n69_b_f x u y)
      (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
      (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
        qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))))) ∧
    Tendsto (fun k : ℕ ↦ ‖n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k *
      qOf x ^ (k * (k + 1) / 2) * (-qOf x; qOf x)_k)‖) atTop atTop ∧
    Tendsto (fun m : ℕ ↦ ‖n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
      qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))‖) atTop atTop ∧
    ¬ Summable (fun k : ℕ ↦ n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k *
      qOf x ^ (k * (k + 1) / 2) * (-qOf x; qOf x)_k)) ∧
    ¬ Summable (fun m : ℕ ↦ n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
      qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))) := by
  obtain ⟨-, -, hk, hm⟩ := n69_b_P105 hx u
  have hC := n69_b_C_ne hx u
  have hq1 : 1 < ‖qOf x‖ := by
    rw [qOf, Complex.norm_exp, Real.one_lt_exp_iff]; simp; nlinarith [Real.pi_pos]
  obtain ⟨g1, g2, hs⟩ := n69_b_propQ_iv hq1 (Complex.exp_ne_zero (2 * π * I * u * z9_b x))
  refine ⟨hC, hk, hm, ?_, ?_, (hs _ hC).1, (hs _ hC).2⟩
  · simp only [norm_mul (n69_b_C x u)]
    exact Tendsto.const_mul_atTop (norm_pos_iff.mpr hC) g1
  · simp only [norm_mul (n69_b_C x u)]
    exact Tendsto.const_mul_atTop (norm_pos_iff.mpr hC) g2

/-- **Proposition Q** of v30, all parts.
(i) For `x ∈ ℂ \ (−∞, 0]`: `L·𝒥 = 1`, `L·𝒾₀ = L·𝒾₁ = 0`, `𝐒(a + x, x) = 𝐒(a, x)·𝐀(z)`,
`𝒥(a) − 𝒥(a + 1) = 𝒾₀(a)` and the recursion of the `𝒾` in `a → a + 1`.
(ii) `I(u; x) = I(u; 1/x)`; hence for `Im x < 0`, `I(a/b) = c·e^{−πia²/(2x)}·[H(ζ̃; p⁻²)·
H_e(ζq^{−1/2}; q⁻¹) − H(−ζ̃; p⁻²)·H_o(ζq^{−1/2}; q⁻¹)]`.
(iii) For `|q| > 1`, `y(z) − zq·y(zq) − zq²·y(zq²) = 1` has no convergent Laurent series solution.
(iv) For `Im x < 0` neither residue sum of the kernel integral converges: the residues at the
upper poles are `C` times the terms of `Σ zᵏq^{k(k+1)/2}(−q; q)_k`, those at the lower poles
`C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)`, and both grow without bound.

Scope: `I = n33_FI`, `𝐒 = n33_S` (Proposition E; below the axis `I` is defined through `1/x`, so
(ii) says that the continuation across `(0, ∞)` agrees); in (ii) `ζ = e^{πia}`, `ζ̃ = e^{πia/x}`,
`H(·; q⁻¹) = n21_H (−x)`, `H(·; p⁻²) = n21_H x⁻¹`, `c = n21_c x`; the "2 × 2 block" clause is
this formula at `u = a/b`, `(a − 1)/b`. In (iii) the equation is read coefficientwise
(`cₙ = (qⁿ + q²ⁿ)cₙ₋₁ + δ_{n,0}`, as in the text's proof) and `Σ cₙzⁿ` is not summable at any
`z ≠ 0`. In (iv) the kernel integrand is `n69_b_f` (`Φ_b = Φ_{1/b}` by the product formula),
residues are limits of `(y − y_k)·f(y)`, `z = e^{2πiub}`; "grow like a Gaussian" is weakened to
"tend to infinity in norm".
[formalises: v30 Proposition Q] -/
theorem n69_b_propQ_whole :
    (∀ x ∈ slitPlane, ∀ a : ℂ,
      (n33_cJ x a - cexp (2 * π * I * a) * qOf x * n33_cJ x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_cJ x (a + 2 * x) = 1 ∧
        n33_i0 x a - cexp (2 * π * I * a) * qOf x * n33_i0 x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_i0 x (a + 2 * x) = 0 ∧
        n33_i1 x a - cexp (2 * π * I * a) * qOf x * n33_i1 x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_i1 x (a + 2 * x) = 0) ∧
      n33_S x (a + x) = n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) ∧
      n33_cJ x a - n33_cJ x (a + 1) = n33_i0 x a ∧
      n33_i1 x (a + 1) = -n33_i0 x a ∧
      n33_i0 x (a + 1) = n21_p x * n33_i0 x a - n21_p x / n27_d_T x a * n33_i1 x a ∧
      n33_S x (a + 1) = n58_C x a * n33_S x a) ∧
    (∀ x ∈ slitPlane, ∀ u : ℂ, n33_FI x u = n33_FI x⁻¹ u) ∧
    (∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n33_FI x (a / z9_b x) = n21_c x * cexp (-(π * I * a ^ 2 / (2 * x))) *
        (n21_H x⁻¹ (cexp (π * I * a / x)) * n21_He (-x) (qOf (-x / 2) * cexp (π * I * a)) -
          n21_H x⁻¹ (-cexp (π * I * a / x)) *
            n21_Ho (-x) (qOf (-x / 2) * cexp (π * I * a)))) ∧
    (∀ q : ℂ, 1 < ‖q‖ → ∀ c : ℤ → ℂ,
      (∀ n : ℤ, c n = (q ^ n + q ^ (2 * n)) * c (n - 1) + if n = 0 then 1 else 0) →
      ∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℤ ↦ c n * z ^ n)) ∧
    (∀ x : ℂ, x.im < 0 → ∀ u : ℂ,
      n69_b_C x u ≠ 0 ∧
      (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n69_b_f x u y) (𝓝[≠] (n69_b_yk x k))
        (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
          (-qOf x; qOf x)_k)))) ∧
      (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n69_b_f x u y)
        (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
        (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
          qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))))) ∧
      ¬ Summable (fun k : ℕ ↦ n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k *
        qOf x ^ (k * (k + 1) / 2) * (-qOf x; qOf x)_k)) ∧
      ¬ Summable (fun m : ℕ ↦ n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
        qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n69_b_propQ
  refine ⟨h1, h2, h3, h4, fun x hx u ↦ ?_⟩
  obtain ⟨a, b, c, -, -, d, e⟩ := n69_b_propQ_iv_whole hx u
  exact ⟨a, b, c, d, e⟩

end MockTheta.N69
