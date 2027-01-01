module

public import MockTheta.N69BP105
import Mathlib.Tactic

/-!
# v129 Lemma P105 above the axis, and the whole lemma

For `Im x > 0` the kernel integrand of v30 is `f(y) = e^{−πiy² + 2πuy}/(Φ_b(y)·(1 + e^{2πy/b}))`
with `Φ_b = Z9.z9_Phi x` (the product formula at the modulus `x`). Its poles
`y_k = ib(k + ½)` (`N69.n69_b_yk`) are simple, and with
`C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)`, `z = e^{2πiub}`:

  `Res_{y_k} f = C·zᵏq^{k(k+1)/2}(−q; q)_k`, `Res_{y_{−m−1}} f = C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)`.

* `n74_P105_upper`: the residues as limits of `(y − y_k)·f(y)` for `Im x > 0`;
* `n74_P105_upper_C_ne`: `C ≠ 0`;
* `n74_P105`: the whole Lemma P105 (both half-planes; below the axis `N69.n69_b_P105`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N74

open MockTheta.Z9 MockTheta.Z7 MockTheta.N69 QSeries.Modular QSeries.Analytic

/-- The kernel integrand above the axis: `e^{−πiy² + 2πuy}/(Φ_b(y)·(1 + e^{2πy/b}))`. -/
def n74_f (x u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) / (z9_Phi x y * (1 + cexp (2 * π * y / z9_b x)))

/-- `C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)` above the axis, `z^{1/2} = e^{πiub}`. -/
def n74_C (x u : ℂ) : ℂ :=
  -(z9_b x / (2 * π)) * cexp (π * I * x / 4) * cexp (π * I * u * z9_b x) /
    z9_Phi x (n69_b_yk x 0)

/-- `N_k = (−q^{k+1}; q)_∞`, the value of the numerator of `Φ_b` at `y_k`. -/
def n74_Nk (x : ℂ) (k : ℤ) : ℂ :=
  qPochhammerInf (-cexp (2 * π * I * x * (k + 1))) (qOf x)

section
variable {x : ℂ}

lemma n74_upper_facts (hx : 0 < x.im) : x ≠ 0 ∧ z9_b x ≠ 0 ∧ z9_b x ^ 2 = x :=
  ⟨z9_ne_zero hx, z9_b_ne_zero hx, z9_b_sq hx⟩

lemma n74_norm_q (hx : 0 < x.im) : ‖qOf x‖ < 1 := z9_norm_Q_lt_one hx

lemma n74_aN (hx : 0 < x.im) (k : ℤ) :
    z9_aN x (n69_b_yk x k) = -cexp (2 * π * I * x * (k + 1)) := by
  obtain ⟨-, -, hb2⟩ := n74_upper_facts hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, hb2]
  unfold z9_aN n69_b_yk
  rw [neg_mul, ← Complex.exp_add]
  congr 2
  linear_combination (2 * π * I * (k + 1 / 2)) * hbb

lemma n74_aD (hx : 0 < x.im) (k : ℤ) :
    z9_aD x (n69_b_yk x k) = cexp (-(π * I / x)) := by
  obtain ⟨-, hb0, -⟩ := n74_upper_facts hx
  unfold z9_aD n69_b_yk
  rw [show 2 * π * (I * z9_b x * (k + 1 / 2)) / z9_b x = π * I + k * (2 * π * I) by
    field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

lemma n74_N_eq (hx : 0 < x.im) (k : ℤ) : z9_N x (n69_b_yk x k) = n74_Nk x k := by
  unfold z9_N n74_Nk; rw [n74_aN hx]; rfl

lemma n74_D_eq (hx : 0 < x.im) (k : ℤ) :
    z9_D x (n69_b_yk x k) = z9_D x (n69_b_yk x 0) := by
  unfold z9_D; rw [n74_aD hx, n74_aD hx]

lemma n74_Nk_step (hx : 0 < x.im) (k : ℤ) :
    n74_Nk x (k - 1) = (1 + cexp (2 * π * I * x * k)) * n74_Nk x k := by
  unfold n74_Nk
  rw [qPochhammerInf_eq_one_sub_mul _ (n74_norm_q hx), sub_neg_eq_add, neg_mul, qOf,
    ← Complex.exp_add]
  congr 4
  · push_cast; ring
  · push_cast; ring

lemma n74_Nk_ne (hx : 0 < x.im) (k : ℤ) : n74_Nk x k ≠ 0 := by
  unfold n74_Nk
  refine qPochhammerInf_ne_zero _ (n74_norm_q hx) fun i h ↦ ?_
  have he : cexp (2 * π * I * x * (k + 1)) * qOf x ^ i =
      cexp (2 * π * I * x * ((k + 1 + i : ℤ) : ℂ)) := by
    rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : cexp (2 * π * I * x * ((k + 1 + i : ℤ) : ℂ)) = -1 := by
    rw [← he]; linear_combination -h
  set n : ℤ := k + 1 + i
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn] at h1; norm_num at h1
  · have h2 := congrArg norm h1
    rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at h2
    have : (2 * π * I * x * (n : ℂ)).re = -(2 * π * x.im * n) := by simp
    rw [this, neg_eq_zero] at h2
    have hpi : (2 * π * x.im) ≠ 0 := by positivity
    exact hn (by exact_mod_cast (mul_eq_zero.mp h2).resolve_left hpi)

lemma n74_poch_ne {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : (-q; q)_m ≠ 0 := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    rw [qPochhammer_succ']
    refine mul_ne_zero ih ?_
    intro h
    have : q ^ (m + 1) = -1 := by linear_combination h
    have h2 := congrArg norm this
    rw [norm_pow, norm_neg, norm_one] at h2
    have : ‖q‖ ^ (m + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

lemma n74_Nk_pos (hx : 0 < x.im) (k : ℕ) :
    n74_Nk x 0 = (-qOf x; qOf x)_k * n74_Nk x k := by
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    have := n74_Nk_step hx ((k + 1 : ℕ) : ℤ)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at this
    rw [ih, this, qPochhammer_succ', show ((((k + 1 : ℕ) : ℤ) : ℂ)) = ((k + 1 : ℕ) : ℂ) by
      push_cast; ring, n69_b_qk]
    ring

lemma n74_Nk_neg (hx : 0 < x.im) (m : ℕ) :
    qOf x ^ (m * (m + 1) / 2) * n74_Nk x (-(m : ℤ) - 1) =
      2 * (-qOf x; qOf x)_m * n74_Nk x 0 := by
  have hq0 : qOf x ≠ 0 := qOf_ne_zero _
  induction m with
  | zero =>
    have := n74_Nk_step hx 0
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, zero_sub] at this
    have h1 : (-qOf x; qOf x)_0 = 1 := by simp [qPochhammer]
    rw [h1, Nat.cast_zero, neg_zero, zero_sub, this,
      show (0 : ℕ) * (0 + 1) / 2 = 0 from rfl, pow_zero]
    ring
  | succ m ih =>
    have := n74_Nk_step hx (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 - 1 = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at this
    have hc : cexp (2 * π * I * x * ((-(m : ℤ) - 1 : ℤ) : ℂ)) = (qOf x ^ (m + 1))⁻¹ := by
      rw [← n69_b_qk, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hc] at this
    rw [qPochhammer_succ', n69_b_tri2, pow_add, this]
    calc _ = (qOf x ^ (m + 1) + 1) * (qOf x ^ (m * (m + 1) / 2) * n74_Nk x (-(m : ℤ) - 1)) := by
          field_simp
      _ = _ := by rw [ih]; ring

end

/-- **Lemma P105** of v129 for `Im x > 0`. `Φ_b(y₀)` (`= Φ_b(ib/2)`) is finite and not zero, and
the residues of `f(y) = e^{−πiy² + 2πuy}/(Φ_b(y)(1 + e^{2πy/b}))` at the poles
`y_k = ib(k + ½)` are `C·zᵏq^{k(k+1)/2}(−q; q)_k` (`k ≥ 0`) and
`C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)` (`k = −m − 1`), `C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(y₀)`,
`z = e^{2πiub}`, `z^{1/2} = e^{πiub}`, `q = e(x)`.

Scope: `Im x > 0` (the other half-plane is `N69.n69_b_P105`); `Φ_b = Z9.z9_Phi x` (the product
formula at the modulus `x`), `b = z9_b x`; "finite and not zero" is `D(y₀) ≠ 0`, `N(y₀) ≠ 0`
for `Φ_b = N/D`; a residue is the limit of `(y − y_k)·f(y)` as `y → y_k`, `y ≠ y_k` (so the
poles are at most simple; they are simple as the limits are not zero, `n74_P105_upper_C_ne`).
[formalises: v129 Lemma P105 (Im x > 0)] -/
theorem n74_P105_upper {x : ℂ} (hx : 0 < x.im) (u : ℂ) :
    z9_D x (n69_b_yk x 0) ≠ 0 ∧ z9_N x (n69_b_yk x 0) ≠ 0 ∧
    (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n74_f x u y) (𝓝[≠] (n69_b_yk x k))
      (𝓝 (n74_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
        (-qOf x; qOf x)_k)))) ∧
    (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n74_f x u y)
      (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
      (𝓝 (n74_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
        qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m))))) := by
  obtain ⟨hx0, hb0, hb2⟩ := n74_upper_facts hx
  -- the denominator `D(y_k) = (Q̃^{1/2}; Q̃)_∞ ≠ 0`
  have hD : z9_D x (n69_b_yk x 0) ≠ 0 := by
    unfold z9_D
    rw [n74_aD hx]
    refine qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) fun i h ↦ ?_
    have h2 := congrArg norm h
    rw [z9_Qt, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.norm_exp, norm_one,
      Real.exp_eq_one_iff] at h2
    have hre : (-(π * I / x) + i * -(2 * π * I / x)).re = π * (2 * i + 1) * (x⁻¹).im := by
      simp [div_eq_mul_inv]; ring
    rw [hre] at h2
    have hxi : (x⁻¹).im < 0 := by
      rw [inv_im]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hx) (normSq_pos.mpr hx0)
    have : π * (2 * i + 1) * (x⁻¹).im < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hxi
    linarith
  have hN : ∀ k : ℤ, z9_N x (n69_b_yk x k) ≠ 0 := fun k ↦ by
    rw [n74_N_eq hx]; exact n74_Nk_ne hx k
  have hq0 : qOf x ≠ 0 := qOf_ne_zero _
  -- the residue at a simple pole
  have hres : ∀ k : ℤ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n74_f x u y)
      (𝓝[≠] (n69_b_yk x k))
      (𝓝 (cexp (-(π * I * n69_b_yk x k ^ 2) + 2 * π * u * n69_b_yk x k) *
        (z9_D x (n69_b_yk x 0) / n74_Nk x k) * (-(z9_b x / (2 * π))))) := by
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
        (z9_D x y / z9_N x y)) y₀ := by
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ((z9_differentiable_D hx).continuous.continuousAt).div
        ((z9_differentiable_N hx).continuous.continuousAt) (hN k)
    have hG' := hG.tendsto.mono_left (nhdsWithin_le_nhds (s := {y₀}ᶜ))
    have := hG'.mul hinv
    rw [n74_N_eq hx k, n74_D_eq hx k, inv_neg, inv_div] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
    simp only [slope_def_field, hh0, sub_zero, n74_f, z9_Phi, h]
    rw [inv_div]
    field_simp
  have hC : n74_C x u = -(z9_b x / (2 * π)) * cexp (π * I * x / 4) *
      cexp (π * I * u * z9_b x) * (z9_D x (n69_b_yk x 0) / n74_Nk x 0) := by
    unfold n74_C z9_Phi; rw [n74_N_eq hx 0]; field_simp
  -- the exponential at `y_k`
  have hexp : ∀ k : ℤ, -(π * I * n69_b_yk x k ^ 2) + 2 * π * u * n69_b_yk x k =
      π * I * x / 4 + (k * (k + 1) / 2) * (2 * π * I * x) + k * (2 * π * I * u * z9_b x) +
        π * I * u * z9_b x := by
    intro k
    unfold n69_b_yk
    rw [show -(π * I * (I * z9_b x * (k + 1 / 2)) ^ 2) = π * z9_b x ^ 2 * (k + 1 / 2) ^ 2 * I *
      (-(I * I)) by ring, I_mul_I, hb2]
    ring
  have hN0 : n74_Nk x 0 ≠ 0 := n74_Nk_ne hx 0
  refine ⟨hD, hN 0, fun k ↦ ?_, fun m ↦ ?_⟩
  · convert hres k using 2
    have hP := n74_poch_ne (n74_norm_q hx) k
    have hNk : n74_Nk x k = n74_Nk x 0 / (-qOf x; qOf x)_k := by
      rw [eq_div_iff hP, n74_Nk_pos hx k]; ring
    rw [hexp, hC, hNk]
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
    field_simp
  · convert hres (-(m : ℤ) - 1) using 2
    have hP := n74_poch_ne (n74_norm_q hx) m
    have hNm : n74_Nk x (-(m : ℤ) - 1) =
        2 * (-qOf x; qOf x)_m * n74_Nk x 0 / qOf x ^ (m * (m + 1) / 2) := by
      rw [eq_div_iff (pow_ne_zero _ hq0), ← n74_Nk_neg hx m]; ring
    rw [hexp, hC, hNm]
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

lemma n74_P105_upper_C_ne {x : ℂ} (hx : 0 < x.im) (u : ℂ) : n74_C x u ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := n74_P105_upper hx u
  obtain ⟨-, hb0, -⟩ := n74_upper_facts hx
  unfold n74_C z9_Phi
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb0
    (mul_ne_zero two_ne_zero this))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
    (div_ne_zero h2 h1)

/-- **Lemma P105** of v129, both half-planes. For `Im x ≠ 0`, with `Φ_b` the product formula at
the modulus `x` (`Im x > 0`) or at `1/x` (`Im x < 0`, `Φ_b = Φ_{1/b}`): `Φ_b(ib/2)` is finite and
not zero, the poles `y_k = ib(k + ½)` of the kernel integrand are simple (the limits below are
not zero), and the residues are `C·zᵏq^{k(k+1)/2}(−q; q)_k` (`k ≥ 0`) and
`C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)` (`k = −m − 1`), `C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(ib/2)`.

Scope: the two half-planes are stated separately, with the integrand `n74_f`, constant `n74_C`
above and `N69.n69_b_f`, `N69.n69_b_C` below the axis; a residue is the limit of
`(y − y_k)·f(y)` as `y → y_k`, `y ≠ y_k`.
[formalises: v129 Lemma P105] -/
theorem n74_P105 {x : ℂ} (u : ℂ) :
    (0 < x.im →
      z9_D x (n69_b_yk x 0) ≠ 0 ∧ z9_N x (n69_b_yk x 0) ≠ 0 ∧ n74_C x u ≠ 0 ∧
      (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n74_f x u y) (𝓝[≠] (n69_b_yk x k))
        (𝓝 (n74_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
          (-qOf x; qOf x)_k)))) ∧
      (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n74_f x u y)
        (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
        (𝓝 (n74_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
          qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m)))))) ∧
    (x.im < 0 →
      z9_D x⁻¹ (n69_b_yk x 0) ≠ 0 ∧ z9_N x⁻¹ (n69_b_yk x 0) ≠ 0 ∧ n69_b_C x u ≠ 0 ∧
      (∀ k : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x k) * n69_b_f x u y) (𝓝[≠] (n69_b_yk x k))
        (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ k * qOf x ^ (k * (k + 1) / 2) *
          (-qOf x; qOf x)_k)))) ∧
      (∀ m : ℕ, Tendsto (fun y ↦ (y - n69_b_yk x (-(m : ℤ) - 1)) * n69_b_f x u y)
        (𝓝[≠] (n69_b_yk x (-(m : ℤ) - 1)))
        (𝓝 (n69_b_C x u * (cexp (2 * π * I * u * z9_b x) ^ (-(m : ℤ) - 1) *
          qOf x ^ (m ^ 2 + m) / (2 * (-qOf x; qOf x)_m)))))) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := n74_P105_upper hx u
    exact ⟨h1, h2, n74_P105_upper_C_ne hx u, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := n69_b_P105 hx u
    exact ⟨h1, h2, n69_b_C_ne hx u, h3, h4⟩

end MockTheta.N74
