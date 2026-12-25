module

public import MockTheta.LemmaP188
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-!
# v190: Lemma P190, Laplace's method with a complex parameter to every order

For `Ψ, 𝔞_k` analytic at `0` with `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β`, `τ` in a set `T` on which
`Re(Ψ(v)/τ) ≤ −κv²/|τ|`, and `A(v, τ) = Σ_{k<K} 𝔞_k(v)τ^k + O(|τ|^K)` for every `K`:
`∫_{−δ}^{δ} A e^{Ψ/τ} dv = (2πτ/β)^{1/2}(Σ_{j<J} c_jτ^j + O(|τ|^J))`.

The Gaussian moments `∫ v^{2m}e^{−bv²} = (2m − 1)!!/(2b)^m·(π/b)^{1/2}` are proved by
integration by parts. The integrand, extended by `0` outside `[−δ, δ]`, is compared pointwise on
the whole line with `e^{−βv²/(2τ)}·Σ_{k<J, l<2J} τ^{k−l}·T_{kl}(v)`, where `T_{kl}` is the Taylor
polynomial of degree `< 6J` of `χ^l𝔞_k/l!`, `χ = Ψ + βv²/2`; the difference is
`O(|τ|^J(1 + v²/|τ|)^{9J}e^{−κv²/(4|τ|)})`. The terms are collected by powers of `τ` (the
coefficients with `p < 3l` vanish because `χ` vanishes to order `3`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V190

lemma pow_abs_le_gauss {B : ℝ} (hB : 0 < B) (n : ℕ) (v : ℝ) :
    |v| ^ n * Real.exp (-B * v ^ 2) ≤
      (1 + n.factorial * (2 / B) ^ n) * Real.exp (-(B / 2) * v ^ 2) := by
  have h1 : |v| ^ n ≤ 1 + (v ^ 2) ^ n := by
    rcases le_or_gt |v| 1 with h | h
    · have : |v| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg v) h
      have : 0 ≤ (v ^ 2) ^ n := by positivity
      linarith
    · have : |v| ^ n ≤ (v ^ 2) ^ n := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) (by nlinarith) n
      linarith
  have h2 := V189.pow_le_exp_mul (c := B / 2) (by positivity) (sq_nonneg v) n
  rw [show 1 / (B / 2) = 2 / B by field_simp] at h2
  have e1 : Real.exp (-B * v ^ 2) ≤ Real.exp (-(B / 2) * v ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg v])
  have e2 : Real.exp (B / 2 * v ^ 2) * Real.exp (-B * v ^ 2) = Real.exp (-(B / 2) * v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc |v| ^ n * Real.exp (-B * v ^ 2) ≤ (1 + (v ^ 2) ^ n) * Real.exp (-B * v ^ 2) := by gcongr
    _ ≤ (1 + n.factorial * (2 / B) ^ n * Real.exp (B / 2 * v ^ 2)) * Real.exp (-B * v ^ 2) := by
        gcongr
    _ = Real.exp (-B * v ^ 2) + n.factorial * (2 / B) ^ n *
          (Real.exp (B / 2 * v ^ 2) * Real.exp (-B * v ^ 2)) := by ring
    _ ≤ _ := by rw [e2]; nlinarith [Real.exp_pos (-(B / 2) * v ^ 2)]

lemma norm_pow_cexp (b : ℂ) (n : ℕ) (v : ℝ) :
    ‖(v : ℂ) ^ n * cexp (-b * v ^ 2)‖ = |v| ^ n * Real.exp (-b.re * v ^ 2) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
    Complex.neg_re]

lemma integrable_pow_cexp {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    Integrable fun v : ℝ ↦ (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b.re / 2)).const_mul
    (1 + n.factorial * (2 / b.re) ^ n)).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  rw [norm_pow_cexp]; exact pow_abs_le_gauss hb n v

lemma moment_rec {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (n + 2) * cexp (-b * v ^ 2) =
      (n + 1) / (2 * b) * ∫ v : ℝ, (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1)) ((n + 1) * (x : ℂ) ^ n) x :=
    fun x ↦ by simpa using (hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ cexp (-b * (x : ℂ) ^ 2))
      (-2 * b * x * cexp (-b * (x : ℂ) ^ 2)) x := fun x ↦ by
    have := (((hasDerivAt_pow 2 (x : ℂ)).const_mul (-b)).cexp).comp_ofReal
    convert this using 1; push_cast; ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (by
      refine ((integrable_pow_cexp hb (n + 2)).const_mul (-2 * b)).congr
        (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      refine ((integrable_pow_cexp hb n).const_mul ((n : ℂ) + 1)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring)
    (integrable_pow_cexp hb (n + 1))
  have e1 : ∫ x : ℝ, (x : ℂ) ^ (n + 1) * (-2 * b * x * cexp (-b * (x : ℂ) ^ 2)) =
      -2 * b * ∫ v : ℝ, (v : ℂ) ^ (n + 2) * cexp (-b * v ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x : ℝ, ((n : ℂ) + 1) * (x : ℂ) ^ n * cexp (-b * (x : ℂ) ^ 2) =
      ((n : ℂ) + 1) * ∫ v : ℝ, (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2] at h
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hb0)]
  linear_combination -h

lemma moment_odd {b : ℂ} (n : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun v : ℝ ↦ (v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2)) volume
  have e : ∀ v : ℝ, ((-v : ℝ) : ℂ) ^ (2 * n + 1) * cexp (-b * ((-v : ℝ) : ℂ) ^ 2) =
      -((v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2)) := fun v ↦ by
    push_cast; rw [neg_pow, pow_succ (-1 : ℂ), pow_mul]; ring_nf
  simp only [e, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

lemma df_succ (m : ℕ) :
    (2 * (m + 1) - 1).doubleFactorial = (2 * m + 1) * (2 * m - 1).doubleFactorial := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

lemma moment_even {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (2 * m) * cexp (-b * v ^ 2) =
      ((2 * m - 1).doubleFactorial : ℂ) / (2 * b) ^ m * (π / b) ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  induction m with
  | zero => simpa using integral_gaussian_complex hb
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, moment_rec hb, ih, ← show 2 * (m + 1) = 2 * m + 2
      by ring, df_succ]
    push_cast
    field_simp
    ring


/-- `χ(v) = Ψ(v) + βv²/2`. -/
def chi (Ψ : ℂ → ℂ) (β : ℂ) (v : ℂ) : ℂ := Ψ v + β * v ^ 2 / 2

/-- The Taylor coefficient `[v^p]f` at `0`. -/
def tcoef (f : ℂ → ℂ) (p : ℕ) : ℂ := iteratedDeriv p f 0 / p.factorial

/-- `[v^p](χ(v)^l·𝔞_k(v)/l!)`. -/
def qc (Ψ : ℂ → ℂ) (β : ℂ) (𝔞 : ℕ → ℂ → ℂ) (k l p : ℕ) : ℂ :=
  tcoef (fun v ↦ chi Ψ β v ^ l * 𝔞 k v) p / l.factorial

/-- `[v^{2m}](χ^l·𝔞_k/l!)·(2m − 1)!!/β^m`. -/
def lapTerm (Ψ : ℂ → ℂ) (β : ℂ) (𝔞 : ℕ → ℂ → ℂ) (x : ℕ × ℕ × ℕ) : ℂ :=
  qc Ψ β 𝔞 x.1 x.2.1 (2 * x.2.2) * ((2 * x.2.2 - 1).doubleFactorial : ℂ) / β ^ x.2.2

/-- The index set of `c_j`: `(k, l, m)` with `k ≤ j`, `l ≤ 2j`, `m ≤ 3j`, `m + k = j + l`. -/
def lapIdx (j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (j + 1) ×ˢ Finset.range (2 * j + 1) ×ˢ Finset.range (3 * j + 1)).filter
    fun x ↦ x.2.2 + x.1 = j + x.2.1

/-- The coefficients `c_j` of Lemma P190:
`c_j = Σ [v^p](χ^l·𝔞_k/l!)·(p − 1)!!/β^{p/2}` over `l, k ≥ 0` and even `p = 2m` with
`m + k − l = j` (the other terms vanish: they need `l ≤ 2j`, `k ≤ j`, `m ≤ 3j`). -/
def lapCoef (Ψ : ℂ → ℂ) (β : ℂ) (𝔞 : ℕ → ℂ → ℂ) (j : ℕ) : ℂ :=
  ∑ x ∈ lapIdx j, lapTerm Ψ β 𝔞 x

lemma analyticAt_chi {Ψ : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) : AnalyticAt ℂ (chi Ψ β) 0 := by
  unfold chi; fun_prop

lemma chi_order {Ψ : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (hΨ0 : Ψ 0 = 0)
    (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β) :
    (3 : ℕ∞) ≤ analyticOrderAt (chi Ψ β) 0 := by
  have hc := analyticAt_chi (β := β) hΨ
  have hd : deriv (chi Ψ β) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv Ψ z + β * z := by
    filter_upwards [hΨ.eventually_analyticAt] with z hz
    have : HasDerivAt (chi Ψ β) (deriv Ψ z + β * z) z := by
      have := hz.differentiableAt.hasDerivAt.add (((hasDerivAt_pow 2 z).const_mul β).div_const 2)
      convert this using 1
      · funext x; simp [chi]
      · push_cast; ring
    exact this.deriv
  have hd0 : deriv (chi Ψ β) 0 = deriv Ψ 0 + β * 0 := hd.self_of_nhds
  have hdd := hd.deriv_eq
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc (n := 3)).2 fun i hi ↦ ?_
  interval_cases i
  · simp [chi, hΨ0]
  · rw [iteratedDeriv_one, hd0, hΨ1]; ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdd]
    have h1 : HasDerivAt (fun z ↦ deriv Ψ z + β * z) (deriv (deriv Ψ) 0 + β) 0 :=
      hΨ.deriv.differentiableAt.hasDerivAt.add ((hasDerivAt_id 0).const_mul β |>.congr_deriv
        (by simp))
    rw [h1.deriv, hΨ2]; ring

lemma qc_eq_zero {Ψ : ℂ → ℂ} {β : ℂ} {𝔞 : ℕ → ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (hΨ0 : Ψ 0 = 0)
    (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β) {k : ℕ} (ha : AnalyticAt ℂ (𝔞 k) 0)
    {l p : ℕ} (hp : p < 3 * l) : qc Ψ β 𝔞 k l p = 0 := by
  have hc := analyticAt_chi (β := β) hΨ
  have hf : AnalyticAt ℂ (chi Ψ β ^ l * 𝔞 k) 0 := (hc.pow l).mul ha
  have hord : ((3 * l : ℕ) : ℕ∞) ≤ analyticOrderAt (chi Ψ β ^ l * 𝔞 k) 0 := by
    rw [analyticOrderAt_mul (hc.pow l) ha, analyticOrderAt_pow hc]
    have := chi_order hΨ hΨ0 hΨ1 hΨ2
    calc ((3 * l : ℕ) : ℕ∞) = l • (3 : ℕ∞) := by push_cast; rw [nsmul_eq_mul]; ring
      _ ≤ l • analyticOrderAt (chi Ψ β) 0 := nsmul_le_nsmul_right this l
      _ ≤ _ := le_self_add
  have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1 hord p hp
  simp only [qc, tcoef]
  rw [show (fun v ↦ chi Ψ β v ^ l * 𝔞 k v) = chi Ψ β ^ l * 𝔞 k from rfl, this]
  simp


/-- `t^k/t^l·(t x)^{3J} ≤ t^J x^{3J}` for `l < 2J`, `0 < t ≤ 1`. -/
lemma tpow_bound {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) {J k l : ℕ} (hl : l < 2 * J) :
    t ^ k / t ^ l * (t * x) ^ (3 * J) ≤ t ^ J * x ^ (3 * J) := by
  rw [mul_pow, ← mul_assoc]
  gcongr
  rw [div_mul_eq_mul_div, ← pow_add, div_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_of_le_one ht.le ht1 (by omega)

/-- The pointwise estimate near `0` (all orders). -/
lemma near_bound_J {τ β Ψv χv Av : ℂ} {av : ℕ → ℂ} {Tv : ℕ → ℕ → ℂ} {v κ CK Ba Mχ MT : ℝ}
    {J : ℕ} (hτ : τ ≠ 0) (ht1 : ‖τ‖ ≤ 1) (hκ : 0 < κ) (hBa0 : 0 ≤ Ba) (hMT : 0 ≤ MT) (hMχ : 0 ≤ Mχ)
    (hΨχ : Ψv = -(β / 2) * v ^ 2 + χv)
    (hA : ‖Av - ∑ k ∈ Finset.range J, av k * τ ^ k‖ ≤ CK * ‖τ‖ ^ J)
    (hBa : ∀ k < J, ‖av k‖ ≤ Ba) (hχ : ‖χv‖ ≤ Mχ * |v| ^ 3) (hsm : Mχ * |v| ≤ κ / 4)
    (hT : ∀ k < J, ∀ l < 2 * J, ‖χv ^ l * av k / l.factorial - Tv k l‖ ≤ MT * |v| ^ (6 * J))
    (hre : (Ψv / τ).re ≤ -κ * v ^ 2 / ‖τ‖) (hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re) :
    ‖Av * cexp (Ψv / τ) - cexp (-(β / (2 * τ)) * v ^ 2) *
        ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), τ ^ k / τ ^ l * Tv k l‖ ≤
      ‖τ‖ ^ J * ((CK + J * Ba * Mχ ^ (2 * J) * (v ^ 2 / ‖τ‖) ^ (3 * J)) +
        J * (2 * J) * MT * (v ^ 2 / ‖τ‖) ^ (3 * J)) * Real.exp (-(κ / 4) * (v ^ 2 / ‖τ‖)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hE := V189.norm_gauss_le (v := v) hτ hb
  set t := ‖τ‖ with htdef
  set x := v ^ 2 / t with hx
  have hx0 : 0 ≤ x := by positivity
  have hv2 : v ^ 2 = t * x := by rw [hx]; field_simp
  set E := cexp (-(β / (2 * τ)) * v ^ 2)
  set w := χv / τ with hw
  set S := ∑ k ∈ Finset.range J, av k * τ ^ k
  have hkey : cexp (Ψv / τ) = E * cexp w := by
    rw [← Complex.exp_add, hΨχ, hw]; congr 1; field_simp
  have hsplit : ∑ k ∈ Finset.range J, av k * τ ^ k *
      ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ) =
      ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hw, div_pow]; field_simp
  have hid : Av * cexp (Ψv / τ) - E * ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
      τ ^ k / τ ^ l * Tv k l = (Av - S) * cexp (Ψv / τ) +
      E * ∑ k ∈ Finset.range J, av k * τ ^ k *
        (cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ)) +
      E * ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial - Tv k l) := by
    have h2 : ∑ k ∈ Finset.range J, av k * τ ^ k *
        (cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ)) =
        S * cexp w - ∑ k ∈ Finset.range J, av k * τ ^ k *
          ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, S, Finset.sum_mul]
    have h3 : ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial - Tv k l) =
        ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
          τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial) -
        ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), τ ^ k / τ ^ l * Tv k l := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2, h3, ← hsplit, hkey]; ring
  have hv3 : |v| ^ 3 = |v| * (t * x) := by rw [← hv2, ← sq_abs]; ring
  have hw1 : ‖w‖ ≤ Mχ * |v| ^ 3 / t := by
    rw [hw, norm_div]; exact div_le_div_of_nonneg_right hχ ht.le
  have hwκ : ‖w‖ ≤ κ / 4 * x := by
    refine hw1.trans ?_
    rw [hv3, show Mχ * (|v| * (t * x)) / t = Mχ * |v| * x by field_simp]
    exact mul_le_mul_of_nonneg_right hsm hx0
  have hw2J : ‖w‖ ^ (2 * J) ≤ Mχ ^ (2 * J) * (t ^ J * x ^ (3 * J)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hw1 _).trans_eq ?_
    have h6 : |v| ^ (3 * (2 * J)) = t ^ (3 * J) * x ^ (3 * J) := by
      rw [show 3 * (2 * J) = 2 * (3 * J) by ring, pow_mul, sq_abs, hv2, mul_pow]
    rw [div_pow, mul_pow, ← pow_mul, h6]
    field_simp
    ring
  have hΨn : ‖cexp (Ψv / τ)‖ ≤ Real.exp (-κ * x) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    rw [hx, mul_div_assoc']; exact hre
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have e1 : Real.exp (-κ * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(κ / 2) * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-(κ / 2) * x) * Real.exp (κ / 4 * x) = Real.exp (-(κ / 4) * x) := by
    rw [← Real.exp_add]; ring_nf
  have htk : ∀ k : ℕ, ‖τ ^ k‖ ≤ 1 := fun k ↦ by
    rw [norm_pow]; exact pow_le_one₀ ht.le ht1
  have hT2 : ‖∑ k ∈ Finset.range J, av k * τ ^ k *
      (cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ))‖ ≤
      J * (Ba * (Mχ ^ (2 * J) * (t ^ J * x ^ (3 * J)) * Real.exp (κ / 4 * x))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.range J, ‖av k * τ ^ k *
        (cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ))‖ ≤
        Ba * (Mχ ^ (2 * J) * (t ^ J * x ^ (3 * J)) * Real.exp (κ / 4 * x)) := by
      intro k hk
      rw [norm_mul, norm_mul]
      have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp w (2 * J)
      calc ‖av k‖ * ‖τ ^ k‖ * ‖cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ)‖
          ≤ Ba * 1 * (‖w‖ ^ (2 * J) * Real.exp ‖w‖) := by
            gcongr
            · exact hBa k (Finset.mem_range.1 hk)
            · exact htk k
        _ ≤ Ba * 1 * (Mχ ^ (2 * J) * (t ^ J * x ^ (3 * J)) * Real.exp (κ / 4 * x)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT3 : ‖∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
      τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial - Tv k l)‖ ≤
      J * (2 * J * (MT * (t ^ J * x ^ (3 * J)))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.range J, ‖∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial - Tv k l)‖ ≤
        2 * J * (MT * (t ^ J * x ^ (3 * J))) := by
      intro k hk
      refine (norm_sum_le _ _).trans ?_
      have : ∀ l ∈ Finset.range (2 * J), ‖τ ^ k / τ ^ l *
          (χv ^ l * av k / l.factorial - Tv k l)‖ ≤ MT * (t ^ J * x ^ (3 * J)) := by
        intro l hl
        rw [norm_mul, norm_div, norm_pow, norm_pow]
        calc t ^ k / t ^ l * ‖χv ^ l * av k / l.factorial - Tv k l‖
            ≤ t ^ k / t ^ l * (MT * |v| ^ (6 * J)) := by
              gcongr; exact hT k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl)
          _ = MT * (t ^ k / t ^ l * (t * x) ^ (3 * J)) := by
              rw [show 6 * J = 2 * (3 * J) by ring, pow_mul, sq_abs, hv2]; ring
          _ ≤ MT * (t ^ J * x ^ (3 * J)) := by
              exact mul_le_mul_of_nonneg_left (tpow_bound ht ht1 hx0 (Finset.mem_range.1 hl)) hMT
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul]
  have hEn := hE
  calc ‖Av - S‖ * ‖cexp (Ψv / τ)‖ + ‖E‖ * ‖∑ k ∈ Finset.range J, av k * τ ^ k *
        (cexp w - ∑ l ∈ Finset.range (2 * J), w ^ l / (l.factorial : ℂ))‖ +
      ‖E‖ * ‖∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * (χv ^ l * av k / l.factorial - Tv k l)‖
      ≤ CK * t ^ J * Real.exp (-κ * x) + Real.exp (-(κ / 2) * x) *
          (J * (Ba * (Mχ ^ (2 * J) * (t ^ J * x ^ (3 * J)) * Real.exp (κ / 4 * x)))) +
        Real.exp (-(κ / 2) * x) * (J * (2 * J * (MT * (t ^ J * x ^ (3 * J))))) := by
        have hCK : 0 ≤ CK * t ^ J := (norm_nonneg _).trans hA
        gcongr
    _ = CK * t ^ J * Real.exp (-κ * x) + J * Ba * Mχ ^ (2 * J) * t ^ J * x ^ (3 * J) *
          (Real.exp (-(κ / 2) * x) * Real.exp (κ / 4 * x)) +
        J * (2 * J) * MT * t ^ J * x ^ (3 * J) * Real.exp (-(κ / 2) * x) := by ring
    _ ≤ CK * t ^ J * Real.exp (-(κ / 4) * x) + J * Ba * Mχ ^ (2 * J) * t ^ J * x ^ (3 * J) *
          Real.exp (-(κ / 4) * x) +
        J * (2 * J) * MT * t ^ J * x ^ (3 * J) * Real.exp (-(κ / 4) * x) := by
        rw [e3]
        have hCK : 0 ≤ CK * t ^ J := (norm_nonneg _).trans hA
        gcongr
    _ = _ := by ring


/-- The pointwise estimate away from `0` (all orders). -/
lemma far_bound_J {τ β Fv : ℂ} {q : ℕ → ℕ → ℕ → ℂ} {v κ ρ BA : ℝ} {J : ℕ} (hτ : τ ≠ 0)
    (ht1 : ‖τ‖ ≤ 1) (hκ : 0 < κ) (hρ : 0 < ρ) (hv : ρ ≤ |v|) (hBA : 0 ≤ BA)
    (hq : ∀ k l p, p < 3 * l → q k l p = 0)
    (hF : ‖Fv‖ ≤ BA * Real.exp (-κ * (v ^ 2 / ‖τ‖)))
    (hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re) :
    ‖Fv - cexp (-(β / (2 * τ)) * v ^ 2) * ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * ∑ p ∈ Finset.range (6 * J), q k l p * (v : ℂ) ^ p‖ ≤
      ‖τ‖ ^ J * ((BA + ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        ∑ p ∈ Finset.range (6 * J), ‖q k l p‖) / ρ ^ (2 * J)) *
        (1 + v ^ 2 / ‖τ‖) ^ (9 * J) * Real.exp (-(κ / 4) * (v ^ 2 / ‖τ‖)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hE := V189.norm_gauss_le (v := v) hτ hb
  set t := ‖τ‖ with htdef
  set x := v ^ 2 / t with hx
  have hx0 : 0 ≤ x := by positivity
  have hv2 : v ^ 2 = t * x := by rw [hx]; field_simp
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have e1 : Real.exp (-κ * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(κ / 2) * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  set e4 := Real.exp (-(κ / 4) * x)
  have hX : 1 ≤ 1 + x := by linarith
  have hva : |v| ≤ 1 + x := by
    have : v ^ 2 ≤ x := by rw [hv2]; exact mul_le_of_le_one_left hx0 ht1
    rcases le_or_gt |v| 1 with h | h
    · linarith
    · have : |v| ≤ v ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
  have hterm : ∀ k l p, l < 2 * J → p < 6 * J →
      ‖τ ^ k / τ ^ l * (q k l p * (v : ℂ) ^ p)‖ ≤ ‖q k l p‖ * (1 + x) ^ (8 * J) := by
    intro k l p hl hp
    by_cases hpl : p < 3 * l
    · rw [hq k l p hpl]; simp
    push Not at hpl
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : t ^ k ≤ 1 := pow_le_one₀ ht.le ht1
    have h2 : |v| ^ p = |v| ^ (p - 2 * l) * (t ^ l * x ^ l) := by
      rw [← mul_pow, ← hv2, ← sq_abs, ← pow_mul, ← pow_add]; congr 1; omega
    have h3 : |v| ^ (p - 2 * l) * x ^ l ≤ (1 + x) ^ (8 * J) := by
      calc |v| ^ (p - 2 * l) * x ^ l ≤ (1 + x) ^ (p - 2 * l) * (1 + x) ^ l := by
            gcongr; linarith
        _ = (1 + x) ^ (p - 2 * l + l) := by rw [pow_add]
        _ ≤ (1 + x) ^ (8 * J) := pow_le_pow_right₀ hX (by omega)
    calc t ^ k / t ^ l * (‖q k l p‖ * |v| ^ p)
        = t ^ k * ‖q k l p‖ * (|v| ^ (p - 2 * l) * x ^ l) := by
          rw [h2]; field_simp
      _ ≤ 1 * ‖q k l p‖ * (1 + x) ^ (8 * J) := by gcongr
      _ = _ := by ring
  set Q := ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), ∑ p ∈ Finset.range (6 * J),
    ‖q k l p‖
  have hG : ‖∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
      τ ^ k / τ ^ l * ∑ p ∈ Finset.range (6 * J), q k l p * (v : ℂ) ^ p‖ ≤
      Q * (1 + x) ^ (8 * J) := by
    simp only [Q, Finset.sum_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    exact hterm k l p (Finset.mem_range.1 hl) (Finset.mem_range.1 hp)
  have hQ : 0 ≤ Q := by positivity
  have hone : 1 ≤ t ^ J * (1 + x) ^ J / ρ ^ (2 * J) := by
    rw [le_div_iff₀ (by positivity), one_mul, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc ρ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hρ.le hv 2
      _ = t * x := hv2
      _ ≤ t * (1 + x) := by gcongr; linarith
  have hsum : ‖Fv‖ + ‖cexp (-(β / (2 * τ)) * v ^ 2)‖ * (Q * (1 + x) ^ (8 * J)) ≤
      (BA + Q) * (1 + x) ^ (8 * J) * e4 := by
    have hp8 : 1 ≤ (1 + x) ^ (8 * J) := one_le_pow₀ hX
    have : ‖Fv‖ ≤ BA * (1 + x) ^ (8 * J) * e4 := by
      calc ‖Fv‖ ≤ BA * Real.exp (-κ * x) := hF
        _ ≤ BA * 1 * e4 := by rw [mul_one]; gcongr
        _ ≤ BA * (1 + x) ^ (8 * J) * e4 := by gcongr
    have : ‖cexp (-(β / (2 * τ)) * v ^ 2)‖ * (Q * (1 + x) ^ (8 * J)) ≤
        Q * (1 + x) ^ (8 * J) * e4 := by
      rw [mul_comm]; gcongr; exact hE.trans e2
    nlinarith
  calc _ ≤ ‖Fv‖ + ‖cexp (-(β / (2 * τ)) * v ^ 2)‖ * (Q * (1 + x) ^ (8 * J)) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; gcongr
    _ ≤ (BA + Q) * (1 + x) ^ (8 * J) * e4 := hsum
    _ ≤ (t ^ J * (1 + x) ^ J / ρ ^ (2 * J)) * ((BA + Q) * (1 + x) ^ (8 * J) * e4) :=
        le_mul_of_one_le_left (by positivity) hone
    _ = _ := by
        rw [show 9 * J = J + 8 * J by ring, pow_add]; ring


lemma sum_range_two_mul (f : ℕ → ℂ) (n : ℕ) :
    ∑ p ∈ Finset.range (2 * n), f p = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma integrable_poly_gauss {b : ℂ} (hb : 0 < b.re) (d : ℕ → ℂ) (N : ℕ) :
    Integrable fun v : ℝ ↦ cexp (-b * v ^ 2) * ∑ p ∈ Finset.range N, d p * (v : ℂ) ^ p := by
  simp only [Finset.mul_sum]
  refine integrable_finsetSum _ fun p _ ↦ ?_
  exact ((integrable_pow_cexp hb p).const_mul (d p)).congr (ae_of_all _ fun v ↦ by ring)

lemma integral_poly_gauss {b : ℂ} (hb : 0 < b.re) (d : ℕ → ℂ) (n : ℕ) :
    ∫ v : ℝ, cexp (-b * v ^ 2) * ∑ p ∈ Finset.range (2 * n), d p * (v : ℂ) ^ p =
      (π / b) ^ (1 / 2 : ℂ) *
        ∑ m ∈ Finset.range n, d (2 * m) * ((2 * m - 1).doubleFactorial / (2 * b) ^ m) := by
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun p _ ↦
    ((integrable_pow_cexp hb p).const_mul (d p)).congr (ae_of_all _ fun v ↦ by ring)]
  have hp : ∀ p, ∫ v : ℝ, cexp (-b * v ^ 2) * (d p * (v : ℂ) ^ p) =
      d p * ∫ v : ℝ, (v : ℂ) ^ p * cexp (-b * v ^ 2) := fun p ↦ by
    rw [← integral_const_mul]; congr 1; funext v; ring
  simp only [hp]
  rw [sum_range_two_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [moment_even hb, moment_odd]
  ring

/-- `(1 + x)^N e^{−κx/4} ≤ N!(8/κ)^N e^{κ/8}·e^{−κx/8}`. -/
lemma onepow_exp_le {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (N : ℕ) :
    (1 + x) ^ N * Real.exp (-(κ / 4) * x) ≤
      N.factorial * (8 / κ) ^ N * Real.exp (κ / 8) * Real.exp (-(κ / 8) * x) := by
  have h := V189.pow_le_exp_mul (c := κ / 8) (by positivity) (by linarith : 0 ≤ 1 + x) N
  rw [show 1 / (κ / 8) = 8 / κ by field_simp] at h
  calc (1 + x) ^ N * Real.exp (-(κ / 4) * x)
      ≤ N.factorial * (8 / κ) ^ N * Real.exp (κ / 8 * (1 + x)) * Real.exp (-(κ / 4) * x) := by
        gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc _ (Real.exp (κ / 8)), ← Real.exp_add]; ring_nf


/-- The box `k < J`, `l < 2J`, `m < 3J`. -/
def lapBox (J : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range J ×ˢ Finset.range (2 * J) ×ˢ Finset.range (3 * J)

/-- Collecting the Gaussian moments by powers of `τ`. -/
lemma collect {d : ℕ × ℕ × ℕ → ℂ} (hd : ∀ x : ℕ × ℕ × ℕ, 2 * x.2.2 < 3 * x.2.1 → d x = 0)
    {τ : ℂ} (hτ : τ ≠ 0) (ht1 : ‖τ‖ ≤ 1) (J : ℕ) :
    ‖∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), τ ^ k / τ ^ l *
        ∑ m ∈ Finset.range (3 * J), d (k, l, m) * τ ^ m -
      ∑ j ∈ Finset.range J, (∑ x ∈ lapIdx j, d x) * τ ^ j‖ ≤
      (∑ x ∈ lapBox J, ‖d x‖) * ‖τ‖ ^ J := by
  set e : ℕ × ℕ × ℕ → ℕ := fun x ↦ x.2.2 + x.1 - x.2.1
  set g : ℕ × ℕ × ℕ → ℂ := fun x ↦ τ ^ e x * d x
  have hW : ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), τ ^ k / τ ^ l *
      ∑ m ∈ Finset.range (3 * J), d (k, l, m) * τ ^ m = ∑ x ∈ lapBox J, g x := by
    rw [lapBox, Finset.sum_product, Finset.sum_congr rfl fun k _ ↦ Finset.sum_product _ _ _]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, e]
    by_cases h : 2 * m < 3 * l
    · rw [hd (k, l, m) h]; ring
    · push Not at h
      have : τ ^ (m + k - l) = τ ^ k * τ ^ m / τ ^ l := by
        rw [eq_div_iff (pow_ne_zero _ hτ), ← pow_add, ← pow_add]; congr 1; omega
      rw [this]; ring
  rw [hW, ← Finset.sum_filter_add_sum_filter_not (lapBox J) (fun x ↦ e x < J)]
  have hlow : ∑ x ∈ (lapBox J).filter (fun x ↦ e x < J), g x =
      ∑ j ∈ Finset.range J, (∑ x ∈ lapIdx j, d x) * τ ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range J) (g := e)
      (fun x hx ↦ Finset.mem_range.2 (Finset.mem_filter.1 hx).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [Finset.sum_mul]
    have hc : ∀ x ∈ ((lapBox J).filter (fun x ↦ e x < J)).filter (fun x ↦ e x = j),
        g x = d x * τ ^ j := fun x hx ↦ by
      simp only [g]; rw [(Finset.mem_filter.1 hx).2]; ring
    rw [Finset.sum_congr rfl hc]
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [lapIdx, lapBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      simp only [e]
      omega
    · intro x hx hx'
      by_cases h : 2 * x.2.2 < 3 * x.2.1
      · rw [hd x h]; ring
      · exfalso; apply hx'
        simp only [lapIdx, lapBox, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hx ⊢
        simp only [e] at hx
        omega
  rw [hlow, add_sub_cancel_left]
  have ht0 : 0 ≤ ‖τ‖ := norm_nonneg _
  calc ‖∑ x ∈ (lapBox J).filter (fun x ↦ ¬e x < J), g x‖
      ≤ ∑ x ∈ (lapBox J).filter (fun x ↦ ¬e x < J), ‖d x‖ * ‖τ‖ ^ J := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
        have hx' := (Finset.mem_filter.1 hx).2
        simp only [g, norm_mul, norm_pow]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 ht1 (not_lt.1 hx'))
          (norm_nonneg _)
    _ ≤ ∑ x ∈ lapBox J, ‖d x‖ * ‖τ‖ ^ J :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity
    _ = _ := by rw [Finset.sum_mul]


lemma re_b_ge' {Ψv β τ : ℂ} {v κ Mχ : ℝ} (hτ : τ ≠ 0) (hv0 : v ≠ 0)
    (hΨ : ‖Ψv + β * v ^ 2 / 2‖ ≤ Mχ * |v| ^ 3)
    (hre : (Ψv / τ).re ≤ -κ * v ^ 2 / ‖τ‖) (hsm : Mχ * |v| ≤ κ / 4) :
    κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set R := Ψv + β * v ^ 2 / 2
  have hsplit : Ψv / τ = -(β / (2 * τ)) * ((v ^ 2 : ℝ) : ℂ) + R / τ := by
    simp only [R]; push_cast; field_simp; ring
  have hre2 : (Ψv / τ).re = -(β / (2 * τ)).re * v ^ 2 + (R / τ).re := by
    rw [hsplit, Complex.add_re, Complex.re_mul_ofReal, Complex.neg_re]
  have hv2 : 0 < v ^ 2 := by positivity
  have hbd : |(R / τ).re| ≤ κ / 4 * v ^ 2 / ‖τ‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ ht.le
    calc ‖R‖ ≤ Mχ * |v| ^ 3 := hΨ
      _ = Mχ * |v| * v ^ 2 := by rw [← sq_abs]; ring
      _ ≤ κ / 4 * v ^ 2 := by gcongr
  have h3 := (abs_le.1 hbd).1
  have hκ : 0 ≤ κ := by
    have := (abs_nonneg _).trans hbd
    by_contra hk; push Not at hk
    have : κ / 4 * v ^ 2 / ‖τ‖ < 0 := div_neg_of_neg_of_pos (by nlinarith) ht
    linarith
  have key : -(β / (2 * τ)).re * v ^ 2 ≤ -κ * v ^ 2 / ‖τ‖ + κ / 4 * v ^ 2 / ‖τ‖ := by linarith
  have e : -κ * v ^ 2 / ‖τ‖ + κ / 4 * v ^ 2 / ‖τ‖ = -(3 / 2) * (κ / (2 * ‖τ‖)) * v ^ 2 := by
    field_simp; ring
  have hκ0 : 0 ≤ κ / (2 * ‖τ‖) * v ^ 2 := by positivity
  have : (κ / (2 * ‖τ‖)) * v ^ 2 ≤ (β / (2 * τ)).re * v ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this hv2

lemma chi_taylor {Ψ : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (hΨ0 : Ψ 0 = 0)
    (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ z : ℂ, ‖z‖ ≤ ρ → ‖chi Ψ β z‖ ≤ M * ‖z‖ ^ 3 := by
  obtain ⟨ρ, hρ, M, hM⟩ := V189.taylor_bound (analyticAt_chi (β := β) hΨ) 3
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_chi (β := β) hΨ)).1 (chi_order hΨ hΨ0 hΨ1 hΨ2)
  refine ⟨ρ, hρ, max M 0, le_max_right _ _, fun z hz' ↦ ?_⟩
  have h := hM z hz'
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hz k (by simpa using hk)]; simp, sub_zero] at h
  exact h.trans (by gcongr; exact le_max_left _ _)


/-- Finitely many bounds, each valid on some radius with some constant, hold on one radius
with one constant. -/
lemma finset_uniform {ι : Type*} (s : Finset ι) {P : ι → ℝ → ℝ → Prop}
    (hmono : ∀ i ρ ρ' M M', ρ' ≤ ρ → M ≤ M' → P i ρ M → P i ρ' M')
    (h : ∀ i ∈ s, ∃ ρ > 0, ∃ M, P i ρ M) : ∃ ρ > 0, ∃ M, ∀ i ∈ s, P i ρ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ1, hρ1, M1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨ρ2, hρ2, M2, h2⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, max M1 M2, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ _ _ (min_le_left _ _) (le_max_left _ _) h1
    · exact hmono _ _ _ _ _ (min_le_right _ _) (le_max_right _ _) (h2 i hi)

/-- The integral of the Gaussian part, collected by powers of `τ`. -/
lemma integral_gauss_part {Ψ : ℂ → ℂ} {β τ : ℂ} {𝔞 : ℕ → ℂ → ℂ} (hτ : τ ≠ 0)
    (hb : 0 < (β / (2 * τ)).re) (J : ℕ) :
    ∫ v : ℝ, cexp (-(β / (2 * τ)) * v ^ 2) * ∑ k ∈ Finset.range J,
        ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 k l p * (v : ℂ) ^ p =
      (2 * π * τ / β) ^ (1 / 2 : ℂ) * ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
        τ ^ k / τ ^ l * ∑ m ∈ Finset.range (3 * J), lapTerm Ψ β 𝔞 (k, l, m) * τ ^ m := by
  have hβ : β ≠ 0 := by rintro rfl; simp at hb
  set D : ℕ → ℂ := fun p ↦ ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
    τ ^ k / τ ^ l * qc Ψ β 𝔞 k l p
  have hG : ∀ v : ℝ, ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
      τ ^ k / τ ^ l * ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 k l p * (v : ℂ) ^ p =
      ∑ p ∈ Finset.range (2 * (3 * J)), D p * (v : ℂ) ^ p := fun v ↦ by
    rw [show 2 * (3 * J) = 6 * J by ring]
    simp only [D, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [hG]
  rw [integral_poly_gauss hb]
  have hπ : (π : ℂ) / (β / (2 * τ)) = 2 * π * τ / β := by field_simp
  rw [hπ]
  congr 1
  simp only [D, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [lapTerm]
  rw [show 2 * (β / (2 * τ)) = β / τ by field_simp, div_pow]
  field_simp


/-- Laplace's method with a complex parameter, to every order: the estimate behind
Lemma P190. -/
theorem laplace_bound_J {Ψ : ℂ → ℂ} {𝔞 : ℕ → ℂ → ℂ} {A : ℝ → ℂ → ℂ} {β : ℂ} {δ κ : ℝ}
    {T : Set ℂ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hΨc : ContinuousOn (fun v : ℝ ↦ Ψ v) (Icc (-δ) δ))
    (h𝔞c : ∀ k, ContinuousOn (fun v : ℝ ↦ 𝔞 k v) (Icc (-δ) δ))
    (hΨ : AnalyticAt ℂ Ψ 0) (h𝔞 : ∀ k, AnalyticAt ℂ (𝔞 k) 0)
    (hΨ0 : Ψ 0 = 0) (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β)
    (hT0 : ∀ τ ∈ T, τ ≠ 0)
    (hT : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → (Ψ v / τ).re ≤ -κ * v ^ 2 / ‖τ‖)
    (hAc : ∀ τ ∈ T, ContinuousOn (fun v : ℝ ↦ A v τ) (Icc (-δ) δ))
    (hAK : ∀ K, ∃ CK, ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ →
      ‖A v τ - ∑ k ∈ Finset.range K, 𝔞 k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K) (J : ℕ) :
    ∃ C, ∀ τ ∈ T, ‖τ‖ ≤ 1 → κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re ∧
      ‖(∫ v in -δ..δ, A v τ * cexp (Ψ v / τ)) -
        (2 * π * τ / β) ^ (1 / 2 : ℂ) * ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j‖
        ≤ C * (‖τ‖ ^ J * √‖τ‖) := by
  obtain ⟨CK', hCK'⟩ := hAK J
  obtain ⟨-, -, Ba', hBa'⟩ := finset_uniform (Finset.range J)
    (P := fun k _ B ↦ ∀ v ∈ Icc (-δ) δ, ‖𝔞 k v‖ ≤ B)
    (fun _ _ _ _ _ _ hM h v hv ↦ (h v hv).trans hM) (fun k _ ↦ by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h𝔞c k)
      exact ⟨1, one_pos, B, hB⟩)
  obtain ⟨ρT, hρT, MT', hMT'⟩ := finset_uniform (Finset.range J ×ˢ Finset.range (2 * J))
    (P := fun x ρ M ↦ ∀ z : ℂ, ‖z‖ ≤ ρ → ‖chi Ψ β z ^ x.2 * 𝔞 x.1 z / (x.2.factorial : ℂ) -
      ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 x.1 x.2 p * z ^ p‖ ≤ M * ‖z‖ ^ (6 * J))
    (fun _ _ _ _ _ hρ hM h z hz ↦ (h z (hz.trans hρ)).trans
      (mul_le_mul_of_nonneg_right hM (by positivity))) (fun x _ ↦ by
      obtain ⟨ρ, hρ, M, hM⟩ := V189.taylor_bound
        (f := fun z ↦ chi Ψ β z ^ x.2 * 𝔞 x.1 z)
        (((analyticAt_chi hΨ).pow x.2).mul (h𝔞 x.1)) (6 * J)
      refine ⟨ρ, hρ, max M 0, fun z hz ↦ ?_⟩
      have hl : (x.2.factorial : ℂ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
      have e : chi Ψ β z ^ x.2 * 𝔞 x.1 z / (x.2.factorial : ℂ) -
          ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 x.1 x.2 p * z ^ p =
          (chi Ψ β z ^ x.2 * 𝔞 x.1 z - ∑ p ∈ Finset.range (6 * J),
            iteratedDeriv p (fun z ↦ chi Ψ β z ^ x.2 * 𝔞 x.1 z) 0 / p.factorial * z ^ p) /
            (x.2.factorial : ℂ) := by
        rw [sub_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [qc, tcoef]; ring
      rw [e, norm_div, Complex.norm_natCast]
      have h1 : (1 : ℝ) ≤ x.2.factorial := by exact_mod_cast x.2.factorial_pos
      calc _ ≤ ‖chi Ψ β z ^ x.2 * 𝔞 x.1 z - ∑ p ∈ Finset.range (6 * J),
            iteratedDeriv p (fun z ↦ chi Ψ β z ^ x.2 * 𝔞 x.1 z) 0 / p.factorial * z ^ p‖ :=
            div_le_self (norm_nonneg _) h1
        _ ≤ M * ‖z‖ ^ (6 * J) := hM z hz
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨ρχ, hρχ, Mχ, hMχ, hχ⟩ := chi_taylor (β := β) hΨ hΨ0 hΨ1 hΨ2
  set CK := max CK' 0
  set Ba := max Ba' 0
  set MT := max MT' 0
  have hCK : 0 ≤ CK := le_max_right _ _
  have hBa : 0 ≤ Ba := le_max_right _ _
  have hMT : 0 ≤ MT := le_max_right _ _
  set ρ := min (min ρχ ρT) (min δ (min 1 (κ / (4 * Mχ + 1)))) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρχ' : ρ ≤ ρχ := (min_le_left _ _).trans (min_le_left _ _)
  have hρT' : ρ ≤ ρT := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρκ : Mχ * ρ ≤ κ / 4 := by
    have h : ρ ≤ κ / (4 * Mχ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Mχ * ρ ≤ Mχ * (κ / (4 * Mχ + 1)) := by gcongr
      _ ≤ κ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hχv : ∀ v : ℝ, |v| ≤ ρ → ‖chi Ψ β v‖ ≤ Mχ * |v| ^ 3 := fun v hv ↦ by
    have := hχ v (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv.trans hρχ')
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  set BA := J * Ba + CK
  set Q := ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J), ∑ p ∈ Finset.range (6 * J),
    ‖qc Ψ β 𝔞 k l p‖
  set C1 := (CK + J * Ba * Mχ ^ (2 * J) + J * (2 * J) * MT) + (BA + Q) / ρ ^ (2 * J)
  set N := 9 * J
  set C2 := C1 * (N.factorial * (8 / κ) ^ N * Real.exp (κ / 8))
  set Dsum := ∑ x ∈ lapBox J, ‖lapTerm Ψ β 𝔞 x‖
  refine ⟨C2 * √(8 * Real.pi / κ) + √(2 * π / ‖β‖) * Dsum, fun τ hτ ht1 ↦ ?_⟩
  have hτ0 := hT0 τ hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re := by
    refine re_b_ge' hτ0 hρ.ne' (Mχ := Mχ) ?_ (hT τ hτ ρ ((abs_of_pos hρ).le.trans hρδ))
      (by rw [abs_of_pos hρ]; exact hρκ)
    exact hχv ρ (abs_of_pos hρ).le
  refine ⟨hb, ?_⟩
  set t := ‖τ‖ with htdef
  set F : ℝ → ℂ := fun v ↦ A v τ * cexp (Ψ v / τ) with hF
  set Ft := (Icc (-δ) δ).indicator F with hFt
  set G : ℝ → ℂ := fun v ↦ cexp (-(β / (2 * τ)) * v ^ 2) * ∑ k ∈ Finset.range J,
    ∑ l ∈ Finset.range (2 * J), τ ^ k / τ ^ l *
      ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 k l p * (v : ℂ) ^ p with hG
  have hQ : 0 ≤ Q := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hpt : ∀ v : ℝ, ‖Ft v - G v‖ ≤ t ^ J * C2 * Real.exp (-(κ / (8 * t)) * v ^ 2) := by
    intro v
    set x := v ^ 2 / t with hx
    have hx0 : 0 ≤ x := by positivity
    have hX : 1 ≤ 1 + x := by linarith
    have hP : ‖Ft v - G v‖ ≤ t ^ J * C1 * (1 + x) ^ N * Real.exp (-(κ / 4) * x) := by
      rcases le_or_gt |v| ρ with hv | hv
      · have hvδ : v ∈ Icc (-δ) δ := abs_le.1 (hv.trans hρδ)
        rw [hFt, indicator_of_mem hvδ]
        have hnear := near_bound_J (Ψv := Ψ v) (χv := chi Ψ β v) (Av := A v τ)
          (av := fun k ↦ 𝔞 k v)
          (Tv := fun k l ↦ ∑ p ∈ Finset.range (6 * J), qc Ψ β 𝔞 k l p * (v : ℂ) ^ p)
          (J := J) (CK := CK) hτ0 ht1 hκ hBa hMT hMχ (by simp only [chi]; ring)
          ((hCK' τ hτ v (abs_le.2 hvδ)).trans
            (mul_le_mul_of_nonneg_right (le_max_left CK' 0) (by positivity)))
          (fun k hk ↦ (hBa' k (Finset.mem_range.2 hk) v hvδ).trans (le_max_left _ _))
          (hχv v hv) ((mul_le_mul_of_nonneg_left hv hMχ).trans hρκ)
          (fun k hk l hl ↦ by
            have := hMT' (k, l) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
              Finset.mem_range.2 hl⟩) v
              (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv.trans hρT')
            rw [Complex.norm_real, Real.norm_eq_abs] at this
            exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          (hT τ hτ v (abs_le.2 hvδ)) hb
        refine hnear.trans ?_
        have hx3 : x ^ (3 * J) ≤ (1 + x) ^ N :=
          (pow_le_pow_left₀ hx0 (by linarith) _).trans (pow_le_pow_right₀ hX (by omega))
        have hone : 1 ≤ (1 + x) ^ N := one_le_pow₀ hX
        have hin : (CK + J * Ba * Mχ ^ (2 * J) * x ^ (3 * J)) +
            J * (2 * J) * MT * x ^ (3 * J) ≤ C1 * (1 + x) ^ N := by
          have h1 : CK ≤ CK * (1 + x) ^ N := le_mul_of_one_le_right hCK hone
          have h2 : J * Ba * Mχ ^ (2 * J) * x ^ (3 * J) ≤ J * Ba * Mχ ^ (2 * J) * (1 + x) ^ N :=
            mul_le_mul_of_nonneg_left hx3 (by positivity)
          have h3 : J * (2 * J) * MT * x ^ (3 * J) ≤ J * (2 * J) * MT * (1 + x) ^ N :=
            mul_le_mul_of_nonneg_left hx3 (by positivity)
          have h4 : 0 ≤ (BA + Q) / ρ ^ (2 * J) * (1 + x) ^ N := by positivity
          simp only [C1]; nlinarith
        calc t ^ J * ((CK + J * Ba * Mχ ^ (2 * J) * x ^ (3 * J)) +
              J * (2 * J) * MT * x ^ (3 * J)) * Real.exp (-(κ / 4) * x)
            ≤ t ^ J * (C1 * (1 + x) ^ N) * Real.exp (-(κ / 4) * x) := by gcongr
          _ = _ := by ring
      · have hFv : ‖Ft v‖ ≤ BA * Real.exp (-κ * x) := by
          by_cases hvδ : v ∈ Icc (-δ) δ
          · rw [hFt, indicator_of_mem hvδ, hF, norm_mul]
            have hA : ‖A v τ‖ ≤ BA := by
              have hs : ‖∑ k ∈ Finset.range J, 𝔞 k v * τ ^ k‖ ≤ J * Ba := by
                refine (norm_sum_le _ _).trans ?_
                have : ∀ k ∈ Finset.range J, ‖𝔞 k v * τ ^ k‖ ≤ Ba := fun k hk ↦ by
                  rw [norm_mul, norm_pow]
                  calc ‖𝔞 k v‖ * t ^ k ≤ Ba * 1 := by
                        gcongr
                        · exact (hBa' k hk v hvδ).trans (le_max_left _ _)
                        · exact pow_le_one₀ ht.le ht1
                    _ = Ba := mul_one _
                refine (Finset.sum_le_sum this).trans_eq ?_
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hr := (hCK' τ hτ v (abs_le.2 hvδ)).trans
                (mul_le_mul_of_nonneg_right (le_max_left CK' 0) (by positivity))
              have htJ : t ^ J ≤ 1 := pow_le_one₀ ht.le ht1
              calc ‖A v τ‖ ≤ ‖∑ k ∈ Finset.range J, 𝔞 k v * τ ^ k‖ +
                    ‖A v τ - ∑ k ∈ Finset.range J, 𝔞 k v * τ ^ k‖ := norm_le_insert' _ _
                _ ≤ J * Ba + CK * 1 := add_le_add hs (hr.trans (by gcongr))
                _ = BA := by simp only [BA]; ring
            have hE : ‖cexp (Ψ v / τ)‖ ≤ Real.exp (-κ * x) := by
              rw [Complex.norm_exp]; apply Real.exp_le_exp.2
              rw [hx, mul_div_assoc']; exact hT τ hτ v (abs_le.2 hvδ)
            gcongr
          · rw [hFt, indicator_of_notMem hvδ, norm_zero]; positivity
        have hfar := far_bound_J (q := qc Ψ β 𝔞) (J := J) hτ0 ht1 hκ hρ hv.le
          (by positivity) (fun k l p hp ↦ qc_eq_zero hΨ hΨ0 hΨ1 hΨ2 (h𝔞 k) hp) hFv hb
        refine hfar.trans ?_
        have hle : (BA + Q) / ρ ^ (2 * J) ≤ C1 := by
          have : 0 ≤ CK + J * Ba * Mχ ^ (2 * J) + J * (2 * J) * MT := by positivity
          simp only [C1]; linarith
        gcongr
    refine hP.trans ?_
    have h := onepow_exp_le hκ hx0 N
    calc t ^ J * C1 * (1 + x) ^ N * Real.exp (-(κ / 4) * x)
        = t ^ J * C1 * ((1 + x) ^ N * Real.exp (-(κ / 4) * x)) := by ring
      _ ≤ t ^ J * C1 * (N.factorial * (8 / κ) ^ N * Real.exp (κ / 8) *
            Real.exp (-(κ / 8) * x)) := by gcongr
      _ = _ := by
          simp only [C2]
          rw [show -(κ / 8) * x = -(κ / (8 * t)) * v ^ 2 by rw [hx]; field_simp]
          ring
  have hβ : β ≠ 0 := by
    rintro rfl
    have : 0 < κ / (2 * t) := by positivity
    simp only [zero_div, Complex.zero_re] at hb; linarith
  have hbre : 0 < (β / (2 * τ)).re := lt_of_lt_of_le (by positivity) hb
  have hFi : IntegrableOn F (Icc (-δ) δ) :=
    ((hAc τ hτ).mul ((hΨc.div_const τ).cexp)).integrableOn_Icc
  have hFti : Integrable Ft := hFi.integrable_indicator measurableSet_Icc
  have hgi : Integrable (fun v : ℝ ↦ t ^ J * C2 * Real.exp (-(κ / (8 * t)) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hDi : Integrable (fun v ↦ Ft v - G v) :=
    hgi.mono' (hFti.aestronglyMeasurable.sub hGc.aestronglyMeasurable) (ae_of_all _ hpt)
  have hGi : Integrable G := (hFti.sub hDi).congr (ae_of_all _ fun v ↦ by simp)
  have hFint : ∫ v in -δ..δ, A v τ * cexp (Ψ v / τ) = ∫ v, Ft v := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
  set s := (2 * π * τ / β) ^ (1 / 2 : ℂ) with hs
  set W := ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range (2 * J),
    τ ^ k / τ ^ l * ∑ m ∈ Finset.range (3 * J), lapTerm Ψ β 𝔞 (k, l, m) * τ ^ m
  have hGint : ∫ v, G v = s * W := integral_gauss_part hτ0 hbre J
  have hcol : ‖W - ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j‖ ≤ Dsum * t ^ J :=
    collect (fun x hx ↦ by
      simp only [lapTerm]; rw [qc_eq_zero hΨ hΨ0 hΨ1 hΨ2 (h𝔞 x.1) hx]; simp) hτ0 ht1 J
  have hsn : ‖s‖ = √(2 * π / ‖β‖) * √t := by
    rw [hs, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    ring
  have hI1 : ‖∫ v, Ft v - G v‖ ≤ C2 * √(8 * Real.pi / κ) * (t ^ J * √t) := by
    refine (norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_gaussian]
    have : Real.pi / (κ / (8 * t)) = 8 * Real.pi / κ * t := by field_simp
    rw [this, Real.sqrt_mul (by positivity)]; ring
  have hsplit : (∫ v, Ft v) - s * ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j =
      (∫ v, Ft v - G v) + s * (W - ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j) := by
    rw [integral_sub hFti hGi, hGint]; ring
  rw [hFint, hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hsn]
  have hD : 0 ≤ Dsum := by positivity
  calc ‖∫ v, Ft v - G v‖ + √(2 * π / ‖β‖) * √t *
        ‖W - ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j‖
      ≤ C2 * √(8 * Real.pi / κ) * (t ^ J * √t) + √(2 * π / ‖β‖) * √t * (Dsum * t ^ J) := by
        gcongr
    _ = _ := by ring


/-- **Lemma P190** of v190 (Laplace's method with a complex parameter, to every order).

[formalises: v190 Lemma P190]

Scope: `Ψ` and `𝔞₀, 𝔞₁, … : ℂ → ℂ` analytic at `0` and continuous on `[−δ, δ]` (along the
reals), with `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β`; `T` a set of `τ ≠ 0` with
`Re(Ψ(v)/τ) ≤ −κv²/|τ|` for real `|v| ≤ δ`; `A(·, τ)` continuous on `[−δ, δ]` with
`|A(v, τ) − Σ_{k<K} 𝔞_k(v)τ^k| ≤ C_K|τ|^K` for every `K`. Then for every `J`, as `τ → 0` in
`T`, the root `(2πτ/β)^{1/2}` (principal branch) has positive real part and
`∫_{−δ}^{δ} A(v, τ)e^{Ψ(v)/τ} dv = (2πτ/β)^{1/2}·(Σ_{j<J} c_jτ^j + e)` with `|e| ≤ C|τ|^J`.
Here `c_j = lapCoef Ψ β 𝔞 j` is the sum of the text,
`Σ [v^p](χ^l𝔞_k/l!)·(p − 1)!!/β^{p/2}` over even `p = 2m` with `m + k − l = j`, written over
the finite range `k ≤ j`, `l ≤ 2j`, `m ≤ 3j` (the text's remark that the other terms vanish);
`χ(v) = Ψ(v) + βv²/2` and `[v^p]` is `iteratedDeriv p · 0 / p!`. The hypothesis `β ≠ 0` of
the text is not assumed: it follows from the others. The proof follows the text with the
truncations `K = J`, `L = 2J` and `P = 6J` in place of `L = 5J`, `P = 2J + 2L`: as in
Lemma P188 it compares the integrand pointwise on the whole line (extended by `0` outside
`[−δ, δ]`) with `e^{−βv²/(2τ)}` times the truncated expansion, instead of splitting at
`|v| = |τ|^{2/5}`, and it gets the stronger error `O(|τ|^{J+1/2})` before dividing by the
root. -/
theorem lemmaP190 {Ψ : ℂ → ℂ} {𝔞 : ℕ → ℂ → ℂ} {A : ℝ → ℂ → ℂ} {β : ℂ} {δ κ : ℝ}
    {T : Set ℂ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hΨc : ContinuousOn (fun v : ℝ ↦ Ψ v) (Icc (-δ) δ))
    (h𝔞c : ∀ k, ContinuousOn (fun v : ℝ ↦ 𝔞 k v) (Icc (-δ) δ))
    (hΨ : AnalyticAt ℂ Ψ 0) (h𝔞 : ∀ k, AnalyticAt ℂ (𝔞 k) 0)
    (hΨ0 : Ψ 0 = 0) (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β)
    (hT0 : ∀ τ ∈ T, τ ≠ 0)
    (hT : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → (Ψ v / τ).re ≤ -κ * v ^ 2 / ‖τ‖)
    (hAc : ∀ τ ∈ T, ContinuousOn (fun v : ℝ ↦ A v τ) (Icc (-δ) δ))
    (hAK : ∀ K, ∃ CK, ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ →
      ‖A v τ - ∑ k ∈ Finset.range K, 𝔞 k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K) (J : ℕ) :
    ∃ C, ∀ᶠ τ in 𝓝[T] 0, 0 < ((2 * π * τ / β) ^ (1 / 2 : ℂ)).re ∧
      ∃ e : ℂ, ‖e‖ ≤ C * ‖τ‖ ^ J ∧
        ∫ v in -δ..δ, A v τ * cexp (Ψ v / τ) = (2 * π * τ / β) ^ (1 / 2 : ℂ) *
          (∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j + e) := by
  obtain ⟨C, hC⟩ := laplace_bound_J hδ hκ hΨc h𝔞c hΨ h𝔞 hΨ0 hΨ1 hΨ2 hT0 hT hAc hAK J
  have hev : ∀ᶠ τ in 𝓝[T] (0 : ℂ), τ ∈ T ∧ ‖τ‖ ≤ 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      simpa using hτ))
  by_cases hβ : β = 0
  · -- then `T` has no point of norm `≤ 1`
    refine ⟨0, hev.mono fun τ ⟨hτ, ht1⟩ ↦ ?_⟩
    have hb := (hC τ hτ ht1).1
    have ht : 0 < ‖τ‖ := norm_pos_iff.2 (hT0 τ hτ)
    have : 0 < κ / (2 * ‖τ‖) := by positivity
    simp only [hβ, zero_div, Complex.zero_re] at hb; linarith
  refine ⟨C / √(2 * π / ‖β‖), hev.mono fun τ ⟨hτ, ht1⟩ ↦ ?_⟩
  obtain ⟨hb, hI⟩ := hC τ hτ ht1
  have hτ0 := hT0 τ hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  set s := (2 * π * τ / β) ^ (1 / 2 : ℂ) with hs
  set S := ∑ j ∈ Finset.range J, lapCoef Ψ β 𝔞 j * τ ^ j
  have hz : 0 < (2 * π * τ / β).re := by
    have h1 : 0 < (β / (2 * τ)).re := lt_of_lt_of_le (by positivity) hb
    have h2 : (2 * π * τ / β) = (π : ℂ) * (β / (2 * τ))⁻¹ := by field_simp
    rw [h2, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos Real.pi_pos (div_pos h1 (Complex.normSq_pos.2 (by
      intro h; simp [h] at h1)))
  have hsn : ‖s‖ = √(2 * π / ‖β‖) * √‖τ‖ := by
    rw [hs, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    ring
  have hs0 : 0 < ‖s‖ := by
    rw [hsn]; exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 ht)
  have hs0' : s ≠ 0 := norm_pos_iff.1 hs0
  refine ⟨V189.re_cpow_half_pos hz,
    ((∫ v in -δ..δ, A v τ * cexp (Ψ v / τ)) - s * S) / s, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hs0, hsn]
    refine hI.trans_eq ?_
    have : 0 < √(2 * π / ‖β‖) := Real.sqrt_pos.2 (by positivity)
    field_simp
  · field_simp; ring

end MockTheta.V190
