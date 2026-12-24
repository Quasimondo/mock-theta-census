module

public import MockTheta.N76BP300y
public import MockTheta.Z10Amp
public import MockTheta.Z10Main
import Mathlib.Tactic

/-!
# v231 Lemma P300: the terms of `F(z; q)` as an analytic function of the block number

For odd `m`, a primitive `m`-th root `ζ`, `t > 0`, `T = m²t`, `|z| = 1`, `z^m = e^{2πiα}`:
`f_r(x) = z^r e^{2πiαx}·(z8_f m ζ t r x)` is the function `f_r` of the text (`n76_f`).
(a) `f_r` is analytic on the strip `|Im x| < π/T` (`n76_P300a_analytic`), and
`f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n` for `n = jm + r` (`n76_P300a_nat`).
(b) For `0 ≤ y₁ < π`, uniformly for `Re x ≥ 0`, `|Im x| ≤ y₁/T`:
`f_r(x) = e^{V_α(X)/T}(𝔞_r(X) + ε_r)`, `|ε_r| ≤ Ct`, `|𝔞_r(X)| ≤ C`, with
`𝔞_r(X) = ζ^{r(r+1)/2}(zY)^rΠ_{ρ=1}^{r}(1 + ζ^ρY)𝔤(Y)`, `Y = e^{−X/m}` (`n76_P300b`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 QSeries.Analytic

/-- If `e^w = −1` then `|Im w| ≥ π`. -/
lemma n76_pi_le_of_exp_eq_neg_one {w : ℂ} (hw : cexp w = -1) : π ≤ |w.im| := by
  have h1 : cexp (w - π * I) = 1 := by
    rw [Complex.exp_sub, hw, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have him := congrArg Complex.im hn
  simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
    intCast_re, intCast_im, zero_mul, re_ofNat, im_ofNat, sub_zero] at him
  have hπ := Real.pi_pos
  have e : w.im = π * (2 * n + 1) := by
    have : (2 * π * I : ℂ).im = 2 * π := by simp
    simp at him
    linarith
  rw [e, abs_mul, abs_of_pos hπ]
  have : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  nlinarith

/-- `Re(1 + pe^{−X/m}) > 0` for `p^m = 1`, `m` odd, `Re X ≥ 0`, `|Im X| < π`. -/
lemma n76_re_one_add_pos {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {X : ℂ}
    (hX : 0 ≤ X.re) (hXi : |X.im| < π) (k : ℕ) : 0 < (1 + ζ ^ k * cexp (-X / m)).re := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  set u := ζ ^ k * cexp (-X / m) with hud
  have hu : ‖u‖ ≤ 1 := by
    rw [hud, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp, Real.exp_le_one_iff]
    have : (-X / (m : ℂ)).re = -(X.re / m) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [neg_div]
    rw [this, neg_nonpos]; positivity
  simp only [add_re, one_re]
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have h1 := Complex.abs_re_le_norm u
  have hre : u.re = -1 := by rw [abs_le] at h1; linarith [h1.1]
  have him : u.im = 0 := by
    have := Complex.sq_norm u
    rw [Complex.normSq_apply] at this
    nlinarith [sq_nonneg u.im, norm_nonneg u]
  have hu1 : u = -1 := Complex.ext (by simp [hre]) (by simp [him])
  have hpow : u ^ m = cexp (-X) := by
    rw [hud, mul_pow, ← pow_mul, mul_comm k m, pow_mul, hζ, one_pow, one_mul,
      ← Complex.exp_nat_mul]
    congr 1; field_simp
  rw [hu1, hodd.neg_one_pow] at hpow
  have := n76_pi_le_of_exp_eq_neg_one hpow.symm
  rw [neg_im, abs_neg] at this
  linarith

/-- The amplitude `𝔞_r(X)` of z8 in the text's form, for `Re X ≥ 0`, `|Im X| < π`. -/
theorem n76_a_eq0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {X : ℂ}
    (hX : 0 ≤ X.re) (hXi : |X.im| < π) {r : ℕ} (hr : r < m) :
    z8_a m ζ r X = zf_g m ζ (cexp (-X / m)) * ((cexp (-X / m)) ^ r * ζ ^ (r * (r + 1) / 2) *
      ∏ ρ ∈ range r, (1 + ζ ^ (ρ + 1) * cexp (-X / m))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  set y := cexp (-X / m) with hyd
  have hlogy : Complex.log y = -X / m := by
    have him : (-X / (m : ℂ)).im = -(X.im / m) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_im]; simp [neg_div]
    have h1 : |X.im / m| < π := by
      rw [abs_div, abs_of_pos hm']
      rw [div_lt_iff₀ hm']
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [abs_nonneg X.im, Real.pi_pos]
    rw [hyd]
    refine Complex.log_exp ?_ ?_ <;> rw [him] <;> linarith [abs_lt.1 h1]
  have hyc : y ≠ 0 := Complex.exp_ne_zero _
  -- real parts
  have hre1 : ∀ k : ℕ, 0 < (1 + ζ ^ k * y).re := fun k ↦
    n76_re_one_add_pos hodd hζ.pow_eq_one hX hXi k
  have hre2 : ∀ k : ℕ, 0 < (1 + ζ ^ k).re := fun k ↦ by
    have hne := zf_one_add_root_ne hζ hodd k
    have h := Complex.abs_re_le_norm (ζ ^ k)
    rw [norm_pow, hζ1, one_pow, abs_le] at h
    simp only [add_re, one_re]
    rcases h.1.lt_or_eq with h1 | h1
    · linarith
    · exfalso; apply hne
      have him : (ζ ^ k).im = 0 := by
        have := Complex.sq_norm (ζ ^ k)
        rw [norm_pow, hζ1, one_pow, Complex.normSq_apply, ← h1] at this
        nlinarith [sq_nonneg (ζ ^ k).im]
      apply Complex.ext <;> simp [← h1, him]
  -- the exponent
  set c : ℕ → ℝ := fun ρ ↦ ((ρ + 1 : ℕ) : ℝ) / m - 1 / 2 with hc
  have hB : z8_B m ζ r X = (((1 / 2 : ℝ) : ℂ) * Complex.log y + r * Complex.log y) +
      ∑ ρ ∈ range m, Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) * (c ρ : ℂ) +
      ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) := by
    have hlx : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) X = Complex.log (1 + ζ ^ (ρ + 1) * y) := fun ρ ↦ by
      rw [z8_l]
    have hl0 : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) 0 = Complex.log (1 + ζ ^ (ρ + 1)) := fun ρ ↦ by
      simp [z8_l]
    have hsplit : ∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) *
        z8_l m ζ (ρ + 1) X = ∑ ρ ∈ range m, (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * y) +
        ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) := by
      have hmr : m = r + (m - r) := by omega
      have e1 : ∀ ρ, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) =
          (c ρ : ℂ) + (if ρ < r then 1 else 0) := fun ρ ↦ by
        simp only [hc, z8_th, z8_eps]
        split_ifs with h1 h2 h2 <;> first | omega | (push_cast; field_simp; ring)
      simp_rw [hlx, e1, add_mul, sum_add_distrib]
      congr 1
      have hs : ∀ g : ℕ → ℂ, ∑ ρ ∈ range m, g ρ =
          ∑ ρ ∈ range r, g ρ + ∑ i ∈ range (m - r), g (r + i) := fun g ↦ by
        rw [← sum_range_add, ← hmr]
      rw [hs]
      have h1 : ∑ ρ ∈ range r, ((if ρ < r then 1 else 0 : ℂ)) *
          Complex.log (1 + ζ ^ (ρ + 1) * y) = ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) :=
        sum_congr rfl fun ρ hρ ↦ by simp [mem_range.1 hρ]
      have h2 : ∑ i ∈ range (m - r), ((if r + i < r then 1 else 0 : ℂ)) *
          Complex.log (1 + ζ ^ (r + i + 1) * y) = 0 := sum_eq_zero fun i _ ↦ by simp
      rw [h1, h2, add_zero]
    rw [z8_B, hsplit]
    simp_rw [hl0]
    have hq : ∀ ρ ∈ range m, Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) * (c ρ : ℂ) =
        (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * y) -
          (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1)) := fun ρ _ ↦ by
      rw [z8_log_div (hre1 _) (hre2 _)]; ring
    rw [sum_congr rfl hq, sum_sub_distrib, hlogy]
    have key : ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * X =
        ((1 / 2 : ℝ) : ℂ) * (-X / m) + (r : ℂ) * (-X / m) := by
      push_cast; field_simp; ring
    rw [key]; ring
  rw [z8_a, hB, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sum,
    Complex.exp_sum, zf_g]
  have e1 : cexp (((1 / 2 : ℝ) : ℂ) * Complex.log y) = y ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [cpow_def_of_ne_zero hyc, mul_comm]
  have e2 : cexp ((r : ℂ) * Complex.log y) = y ^ r := by
    rw [Complex.exp_nat_mul, Complex.exp_log hyc]
  have e3 : ∀ ρ ∈ range m, cexp (Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) *
      (c ρ : ℂ)) = ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) ^ (((((ρ + 1 : ℕ) : ℝ) / m -
        1 / 2 : ℝ)) : ℂ) := fun ρ _ ↦ by
    have hne : (1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1)) ≠ 0 :=
      div_ne_zero (fun h ↦ by have := hre1 (ρ + 1); rw [h] at this; simp at this)
        (fun h ↦ by have := hre2 (ρ + 1); rw [h] at this; simp at this)
    rw [cpow_def_of_ne_zero hne]
  have e4 : ∀ ρ ∈ range r, cexp (Complex.log (1 + ζ ^ (ρ + 1) * y)) = 1 + ζ ^ (ρ + 1) * y :=
    fun ρ _ ↦ Complex.exp_log (fun h ↦ by have := hre1 (ρ + 1); rw [h] at this; simp at this)
  rw [e1, e2, prod_congr rfl e3, prod_congr rfl e4]
  ring


/-- `f_r(x) = z^r e^{2πiαx}·f_r^{(z=1)}(x)`, the function `f_r` of Lemma P300 of v231. -/
def n76_f (m : ℕ) (ζ : ℂ) (t : ℝ) (z : ℂ) (α : ℝ) (r : ℕ) (x : ℂ) : ℂ :=
  z ^ r * cexp (2 * π * I * α * x) * z8_f m ζ t r x

/-- `𝔞_r(X) = ζ^{r(r+1)/2}(zY)^rΠ_{ρ=1}^{r}(1 + ζ^ρY)𝔤(Y)`, `Y = e^{−X/m}`. -/
def n76_a (m : ℕ) (ζ z : ℂ) (r : ℕ) (X : ℂ) : ℂ :=
  ζ ^ (r * (r + 1) / 2) * (z * cexp (-X / m)) ^ r *
    (∏ ρ ∈ range r, (1 + ζ ^ (ρ + 1) * cexp (-X / m))) * zf_g m ζ (cexp (-X / m))

/-- The strip `|Im x| < π/T`, `T = m²t`. -/
def n76_strip (m : ℕ) (t : ℝ) : Set ℂ := {x | |(m : ℝ) ^ 2 * t * x.im| < π}

lemma n76_isOpen_strip (m : ℕ) (t : ℝ) : IsOpen (n76_strip m t) :=
  isOpen_lt (by fun_prop) continuous_const

lemma n76_z_a_eq {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) {X : ℂ}
    (hX : 0 ≤ X.re) (hXi : |X.im| < π) {r : ℕ} (hr : r < m) :
    z ^ r * z8_a m ζ r X = n76_a m ζ z r X := by
  rw [n76_a_eq0 hodd hζ hX hXi hr, n76_a, mul_pow]; ring

/-- `u_ρ(x)Q^i ≠ 1` on the strip `|Im x| < π/T` (`m` odd, `ζ^m = 1`). -/
lemma n76_u_ne_one {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (r ρ : ℕ) {x : ℂ}
    (hx : x ∈ n76_strip m t) (i : ℕ) : z8_u m ζ t r ρ x * z8_Q m t ^ i ≠ 1 := by
  intro h
  set w : ℂ := -((z8_th m r ρ : ℂ) * t) + -((m : ℂ) * t * x) + i * -((m : ℂ) * t) with hw
  have e : z8_u m ζ t r ρ x * z8_Q m t ^ i = -ζ ^ ρ * cexp w := by
    rw [z8_u, z8_Q, ← Complex.exp_nat_mul, hw, Complex.exp_add, Complex.exp_add]; ring
  rw [e] at h
  have h2 := congrArg (· ^ m) h
  simp only [one_pow] at h2
  rw [mul_pow, neg_pow, hodd.neg_one_pow, ← pow_mul, mul_comm ρ m, pow_mul, hζ, one_pow,
    ← Complex.exp_nat_mul] at h2
  have h3 : cexp ((m : ℂ) * w) = -1 := by linear_combination -h2
  have h4 := n76_pi_le_of_exp_eq_neg_one h3
  have him : ((m : ℂ) * w).im = -((m : ℝ) ^ 2 * t * x.im) := by
    simp [hw]; ring
  rw [him, abs_neg] at h4
  exact absurd hx (not_lt.2 h4)

/-- **Lemma P300 (a)**, analyticity: `f_r` is analytic on the strip `|Im x| < π/T`. -/
theorem n76_P300a_analytic {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    (z : ℂ) (α : ℝ) (r : ℕ) : AnalyticOnNhd ℂ (n76_f m ζ t z α r) (n76_strip m t) := by
  have hm := hodd.pos
  refine DifferentiableOn.analyticOnNhd (fun x hx ↦ ?_) (n76_isOpen_strip m t)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold n76_f z8_f
  refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.mul (by fun_prop) ?_)
  refine DifferentiableAt.fun_finsetProd fun ρ _ ↦ ?_
  refine (differentiableAt_const _).div ?_
    (qPochhammerInf_ne_zero _ (z8_norm_Q hm ht) (n76_u_ne_one hodd hζ r (ρ + 1) hx))
  have hd := (differentiable_qPochhammerInf (z8_norm_Q hm ht)).differentiableAt
    (x := z8_u m ζ t r (ρ + 1) x)
  exact hd.comp x (by unfold z8_u; fun_prop)

/-- **Lemma P300 (a)**, values: `f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n` for `n = jm + r`. -/
theorem n76_P300a_nat {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    {z : ℂ} {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α)) {r : ℕ} (hr : r < m) (j : ℕ) :
    n76_f m ζ t z α r j = z ^ (j * m + r) * (ζ * cexp (-(t : ℂ))) ^
      ((j * m + r) * (j * m + r + 1) / 2) * pochN (ζ * cexp (-(t : ℂ))) (j * m + r) := by
  rw [n76_f, z8_f_nat hodd hζ ht hr j]
  have hzj : z ^ (j * m + r) = cexp (2 * π * I * α * j) * z ^ r := by
    rw [pow_add, mul_comm j m, pow_mul, hzm, ← Complex.exp_nat_mul]; congr 2; ring
  rw [hzj]; ring

/-- **Lemma P300 (b)**: for `0 ≤ y₁ < π` there are `t₀ > 0`, `C` such that for `0 < t ≤ t₀`,
`r < m`, `Re x ≥ 0`, `|Im x| ≤ y₁/T`, `X = Tx`:
`f_r(x) = e^{V_α(X)/T}(𝔞_r(X) + ε)` with `|ε| ≤ Ct`, and `|𝔞_r(X)| ≤ C`. -/
theorem n76_P300b {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∀ r, r < m →
      ∀ x : ℂ, 0 ≤ x.re → |(m : ℝ) ^ 2 * t * x.im| ≤ y₁ →
      (∃ ε : ℂ, ‖ε‖ ≤ C * t ∧ n76_f m ζ t z α r x =
        cexp (z10_V α ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          (n76_a m ζ z r ((m : ℂ) ^ 2 * t * x) + ε)) ∧
      ‖n76_a m ζ z r ((m : ℂ) ^ 2 * t * x)‖ ≤ C := by
  have hm := hodd.pos
  obtain ⟨C₁, hC₁⟩ := n76_P300b_y hodd hζ hy₀ hy₁
  obtain ⟨Ca, hCa⟩ := n76_a_bound_y hodd hζ hy₀ hy₁
  refine ⟨1 / (|C₁| + 1), 2 * |Ca| * (|C₁| + 1) + |Ca|, by positivity,
    fun t ht htt z hz α r hr x hx hxi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTc : (m : ℂ) ^ 2 * t = (T : ℂ) := by rw [hTd]; push_cast; ring
  set X := (m : ℂ) ^ 2 * t * x with hXd
  have hXre : 0 ≤ X.re := by rw [hXd, hTc, re_ofReal_mul]; positivity
  have hXim : |X.im| ≤ y₁ := by rw [hXd, hTc, im_ofReal_mul]; exact hxi
  have hXπ : |X.im| < π := lt_of_le_of_lt hXim hy₁
  obtain ⟨E, hE, hf⟩ := hC₁ t ht r hr x hXre hXim
  have ha := hCa r hr X hXre hXim
  have hzr : ‖z ^ r‖ = 1 := by rw [norm_pow, hz, one_pow]
  have haeq := n76_z_a_eq hodd hζ z hXre hXπ hr
  have hna : ‖n76_a m ζ z r X‖ ≤ |Ca| := by
    rw [← haeq, norm_mul, hzr, one_mul]; exact ha.trans (le_abs_self _)
  have hE1 : ‖E‖ ≤ 1 := by
    refine hE.trans ?_
    rw [le_div_iff₀ (by positivity)] at htt
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  refine ⟨⟨n76_a m ζ z r X * (cexp E - 1), ?_, ?_⟩, hna.trans (by
    have := abs_nonneg Ca; have := abs_nonneg C₁; nlinarith)⟩
  · rw [norm_mul]
    have h1 := Complex.norm_exp_sub_one_le hE1
    calc ‖n76_a m ζ z r X‖ * ‖cexp E - 1‖ ≤ |Ca| * (2 * (C₁ * t)) := by
          gcongr; exact h1.trans (by linarith)
      _ ≤ (2 * |Ca| * (|C₁| + 1) + |Ca|) * t := by
          have := abs_nonneg Ca
          have h5 : C₁ ≤ |C₁| + 1 := by linarith [le_abs_self C₁]
          have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (abs_nonneg Ca) ht.le)
          nlinarith [mul_nonneg (abs_nonneg Ca) ht.le]
  · rw [n76_f, hf, z10_V]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : cexp ((2 * π * I * α * X + z8_U X) / ((m : ℂ) ^ 2 * t)) =
        cexp (2 * π * I * α * x) * cexp (z8_U X / ((m : ℂ) ^ 2 * t)) := by
      rw [← Complex.exp_add]; congr 1; rw [hXd]; field_simp; try ring
    rw [e1, ← haeq]; ring

/-- **Lemma P300** of v231: (a) `f_r` is analytic on the strip `|Im x| < π/T` and
`f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n` for `n = jm + r`; (b) for `0 ≤ y₁ < π`:
`f_r(x) = e^{V_α(X)/T}(𝔞_r(X) + ε_r)`, `|ε_r| ≤ Ct`, `|𝔞_r(X)| ≤ C` for `0 < t ≤ t₀`,
`Re x ≥ 0`, `|Im x| ≤ y₁/T`, `X = Tx`.

Scope: `m` odd, `ζ` any primitive `m`-th root of unity (the text's `e^{2πih/m}`), `|z| = 1` with
`z^m = e^{2πiα}` (in (a)) and any real `α` (in (b)); `f_r` is `n76_f`, `𝔞_r` is `n76_a`
(`Y^{1/2}` is the principal power, `= e^{−X/(2m)}` on the strip), `V_α` is `z10_V`; (b) also
for `y₁ = 0`. Lemma P185 of v189 enters through `MockTheta/Z8P300b.lean` (`lemmaP185`).
[formalises: v231 Lemma P300] -/
theorem n76_P300 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (∀ t : ℝ, 0 < t → ∀ z : ℂ, ∀ α : ℝ, z ^ m = cexp (2 * π * I * α) → ∀ r, r < m →
      AnalyticOnNhd ℂ (n76_f m ζ t z α r) (n76_strip m t) ∧
      ∀ j : ℕ, n76_f m ζ t z α r j = z ^ (j * m + r) * (ζ * cexp (-(t : ℂ))) ^
        ((j * m + r) * (j * m + r + 1) / 2) * pochN (ζ * cexp (-(t : ℂ))) (j * m + r)) ∧
    (∀ y₁ : ℝ, 0 ≤ y₁ → y₁ < π →
      ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∀ r, r < m →
        ∀ x : ℂ, 0 ≤ x.re → |(m : ℝ) ^ 2 * t * x.im| ≤ y₁ →
        (∃ ε : ℂ, ‖ε‖ ≤ C * t ∧ n76_f m ζ t z α r x =
          cexp (z10_V α ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
            (n76_a m ζ z r ((m : ℂ) ^ 2 * t * x) + ε)) ∧
        ‖n76_a m ζ z r ((m : ℂ) ^ 2 * t * x)‖ ≤ C) :=
  ⟨fun _ ht z α hzm r hr ↦ ⟨n76_P300a_analytic hodd hζ.pow_eq_one ht z α r,
    n76_P300a_nat hodd hζ.pow_eq_one ht hzm hr⟩, fun _ hy₀ hy₁ ↦ n76_P300b hodd hζ hy₀ hy₁⟩

end MockTheta.N76
