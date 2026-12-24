module

public import QSeries.Modular.RogersRamanujanMod5
public import QSeries.Modular.RogersRamanujanCusp
public import QSeries.Modular.QSeriesBounds
public import QSeries.Arithmetic.GoldenInt
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Tactic

/-!
# The weight-2 Eisenstein series of level 5 with character `χ₅` from the Rogers–Ramanujan ratio

With the Rogers–Ramanujan functions `g = q^{−1/60}G`, `h = q^{11/60}H` and the ratio
`R = h/g = ϑ_{10,3}/ϑ_{10,1}` (`rrRatio`, `q^{1/5}` times the Rogers–Ramanujan continued
fraction), let `E = (5/2πi)·R′/R` (`rrEis`). We prove:

* `rrEis_hasSum`: `E(τ) = 1 − 5·Σ_{N≥1} σ₁^{χ₅}(N) q^N` with `σ₁^{χ₅}(N) = Σ_{d∣N} (d/5)·d`
  (`rrEisCoeff`): by Jacobi's triple product,
  `R = q^{1/5}·(q; q⁵)_∞(q⁴; q⁵)_∞/((q²; q⁵)_∞(q³; q⁵)_∞)` (`thetaSgn_ten_one_eq`,
  `thetaSgn_ten_three_eq`), the logarithmic derivative of each product is a Lambert series
  (`logDeriv_rrP`, from Mathlib's `logDeriv_tprod_eq_tsum`), and the four Lambert series sum to
  the divisor sums (`hasSum_lambert_five`);
* `rrEis_moebius`: for `(a b; c d) ∈ SL₂(ℤ)` with `5 ∣ c`,
  `E(γτ) = (d/5)·(cτ + d)²·E(τ)`: the matrix `ϱ(γ)` of the Rogers–Ramanujan representation is
  diagonal for `d ≡ ±1` and antidiagonal for `d ≡ ±2 (mod 5)` (`rrRho_entries`), so
  `R(γτ) = κR(τ)`, resp. `R(γτ) = κ/R(τ)`, and the logarithmic derivative gives the sign.

* `polyBdC_rrEisCoeff`: `‖E_N‖ ≤ 6(N + 1)²`; `PolyBdC.add`, `PolyBdC.const_mul`.

So `E` is the Eisenstein series `1 − 5Σ (Σ_{d∣n} (d/5)d) qⁿ = η(τ)⁵/η(5τ)` of
`M₂(Γ₀(5), χ₅)`; only the law and the expansion are proved here, not the eta quotient.
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology QSeries.Analytic
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace QSeries.Modular

/-! ## The products `(q^r; q⁵)_∞` -/

/-- `(q^r; q⁵)_∞ = ∏_{n≥0} (1 − q^{5n+r})`, `q = e(w)`. -/
def rrP (r : ℕ) (w : ℂ) : ℂ := ∏' n : ℕ, (1 - qOf w ^ (5 * n + r))

lemma mapsTo_qOf_ball : Set.MapsTo qOf {w : ℂ | 0 < w.im} (Metric.ball (0 : ℂ) 1) :=
  fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using norm_qOf_lt_one hw

/-- `q ↦ ∏ (1 − q^{5n+r})` converges locally uniformly on the unit disc. -/
lemma multipliableLocallyUniformlyOn_one_sub_pow_five (r : ℕ) :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (q : ℂ) ↦ 1 - q ^ (5 * n + r))
      (Metric.ball (0 : ℂ) 1) := by
  use fun q ↦ ∏' n : ℕ, (1 - q ^ (5 * n + r))
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with hN | hN
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
  · obtain ⟨q₀, hq₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
    have hq₀1 : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK hq₀
    refine (summable_geometric_of_lt_one (norm_nonneg q₀) hq₀1).hasProdUniformlyOn_nat_one_add
      hcK (.of_forall fun n x hx ↦ ?_) (fun _ ↦ by fun_prop)
    have hx1 : ‖x‖ ≤ 1 := by
      have := hK hx
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    rw [norm_neg, norm_pow]
    calc ‖x‖ ^ (5 * n + r) ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx1 (by omega)
      _ ≤ ‖q₀‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) (HB x hx) n

lemma multipliableLocallyUniformlyOn_rrP (r : ℕ) :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) ↦ 1 - qOf w ^ (5 * n + r))
      {w : ℂ | 0 < w.im} :=
  (multipliableLocallyUniformlyOn_one_sub_pow_five r).comp qOf mapsTo_qOf_ball
    (by unfold qOf; fun_prop)

lemma differentiableAt_rrP (r : ℕ) {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ (rrP r) w := by
  have h := (multipliableLocallyUniformlyOn_rrP r).hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ ↦ by unfold qOf; fun_prop))
    isOpen_im_pos
  exact h.differentiableAt (isOpen_im_pos.mem_nhds hw)

lemma norm_qOf_pow_lt_one {w : ℂ} (hw : 0 < w.im) {k : ℕ} (hk : 0 < k) : ‖qOf w ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_qOf_lt_one hw) hk.ne'

lemma one_sub_qOf_pow_ne_zero {w : ℂ} (hw : 0 < w.im) {k : ℕ} (hk : 0 < k) :
    1 - qOf w ^ k ≠ 0 := by
  intro h
  have := norm_qOf_pow_lt_one hw hk
  rw [← sub_eq_zero.1 h, norm_one] at this
  exact lt_irrefl _ this

lemma rrP_ne_zero {r : ℕ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.im) : rrP r w ≠ 0 := by
  rw [rrP]
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n ↦ -qOf w ^ (5 * n + r)) ?_ ?_
  · intro n
    rw [← sub_eq_add_neg]
    exact one_sub_qOf_pow_ne_zero hw (by omega)
  · refine (summable_geometric_of_lt_one (norm_nonneg _) (norm_qOf_lt_one hw)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_neg, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (norm_qOf_lt_one hw).le (by omega)

lemma hasDerivAt_one_sub_qOf_pow (k : ℕ) (w : ℂ) :
    HasDerivAt (fun x ↦ 1 - qOf x ^ k) (-(2 * π * I * k * qOf w ^ k)) w := by
  have h : HasDerivAt (fun x : ℂ ↦ cexp (2 * π * I * (k * x)))
      (cexp (2 * π * I * (k * w)) * (2 * π * I * k)) w := by
    have := ((hasDerivAt_id w).const_mul (2 * π * I * k)).cexp
    simpa [mul_assoc] using this
  have e : ∀ x : ℂ, qOf x ^ k = cexp (2 * π * I * (k * x)) := fun x ↦ by rw [qOf_pow, qOf]
  simp_rw [e]
  convert h.const_sub 1 using 1
  ring

lemma logDeriv_one_sub_qOf_pow (k : ℕ) (w : ℂ) :
    logDeriv (fun x ↦ 1 - qOf x ^ k) w =
      -(2 * π * I) * ((k : ℂ) * qOf w ^ k / (1 - qOf w ^ k)) := by
  rw [logDeriv_apply, (hasDerivAt_one_sub_qOf_pow k w).deriv]
  ring

/-- **The logarithmic derivative of `(q^r; q⁵)_∞`**:
`(log (q^r; q⁵)_∞)′ = −2πi·Σ_n (5n + r) q^{5n+r}/(1 − q^{5n+r})`. -/
theorem logDeriv_rrP {r : ℕ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.im) :
    logDeriv (rrP r) w = -(2 * π * I) * ∑' n : ℕ,
      ((5 * n + r : ℕ) : ℂ) * qOf w ^ (5 * n + r) / (1 - qOf w ^ (5 * n + r)) := by
  have hq := norm_qOf_lt_one hw
  have hs : Summable fun n : ℕ ↦
      ((5 * n + r : ℕ) : ℂ) * qOf w ^ (5 * n + r) / (1 - qOf w ^ (5 * n + r)) := by
    have h := (summable_norm_pow_mul_geometric_div_one_sub 1 hq).comp_injective
      (i := fun n : ℕ ↦ 5 * n + r) (fun a b h ↦ by simp only at h; omega)
    simpa [Function.comp_def, pow_one] using h
  have h := logDeriv_tprod_eq_tsum isOpen_im_pos hw
    (f := fun (n : ℕ) (x : ℂ) ↦ 1 - qOf x ^ (5 * n + r))
    (fun n ↦ one_sub_qOf_pow_ne_zero hw (by omega))
    (fun n ↦ by unfold qOf; fun_prop)
    (by
      simp_rw [logDeriv_one_sub_qOf_pow]
      exact hs.mul_left _)
    (multipliableLocallyUniformlyOn_rrP r) (rrP_ne_zero hr hw)
  change logDeriv (fun x ↦ ∏' n : ℕ, (1 - qOf x ^ (5 * n + r))) w = _
  rw [h]
  simp_rw [logDeriv_one_sub_qOf_pow]
  rw [tsum_mul_left]

/-! ## The theta functions `ϑ_{10,1}`, `ϑ_{10,3}` as products -/

lemma qOf_mul_nat (n : ℕ) (w : ℂ) : qOf ((n : ℂ) * w) = qOf w ^ n := (qOf_pow w n).symm

lemma qPoch_five_eq {w : ℂ} (hw : 0 < w.im) (r : ℕ) :
    qPochhammerInf (qOf w ^ r) (qOf w ^ 5) = rrP r w := by
  rw [qPochhammerInf_eq_tprod _ (norm_qOf_pow_lt_one hw (by norm_num)), rrP]
  refine tprod_congr fun n ↦ ?_
  rw [← pow_mul, ← pow_add, add_comm (r) (5 * n)]

/-- **`ϑ_{10,1}` as a product**: `ϑ_{10,1}(w) = C·e^{πiw/20}·(q⁵; q⁵)_∞(q³; q⁵)_∞(q²; q⁵)_∞`. -/
theorem thetaSgn_ten_one_eq {w : ℂ} (hw : 0 < w.im) :
    thetaSgn 10 1 w = (-I * cexp (π * I / 2)) * cexp (π * I * w / 20) *
      (rrP 5 w * rrP 3 w * rrP 2 w) := by
  have hσ : 0 < (5 * w).im := by simp; linarith
  have h := jtp_eq_thetaChar (3 / 5 : ℂ) 0 hσ
  set E : ℂ := -(π * I * (5 * w) / 4 + π * I * ((3 / 5 - 1) * (5 * w) + 0 + 1 / 2)) -
    π * I * ((3 / 5 - 1) * 0 + (3 / 5 - 1) ^ 2 * (5 * w)) with hE
  have hθ : thetaChar (3 / 5 - 1) 0 (5 * w) = cexp (-E) * jtp (qOf (3 / 5 * (5 * w) + 0))
      (qOf (5 * w)) := by
    rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [thetaSgn_ten_eq_thetaChar, show ((1 : ℤ) : ℂ) / 10 - 1 / 2 = 3 / 5 - 1 by norm_num, hθ]
  have e1 : qOf (3 / 5 * (5 * w) + 0) = qOf w ^ 3 := by
    rw [← qOf_mul_nat]; congr 1; push_cast; ring
  have e2 : qOf (5 * w) = qOf w ^ 5 := by rw [← qOf_mul_nat]; norm_num
  have e3 : qOf w ^ 5 / qOf w ^ 3 = qOf w ^ 2 := by
    have := qOf_ne_zero w
    field_simp
  rw [e1, e2, jtp, e3, qPoch_five_eq hw, qPoch_five_eq hw, qPoch_five_eq hw]
  have hx : cexp (-E) = cexp (π * I / 2) * cexp (π * I * w / 20) := by
    rw [← Complex.exp_add]; congr 1; rw [hE]; ring
  rw [hx]
  ring

/-- **`ϑ_{10,3}` as a product**: `ϑ_{10,3}(w) = C·e^{9πiw/20}·(q⁵; q⁵)_∞(q⁴; q⁵)_∞(q; q⁵)_∞`. -/
theorem thetaSgn_ten_three_eq {w : ℂ} (hw : 0 < w.im) :
    thetaSgn 10 3 w = (-I * cexp (π * I / 2)) * cexp (9 * π * I * w / 20) *
      (rrP 5 w * rrP 4 w * rrP 1 w) := by
  have hσ : 0 < (5 * w).im := by simp; linarith
  have h := jtp_eq_thetaChar (4 / 5 : ℂ) 0 hσ
  set E : ℂ := -(π * I * (5 * w) / 4 + π * I * ((4 / 5 - 1) * (5 * w) + 0 + 1 / 2)) -
    π * I * ((4 / 5 - 1) * 0 + (4 / 5 - 1) ^ 2 * (5 * w)) with hE
  have hθ : thetaChar (4 / 5 - 1) 0 (5 * w) = cexp (-E) * jtp (qOf (4 / 5 * (5 * w) + 0))
      (qOf (5 * w)) := by
    rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [thetaSgn_ten_eq_thetaChar, show ((3 : ℤ) : ℂ) / 10 - 1 / 2 = 4 / 5 - 1 by norm_num, hθ]
  have e1 : qOf (4 / 5 * (5 * w) + 0) = qOf w ^ 4 := by
    rw [← qOf_mul_nat]; congr 1; push_cast; ring
  have e2 : qOf (5 * w) = qOf w ^ 5 := by rw [← qOf_mul_nat]; norm_num
  have e3 : qOf w ^ 5 / qOf w ^ 4 = qOf w ^ 1 := by
    have := qOf_ne_zero w
    field_simp
  rw [e1, e2, jtp, e3, qPoch_five_eq hw, qPoch_five_eq hw, qPoch_five_eq hw]
  have hx : cexp (-E) = cexp (π * I / 2) * cexp (9 * π * I * w / 20) := by
    rw [← Complex.exp_add]; congr 1; rw [hE]; ring
  rw [hx]
  ring

/-! ## The ratio `R = ϑ_{10,3}/ϑ_{10,1}` and its logarithmic derivative -/

/-- `R = ϑ_{10,3}/ϑ_{10,1}`; on `ℍ` it is `h/g` (`rrRatio_eq`). -/
def rrRatio (w : ℂ) : ℂ := thetaSgn 10 3 w / thetaSgn 10 1 w

/-- **The Eisenstein series** `E = (5/2πi)·R′/R`. -/
def rrEis (w : ℂ) : ℂ := 5 / (2 * π * I) * logDeriv rrRatio w

/-- The constant of the product formulas. -/
def rrC : ℂ := -I * cexp (π * I / 2)

lemma rrC_ne_zero : rrC ≠ 0 := mul_ne_zero (by simp) (Complex.exp_ne_zero _)

/-- `C·e^{kw}·(q^r; q⁵)_∞(q^s; q⁵)_∞(q^t; q⁵)_∞`. -/
def rrTrip (k : ℂ) (r s t : ℕ) (w : ℂ) : ℂ :=
  rrC * cexp (k * w) * (rrP r w * rrP s w * rrP t w)

lemma differentiableAt_rrTrip (k : ℂ) (r s t : ℕ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (rrTrip k r s t) w := by
  unfold rrTrip
  have := differentiableAt_rrP r hw
  have := differentiableAt_rrP s hw
  have := differentiableAt_rrP t hw
  fun_prop

lemma rrTrip_ne_zero (k : ℂ) {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) {w : ℂ}
    (hw : 0 < w.im) : rrTrip k r s t w ≠ 0 := by
  unfold rrTrip
  exact mul_ne_zero (mul_ne_zero rrC_ne_zero (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero (rrP_ne_zero hr hw) (rrP_ne_zero hs hw)) (rrP_ne_zero ht hw))

lemma logDeriv_cexp_mul (k w : ℂ) : logDeriv (fun x ↦ cexp (k * x)) w = k := by
  have : (fun x ↦ cexp (k * x)) = cexp ∘ (k * ·) := rfl
  rw [this, logDeriv_comp (by fun_prop) (by fun_prop), deriv_const_mul_id]
  simp [Complex.logDeriv_exp]

lemma logDeriv_rrTrip (k : ℂ) {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) {w : ℂ}
    (hw : 0 < w.im) : logDeriv (rrTrip k r s t) w =
      k + logDeriv (rrP r) w + logDeriv (rrP s) w + logDeriv (rrP t) w := by
  have dr := differentiableAt_rrP r hw
  have ds := differentiableAt_rrP s hw
  have dt := differentiableAt_rrP t hw
  have nr := rrP_ne_zero hr hw
  have ns := rrP_ne_zero hs hw
  have nt := rrP_ne_zero ht hw
  unfold rrTrip
  rw [logDeriv_fun_mul (f := fun x ↦ rrC * cexp (k * x))
    (g := fun x ↦ rrP r x * rrP s x * rrP t x) w
    (mul_ne_zero rrC_ne_zero (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero nr ns) nt) (by fun_prop) (by fun_prop),
    logDeriv_const_mul (f := fun x ↦ cexp (k * x)) w rrC rrC_ne_zero, logDeriv_cexp_mul,
    logDeriv_fun_mul (f := fun x ↦ rrP r x * rrP s x) (g := rrP t) w (mul_ne_zero nr ns) nt
      (by fun_prop) dt,
    logDeriv_fun_mul (f := rrP r) (g := rrP s) w nr ns dr ds]
  ring

lemma thetaSgn_one_eventually {w : ℂ} (hw : 0 < w.im) :
    thetaSgn 10 1 =ᶠ[𝓝 w] rrTrip (π * I / 20) 5 3 2 := by
  filter_upwards [isOpen_im_pos.mem_nhds hw] with x hx
  rw [thetaSgn_ten_one_eq hx, rrTrip, rrC]
  congr 3
  ring

lemma thetaSgn_three_eventually {w : ℂ} (hw : 0 < w.im) :
    thetaSgn 10 3 =ᶠ[𝓝 w] rrTrip (9 * π * I / 20) 5 4 1 := by
  filter_upwards [isOpen_im_pos.mem_nhds hw] with x hx
  rw [thetaSgn_ten_three_eq hx, rrTrip, rrC]
  congr 3
  ring

lemma differentiableAt_thetaSgn_one {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (thetaSgn 10 1) w :=
  (differentiableAt_rrTrip _ 5 3 2 hw).congr_of_eventuallyEq (thetaSgn_one_eventually hw)

lemma differentiableAt_thetaSgn_three {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (thetaSgn 10 3) w :=
  (differentiableAt_rrTrip _ 5 4 1 hw).congr_of_eventuallyEq (thetaSgn_three_eventually hw)

lemma thetaSgn_one_ne_zero {w : ℂ} (hw : 0 < w.im) : thetaSgn 10 1 w ≠ 0 := by
  rw [(thetaSgn_one_eventually hw).eq_of_nhds]
  exact rrTrip_ne_zero _ (by norm_num) (by norm_num) (by norm_num) hw

lemma thetaSgn_three_ne_zero {w : ℂ} (hw : 0 < w.im) : thetaSgn 10 3 w ≠ 0 := by
  rw [(thetaSgn_three_eventually hw).eq_of_nhds]
  exact rrTrip_ne_zero _ (by norm_num) (by norm_num) (by norm_num) hw

lemma differentiableAt_rrRatio {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ rrRatio w :=
  (differentiableAt_thetaSgn_three hw).div (differentiableAt_thetaSgn_one hw)
    (thetaSgn_one_ne_zero hw)

lemma rrRatio_ne_zero {w : ℂ} (hw : 0 < w.im) : rrRatio w ≠ 0 :=
  div_ne_zero (thetaSgn_three_ne_zero hw) (thetaSgn_one_ne_zero hw)

/-- `R = h/g` on `ℍ`. -/
lemma rrRatio_eq {w : ℂ} (hw : 0 < w.im) : rrRatio w = rrH w / rrG w := by
  have he := ModularForm.eta_ne_zero (z := w) hw
  rw [rrRatio, rrG_eq hw, rrH_eq hw]
  field_simp

/-- The Lambert series `S_r = Σ_n (5n + r) q^{5n+r}/(1 − q^{5n+r})`. -/
def rrLam (r : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, ((5 * n + r : ℕ) : ℂ) * qOf w ^ (5 * n + r) / (1 - qOf w ^ (5 * n + r))

/-- `E = 1 − 5(S₁ + S₄ − S₂ − S₃)`. -/
theorem rrEis_eq_lambert {w : ℂ} (hw : 0 < w.im) :
    rrEis w = 1 - 5 * (rrLam 1 w + rrLam 4 w - rrLam 2 w - rrLam 3 w) := by
  have hR : logDeriv rrRatio w = logDeriv (thetaSgn 10 3) w - logDeriv (thetaSgn 10 1) w :=
    logDeriv_fun_div w (thetaSgn_three_ne_zero hw) (thetaSgn_one_ne_zero hw)
      (differentiableAt_thetaSgn_three hw) (differentiableAt_thetaSgn_one hw)
  rw [rrEis, hR, (logDeriv_congr_nhds (thetaSgn_three_eventually hw)).eq_of_nhds,
    (logDeriv_congr_nhds (thetaSgn_one_eventually hw)).eq_of_nhds,
    logDeriv_rrTrip _ (by norm_num) (by norm_num) (by norm_num) hw,
    logDeriv_rrTrip _ (by norm_num) (by norm_num) (by norm_num) hw,
    logDeriv_rrP (by norm_num) hw, logDeriv_rrP (by norm_num) hw, logDeriv_rrP (by norm_num) hw,
    logDeriv_rrP (by norm_num) hw, logDeriv_rrP (by norm_num) hw]
  simp only [rrLam]
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  field_simp
  ring

/-! ## The Lambert series as divisor sums -/

/-- Regrouping a series along finite fibres (a copy of `QSeries.ClassNumber.hasSum_fiber_finset`,
which lives in a heavier file). -/
theorem rr_hasSum_fiber_finset {ι : Type*} {f : ι → ℂ} {s : ℂ} (hf : HasSum f s) (g : ι → ℕ)
    (T : ℕ → Finset ι) (hT : ∀ i, f i ≠ 0 → i ∈ T (g i)) (hg : ∀ D, ∀ i ∈ T D, g i = D) :
    HasSum (fun D ↦ ∑ i ∈ T D, f i) s := by
  convert hf.tsum_fiberwise g using 1
  funext D
  rw [_root_.tsum_subtype, tsum_eq_sum (s := T D)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Set.indicator_of_mem (by simpa using hg D i hi)]
  · intro i hi
    by_cases h : i ∈ g ⁻¹' {D}
    · rw [Set.indicator_of_mem h]
      by_contra hne
      have := hT i hne
      rw [show g i = D by simpa using h] at this
      exact hi this
    · rw [Set.indicator_of_notMem h]

/-- **Lambert series in a residue class mod 5**: for `1 ≤ r ≤ 4`, `‖q‖ < 1`,
`Σ_n (5n + r)q^{5n+r}/(1 − q^{5n+r}) = Σ_N (Σ_{d∣N, d ≡ r (5)} d) q^N`. -/
theorem hasSum_lambert_five {r : ℕ} (hr0 : 0 < r) (hr5 : r < 5) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ (∑ d ∈ N.divisors.filter (fun d ↦ d % 5 = r), (d : ℂ)) * q ^ N)
      (∑' n : ℕ, ((5 * n + r : ℕ) : ℂ) * q ^ (5 * n + r) / (1 - q ^ (5 * n + r))) := by
  set F : ℕ × ℕ → ℂ := fun p ↦ ((5 * p.1 + r : ℕ) : ℂ) * q ^ ((5 * p.1 + r) * (p.2 + 1))
    with hF
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg q
  have hlin : Summable fun n : ℕ ↦ ((5 * n + r : ℕ) : ℝ) * ρ ^ n := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rwa [Real.norm_of_nonneg hρ0])).mul_left 5
    have h2 := (summable_geometric_of_lt_one hρ0 hq).mul_left (r : ℝ)
    refine (h1.add h2).congr fun n ↦ ?_
    push_cast; ring
  have hsF : Summable fun p ↦ ‖F p‖ := by
    refine (hlin.mul_of_nonneg (summable_geometric_of_lt_one hρ0 hq) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    simp only [hF, norm_mul, norm_pow, Complex.norm_natCast]
    rw [mul_assoc]
    gcongr
    rw [← pow_add]
    exact pow_le_pow_of_le_one hρ0 hq.le (by nlinarith)
  have hs := hsF.of_norm
  have hrow : ∀ n : ℕ, HasSum (fun k ↦ F (n, k))
      (((5 * n + r : ℕ) : ℂ) * q ^ (5 * n + r) / (1 - q ^ (5 * n + r))) := fun n ↦ by
    have ht : ‖q ^ (5 * n + r)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ hρ0 hq (by omega)
    have h := (hasSum_geometric_of_norm_lt_one ht).mul_left
      (((5 * n + r : ℕ) : ℂ) * q ^ (5 * n + r))
    convert h using 1
    · funext k
      simp only [hF]
      rw [mul_add, mul_one, pow_add, pow_mul]
      ring
    · rw [div_eq_mul_inv]
  have htot := (hs.hasSum.prod_fiberwise hrow).tsum_eq
  rw [htot]
  let g : ℕ × ℕ → ℕ := fun p ↦ (5 * p.1 + r) * (p.2 + 1)
  let T : ℕ → Finset (ℕ × ℕ) := fun N ↦
    (N.divisors.filter (fun d ↦ d % 5 = r)).image fun d ↦ (d / 5, N / d - 1)
  have hT : ∀ p, F p ≠ 0 → p ∈ T (g p) := fun p _ ↦ by
    simp only [T, g, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨5 * p.1 + r, ⟨⟨dvd_mul_right _ _, by positivity⟩, by omega⟩, ?_⟩
    ext
    · simp only; omega
    · simp only
      rw [Nat.mul_div_cancel_left _ (by omega)]
      omega
  have hg : ∀ N, ∀ p ∈ T N, g p = N := fun N p hp ↦ by
    simp only [T, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors] at hp
    obtain ⟨d, ⟨⟨hd, hN⟩, hdr⟩, rfl⟩ := hp
    simp only [g]
    have h1 : 5 * (d / 5) + r = d := by omega
    have h2 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd
      (by omega))
    rw [h1, Nat.sub_add_cancel h2, Nat.mul_div_cancel' hd]
  convert rr_hasSum_fiber_finset hs.hasSum g T hT hg using 1
  funext N
  simp only [T]
  rw [Finset.sum_image]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, hN⟩, hdr⟩ := hd
    have h1 : 5 * (d / 5) + r = d := by omega
    have h2 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd
      (by omega))
    simp only [hF]
    rw [h1, Nat.sub_add_cancel h2, Nat.mul_div_cancel' hd]
  · intro d hd d' hd' h
    simp only [Finset.mem_coe, Finset.mem_filter] at hd hd'
    have := congrArg Prod.fst h
    simp only at this
    omega

/-- The coefficients of `E`: `1` at `N = 0`, `−5σ₁^{χ₅}(N)` for `N ≥ 1`. -/
def rrEisCoeff (N : ℕ) : ℂ :=
  (if N = 0 then 1 else 0) - 5 * ∑ d ∈ N.divisors, (QSeries.Arithmetic.GoldenInt.chi5 d : ℂ) * d

lemma sum_chi5_mul (s : Finset ℕ) : ∑ d ∈ s, (QSeries.Arithmetic.GoldenInt.chi5 d : ℂ) * d =
    ∑ d ∈ s.filter (fun d ↦ d % 5 = 1), (d : ℂ) + ∑ d ∈ s.filter (fun d ↦ d % 5 = 4), (d : ℂ) -
      ∑ d ∈ s.filter (fun d ↦ d % 5 = 2), (d : ℂ) -
        ∑ d ∈ s.filter (fun d ↦ d % 5 = 3), (d : ℂ) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold QSeries.Arithmetic.GoldenInt.chi5
  have h := Nat.mod_lt d (show 0 < 5 by norm_num)
  split_ifs <;> first | omega | (push_cast; ring1)

/-- **The `q`-expansion of `E`**: `E(w) = 1 − 5·Σ_{N≥1} σ₁^{χ₅}(N) q^N`,
`σ₁^{χ₅}(N) = Σ_{d∣N} (d/5)·d`. -/
theorem rrEis_hasSum {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun N : ℕ ↦ rrEisCoeff N * cexp (2 * π * I * w * N)) (rrEis w) := by
  have hq := norm_qOf_lt_one hw
  have h1 := hasSum_lambert_five (r := 1) (by norm_num) (by norm_num) hq
  have h2 := hasSum_lambert_five (r := 2) (by norm_num) (by norm_num) hq
  have h3 := hasSum_lambert_five (r := 3) (by norm_num) (by norm_num) hq
  have h4 := hasSum_lambert_five (r := 4) (by norm_num) (by norm_num) hq
  have h0 : HasSum (fun N : ℕ ↦ (if N = 0 then (1 : ℂ) else 0) * qOf w ^ N) 1 := by
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext N
    split_ifs with h <;> simp [h]
  have h := h0.sub ((((h1.add h4).sub h2).sub h3).mul_left 5)
  rw [rrEis_eq_lambert hw]
  convert h using 1
  · funext N
    rw [rrEisCoeff, sum_chi5_mul, qOf_pow, qOf]
    ring_nf
  · rfl

/-! ## The law of `E` on `Γ₀(5)` -/

/-- The Möbius map `y ↦ (ay + b)/(cy + d)`, `ad − bc = 1`, has derivative `1/(cy + d)²`. -/
lemma hasDerivAt_moebius_div {a b c d : ℤ} (hdet : a * d - b * c = 1) {x : ℂ}
    (hx : (c : ℂ) * x + d ≠ 0) :
    HasDerivAt (fun y : ℂ ↦ (a * y + b) / (c * y + d)) (1 / (c * x + d) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ (a : ℂ) * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun y : ℂ ↦ (c : ℂ) * y + d) c x := by
    simpa using ((hasDerivAt_id x).const_mul (c : ℂ)).add_const (d : ℂ)
  have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  convert h1.div h2 hx using 1
  rw [show (a : ℂ) * ((c : ℂ) * x + d) - ((a : ℂ) * x + b) * c = 1 by
    linear_combination hdet']

lemma rr_denom_ne_zero {a b c d : ℤ} (hdet : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · have hc0 : c = 0 := by exact_mod_cast h1
    have hd0 : d = 0 := by
      have : (d : ℝ) = 0 := by simpa [hc0] using congrArg Complex.re h0
      exact_mod_cast this
    rw [hc0, hd0] at hdet; simp at hdet
  · linarith

lemma rr_im_moebius_pos {a b c d : ℤ} (hdet : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((a * τ + b) / (c * τ + d)).im := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have h : 0 < ((γ • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ).im := (γ • (⟨τ, hτ⟩ : ℍ)).im_pos
  rw [coe_specialLinearGroup_apply] at h
  simpa [γ] using h

/-- **The law of `E` on `Γ₀(5)`**: for `ad − bc = 1` with `5 ∣ c`,
`E((aτ + b)/(cτ + d)) = (d/5)·(cτ + d)²·E(τ)`. -/
theorem rrEis_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 5 ∣ c) {τ : ℂ}
    (hτ : 0 < τ.im) :
    rrEis ((a * τ + b) / (c * τ + d)) =
      (if d % 5 = 1 ∨ d % 5 = 4 then 1 else -1) * (c * τ + d) ^ 2 * rrEis τ := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  set M : ℂ → ℂ := fun y ↦ (a * y + b) / (c * y + d) with hM
  have hMγ : ∀ z : ℍ, ((γ • z : ℍ) : ℂ) = M z := fun z ↦ by
    rw [coe_specialLinearGroup_apply]; simp [γ, hM]
  have hW : ∀ z : ℍ, rrG (M z) = rrRho γ 0 0 * rrG z + rrRho γ 0 1 * rrH z ∧
      rrH (M z) = rrRho γ 1 0 * rrG z + rrRho γ 1 1 * rrH z := by
    intro z
    have h := rrW_smul γ z
    rw [hMγ] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [rrW, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact ⟨h0, h1⟩
  have hent := (rrRho_entries γ).1 (by simp [γ]; omega)
  have hd5 : d % 5 ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    intro h
    obtain ⟨j, hj⟩ : ∃ j, d = 5 * j := ⟨d / 5, by omega⟩
    have : (5 : ℤ) ∣ 1 := ⟨a * j - b * k, by rw [← hdet, hj, hk]; ring⟩
    omega
  have hden := rr_denom_ne_zero hdet hτ
  have hMτ : 0 < (M τ).im := rr_im_moebius_pos hdet hτ
  have hdM : DifferentiableAt ℂ M τ := (hasDerivAt_moebius_div hdet hden).differentiableAt
  have hcomp := logDeriv_comp (f := rrRatio) (g := M) (x := τ) (differentiableAt_rrRatio hMτ) hdM
  rw [(hasDerivAt_moebius_div hdet hden).deriv] at hcomp
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  have hden2 : ((c : ℂ) * τ + d) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  by_cases hd : d % 5 = 1 ∨ d % 5 = 4
  · obtain ⟨h01, h10, n00, n11⟩ := hent.1 (by simpa [γ] using hd)
    set κ := rrRho γ 1 1 / rrRho γ 0 0 with hκ
    have hκ0 : κ ≠ 0 := div_ne_zero (by rw [← norm_ne_zero_iff, n11]; norm_num)
      (by rw [← norm_ne_zero_iff, n00]; norm_num)
    have hfe : (rrRatio ∘ M) =ᶠ[𝓝 τ] fun y ↦ κ * rrRatio y := by
      filter_upwards [isOpen_im_pos.mem_nhds hτ] with y hy
      have hMy : 0 < (M y).im := rr_im_moebius_pos hdet hy
      obtain ⟨e0, e1⟩ : rrG (M y) = rrRho γ 0 0 * rrG y + rrRho γ 0 1 * rrH y ∧
          rrH (M y) = rrRho γ 1 0 * rrG y + rrRho γ 1 1 * rrH y := hW ⟨y, hy⟩
      rw [h01] at e0; rw [h10] at e1
      simp only [Function.comp_apply, rrRatio_eq hMy, rrRatio_eq hy, e0, e1, zero_mul, add_zero,
        zero_add, hκ]
      rw [mul_div_mul_comm]
    rw [(logDeriv_congr_nhds hfe).eq_of_nhds, logDeriv_const_mul τ κ hκ0] at hcomp
    change rrEis (M τ) = _
    simp only [hd, ↓reduceIte, one_mul]
    rw [show rrEis τ = 5 / (2 * π * I) * logDeriv rrRatio τ from rfl, hcomp, rrEis]
    field_simp
  · have hd' : d % 5 = 2 ∨ d % 5 = 3 := by omega
    obtain ⟨h00, h11, n01, n10⟩ := hent.2 (by simpa [γ] using hd')
    set κ := rrRho γ 1 0 / rrRho γ 0 1 with hκ
    have hκ0 : κ ≠ 0 := div_ne_zero (by rw [← norm_ne_zero_iff, n10]; norm_num)
      (by rw [← norm_ne_zero_iff, n01]; norm_num)
    have hfe : (rrRatio ∘ M) =ᶠ[𝓝 τ] fun y ↦ κ / rrRatio y := by
      filter_upwards [isOpen_im_pos.mem_nhds hτ] with y hy
      have hMy : 0 < (M y).im := rr_im_moebius_pos hdet hy
      obtain ⟨e0, e1⟩ : rrG (M y) = rrRho γ 0 0 * rrG y + rrRho γ 0 1 * rrH y ∧
          rrH (M y) = rrRho γ 1 0 * rrG y + rrRho γ 1 1 * rrH y := hW ⟨y, hy⟩
      rw [h00] at e0; rw [h11] at e1
      simp only [Function.comp_apply, rrRatio_eq hMy, rrRatio_eq hy, e0, e1, zero_mul, add_zero,
        zero_add, hκ]
      rw [mul_div_mul_comm, div_div_eq_mul_div]
      ring
    have hl : logDeriv (fun y ↦ κ / rrRatio y) τ = -logDeriv rrRatio τ := by
      rw [logDeriv_fun_div (f := fun _ ↦ κ) (g := rrRatio) τ hκ0 (rrRatio_ne_zero hτ)
        (differentiableAt_const _) (differentiableAt_rrRatio hτ)]
      rw [show logDeriv (fun _ : ℂ ↦ κ) τ = 0 by rw [logDeriv_const]; rfl]
      ring
    rw [(logDeriv_congr_nhds hfe).eq_of_nhds, hl] at hcomp
    change rrEis (M τ) = _
    simp only [hd, ↓reduceIte]
    rw [show rrEis τ = 5 / (2 * π * I) * logDeriv rrRatio τ from rfl,
      show logDeriv rrRatio τ = -(logDeriv rrRatio (M τ) * (1 / ((c : ℂ) * τ + d) ^ 2)) by
        rw [← hcomp]; ring, rrEis]
    field_simp

/-! ## Coefficient bounds -/

/-- `‖E_N‖ ≤ 6(N + 1)²`. -/
theorem polyBdC_rrEisCoeff : PolyBdC rrEisCoeff := by
  refine ⟨6, 2, fun N ↦ ?_⟩
  have hs : ‖∑ d ∈ N.divisors, (QSeries.Arithmetic.GoldenInt.chi5 d : ℂ) * d‖ ≤ (N : ℝ) * N := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ d ∈ N.divisors, ‖(QSeries.Arithmetic.GoldenInt.chi5 d : ℂ) * d‖ ≤ N := by
      intro d hd
      have hdN : d ≤ N := Nat.divisor_le hd
      rw [norm_mul, Complex.norm_natCast]
      have hχ : ‖(QSeries.Arithmetic.GoldenInt.chi5 d : ℂ)‖ ≤ 1 := by
        unfold QSeries.Arithmetic.GoldenInt.chi5
        split_ifs <;> simp
      calc _ ≤ 1 * (d : ℝ) := by gcongr
        _ ≤ N := by rw [one_mul]; exact_mod_cast hdN
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.card_divisors_le_self N
  rw [rrEisCoeff]
  refine (norm_sub_le _ _).trans ?_
  have h0 : ‖(if N = 0 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  rw [norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Sums of polynomially bounded sequences are polynomially bounded. -/
theorem PolyBdC.add {a b : ℕ → ℂ} (ha : PolyBdC a) (hb : PolyBdC b) :
    PolyBdC fun n ↦ a n + b n := by
  obtain ⟨K, D, hK⟩ := ha
  obtain ⟨K', D', hK'⟩ := hb
  refine ⟨|K| + |K'|, D + D', fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ n + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hD : ((n : ℝ) + 1) ^ D ≤ ((n : ℝ) + 1) ^ (D + D') := pow_le_pow_right₀ h1 (by omega)
  have hD' : ((n : ℝ) + 1) ^ D' ≤ ((n : ℝ) + 1) ^ (D + D') := pow_le_pow_right₀ h1 (by omega)
  have p1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ D := by positivity
  have p2 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ D' := by positivity
  calc ‖a n + b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le _ _
    _ ≤ K * ((n : ℝ) + 1) ^ D + K' * ((n : ℝ) + 1) ^ D' := add_le_add (hK n) (hK' n)
    _ ≤ |K| * ((n : ℝ) + 1) ^ (D + D') + |K'| * ((n : ℝ) + 1) ^ (D + D') := by
        exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self K) p1).trans
            (mul_le_mul_of_nonneg_left hD (abs_nonneg K)))
          ((mul_le_mul_of_nonneg_right (le_abs_self K') p2).trans
            (mul_le_mul_of_nonneg_left hD' (abs_nonneg K')))
    _ = _ := by ring

/-- Scalar multiples of polynomially bounded sequences are polynomially bounded. -/
theorem PolyBdC.const_mul {a : ℕ → ℂ} (ha : PolyBdC a) (c : ℂ) : PolyBdC fun n ↦ c * a n := by
  obtain ⟨K, D, hK⟩ := ha
  refine ⟨‖c‖ * K, D, fun n ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK n) (norm_nonneg c)

end QSeries.Modular
