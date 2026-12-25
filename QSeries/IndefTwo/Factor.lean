module

public import QSeries.IndefTwo.ThetaHatLin
import Mathlib.Tactic

/-!
# Factorisation of the weight-2 correction series along a rational `c^⊥`

For `c = (0, κ)`, `κ > 0` (the vector with `B(c, r) = −N₂κr₂`, so `c^⊥` is the `r₁`-axis), the
weight-2 correction series `thetaCorrLin` of `QSeries.IndefTwo.ThetaHatLin` splits over
`r = (r₁, r₂) ∈ (a₁ + ℤ) × (a₂ + ℤ)` into products of unary series (`thetaCorrLin_factor`):

  `Σ_c = N₁w₁·T₁(a₁, b₁)·U₁(a₂, b₂) + w₂·T₀(a₁, b₁)·U₂(a₂, b₂)`,

* `T_k = Σ_{r₁∈a₁+ℤ} r₁^k q^{N₁r₁²/2} e(N₁r₁b₁)` (`unaryT0`, `unaryT1`);
* `U₁ = Σ_{r₂∈a₂+ℤ} (E(−√(2N₂v)r₂) + sgn r₂) q^{−N₂r₂²/2} e(−N₂r₂b₂)` (`unaryU1`, `erfU`);
* `U₂ = Σ_{r₂∈a₂+ℤ} φ(r₂) q^{−N₂r₂²/2} e(−N₂r₂b₂)` (`unaryU2`) with the completed function
  `φ(x) = −N₂x(E(−√(2N₂v)x) + sgn x) + √(2N₂v)/(2πv)·e^{−2πN₂vx²}` (`phiU`); note
  `x(E(−√(2N₂v)x) + sgn x) = |x| − xE(√(2N₂v)x)`, so `φ` is the completion of `−N₂|x|`.

On `c` only the `r₂`-coordinate enters: `ρ^c(r√v) = E(−√(2N₂v)r₂)` (`rhoC_zero`) and
`g^c_w(r) = −2√(2N₂v)w₂e^{−2πN₂vr₂²}` (`gaussC_zero`). The term with the linear factor along `c^⊥`
vanishes for an even character: `unaryT1_eq_zero` (`T₁ = 0` if `2a₁, 2N₁b₁, 2N₁a₁b₁ ∈ ℤ`), so then
`Σ_c = w₂·T₀·U₂` (`thetaCorrLin_factor_even`).
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite

namespace QSeries.IndefTwo

section Def

variable (N : ℝ)

/-- `q^{N r²/2} e(N r β)` at `r = α + m`. -/
def qeU (α β : ℝ) (τ : ℂ) (m : ℤ) : ℂ :=
  cexp (2 * π * I * τ * (N * (α + m) ^ 2 / 2 : ℝ)) * cexp (2 * π * I * (N * (α + m) * β : ℝ))

/-- `q^{−N r²/2} e(−N r β)` at `r = α + m`. -/
def qeD (α β : ℝ) (τ : ℂ) (m : ℤ) : ℂ :=
  cexp (2 * π * I * τ * (-(N * (α + m) ^ 2 / 2) : ℝ)) *
    cexp (2 * π * I * ((-(N * (α + m) * β)) : ℝ))

/-- `T₀ = Σ_{r∈α+ℤ} q^{N r²/2} e(N r β)`. -/
def unaryT0 (α β : ℝ) (τ : ℂ) : ℂ := ∑' m : ℤ, qeU N α β τ m

/-- `T₁ = Σ_{r∈α+ℤ} r·q^{N r²/2} e(N r β)`. -/
def unaryT1 (α β : ℝ) (τ : ℂ) : ℂ := ∑' m : ℤ, ((α + m : ℝ) : ℂ) * qeU N α β τ m

/-- `E(−√(2Nv)x) + sgn x`, i.e. `ρ^c − sgn B(c, ·)` for `c = (0, κ)` at `r₂ = x`. -/
def erfU (v x : ℝ) : ℝ := erfE (-(√(2 * N * v) * x)) + Real.sign x

/-- The completed function `φ(x) = −Nx(E(−√(2Nv)x) + sgn x) + √(2Nv)/(2πv)·e^{−2πNvx²}`. -/
def phiU (v x : ℝ) : ℝ :=
  -N * x * erfU N v x + √(2 * N * v) / (2 * π * v) * rexp (-2 * π * N * v * x ^ 2)

/-- `U₁ = Σ_{r∈α+ℤ} (E(−√(2Nv)r) + sgn r) q^{−N r²/2} e(−N r β)`. -/
def unaryU1 (α β : ℝ) (τ : ℂ) : ℂ := ∑' m : ℤ, (erfU N τ.im (α + m) : ℂ) * qeD N α β τ m

/-- `U₂ = Σ_{r∈α+ℤ} φ(r) q^{−N r²/2} e(−N r β)`. -/
def unaryU2 (α β : ℝ) (τ : ℂ) : ℂ := ∑' m : ℤ, (phiU N τ.im (α + m) : ℂ) * qeD N α β τ m

end Def

variable {N N1 N2 : ℝ}

lemma norm_qeU (α β : ℝ) (τ : ℂ) (m : ℤ) :
    ‖qeU N α β τ m‖ = rexp (-π * (τ.im * N) * (1 * m + α) ^ 2) := by
  rw [qeU, norm_mul, norm_cexp_tau_real, norm_cexp_two_pi_I_real, mul_one]
  congr 1; ring

lemma norm_qeD (α β : ℝ) (τ : ℂ) (m : ℤ) :
    ‖qeD N α β τ m‖ = rexp (π * (τ.im * N) * (α + m) ^ 2) := by
  rw [qeD, norm_mul, norm_cexp_tau_real, norm_cexp_two_pi_I_real, mul_one]
  congr 1; ring

lemma summable_abs_gauss1 {δ : ℝ} (hδ : 0 < δ) (α : ℝ) :
    Summable fun m : ℤ ↦ |α + m| * rexp (-π * δ * (α + m) ^ 2) := by
  have hk : 0 < π * δ := mul_pos pi_pos hδ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_gauss1 (half_pos hδ) one_ne_zero α).mul_left (rexp (1 / (2 * (π * δ)))))
  have h1 := mul_abs_le_sq 1 (α + m) hk
  have h2 : |α + m| ≤ rexp (π * δ / 2 * (α + m) ^ 2 + 1 / (2 * (π * δ))) :=
    (le_exp_self _).trans (Real.exp_le_exp.2 (by nlinarith))
  calc |α + m| * rexp (-π * δ * (α + m) ^ 2) ≤
      rexp (π * δ / 2 * (α + m) ^ 2 + 1 / (2 * (π * δ))) * rexp (-π * δ * (α + m) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma abs_erfU_le (hN : 0 < N) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |erfU N v x| ≤ rexp (-2 * π * N * v * x ^ 2) := by
  have hk : 0 < √(2 * N * v) := Real.sqrt_pos.2 (by positivity)
  have h := abs_erfE_sub_sign_le (√(2 * N * v) * x)
  rw [sign_pos_mul hk] at h
  have e : erfU N v x = -(erfE (√(2 * N * v) * x) - Real.sign x) := by
    rw [erfU, erfE_neg]; ring
  rw [e, abs_neg]
  refine h.trans_eq ?_
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

section Summable

variable (hN : 0 < N)
include hN

lemma summable_norm_qeU (α β : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦ ‖qeU N α β τ m‖ := by
  simp_rw [norm_qeU]
  have := summable_gauss1 (mul_pos hτ hN) one_ne_zero α
  exact this

lemma summable_norm_qeU1 (α β : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦ ‖((α + m : ℝ) : ℂ) * qeU N α β τ m‖ := by
  refine (summable_abs_gauss1 (mul_pos hτ hN) α).congr fun m ↦ ?_
  rw [norm_mul, norm_qeU, Complex.norm_real, Real.norm_eq_abs]
  congr 2; ring

lemma summable_norm_unaryU1 (α β : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦ ‖(erfU N τ.im (α + m) : ℂ) * qeD N α β τ m‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_gauss1 (mul_pos hτ hN) one_ne_zero α)
  rw [norm_mul, norm_qeD, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (abs_erfU_le hN hτ _) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

lemma summable_norm_unaryU2 (α β : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦ ‖(phiU N τ.im (α + m) : ℂ) * qeD N α β τ m‖ := by
  set C := √(2 * N * τ.im) / (2 * π * τ.im)
  have hC : 0 ≤ C := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (((summable_abs_gauss1 (mul_pos hτ hN) α).mul_left N).add
      ((summable_gauss1 (mul_pos hτ hN) one_ne_zero α).mul_left C))
  rw [norm_mul, norm_qeD, Complex.norm_real, Real.norm_eq_abs]
  set x := α + (m : ℝ)
  have hE := abs_erfU_le hN hτ x
  have hphi : |phiU N τ.im x| ≤ (N * |x| + C) * rexp (-2 * π * N * τ.im * x ^ 2) := by
    rw [phiU]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hN, abs_of_nonneg hC,
      abs_of_pos (exp_pos _)]
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ N * |x|)
    nlinarith
  have e1 : rexp (-2 * π * N * τ.im * x ^ 2) * rexp (π * (τ.im * N) * x ^ 2) =
      rexp (-π * (τ.im * N) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : rexp (-π * (τ.im * N) * (1 * (m : ℝ) + α) ^ 2) = rexp (-π * (τ.im * N) * x ^ 2) := by
    congr 2; ring
  calc |phiU N τ.im x| * rexp (π * (τ.im * N) * x ^ 2) ≤
      (N * |x| + C) * rexp (-2 * π * N * τ.im * x ^ 2) * rexp (π * (τ.im * N) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hphi (exp_pos _).le
    _ = _ := by rw [mul_assoc, e1, e2]; ring

end Summable

/-- **The linear theta series vanishes for an even character**: `T₁(α, β) = 0` if `2α`, `2Nβ` and
`2Nαβ` are integers. -/
theorem unaryT1_eq_zero (α β : ℝ) (τ : ℂ) (ha : ∃ k : ℤ, 2 * α = k)
    (hb : ∃ k : ℤ, 2 * N * β = k) (hab : ∃ k : ℤ, 2 * N * α * β = k) :
    unaryT1 N α β τ = 0 := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := hab
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight k)
  have he : ∀ m : ℤ, ((e m : ℤ) : ℝ) = -m - k := fun m ↦ by simp [e]
  have h : unaryT1 N α β τ = -unaryT1 N α β τ := by
    conv_lhs => rw [unaryT1, ← e.tsum_eq]
    rw [unaryT1, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    have hr : α + ((e m : ℤ) : ℝ) = -(α + m) := by rw [he]; linarith
    simp only [qeU, hr]
    have hc : cexp (2 * π * I * (N * -(α + m) * β : ℝ)) =
        cexp (2 * π * I * (N * (α + m) * β : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(i + j * m), ?_⟩
      have hi' : (2 * N * α * β : ℂ) = i := by exact_mod_cast hi
      have hj' : (2 * N * β : ℂ) = j := by exact_mod_cast hj
      push_cast
      linear_combination (-2 * (π : ℂ) * I) * hi' + (-2 * (π : ℂ) * I * m) * hj'
    rw [hc]
    push_cast
    ring_nf
  have h2 : (2 : ℂ) * unaryT1 N α β τ = 0 := by linear_combination h
  simpa using h2

lemma rhoC_zero (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ) {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) :
    √v * Bf N1 N2 (0, κ) r / √(-Qf N1 N2 (0, κ)) = -(√(2 * N2 * v) * r.2) := by
  have hq : -Qf N1 N2 (0, κ) = N2 * κ ^ 2 / 2 := by simp only [Qf]; ring
  have hq0 : 0 < N2 * κ ^ 2 / 2 := by positivity
  have hk : √v * (N2 * κ) / √(-Qf N1 N2 (0, κ)) = √(2 * N2 * v) := by
    have hnn : 0 ≤ √v * (N2 * κ) / √(-Qf N1 N2 (0, κ)) := by positivity
    rw [← Real.sqrt_sq hnn, div_pow, mul_pow, Real.sq_sqrt hv.le, hq, Real.sq_sqrt hq0.le]
    congr 1
    field_simp
  have e : √v * Bf N1 N2 (0, κ) r / √(-Qf N1 N2 (0, κ)) =
      -(√v * (N2 * κ) / √(-Qf N1 N2 (0, κ)) * r.2) := by
    simp only [Bf]; ring
  rw [e, hk]

lemma rhoC_zero_eq (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ) {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) :
    rhoC N1 N2 (0, κ) v r - Real.sign (Bf N1 N2 (0, κ) r) = erfU N2 v r.2 := by
  have hB : Bf N1 N2 (0, κ) r = -((N2 * κ) * r.2) := by simp only [Bf]; ring
  rw [rhoC, rhoC_zero hN2 hκ hv, erfU, hB, Real.sign_neg,
    sign_pos_mul (by positivity)]
  ring

lemma gaussC_zero (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ) {v : ℝ} (hv : 0 < v) (w r : ℝ × ℝ) :
    gaussC N1 N2 w (0, κ) v r = -2 * √(2 * N2 * v) * w.2 * rexp (-2 * π * N2 * v * r.2 ^ 2) := by
  rw [gaussC, rhoC_zero hN2 hκ hv, rhoC_zero hN2 hκ hv, neg_sq, mul_pow,
    Real.sq_sqrt (by positivity)]
  have e : -π * (2 * N2 * v * r.2 ^ 2) = -2 * π * N2 * v * r.2 ^ 2 := by ring
  rw [e]; ring

/-- The term identity behind `thetaCorrLin_factor`. -/
lemma corrLinTerm_zero (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ) (w a b : ℝ × ℝ) (τ : ℂ)
    (hτ : 0 < τ.im) (n : ℤ × ℤ) :
    corrLinTerm N1 N2 w (0, κ) b τ (lpt a n) =
      (N1 * w.1 : ℂ) * ((((a.1 + n.1 : ℝ) : ℂ) * qeU N1 a.1 b.1 τ n.1) *
        ((erfU N2 τ.im (a.2 + n.2) : ℂ) * qeD N2 a.2 b.2 τ n.2)) +
      (w.2 : ℂ) * (qeU N1 a.1 b.1 τ n.1 * ((phiU N2 τ.im (a.2 + n.2) : ℂ) *
        qeD N2 a.2 b.2 τ n.2)) := by
  have hl1 : (lpt a n).1 = a.1 + n.1 := rfl
  have hl2 : (lpt a n).2 = a.2 + n.2 := rfl
  have hc : Bf N1 N2 (lpt a n) w * (rhoC N1 N2 (0, κ) τ.im (lpt a n) -
      Real.sign (Bf N1 N2 (0, κ) (lpt a n))) -
      gaussC N1 N2 w (0, κ) τ.im (lpt a n) / (4 * π * τ.im) =
      N1 * w.1 * (a.1 + n.1) * erfU N2 τ.im (a.2 + n.2) + w.2 * phiU N2 τ.im (a.2 + n.2) := by
    rw [rhoC_zero_eq hN2 hκ hτ, gaussC_zero hN2 hκ hτ, phiU, hl2]
    simp only [Bf, hl1, hl2]
    field_simp
    ring
  have hx : cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) *
      cexp (2 * π * I * Bf N1 N2 (lpt a n) b) = qeU N1 a.1 b.1 τ n.1 * qeD N2 a.2 b.2 τ n.2 := by
    simp only [qeU, qeD, ← Complex.exp_add]
    congr 1
    simp only [Qf, Bf, hl1, hl2]
    push_cast
    ring
  rw [corrLinTerm, mul_assoc, hx, hc]
  push_cast
  ring

/-- **Factorisation of the weight-2 correction series for `c = (0, κ)`**:
`Σ_c = N₁w₁·T₁(a₁, b₁)·U₁(a₂, b₂) + w₂·T₀(a₁, b₁)·U₂(a₂, b₂)`. -/
theorem thetaCorrLin_factor (hN1 : 0 < N1) (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ)
    (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin N1 N2 w (0, κ) a b τ =
      (N1 * w.1 : ℂ) * (unaryT1 N1 a.1 b.1 τ * unaryU1 N2 a.2 b.2 τ) +
        (w.2 : ℂ) * (unaryT0 N1 a.1 b.1 τ * unaryU2 N2 a.2 b.2 τ) := by
  have s1 := summable_mul_of_summable_norm (summable_norm_qeU1 hN1 a.1 b.1 τ hτ)
    (summable_norm_unaryU1 hN2 a.2 b.2 τ hτ)
  have s2 := summable_mul_of_summable_norm (summable_norm_qeU hN1 a.1 b.1 τ hτ)
    (summable_norm_unaryU2 hN2 a.2 b.2 τ hτ)
  rw [thetaCorrLin, unaryT1, unaryU1, unaryT0, unaryU2,
    tsum_mul_tsum_of_summable_norm (summable_norm_qeU1 hN1 a.1 b.1 τ hτ)
      (summable_norm_unaryU1 hN2 a.2 b.2 τ hτ),
    tsum_mul_tsum_of_summable_norm (summable_norm_qeU hN1 a.1 b.1 τ hτ)
      (summable_norm_unaryU2 hN2 a.2 b.2 τ hτ),
    ← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left _).tsum_add (s2.mul_left _)]
  exact tsum_congr fun n ↦ corrLinTerm_zero hN2 hκ w a b τ hτ n

/-- **For an even character the linear factor along `c^⊥` drops out**: if `2a₁`, `2N₁b₁`,
`2N₁a₁b₁ ∈ ℤ`, then `Σ_{(0,κ)} = w₂·T₀(a₁, b₁)·U₂(a₂, b₂)`. -/
theorem thetaCorrLin_factor_even (hN1 : 0 < N1) (hN2 : 0 < N2) {κ : ℝ} (hκ : 0 < κ)
    (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) (ha : ∃ k : ℤ, 2 * a.1 = k)
    (hb : ∃ k : ℤ, 2 * N1 * b.1 = k) (hab : ∃ k : ℤ, 2 * N1 * a.1 * b.1 = k) :
    thetaCorrLin N1 N2 w (0, κ) a b τ =
      (w.2 : ℂ) * (unaryT0 N1 a.1 b.1 τ * unaryU2 N2 a.2 b.2 τ) := by
  rw [thetaCorrLin_factor hN1 hN2 hκ w a b τ hτ, unaryT1_eq_zero a.1 b.1 τ ha hb hab]
  ring

end QSeries.IndefTwo
