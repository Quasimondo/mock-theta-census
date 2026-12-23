module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-!
# Multiplicatively periodic holomorphic functions on an annulus are constant

Let `0 < |q| < 1` and `A = {|q| < |x| < |q|⁻¹}`. If `E` is holomorphic on `A` and
`E(xq) = E(x)` whenever `1 < |x| < |q|⁻¹` (so that `x` and `xq` both lie in `A`), then `E` is
constant on `A` (`eqOn_const_of_mul_periodic_annulus`).

Proof: `|E|` attains its maximum on the compact annulus `|q|^{1/2} ≤ |x| ≤ |q|^{−1/2}` at some
`x₀`; the periodicity moves every point of `A` into that annulus without changing `E`, so `x₀`
maximises `|E|` on `A`, and the maximum modulus principle on the connected open set `A` (the
image of a strip under `exp`) gives that `E` is constant.
-/

@[expose] public section

open Set Function

namespace QSeries.Analytic

/-- The annulus `|q| < |x| < |q|⁻¹`. -/
def annulusQ (q : ℂ) : Set ℂ := {x | ‖q‖ < ‖x‖ ∧ ‖x‖ < ‖q‖⁻¹}

theorem isOpen_annulusQ (q : ℂ) : IsOpen (annulusQ q) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_annulusQ {q : ℂ} (hq0 : q ≠ 0) :
    IsPreconnected (annulusQ q) := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set S : Set ℂ := {z | Real.log ‖q‖ < z.re} ∩ {z | z.re < -Real.log ‖q‖}
  have hS : Convex ℝ S := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have himg : Complex.exp '' S = annulusQ q := by
    ext x
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp, ← Real.exp_log hr]; exact Real.exp_lt_exp.mpr h1
      · rw [Complex.norm_exp, ← Real.exp_log hr, ← Real.exp_neg]; exact Real.exp_lt_exp.mpr h2
    · rintro ⟨h1, h2⟩
      have hx : x ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
      refine ⟨Complex.log x, ⟨?_, ?_⟩, Complex.exp_log hx⟩
      · change _ < (Complex.log x).re
        rw [Complex.log_re]; exact Real.log_lt_log hr h1
      · change (Complex.log x).re < _
        rw [Complex.log_re, ← Real.log_inv]
        exact Real.log_lt_log (norm_pos_iff.mpr hx) h2
  rw [← himg]
  exact hS.isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- A holomorphic function on `A = {|q| < |x| < |q|⁻¹}` with `E(xq) = E(x)` for
`1 < |x| < |q|⁻¹` is constant on `A`. -/
theorem eqOn_const_of_mul_periodic_annulus {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {E : ℂ → ℂ}
    (hd : DifferentiableOn ℂ E (annulusQ q))
    (hper : ∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → E (x * q) = E x) :
    ∃ c : ℂ, EqOn E (const ℂ c) (annulusQ q) := by
  set r := ‖q‖ with hrd
  have hr : 0 < r := norm_pos_iff.mpr hq0
  set s := Real.sqrt r with hsd
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hs1 : s < 1 := by rw [hsd, Real.sqrt_lt' one_pos]; simpa using hq
  have hss : s * s = r := Real.mul_self_sqrt hr.le
  have hrs : r < s := by nlinarith
  have hsi : s⁻¹ < r⁻¹ := inv_strictAnti₀ hr hrs
  have h1s : 1 < s⁻¹ := one_lt_inv₀ hs |>.mpr hs1
  set K0 : Set ℂ := {x | s ≤ ‖x‖ ∧ ‖x‖ ≤ s⁻¹}
  have hK0A : K0 ⊆ annulusQ q := fun x hx ↦ ⟨lt_of_lt_of_le hrs hx.1, lt_of_le_of_lt hx.2 hsi⟩
  have hK0c : IsCompact K0 := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := s⁻¹)).subset fun x hx ↦ by
        simpa using hx.2
  have hK0n : K0.Nonempty :=
    ⟨1, by simp only [K0, mem_ofPred_eq, norm_one]; constructor <;> linarith⟩
  obtain ⟨x0, hx0, hmax⟩ := hK0c.exists_isMaxOn hK0n
    ((hd.continuousOn.mono hK0A).norm)
  refine ⟨E x0, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_annulusQ hq0)
    (isOpen_annulusQ q) hd (hK0A hx0) fun x hx ↦ ?_⟩
  -- every point of `A` has the value of a point of `K0`
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ K0, E x = E y := by
    rcases lt_or_ge s⁻¹ ‖x‖ with h | h
    · refine ⟨x * q, ⟨?_, ?_⟩, (hper x (by linarith) hx.2).symm⟩
      · rw [norm_mul]
        have : s⁻¹ * r < ‖x‖ * r := by gcongr
        have e : s⁻¹ * r = s := by field_simp; linarith
        linarith
      · rw [norm_mul]
        have : ‖x‖ * r < r⁻¹ * r := by gcongr; exact hx.2
        rw [inv_mul_cancel₀ hr.ne'] at this; linarith
    rcases lt_or_ge ‖x‖ s with h' | h'
    · have hq' : ‖q‖ ≠ 0 := hr.ne'
      refine ⟨x * q⁻¹, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_mul, norm_inv]
        have : r * r⁻¹ < ‖x‖ * r⁻¹ := by gcongr; exact hx.1
        rw [mul_inv_cancel₀ hr.ne'] at this; linarith
      · rw [norm_mul, norm_inv]
        have : ‖x‖ * r⁻¹ < s * r⁻¹ := by gcongr
        have e : s * r⁻¹ = s⁻¹ := by rw [← hss]; field_simp
        linarith
      · have hy1 : 1 < ‖x * q⁻¹‖ := by
          rw [norm_mul, norm_inv]
          have : r * r⁻¹ < ‖x‖ * r⁻¹ := by gcongr; exact hx.1
          rw [mul_inv_cancel₀ hr.ne'] at this; linarith
        have hy2 : ‖x * q⁻¹‖ < ‖q‖⁻¹ := by
          rw [norm_mul, norm_inv]
          have : ‖x‖ * r⁻¹ < 1 * r⁻¹ := by gcongr; linarith
          linarith
        have := hper (x * q⁻¹) hy1 hy2
        rw [inv_mul_cancel_right₀ hq0] at this
        exact this
    · exact ⟨x, ⟨h', h⟩, rfl⟩
  change ‖E x‖ ≤ ‖E x0‖
  rw [hxy]
  exact hmax hy

end QSeries.Analytic
