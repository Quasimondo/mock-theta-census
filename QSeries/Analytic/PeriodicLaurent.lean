module

public import QSeries.Analytic.PeriodicFourier
import Mathlib.Tactic

/-!
# An entire function of period `1` is a Laurent series in `z = e^{2πiw}` on `ℂ \ {0}`

Let `g` be entire with `g(w + 1) = g(w)`. With the Fourier coefficients `c_n` of
`periodicFourierCoeff`:

* `periodicLaurent_summable`: `Σ_{n∈ℤ} |c_n|·rⁿ < ∞` for every `r > 0` (the Laurent series
  converges absolutely on `ℂ \ {0}`);
* `periodicLaurent_hasSum`: `g(w) = Σ_{n∈ℤ} c_n·(e^{2πiw})ⁿ` for every `w ∈ ℂ`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex
open scoped Real

variable {g : ℂ → ℂ}

/-- The Laurent coefficients of an entire `1`-periodic function decay faster than any
exponential at both ends: `Σ_{n∈ℤ} |c_n|·rⁿ < ∞` for every `r > 0`. -/
theorem periodicLaurent_summable (hg : Differentiable ℂ g) (hper : ∀ w, g (w + 1) = g w)
    {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℤ ↦ ‖periodicFourierCoeff 1 g n‖ * r ^ n := by
  obtain ⟨B₁, hB₁⟩ := periodicFourierCoeff_decay one_pos hg (by simpa using hper)
    (Real.log r + 1)
  obtain ⟨B₂, hB₂⟩ := periodicFourierCoeff_decay one_pos hg (by simpa using hper)
    (Real.log r - 1)
  have hrz : ∀ n : ℤ, r ^ n = Real.exp (Real.log r * n) := fun n ↦ by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr]
  have hgeo : Summable fun n : ℕ ↦ Real.exp (-1) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by
      rw [Real.exp_lt_one_iff]; norm_num)
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hgeo.mul_left B₁).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h := hB₁ n
    calc ‖periodicFourierCoeff 1 g n‖ * r ^ (n : ℤ)
        ≤ B₁ * Real.exp (-(Real.log r + 1) * n) * r ^ (n : ℤ) := by gcongr; exact_mod_cast h
      _ = B₁ * Real.exp (-1) ^ n := by
        rw [hrz, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf
  · refine (hgeo.mul_left B₂).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h := hB₂ (-n)
    calc ‖periodicFourierCoeff 1 g (-n : ℤ)‖ * r ^ (-n : ℤ)
        ≤ B₂ * Real.exp (-(Real.log r - 1) * (-n : ℤ)) * r ^ (-n : ℤ) := by gcongr
      _ = B₂ * Real.exp (-1) ^ n := by
        rw [hrz, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- **The Laurent expansion**: `g(w) = Σ_{n∈ℤ} c_n·(e^{2πiw})ⁿ` for every `w`. -/
theorem periodicLaurent_hasSum (hg : Differentiable ℂ g) (hper : ∀ w, g (w + 1) = g w)
    (w : ℂ) :
    HasSum (fun n : ℤ ↦ periodicFourierCoeff 1 g n * cexp (2 * π * I * w) ^ n) (g w) := by
  have h := hasSum_periodicFourier one_pos hg (by simpa using hper) w
  refine h.congr_fun fun n ↦ ?_
  rw [← Complex.exp_int_mul]
  push_cast
  ring_nf

end QSeries.Analytic
