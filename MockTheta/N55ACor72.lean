module

public import MockTheta.LemmaP237e
import Mathlib.Tactic

/-!
# v209 Corollary 72 (a) and v204 Observation M82: the S-law with `Φ` on both sides

For an even class `a = (α/(2p), β/(2p′))` with `β` odd and `b = (1/(4p), 1/(4p′))`:
`Φ_{a,b}(−1/τ) = (e(B(a, b))/√(4pp′))·Σ_{a′} Φ_{a′,a}(τ)`, the sum over the `4pp′` odd classes
`a′ = −b + (j/(2p), l/(2p′))`, with Zwegers' `Φ` (not `Φ̂`) on both sides.

Proof as in the text: the S-law of `Φ̂` (`ZwegersS.Phihat_S`, the formula (S)), `Φ̂_{a,b} = Φ_{a,b}`
(Lemma P237 (e), `V209.Phihat_eq_Phi` with `V209.crit_ev`), and for the odd classes
`Φ̂_{a′,a} = e(B(a′, a))·Φ̂_{a′,0} = e(B(a′, a))·Φ_{a′,0} = Φ_{a′,a}`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N55

open MockTheta.ZwegersS MockTheta.V209

variable {k : ℕ}

/-- `Φ_{x,b+μ} = e(B(x, μ))·Φ_{x,b}` for `μ ∈ A⁻¹ℤ²`. -/
lemma n55_Phi_shift_snd (x b : ℝ × ℝ) (α β : ℤ) (τ : ℂ) :
    Phi k x (b + ((α : ℝ) / N1 k, (β : ℝ) / N2 k)) τ =
      cexp (2 * π * I * BB k x ((α : ℝ) / N1 k, (β : ℝ) / N2 k)) * Phi k x b τ := by
  simp only [Phi]
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨z, hz⟩ := B_int_dual (k := k) α β n
  have hB : BB k (pt x n) (b + ((α : ℝ) / N1 k, (β : ℝ) / N2 k)) =
      BB k (pt x n) b + BB k x ((α : ℝ) / N1 k, (β : ℝ) / N2 k) + z := by
    rw [← hz]; simp only [Bf, pt, Prod.fst_add, Prod.snd_add]; ring
  have hz' : cexp (2 * π * I * (z : ℝ)) = 1 := by
    rw [show (2 * π * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hB]
  push_cast
  rw [show 2 * π * I * ((BB k (pt x n) b : ℂ) + (BB k x ((α : ℝ) / N1 k, (β : ℝ) / N2 k) : ℂ) +
      (z : ℂ)) = 2 * π * I * (BB k (pt x n) b : ℂ) +
      2 * π * I * (BB k x ((α : ℝ) / N1 k, (β : ℝ) / N2 k) : ℂ) + 2 * π * I * (z : ℂ) by ring,
    Complex.exp_add, Complex.exp_add]
  have hz'' : cexp (2 * π * I * (z : ℂ)) = 1 := by exact_mod_cast hz'
  rw [hz'']
  ring

/-- `Φ̂_{a′,0} = Φ_{a′,0}` for the odd classes `a′ = −b + (j/(2p), l/(2p′))`. -/
lemma n55_Ph_yc_zero {τ : ℂ} (hτ : 0 < τ.im) (j : Fin (N1 k)) (l : Fin (N2 k)) :
    Ph (hypPath k) (yc k j l) 0 τ = Phi k (yc k j l) 0 τ := by
  rw [yc_eq]
  have hj : Odd (2 * ((j : ℕ) : ℤ) - 1) := ⟨(j : ℕ) - 1, by ring⟩
  have hl : Odd (2 * ((l : ℕ) : ℤ) - 1) := ⟨(l : ℕ) - 1, by ring⟩
  have hs : star' (od k (2 * ((j : ℕ) : ℤ) - 1) (2 * ((l : ℕ) : ℤ) - 1)) =
      od k (-(2 * ((j : ℕ) : ℤ) - 1)) (2 * ((l : ℕ) : ℤ) - 1) := (od_neg_fst _ _).symm
  refine Phihat_eq_Phi hτ _ 0 (crit_od _ _ hj hl _ ⟨(0, 0), sig_zero, BB_zero' _⟩) ?_
  rw [hs, star'_zero]
  exact crit_od _ _ hj.neg hl _ ⟨(0, 0), sig_zero, BB_zero' _⟩

/-- **Corollary 72 (a)** of v209 (Observation M82 of v204).

[formalises: v209 Corollary 72 (a)]

Scope: for every `k ≥ 0` (the text: `k ≥ 1`), every integer `α` (the text: `α` even) and odd `β`,
`τ` in the upper half-plane; `Φ = V209.Phi` is Zwegers' `Φ_{x,b}` for `A = diag(2p, −2p′)`
(`N1 = 2p`, `N2 = 2p′`, so `√(N1·N2) = √(4pp′)`) as the series
`√v·Σ_r w(r)e(Q(r)u + B(r, b))K₀(2π|Q(r)|v)` with the weight `½` on the edges; the odd classes are
`yc k j l = −b + (j/(2p), l/(2p′))`, `0 ≤ j < 2p`, `0 ≤ l < 2p′`. Not formalised: part (b). -/
theorem n55_corollary72_a (α β : ℤ) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    Phi k (ev k α β) (b0 k) (-1 / τ) =
      cexp (2 * π * I * BB k (ev k α β) (b0 k)) / (√((N1 k : ℝ) * N2 k) : ℂ) *
        ∑ j : Fin (N1 k), ∑ l : Fin (N2 k), Phi k (yc k j l) (ev k α β) τ := by
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; have := hτ; positivity
  have h1 : Ph (hypPath k) (ev k α β) (b0 k) (-1 / τ) = Phi k (ev k α β) (b0 k) (-1 / τ) := by
    refine Phihat_eq_Phi hτ' _ _ (crit_ev α β hβ _ ⟨(-1, 1), sig_b0, -(α + β), ?_⟩) ?_
    · simp only [Bf, ev, N1_eq, N2_eq]; push_cast
      field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring
    · rw [star_ev]
      exact crit_ev (-α) β hβ _ ⟨(0, 0), sig_star_b0, BB_zero' _⟩
  rw [← h1, Ph, Phihat_S (N1 k) (N2 k) (hypPath k).cont (hypPath k).onQ _ _ τ hτ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsh := Phihat_shift_snd (N1 k) (N2 k) (hypPath k).c (-(hypPath k).T) (hypPath k).T
    (yc k j l) 0 _ (B_int_dual' α β) τ
  rw [zero_add] at hsh
  change Phihat _ _ _ _ _ (yc k j l) (ev k α β) τ = _
  have hP := n55_Phi_shift_snd (k := k) (yc k j l) 0 α β τ
  rw [zero_add] at hP
  rw [ev, hsh, hP]
  congr 1
  exact n55_Ph_yc_zero hτ j l

/-- **Observation M82** of v204: `Φ_{a,b}(−1/τ) = (e(B(a, b))/√(4pp′))·Σ_{a′} Φ_{a′,a}(τ)`.

[formalises: v204 Observation M82]

Scope: as in `n55_corollary72_a` (which it is): every `k`, every integer `α` and odd `β` (the
text: the pairs `(α, β)` of v204, verified there for `k = 1, 2, 3`), `τ` in the upper half-plane;
the weight `½` on the edges is part of `w` in `V209.Phi`. -/
theorem n55_obsM82 (α β : ℤ) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    Phi k (ev k α β) (b0 k) (-1 / τ) =
      cexp (2 * π * I * BB k (ev k α β) (b0 k)) / (√((N1 k : ℝ) * N2 k) : ℂ) *
        ∑ j : Fin (N1 k), ∑ l : Fin (N2 k), Phi k (yc k j l) (ev k α β) τ :=
  n55_corollary72_a α β hβ τ hτ

end MockTheta.N55
