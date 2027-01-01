module

public import MockTheta.N77RDiv
public import MockTheta.N74AT158
public import MockTheta.N55DP160b
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

/-!
# v166 Theorem 158 whole

`N74AT158` proves the two error bounds of Theorem 158. Here the side remarks of §0 item 4:

* the factor `(−q)_{j−1} = O(t^{⌈(j−1)/2⌉})` at `q = −e^{−t}` (from Lemma P160 (b), `N55`);
* `Φ(2k) = α_k f₀ + β_k f₁ + γ_k` for every `k ∈ ℤ`, with Laurent polynomials `α_k, β_k, γ_k ∈
  ℤ[q, q⁻¹]` that do not depend on `q` (`n77_rr_laurent`, by Lemma P156 in both directions);
* the divergence of the full series over `j` of class `(1, 1, 2)` for every `0 < |q| < 1`
  (`N77RDiv.n77_rr_diverge`),

and the combining theorem `n77_rr_T158`.
-/

@[expose] public section

open Finset Filter Topology Complex QSeries.Analytic LaurentPolynomial

noncomputable section

namespace MockTheta.N77

/-- Evaluation of a Laurent polynomial with integer coefficients at `q ≠ 0`. -/
def n77_rr_ev (q : ℂ) (hq0 : q ≠ 0) : LaurentPolynomial ℤ →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 q hq0)

lemma n77_rr_ev_T (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) : n77_rr_ev q hq0 (T n) = q ^ n := by
  rw [n77_rr_ev, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- `Φ(2k) = α(q)·f₀ + β(q)·f₁ + γ(q)` with `α, β, γ ∈ ℤ[q, q⁻¹]` independent of `q`
(`f₀ = Φ(0) = u₀`, `f₁ = Φ(2) = u₁`). -/
def n77_rr_LaurentRep (k : ℤ) : Prop :=
  ∃ A B C : LaurentPolynomial ℤ, ∀ (q : ℂ) (hq0 : q ≠ 0), ‖q‖ < 1 →
    n77_rr_u q k = n77_rr_ev q hq0 A * n77_rr_u q 0 + n77_rr_ev q hq0 B * n77_rr_u q 1 +
      n77_rr_ev q hq0 C

lemma n77_rr_rep_fwd {k : ℤ} (h0 : n77_rr_LaurentRep k) (h1 : n77_rr_LaurentRep (k + 1)) :
    n77_rr_LaurentRep (k + 2) := by
  obtain ⟨A, B, C, hk⟩ := h0
  obtain ⟨A', B', C', hk'⟩ := h1
  refine ⟨T (-(k + 1)) * (A + A'), T (-(k + 1)) * (B + B'), T (-(k + 1)) * (C + C' - 2),
    fun q hq0 hq ↦ ?_⟩
  have hr := n77_rr_u_rec hq0 hq k
  have hi : q ^ (-(k + 1)) * q ^ (k + 1) = 1 := by
    rw [← zpow_add₀ hq0]; simp
  simp only [map_mul, map_add, map_sub, n77_rr_ev_T, map_ofNat]
  rw [hk q hq0 hq, hk' q hq0 hq] at hr
  linear_combination (-(q ^ (-(k + 1)))) * hr - n77_rr_u q (k + 2) * hi

lemma n77_rr_rep_bwd {k : ℤ} (h1 : n77_rr_LaurentRep (k + 1)) (h2 : n77_rr_LaurentRep (k + 2)) :
    n77_rr_LaurentRep k := by
  obtain ⟨A', B', C', hk'⟩ := h1
  obtain ⟨A, B, C, hk⟩ := h2
  refine ⟨T (k + 1) * A - A', T (k + 1) * B - B', 2 + T (k + 1) * C - C', fun q hq0 hq ↦ ?_⟩
  have hr := n77_rr_u_rec hq0 hq k
  simp only [map_mul, map_add, map_sub, n77_rr_ev_T, map_ofNat]
  rw [hk q hq0 hq, hk' q hq0 hq] at hr
  linear_combination hr

/-- **`Φ(e ∓ 2j)` is a combination of `f₀, f₁, 1`**: for every `k ∈ ℤ`,
`Φ(2k) = α_k(q)·f₀ + β_k(q)·f₁ + γ_k(q)` with Laurent polynomials `α_k, β_k, γ_k ∈ ℤ[q, q⁻¹]`
independent of `q`, for all `0 < |q| < 1`. -/
theorem n77_rr_laurent (k : ℤ) : n77_rr_LaurentRep k := by
  have r0 : n77_rr_LaurentRep 0 := ⟨1, 0, 0, fun q hq0 _ ↦ by simp⟩
  have r1 : n77_rr_LaurentRep 1 := ⟨0, 1, 0, fun q hq0 _ ↦ by simp⟩
  have hpos : ∀ n : ℕ, n77_rr_LaurentRep n ∧ n77_rr_LaurentRep (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using r0, by simpa using r1⟩
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := n77_rr_rep_fwd ih.1 ih.2
      push_cast; rwa [show (n : ℤ) + 1 + 1 = n + 2 by ring]
  have hneg : ∀ n : ℕ, n77_rr_LaurentRep (-n) ∧ n77_rr_LaurentRep (-n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using r0, by simpa using r1⟩
    | succ n ih =>
      have h := n77_rr_rep_bwd (k := -(n : ℤ) - 1) (by simpa using ih.1)
        (by rw [show -(n : ℤ) - 1 + 2 = -n + 1 by ring]; exact ih.2)
      refine ⟨by push_cast; rwa [show -((n : ℤ) + 1) = -n - 1 by ring], ?_⟩
      push_cast; rw [show -((n : ℤ) + 1) + 1 = -n by ring]; exact ih.1
  rcases le_total 0 k with h | h
  · have := (hpos k.toNat).1; rwa [Int.toNat_of_nonneg h] at this
  · have := (hneg (-k).toNat).1; rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this

/-- The functions of `N74` at `ζ = −1`: `Φ(2k) = n74_a_Phi (−1) t k = u_k` at `q = −e^{−t}`. -/
theorem n77_rr_Phi_eq (t : ℝ) (k : ℤ) :
    MockTheta.N74.n74_a_Phi (-1) t k = n77_rr_u (-1 * cexp (-t)) k := by
  have hq0 : (-1 * cexp (-t)) ≠ 0 := by simp [Complex.exp_ne_zero]
  unfold MockTheta.N74.n74_a_Phi n77_rr_u n77_rr_H
  refine tsum_congr fun n ↦ ?_
  rw [MockTheta.N74.n74_a_T, n77_rr_Ht, zpow_add₀ hq0, zpow_mul, zpow_natCast,
    show ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- `|(−q)_J| ≤ 2^J J! t^{⌈J/2⌉}` at `q = −e^{−t}`, in the notation of `N74`. -/
theorem n77_rr_poch_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ‖qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) J‖ ≤
      2 ^ J * J.factorial * t ^ ((J + 1) / 2) := by
  have e : (-1 * cexp (-t)) = -((Real.exp (-t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring
  rw [e]
  exact MockTheta.N55.n55d_P160_b_poch ht J

/-- **v166 Theorem 158.** Let `e = 2k ≥ 0` and `J ≥ 0`, `q = −e^{−t}`, `t → 0`.
(1) The error bounds: `𝔉_B(2r − 1, e) = −2Σ_{j=1}^{J}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j) +
O(t^{⌈J/2⌉−2}e^{π²/(60t)})` (`r ≥ 1`), and the sum of Theorem 157 cut after `j = J` has the
error `O(t^{⌈J/2⌉−3}e^{π²/(60t)})` (`n74_a_T158`).
(2) `(−q)_{j−1} = O(t^{⌈(j−1)/2⌉})`: `|(−q)_j| ≤ 2^j j! t^{⌈j/2⌉}` for all `j`.
(3) `Φ(e ∓ 2j)`, indeed `Φ(2k)` for every `k ∈ ℤ`, is `α f₀ + β f₁ + γ` with Laurent polynomials
`α, β, γ ∈ ℤ[q, q⁻¹]`, for all `0 < |q| < 1`; at `q = −e^{−t}` this is the `Φ` of (1).
(4) For the class `(1, 1, 2)` the full series `Σ_{j≥1}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)` diverges
for every `0 < |q| < 1` and `r ≥ 1`: its terms do not tend to `0`, it is not summable and its
partial sums do not converge.

Scope: (1) is `N74.n74_a_T158` (notation there: the text's `j` is `j + 1`); in (2) the text's
`j − 1` is `j`; in (3) and (4) `Φ(2k) = n77_rr_u q k = Σ_n q^{n²+kn}/(−q)_n` for general complex
`q`, identified with `n74_a_Phi` at `q = −e^{−t}`; `q = 0` is excluded (there `Φ(e − 2j)` has a
pole for `j > e/2`).
[formalises: v166 Theorem 158] -/
theorem n77_rr_T158 (k J : ℕ) :
    ((∀ r : ℕ, 1 ≤ r → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖MockTheta.N74.n74_a_FB (-1) t r k + 2 * ∑ j ∈ range J,
          qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) j *
          (-1 * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
            MockTheta.N74.n74_a_Phi (-1) t (k - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + 1) / 2) / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (∀ k₀ : ℤ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖MockTheta.N74.n74_a_FA (-1) t k₀ k - ∑ n ∈ range k₀.toNat,
          MockTheta.N74.n74_a_T (-1) t k n *
            MockTheta.N55.n55d_G (-1 * cexp (-t)) (-(-1 * cexp (-t)) ^ (k₀ - n)) -
        2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) j *
          (-1 * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
            MockTheta.N74.n74_a_Phige (-1) t k₀.toNat (k + (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + 1) / 2) / t ^ 3 * Real.exp (Real.pi ^ 2 / 60 / t))) ∧
    (∀ t : ℝ, 0 < t → ∀ j : ℕ, ‖qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) j‖ ≤
      2 ^ j * j.factorial * t ^ ((j + 1) / 2)) ∧
    (∀ k' : ℤ, n77_rr_LaurentRep k') ∧
    (∀ (t : ℝ) (k' : ℤ), MockTheta.N74.n74_a_Phi (-1) t k' = n77_rr_u (-1 * cexp (-t)) k') ∧
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ r : ℕ, 1 ≤ r →
      ¬ Tendsto (n77_rr_bt q r k) atTop (𝓝 0) ∧ ¬ Summable (n77_rr_bt q r k) ∧
        ¬ ∃ L, Tendsto (fun J ↦ ∑ j ∈ range J, n77_rr_bt q r k j) atTop (𝓝 L)) :=
  ⟨MockTheta.N74.n74_a_T158 k J, fun _ ht j ↦ n77_rr_poch_le ht j, n77_rr_laurent,
    n77_rr_Phi_eq, fun _ hq0 hq _ hr ↦ n77_rr_diverge hq0 hq hr k⟩

end MockTheta.N77
