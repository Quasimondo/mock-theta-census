module

public import MockTheta.N75SLem
public import MockTheta.N75ET194
public import MockTheta.N75AThm193
import Mathlib.Tactic

/-!
# v187 Theorem 194 without "given Theorem 184"

`f_e = Σ_{m,n≥0} (−1)^m q^{(m²+m)/2 − mn + (3n²+en)/2}/((−q)_m(−q)_n)` (`n75_fe`, `e = 2k − 1`)
is the function with two factors `1/(−q)` of the form `(1, −1, 3)`, `δ = 1`, `ε = e`,
`σ = −1`, `σ′ = 1` (`n75_fH`). This form is one of the seven of Lemma P173 (a) of v179, so
`S° < 0` (`n75_s_Sdeg_neg`) and Theorem 184 (`n75_p_thm184`) gives
`f_e(ζe^{−t}) → f^♭(ζ)`, and `f^♭(ζ)` is the finite double sum `φ` of `n75_e_phi`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55

lemma n75_s_fe_eq (k : ℤ) (q : ℂ) : n75_fe k q = n75_fH 1 1 (-1) 3 (2 * k - 1) (-1) 1 q := by
  unfold n75_fe n75_fH
  refine tsum_congr fun p ↦ ?_
  unfold n75_fterm n75_tH
  have e : n75_E 1 (-1) 3 1 (2 * k - 1) p.1 p.2 = n75_psE k p.1 p.2 := by
    unfold n75_E n75_psE
    simp only [one_mul, neg_mul]
    ring
  rw [e, one_pow, mul_one]

lemma n75_s_fflat_eq (ζ : ℂ) (M : ℕ) (k : ℤ) :
    n75_fflat 1 1 (-1) 3 (2 * k + 1) (-1) 1 ζ M = n75_e_phi ζ M k := by
  unfold n75_fflat n75_e_phi n75_cc
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have e1 : n75_E0 1 1 p.1 = 0 := by unfold n75_E0; simp
  have e2 : n75_E0 3 (2 * k + 1) p.2 = (p.2 : ℤ) ^ 2 - k * p.2 := by
    unfold n75_E0
    rw [show ((3 : ℤ) - 1) * (p.2 : ℤ) ^ 2 - (2 * k + 1 - 1) * p.2 =
      ((p.2 : ℤ) ^ 2 - k * p.2) * 2 by ring]
    simp
  rw [e1, e2, one_pow, mul_one]
  ring_nf

/-- **v187 Theorem 194** (the roots of even order), at a primitive root `ζ` of even order
`N = 2M`, `e = 2k + 1`, `P(i) = (−ζ; ζ)_i`, `Δ_e = 4(−1)^{M+(e−1)/2} P(M−1) Σ_{i<M} P(i)`:
`φ(ζ) = lim_{t→0+} f_e(ζe^{−t})` exists and equals the finite double sum `n75_e_phi`, and
(1) `φ = −Σ_{−M≤m<0} a_m V_e^{(m)} + Δ_e` (with `a_m`, `V_e^{(m)}` continued below `0` by their
recurrences); (2) the sum is `−4·Σ_{i<M} (−1)^i P(i) Σ_{n=1}^{i} c_n(−e)`; (3) `Δ_{−e} = −Δ_e`.

Scope: `f_e = n75_fe (k + 1)` (`e = 2k + 1`, every odd `e`; the text: `e = −1, 1, 3, 5`), the
rest as in `n75_thm194`; Theorem 184 of v179 is `n75_p_thm184` with `S° < 0` for the form
`(1, −1, 3)` from `n75_s_Sdeg_neg`. Hypotheses that differ: `a`, `V` are any functions
satisfying the recurrences on the indices used. Nothing else is left out.
[formalises: v187 Theorem 194] -/
theorem n75_s_thm194 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℤ) :
    Tendsto (fun t : ℝ ↦ n75_fe (k + 1) (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 (n75_e_phi ζ M k)) ∧
    (∀ a V : ℤ → ℂ, a 0 = 1 → (∀ m : ℤ, m ≤ 0 → a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) →
      V 0 = 1 → (∀ m : ℤ, -(M : ℤ) < m → m ≤ 0 → V m - V (m - 1) = 2 * n75_e_cz ζ k m) →
      n75_e_phi ζ M k = -∑ i ∈ range M, a (-1 - i) * V (-1 - i) + n75_e_Delta ζ M k) ∧
    n75_e_phi ζ M k = -4 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i *
      ∑ n ∈ Icc 1 i, n75_e_c ζ k n + n75_e_Delta ζ M k ∧
    n75_e_Delta ζ M (-k - 1) = -n75_e_Delta ζ M k := by
  refine ⟨?_, n75_thm194 hζ hM k⟩
  have hS := n75_s_Sdeg_neg (show ((1 : ℤ), (-1 : ℤ), (3 : ℤ)) ∈ n75_p_forms7 by decide)
  obtain ⟨-, hlim, -⟩ := (n75_p_thm184 hζ hM).1 1 1 (-1) 3 (2 * k + 1) (-1) 1 (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ⟨k, by ring⟩ (by norm_num)
    (by norm_num) hS
  rw [n75_s_fflat_eq] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [n75_s_fe_eq]
  congr 1
  ring

end MockTheta.N75
