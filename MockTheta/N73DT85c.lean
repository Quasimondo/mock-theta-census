module

public import MockTheta.N73DCusp
public import MockTheta.N73DT85
public import MockTheta.N73BP28
public import MockTheta.N73BT54
import Mathlib.Tactic

/-!
# v84 Theorem 85 (c): boundedness at the cusp `1` against `W_{[½]}` selects `W`

By Theorem 53 of v67 (`n73b_theorem53`) every solution has free component `W₁ = W + E(Z)·s^h`.
If `W₁ − W_{[½]}` is bounded at the cusp `1`, then `E(Z)·s^h` is bounded there up to
`W_{[½]} − W = O(|w|^{1/2}e^{−7π·Im w/12})` (Theorem 85 (b)), while
`|s^h| ≥ ½e^{−π/6}|w|^{1/2}e^{5π·Im w/12}` (Lemma P28); so `E(Z) = O(e^{−5π·Im w/12})` and
`E = 0` (`n73d_E_zero_of_decay`). The same for `W_{[u/2]}`, since `W_{[u/2]} − W = −(W_{[½]} − W)`.
-/

@[expose] public section

open Complex Set Metric Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N65

/-- The decay step: a bound `|E(Z)·s^h| ≤ C + 5|w|^{1/2}e^{−7π·Im w/12}` at the cusp forces
`E = 0`. -/
lemma n73d_E_zero_of_sh_bound {E : ℂ → ℂ} (hE : Differentiable ℂ E) {c C : ℝ}
    (hb : ∀ w : ℂ, c ≤ w.im → 1 ≤ w.im → |w.re| ≤ 1 / 2 →
      ‖E (weberZ (1 - 1 / w)) * n65a_sh (1 - 1 / w)‖ ≤
        C + 5 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12))) : E = 0 := by
  refine n73d_E_zero_of_decay hE (Y₁ := max c 1) (K := 2 * Real.exp (π / 6) * (|C| + 5))
    (a := 5 * π / 12) (by positivity) fun w hw hre ↦ ?_
  have hc : c ≤ w.im := le_trans (le_max_left _ _) hw
  have h1 : 1 ≤ w.im := le_trans (le_max_right _ _) hw
  have hb' := hb w hc h1 hre
  have hL := (n73b_lemmaP28 h1).2.1
  set s := ‖w‖ ^ (1 / 2 : ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow (le_trans h1 ((Complex.abs_im_le_norm w).trans' (by
    rw [abs_of_pos (by linarith)]))) (by norm_num)
  set L := 1 / 2 * Real.exp (-(π / 6)) * s * Real.exp (5 * π * w.im / 12)
  have hLpos : 0 < L := by positivity
  set e := ‖E (weberZ (1 - 1 / w))‖
  have he0 : 0 ≤ e := norm_nonneg _
  have h7 : Real.exp (-(7 * π * w.im / 12)) ≤ 1 := Real.exp_le_one_iff.2 (by
    nlinarith [Real.pi_pos])
  have hprod : e * L ≤ (|C| + 5) * s := by
    calc e * L ≤ e * ‖n65a_sh (1 - 1 / w)‖ := mul_le_mul_of_nonneg_left hL he0
      _ = ‖E (weberZ (1 - 1 / w)) * n65a_sh (1 - 1 / w)‖ := (norm_mul _ _).symm
      _ ≤ C + 5 * s * Real.exp (-(7 * π * w.im / 12)) := hb'
      _ ≤ |C| * s + 5 * s * 1 := by
          gcongr
          · exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hs)
      _ = (|C| + 5) * s := by ring
  have hK : 2 * Real.exp (π / 6) * (|C| + 5) * Real.exp (-(5 * π / 12 * w.im)) * L =
      (|C| + 5) * s := by
    have e1 : Real.exp (π / 6) * Real.exp (-(π / 6)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(5 * π / 12 * w.im)) * Real.exp (5 * π * w.im / 12) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    simp only [L]
    linear_combination ((|C| + 5) * s * Real.exp (-(5 * π / 12 * w.im)) *
      Real.exp (5 * π * w.im / 12)) * e1 + ((|C| + 5) * s) * e2
  rw [← hK] at hprod
  exact le_of_mul_le_mul_right hprod hLpos

/-- **Theorem 85 (c)** (v84). Let `W₁` be holomorphic in `|R| < 1` and let `½𝔱V₋ + ½W₁V₊` solve
the continued law. If `W₁ − W_{[½]}` is bounded on `{Im w ≥ c, |Re w| ≤ 1}` for some `c`
(`R = e^{πiu}`, `u = 1 − 1/w`), then `W₁ = W`. The same holds with `W_{[u/2]}` in place of
`W_{[½]}`.

Scope: the continued law and `𝒢 = ½𝔱V₋ + ½W₁V₊` are as in `n73b_theorem53` (below the axis,
`τ = −u`, `R = e^{−πiτ}`; `n73b_G1 W₁`); `W_{[½]}`, `W_{[u/2]}` are `n26_t84_Wdir R (−1)`,
`n26_t84_Wdir R R`; `W₁ = W` is stated for `0 < |R| < 1`. Theorem 80 of v82 and Theorem 53 of
v67 enter as the proved `n20_theorem80` (through Theorem 85 (b)) and `n73b_theorem53`.
[formalises: v84 Theorem 85 (c)] -/
theorem n73d_theorem85_c (W₁ : ℂ → ℂ) (hW : DifferentiableOn ℂ W₁ (ball 0 1))
    (hlaw : ∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) :
    ((∃ c C : ℝ, ∀ w : ℂ, c ≤ w.im → |w.re| ≤ 1 →
        ‖W₁ (cexp (π * I * (1 - 1 / w))) - n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1)‖ ≤
          C) → ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R) ∧
    ((∃ c C : ℝ, ∀ w : ℂ, c ≤ w.im → |w.re| ≤ 1 →
        ‖W₁ (cexp (π * I * (1 - 1 / w))) -
          n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (cexp (π * I * (1 - 1 / w)))‖ ≤ C) →
      ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R) := by
  obtain ⟨E, hE, hWE⟩ := (n73b_theorem53 W₁ hW).1 hlaw
  have hWE' : ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R + E (weberZR R) * n18_sh R := by
    intro R hR0 hR
    obtain ⟨τ, hτ, rfl⟩ := n73b_R_surj hR0 hR
    exact hWE τ hτ
  obtain ⟨-, Y₀, hY₀, hcusp⟩ := n73d_theorem85_b_cusp
  -- the common step: a bound against `W + D` with `‖D − W‖` small gives `W₁ = W`
  have key : ∀ D : ℂ → ℂ, (∀ w : ℂ, Y₀ ≤ w.im →
      ‖D (cexp (π * I * (1 - 1 / w))) - n18_W (cexp (π * I * (1 - 1 / w)))‖ ≤
        5 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12))) →
      (∃ c C : ℝ, ∀ w : ℂ, c ≤ w.im → |w.re| ≤ 1 →
        ‖W₁ (cexp (π * I * (1 - 1 / w))) - D (cexp (π * I * (1 - 1 / w)))‖ ≤ C) →
      ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R := by
    rintro D hD ⟨c, C, hC⟩
    have hE0 : E = 0 := by
      refine n73d_E_zero_of_sh_bound hE (c := max c Y₀) (C := C) fun w hw h1 hre ↦ ?_
      have hw0 : 0 < w.im := by linarith
      have hu := n65a_im_cusp_pos hw0
      set R := cexp (π * I * (1 - 1 / w))
      have hR0 : R ≠ 0 := Complex.exp_ne_zero _
      have hR := n73b_norm_cexp hu
      have e1 : E (weberZ (1 - 1 / w)) * n65a_sh (1 - 1 / w) =
          (W₁ R - D R) + (D R - n18_W R) := by
        rw [(n65a_lemmaP25).2.2.2.1, ← n73b_sh_eq hu, hWE' R hR0 hR]; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact hC w (le_trans (le_max_left _ _) hw) (by linarith)
      · exact hD w (le_trans (le_max_right _ _) hw)
    intro R hR0 hR
    rw [hWE' R hR0 hR, hE0]; simp
  refine ⟨key (fun R ↦ n26_t84_Wdir R (-1)) fun w hw ↦ (hcusp w hw).2.2.1,
    key (fun R ↦ n26_t84_Wdir R R) fun w hw ↦ ?_⟩
  have hu := n65a_im_cusp_pos (lt_of_lt_of_le hY₀ hw)
  obtain ⟨i1, i2, -⟩ := n73d_theorem85_b_ident (Complex.exp_ne_zero _) (n73b_norm_cexp hu)
  rw [i2, norm_neg, ← i1]
  exact (hcusp w hw).2.2.1

/-- **Theorem 85** (v84), all parts. Let `Im u > 0`, `R = e^{πiu}`.
(a) For `λ₁ + λ₂ + λ₃ = 1`, `λ₁𝐠₋₁ + λ₂𝐠_R + λ₃𝐠_{−R}` solves the law of the pair iff `λ₁ = λ₂`,
and then its free component is `W − ¼λ₃·s^h`;
(b) `W_{[½]} − W = ¼Π⁶J_B = −(W_{[u/2]} − W)`, `W_{[½+u/2]} − W = −¼s^h`; at the cusp `1` the
first is `2p·s^h·(1 + O(p²))`, of size `|w|^{1/2}e^{−(7π/12)Im w}`, the second of size
`¼|w|^{1/2}e^{(5π/12)Im w}`;
(c) a solution `½𝔱V₋ + ½W₁V₊` with `W₁ − W_{[½]}` (or `W₁ − W_{[u/2]}`) bounded on
`{Im w ≥ c, |Re w| ≤ 1}` has `W₁ = W`.

Scope: as in `n73d_theorem85_a`, `n73d_theorem85_b_ident`, `n73d_theorem85_b_cusp` and
`n73d_theorem85_c` (sizes as explicit two-sided bounds, `1 + O(p²)` as `A − 1 = O(p²)`; the law
in (c) in the form of `n73b_theorem53`).
[formalises: v84 Theorem 85] -/
theorem n73d_theorem85 :
    (∀ u : ℂ, 0 < u.im → ∀ l1 l2 l3 : ℂ, l1 + l2 + l3 = 1 →
      (n27_N (-u) = n73d_gcomb l1 l2 l3 (cexp (π * I * u)) -
          n27_M (-u) (n73d_gcomb l1 l2 l3 (cexp (-(π * I) / u))) ↔ l1 = l2) ∧
      (l1 = l2 → ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
        n73d_gcomb l1 l2 l3 t = (1 / 2 * n20_frt t) • n20_Vm t +
          (1 / 2 * (n18_W t - l3 / 4 * n18_sh t)) • n20_Vp t)) ∧
    (∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
      n26_t84_Wdir t (-1) - n18_W t =
          qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4 ∧
        n26_t84_Wdir t t - n18_W t =
          -(qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4) ∧
        n26_t84_Wdir t (-t) - n18_W t = -(n18_sh t / 4)) ∧
    ((fun p ↦ n26_p53_A p - 1) =O[𝓝 0] (fun p : ℂ ↦ p ^ 2) ∧
      ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ w : ℂ, Y₀ ≤ w.im →
        n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) - n18_W (cexp (π * I * (1 - 1 / w))) =
            2 * cexp (π * I * w) * n18_sh (cexp (π * I * (1 - 1 / w))) *
              n26_p53_A (cexp (π * I * w)) ∧
        Real.exp (-(π / 6)) / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12)) ≤
            ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) -
              n18_W (cexp (π * I * (1 - 1 / w)))‖ ∧
        ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) -
            n18_W (cexp (π * I * (1 - 1 / w)))‖ ≤
          5 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12)) ∧
        Real.exp (-(π / 6)) / 8 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) ≤
            ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-cexp (π * I * (1 - 1 / w))) -
              n18_W (cexp (π * I * (1 - 1 / w)))‖ ∧
        ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-cexp (π * I * (1 - 1 / w))) -
              n18_W (cexp (π * I * (1 - 1 / w)))‖ ≤
            1 / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12)) ∧
    (∀ W₁ : ℂ → ℂ, DifferentiableOn ℂ W₁ (ball 0 1) →
      (∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) →
      ((∃ c C : ℝ, ∀ w : ℂ, c ≤ w.im → |w.re| ≤ 1 →
          ‖W₁ (cexp (π * I * (1 - 1 / w))) - n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1)‖ ≤
            C) → ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R) ∧
      ((∃ c C : ℝ, ∀ w : ℂ, c ≤ w.im → |w.re| ≤ 1 →
          ‖W₁ (cexp (π * I * (1 - 1 / w))) -
            n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (cexp (π * I * (1 - 1 / w)))‖ ≤ C) →
        ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R)) :=
  ⟨fun _ hu _ _ _ hl ↦ n73d_theorem85_a hu hl, fun _ ht0 ht ↦ n73d_theorem85_b_ident ht0 ht,
    n73d_theorem85_b_cusp, n73d_theorem85_c⟩

end MockTheta.N73
