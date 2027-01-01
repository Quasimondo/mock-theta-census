module

public import MockTheta.N66CBound
public import MockTheta.N33EGlobal
public import QSeries.Borel.Sokal
import Mathlib.Tactic

/-!
# v15 Lemma 3′, Theorem 2, v17 Corollary R, Theorem 4 on `Re x > 0`, and v17 Theorem 5

Notation of `MockTheta.N62SDefs`; `n66_S` is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½`
(`−180° < arg t < 0°`, `|t| ≤ 0.01`), `δ = 10°`, `J = n29_FJ (π/18) x`, `P = n33_P x`, and
`ãₖ = n62_s_a k = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a0` for `ψ₀*`).

* `n66_lemma3` (v15 Lemma 3′): the uniform bound `|H| ≤ C·e^{−0.185|s|}` on `n66_S`
  (`n66_UB`: the cone by v16 §4, the wedge `30° ≤ |arg x| < 90°` by the product formulas);
* `n66_corR`, `n66_thm4`, `n66_thm2`: Corollary R, Theorem 4 (factorial bounds) and Theorem 2
  (the asymptotic expansion) on `n66_S`, from `N62.n62_s_thm4_gen`;
* `n66_thm5` (v17 Theorem 5, direction `θ₀ = −90°`): Theorem 4 on the discs
  `Re(1/(2πx)) > 1/R` and the Nevanlinna–Sokal theorem (`QSeries.Borel.nevanlinna_sokal_rotated`)
  give `P·J = 𝒮_{−90°}[Φ](t)`, with the Borel transform holomorphic on the strip of width
  `1/240` around `−i[0, ∞)` and exponentially bounded there.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N66

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N54 MockTheta.N62

lemma n66_CU_pos : 0 < n66_CU :=
  lt_max_of_lt_left (by positivity)

/-- **v15 Lemma 3′ (uniform bound)** on `Re x > 0`: there is `C` with
`|H(r·e^{−iγ})| ≤ C·e^{−0.185|r|}` for all `x ∈ n66_S` and all real `r` (`γ = arg x/2 + 10°`,
`|s| = |r|`).

Scope: the setting is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`),
`Φ_b` Faddeev's continuation `n29_Psi`, instead of the text's `−210° ≤ arg t ≤ 10°`; the bound
holds uniformly also near the real `x`-axis (v16 §4 there), so no `ε` is needed. The
intermediate bound `C·e^{ψ(ρ)/|t|}` appears in the proof (`n66_left`, `n66_right`) and is not
stated separately. Not formalised: the directions with `Re x ≤ 0`.
[formalises: v15 Lemma 3′ (for Re x > 0)] -/
theorem n66_lemma3 : ∃ C : ℝ, 0 < C ∧ n62_s_UB n66_S (π / 18) C (37 / 200) :=
  ⟨n66_CU, n66_CU_pos, n66_UB⟩

/-- **v17 Corollary R** on `Re x > 0`: there is `C₂` with `|P·J − Σ_{n<N} (−1)ⁿτₙ(t)| ≤ C₂e^{−νN}`
and the same for `P·q^{1/2}·J(b + 1/(2b))` and `τ⁰ₙ`, for all `x ∈ n66_S` and `N|t| ≤ c₁ = 0.04`.

Scope: the setting is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`,
`|t| ≤ 0.01`), `δ = 10°`, `J = n29_FJ (π/18) x`; the uniform bound is `n66_UB` (v16 §4 and v15
Lemma 3′). Not formalised: the directions with `Re x ≤ 0` of the text's `−210° ≤ arg t ≤ 10°`.
[formalises: v17 Corollary R (for Re x > 0)] -/
theorem n66_corR : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ n66_S, ∀ N : ℕ,
    N * ‖n62_s_t x‖ ≤ 1 / 25 →
      ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) *
            n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) := by
  set C := n66_CU
  have hC : 0 ≤ C := n66_CU_pos.le
  have hκ := n62_s_kappa_gt
  set C₂ := Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) +
    Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25))
  have h1 : 0 ≤ Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  have h2 : 0 ≤ Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  refine ⟨C₂, add_nonneg h1 h2, fun x hx N hN ↦ ?_⟩
  obtain ⟨h, ht⟩ := n66_S_adm hx
  have hE := (Real.exp_pos (-(n62_s_nu * N))).le
  constructor
  · refine (n62_s_corR_gen h (by linarith) (n66_UB x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_left h1)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)
  · refine (n62_s_corR0_gen h ht hκ (n66_UB x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_right h2)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)

/-- **v17 Theorem 4** on `Re x > 0`: there is `A` such that for all `x ∈ n66_S` and all `K ≥ 0`,
`|P·J − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240|t|)ᴷ`, for the `ψ₁*` and the `ψ₀*` integral.

Scope: the setting is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`,
`|t| ≤ 0.01`) instead of `−210° ≤ arg t ≤ 10°`, `δ = 10°`, `J = n29_FJ (π/18) x`. The
coefficients are `ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a`, `n62_s_a0`); the text's last claim
`ãₖ = aₖ` (the coefficients of `Φ` of v13) is not formalised, nor are the directions with
`Re x ≤ 0`.
[formalises: v17 Theorem 4 (for Re x > 0)] -/
theorem n66_thm4 : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n66_S, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K :=
  n62_s_thm4_gen (fun _ hx ↦ n66_S_adm hx) n62_s_kappa_gt n66_UB

/-- **v15 Theorem 2** on `Re x > 0`: for every `K` there is `C` with
`|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` for all `x ∈ n66_S`, for `ψ₁*` and `ψ₀*`.

Scope: the setting is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`,
`|t| ≤ t₀ = 0.01`), `δ = 10°`, `J = n29_FJ (π/18) x`; the text's sector is
`−210° ≤ arg t ≤ 10°` without the wedge `|arg t + 90°| < ε`, which is covered here as well.
The coefficients are `aₖ := ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (v17 §7 item 6), not those of v13. A
corollary of `n66_thm4` (the text proves it through the window, Lemma 4′, not formalised).
[formalises: v15 Theorem 2 (for Re x > 0, with aₖ := Σ (−1)ⁿ[tᵏ]τₙ)] -/
theorem n66_thm2 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n66_S,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  obtain ⟨A, hA, hT⟩ := n66_thm4
  refine ⟨A * K ! * 240 ^ K, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hT x hx K
  rw [mul_pow] at h1 h2
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩

/-! ### Theorem 5 -/

/-- `x(t) = it/(2π)`, the inverse of `t = −2πix`. -/
def n66_xt (t : ℂ) : ℂ := I * t / (2 * π)

/-- `P·J(1/(2b))` as a function of `x`. -/
def n66_PJ (x : ℂ) : ℂ := n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x))

/-- `P·q^{1/2}·J(b + 1/(2b))` as a function of `x`. -/
def n66_PJ0 (x : ℂ) : ℂ :=
  n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x))

lemma n66_t_xt (t : ℂ) : n62_s_t (n66_xt t) = t := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t, n66_xt]; field_simp; ring_nf; rw [I_sq]; ring

lemma n66_xt_t (x : ℂ) : n66_xt (n62_s_t x) = x := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t, n66_xt]; field_simp; ring_nf; rw [I_sq]; ring

lemma n66_rot (t : ℂ) : cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * t = 2 * π * n66_xt t := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show -(((-(π / 2) : ℝ) : ℂ) * I) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
    n66_xt]
  push_cast; field_simp; ring

/-- On the disc `Re(1/(2πx)) > 100`, `x ∈ n66_S`. -/
lemma n66_disc_S {x : ℂ} (hx : (2 * π * x : ℂ) ∈ borelDisc (1 / 100)) : x ∈ n66_S := by
  have hpi := Real.pi_pos
  simp only [borelDisc, mem_ofPred_eq, one_div_one_div] at hx
  have hpc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have e : (2 * π * x : ℂ)⁻¹ = ((1 / (2 * π) : ℝ) : ℂ) * x⁻¹ := by
    push_cast; rw [mul_inv]; field_simp
  rw [e, re_ofReal_mul] at hx
  have hinv : 200 * π ≤ (x⁻¹).re := by
    have : (1 / (2 * π)) * (x⁻¹).re * (2 * π) = (x⁻¹).re := by field_simp
    nlinarith
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, inv_zero, zero_re] at hinv; linarith
  have hn := norm_pos_iff.2 hx0
  refine ⟨hx0, ?_, ?_, ?_⟩
  · have h1 : (x⁻¹).re ≤ ‖x‖⁻¹ := (re_le_norm _).trans (by rw [norm_inv])
    rw [le_div_iff₀ (by positivity)]
    have : 200 * π ≤ ‖x‖⁻¹ := hinv.trans h1
    rw [le_inv_comm₀ (by positivity) hn] at this
    rw [div_eq_mul_inv, one_mul] at *
    calc ‖x‖ * (200 * π) ≤ (200 * π)⁻¹ * (200 * π) := by gcongr
      _ = 1 := by field_simp
  · have h := inv_re x
    have hns := Complex.normSq_pos.2 hx0
    rw [h] at hinv
    have : 0 < x.re / normSq x := by linarith [Real.pi_pos]
    exact (div_pos_iff_of_pos_right hns).1 this
  · linarith [Real.pi_gt_three]

lemma n66_S_slit {x : ℂ} (hx : x ∈ n66_S) : x ∈ slitPlane := Or.inl hx.2.2.1

lemma n66_S_d {x : ℂ} (hx : x ∈ n66_S) : π / 18 < π / 2 - |arg (z9_b x)| := by
  have hpi := Real.pi_pos
  have h1 : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hx.2.2.1)
  rw [n54_s_arg_b hx.1, abs_div, abs_two]; linarith

lemma n66_diff_xt : Differentiable ℂ n66_xt := fun _ ↦ by
  unfold n66_xt; fun_prop

/-- `t ↦ F(x(t), u(x(t)))` is holomorphic at `t` if `x(t) ∈ n66_S`, for `F = n33_FJ` and `u`
holomorphic on `Re x > 0`. -/
lemma n66_diffAt_comp {u : ℂ → ℂ} {t : ℂ} (hx : n66_xt t ∈ n66_S)
    (hu : DifferentiableAt ℂ u (n66_xt t)) :
    DifferentiableAt ℂ (fun t ↦ n33_P (n66_xt t) * n33_FJ (n66_xt t) (u (n66_xt t))) t := by
  have hs := n66_S_slit hx
  have hP : DifferentiableAt ℂ (fun t ↦ n33_P (n66_xt t)) t :=
    (n33_differentiableAt_P hs).comp t (n66_diff_xt t)
  have hO : IsOpen (slitPlane ×ˢ (univ : Set ℂ)) := isOpen_slitPlane.prod isOpen_univ
  have hJ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) (n66_xt t, u (n66_xt t)) :=
    (n33_holo.2 _ ⟨hs, mem_univ _⟩).differentiableAt (hO.mem_nhds ⟨hs, mem_univ _⟩)
  have hq : DifferentiableAt ℂ (fun t ↦ (n66_xt t, u (n66_xt t))) t :=
    (n66_diff_xt t).prodMk (hu.comp t (n66_diff_xt t))
  have h2 := hJ.comp t hq
  have e : (fun t ↦ n33_P (n66_xt t) * n33_FJ (n66_xt t) (u (n66_xt t))) =
      fun t ↦ n33_P (n66_xt t) *
        ((fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) ∘ fun t ↦ (n66_xt t, u (n66_xt t))) t := by
    funext t'; simp only [Function.comp_apply]
  rw [e]
  exact hP.mul h2

lemma n66_diff_PJ_gen {u : ℂ → ℂ} {g : ℂ → ℂ}
    (hu : ∀ x ∈ n66_S, DifferentiableAt ℂ u x) (hg : ∀ x ∈ n66_S, DifferentiableAt ℂ g x) :
    DifferentiableOn ℂ (fun t ↦ n33_P (n66_xt t) * g (n66_xt t) *
        n29_FJ (π / 18) (n66_xt t) (u (n66_xt t)))
      {t : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * t ∈ borelDisc (1 / 100)} := by
  intro t ht
  have hx : n66_xt t ∈ n66_S := by rw [mem_ofPred_eq, n66_rot] at ht; exact n66_disc_S ht
  have hg' : DifferentiableAt ℂ (fun t ↦ g (n66_xt t)) t := (hg _ hx).comp t (n66_diff_xt t)
  have h1 : DifferentiableAt ℂ (fun t ↦ n33_P (n66_xt t) * n33_FJ (n66_xt t) (u (n66_xt t)) *
      g (n66_xt t)) t := (n66_diffAt_comp hx (hu _ hx)).mul hg'
  refine (h1.differentiableWithinAt).congr (fun t' ht' ↦ ?_) ?_
  · have hx' : n66_xt t' ∈ n66_S := by
      rw [mem_ofPred_eq, n66_rot] at ht'; exact n66_disc_S ht'
    rw [(n33_eq (n66_S_slit hx') (by positivity) (n66_S_d hx') _).2]
    ring
  · rw [(n33_eq (n66_S_slit hx) (by positivity) (n66_S_d hx) _).2]
    ring

lemma n66_diffAt_b {x : ℂ} (hx : x ∈ n66_S) : DifferentiableAt ℂ z9_b x :=
  n29_differentiableAt_b hx.2.2.1

lemma n66_b_ne {x : ℂ} (hx : x ∈ n66_S) : z9_b x ≠ 0 := n29_b_ne hx.2.2.1

/-- **v17 Theorem 5 in the direction `θ₀ = −90°`**: with `R = 1/100` there are functions `B`,
`B⁰`, the Borel transforms of `Σ ãₖtᵏ` and `Σ ã⁰ₖtᵏ` (`B(ξ) = Σ ãₖξᵏ/k!` on `|ξ| < 1/240`),
holomorphic on the strip `{ξ : dist(iξ, [0, ∞)) < 1/240}` around the ray `−i[0, ∞)`,
bounded there by `K·e^{|ξ|/R}` on every narrower strip, such that
`P·J(1/(2b)) = 𝒮_{−90°}[Φ](t) = (1/t)∫₀^{−i∞} e^{−ξ/t}B(ξ) dξ` and
`P·q^{1/2}·J(b + 1/(2b)) = 𝒮_{−90°}[Φ⁰](t)` for every `x` with `Re(1/(2πx)) > 1/R`
(`t = −2πix`, so `Re(e^{iθ₀}/t) > 1/R` with `θ₀ = −90°`).

Scope: one direction `θ₀ = −90°` (the disc `Re(i/t) > 1/R` is the part of the half-plane
`Re x > 0` near `0`), `δ = 10°`, `J = n29_FJ (π/18) x`; the coefficients are `ãₖ`, `ã⁰ₖ`
(`n62_s_a`, `n62_s_a0`), and the Nevanlinna–Sokal theorem is the formalised
`QSeries.Borel.nevanlinna_sokal_rotated`. Not formalised: the directions
`θ₀ ∈ [−120°, −80°] \ {−90°}` and hence (i) on the sector `Σ₀`, which need Theorem 4 for
`Re x ≤ 0`; the identification `ãₖ = aₖ` with the coefficients of v13.
[formalises: v17 Theorem 5 (θ₀ = −90°)] -/
theorem n66_thm5 : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n62_s_a k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    (∀ σ' > (240 : ℝ), ∃ K : ℝ, ∀ ξ : ℂ,
      cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ K * Real.exp (‖ξ‖ / (1 / 100)) ∧ ‖B0 ξ‖ ≤ K * Real.exp (‖ξ‖ / (1 / 100))) ∧
    ∀ x : ℂ, (2 * π * x : ℂ) ∈ borelDisc (1 / 100) →
      n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) = borelSum (-(π / 2)) B (n62_s_t x) ∧
      n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) =
        borelSum (-(π / 2)) B0 (n62_s_t x) := by
  obtain ⟨A, hA, hT⟩ := n66_thm4
  have hS : ∀ t : ℂ, cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * t ∈ borelDisc (1 / 100) →
      n66_xt t ∈ n66_S := fun t ht ↦ by rw [n66_rot] at ht; exact n66_disc_S ht
  -- the two functions of `t`
  have hf : DifferentiableOn ℂ (fun t ↦ n33_P (n66_xt t) * 1 *
      n29_FJ (π / 18) (n66_xt t) (1 / (2 * z9_b (n66_xt t))))
      {t : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * t ∈ borelDisc (1 / 100)} :=
    n66_diff_PJ_gen (u := fun x ↦ 1 / (2 * z9_b x)) (g := fun _ ↦ 1)
      (fun x hx ↦ ((n66_diffAt_b hx).const_mul 2).inv
        (mul_ne_zero two_ne_zero (n66_b_ne hx)) |>.const_mul 1 |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv]))
      (fun _ _ ↦ differentiableAt_const _)
  have hf0 : DifferentiableOn ℂ (fun t ↦ n33_P (n66_xt t) * QSeries.Modular.qOf (n66_xt t / 2) *
      n29_FJ (π / 18) (n66_xt t) (z9_b (n66_xt t) + 1 / (2 * z9_b (n66_xt t))))
      {t : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * t ∈ borelDisc (1 / 100)} :=
    n66_diff_PJ_gen (u := fun x ↦ z9_b x + 1 / (2 * z9_b x))
      (g := fun x ↦ QSeries.Modular.qOf (x / 2))
      (fun x hx ↦ (n66_diffAt_b hx).add (((n66_diffAt_b hx).const_mul 2).inv
        (mul_ne_zero two_ne_zero (n66_b_ne hx)) |>.const_mul 1 |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])))
      (fun x _ ↦ by unfold QSeries.Modular.qOf; fun_prop)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := nevanlinna_sokal_rotated (c := n62_s_a) (A := A)
    (σ := 240) (R := 1 / 100) (-(π / 2)) (by norm_num) (by norm_num) hf (fun N t ht ↦ by
      have h := (hT _ (hS t ht) N).1
      rw [n66_t_xt, mul_pow] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
  obtain ⟨B0, hC1, hC2, hC3, hC4⟩ := nevanlinna_sokal_rotated (c := n62_s_a0) (A := A)
    (σ := 240) (R := 1 / 100) (-(π / 2)) (by norm_num) (by norm_num) hf0 (fun N t ht ↦ by
      have h := (hT _ (hS t ht) N).2
      rw [n66_t_xt, mul_pow] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
  refine ⟨B, B0, hB1, hC1, hB2, hC2, fun σ' hσ' ↦ ⟨sokalConst A 240 σ' (1 / 100),
    fun ξ hξ ↦ ⟨hB3 σ' hσ' ξ hξ, hC3 σ' hσ' ξ hξ⟩⟩, fun x hx ↦ ?_⟩
  have hx' : cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * n62_s_t x ∈ borelDisc (1 / 100) := by
    rw [n66_rot, n66_xt_t]; exact hx
  have e1 := hB4 _ hx'
  have e2 := hC4 _ hx'
  rw [n66_xt_t, mul_one] at e1
  rw [n66_xt_t] at e2
  exact ⟨e1, e2⟩

end MockTheta.N66
