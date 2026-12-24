module

public import MockTheta.N67AThm
public import MockTheta.N67CThm
public import QSeries.Borel.SokalSector
import Mathlib.Tactic

/-!
# v17 Theorems 4, 5 and v15 Theorem 2 on `−210° ≤ arg t ≤ 10°` with the coefficients of `Φ`

Notation of `MockTheta.N67AThm`; `aₖ = n67_c_phi k`, `a⁰ₖ = n67_c_phi0 k` are the coefficients of
`Φ` of v13 §1, equal to `ãₖ = n62_s_a k`, `ã⁰ₖ = n62_s_a0 k` by `N67.n67_c_a_eq`.

* `n67_a_thm4_whole`, `n67_a_thm2_whole`: Theorem 4 and Theorem 2 on the sector `𝕊` with `aₖ`;
* `n67_a_disc`: for `θ₀ ∈ [−120°, −80°]` the disc `Re(e^{iθ₀}/t) > 100` lies in the open sector
  `−210° < arg t < 10°`, `|t| < 0.01`, where `P·J` is holomorphic (`N33.n33_holo`);
* `n67_a_thm5`: **v17 Theorem 5**, (i) and (ii), by `QSeries.Borel.nevanlinna_sokal_sector`.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N54 MockTheta.N62
  MockTheta.N66

/-- **v17 Theorem 4** on the whole sector: there is `A` with
`|P·J − Σ_{k<K} aₖtᵏ| ≤ A·K!·(240|t|)ᴷ` for all `x ∈ 𝕊` and `K ≥ 0`, for `ψ₁*` and `ψ₀*`, with
the coefficients `aₖ` of `Φ` (v13 §1); moreover `aₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (and the same for
`a⁰ₖ`, `τ⁰ₙ`).

Scope: `𝕊 = n67_a_S` (`0 < |t| ≤ t₀ = 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`,
`J = n29_FJ (π/18) x` (for `Im x < 0` the kernel integral at `1/x`). The last claim is proved
directly (`n67_c_a_eq`), not by uniqueness of asymptotic expansions.
[formalises: v17 Theorem 4] -/
theorem n67_a_thm4_whole : (∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n67_a_S, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K) ∧
    ∀ k : ℕ, n67_c_phi k = n62_s_a k ∧ n67_c_phi0 k = n62_s_a0 k := by
  refine ⟨?_, fun k ↦ ⟨(n67_c_a_eq k).symm, (n67_c_a0_eq k).symm⟩⟩
  rw [← n67_c_ha, ← n67_c_ha0]; exact n67_a_thm4

/-- **v15 Theorem 2** on the whole sector with the coefficients of `Φ` (v13 §1): for every `K`
there is `C` with `|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` for all `x ∈ 𝕊`, for `ψ₁*` and `ψ₀*`.

Scope: `𝕊 = n67_a_S` (`|t| ≤ t₀ = 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`,
`J = n29_FJ (π/18) x`; the text excludes a wedge `|arg t + 90°| < ε` and gets `t₀` depending on
`ε`, `K`; here the wedge is included and `t₀ = 0.01` is fixed. A corollary of Theorem 4.
[formalises: v15 Theorem 2] -/
theorem n67_a_thm2_whole (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n67_a_S,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact n67_a_thm2 K

/-! ### Theorem 5 -/

/-- The directions `Θ = [−120°, −80°]` of Theorem 5. -/
def n67_a_Theta : Set ℝ := Icc (-(2 * π / 3)) (-(4 * π / 9))

/-- For `θ₀ ∈ [−120°, −80°]` and `Re(e^{iθ₀}/t) > 100`, `x = it/(2π)` has `0 < |x| < 1/(200π)`
and `−120° < arg x < 100°`. -/
lemma n67_a_disc {θ : ℝ} (hθ : θ ∈ n67_a_Theta) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc (1 / 100)) :
    n66_xt t ≠ 0 ∧ ‖n66_xt t‖ < 1 / (200 * π) ∧ -(2 * π / 3) < arg (n66_xt t) ∧
      arg (n66_xt t) < 5 * π / 9 := by
  have hpi := Real.pi_pos
  obtain ⟨hθ1, hθ2⟩ := hθ
  set w := cexp (-(θ * I)) * t with hw
  have hre : 100 < (w⁻¹).re := by simpa [borelDisc] using ht
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, inv_zero, zero_re] at hre; norm_num at hre
  have hwre : 0 < w.re := by
    rw [inv_re] at hre
    have hn : 0 < normSq w := normSq_pos.2 hw0
    by_contra h; push Not at h
    have : w.re / normSq w ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hn.le
    linarith
  have hwn : ‖w‖ < 1 / 100 := by
    have h1 : 100 < ‖w‖⁻¹ := by rw [← norm_inv]; exact hre.trans_le (re_le_norm _)
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [lt_inv_comm₀ (by norm_num) hpos] at h1; linarith
  have harw := abs_arg_lt_pi_div_two_iff.2 (Or.inl hwre)
  set ph := θ + π / 2 with hph
  have hx : n66_xt t = ((1 / (2 * π) : ℝ) : ℂ) * (cexp (ph * I) * w) := by
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have e1 : cexp (ph * I) = I * cexp (θ * I) := by
      rw [hph, ofReal_add, add_mul, Complex.exp_add, mul_comm I]
      congr 1
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    have e2 : cexp (θ * I) * cexp (-(θ * I)) = 1 := cexp_mul_I_mul_neg θ
    rw [e1, hw, show I * cexp (θ * I) * (cexp (-(θ * I)) * t) =
      I * t * (cexp (θ * I) * cexp (-(θ * I))) by ring, e2, n66_xt]
    push_cast; field_simp
  have he0 : cexp (ph * I) ≠ 0 := Complex.exp_ne_zero _
  have harg_e : arg (cexp (ph * I)) = ph := by
    rw [Complex.exp_mul_I]; exact arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
  have hsum : arg (cexp (ph * I)) + arg w ∈ Ioc (-π) π := by
    rw [harg_e]; have := abs_lt.1 harw; constructor <;> linarith
  have harg : arg (n66_xt t) = ph + arg w := by
    rw [hx, arg_real_mul _ (by positivity), arg_mul he0 hw0 hsum, harg_e]
  have hn : ‖n66_xt t‖ = ‖w‖ / (2 * π) := by
    rw [hx, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), Complex.norm_exp_ofReal_mul_I]; ring
  have ha := abs_lt.1 harw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx]; exact mul_ne_zero (by norm_num [hpi.ne']) (mul_ne_zero he0 hw0)
  · rw [hn, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [harg]; linarith
  · rw [harg]; linarith

lemma n67_a_disc_slit {θ : ℝ} (hθ : θ ∈ n67_a_Theta) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc (1 / 100)) : n66_xt t ∈ slitPlane := by
  obtain ⟨h0, -, -, h2⟩ := n67_a_disc hθ ht
  rw [mem_slitPlane_iff_arg]
  exact ⟨fun h ↦ by rw [h] at h2; linarith [Real.pi_pos], h0⟩

lemma n67_a_disc_d {θ : ℝ} (hθ : θ ∈ n67_a_Theta) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc (1 / 100)) :
    π / 18 < π / 2 - |arg (z9_b (n66_xt t))| := by
  obtain ⟨h0, -, h1, h2⟩ := n67_a_disc hθ ht
  have hpi := Real.pi_pos
  rw [n54_s_arg_b h0, abs_div, abs_two]
  have : |arg (n66_xt t)| < 2 * π / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

lemma n67_a_disc_S {θ : ℝ} (hθ : θ ∈ n67_a_Theta) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc (1 / 100)) : n66_xt t ∈ n67_a_S := by
  obtain ⟨h0, h1, h2, h3⟩ := n67_a_disc hθ ht
  exact ⟨h0, h1.le, h2.le, h3.le⟩

/-- `t ↦ P(x(t))·g(x(t))·J(x(t), u(x(t)))` is holomorphic on `Re(e^{iθ₀}/t) > 100`. -/
lemma n67_a_diff_PJ {θ : ℝ} (hθ : θ ∈ n67_a_Theta) {u g : ℂ → ℂ}
    (hu : ∀ x ∈ slitPlane, DifferentiableAt ℂ u x) (hg : ∀ x ∈ slitPlane, DifferentiableAt ℂ g x) :
    DifferentiableOn ℂ (fun t ↦ n33_P (n66_xt t) * g (n66_xt t) *
        n29_FJ (π / 18) (n66_xt t) (u (n66_xt t)))
      {t : ℂ | cexp (-(θ * I)) * t ∈ borelDisc (1 / 100)} := by
  intro t ht
  have hs := n67_a_disc_slit hθ ht
  have hP : DifferentiableAt ℂ (fun t ↦ n33_P (n66_xt t)) t :=
    (n33_differentiableAt_P hs).comp t (n66_diff_xt t)
  have hO : IsOpen (slitPlane ×ˢ (univ : Set ℂ)) := isOpen_slitPlane.prod isOpen_univ
  have hJ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) (n66_xt t, u (n66_xt t)) :=
    (n33_holo.2 _ ⟨hs, mem_univ _⟩).differentiableAt (hO.mem_nhds ⟨hs, mem_univ _⟩)
  have hq : DifferentiableAt ℂ (fun t ↦ (n66_xt t, u (n66_xt t))) t :=
    (n66_diff_xt t).prodMk ((hu _ hs).comp t (n66_diff_xt t))
  have hJ' : DifferentiableAt ℂ (fun t ↦ n33_FJ (n66_xt t) (u (n66_xt t))) t := by
    have := hJ.comp t hq; exact this
  have hg' : DifferentiableAt ℂ (fun t ↦ g (n66_xt t)) t := (hg _ hs).comp t (n66_diff_xt t)
  have h1 : DifferentiableAt ℂ (fun t ↦ n33_P (n66_xt t) * g (n66_xt t) *
      n33_FJ (n66_xt t) (u (n66_xt t))) t := (hP.mul hg').mul hJ'
  refine (h1.differentiableWithinAt).congr (fun t' ht' ↦ ?_) ?_
  · rw [(n33_eq (n67_a_disc_slit hθ ht') (by positivity) (n67_a_disc_d hθ ht') _).2]
  · rw [(n33_eq hs (by positivity) (n67_a_disc_d hθ ht) _).2]

/-- **v17 Theorem 5 (Borel summability)**: with `R = t₀ = 1/100` and `Σ₀ = {r·e^{iθ} : r ≥ 0,
−120° ≤ θ ≤ −80°}`, the Borel transforms `B(ξ) = Σ aₖξᵏ/k!`, `B⁰(ξ) = Σ a⁰ₖξᵏ/k!` of `Φ`, `Φ⁰`
(convergent on `|ξ| < 1/240`) continue holomorphically to `{ξ : dist(ξ, Σ₀) < 1/240}`, there is
`C` with `|B(ξ)|, |B⁰(ξ)| ≤ C·e^{|ξ|/R}` on `{dist(ξ, Σ₀) ≤ 1/241}` (i), and for every
`θ₀ ∈ [−120°, −80°]` and every `t = −2πix` with `Re(e^{iθ₀}/t) > 1/R`,
`P·J(1/(2b)) = 𝒮_{θ₀}[Φ](t)` and `P·q^{1/2}·J(b + 1/(2b)) = 𝒮_{θ₀}[Φ⁰](t)` (ii).

Scope: `δ = 10°`, `J = n29_FJ (π/18) x`, `aₖ` the coefficients of v13 (`n67_c_phi`,
`n67_c_phi0`); `dist(ξ, Σ₀) < ρ` is written `∃ θ, r ≥ 0` with `|ξ − r·e^{iθ}| < ρ`. The
Nevanlinna–Sokal theorem is the formalised `QSeries.Borel.nevanlinna_sokal_sector` (one `B` for
all directions, by the identity theorem), not a quoted result.
[formalises: v17 Theorem 5] -/
theorem n67_a_thm5 : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ n67_a_Theta, ∃ r : ℝ, 0 ≤ r ∧
      ‖ξ - r * cexp (θ * I)‖ < 1 / 240} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | ∃ θ ∈ n67_a_Theta, ∃ r : ℝ, 0 ≤ r ∧
      ‖ξ - r * cexp (θ * I)‖ < 1 / 240} ∧
    (∀ ξ ∈ ball (0 : ℂ) (1 / 240), HasSum (fun k ↦ n67_c_phi k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) (1 / 240), HasSum (fun k ↦ n67_c_phi0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    (∃ C : ℝ, ∀ ξ : ℂ, (∃ θ ∈ n67_a_Theta, ∃ r : ℝ, 0 ≤ r ∧ ‖ξ - r * cexp (θ * I)‖ ≤ 1 / 241) →
      ‖B ξ‖ ≤ C * Real.exp (‖ξ‖ / (1 / 100)) ∧ ‖B0 ξ‖ ≤ C * Real.exp (‖ξ‖ / (1 / 100))) ∧
    ∀ θ ∈ n67_a_Theta, ∀ x : ℂ, cexp (-(θ * I)) * n62_s_t x ∈ borelDisc (1 / 100) →
      n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) = borelSum θ B (n62_s_t x) ∧
      n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) =
        borelSum θ B0 (n62_s_t x) := by
  rw [← n67_c_ha, ← n67_c_ha0]
  obtain ⟨A, hA, hT⟩ := n67_a_thm4
  have hpi := Real.pi_pos
  have hθ₀ : -(2 * π / 3) ∈ n67_a_Theta := ⟨le_rfl, by linarith⟩
  have hbd : ∀ x ∈ slitPlane, DifferentiableAt ℂ z9_b x := fun x hx ↦ n33_differentiableAt_b hx
  have hb0 : ∀ x ∈ slitPlane, z9_b x ≠ 0 := fun x hx ↦
    MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  have hinv : ∀ x ∈ slitPlane, DifferentiableAt ℂ (fun x ↦ 1 / (2 * z9_b x)) x := fun x hx ↦
    ((((hbd x hx).const_mul 2).inv (mul_ne_zero two_ne_zero (hb0 x hx))).const_mul
      1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  have hf := fun θ (hθ : θ ∈ n67_a_Theta) ↦ n67_a_diff_PJ hθ (u := fun x ↦ 1 / (2 * z9_b x))
    (g := fun _ ↦ 1) hinv (fun _ _ ↦ differentiableAt_const _)
  have hf0 := fun θ (hθ : θ ∈ n67_a_Theta) ↦ n67_a_diff_PJ hθ
    (u := fun x ↦ z9_b x + 1 / (2 * z9_b x)) (g := fun x ↦ QSeries.Modular.qOf (x / 2))
    (fun x hx ↦ (hbd x hx).add (hinv x hx))
    (fun x _ ↦ by unfold QSeries.Modular.qOf; fun_prop)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := nevanlinna_sokal_sector (c := n62_s_a) (A := A)
    (σ := 240) (R := 1 / 100) hθ₀ (by norm_num) (by norm_num) hf (fun θ hθ N t ht ↦ by
      have h := (hT _ (n67_a_disc_S hθ ht) N).1
      rw [n66_t_xt, mul_pow] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
  obtain ⟨B0, hC1, hC2, hC3, hC4⟩ := nevanlinna_sokal_sector (c := n62_s_a0) (A := A)
    (σ := 240) (R := 1 / 100) hθ₀ (by norm_num) (by norm_num) hf0 (fun θ hθ N t ht ↦ by
      have h := (hT _ (n67_a_disc_S hθ ht) N).2
      rw [n66_t_xt, mul_pow] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
  have hset : ∀ ρ : ℝ, {ξ : ℂ | ∃ θ ∈ n67_a_Theta, ∃ r : ℝ, 0 ≤ r ∧
      ‖ξ - r * cexp (θ * I)‖ < ρ} =
      {ξ : ℂ | ∃ θ ∈ n67_a_Theta, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := fun ρ ↦ by
    ext ξ; simp only [mem_ofPred_eq, mem_rot_borelStrip_iff]
  have h240 : (240 : ℝ)⁻¹ = 1 / 240 := by norm_num
  refine ⟨B, B0, ?_, ?_, ?_, ?_, ⟨sokalConst A 240 (481 / 2) (1 / 100), fun ξ hξ ↦ ?_⟩,
    fun θ hθ x hx ↦ ?_⟩
  · rw [hset, ← h240]; exact hB1
  · rw [hset, ← h240]; exact hC1
  · rw [← h240]; exact hB2
  · rw [← h240]; exact hC2
  · obtain ⟨θ, hθ, r, hr, hlt⟩ := hξ
    have hm : cexp (-(θ * I)) * ξ ∈ borelStrip (481 / 2 : ℝ)⁻¹ :=
      (mem_rot_borelStrip_iff θ _ ξ).2 ⟨r, hr, hlt.trans_lt (by norm_num)⟩
    exact ⟨hB3 _ (by norm_num) θ hθ ξ hm, hC3 _ (by norm_num) θ hθ ξ hm⟩
  · have e1 := hB4 θ hθ _ hx
    have e2 := hC4 θ hθ _ hx
    rw [n66_xt_t, mul_one] at e1
    rw [n66_xt_t] at e2
    exact ⟨e1, e2⟩

end MockTheta.N67
