module

public import MockTheta.N76BM102
public import MockTheta.N11Growth
public import MockTheta.N50C121
public import MockTheta.N56T288
import Mathlib.Tactic

/-!
# v254 Observation M102 (2) for `F` at `z = ζ`

`N76BM102.n76_m102` proves part 2 of Observation M102 for `F` under `c_X(a) ≠ 0`
(v257 Corollary 119 (b)). At `z = ζ = e^{2πi/X}` (`θ = 0`) the condition fails exactly when
`5 ∣ X` (v258 Observation M104, v259 Corollary 121 (3), `N50.n50_cor121_three`). There the
second-order saddle term takes over: v237 Theorem 249 (`N11.n11_t249`, with
`S′_{X−1}(1; ζ) ≠ 0` from v241 Theorem 258, `N11.n11_t258_b`) gives
`|F(ζ; ζe^{−s})| ~ C·s^{1/2}e^{π²/(60X²s)}` with `C > 0`, so `F` still grows exponentially.

* `n77_rr_m102_zeta`: for every odd `X` and every `a` with `e^{2πia} = ζ`, `F(z; ζe^{−s})` grows
  exponentially (`5 ∣ X` from Theorem 249, `5 ∤ X` from `c_X(1/X) ≠ 0`);
* `n77_rr_m102`: Observation M102 with part 2 for `F` given `c_X(a) ≠ 0` or `z = ζ`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N45 MockTheta.N47 MockTheta.N50 MockTheta.N53 MockTheta.N56
  MockTheta.N59 MockTheta.N76 MockTheta.N11 MockTheta.V231 MockTheta.Z2 MockTheta.T4
  MockTheta.N46

/-- `F(z; q)` of `N59` is `V231.Fz`. -/
lemma n77_rr_F_eq (X : ℕ) (a s : ℝ) :
    n59_F X a s = Fz (cexp (2 * π * I * a)) (n47_q0 X * cexp (-(s : ℂ))) := by
  unfold n59_F n21_F Fz
  refine tsum_congr fun n ↦ ?_
  have hp : qPochhammer (-((Real.exp (-s) : ℂ) * n47_q0 X)) ((Real.exp (-s) : ℂ) * n47_q0 X) n =
      pochN (n47_q0 X * cexp (-(s : ℂ))) n := by
    unfold qPochhammer pochN
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_exp]; push_cast; ring
  rw [hp, show ((Real.exp (-s) : ℂ) * n47_q0 X) = n47_q0 X * cexp (-(s : ℂ)) by
    rw [Complex.ofReal_exp]; push_cast; ring]
  ring

/-- A positive limit of `|f(s)|/(s^{1/2}e^{2c/s})` gives `|f(s)| ≥ e^{c/s}` for small `s`. -/
lemma n77_rr_growth_of_tendsto {f : ℝ → ℝ} {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun s ↦ f s / (√s * Real.exp (2 * c / s))) (𝓝[>] 0) (𝓝 L)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ f s := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), L / 2 < f s / (√s * Real.exp (2 * c / s)) :=
    h.eventually (lt_mem_nhds (by linarith))
  have hδ : (0 : ℝ) < (L * c / 2) ^ 2 := by positivity
  filter_upwards [h1, Ioo_mem_nhdsGT hδ] with s hs hsI
  obtain ⟨hs0, hsδ⟩ := hsI
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  have hE := Real.exp_pos (c / s)
  have hD : 0 < √s * Real.exp (2 * c / s) := by positivity
  rw [lt_div_iff₀ hD] at hs
  have hsq2 : √s ≤ L * c / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L * c / 2)]
    exact Real.sqrt_le_sqrt hsδ.le
  -- `(L/2)·√s·e^{c/s} ≥ (L/2)·√s·(c/s) = (Lc/2)/√s ≥ 1`
  have hx : c / s ≤ Real.exp (c / s) := by linarith [Real.add_one_le_exp (c / s)]
  have hss : √s * √s = s := Real.mul_self_sqrt hs0.le
  have h3 : 1 ≤ L / 2 * √s * (c / s) := by
    have hcs : c / s = c / √s / √s := by rw [div_div, hss]
    rw [hcs, show L / 2 * √s * (c / √s / √s) = (L * c / 2) / √s by field_simp]
    rw [le_div_iff₀ hsq]; linarith
  have h4 : 1 ≤ L / 2 * √s * Real.exp (c / s) :=
    h3.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have he : Real.exp (2 * c / s) = Real.exp (c / s) * Real.exp (c / s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he] at hs
  nlinarith

/-- **Observation M102 (2) for `F` at `z = ζ`.** For every odd `X` and real `a` with
`e^{2πia} = ζ = e^{2πi/X}`, `F(z; ζe^{−s})` grows exponentially: `|F| ≥ e^{c/s}` for small
`s > 0`, some `c > 0`. -/
theorem n77_rr_m102_zeta {X : ℕ} (hX : Odd X) {a : ℝ} (ha : cexp (2 * π * I * a) = n47_q0 X) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖ := by
  have hX0 : (X : ℝ) ≠ 0 := by have := hX.pos; positivity
  have hX0c : (X : ℂ) ≠ 0 := by exact_mod_cast hX0
  have hζ : n47_q0 X = cexp (2 * π * I * (((1 : ℕ) : ℂ) / (X : ℂ))) := by
    unfold n47_q0; congr 1; push_cast; ring
  by_cases h5 : 5 ∣ X
  · -- the second-order term: Theorem 249 of v237
    have hw : 0 < zf_wφ := by
      unfold zf_wφ
      have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    set y := zf_wφ ^ ((X : ℝ)⁻¹)
    have hy0 : 0 < y := Real.rpow_pos_of_pos hw _
    have hy : y ^ X = zf_wφ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le, inv_mul_cancel₀ hX0, Real.rpow_one]
    have hcop : (1 : ℕ).Coprime X := Nat.coprime_one_left X
    have h249 := (n11_t249 hX h5 hcop hζ (Or.inl rfl) hy0 hy).2.2.1.1
    have hS := (n11_t258_b hX h5 hcop hζ (Or.inl rfl)).1
    set L := √(π / (5 * X)) * t4_φ ^ ((X : ℝ)⁻¹) *
      ‖deriv (fun x ↦ zf_S (n47_q0 X) x (X - 1)) 1‖
    have hφ : 0 < t4_φ := by unfold t4_φ; positivity
    have hXp : (0 : ℝ) < X := by have := hX.pos; positivity
    have hL : 0 < L := by
      have h1 : 0 < √(π / (5 * X)) := Real.sqrt_pos.2 (by positivity)
      have h2 : 0 < t4_φ ^ ((X : ℝ)⁻¹) := Real.rpow_pos_of_pos hφ _
      have h3 : 0 < ‖deriv (fun x ↦ zf_S (n47_q0 X) x (X - 1)) 1‖ := norm_pos_iff.2 hS
      positivity
    set c := π ^ 2 / (120 * X ^ 2)
    have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    have h249' : Tendsto (fun s : ℝ ↦ ‖n59_F X a s‖ / (√s * Real.exp (2 * c / s))) (𝓝[>] 0)
        (𝓝 L) := by
      refine h249.congr fun s ↦ ?_
      rw [n77_rr_F_eq, ha, mul_comm (n47_q0 X)]
      congr 3
      simp only [c]; field_simp; ring
    exact n77_rr_growth_of_tendsto hc hL h249'
  · -- `c_X(1/X) ≠ 0`: Corollary 119 (b) through `n76_m102`
    have hFa : ∀ s, n59_F X a s = n59_F X (1 / X) s := fun s ↦ by
      rw [n77_rr_F_eq, n77_rr_F_eq, ha, hζ]
      congr 2; push_cast; ring
    have hth : n59_th X (1 / X) = 0 := by
      unfold n59_th
      rw [← Complex.exp_nat_mul, show (X : ℂ) * (2 * π * I * (((1 / X : ℝ)) : ℂ)) =
        ((1 : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp, Complex.exp_int_mul_two_pi_mul_I]
      simp
    have hcX : n56_cX (π / 18) X (1 / X) ≠ 0 := by
      have h3 := (n50_cor121_three hX (δ := π / 18) (by positivity)
        (by linarith [Real.pi_pos])).2.2.1
      have e : n56_cX (π / 18) X (1 / X) = n50_cX (π / 18) X (1 / X) := by
        unfold n56_cX n50_cX
        rw [show ((1 / X : ℝ) : ℂ) = ((n46_xX X : ℝ) : ℂ) by simp [n46_xX],
          ← Complex.exp_nat_mul, show (X : ℂ) * (2 * π * I * ((n46_xX X : ℝ) : ℂ)) =
            2 * π * ((n46_xX X : ℝ) : ℂ) * X * I by ring]
      rw [e]
      exact fun h ↦ h5 (h3.1 h)
    have hθ : |n59_th X (1 / X)| < n53_h_thetac := by
      rw [hth, abs_zero]; exact n53_h_thetac_spec.1.1
    obtain ⟨c, hc, hev⟩ := (n76_m102 hX (1 / X)).2.2 hθ |>.2.2 hcX
    exact ⟨c, hc, hev.mono fun s hs ↦ by rwa [hFa]⟩

/-- **v254 Observation M102** with part 2 for `F` under `c_X(a) ≠ 0` or `z = ζ`: the
statement of `N76.n76_m102`, whose `F`-clause of part 2 assumes `c_X(a) ≠ 0`, with the growth
of `F` added at `z = ζ = e^{2πi/X}` for every odd `X` (where `c_X(1/X) = 0` iff `5 ∣ X`).

Scope: notation of `N59G.lean` as in `n76_m102`; `z = ζ` is `e^{2πia} = n47_q0 X`. At `5 ∣ X`
the growth comes from v237 Theorem 249 (`|F| ~ C·s^{1/2}e^{π²/(60X²s)}`, `C > 0` by v241
Theorem 258), at `5 ∤ X` from `c_X(1/X) ≠ 0` (v259 Corollary 121 (3)). Not formalised: the
growth of `F` at other zeros of `c_X(a)` in `|θ| < θ_c` (none are known; v234 Observation M97).
[formalises: v254 Observation M102 (1, and 2 given c_X(a) ≠ 0 or z = ζ for F)] -/
theorem n77_rr_m102 {X : ℕ} (hX : Odd X) (a : ℝ) :
    (n53_h_thetac ∈ Ioo 0 π ∧ n50_p347_sigma n53_h_thetac = 0 ∧
      (∀ θ ∈ Icc 0 π, θ < n53_h_thetac → 0 < n50_p347_sigma θ) ∧
      (∀ θ ∈ Icc 0 π, n53_h_thetac < θ → n50_p347_sigma θ < 0) ∧
      n50_p347_sigma 0 = π ^ 2 / 120) ∧
    (n53_h_thetac < |n59_th X a| →
      Tendsto (n59_F X a) (𝓝[>] 0)
        (𝓝 (n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W1 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W2 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X)))) ∧
    (|n59_th X a| < n53_h_thetac →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W1 X a s‖) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W2 X a s‖) ∧
      (n56_cX (π / 18) X a ≠ 0 ∨ cexp (2 * π * I * a) = n47_q0 X →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖)) := by
  obtain ⟨h1, h2, h3⟩ := n76_m102 hX a
  refine ⟨h1, h2, fun hθ ↦ ?_⟩
  obtain ⟨hW1, hW2, hF⟩ := h3 hθ
  refine ⟨hW1, hW2, ?_⟩
  rintro (hc | hz)
  · exact hF hc
  · exact n77_rr_m102_zeta hX hz

end MockTheta.N77
