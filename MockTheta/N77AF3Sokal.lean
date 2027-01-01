module

public import MockTheta.N77AF2P412c
public import QSeries.Borel.SokalSector
public import QSeries.Borel.Conj
import Mathlib.Tactic

/-!
# v290 Theorem 338 (2), (3) and Theorem 339 (1), given the Gevrey-1 bounds on the sectors

Setting of `MockTheta.N77AF2P412c`: cut plane `n77_af2_CP = ℂ ∖ iℝ_{≤0}`, `φ = n77_af2_phi τ`,
`I₊ = n77_af2_Ip`, `I₋ = n77_af2_Im`.

* `n77_af3_Gev φ₁ φ₂ F c`: uniform Gevrey-1 bounds
  `|F(τ) − Σ_{j<J} c_jτ^j| ≤ C·A^J·J!·|τ|^J` on `𝒮(φ₁, φ₂; 1/2)`;
* `n77_af3_disc`: for `0 < ψ < π` the Nevanlinna disc `D(ψ, R) = {Re(e^{iψ}/τ) > 1/R}` lies in the
  cut plane, in `|φ − ψ| < π/2` and in `|τ| < R`;
* `n77_af3_sokal`: Nevanlinna–Sokal (`QSeries.Borel.nevanlinna_sokal_sector`) for a function
  holomorphic on the cut plane with Gevrey-1 bounds on a sector containing the discs;
* Theorem 338 (2), (3) given Theorem 338 (1) (`n77_af3_T338`), Theorem 339 (1) given the
  Gevrey-1 bounds of `I₊` on `𝒮(δ, 235.5°; 1/2)`, `δ > 0`, which its proof derives from Lemmas
  P413, P414 (`n77_af3_T339_one`).
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Borel
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

/-- Uniform Gevrey-1 bounds on the sector `𝒮(φ₁, φ₂; 1/2)` of the cut plane. -/
def n77_af3_Gev (φ₁ φ₂ : ℝ) (F : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ C A : ℝ, ∀ τ ∈ n77_af2_CP, φ₁ ≤ n77_af2_phi τ → n77_af2_phi τ ≤ φ₂ → ‖τ‖ ≤ 1 / 2 →
    ∀ J : ℕ, 1 ≤ J →
      ‖F τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * A ^ J * J.factorial * ‖τ‖ ^ J

/-- `(2/√3)^{1/2}`. -/
def n77_af3_c : ℂ := ((√(2 / √3) : ℝ) : ℂ)

lemma n77_af3_c_ne : n77_af3_c ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

lemma n77_af3_ne_of_CP {τ : ℂ} (h : τ ∈ n77_af2_CP) : τ ≠ 0 :=
  norm_pos_iff.1 (n77_af2_CP_facts h).2.2.1

/-- The Nevanlinna disc `D(ψ, R)` for `0 < ψ < π`. -/
lemma n77_af3_disc {ψ R : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < π) (hR : 0 < R) {x : ℂ}
    (hx : cexp (-(ψ * I)) * x ∈ borelDisc R) :
    x ∈ n77_af2_CP ∧ |n77_af2_phi x - ψ| < π / 2 ∧ ‖x‖ < R := by
  have hpi := Real.pi_pos
  rw [mem_borelDisc_iff] at hx
  have hR' : 0 < 1 / R := by positivity
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
  have hinv : ∀ y : ℂ, (cexp (-(ψ * I)) * y)⁻¹ = cexp (ψ * I) * y⁻¹ := fun y ↦ by
    rw [mul_inv, ← Complex.exp_neg, neg_neg]
  have hCP : x ∈ n77_af2_CP := by
    change -I * x ∈ slitPlane
    rw [mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    have hre : x.re = 0 := by simpa using hc.2
    have him : x.im < 0 := by
      have h1 : x.im ≤ 0 := by simpa using hc.1
      rcases h1.lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.ext hre h) hx0
    have hxe : x = ((x.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [hinv, hxe] at hx
    have : (cexp (ψ * I) * (((x.im : ℝ) : ℂ) * I)⁻¹).re = Real.sin ψ / x.im := by
      rw [mul_inv, inv_I, ← ofReal_inv]
      rw [show cexp (ψ * I) * (((x.im)⁻¹ : ℝ) * -I) =
        ((x.im)⁻¹ : ℝ) * (-(I * cexp (ψ * I))) by ring, re_ofReal_mul]
      simp only [neg_re, mul_re, I_re, I_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      ring
    rw [this] at hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hψ0 hψ1
    have : Real.sin ψ / x.im < 0 := div_neg_of_pos_of_neg hs him
    linarith
  obtain ⟨h0, h1, hρ, he⟩ := n77_af2_CP_facts hCP
  set φ := n77_af2_phi x
  have hkey : (cexp (-(ψ * I)) * x)⁻¹ = ((‖x‖⁻¹ : ℝ) : ℂ) * cexp (((ψ - φ : ℝ) : ℂ) * I) := by
    rw [hinv]
    conv_lhs => rw [he]
    rw [mul_inv, ← Complex.exp_neg, ← ofReal_inv,
      show ((ψ - φ : ℝ) : ℂ) * I = ψ * I + -(φ * I) by push_cast; ring, Complex.exp_add]
    ring
  have hre : (cexp (-(ψ * I)) * x)⁻¹.re = Real.cos (ψ - φ) / ‖x‖ := by
    rw [hkey, re_ofReal_mul, exp_ofReal_mul_I_re]
    ring
  rw [hre] at hx
  have hc : ‖x‖ / R < Real.cos (ψ - φ) := by
    rw [lt_div_iff₀ hρ] at hx
    calc ‖x‖ / R = 1 / R * ‖x‖ := by ring
      _ < _ := hx
  have hcpos : 0 < Real.cos (ψ - φ) := lt_trans (by positivity) hc
  refine ⟨hCP, ?_, ?_⟩
  · rw [abs_lt]
    constructor
    · by_contra hn
      push Not at hn
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := ψ - φ) (by linarith) (by linarith)
      linarith
    · by_contra hn
      push Not at hn
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := φ - ψ) (by linarith) (by linarith)
      rw [show φ - ψ = -(ψ - φ) by ring, Real.cos_neg] at this
      linarith
  · have := Real.cos_le_one (ψ - φ)
    have h2 : ‖x‖ / R < 1 := lt_of_lt_of_le hc this
    rwa [div_lt_one hR] at h2

/-- **Nevanlinna–Sokal on the cut plane**: `F` holomorphic on `ℂ ∖ iℝ_{≤0}` with uniform Gevrey-1
bounds on `𝒮(φ₁, φ₂; 1/2)`, and a family `Θ ⊆ (0, π)` of directions with
`[ψ − π/2, ψ + π/2] ⊆ [φ₁, φ₂]`: one Borel transform `B`, holomorphic on the union of the strips,
equal to `Σ c_kξ^k/k!` near `0`, of exponential type `2`, with `F = 𝒮_ψ B` on `D(ψ, 1/2)`. -/
theorem n77_af3_sokal {F : ℂ → ℂ} {c : ℕ → ℂ} {φ₁ φ₂ : ℝ}
    (hF : DifferentiableOn ℂ F n77_af2_CP) (hG : n77_af3_Gev φ₁ φ₂ F c) {Θ : Set ℝ} {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hΘ : ∀ ψ ∈ Θ, 0 < ψ ∧ ψ < π ∧ φ₁ ≤ ψ - π / 2 ∧ ψ + π / 2 ≤ φ₂) :
    ∃ A σ : ℝ, 0 < σ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ c k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ θ ∈ Θ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' (1 / 2) * Real.exp (‖ξ‖ / (1 / 2))) ∧
      (∀ θ ∈ Θ, ∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc (1 / 2) → F x = borelSum θ B x) := by
  obtain ⟨C, A, hCA⟩ := hG
  set σ := |A| + 1 with hσ
  have hσ0 : 0 < σ := by positivity
  set A' := |C| + ‖c 0‖ + |C| * |A| with hA'
  have hmem : ∀ θ ∈ Θ, ∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc (1 / 2) →
      x ∈ n77_af2_CP ∧ φ₁ ≤ n77_af2_phi x ∧ n77_af2_phi x ≤ φ₂ ∧ ‖x‖ ≤ 1 / 2 := by
    intro θ hθ x hx
    obtain ⟨h0, h1, h2, h3⟩ := hΘ θ hθ
    obtain ⟨k1, k2, k3⟩ := n77_af3_disc h0 h1 (by norm_num) hx
    obtain ⟨a, b⟩ := abs_lt.1 k2
    exact ⟨k1, by linarith, by linarith, k3.le⟩
  refine ⟨A', σ, hσ0, nevanlinna_sokal_sector hθ₀ hσ0 (by norm_num) ?_ ?_⟩
  · intro θ hθ
    exact hF.mono fun x hx ↦ (hmem θ hθ x hx).1
  · intro θ hθ N x hx
    obtain ⟨k1, k2, k3, k4⟩ := hmem θ hθ x hx
    have hn0 : 0 ≤ ‖x‖ := norm_nonneg _
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 := hCA x k1 k2 k3 k4 1 le_rfl
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
        Nat.factorial_one, Nat.cast_one] at h1
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one]
      have e1 : C * A * ‖x‖ ≤ |C| * |A| := by
        calc C * A * ‖x‖ ≤ |C * A * ‖x‖| := le_abs_self _
          _ = |C| * |A| * ‖x‖ := by rw [abs_mul, abs_mul, abs_of_nonneg hn0]
          _ ≤ |C| * |A| * 1 := by
              apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = |C| * |A| := by ring
      have e2 := norm_le_norm_sub_add (F x) (c 0)
      rw [hA']
      nlinarith [abs_nonneg C]
    · have h1 := hCA x k1 k2 k3 k4 N hN
      refine h1.trans ?_
      have hf : (0 : ℝ) ≤ N.factorial * ‖x‖ ^ N := by positivity
      calc C * A ^ N * N.factorial * ‖x‖ ^ N = (C * A ^ N) * (N.factorial * ‖x‖ ^ N) := by ring
        _ ≤ (A' * σ ^ N) * (N.factorial * ‖x‖ ^ N) := by
            refine mul_le_mul_of_nonneg_right ?_ hf
            have e3 : |A| ^ N ≤ σ ^ N := pow_le_pow_left₀ (abs_nonneg A) (by rw [hσ]; linarith) N
            have e4 : |C| ≤ A' := by
              rw [hA']; nlinarith [abs_nonneg C, abs_nonneg A, norm_nonneg (c 0)]
            calc C * A ^ N ≤ |C * A ^ N| := le_abs_self _
              _ = |C| * |A| ^ N := by rw [abs_mul, abs_pow]
              _ ≤ A' * σ ^ N := mul_le_mul e4 e3 (by positivity) ((abs_nonneg C).trans e4)
        _ = A' * σ ^ N * N.factorial * ‖x‖ ^ N := by ring

/-! ### Theorem 338 -/

/-- The degree conversion `d° = d·π/180`. -/
def n77_af3_deg (d : ℝ) : ℝ := d * π / 180

/-- `F₋ = I₋/((2/√3)^{1/2}e^{−iV/(2τ)})`. -/
def n77_af3_Fm (τ : ℂ) : ℂ := n77_af2_Im τ / (n77_af3_c * cexp (-(I * Vcl) / (2 * τ)))

/-- `F₊ = I₊/((2/√3)^{1/2}e^{iV/(2τ)})`. -/
def n77_af3_Fp (τ : ℂ) : ℂ := n77_af2_Ip τ / (n77_af3_c * cexp (I * Vcl / (2 * τ)))

lemma n77_af3_Fm_diff : DifferentiableOn ℂ n77_af3_Fm n77_af2_CP := by
  intro τ h
  have h0 := n77_af3_ne_of_CP h
  refine (n77_af2_Im_diff τ h).div ?_ (mul_ne_zero n77_af3_c_ne (Complex.exp_ne_zero _))
  exact ((differentiableAt_const _).mul ((((differentiableAt_const _).div
    ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero two_ne_zero h0))).cexp)
    ).differentiableWithinAt

lemma n77_af3_Fp_diff : DifferentiableOn ℂ n77_af3_Fp n77_af2_CP := by
  intro τ h
  have h0 := n77_af3_ne_of_CP h
  refine (n77_af2_Ip_diff τ h).div ?_ (mul_ne_zero n77_af3_c_ne (Complex.exp_ne_zero _))
  exact ((differentiableAt_const _).mul ((((differentiableAt_const _).div
    ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero two_ne_zero h0))).cexp)
    ).differentiableWithinAt

/-- Theorem 338 (1) of v290 (the hypothesis of (2), (3)): uniform Gevrey-1 bounds for
`I₋/((2/√3)^{1/2}e^{−iV/(2τ)})` with the coefficients `conj β_j` on `𝒮(−88°, 268°; 1/2)`. -/
def n77_af3_T338one : Prop :=
  n77_af3_Gev (n77_af3_deg (-88)) (n77_af3_deg 268) n77_af3_Fm (fun j ↦ conj (V190.bP j))

/-- The continuation `J₁(τ) = conj I₋(τ̄)` of `J₁` to the reflected cut plane. -/
def n77_af3_J1 (τ : ℂ) : ℂ := conj (n77_af2_Im (conj τ))

lemma n77_af3_J1_eq {τ : ℂ} (h : 0 < τ.re) : n77_af3_J1 τ = n77_af1_J1 τ := by
  rw [n77_af3_J1, n77_af1_J1_conj, ((n77_af2_P412_three).2.2.2.2 (conj τ) (by simpa)).2.1]

lemma n77_af3_isOpen_union (Θ : Set ℝ) (ρ : ℝ) :
    IsOpen {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
  have : {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} =
      ⋃ θ ∈ Θ, {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by ext; simp
  rw [this]
  exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ ρ

/-- **Theorem 338 (2), (3)** of v290, given Theorem 338 (1): (2) there is one `B₋`, holomorphic
on the union of the strips of width `1/σ` around the rays `e^{iψ}ℝ_{≥0}`, `2° < ψ < 178°`, equal
to `Σ conj(β_j)ξ^j/j!` near `0`, with `|B₋(ξ)| ≤ K·e^{2|ξ|}` on the narrower strips (exponential
type `2`), such that `I₋ = 𝔖₋^{B,ψ}` on `D(ψ, 1/2)`; there `I₋ = K₋` when `Re τ > 0`.
(3) `B₊(ξ) = conj B₋(ξ̄)` is holomorphic on the reflected strips (`−178° < ψ < −2°`), equals
`Σ β_jξ^j/j!` near `0`, and `J₁ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`, with `J₁(τ) = conj I₋(τ̄)`
(`= e₁G(i) − o₁G(−i)` when `Re τ > 0`).

Scope: `I₋ = n77_af2_Im` (the continuation of Lemma P412 (3)), `K₋ = n76_Km`, `β_j = V190.bP j`,
`V = Vcl`; `𝔖₋^{B,ψ}(τ) = (2/√3)^{1/2}e^{−iV/(2τ)}·borelSum ψ B τ`; `D(ψ, 1/2)` is
`e^{−iψ}τ ∈ borelDisc (1/2)`; the strip width `1/σ` comes from the constants of Theorem 338 (1),
which is a hypothesis (it is Lemma P413 applied to the patches of Lemma P414).

[formalises: v290 Theorem 338 (2 and 3, given Theorem 338 part 1)] -/
theorem n77_af3_T338 (h1 : n77_af3_T338one) :
    ∃ A σ : ℝ, 0 < σ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ ψ ∈ Ioo (n77_af3_deg 2) (n77_af3_deg 178),
        cexp (-(ψ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹,
        HasSum (fun k ↦ conj (V190.bP k) * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ ψ ∈ Ioo (n77_af3_deg 2) (n77_af3_deg 178), ∀ ξ : ℂ,
        cexp (-(ψ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' (1 / 2) * Real.exp (2 * ‖ξ‖)) ∧
      (∀ ψ ∈ Ioo (n77_af3_deg 2) (n77_af3_deg 178), ∀ τ : ℂ,
        cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af2_Im τ = n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum ψ B τ ∧
        (0 < τ.re → n76_Km τ = n77_af2_Im τ)) ∧
      DifferentiableOn ℂ (borelConj B) {ξ : ℂ | ∃ ψ ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)),
        cexp (-(ψ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹,
        HasSum (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) (borelConj B ξ)) ∧
      (∀ σ' > σ, ∀ ψ ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)), ∀ ξ : ℂ,
        cexp (-(ψ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖borelConj B ξ‖ ≤ sokalConst A σ σ' (1 / 2) * Real.exp (2 * ‖ξ‖)) ∧
      (∀ ψ ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)), ∀ τ : ℂ,
        cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af3_J1 τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψ (borelConj B) τ ∧
        (0 < τ.re → n77_af1_J1 τ = n77_af3_J1 τ)) := by
  have hpi := Real.pi_pos
  set Θ := Ioo (n77_af3_deg 2) (n77_af3_deg 178)
  have hΘ : ∀ ψ ∈ Θ, 0 < ψ ∧ ψ < π ∧ n77_af3_deg (-88) ≤ ψ - π / 2 ∧
      ψ + π / 2 ≤ n77_af3_deg 268 := by
    intro ψ ⟨a, b⟩
    simp only [n77_af3_deg] at a b ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hθ₀ : π / 2 ∈ Θ := by
    simp only [Θ, n77_af3_deg, mem_Ioo]; constructor <;> linarith
  obtain ⟨A, σ, hσ, B, hBd, hBs, hBb, hBe⟩ := n77_af3_sokal n77_af3_Fm_diff h1 hθ₀ hΘ
  have hexp : ∀ ξ : ℂ, Real.exp (‖ξ‖ / (1 / 2)) = Real.exp (2 * ‖ξ‖) := fun ξ ↦ by
    congr 1; ring
  have hmain : ∀ ψ ∈ Θ, ∀ τ : ℂ, cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) →
      n77_af2_Im τ = n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum ψ B τ := by
    intro ψ hψ τ hτ
    have h := hBe ψ hψ τ hτ
    rw [← h, n77_af3_Fm]
    field_simp [n77_af3_c_ne, Complex.exp_ne_zero]
  -- the reflected directions
  have hrefl : ∀ ψ ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)), -ψ ∈ Θ := by
    intro ψ ⟨a, b⟩
    simp only [Θ, n77_af3_deg, mem_Ioo] at a b ⊢
    constructor <;> linarith
  refine ⟨A, σ, hσ, B, hBd, hBs, fun σ' hσ' ψ hψ ξ hξ ↦ (hBb σ' hσ' ψ hψ ξ hξ).trans_eq
    (by rw [hexp]), fun ψ hψ τ hτ ↦ ⟨hmain ψ hψ τ hτ, fun hre ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ((n77_af2_P412_three).2.2.2.2 τ hre).2.1.symm
  · refine (differentiableOn_borelConj (n77_af3_isOpen_union Θ σ⁻¹) hBd).mono ?_
    rintro ξ ⟨ψ, hψ, hξ⟩
    refine ⟨-ψ, hrefl ψ hψ, ?_⟩
    have := (conj_mem_rot_borelStrip (θ := ψ) (ρ := σ⁻¹) (ζ := ξ)).2 hξ
    simpa using this
  · intro ξ hξ
    have h := (hBs (conj ξ) (by simpa [mem_ball_zero_iff] using hξ)).mapL
      Complex.conjCLE.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, map_mul, map_pow,
      Complex.conj_conj, map_natCast] at h
    exact h
  · intro σ' hσ' ψ hψ ξ hξ
    have h' := (conj_mem_rot_borelStrip (θ := ψ) (ρ := σ'⁻¹) (ζ := ξ)).2 hξ
    have := hBb σ' hσ' (-ψ) (hrefl ψ hψ) (conj ξ) (by simpa using h')
    rw [borelConj, Complex.norm_conj, ← hexp]
    simpa using this
  · intro ψ hψ τ hτ
    have hd := (conj_mem_rot_borelDisc (θ := ψ) (R := 1 / 2) (z := τ)).2 hτ
    have h := hmain (-ψ) (hrefl ψ hψ) (conj τ) (by simpa using hd)
    refine ⟨?_, fun hre ↦ (n77_af3_J1_eq hre).symm⟩
    have hbs := borelSum_conj (-ψ) B τ
    rw [neg_neg] at hbs
    rw [n77_af3_J1, h, map_mul, map_mul, hbs, ← Complex.exp_conj]
    congr 2
    · simp [n77_af3_c, Complex.conj_ofReal]
    · congr 1
      simp [map_div₀, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      try ring

/-! ### Theorem 339 (1) -/

/-- The hypothesis of Theorem 339 (1): uniform Gevrey-1 bounds for `I₊/((2/√3)^{1/2}e^{iV/(2τ)})`
with the coefficients `β_j` on `𝒮(δ, 235.5°; 1/2)` for every `δ > 0` (the proof of the text
derives them from Lemma P413 on the patches of Lemma P414 (2), (3)). -/
def n77_af3_GevIp : Prop :=
  ∀ δ : ℝ, 0 < δ → n77_af3_Gev δ (n77_af3_deg 235.5) n77_af3_Fp V190.bP

/-- **Theorem 339 (1)** of v290, given the Gevrey-1 bounds of `I₊` on `𝒮(δ, 235.5°; 1/2)`: for
every `ψ ∈ (π/2, 145.5°)` the Borel transform `Σ β_jξ^j/j!` continues to a holomorphic `B` on a
strip around `e^{iψ}ℝ_{≥0}`, of exponential type `2`, and `I₊ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`; there
`I₊ = K₊ + iK₋` when `Re τ > 0`.

Scope: `I₊ = n77_af2_Ip`, `K± = n76_Kp, n76_Km`, `β_j = V190.bP j`, `V = Vcl`;
`𝔖₊^{B,ψ}(τ) = (2/√3)^{1/2}e^{iV/(2τ)}·borelSum ψ B τ`; the Gevrey bounds on the sectors
`𝒮(δ, 235.5°; 1/2)` (from Lemma P413 with Lemma P414 (2), (3) in the text) are the hypothesis.

[formalises: v290 Theorem 339 (1, given Lemma P413 and Lemma P414)] -/
theorem n77_af3_T339_one (hP : n77_af3_GevIp) {ψ : ℝ} (hψ0 : π / 2 < ψ)
    (hψ1 : ψ < n77_af3_deg 145.5) :
    ∃ A σ : ℝ, 0 < σ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | cexp (-(ψ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ ξ : ℂ, cexp (-(ψ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' (1 / 2) * Real.exp (2 * ‖ξ‖)) ∧
      (∀ τ : ℂ, cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af2_Ip τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψ B τ ∧
        (0 < τ.re → n76_Kp τ + I * n76_Km τ = n77_af2_Ip τ)) := by
  have hpi := Real.pi_pos
  have hδ : 0 < ψ - π / 2 := by linarith
  have hΘ : ∀ θ ∈ ({ψ} : Set ℝ), 0 < θ ∧ θ < π ∧ ψ - π / 2 ≤ θ - π / 2 ∧
      θ + π / 2 ≤ n77_af3_deg 235.5 := by
    intro θ hθ
    rw [mem_singleton_iff] at hθ
    subst hθ
    simp only [n77_af3_deg] at hψ1 ⊢
    refine ⟨by linarith, by linarith, le_rfl, by linarith⟩
  obtain ⟨A, σ, hσ, B, hBd, hBs, hBb, hBe⟩ :=
    n77_af3_sokal n77_af3_Fp_diff (hP _ hδ) (mem_singleton ψ) hΘ
  refine ⟨A, σ, hσ, B, hBd.mono fun ξ hξ ↦ ⟨ψ, mem_singleton ψ, hξ⟩, hBs,
    fun σ' hσ' ξ hξ ↦ (hBb σ' hσ' ψ (mem_singleton ψ) ξ hξ).trans_eq (by congr 2; ring),
    fun τ hτ ↦ ⟨?_, fun hre ↦ ((n77_af2_P412_three).2.2.2.2 τ hre).1.symm⟩⟩
  have h := hBe ψ (mem_singleton ψ) τ hτ
  rw [← h, n77_af3_Fp]
  field_simp [n77_af3_c_ne, Complex.exp_ne_zero]

end MockTheta.N77
