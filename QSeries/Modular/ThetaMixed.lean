module

public import QSeries.Modular.ThetaQuotient
public import QSeries.Modular.ThetaCusp
public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# Theta functions at several scalings: multipliers on `Γ(N)`, bounds at the cusps

* `Gamma_le_of_dvd`: `Γ(N) ≤ Γ(M)` for `M ∣ N`;
* `exists_thetaChar_scaled_Gamma`: for `γ ∈ Γ(2ML²)` there is one `ζ` with `ζ⁸ = 1` and
  `Θ_{(r/L, s/L)}(M·γτ) = ζ (cτ + d)^{1/2} Θ_{(r/L, s/L)}(Mτ)` for all `r, s ∈ ℤ`;
* `exists_eta_sq_transform`: `η(γτ)² = κ² (cτ + d) η(τ)²` with `κ²⁴ = 1`;
* `norm_thetaChar_scaled_le`: `‖Θ_{(c, d)}(B·γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2}` for `Im τ ≥ B`;
* `norm_eta_sq_smul_ge`: `‖η(γτ)²‖ ≥ e^{−4} e^{−π Im τ/6} ‖cτ + d‖` for `Im τ ≥ 1`;
* `exists_finiteIndex_invariant`: a function with `f(γx) = ζ_γ f(x)`, `ζ_γⁿ = 1`, for all `γ` in
  a subgroup `Γ₀` of finite index is invariant under a subgroup `Γ ≤ Γ₀` of finite index.

A quotient of theta functions at different scalings `M₁, M₂, …` of total weight `0` therefore
transforms on `Γ(N)` with a root of unity: the factors `(cτ + d)^{1/2}` cancel, the roots `ζ`
of the different scalings do not (they differ by quadratic characters of `d`, which are not
computed here). So it is invariant under a subgroup of finite index of `Γ(N)`, and its 24th
power is invariant under `Γ(N)`.
-/

@[expose] public section

open Complex
open scoped Real
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `Γ(N) ≤ Γ(M)` for `M ∣ N`. -/
lemma Gamma_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by
  intro γ hγ
  obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
  obtain ⟨k, rfl⟩ := h
  rw [CongruenceSubgroup.Gamma_mem, hA, hB, hC, hD]
  push_cast
  simp

/-- **One multiplier at scaling `M`**: for `γ ∈ Γ(2ML²)`, all `Θ_{(r/L, s/L)}(M·)` transform
with the same `ζ (cτ + d)^{1/2}`, `ζ⁸ = 1`. -/
theorem exists_thetaChar_scaled_Gamma {M L : ℕ} (hM : 0 < M) (hL : 0 < L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (M * (2 * L ^ 2))) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ ∀ (r s : ℤ) (τ : ℍ),
      thetaChar (r / L) (s / L) (M * ((γ • τ : ℍ) : ℂ)) =
        ζ * dnm γ τ ^ (1 / 2 : ℂ) * thetaChar (r / L) (s / L) (M * (τ : ℂ)) := by
  have hdvd := dvd_of_mem_Gamma_mul hγ
  have hγ' := scaleSL_mem hM hγ hdvd
  obtain ⟨J, -, hlaw, hth⟩ := exists_thetaChar_Gamma hL hγ'
  obtain ⟨ζ, hζ, hJ⟩ := thetaLaw_multiplier hlaw
  refine ⟨ζ, hζ, fun r s τ ↦ ?_⟩
  obtain ⟨hs, hd⟩ := scaleSL_smul M hM γ hdvd τ
  have := hth r s (scaleH M hM τ)
  rwa [hs, coe_scaleH, hJ, hd] at this

/-- `η(γτ)² = κ² (cτ + d) η(τ)²` with `κ²⁴ = 1`. -/
theorem exists_eta_sq_transform (γ : SL(2, ℤ)) : ∃ κ : ℂ, κ ^ 24 = 1 ∧ ∀ τ : ℍ,
    ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 2 = κ ^ 2 * dnm γ τ * ModularForm.eta τ ^ 2 := by
  obtain ⟨κ, hκ, h⟩ := eta_transform γ
  refine ⟨κ, hκ, fun τ ↦ ?_⟩
  rw [h τ, mul_pow, mul_pow, sqrt_dnm_sq]

lemma norm_eq_one_of_pow {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : ‖ζ‖ = 1 :=
  norm_eq_one_of_pow_eq_one h hn

lemma norm_sqrt_dnm (γ : SL(2, ℤ)) (z : ℂ) :
    ‖dnm γ z ^ (1 / 2 : ℂ)‖ = ‖dnm γ z‖ ^ (1 / 2 : ℝ) := by
  have := norm_cpow_real (dnm γ z) (1 / 2)
  push_cast at this
  exact this

/-- **Upper bound at every cusp**: `‖Θ_{(c, d)}(B·γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2}` for `Im τ ≥ B`. -/
theorem norm_thetaChar_scaled_le {B : ℕ} (hB : 0 < B) (c d : ℝ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hτ : (B : ℝ) ≤ τ.im) :
    ‖thetaChar c d (B * ((γ • τ : ℍ) : ℂ))‖ ≤ Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨γ', a', b', d', ha, hd, had, h00, h01, h10, h11⟩ := exists_hermite γ hB
  obtain ⟨J, -, hlaw⟩ := exists_oddTheta_transform γ'
  obtain ⟨ζ, hζ, hJ⟩ := thetaLaw_multiplier hlaw
  obtain ⟨hs, hdn⟩ := scale_smul_hermite ha hd h00 h01 h10 h11 τ
  set τ' := hermitePt a' b' d' ha hd τ
  have hy : τ'.im = a' * τ.im / d' := im_hermitePt a' b' d' ha hd τ
  have hB' : (B : ℝ) = a' * d' := by exact_mod_cast had.symm
  have ha1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha
  have hd1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd
  have hy0 := τ.im_pos
  have hy1 : (1 : ℝ) ≤ (τ' : ℂ).im := by
    change 1 ≤ τ'.im
    rw [hy, le_div_iff₀ (by linarith)]; nlinarith
  rw [hs, thetaChar_transform_real hlaw, norm_mul, hJ, norm_mul,
    norm_eq_one_of_pow (by norm_num) hζ, one_mul, norm_sqrt_dnm, mul_comm]
  have h1 := norm_thetaChar_le ((c * γ' 0 0 + d * γ' 1 0 : ℝ)) ((c * γ' 0 1 + d * γ' 1 1 : ℝ)) hy1
  have h2 : ‖dnm γ' τ'‖ ≤ ‖dnm γ τ‖ := by
    rw [hdn, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hd)]
    exact le_mul_of_one_le_left (norm_nonneg _) hd1
  gcongr

/-- **Lower bound for `η²` at every cusp**: `‖η(γτ)²‖ ≥ e^{−4} e^{−π Im τ/6} ‖cτ + d‖`. -/
theorem norm_eta_sq_smul_ge (γ : SL(2, ℤ)) (τ : ℍ) (hτ : 1 ≤ τ.im) :
    Real.exp (-4) * Real.exp (-(π * τ.im / 6)) * ‖dnm γ τ‖ ≤
      ‖ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 2‖ := by
  obtain ⟨κ, hκ, h⟩ := exists_eta_sq_transform γ
  rw [h τ, norm_mul, norm_mul, norm_pow, norm_eq_one_of_pow (by norm_num) hκ, one_pow, one_mul,
    norm_pow]
  have he := norm_eta_ge (w := (τ : ℂ)) hτ
  have h0 : 0 ≤ Real.exp (-2) * Real.exp (-(π * (τ : ℂ).im / 12)) := by positivity
  have hsq : Real.exp (-4) * Real.exp (-(π * τ.im / 6)) =
      (Real.exp (-2) * Real.exp (-(π * (τ : ℂ).im / 12))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    change _ = Real.exp ((2 : ℕ) * -2) * Real.exp ((2 : ℕ) * -(π * τ.im / 12))
    push_cast; ring_nf
  rw [hsq, mul_comm]
  gcongr

/-- **Finite index**: if `f(γx) = ζ_γ f(x)` with `ζ_γⁿ = 1` for all `γ ∈ Γ₀`, then `f` is
invariant under a subgroup of finite index of `Γ₀`. -/
theorem exists_finiteIndex_invariant {G X : Type*} [Group G] [MulAction G X]
    {Γ₀ : Subgroup G} [Γ₀.FiniteIndex] {n : ℕ} (hn : n ≠ 0) (f : X → ℂ)
    (h : ∀ γ ∈ Γ₀, ∃ ζ : ℂ, ζ ^ n = 1 ∧ ∀ x, f (γ • x) = ζ * f x) :
    ∃ Γ : Subgroup G, Γ ≤ Γ₀ ∧ Γ.FiniteIndex ∧ ∀ γ ∈ Γ, ∀ x, f (γ • x) = f x := by
  classical
  by_cases h0 : ∀ x, f x = 0
  · exact ⟨Γ₀, le_rfl, inferInstance, fun γ _ x ↦ by rw [h0, h0]⟩
  push Not at h0
  obtain ⟨x₀, hx₀⟩ := h0
  let H : Subgroup G :=
    { carrier := {γ | γ ∈ Γ₀ ∧ ∀ x, f (γ • x) = f x}
      mul_mem' := fun {a b} ha hb ↦ ⟨Γ₀.mul_mem ha.1 hb.1, fun x ↦ by
        rw [mul_smul, ha.2, hb.2]⟩
      one_mem' := ⟨Γ₀.one_mem, fun x ↦ by rw [one_smul]⟩
      inv_mem' := fun {a} ha ↦ ⟨Γ₀.inv_mem ha.1, fun x ↦ by
        rw [← ha.2 (a⁻¹ • x), smul_inv_smul]⟩ }
  have hζ0 : ∀ ζ : ℂ, ζ ^ n = 1 → ζ ≠ 0 := fun ζ hζ h0 ↦ by
    rw [h0, zero_pow hn] at hζ; exact zero_ne_one hζ
  -- the multiplier as a homomorphism `Γ₀ → ℂˣ`
  have hval : ∀ γ : Γ₀, f ((γ : G) • x₀) / f x₀ ≠ 0 := fun γ ↦ by
    obtain ⟨ζ, hζ, hf⟩ := h γ γ.2
    rw [hf, mul_div_assoc, div_self hx₀, mul_one]; exact hζ0 ζ hζ
  have hmul : ∀ γ : Γ₀, ∀ x, f ((γ : G) • x) = f ((γ : G) • x₀) / f x₀ * f x := fun γ x ↦ by
    obtain ⟨ζ, -, hf⟩ := h γ γ.2
    rw [hf, hf, mul_div_assoc, div_self hx₀, mul_one]
  let φ : Γ₀ →* ℂˣ :=
    { toFun := fun γ ↦ Units.mk0 _ (hval γ)
      map_one' := by ext; simp [div_self hx₀]
      map_mul' := fun a b ↦ by
        ext
        simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0, mul_smul]
        rw [hmul a, hmul b, mul_div_assoc] }
  have hrange : φ.range ≤ rootsOfUnity n ℂ := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨ζ, hζ, hf⟩ := h γ γ.2
    rw [_root_.mem_rootsOfUnity]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    change (f ((γ : G) • x₀) / f x₀) ^ n = 1
    rw [hf, mul_div_assoc, div_self hx₀, mul_one, hζ]
  have : NeZero n := ⟨hn⟩
  have : Finite φ.range := Finite.of_injective (Subgroup.inclusion hrange)
    (Subgroup.inclusion_injective hrange)
  have hker : φ.ker ≤ H.subgroupOf Γ₀ := fun γ hγ ↦ by
    rw [MonoidHom.mem_ker] at hγ
    have h1 : f ((γ : G) • x₀) / f x₀ = 1 := by
      have := congrArg Units.val hγ; simpa [φ] using this
    refine ⟨γ.2, fun x ↦ ?_⟩
    change f ((γ : G) • x) = f x
    rw [hmul γ x, h1, one_mul]
  have : (H.subgroupOf Γ₀).FiniteIndex := Subgroup.finiteIndex_of_le hker
  have hle : H ≤ Γ₀ := fun γ hγ ↦ hγ.1
  refine ⟨H, hle, ⟨?_⟩, fun γ hγ ↦ hγ.2⟩
  rw [← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H.subgroupOf Γ₀))
    Subgroup.FiniteIndex.index_ne_zero

end QSeries.Modular
