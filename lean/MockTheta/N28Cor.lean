module

public import MockTheta.N28P58
public import MockTheta.N27T67
public import MockTheta.N27T84
import Mathlib.Tactic

/-!
# Consequences of Lemma P58 (v88): Theorems 37, 38, 75, 84, 48 for `I` and `J₀`

By Lemma P58 of v88 (`n28_lemmaP58`) the integrals along the lines `b·(L* + iη)` of v55, v56,
which the statements in `MockTheta.N27*` use, are the integrals `I` (along `e^{−iδ}ℝ`, v30) and
`J₀` (along the lines admissible for the strip `0`, v35). So these statements hold with `I` and
`J₀` (below the axis `Φ_b` by its product at the modulus `1/x`):

* `n28_theorem37_cont`, `n28_theorem38_cont`: Theorem 37 of v55 and Theorem 38 of v56, "for the
  integral along the line of §1" dropped (the remark after Lemma P58);
* `n28_Psi`, `n28_theorem75_cont`: `Ψ = 𝒩 + ℳ·G(−P)` of v72 §1 from `I` and `J₀` (`w̃ = 1`),
  and the first equality of Theorem 75 (a) of v77;
* `n28_N`, `n28_M`, `n28_theorem84_cont`, `n28_theorem48_cont`: `N(τ)`, `M(τ)` of v39 §1 from
  `I` and `J₀` (`w̃ = −1`), Theorem 84 of v84 and the last clause of Theorem 48 of v64.

Each statement also records that admissible lines exist (`n28_adm_exists`), so that it is not
vacuous. The continuation across the axis itself is not formalised (see `MockTheta.N28P58`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N28

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N14 MockTheta.N18 MockTheta.N20
  MockTheta.N26

variable {x : ℂ}

lemma n28_kh_zero (x : ℂ) : n28_kh x 0 = 1 / 2 := by simp [n28_kh]

lemma n28_exp_zero (x : ℂ) : cexp (2 * π * I * 0 / x) = 1 := by simp

/-- The kernel integral `J(·; 1)` along `b·L*` is `J₀(·; 1)` along every admissible line. -/
lemma n28_J_one (hx : x.im < 0) (v : ℂ) {δ h₀ : ℝ} (hadm : n28_adm x 0 δ h₀) :
    n27_J x 1 0 v = n28_Jline x 1 δ h₀ v := by
  have h := n28_J_eq_Jline hx 0 v (η := 0) (by norm_num) (by rw [n28_kh_zero]; norm_num)
    (by rw [n28_kh_zero]; norm_num) hadm
  rwa [n28_exp_zero] at h

/-- **Theorem 37 of v55 for `I` and `J₀`**: for `Im x < 0` and all `a ∈ ℂ` the formulas of
`n27_theorem37` hold for `J₀(a/b; 1)` along every line admissible for the strip `0` and for
`I(a/b)` along every `e^{−iδ}ℝ`, `0 < δ < π/2 − |arg b|`; admissible lines exist. -/
theorem n28_theorem37_cont (hx : x.im < 0) (a : ℂ) :
    (∃ δ h₀ : ℝ, n28_adm x 0 δ h₀) ∧
    (∀ δ h₀ : ℝ, n28_adm x 0 δ h₀ → n28_Jline x 1 δ h₀ (a / n27_b x) = n27_b x *
      (n27_NQ x (cexp (-(2 * π * I * a))) *
          (1 / (n27_P x; n27_P x ^ 2)_∞ * n27_mu x a +
            n27_Cof x (n27_rho x 1) a * n27_mu x (a - 1 / 2) + n27_Eof x (n27_rho x 1) a) +
        1 / (n27_P x; n27_P x ^ 2)_∞ * n27_Q0 x 0 a +
        n27_Cof x (n27_rho x 1) a * n27_Q1 x a)) ∧
    ∀ δ : ℝ, 0 < δ → δ < π / 2 - |arg (n27_b x)| → n21_I x⁻¹ δ (a / n27_b x) = n27_b x *
      (n27_NQ x (cexp (-(2 * π * I * a))) *
          (n27_Cof x (n27_rho2 x) a * n27_mu x (a - 1 / 2) + n27_Eof x (n27_rho2 x) a) +
        n27_Cof x (n27_rho2 x) a * n27_Q1 x a) := by
  refine ⟨n28_adm_exists hx 0 (η := 0) (by norm_num) (by rw [n28_kh_zero]; norm_num)
    (by rw [n28_kh_zero]; norm_num), fun δ h₀ hadm ↦ ?_, fun δ hδ hδ' ↦ ?_⟩
  · rw [← n28_J_one hx _ hadm]; exact (n27_theorem37 hx a).1
  · rw [← n28_lemmaP58_i hx _ (η := 0) (by norm_num) hδ hδ']; exact (n27_theorem37 hx a).2

/-- **Theorem 38 of v56 for `J₀`**: for `Im x < 0`, `a₁, c₀ ∈ ℂ`, `w̃ = e^{2πic₀/x}`,
`−½ < κ̂ < 3⁄2` and `w̃P^{2k+1} ≠ 1` (`k ≥ 0`), `J₀(a₁/b; w̃) = b·{…}` (the braces
`n27_T38 x c₀ a₁`) along every line admissible for the strip `0`; admissible lines exist. -/
theorem n28_theorem38_cont (hx : x.im < 0) (a₁ c₀ : ℂ) (hκ : -(1 / 2) < n28_kh x c₀)
    (hκ' : n28_kh x c₀ < 3 / 2)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    (∃ δ h₀ : ℝ, n28_adm x c₀ δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm x c₀ δ h₀ →
      n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ (a₁ / n27_b x) = n27_b x * n27_T38 x c₀ a₁ := by
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = n28_kh x c₀ := ⟨_, rfl⟩
  rw [← hκd] at hκ hκ'
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = (max (κ - 1) (-(1 / 2)) + min κ (1 / 2)) / 2 := ⟨_, rfl⟩
  have hlo : max (κ - 1) (-(1 / 2)) < min κ (1 / 2) :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min hκ (by norm_num))
  have e1 : κ - 1 < η := by have := le_max_left (κ - 1) (-(1 / 2)); linarith
  have e2 : -(1 / 2) < η := by have := le_max_right (κ - 1) (-(1 / 2)); linarith
  have e3 : η < κ := by have := min_le_left κ (1 / 2); linarith
  have e4 : η < 1 / 2 := by have := min_le_right κ (1 / 2); linarith
  rw [hκd] at e1 e3
  refine ⟨n28_adm_exists hx c₀ e2 e1 e3, fun δ h₀ hadm ↦ ?_⟩
  rw [← n28_J_eq_Jline hx c₀ _ e2 e1 e3 hadm]
  refine n27_theorem38 hx a₁ c₀ e2 e4 ?_ ?_ hω
  · rw [n28_kh] at e1; linarith
  · rw [n28_kh] at e3; linarith

/-! ### `Ψ` of v72 from `I` and `J₀` -/

/-- `𝒩 = (c_a·J₀(a/b; 1))_{a = ½, ½ + x}` along the line `e^{−iδ}(ih₀ + ℝ)` (v72 §1). -/
def n28_calN (x : ℂ) (δ h₀ : ℝ) : ℂ × ℂ :=
  (n27_ca x (1 / 2) * n28_Jline x 1 δ h₀ (1 / 2 / n27_b x),
    n27_ca x (1 / 2 + x) * n28_Jline x 1 δ h₀ ((1 / 2 + x) / n27_b x))

/-- `ℳ = (−c_a·I((a−1)/b), c_a·P^{−1}·I(a/b))_{a = ½, ½ + x}` with `I` along `e^{−iδ}ℝ`
(v72 §1). -/
def n28_calM (x : ℂ) (δ : ℝ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  n27_lin (-(n27_ca x (1 / 2) * n21_I x⁻¹ δ ((1 / 2 - 1) / n27_b x)))
    (n27_ca x (1 / 2) * (n27_P x)⁻¹ * n21_I x⁻¹ δ (1 / 2 / n27_b x))
    (-(n27_ca x (1 / 2 + x) * n21_I x⁻¹ δ ((1 / 2 + x - 1) / n27_b x)))
    (n27_ca x (1 / 2 + x) * (n27_P x)⁻¹ * n21_I x⁻¹ δ ((1 / 2 + x) / n27_b x))

/-- `Ψ = (Ψ₁°, Ψ₀°) = 𝒩 + ℳ·G(−P)` of v72 §1 from `I` and `J₀`. -/
def n28_Psi (x : ℂ) (δ h₀ : ℝ) : ℂ × ℂ := n28_calN x δ h₀ + n28_calM x δ (n20_G (-n27_P x))

lemma n28_Psi_eq (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n28_adm x 0 δ h₀) :
    n28_Psi x δ h₀ = n27_Psi x := by
  have hI : ∀ v : ℂ, n21_I x⁻¹ δ v = n27_I x 0 v := fun v ↦
    (n28_lemmaP58_i hx v (η := 0) (by norm_num) hadm.1 hadm.2.1).symm
  simp only [n28_Psi, n27_Psi, n28_calN, n27_calN, n28_calM, n27_calM, hI,
    ← n28_J_one hx _ hadm]

/-- **Theorem 75 (a) of v77, first equality, for `I` and `J₀`**: for `Im x < 0` there are lines
admissible for the strip `0` (`w̃ = 1`), and along each of them `Ψ = X·U₊ + Y·U₋`. -/
theorem n28_theorem75_cont (hx : x.im < 0) :
    (∃ δ h₀ : ℝ, n28_adm x 0 δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm x 0 δ h₀ →
      n28_Psi x δ h₀ =
        n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) :=
  ⟨n28_adm_exists hx 0 (η := 0) (by norm_num) (by rw [n28_kh_zero]; norm_num)
    (by rw [n28_kh_zero]; norm_num),
    fun _ _ hadm ↦ by rw [n28_Psi_eq hx hadm]; exact n27_theorem75.1 x hx⟩

/-! ### `N(τ)`, `M(τ)` of v39 from `I` and `J₀` -/

/-- `N(τ) = ν·(J₀(a₁/b; −1), J₀((a₁ + τ)/b; −1))`, `a₁ = (1 + τ)/2`, along the line
`e^{−iδ}(ih₀ + ℝ)` (v39 §1). -/
def n28_N (τ : ℂ) (δ h₀ : ℝ) : ℂ × ℂ :=
  n27_nu τ • (n28_Jline τ (-1) δ h₀ ((1 + τ) / 2 / n27_b τ),
    n28_Jline τ (-1) δ h₀ (((1 + τ) / 2 + τ) / n27_b τ))

/-- `M(τ) = ν·[I((a₁−1)/b), −p·I(a₁/b); I((a₁+τ−1)/b), −p·I((a₁+τ)/b)]` with `I` along
`e^{−iδ}ℝ` (v39 §1). -/
def n28_M (τ : ℂ) (δ : ℝ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  n27_lin (n27_nu τ * n21_I τ⁻¹ δ (((1 + τ) / 2 - 1) / n27_b τ))
    (-(n27_nu τ * (n27_P τ)⁻¹ * n21_I τ⁻¹ δ ((1 + τ) / 2 / n27_b τ)))
    (n27_nu τ * n21_I τ⁻¹ δ (((1 + τ) / 2 + τ - 1) / n27_b τ))
    (-(n27_nu τ * (n27_P τ)⁻¹ * n21_I τ⁻¹ δ (((1 + τ) / 2 + τ) / n27_b τ)))

lemma n28_kh_half {τ : ℂ} (hτ : τ.im < 0) : n28_kh τ (-τ / 2) = 0 := by
  rw [n28_kh]; simp only [neg_div, neg_im, div_ofNat_im]; field_simp [hτ.ne]; ring

lemma n28_exp_half {τ : ℂ} (hτ : τ.im < 0) : cexp (2 * π * I * (-τ / 2) / τ) = -1 := by
  have h0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  rw [show 2 * π * I * (-τ / 2) / τ = -(π * I) by field_simp, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

lemma n28_N_eq {τ : ℂ} (hτ : τ.im < 0) {δ h₀ : ℝ} (hadm : n28_adm τ (-τ / 2) δ h₀) :
    n28_N τ δ h₀ = n27_N τ := by
  have hJ : ∀ v : ℂ, n28_Jline τ (-1) δ h₀ v = n27_J τ (-1) (-(1 / 4)) v := fun v ↦ by
    have h := n28_J_eq_Jline hτ (-τ / 2) v (η := -(1 / 4)) (by norm_num)
      (by rw [n28_kh_half hτ]; norm_num) (by rw [n28_kh_half hτ]; norm_num) hadm
    rw [n28_exp_half hτ] at h
    exact h.symm
  simp only [n28_N, n27_N, hJ]

lemma n28_M_eq {τ : ℂ} (hτ : τ.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (n27_b τ)|) : n28_M τ δ = n27_M τ := by
  have hI : ∀ v : ℂ, n21_I τ⁻¹ δ v = n27_I τ 0 v := fun v ↦
    (n28_lemmaP58_i hτ v (η := 0) (by norm_num) hδ hδ').symm
  simp only [n28_M, n27_M, hI]

/-- **Theorem 84 of v84 for `I` and `J₀`**: for `Im u > 0` and `β ∉ ℤ + uℤ` there are lines
admissible for the strip `0` at `τ = −u`, `w̃ = −1` (`c₀ = u/2`), and along each of them the
first two conjuncts of `n27_theorem84` hold with `N`, `M` from `J₀` and `I` (`n28_N`, `n28_M`). -/
theorem n28_theorem84_cont {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    (∃ δ h₀ : ℝ, n28_adm (-u) (u / 2) δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm (-u) (u / 2) δ h₀ →
      n28_N (-u) δ h₀ = n26_t84_gvec (cexp (π * I * u)) (cexp (2 * π * I * β)) -
        n28_M (-u) δ (n26_t84_gvec (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u))) ∧
      n28_N (-u) δ h₀ =
        (1 / 2 * (n26_t84_Wdir (cexp (π * I * u)) (cexp (2 * π * I * β)) -
          n26_t84_rho u * n26_t84_Wdir (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)))) •
            n20_Vp (cexp (π * I * u)) +
        (1 / 2 * (n20_frt (cexp (π * I * u)) - n27_rhoM (-u) * n20_frt (cexp (-(π * I) / u)))) •
            n20_Vm (cexp (π * I * u)) := by
  have hτ : (-u).im < 0 := by simpa using hu
  have hc : u / 2 = -(-u) / 2 := by ring
  refine ⟨?_, fun δ h₀ hadm ↦ ?_⟩
  · rw [hc]
    exact n28_adm_exists hτ _ (η := -(1 / 4)) (by norm_num) (by rw [n28_kh_half hτ]; norm_num)
      (by rw [n28_kh_half hτ]; norm_num)
  · rw [hc] at hadm
    obtain ⟨h1, h2, -⟩ := n27_theorem84 hu hβ
    rw [n28_N_eq hτ hadm, n28_M_eq hτ hadm.1 hadm.2.1]
    exact ⟨h1, h2⟩

/-- **Theorem 48 of v64, last clause of part 4, for `I` and `J₀`**: for `Im τ < 0` there are
lines admissible for the strip `0` (`w̃ = −1`, `c₀ = −τ/2`), and along each of them
`N(τ) = G(R) − M(τ)·G(R̃)` with `N`, `M` from `J₀` and `I`. -/
theorem n28_theorem48_cont {τ : ℂ} (hτ : τ.im < 0) :
    (∃ δ h₀ : ℝ, n28_adm τ (-τ / 2) δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm τ (-τ / 2) δ h₀ →
      n28_N τ δ h₀ = n20_G (n27_R τ) - n28_M τ δ (n20_G (n27_P τ)) :=
  ⟨n28_adm_exists hτ _ (η := -(1 / 4)) (by norm_num) (by rw [n28_kh_half hτ]; norm_num)
      (by rw [n28_kh_half hτ]; norm_num),
    fun _ _ hadm ↦ by
      rw [n28_N_eq hτ hadm, n28_M_eq hτ hadm.1 hadm.2.1]
      exact n27_theorem48.2 τ hτ⟩

end MockTheta.N28
