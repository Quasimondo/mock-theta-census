module

public import MockTheta.N60ALemmaP1
public import QSeries.Modular.ThetaEichler
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Lemma P3 (v51) and Proposition P7 (v53): Eichler integrals of weight-3/2 theta vectors

Notation of v51: `ĝ = n60a_g` (the theta pair `(g₁, −g₇)` of Lemma P1), `𝒮 = N26.n26_p4_S`,
`κ = e^{−πi/4}/(2√120)`, `Θ̂(τ) = Σ_{n≥1} χ̂(n)·e^{−πin²τ/120}` for `Im τ < 0`,
`c(τ) = e^{πi/4}·τ^{−1/2}` (`QSeries.Modular.eichlerC`).

* `n60a_hyp`: `ĝ` satisfies the hypotheses (a), (b) of Proposition P7 with `ρ = 𝒮`;
* `n60_lemmaP3`: (i) `½·Θ̂(τ) = κ·∫_{−τ}^{−τ+i∞} ĝ(z)(z + τ)^{−1/2} dz` and
  (ii) `Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ) = 2P(τ)` for `Im τ < 0`;
* `n60_propP7`: Proposition P7 of v53 for a general theta vector `h` of weight 3/2
  (from `QSeries.Modular.EichlerPeriod`).
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Modular ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.N26

/-- `κ = e^{−πi/4}/(2√120)` (v51). -/
def n60a_kappa : ℂ := cexp (-(π * I / 4)) / (2 * ((√120 : ℝ) : ℂ))

/-- `Θ̂(τ) = Σ_{n≥1} χ̂(n)·e^{−πin²τ/120}` (v51; summed over `n ≥ 0`, the term `n = 0` is `0`). -/
def n60a_Theta (τ : ℂ) : Fin 2 → ℂ := fun i ↦
  ∑' n : ℕ, n60a_chiHat n i * cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120))

theorem n60a_c1_norm (n : ℤ) : ‖n60a_c1 n‖ ≤ 1 := by
  unfold n60a_c1 n60a_chi1; split_ifs <;> simp

theorem n60a_c7_norm (n : ℤ) : ‖n60a_c7 n‖ ≤ 1 := by
  unfold n60a_c7 n60a_chi7; split_ifs <;> simp

theorem n60a_chiHat_norm (n : ℤ) (i : Fin 2) : ‖n60a_chiHat n i‖ ≤ 1 := by
  fin_cases i
  · simpa [n60a_chiHat] using n60a_c1_norm n
  · simpa [n60a_chiHat] using n60a_c7_norm n

theorem n60a_chiHat_zero (i : Fin 2) : n60a_chiHat 0 i = 0 := by
  fin_cases i <;> simp [n60a_chiHat, n60a_c1, n60a_c7, n60a_chi1, n60a_chi7]

/-- `ĝ` satisfies the hypotheses of Proposition P7 with `ρ = 𝒮`: holomorphy on `ℍ`, the law
(a) (Lemma P1 (ii)) and the decay (b) with `δ = π/120`. -/
theorem n60a_hyp : EichlerHyp n60a_g n26_p4_S where
  holo := by
    rw [differentiableOn_pi]
    intro i
    have := differentiableOn_theta (M := 120) (by norm_num)
      (a := fun n : ℕ ↦ n60a_chiHat n i) (fun n ↦ n60a_chiHat_norm n i)
    simp only [Nat.cast_ofNat] at this
    exact this
  law := fun w hw ↦ n60a_S_law hw
  decay := by
    obtain ⟨C1, hC1, h1⟩ := oddCharTheta_norm_le (M := 120) (by norm_num) n60a_c1_norm one_pos
    obtain ⟨C7, hC7, h7⟩ := oddCharTheta_norm_le (M := 120) (by norm_num) n60a_c7_norm one_pos
    refine ⟨C1 + C7, π / 120, by positivity, fun w hw ↦ ?_⟩
    have a1 := h1 w hw
    have a7 := h7 w hw
    rw [Nat.cast_ofNat] at a1 a7
    have e : -π * w.im / 120 = -(π / 120) * w.im := by ring
    rw [e] at a1 a7
    have hP : 0 ≤ Real.exp (-(π / 120) * w.im) := (Real.exp_pos _).le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, n60a_g_zero]
      nlinarith
    · simp only [Fin.mk_one, n60a_g_one, norm_neg]
      nlinarith

theorem n60a_kappa_mul : n60a_kappa * (cexp (π * I / 4) * ((√120 : ℝ) : ℂ)) = 1 / 2 := by
  have h0 : ((√120 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √120 := by positivity
    exact_mod_cast this.ne'
  unfold n60a_kappa
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  field_simp
  linear_combination he

/-- Lemma P3 (i): `½·Θ̂(τ) = G(τ)` with `G(τ) = κ·∫_{−τ}^{−τ+i∞} ĝ(z)(z + τ)^{−1/2} dz`. -/
theorem n60a_P3_i {τ : ℂ} (hτ : τ.im < 0) :
    (1 / 2 : ℂ) • n60a_Theta τ = eichlerQ n60a_g n60a_kappa (-τ) τ := by
  have hint := integrableOn_vert n60a_hyp (a := -τ) (u := τ) (by simpa using hτ)
    (by simp)
  ext i
  unfold eichlerQ
  rw [Pi.smul_apply, Pi.smul_apply, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n60a_g]
  have := integral_theta_vert (M := 120) (by norm_num) (a := fun n : ℕ ↦ n60a_chiHat n i)
    (fun n ↦ n60a_chiHat_norm n i) (n60a_chiHat_zero i) hτ
  simp only [Nat.cast_ofNat] at this
  rw [this, n60a_Theta, ← mul_assoc, n60a_kappa_mul]

/-- Lemma P3 (ii) in the form `½Θ̂(τ) = c(τ)·𝒮·½Θ̂(−1/τ) + N(τ)`. -/
theorem n60a_P3_ii {τ : ℂ} (hτ : τ.im < 0) :
    n60a_Theta τ - eichlerC τ • n26_p4_S.mulVec (n60a_Theta (-1 / τ)) =
      (2 : ℂ) • eichlerN n60a_g n60a_kappa τ (-τ) := by
  have h1 := eichler_below n60a_hyp n60a_kappa hτ
  rw [← n60a_P3_i hτ, ← n60a_P3_i (im_neg_one_div_neg hτ)] at h1
  rw [Matrix.mulVec_smul, smul_comm, ← sub_eq_iff_eq_add', ← smul_sub] at h1
  rw [← h1, smul_smul]
  norm_num

/-- **Lemma P3** of v51: for `Im τ < 0`, (i) `½·Θ̂(τ) = κ·∫_{−τ}^{−τ+i∞} ĝ(z)(z + τ)^{−1/2} dz`;
(ii) `Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ) = 2P(τ)`, `P(τ) = κ·∫₀^{i∞} ĝ(z)(z + τ)^{−1/2} dz`.

Scope: `Θ̂ = n60a_Theta`, `ĝ = n60a_g`, `𝒮 = N26.n26_p4_S`, `κ = n60a_kappa`, principal roots;
the path in (i) is `z = −τ + is`, `s > 0` (`QSeries.Modular.eichlerQ`); in (ii) `P(τ)` is taken
along the ray from `0` through `−τ` (`QSeries.Modular.eichlerN`), the limit of the text's rays
passing to the right of `−τ`. Both parts are proved for all `τ` in the lower half-plane.

[formalises: v51 Lemma P3] -/
theorem n60_lemmaP3 :
    (∀ τ : ℂ, τ.im < 0 → (1 / 2 : ℂ) • n60a_Theta τ = eichlerQ n60a_g n60a_kappa (-τ) τ) ∧
    (∀ τ : ℂ, τ.im < 0 →
      n60a_Theta τ - eichlerC τ • n26_p4_S.mulVec (n60a_Theta (-1 / τ)) =
        (2 : ℂ) • eichlerN n60a_g n60a_kappa τ (-τ)) :=
  ⟨fun _ hτ ↦ n60a_P3_i hτ, fun _ hτ ↦ n60a_P3_ii hτ⟩

/-- **Proposition P7** of v53: let `h` be holomorphic on `ℍ` with values in `ℂᵈ`, `ρ` a
`d × d` matrix, (a) `h(−1/w) = −(−iw)^{3/2}·ρ·h(w)`, (b) `|h(w)| ≤ C·e^{−δ·Im w}` for
`Im w ≥ 1`; `N(u) = k·∫₀^{i∞} h(w)(w + u)^{−1/2} dw`, `G(u) = k·∫_{−u}^{−u+i∞}`,
`R(u) = k·∫_{−ū}^{i∞}`, `c(u) = e^{πi/4}·u^{−1/2}`. (i) Below the axis
`G(u) = c(u)·ρ·G(−1/u) + N(u)`, and `G` is the only function there with this law. (ii) Above the
axis `R(u) = c(u)·ρ·R(−1/u) + N(u)`; if `H(u) = c(u)·ρ·H(−1/u) + N(u)` then `H − R` satisfies
the homogeneous law, and `∂(H − R)/∂ū = −k·(2i·Im u)^{−1/2}·h(−ū)` for holomorphic `H`.
(iii) If `k = 0` the only solution below the axis is `0`.

Scope: hypotheses as `QSeries.Modular.EichlerHyp h ρ`; `ρ² = 1` is assumed only for the
uniqueness statements; principal roots; `G(u) = eichlerQ h k (−u) u`,
`R(u) = eichlerQ h k (−ū) u` (vertical paths); below the axis `N(u)` is taken along the ray
from `0` through `−u` (the limit of the text's rays passing to the right of `−u`), above it
along the imaginary axis. The derivative clause is the derivative of `R(u) = Q(−ū, u)` in its
lower limit: `∂_a Q(a, u) = −k·(2i·Im u)^{−1/2}·h(−ū)` at `a = −ū`, which is
`∂(H − R)/∂ū` since `Q(a, u)` is holomorphic in `a` and `H` holomorphic; Wirtinger derivatives
of the two-variable function are not formalised.

[formalises: v53 Proposition P7] -/
theorem n60_propP7 {d : ℕ} {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hyp : EichlerHyp h ρ) (k : ℂ) :
    ((∀ u : ℂ, u.im < 0 →
        eichlerQ h k (-u) u =
          eichlerC u • ρ.mulVec (eichlerQ h k (-(-1 / u)) (-1 / u)) + eichlerN h k u (-u)) ∧
      (ρ * ρ = 1 → ∀ H : ℂ → Fin d → ℂ,
        (∀ u : ℂ, u.im < 0 → H u = eichlerC u • ρ.mulVec (H (-1 / u)) + eichlerN h k u (-u)) →
        ∀ u : ℂ, u.im < 0 → H u = eichlerQ h k (-u) u)) ∧
    ((∀ u : ℂ, 0 < u.im →
        eichlerQ h k (-conj u) u =
          eichlerC u • ρ.mulVec (eichlerQ h k (-conj (-1 / u)) (-1 / u)) + eichlerN h k u I) ∧
      (∀ H : ℂ → Fin d → ℂ, ∀ u : ℂ, 0 < u.im →
        H u = eichlerC u • ρ.mulVec (H (-1 / u)) + eichlerN h k u I →
        H u - eichlerQ h k (-conj u) u =
          eichlerC u • ρ.mulVec (H (-1 / u) - eichlerQ h k (-conj (-1 / u)) (-1 / u))) ∧
      (∀ u : ℂ, 0 < u.im → HasDerivAt (fun a ↦ eichlerQ h k a u)
        (-(k • ((2 * I * u.im) ^ (-(1 / 2 : ℂ)) • h (-conj u)))) (-conj u))) ∧
    (ρ * ρ = 1 → ∀ H : ℂ → Fin d → ℂ,
      (∀ u : ℂ, u.im < 0 → H u = eichlerC u • ρ.mulVec (H (-1 / u))) →
      ∀ u : ℂ, u.im < 0 → H u = 0) :=
  ⟨⟨fun _ hu ↦ eichler_below hyp k hu,
      fun hρ _ hH _ hu ↦ eichler_below_unique hyp hρ k hH hu⟩,
    ⟨fun _ hu ↦ eichler_above hyp k hu, fun _ _ hu hH ↦ eichler_above_sub hyp k hu hH,
      fun _ hu ↦ hasDerivAt_eichlerQ_conj hyp k hu⟩,
    fun hρ _ hH _ hu ↦ eichler_unique hρ hH hu⟩

end MockTheta.N60
