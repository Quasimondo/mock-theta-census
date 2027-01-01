module

public import MockTheta.Theorem141c
public import MockTheta.Theorem148
import Mathlib.Tactic

/-!
# Theorem 141 (c) of v145, for the rules of `A_α`: the collapse given Observation M29 (b)

The grouped coefficients of the rule of `A_α` are `Tgen ℓ 1` (`MockTheta.RuleGroup`), with the
lattice factor `Λ_{u^A}[−x⁻¹·w·x^κ] = −Q^{−κ−1}·Λ_u[Q·x^κ·w(x/Q)]` (`Lam_uRA_eq`). They are
`Tgen ℓ 1 K' (s + κ) κ = −Q^{κ+1}·T³_ℓ[s, κ + 1]` in terms of the coefficients of the text, so
Observation M29 (b) of v143 becomes `M29b`. Given it, the rule with weight `w` is
`−Q^{1/2}·Σ_ρ A_{ℓ,ρ}·𝔐³_ρ[w]` (`ruleA_collapse`), with `𝔐³_ρ[w]` in the form of Theorem 148
(`frakM3w`, the sum over `λ = κ − 1` with `X̃_λ(1, k + 1 − ρ)`), and `A_{ℓ,ρ} = C_{ℓ,ρ}` by
Lemma P117 (`Aco_eq`). Lemma P118 of v144 is not needed in this form.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The lattice factor of the family of `A_α`: `Λ_{u^A}[−x⁻¹·w·x^κ] = −Q^{−κ−1}·Λ_u[Q·x^κ·w(x/Q)]`
(`u^A_j = Q^{j−1}u_{j−1}`). -/
lemma Lam_uRA_eq (W : LaurentPolynomial K⸨X⸩) (κ : ℤ) :
    Lam uRA (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T κ) =
      -((sL : K⸨X⸩) ^ 2) ^ (-κ - 1) * Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) *
        LaurentPolynomial.T κ * sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ W) := by
  induction W using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_mul, map_add, hp, hq, map_add, mul_add, map_add, mul_add]
  | C_mul_T n a =>
    have hq : ((sL : K⸨X⸩) ^ 2) ≠ 0 := pow_ne_zero _ sL_ne_zero
    rw [sb_CT, Units.val_zpow_eq_zpow_val, qv_eq,
      show -LaurentPolynomial.T (-1) * (LaurentPolynomial.C a * LaurentPolynomial.T n) *
          LaurentPolynomial.T κ = LaurentPolynomial.C (-a) * LaurentPolynomial.T (-1 + n + κ) by
        rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add, map_neg]; ring,
      show LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T κ *
          (LaurentPolynomial.C (a * ((sL : K⸨X⸩) ^ 2)⁻¹ ^ n) * LaurentPolynomial.T n) =
          LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (a * ((sL : K⸨X⸩) ^ 2)⁻¹ ^ n)) *
            LaurentPolynomial.T (κ + n) by rw [LaurentPolynomial.T_add]; simp only [map_mul]; ring,
      Lam_CT, Lam_CT, uRA, show -(-1 + n + κ) - 1 = -(κ + n) by ring, inv_zpow',
      show ((sL : K⸨X⸩) ^ 2) ^ (-(κ + n)) =
        ((sL : K⸨X⸩) ^ 2) ^ (-κ - 1) * ((sL : K⸨X⸩) ^ 2) ^ (1 : ℤ) * ((sL : K⸨X⸩) ^ 2) ^ (-n) by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring,
      zpow_one]
    ring

/-- The term `λ` of `𝔐³_ρ[w]` (v144) for any Laurent polynomial weight `w`, in the form of
Theorem 148: `Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_λ(1, k+1−ρ)·Λ_u[Q·x^λ·w(x/Q)]/(Q)_λ`, `κ = λ + 1`;
`frakM3t k n ρ = frakM3w k ρ φ̃_α` with `α = 2n + 1`. -/
noncomputable def frakM3w (k : ℕ) (ρ : ℤ) (W : LaurentPolynomial K⸨X⸩) (l : ℕ) : K⸨X⸩ :=
  sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
    Xt k l 1 ((k : ℤ) + 1 - ρ) *
    Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T l *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ W) *
    𝓛 (Pinv l)

lemma frakM3t_eq_frakM3w (k n : ℕ) (ρ : ℤ) :
    frakM3t (K := K) k n ρ =
      frakM3w k ρ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) := rfl

variable (K) in
/-- **Observation M29 (b)** (v143) for `k = K + 2` and `ℓ`, in the normalisation of `Tgen ℓ 1`:
`(−1)ˢ(Q)_s(Q)_κ·Tgen(s + κ, κ) = Σ_{1≤ρ≤k} Q^{E}·X_s(ℓ, ρ)·X̃_κ(1, k + 1 − ρ)` for all
`s, κ ≥ 0`, `E = (s² + κ² + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k²)/4`. With
`Tgen ℓ 1 K' (s + κ) κ = −Q^{κ+1}·T³_ℓ[s, κ + 1]` (`Tgen_eq_T3` of `Corollary23.lean`, with
`T³` the coefficient of `u_{−κ}` of the terms with `j = s`; also checked numerically against the
display of v143 for `k = 2, 3, 4`, `s, κ ≤ 4`: 109 non-zero cases) this is the text's
`(−1)^{s+1}(Q)_s(Q)_{κ−1}T³_ℓ[s, κ] = Σ_ρ Q^{E₃}X_s(ℓ, ρ)X̃_{κ−1}(1, k + 1 − ρ)` at `κ + 1`,
multiplied by `Q^{κ+1}`. -/
def M29b (K' ℓ : ℕ) : Prop :=
  ∀ s κ : ℕ, (-1 : K⸨X⸩) ^ s * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ =
    ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      sL ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + (ℓ : ℤ) ^ 2 + 2 * ℓ - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ
        - ((K' : ℤ) + 2) ^ 2) / 2) * Xq (K' + 2) s ℓ ρ * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ)

/-- `cAl` with `ℓ` an integer: `(ℓ − 1)(ℓ + 3 − 2ρ) + (ρ − 1)² = (ℓ − ρ)² + 2ℓ − 2`. -/
def cAl' (ℓ ρ : ℤ) : ℤ := (ℓ - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2

/-- The exponent of M29 (b) splits as `(s² + c)/4 + 1/2`, the exponent of `𝔐³_ρ` and `κ + 1`,
wherever `X̃_κ(1, k + 1 − ρ) ≠ 0`. -/
lemma sL_E₃_Xt (k s κ : ℕ) (ℓ ρ : ℤ) :
    (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + ℓ ^ 2 + 2 * ℓ - 2 * ℓ * ρ + 2 * ((k : ℤ) - 1) * ρ
        - (k : ℤ) ^ 2) / 2) * Xt k κ 1 ((k : ℤ) + 1 - ρ) =
      sL ^ (((s : ℤ) ^ 2 + cAl' ℓ ρ) / 2 + 1) *
        sL ^ ((((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
        sL ^ (2 * (κ : ℤ) + 2) * Xt k κ 1 ((k : ℤ) + 1 - ρ) := by
  by_cases hd : (2 : ℤ) ∣ κ + ((k : ℤ) + 1 - ρ) - 1
  · obtain ⟨w, hw⟩ := hd
    have hf : (2 : ℤ) ∣ ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2 :=
      ⟨w * (κ + ρ - k + 2) - 3 * (κ + 1) - k + 1, by
        linear_combination ((κ : ℤ) + ρ - k + 2) * hw⟩
    rw [show (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + ℓ ^ 2 + 2 * ℓ - 2 * ℓ * ρ + 2 * ((k : ℤ) - 1) * ρ
        - (k : ℤ) ^ 2 = ((s : ℤ) ^ 2 + cAl' ℓ ρ + 2) +
          ((((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) +
            (2 * (κ : ℤ) + 2) * 2) by rw [cAl']; ring,
      Int.add_ediv_of_dvd_right (dvd_add hf (dvd_mul_left _ _)),
      Int.add_mul_ediv_right _ _ two_ne_zero, Int.add_ediv_of_dvd_right (dvd_refl 2),
      Int.ediv_self two_ne_zero, zpow_add₀ sL_ne_zero, zpow_add₀ sL_ne_zero, zpow_add₀ sL_ne_zero]
    ring
  · rw [Xt_eq_zero_of_not_dvd k κ _ hd, mul_zero, mul_zero]

/-- The term of `rule(A_α)` of index `(s, λ)` is `−Σ_ρ Q^{1/2}α_ρ(s)·β³_ρ(λ)`, given M29 (b),
with `β³_ρ(λ)` the term `λ` of `𝔐³_ρ[W]`. -/
lemma Tgen_mul_eq_A (K' ℓ : ℕ) (h29 : M29b K K' ℓ) (W : LaurentPolynomial K⸨X⸩) (s κ : ℕ) :
    Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ *
        Lam uRA (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T (κ : ℤ)) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), -(sL * alphaS (K' + 2) ℓ ρ s) * frakM3w (K' + 2) ρ W κ := by
  have hP : ∀ n : ℕ, 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_n) * 𝓛 (Pinv n) = 1 := fun n ↦ by
    rw [← map_mul, poch_mul_Pinv, map_one]
  have hT : Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ = (-1) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) *
      ((-1 : K⸨X⸩) ^ s * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ) := by
    have h1 : ((-1 : K⸨X⸩) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc _ = ((-1 : K⸨X⸩) ^ s) ^ 2 * (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (Pinv s)) *
          (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) * 𝓛 (Pinv κ)) * Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ := by
          rw [hP, hP, h1]; ring
      _ = _ := by ring
  have hz : ((sL : K⸨X⸩) ^ 2) ^ (-(κ : ℤ) - 1) * sL ^ (2 * (κ : ℤ) + 2) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ sL_ne_zero,
      show ((2 : ℕ) : ℤ) * (-(κ : ℤ) - 1) + (2 * κ + 2) = 0 by push_cast; ring, zpow_zero]
  rw [hT, h29 s κ, Lam_uRA_eq, mul_sum, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ ?_
  have key := sL_E₃_Xt (K := K) (K' + 2) s κ ℓ ρ
  push_cast at key
  rw [show (2 : ℤ) * ((K' : ℤ) + 1) = 2 * ((K' : ℤ) + 2 - 1) by ring,
    show ((K' : ℤ) + 2 + 1 - ρ) = (K' : ℤ) + 2 + 1 - ρ from rfl]
  have hs : (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + cAl' ℓ ρ) / 2 + 1) =
      sL ^ (((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) / 2) * sL := by
    rw [zpow_add_one₀ sL_ne_zero, cAl', ← add_assoc]
  rw [alphaS, frakM3w]
  push_cast
  set A := (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + cAl' ℓ ρ) / 2 + 1)
  set B := (sL : K⸨X⸩) ^ ((((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) - (ρ - ((K' : ℤ) + 2) + 1) ^ 2
    - 2 * ((K' : ℤ) + 2) + 2) / 2)
  set c1 := (-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) * Xq (K' + 2) s ℓ ρ *
    -(Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (κ : ℤ) *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ W))
  linear_combination (c1 * ((sL : K⸨X⸩) ^ 2) ^ (-(κ : ℤ) - 1)) * key +
    (c1 * A * B * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ)) * hz +
    (c1 * B * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ)) * hs

/-- The collapse of `rule(A_α)` given Observation M29 (b): `rule = −Q^{1/2}Σ_ρ A_{ℓ,ρ}·𝔐³_ρ[W]`
for every weight `W` whose sums `𝔐³_ρ[W]` converge. -/
theorem ruleA_collapse (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (h29 : M29b K K' ℓ)
    (W : LaurentPolynomial K⸨X⸩)
    (hW : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), Summable (frakM3w (K := K) (K' + 2) ρ W)) :
    ruleA K' ℓ W =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * ∑' l, frakM3w (K' + 2) ρ W l := by
  set f := fun q : ℤ × ℤ ↦ Tgen (K := K) ℓ 1 K' (q.1 + q.2) q.2 *
    Lam uRA (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T q.2) with hf_def
  set g : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)) with hg_def
  have hg : Function.Injective g := fun p q h ↦ by
    simp only [g, Prod.ext_iff, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hf : ∀ x ∉ Set.range g, f x = 0 := by
    rintro ⟨σ, κ⟩ hx
    have : σ < 0 ∨ κ < 0 := by
      by_contra h
      push Not at h
      exact hx ⟨(σ.toNat, κ.toNat), by simp [g, Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2]⟩
    simp only [f]
    rw [Tgen_eq_zero _ _ _ (by omega), zero_mul]
  have hN := (hg.hasSum_iff hf).2 (ruleA_group (K := K) K' ℓ W)
  have hR : HasSum (fun p : ℕ × ℕ ↦ ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      -(sL * alphaS (K' + 2) ℓ ρ p.1) * frakM3w (K' + 2) ρ W p.2)
      (∑ ρ ∈ Icc (1 : ℤ) (K' + 2), -(sL * Aco (K' + 2) ℓ ρ) * ∑' l, frakM3w (K' + 2) ρ W l) :=
    hasSum_sum fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
      exact ((summable_alphaS (K := K) _ ℓ ρ hℓ1 hℓ h1
        (by push_cast; omega)).hasSum.mul_left sL).neg.mul_of_nonarchimedean (hW ρ hρ).hasSum
  rw [mul_sum]
  refine hN.unique ?_
  convert hR using 1
  · funext p
    exact Tgen_mul_eq_A K' ℓ h29 W p.1 p.2
  · exact sum_congr rfl fun ρ _ ↦ by ring

/-- **Theorem 141 (c)** (v145), for the rules of `A_α`: if Observation M29 (b) holds for `k` and
`ℓ`, then `rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]` for every `α = 2n + 1`.

Scope: in `K((s))`, `Q = s²`, over a field `K` with `2 ≠ 0` (used for the convergence of
`𝔐³_ρ[φ_α]`, `summable_frakM3t` of Theorem 148); `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`, every `n`. M29 (b)
is the hypothesis `M29b`, in the normalisation of the grouped coefficients `Tgen ℓ 1`
(`= −Q^{κ+1}T³_ℓ[s, κ + 1]`; Theorem 143 of v146: `m29b` in `M29.lean`). `𝔐³_ρ[φ_α]` is
`frakM3` of Theorem 148 (sum over `λ = κ − 1` with `X̃_λ(1, k + 1 − ρ)`); Lemma P118 of v144 is
not used.
The statement for `R^{(3)}_{k,ℓ}` (the rule of `F₃(k, ℓ)`, the case `n = 0`) is in
`corollary23_a_rows` (`Corollary23.lean`).

[formalises: v145 Theorem 141 (c, the rules of A_α)] -/
theorem theorem141_c_A (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2)
    (h29 : M29b K K' ℓ) (n : ℕ) :
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ := by
  rw [ruleA_collapse K' ℓ hℓ1 hℓ h29 _ fun ρ hρ ↦ by
    rw [← frakM3t_eq_frakM3w]
    exact summable_frakM3t h2 _ n ρ (mem_Icc.1 hρ).1 (by push_cast; exact (mem_Icc.1 hρ).2)]
  congr 1
  refine sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨h1, h2'⟩ := mem_Icc.1 hρ
  rw [Aco_eq _ ℓ hℓ1 hℓ ρ h1 (by push_cast; omega), frakM3]
  rfl

end MockTheta.V152
