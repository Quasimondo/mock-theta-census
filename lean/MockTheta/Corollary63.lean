module

public import MockTheta.Corollary28
public import MockTheta.Theorem208
public import MockTheta.LemmaP211
import MockTheta.LemmaP118
import MockTheta.Corollary23
import Mathlib.Tactic

/-!
# Corollary 63 (v200): the rules of `F₂(k, ℓ)` and `F₄(k, ℓ)` give the negative cone sums

The rule of v101 for the second family (v196 §4) is the rule of `Rule.lean` with the lattice
values `V_j` of v196 in place of `u_j`: at `q = 1/Q`, `(−1)ⁿ(q²; q²)_n = Q^{−n(n+1)}(Q²; Q²)_n`
and `2(−q)ⁿ(q²; q²)_{n−1} = −2Q^{−n²}(Q²; Q²)_{n−1}`, so `rule(F₂(k, ℓ))` is the rule of `B_α`
with the weight `1` and `rule(F₄(k, ℓ))` is twice the rule of `A_α` with the weight `x`, both
with `V`. The collapse of Corollary 21 of v144 uses of the lattice values only their orders
(`ord u_{−κ} ≥ κ`), which `V_{−κ} = ½Q^κ𝒜_{−κ}` has too (v198 §4). Here the rules and the collapse
are written for any lattice values `u : ℤ → K((s))` with these orders (`ruleBg`, `ruleAg`,
`ruleBg_collapse`, `ruleAg_collapse`), and `ruleB = ruleBg uZ`, `ruleA = ruleAg uZ`. With the row
sums of Theorem 208 (`theorem208_rows`) this gives Corollary 63.

The rules of `F₂`, `F₄` read `V_j` only at `j ≤ 0` (v196 §4: the weights `1` and `x·x⁻¹` times
polynomials in `x`); `uVZ` is `0` at `j > 0`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## The rules with any lattice values -/

/-- The values `Q^{j−1}u_{j−1}` that the rule gives to `Σ_{n≥1} Q^{jn}·Q^{−n²}(Q)_{n−1}`, for
lattice values `u`. -/
noncomputable def uAg (u : ℤ → K⸨X⸩) (j : ℤ) : K⸨X⸩ := ((sL : K⸨X⸩) ^ 2) ^ (j - 1) * u (j - 1)

/-- The rule of `B_α(k, ℓ)` (`k = K' + 2`) with the weight `W` and the lattice values `u`. -/
noncomputable def ruleBg (u : ℤ → K⸨X⸩) (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) : K⸨X⸩ :=
  ∑' d : Fin (K' + 1) → ℕ, constH ℓ 0 K' (extD d) *
    Lam u (W * nPoly (cN ℓ 0 (extD d) K') (nN (extD d) K'))

/-- The rule of `A_α(k, ℓ)` (`k = K' + 2`) with the weight `W` and the lattice values `u`. -/
noncomputable def ruleAg (u : ℤ → K⸨X⸩) (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) : K⸨X⸩ :=
  ∑' d : Fin (K' + 1) → ℕ, constH ℓ 1 K' (extD d) *
    Lam (uAg u) (-LaurentPolynomial.T (-1) * W * nPoly (cN ℓ 1 (extD d) K') (nN (extD d) K'))

lemma ruleB_eq_ruleBg (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    ruleB K' ℓ W = ruleBg uZ K' ℓ W := rfl

lemma ruleA_eq_ruleAg (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    ruleA K' ℓ W = ruleAg uZ K' ℓ W := rfl

/-! ## The lattice values `V_j` of the second family -/

/-- The lattice values of the second family on `ℤ`: `V_j = ½Q^{−j}𝒜_j` for `j ≤ 0` (`uV`); the
rules of `F₂`, `F₄` do not read the values at `j > 0` (v196 §4), which are put to `0`. -/
noncomputable def uVZ (j : ℤ) : K⸨X⸩ := if j ≤ 0 then 𝓛 (uV (-j).toNat) else 0

lemma uVZ_neg (κ : ℕ) : uVZ (K := K) (-(κ : ℤ)) = 𝓛 (uV κ) := by
  simp only [uVZ, show -(κ : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma v_uVZ_le (j : ℤ) : Valued.v (uVZ (K := K) j) ≤ exp (2 * j) := by
  rcases le_or_gt j 0 with h | h
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, j = -κ := ⟨(-j).toNat, by omega⟩
    obtain ⟨g, hg⟩ := dvd_uV (K := K) κ
    rw [uVZ_neg, hg, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_mul, map_pow, v_sL]
    calc _ ≤ exp (-1) ^ (2 * κ) * 1 := mul_le_mul' le_rfl (v_coe_le_one g)
      _ = _ := by rw [mul_one, ← exp_nsmul]; congr 1; ring
  · simp only [uVZ, show ¬ j ≤ 0 by omega, ↓reduceIte, map_zero]; exact zero_le

lemma v_uVZ_le_one (j : ℤ) : Valued.v (uVZ (K := K) j) ≤ 1 := by
  rcases le_or_gt j 0 with h | h
  · exact (v_uVZ_le j).trans (by rw [← exp_zero, exp_le_exp]; omega)
  · simp only [uVZ, show ¬ j ≤ 0 by omega, ↓reduceIte, map_zero]; exact zero_le

lemma v_uAg_le_one {u : ℤ → K⸨X⸩} (hu : ∀ j, Valued.v (u j) ≤ exp (2 * j)) (j : ℤ) :
    Valued.v (uAg u j) ≤ 1 := by
  rw [uAg, map_mul, v_Q_zpow]
  calc _ ≤ exp (-(2 * (j - 1))) * exp (2 * (j - 1)) := mul_le_mul' le_rfl (hu _)
    _ = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring

/-- `rule(F₂(k, ℓ))` (v196 §4), `k = K' + 2`: the rule of `B_α` with the weight `1` and the
lattice values `V_j` of the second family. -/
noncomputable def ruleF2 (K' ℓ : ℕ) : K⸨X⸩ := ruleBg uVZ K' ℓ 1

/-- `rule(F₄(k, ℓ))` (v196 §4), `k = K' + 2`: twice the rule of `A_α` with the weight `x` and the
lattice values `V_j` (`2(−q)ⁿ(q²; q²)_{n−1} = −2Q^{−n²}(Q²; Q²)_{n−1}` at `q = 1/Q`). -/
noncomputable def ruleF4 (K' ℓ : ℕ) : K⸨X⸩ := 2 * ruleAg uVZ K' ℓ (LaurentPolynomial.T 1)

/-! ## The collapse of `rule(B_α)` with any lattice values -/

/-- The term `κ` of `𝔑_{r,ρ}[w]` with the lattice values `u`. -/
noncomputable def frakNwg (u : ℤ → K⸨X⸩) (k : ℕ) (r ρ : ℤ) (W : LaurentPolynomial K⸨X⸩)
    (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ *
    Lam u (W * LaurentPolynomial.T κ) * 𝓛 (Pinv κ)

lemma v_Lam_Tg {u : ℤ → K⸨X⸩} (hu : ∀ j, Valued.v (u j) ≤ exp (2 * j))
    (W : LaurentPolynomial K⸨X⸩) {δ : ℤ}
    (hW : ∀ e, Valued.v (W.coeff e) * exp (-(2 * e)) ≤ exp δ) (κ : ℕ) :
    Valued.v (Lam u (W * LaurentPolynomial.T κ)) ≤ exp (δ - 2 * κ) := by
  refine v_Lam_le' _ fun j ↦ ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  calc _ ≤ Valued.v (W.coeff (j + -(κ : ℤ))) * exp (-(2 * (j + -(κ : ℤ)))) *
        exp (-(2 * (κ : ℤ))) := by
        rw [mul_assoc, ← exp_add]
        exact mul_le_mul' le_rfl ((hu _).trans (le_of_eq (by congr 1; ring)))
    _ ≤ exp δ * exp (-(2 * (κ : ℤ))) := mul_le_mul' (hW _) le_rfl
    _ = _ := by rw [← exp_add]; congr 1

lemma summable_frakNwg {u : ℤ → K⸨X⸩} (hu : ∀ j, Valued.v (u j) ≤ exp (2 * j)) (k : ℕ)
    (r ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ k + 1) (W : LaurentPolynomial K⸨X⸩) :
    Summable (frakNwg u k r ρ W) := by
  obtain ⟨δ, hδ⟩ := exists_v_coeff_le' W
  refine LaurentSeries.summable_of_valuation_le δ fun κ ↦ ?_
  rw [frakNwg, map_mul, map_mul]
  calc _ ≤ exp (κ : ℤ) * exp (δ - 2 * κ) * 1 :=
        mul_le_mul' (mul_le_mul' (v_sL_Xt k κ r ρ h0 h1) (v_Lam_Tg hu W hδ κ)) (v_coe_le_one _)
    _ = _ := by rw [mul_one, ← exp_add]; congr 1; ring

lemma Tgen_mul_eq_g (u : ℤ → K⸨X⸩) (K' ℓ : ℕ) (h29 : M29a K K' ℓ) (W : LaurentPolynomial K⸨X⸩)
    (s κ : ℕ) :
    Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ * Lam u (W * LaurentPolynomial.T (κ : ℤ)) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), alphaS (K' + 2) ℓ ρ s * frakNwg u (K' + 2) 1 ρ W κ := by
  have hP : ∀ n : ℕ, 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_n) * 𝓛 (Pinv n) = 1 := fun n ↦ by
    rw [← map_mul, poch_mul_Pinv, map_one]
  have hT : Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ = (-1) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) *
      ((-1 : K⸨X⸩) ^ s * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ) := by
    have h1 : ((-1 : K⸨X⸩) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc _ = ((-1 : K⸨X⸩) ^ s) ^ 2 * (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (Pinv s)) *
          (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) * 𝓛 (Pinv κ)) * Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ := by
          rw [hP, hP, h1]; ring
      _ = _ := by ring
  rw [hT, h29 s κ, mul_sum, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ ?_
  have key := sL_E₁_Xt (K := K) (K' + 2) κ
    ((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) ρ
  rw [show (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) =
    (s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2 +
      ((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) by ring]
  calc _ = (-1) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) * Xq (K' + 2) s ℓ ρ *
        Lam u (W * LaurentPolynomial.T (κ : ℤ)) *
        ((sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2 +
          ((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2)) / 2) * Xt (K' + 2) κ 1 ρ) := by ring
    _ = _ := by rw [key, alphaS, frakNwg]; ring

/-- The collapse of `rule(B_α)` with lattice values `u` of order `ord u_j ≥ −j` (Theorem 141 (c)
of v145 with `u` in place of the lattice values of the first family):
`rule = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}[W]`. -/
theorem ruleBg_collapse {u : ℤ → K⸨X⸩} (hu1 : ∀ j, Valued.v (u j) ≤ 1)
    (hu : ∀ j, Valued.v (u j) ≤ exp (2 * j)) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2)
    (h29 : M29a K K' ℓ) (W : LaurentPolynomial K⸨X⸩) :
    ruleBg u K' ℓ W =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * ∑' κ, frakNwg u (K' + 2) 1 ρ W κ := by
  set f := fun q : ℤ × ℤ ↦
    Tgen (K := K) ℓ 0 K' (q.1 + q.2) q.2 * Lam u (W * LaurentPolynomial.T q.2) with hf_def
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
  have hN := (hg.hasSum_iff hf).2 (hasSum_group (K := K) ℓ 0 K' (by norm_num) hu1 W)
  have hR : HasSum (fun p : ℕ × ℕ ↦ ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      alphaS (K' + 2) ℓ ρ p.1 * frakNwg u (K' + 2) 1 ρ W p.2)
      (∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * ∑' κ, frakNwg u (K' + 2) 1 ρ W κ) :=
    hasSum_sum fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
      exact (summable_alphaS (K := K) _ ℓ ρ hℓ1 hℓ h1
        (by push_cast; omega)).hasSum.mul_of_nonarchimedean
        (summable_frakNwg hu _ 1 ρ (by omega) (by push_cast; omega) W).hasSum
  have hC : ruleBg u K' ℓ W =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * ∑' κ, frakNwg u (K' + 2) 1 ρ W κ := by
    refine hN.unique ?_
    convert hR using 1
    funext p
    exact Tgen_mul_eq_g u K' ℓ h29 W p.1 p.2
  rw [hC]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
  rw [Aco_eq _ ℓ hℓ1 hℓ ρ h1 (by push_cast; omega)]

/-! ## The collapse of `rule(A_α)` with any lattice values -/

/-- `Λ_{u^A}[−x⁻¹·w·x^κ] = −Q^{−κ−1}·Λ_u[Q·x^κ·w(x/Q)]` for any lattice values `u`. -/
lemma Lam_uAg_eq (u : ℤ → K⸨X⸩) (W : LaurentPolynomial K⸨X⸩) (κ : ℤ) :
    Lam (uAg u) (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T κ) =
      -((sL : K⸨X⸩) ^ 2) ^ (-κ - 1) * Lam u (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) *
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
      Lam_CT, Lam_CT, uAg, show -(-1 + n + κ) - 1 = -(κ + n) by ring, inv_zpow',
      show ((sL : K⸨X⸩) ^ 2) ^ (-(κ + n)) =
        ((sL : K⸨X⸩) ^ 2) ^ (-κ - 1) * ((sL : K⸨X⸩) ^ 2) ^ (1 : ℤ) * ((sL : K⸨X⸩) ^ 2) ^ (-n) by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring,
      zpow_one]
    ring

/-- The term `λ` of `𝔐³_ρ[w]` (Theorem 148) with the lattice values `u`. -/
noncomputable def frakM3g (u : ℤ → K⸨X⸩) (k : ℕ) (ρ : ℤ) (W : LaurentPolynomial K⸨X⸩) (l : ℕ) :
    K⸨X⸩ :=
  sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
    Xt k l 1 ((k : ℤ) + 1 - ρ) *
    Lam u (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T l *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ W) *
    𝓛 (Pinv l)

lemma Tgen_mul_eq_Ag (u : ℤ → K⸨X⸩) (K' ℓ : ℕ) (h29 : M29b K K' ℓ) (W : LaurentPolynomial K⸨X⸩)
    (s κ : ℕ) :
    Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ *
        Lam (uAg u) (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T (κ : ℤ)) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), -(sL * alphaS (K' + 2) ℓ ρ s) * frakM3g u (K' + 2) ρ W κ := by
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
  rw [hT, h29 s κ, Lam_uAg_eq, mul_sum, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ ?_
  have key := sL_E₃_Xt (K := K) (K' + 2) s κ ℓ ρ
  push_cast at key
  rw [show (2 : ℤ) * ((K' : ℤ) + 1) = 2 * ((K' : ℤ) + 2 - 1) by ring,
    show ((K' : ℤ) + 2 + 1 - ρ) = (K' : ℤ) + 2 + 1 - ρ from rfl]
  rw [alphaS, frakM3g]
  push_cast
  set A := (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + cAl' ℓ ρ) / 2 + 1)
  set B := (sL : K⸨X⸩) ^ ((((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) - (ρ - ((K' : ℤ) + 2) + 1) ^ 2
    - 2 * ((K' : ℤ) + 2) + 2) / 2)
  set c1 := (-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) * Xq (K' + 2) s ℓ ρ *
    -(Lam u (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (κ : ℤ) *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ W))
  have hs : (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + cAl' ℓ ρ) / 2 + 1) =
      sL ^ (((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) / 2) * sL := by
    rw [zpow_add_one₀ sL_ne_zero, cAl', ← add_assoc]
  linear_combination (c1 * ((sL : K⸨X⸩) ^ 2) ^ (-(κ : ℤ) - 1)) * key +
    (c1 * A * B * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ)) * hz +
    (c1 * B * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ)) * hs

/-- The collapse of `rule(A_α)` with lattice values `u` of order `ord u_j ≥ −j` (Theorem 141 (c)
of v145 with `u`): `rule = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[W]` whenever the sums `𝔐³_ρ[W]` converge. -/
theorem ruleAg_collapse {u : ℤ → K⸨X⸩} (hu : ∀ j, Valued.v (u j) ≤ exp (2 * j)) (K' ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (h29 : M29b K K' ℓ) (W : LaurentPolynomial K⸨X⸩)
    (hW : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), Summable (frakM3g u (K' + 2) ρ W)) :
    ruleAg u K' ℓ W =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * ∑' l, frakM3g u (K' + 2) ρ W l := by
  set f := fun q : ℤ × ℤ ↦ Tgen (K := K) ℓ 1 K' (q.1 + q.2) q.2 *
    Lam (uAg u) (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T q.2) with hf_def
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
  have hN := (hg.hasSum_iff hf).2
    (hasSum_group (K := K) ℓ 1 K' le_rfl (v_uAg_le_one hu) (-LaurentPolynomial.T (-1) * W))
  have hR : HasSum (fun p : ℕ × ℕ ↦ ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      -(sL * alphaS (K' + 2) ℓ ρ p.1) * frakM3g u (K' + 2) ρ W p.2)
      (∑ ρ ∈ Icc (1 : ℤ) (K' + 2), -(sL * Aco (K' + 2) ℓ ρ) * ∑' l, frakM3g u (K' + 2) ρ W l) :=
    hasSum_sum fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
      exact ((summable_alphaS (K := K) _ ℓ ρ hℓ1 hℓ h1
        (by push_cast; omega)).hasSum.mul_left sL).neg.mul_of_nonarchimedean (hW ρ hρ).hasSum
  have hC : ruleAg u K' ℓ W = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      -(sL * Aco (K' + 2) ℓ ρ) * ∑' l, frakM3g u (K' + 2) ρ W l := by
    refine hN.unique ?_
    convert hR using 1
    funext p
    exact Tgen_mul_eq_Ag u K' ℓ h29 W p.1 p.2
  rw [hC, mul_sum]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
  rw [Aco_eq _ ℓ hℓ1 hℓ ρ h1 (by push_cast; omega)]
  ring

/-! ## The top row with `V` (Lemma P118 of v144) -/

/-- `Λ_V[Q·x^M·w(x/Q)]` for `w = x`: `V_{−(M+1)}`. -/
lemma Lam_T1_V (M : ℕ) :
    Lam uVZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (M : ℤ) *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (LaurentPolynomial.T 1)) = 𝓛 (uV (M + 1)) := by
  rw [sb_T, Units.val_zpow_eq_zpow_val, qv_eq, zpow_one,
    show LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (M : ℤ) *
      (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2)⁻¹ * LaurentPolynomial.T 1) =
      LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (sL ^ 2)⁻¹) * LaurentPolynomial.T ((M + 1 : ℕ) : ℤ) by
        rw [map_mul, Nat.cast_succ, LaurentPolynomial.T_add]; ring,
    Lam_CT, uVZ_neg, mul_inv_cancel₀ (pow_ne_zero 2 sL_ne_zero), one_mul]

/-- The term `κ = M + 1` of `𝔑_{k+1,ρ}[V]` is `Q^{(k+1)/2}` times the term `λ = M` of `𝔐³_ρ[x]`
with `V` (as `frakT_top` of `Corollary23.lean`). -/
lemma frakTV_top (k M : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    frakTV (K := K) k ((k : ℤ) + 1) ρ (M + 1) =
      sL ^ ((k : ℤ) + 1) * frakM3g uVZ k ρ (LaurentPolynomial.T 1) M := by
  rw [frakTV, frakM3g, Lam_T1_V, Xt_eq, Xt_eq,
    lemmaP118_X _ (inv_ne_zero sL_ne_zero) k M ρ hρ]
  set X0 := XX ((sL : K⸨X⸩)⁻¹ ^ 2) k M 1 ((k : ℤ) + 1 - ρ)
  by_cases hd : (2 : ℤ) ∣ (M : ℤ) + ((k : ℤ) + 1 - ρ) - 1
  · obtain ⟨d, hd⟩ := hd
    have hρ' : ρ = (M : ℤ) + k - 2 * d := by omega
    have hP := MockTheta.V152.Pinv_succ (K := K) M
    have h1 : (((M + 1 : ℕ) : ℤ) ^ 2 - 2 * ((M + 1 : ℕ) : ℤ) - (ρ - ((k : ℤ) + 1)) ^ 2) =
        (-1 - 2 * d ^ 2 + 2 * d * M + M - 2 * d) * 2 := by rw [hρ']; push_cast; ring
    have h2 : ((((M : ℤ) + 1) ^ 2 - 6 * ((M : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2)) =
        (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) * 2 := by rw [hρ']; ring
    rw [Int.ediv_eq_of_eq_mul_left two_ne_zero h1, Int.ediv_eq_of_eq_mul_left two_ne_zero h2]
    have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
    have f1 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (ρ - k - 1) = sL ^ (-2 * (ρ - k - 1)) := by
      rw [sq_zpow, inv_zpow', neg_mul]
    have f2 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1) * sL ^ (2 * (M + 1)) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hs, one_pow]
    have f3 : (sL : K⸨X⸩) ^ (-1 - 2 * d ^ 2 + 2 * d * M + M - 2 * d) *
        sL ^ (-2 * (ρ - k - 1)) = sL ^ ((k : ℤ) + 1) *
          sL ^ (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) * sL ^ (2 * (M + 1)) := by
      rw [← zpow_natCast, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, hρ']
      congr 1; push_cast; ring
    rw [f1, ← hP]
    linear_combination (-(1 - ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1)) * (X0 * 𝓛 (uV (M + 1)) *
      𝓛 (Pinv (M + 1)))) * f3 + (sL ^ ((k : ℤ) + 1) *
        sL ^ (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) *
          (X0 * 𝓛 (uV (M + 1)) * 𝓛 (Pinv (M + 1)))) * f2
  · have h0 : X0 = 0 := XX_odd _ k M 1 _ (by convert hd using 1)
    rw [h0]; simp

/-- `𝔑_{k+1,ρ}[V] = Q^{(k+1)/2}·𝔐³_ρ[x]` with `V`, and the sum `𝔐³_ρ[x]` converges. -/
theorem frakNV_top (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    HasSum (frakM3g (K := K) uVZ k ρ (LaurentPolynomial.T 1))
      ((sL ^ ((k : ℤ) + 1))⁻¹ * frakNV k ((k : ℤ) + 1) ρ) := by
  have hs := (lemmaP137V_i (K := K) h2 k ((k : ℤ) + 1) ρ hρ.1 hρ.2).1
  have h0 : frakTV (K := K) k ((k : ℤ) + 1) ρ 0 = 0 := by
    rw [frakTV, Xt_eq, XX_zero_top _ k ρ hρ]; simp
  have h1 := (hasSum_nat_add_iff' 1).2 hs
  rw [sum_range_one, h0, sub_zero] at h1
  simp only [frakTV_top k _ ρ hρ] at h1
  have := h1.mul_left (sL ^ ((k : ℤ) + 1))⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (sL_ne_zero (K := K))), one_mul]
    using this

/-! ## Corollary 63 -/

/-- **Corollary 63** (v200), Observation M78 of v196 for every `k ≥ 2`: for `1 ≤ ℓ ≤ k` and
`β = 2k + 1 − 2ℓ`, with the cone sums of `(2k + 2, 2k + 1)`:
`rule(F₂(k, ℓ)) = −½·𝒩⁻_{(2k,β)}` and `rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)}`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `k = K' + 2`. The rules are those of
v196 §4 (`ruleF2`, `ruleF4`): the tuple sums of v101 as in `Rule.lean`, with the lattice values
`V_j = ½Q^{−j}𝒜_j` (`uVZ`, read at `j ≤ 0`) in place of `u_j`. `𝒩⁻` is `NminusS`. The collapse
of Corollary 21 of v144 is redone for any lattice values with `ord u_j ≥ −j` (`ruleBg_collapse`,
`ruleAg_collapse`), the row sums are Theorem 208 (`theorem208_rows`), and Lemma P118 of v144 for
the top row with `V` is `frakNV_top`. The case `k = 1` is `corollary63_one`.

[formalises: v200 Corollary 63 (k ≥ 2)]
[formalises: v196 Observation M78 (k ≥ 2)] -/
theorem corollary63 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ruleF2 K' ℓ = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ))
      (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
    ruleF4 K' ℓ = 𝓛 (NminusS (K' + 2) 0 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) := by
  have hI : Icc (1 : ℤ) ((K' : ℤ) + 2) = Icc (1 : ℤ) ((K' + 2 : ℕ) : ℤ) := by push_cast; rfl
  have hρ : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), 1 ≤ ρ ∧ ρ ≤ ((K' + 2 : ℕ) : ℤ) := fun ρ h ↦ by
    rw [mem_Icc] at h; push_cast; omega
  constructor
  · rw [ruleF2, ruleBg_collapse v_uVZ_le_one v_uVZ_le K' ℓ hℓ1 hℓ (m29a K' ℓ hℓ1 hℓ)]
    have e : ∀ ρ, ∑' κ, frakNwg (K := K) uVZ (K' + 2) 1 ρ 1 κ = frakNV (K' + 2) 1 ρ :=
      fun ρ ↦ by
        rw [frakNV]
        congr 1
        funext κ
        rw [frakNwg, frakTV, one_mul, ← one_mul (LaurentPolynomial.T (κ : ℤ)),
          ← map_one LaurentPolynomial.C, Lam_CT, one_mul, uVZ_neg]
    simp only [e]
    rw [hI, sum_Icc_int]
    have h := theorem208_rows h2 (K' + 2) ℓ 1 hℓ1 hℓ le_rfl (by omega)
    rw [Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
      show 2 * ((K' + 2 : ℕ) : ℤ) + 2 - 2 * 1 = 2 * ((K' + 2 : ℕ) : ℤ) by ring] at h
    exact h
  · rw [ruleF4, ruleAg_collapse v_uVZ_le K' ℓ hℓ1 hℓ (m29b K' ℓ hℓ1 hℓ) _
      fun ρ h ↦ (frakNV_top h2 _ ρ (hρ ρ h)).summable]
    rw [sum_congr rfl fun ρ h ↦ by rw [(frakNV_top h2 _ ρ (hρ ρ h)).tsum_eq]]
    simp_rw [mul_left_comm _ (_ : K⸨X⸩)⁻¹]
    rw [← mul_sum, hI, sum_Icc_int]
    have h := theorem208_rows h2 (K' + 2) ℓ (K' + 2 + 1) hℓ1 hℓ (by omega) le_rfl
    rw [show 2 * ((K' + 2 : ℕ) : ℤ) + 2 - 2 * ((K' + 2 + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
      Nat.add_sub_cancel] at h
    push_cast at h ⊢
    rw [h]
    have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
    have hC : (2 : K⸨X⸩) * 𝓛 (C (2⁻¹ : K)) = 1 := by
      rw [← map_ofNat 𝓛 2, ← map_mul, two_mul_C_inv h2, map_one]
    have hz : (sL : K⸨X⸩) ^ ((K' : ℤ) + 2 + 1) = sL ^ (K' + 2) * sL := by
      rw [show ((K' : ℤ) + 2 + 1) = ((K' + 2 + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_succ]
    have e : (sL : K⸨X⸩) * (sL ^ (K' + 2) * sL)⁻¹ * sL ^ (K' + 2) = 1 := by field_simp
    rw [show (𝓛 X : K⸨X⸩) = sL from rfl, hz]
    set N := 𝓛 (NminusS (K' + 2) 0 (2 * ((K' : ℤ) + 2) + 1 - 2 * ℓ))
    linear_combination N * hC + (2 * 𝓛 (C (2⁻¹ : K)) * N) * e

/-- The cone sums of `(4, 3)` of `LemmaP211.lean` are those of `(2k + 2, 2k + 1)` at `k = 1`. -/
lemma NminusS_one (α : ℤ) : (NminusS 1 α 1 : K⟦X⟧) = Nminus2 α := by
  rw [NminusS, Nminus2]
  congr 1

/-- `V_{−κ} = −½·ỹ_κ` (Theorem 211). -/
lemma uV_eq_ytG (h2 : (2 : K) ≠ 0) (κ : ℕ) : (uV κ : K⟦X⟧) = -(C (2⁻¹ : K) * ytG γt κ) := by
  rw [uV, theorem211 h2]; ring

/-- **Corollary 63** (v200) at `k = 1` (Observation M78 of v196 at `k = 1`): the rules of `F₂(1, 1)`
and `F₄(1, 1)` are `V₀` and `−2Q⁻¹V₋₁` (v196 §4, there are no tuples), and
`V₀ = −½·𝒩⁻_{(2,1)}`, `−2Q⁻¹V₋₁ = 𝒩⁻_{(0,1)}` for `(p, P) = (4, 3)`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `V_{−κ}` is `uV κ`, `𝒩⁻` is
`NminusS 1` (equal to `Nminus2` of `LemmaP211.lean`, `NminusS_one`). This is Corollary 62
(`corollary62`) in the normalisation of the rule.

[formalises: v200 Corollary 63 (k = 1)]
[formalises: v196 Observation M78 (k = 1)] -/
theorem corollary63_one (h2 : (2 : K) ≠ 0) :
    𝓛 (uV 0) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) ∧
    -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = 𝓛 (NminusS 1 0 1) := by
  have hc := ytG_cone (K := K)
  rw [NminusS_one, NminusS_one, uV_eq_ytG h2, uV_eq_ytG h2, hc.1, hc.2]
  refine ⟨by rw [map_neg], ?_⟩
  have hC : (2 : K⸨X⸩) * 𝓛 (C (2⁻¹ : K)) = 1 := by
    rw [← map_ofNat 𝓛 2, ← map_mul, two_mul_C_inv h2, map_one]
  have hs : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero 2 sL_ne_zero
  rw [map_neg, map_mul, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl]
  have e : ((sL : K⸨X⸩) ^ 2)⁻¹ * sL ^ 2 = 1 := inv_mul_cancel₀ hs
  linear_combination 𝓛 (Nminus2 0) * hC + (2 * 𝓛 (C (2⁻¹ : K)) * 𝓛 (Nminus2 0)) * e

/-- **Corollary 63** (v200), all of it, and **Theorem 208** (v198) without its hypothesis: for
every `k ≥ 1`, `1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`, with the cone sums of `(2k + 2, 2k + 1)`,
`rule(F₂(k, ℓ)) = −½·𝒩⁻_{(2k,β)}`, `rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)}`, and
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r,β)}` for `1 ≤ r ≤ k + 1`.

Scope: as the parts: `corollary63_one` (`k = 1`, the rules `V₀` and `−2Q⁻¹V₋₁`), `corollary63`
(`k = K' + 2 ≥ 2`, the rules `ruleF2`, `ruleF4`), `theorem208_rows` (the row sums, every `k ≥ 1`);
`K` a field with `2 ≠ 0`, `Q = s²`, in `K((s))`. Observation M79, the hypothesis of Theorem 208 in
v198, is Theorem 211 of v200.

[formalises: v200 Corollary 63]
[formalises: v198 Theorem 208]
[formalises: v196 Observation M78] -/
theorem corollary63_whole (h2 : (2 : K) ≠ 0) :
    (𝓛 (uV 0) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) ∧
      -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = 𝓛 (NminusS 1 0 1)) ∧
    (∀ K' ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      ruleF2 K' ℓ = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ))
        (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      ruleF4 K' ℓ = 𝓛 (NminusS (K' + 2) 0 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    ∀ k ℓ r : ℕ, 1 ≤ ℓ → ℓ ≤ k → 1 ≤ r → r ≤ k + 1 →
      ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNV k r ρ =
        -𝓛 (C (2⁻¹ : K) * (X ^ (r - 1) * NminusS k (2 * k + 2 - 2 * r) (2 * k + 1 - 2 * ℓ))) :=
  ⟨corollary63_one h2, fun K' ℓ h1 h ↦ corollary63 h2 K' ℓ h1 h,
    fun k ℓ r h1 h hr1 hr ↦ theorem208_rows h2 k ℓ r h1 h hr1 hr⟩

end MockTheta.V152
