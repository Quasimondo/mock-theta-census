module

public import MockTheta.BlrCor58
public import MockTheta.K151C27
public import MockTheta.Corollary63
import Mathlib.Tactic

/-!
# v197 Corollary 58 (c), and the whole corollary

The lattice values of `k = 1` split as `u_j = 𝔖₀·u^a_j + 𝔖₁·u^b_j + u^c_j`, where `u^a, u^b, u^c`
are the solutions of the same three-term relation with the starting values of `½`, `½Q`, `−½Q`
(Corollary 58 (a), (b): `u₀ = −P₁ = ½𝔖₀`, `u₋₁ = −Q·P₃ = ½Q(𝔖₁ − 1)`). The rules are linear in the
lattice values, so by Corollary 27 of v151 each of the three negative cone sums is
`𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠`, with `𝔞, 𝔟, 𝔠` the rules with the lattice values `u^a, u^b, u^c`.
-/

open Finset PowerSeries WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.BlrRadial

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## Solutions of the three-term relation with any starting values -/

/-- `g_κ = u_{−κ}` for the starting values `a₀, a₁` and the inhomogeneity `c`:
`g_{κ+2} = Q^{κ+2}(g_κ − c) + Q·g_{κ+1}`. -/
noncomputable def kf_gK (a0 a1 c : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => a0
  | 1 => a1
  | κ + 2 => X ^ (2 * (κ + 2)) * (kf_gK a0 a1 c κ - c) + X ^ 2 * kf_gK a0 a1 c (κ + 1)

/-- `h_n = u_{n−1}` for `n ≥ 0`: `h_{n+2} = c − Qⁿh_{n+1} + Q^{n−1}h_n`. -/
noncomputable def kf_gN (b0 b1 c : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => b0
  | 1 => b1
  | n + 2 => c - ((sL : K⸨X⸩) ^ 2) ^ n * kf_gN b0 b1 c (n + 1) +
      ((sL : K⸨X⸩) ^ 2) ^ ((n : ℤ) - 1) * kf_gN b0 b1 c n

/-- The lattice values on `ℤ` with starting values `u₀ = a₀`, `u₋₁ = a₁` and inhomogeneity `c`. -/
noncomputable def kf_gZ (a0 a1 c : K⟦X⟧) (j : ℤ) : K⸨X⸩ :=
  if j ≤ 0 then 𝓛 (kf_gK a0 a1 c (-j).toNat) else kf_gN (𝓛 a1) (𝓛 a0) (𝓛 c) (j + 1).toNat

lemma kf_uK_eq : ∀ κ, (uK κ : K⟦X⟧) = kf_gK (uK 0) (uK 1) 1 κ
  | 0 => rfl
  | 1 => rfl
  | κ + 2 => by rw [kf_gK, ← kf_uK_eq κ, ← kf_uK_eq (κ + 1)]; rfl

lemma kf_uN_eq : ∀ n, (uN n : K⸨X⸩) = kf_gN (𝓛 (uK 1)) (𝓛 (uK 0)) 1 n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [uN, kf_gN, kf_uN_eq n, kf_uN_eq (n + 1)]

lemma kf_uZ_eq (j : ℤ) : (uZ j : K⸨X⸩) = kf_gZ (uK 0) (uK 1) 1 j := by
  unfold uZ kf_gZ
  split_ifs
  · rw [kf_uK_eq]
  · rw [kf_uN_eq, map_one]

lemma kf_gK_lin (x y a0 a1 c a0' a1' c' a0'' a1'' c'' : K⟦X⟧) : ∀ κ,
    kf_gK (x * a0 + y * a0' + a0'') (x * a1 + y * a1' + a1'') (x * c + y * c' + c'') κ =
      x * kf_gK a0 a1 c κ + y * kf_gK a0' a1' c' κ + kf_gK a0'' a1'' c'' κ
  | 0 => rfl
  | 1 => rfl
  | κ + 2 => by
    simp only [kf_gK]
    rw [kf_gK_lin x y a0 a1 c a0' a1' c' a0'' a1'' c'' κ,
      kf_gK_lin x y a0 a1 c a0' a1' c' a0'' a1'' c'' (κ + 1)]
    ring

lemma kf_gN_lin (x y b0 b1 c b0' b1' c' b0'' b1'' c'' : K⸨X⸩) : ∀ n,
    kf_gN (x * b0 + y * b0' + b0'') (x * b1 + y * b1' + b1'') (x * c + y * c' + c'') n =
      x * kf_gN b0 b1 c n + y * kf_gN b0' b1' c' n + kf_gN b0'' b1'' c'' n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [kf_gN]
    rw [kf_gN_lin x y b0 b1 c b0' b1' c' b0'' b1'' c'' n,
      kf_gN_lin x y b0 b1 c b0' b1' c' b0'' b1'' c'' (n + 1)]
    ring

lemma kf_gZ_lin (x y a0 a1 c a0' a1' c' a0'' a1'' c'' : K⟦X⟧) (j : ℤ) :
    kf_gZ (x * a0 + y * a0' + a0'') (x * a1 + y * a1' + a1'') (x * c + y * c' + c'') j =
      𝓛 x * kf_gZ a0 a1 c j + 𝓛 y * kf_gZ a0' a1' c' j + kf_gZ a0'' a1'' c'' j := by
  unfold kf_gZ
  split_ifs
  · rw [kf_gK_lin, map_add, map_add, map_mul, map_mul]
  · simp only [map_add, map_mul]
    rw [kf_gN_lin]

/-- `Q^κ ∣ g_κ` when `Q ∣ a₁`. -/
lemma kf_dvd_gK (a0 a1 c : K⟦X⟧) (h : (X : K⟦X⟧) ^ 2 ∣ a1) :
    ∀ κ, (X : K⟦X⟧) ^ (2 * κ) ∣ kf_gK a0 a1 c κ
  | 0 => by simp
  | 1 => by simpa [kf_gK] using h
  | κ + 2 => by
    rw [kf_gK]
    refine dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ le_rfl) _) ?_
    rw [show 2 * (κ + 2) = 2 + 2 * (κ + 1) by ring, pow_add]
    exact mul_dvd_mul_left _ (kf_dvd_gK a0 a1 c h (κ + 1))

/-- The values at `j > 0` are power series when `Q ∣ a₁`. -/
lemma kf_gN_coe (a0 a1 c : K⟦X⟧) (h : (X : K⟦X⟧) ^ 2 ∣ a1) :
    ∀ n, ∃ f : K⟦X⟧, kf_gN (𝓛 a1) (𝓛 a0) (𝓛 c) n = 𝓛 f := by
  obtain ⟨b, rfl⟩ := h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨_, rfl⟩
    | 1 => exact ⟨_, rfl⟩
    | 2 =>
      refine ⟨c - a0 + b, ?_⟩
      have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
      simp only [kf_gN, pow_zero, one_mul, Nat.cast_zero, zero_sub, zpow_neg_one]
      rw [map_add, map_sub, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl]
      field_simp
    | m + 3 =>
      obtain ⟨f, hf⟩ := ih (m + 2) (by omega)
      obtain ⟨g, hg⟩ := ih (m + 1) (by omega)
      refine ⟨c - X ^ (2 * (m + 1)) * f + X ^ (2 * m) * g, ?_⟩
      rw [kf_gN, hf, hg, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, zpow_natCast]
      simp only [map_add, map_sub, map_mul, map_pow]
      rw [show (𝓛 X : K⸨X⸩) = sL from rfl]
      ring

lemma kf_v_gZ (a0 a1 c : K⟦X⟧) (h : (X : K⟦X⟧) ^ 2 ∣ a1) (j : ℤ) :
    Valued.v (kf_gZ a0 a1 c j) ≤ exp (2 * j) ∧ Valued.v (kf_gZ a0 a1 c j) ≤ 1 := by
  unfold kf_gZ
  split_ifs with hj
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, j = -κ := ⟨(-j).toNat, by omega⟩
    rw [neg_neg, Int.toNat_natCast]
    obtain ⟨g, hg⟩ := kf_dvd_gK a0 a1 c h κ
    have hv : Valued.v (𝓛 (kf_gK a0 a1 c κ)) ≤ exp (2 * -(κ : ℤ)) := by
      rw [hg, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_mul, map_pow, v_sL]
      calc _ ≤ exp (-1) ^ (2 * κ) * 1 := mul_le_mul' le_rfl (v_coe_le_one g)
        _ = _ := by rw [mul_one, ← exp_nsmul]; congr 1; ring
    exact ⟨hv, hv.trans (by rw [← exp_zero, exp_le_exp]; omega)⟩
  · obtain ⟨f, hf⟩ := kf_gN_coe a0 a1 c h (j + 1).toNat
    rw [hf]
    exact ⟨(v_coe_le_one f).trans (by rw [← exp_zero, exp_le_exp]; omega), v_coe_le_one f⟩

/-! ## The split of the lattice values -/

/-- `u^a`: the solution with `u^a₀ = ½`, `u^a₋₁ = 0` of the homogeneous relation. -/
noncomputable def kf_ua : ℤ → K⸨X⸩ := kf_gZ (C (2⁻¹ : K)) 0 0

/-- `u^b`: the solution with `u^b₀ = 0`, `u^b₋₁ = ½Q` of the homogeneous relation. -/
noncomputable def kf_ub : ℤ → K⸨X⸩ := kf_gZ 0 (C (2⁻¹ : K) * X ^ 2) 0

/-- `u^c`: the solution with `u^c₀ = 0`, `u^c₋₁ = −½Q` of the relation itself. -/
noncomputable def kf_uc : ℤ → K⸨X⸩ := kf_gZ 0 (-(C (2⁻¹ : K) * X ^ 2)) 1

/-- `u_j = 𝔖₀·u^a_j + 𝔖₁·u^b_j + u^c_j` for every `j ∈ ℤ`. -/
lemma kf_uZ_split (h2 : (2 : K) ≠ 0) (j : ℤ) :
    (uZ j : K⸨X⸩) = 𝓛 (bld_Sf K 0) * kf_ua j + 𝓛 (bld_Sf K 1) * kf_ub j + kf_uc j := by
  obtain ⟨b0, b1⟩ := corollary58_b (K := K) h2
  have hC := two_mul_C_inv (K := K) h2
  have e0 : (uK 0 : K⟦X⟧) = bld_Sf K 0 * C (2⁻¹ : K) + bld_Sf K 1 * 0 + 0 := by
    simp only [uK, mul_zero, add_zero]
    linear_combination (-C (2⁻¹ : K)) * b0 + Nminus 3 1 * hC
  have e1 : (uK 1 : K⟦X⟧) = bld_Sf K 0 * 0 + bld_Sf K 1 * (C (2⁻¹ : K) * X ^ 2) +
      -(C (2⁻¹ : K) * X ^ 2) := by
    simp only [uK, mul_zero, zero_add]
    linear_combination (-(C (2⁻¹ : K) * X ^ 2)) * b1 + X ^ 2 * Nminus 1 1 * hC
  have e2 : (1 : K⟦X⟧) = bld_Sf K 0 * 0 + bld_Sf K 1 * 0 + 1 := by ring
  rw [kf_uZ_eq, e0, e1, e2, kf_gZ_lin]
  rfl

lemma kf_v_split :
    (∀ j, Valued.v (kf_ua (K := K) j) ≤ exp (2 * j) ∧ Valued.v (kf_ua (K := K) j) ≤ 1) ∧
    (∀ j, Valued.v (kf_ub (K := K) j) ≤ exp (2 * j) ∧ Valued.v (kf_ub (K := K) j) ≤ 1) ∧
    (∀ j, Valued.v (kf_uc (K := K) j) ≤ exp (2 * j) ∧ Valued.v (kf_uc (K := K) j) ≤ 1) :=
  ⟨kf_v_gZ _ _ _ (by simp), kf_v_gZ _ _ _ (dvd_mul_left _ _),
    kf_v_gZ _ _ _ ((dvd_mul_left _ _).neg_right)⟩

/-! ## The rules are linear in the lattice values -/

lemma kf_Lam_lin (x y : K⸨X⸩) (u1 u2 u3 : ℤ → K⸨X⸩) (P : LaurentPolynomial K⸨X⸩) :
    Lam (fun j ↦ x * u1 j + y * u2 j + u3 j) P = x * Lam u1 P + y * Lam u2 P + Lam u3 P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | C_mul_T n a => simp only [Lam_CT]; ring

lemma kf_group_lin (ℓ b K' : ℕ) (hb : b ≤ 1) (x y : K⸨X⸩) {u u1 u2 u3 : ℤ → K⸨X⸩}
    (hu : u = fun j ↦ x * u1 j + y * u2 j + u3 j) (h : ∀ i, Valued.v (u i) ≤ 1)
    (h1 : ∀ i, Valued.v (u1 i) ≤ 1) (h2 : ∀ i, Valued.v (u2 i) ≤ 1)
    (h3 : ∀ i, Valued.v (u3 i) ≤ 1) (W : LaurentPolynomial K⸨X⸩) :
    ∑' d : Fin (K' + 1) → ℕ, constH ℓ b K' (extD d) *
        Lam u (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K')) =
      x * ∑' d : Fin (K' + 1) → ℕ, constH ℓ b K' (extD d) *
        Lam u1 (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K')) +
      y * ∑' d : Fin (K' + 1) → ℕ, constH ℓ b K' (extD d) *
        Lam u2 (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K')) +
      ∑' d : Fin (K' + 1) → ℕ, constH ℓ b K' (extD d) *
        Lam u3 (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K')) := by
  have H := hasSum_group (K := K) ℓ b K' hb h W
  have H1 := hasSum_group (K := K) ℓ b K' hb h1 W
  have H2 := hasSum_group (K := K) ℓ b K' hb h2 W
  have H3 := hasSum_group (K := K) ℓ b K' hb h3 W
  refine H.unique ((((H1.mul_left x).add (H2.mul_left y)).add H3).congr_fun fun q ↦ ?_)
  rw [hu, kf_Lam_lin]
  ring

/-! ## Corollary 58 (c) -/

local notation "𝔖₀" => 𝓛 (bld_Sf K 0)
local notation "𝔖₁" => 𝓛 (bld_Sf K 1)

lemma kf_ruleB_split (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    ruleB K' ℓ W = 𝔖₀ * ruleBg kf_ua K' ℓ W + 𝔖₁ * ruleBg kf_ub K' ℓ W + ruleBg kf_uc K' ℓ W :=
  kf_group_lin ℓ 0 K' (by norm_num) 𝔖₀ 𝔖₁ (funext (kf_uZ_split h2)) v_uZ_le_one
    (fun i ↦ (kf_v_split.1 i).2) (fun i ↦ (kf_v_split.2.1 i).2) (fun i ↦ (kf_v_split.2.2 i).2) W

lemma kf_ruleA_split (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    ruleA K' ℓ W = 𝔖₀ * ruleAg kf_ua K' ℓ W + 𝔖₁ * ruleAg kf_ub K' ℓ W + ruleAg kf_uc K' ℓ W := by
  refine kf_group_lin ℓ 1 K' le_rfl 𝔖₀ 𝔖₁ (funext fun j ↦ ?_) (v_uAg_le_one v_uZ_le)
    (v_uAg_le_one fun i ↦ (kf_v_split.1 i).1) (v_uAg_le_one fun i ↦ (kf_v_split.2.1 i).1)
    (v_uAg_le_one fun i ↦ (kf_v_split.2.2 i).1) (-LaurentPolynomial.T (-1) * W)
  simp only [uAg, kf_uZ_split h2]
  ring

/-- **Corollary 58 (c)** (v197): every negative cone sum `𝒩⁻_{(2k+1,β)}`, `𝒩⁻_{(3,β)}`,
`𝒩⁻_{(1,β)}` of the first family is `𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠`, with `𝔞, 𝔟, 𝔠` multiple sums of Gaussian
binomials: the rules of `F₁`, `A₃`, `F₃` taken with the lattice values `u^a, u^b, u^c` in place of
`u` (`𝒩⁻_{(2k+1,β)} = −rule(F₁)`, `𝒩⁻_{(3,β)} = rule(A₃)`, `𝒩⁻_{(1,β)} = rule(F₃)`).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`,
`β = 2k + 1 − 2ℓ`; `𝔖₀`, `𝔖₁` are `bld_Sf K 0`, `bld_Sf K 1`; `u^a, u^b, u^c` are `kf_ua`, `kf_ub`,
`kf_uc` (the solutions of the three-term relation with starting values `½`, `½Q`, `−½Q` at
`u₀`, `u₋₁`, the last one inhomogeneous; for `j ≤ 0` they are `½Q^{−j}` times the polynomials
`a_j, b_j, c_j` of (a)); the rules with any lattice values are `ruleBg`, `ruleAg` (Corollary 63's
file), each a sum over the tuples `d` of products of Gaussian binomials (`constH`) with finite
combinations of the lattice values. Uses Corollary 27 of v151 (`corollary27`) and (a), (b).

[formalises: v197 Corollary 58 (c)] -/
theorem corollary58_c (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * -ruleBg kf_ua K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      𝔖₁ * -ruleBg kf_ub K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      -ruleBg kf_uc K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) ∧
    𝓛 (NminusG (K' + 2) 3 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * ruleAg kf_ua K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      𝔖₁ * ruleAg kf_ub K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      ruleAg kf_uc K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) ∧
    𝓛 (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * ruleAg kf_ua K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) +
      𝔖₁ * ruleAg kf_ub K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) +
      ruleAg kf_uc K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) := by
  obtain ⟨⟨hB, hA1, hA0⟩, -⟩ := corollary27 (K := K) h2 K' ℓ hℓ1 hℓ
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_neg (𝓛 _), ← hB, kf_ruleB_split h2]; ring
  · rw [← hA1, kf_ruleA_split h2]
  · rw [← hA0, kf_ruleA_split h2]

/-- **Corollary 58** (v197), (a), (b) and (c): `A′₀ = 𝔖₀`, `A′₋₁ = 𝔖₁ − 1` and every `A′_j`
(so every lattice value) is `a_j𝔖₀ + b_j𝔖₁ + c_j`; `P₁ = −½𝔖₀`, `P₃ = ½ − ½𝔖₁`; every negative cone
sum `𝒩⁻_{(2k+1,β)}`, `𝒩⁻_{(3,β)}`, `𝒩⁻_{(1,β)}` is `𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠`.

Scope: (a), (b) in `K[[s]]` as `BlrRadial.corollary58`; (c) in `K((s))` as `corollary58_c`; `K` a
field with `2 ≠ 0`, `Q = s²`, `k = K' + 2`, `1 ≤ ℓ ≤ k`.

[formalises: v197 Corollary 58] -/
theorem corollary58_whole (h2 : (2 : K) ≠ 0) :
    ((((Ap 0 : K⟦X⟧) = bld_Sf K 0 ∧ (Ap (-1) : K⟦X⟧) = bld_Sf K 1 - 1) ∧
      ∀ j : ℤ, (Ap j : K⟦X⟧) = bld_evT (bld_abc j) ∧
        blb_Ghat (K := K) j = (2⁻¹ : K) • (X ^ (2 * blb_c j) * bld_evT (bld_abc j))) ∧
    2 * (Nminus 3 1 : K⟦X⟧) = -bld_Sf K 0 ∧ 2 * (Nminus 1 1 : K⟦X⟧) = 1 - bld_Sf K 1) ∧
    ∀ K' ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
    𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * -ruleBg kf_ua K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      𝔖₁ * -ruleBg kf_ub K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      -ruleBg kf_uc K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) ∧
    𝓛 (NminusG (K' + 2) 3 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * ruleAg kf_ua K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      𝔖₁ * ruleAg kf_ub K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) +
      ruleAg kf_uc K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) ∧
    𝓛 (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) =
      𝔖₀ * ruleAg kf_ua K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) +
      𝔖₁ * ruleAg kf_ub K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) +
      ruleAg kf_uc K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) :=
  ⟨BlrRadial.corollary58 h2, fun K' ℓ h1 h ↦ corollary58_c h2 K' ℓ h1 h⟩

end MockTheta.V152
