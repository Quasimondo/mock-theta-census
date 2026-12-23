module

public import MockTheta.K145Misc
public import MockTheta.K145T142b
public import MockTheta.LemmaP83
public import MockTheta.Corollary23
public import MockTheta.LemmaP116
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# The bridge `Q = X` → `Q = s²`; Corollary 22 (b), (c) and Corollary 26 (b) of v145, v150

Two frameworks are in use: the Rogers series `zR a b`, the sums `𝔲_±` and Theorem 111 of v104 live
in `K⸨X⸩` with `Q = X` (`pp`); the rules, the sums `𝔑_{r,ρ}`, the matrix `C_{ℓ,ρ}` and the cone
sums `𝒩⁻` live in `K((s))` with `Q = s²` (`sL`, `Qt`). The substitution `X ↦ X²`
(`QSeries.Identities.expandL 2`, here `σ₂`) is a continuous ring map from the first to the second
with `σ₂ Q = Q`; so the series of the first framework, being series in `Q`, are carried over:
`σ₂ (q;q)_∞ = (Q;Q)_∞`, `𝓛 N^{(2)}(ρ, σ) = σ₂ N(ρ, σ)` and `C_{ℓ,ρ}` is `σ₂` of Rogers' series
(`kf_C11`, …). The sums `𝔲_±` are written for any base `q` (`kf_uPq`, `kf_uMq`); at `q = Q = X` they
are the sums `uP`, `uM` of v104, and `σ₂` carries one into the other (`kf_σ_uP`).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.Theorem31 MockTheta.V104
open QSeries.Identities

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K
local notation "σ₂" => expandL (K := K) 2

/-! ## The substitution `X ↦ X²` -/

lemma kf_pp_sL : (pp : K⸨X⸩) = sL := by rw [sL, HahnSeries.ofPowerSeries_X]; rfl

lemma kf_σ_pp : σ₂ (pp : K⸨X⸩) = Qt := by
  rw [Qt_eq, ← kf_pp_sL, zpow_ofNat]; exact expandL_X

lemma kf_σ_zpow (z : ℤ) : σ₂ ((pp : K⸨X⸩) ^ z) = sL ^ (2 * z) := by
  rw [map_zpow₀, kf_σ_pp, Qt_eq, ← zpow_mul]

lemma kf_σ_poch (n : ℕ) : σ₂ (((pp : K⸨X⸩); pp)_n) = ((Qt : K⸨X⸩); Qt)_n := by
  rw [map_qPochhammer, kf_σ_pp]

lemma kf_σ_pochInf : σ₂ (((pp : K⸨X⸩); pp)_∞) = ((Qt : K⸨X⸩); Qt)_∞ := by
  rw [expandL_qPochhammerInf _ isTopNil_pp, kf_σ_pp]

lemma kf_L_Qinf : 𝓛 (Qinf : K⟦X⟧) = ((Qt : K⸨X⸩); Qt)_∞ :=
  map_qPochhammerInf_of_isTopologicallyNilpotent _ continuous_coe isTopNil_X2 isTopNil_X2

lemma kf_Qinf_ne : ((Qt : K⸨X⸩); Qt)_∞ ≠ 0 := by
  intro h
  have := congrArg 𝓛 (Qinf_mul_inv (K := K))
  rw [map_mul, kf_L_Qinf, h, zero_mul, map_one] at this
  exact zero_ne_one this

/-- `𝓛 N^{(2)}(ρ, σ) = σ₂ N(ρ, σ)`: the numerators in `K[[s]]` are those in `K⸨X⸩` at `X ↦ s²`. -/
lemma kf_Nk (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 2) :
    𝓛 (Nk 2 ρ (2 * ℓ)) = σ₂ (kf_N2 ρ (2 * ℓ)) := by
  have A := (hasSum_N1 (K := K) 2 ℓ hℓ1 hℓ ρ hρ1 hρ).map
    (HahnSeries.ofPowerSeries ℤ K) continuous_coe
  have B := (hasSum_N2 (K := K) 2 ℓ hℓ1 hℓ ρ hρ1 hρ).map
    (HahnSeries.ofPowerSeries ℤ K) continuous_coe
  have e : ∀ (e : ℤ → ℤ) (h : ∀ n, 0 ≤ e n) (n : ℤ),
      (𝓛 ∘ fun n ↦ (X : K⟦X⟧) ^ (2 * (e n).toNat)) n = σ₂ ((pp : K⸨X⸩) ^ e n) := by
    intro e h n
    rw [Function.comp_apply, coeX_pow, kf_σ_zpow]
    congr 1
    have := h n
    push_cast
    omega
  have h1 : ∀ n, 0 ≤ e1 2 ρ (2 * ℓ) n := fun n ↦
    (abs_nonneg n).trans (e1_ge 2 ρ ℓ n hρ1 hρ (by omega) (by omega))
  have h2 : ∀ n, 0 ≤ e2 2 ρ (2 * ℓ) n := fun n ↦
    (abs_nonneg n).trans (e2_ge 2 ρ ℓ n hρ1 hρ (by omega) (by omega))
  rw [funext (e _ h1)] at A
  rw [funext (e _ h2)] at B
  rw [Nk_eq 2 ℓ hℓ1 hℓ ρ hρ1 hρ, map_sub, ← A.tsum_eq, ← B.tsum_eq,
    ← A.summable.tsum_sub B.summable, kf_N2]
  have hS : Summable (fun n : ℤ ↦ ((pp : K⸨X⸩) ^ (n * (15 * n + 5 * ρ - 3 * (2 * ℓ))) -
      (pp : K⸨X⸩) ^ ((3 * n + ρ) * (5 * n + 2 * ℓ)))) :=
    ((kf_summ (K := K) (a := 15) (b := 5 * ρ - 6 * ℓ) (c := 0) (by norm_num)).sub
      (kf_summ (K := K) (a := 15) (b := 3 * (2 * ℓ) + 5 * ρ) (c := ρ * (2 * ℓ))
        (by norm_num))).congr fun n ↦ by ring_nf
  rw [expandL_tsum hS]
  refine tsum_congr fun n ↦ ?_
  rw [map_sub]
  simp only [e1, e2]
  push_cast
  ring_nf

/-- `𝓛 C_{ℓ,ρ} = (−1)^{ℓ−ρ}·s^c·σ₂ (zR)` from Corollary 22 (a). -/
lemma kf_Cm (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 2) (z : K⸨X⸩)
    (hz : ((pp : K⸨X⸩); pp)_∞ * z = kf_N2 ρ (2 * ℓ)) :
    𝓛 (Cm 2 ℓ ρ) = 𝓛 ((((ℓ : ℤ) - ρ).negOnePow : K⟦X⟧) * X ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat)) *
      σ₂ z := by
  have hE := kf_Qinf_ne (K := K)
  rw [Cm, Cco, map_mul, map_mul, kf_Nk ℓ hℓ1 hℓ ρ hρ1 hρ, ← hz, map_mul (expandL 2),
    kf_σ_pochInf, map_Qinf_inv]
  field_simp

lemma kf_C11 : 𝓛 (Cm 2 1 1 : K⟦X⟧) = σ₂ (zR 0 0) := by
  rw [kf_Cm 1 le_rfl (by norm_num) 1 le_rfl (by norm_num) _ corollary22_a.1]
  simp

lemma kf_C12 : 𝓛 (Cm 2 1 2 : K⟦X⟧) = -(sL * σ₂ (zR 0 1)) := by
  rw [kf_Cm 1 le_rfl (by norm_num) 2 (by norm_num) le_rfl _ corollary22_a.2.1]
  norm_num [Int.negOnePow_neg]
  exact Or.inl kf_pp_sL

lemma kf_C21 : 𝓛 (Cm 2 2 1 : K⟦X⟧) = -(sL ^ 2 * σ₂ (zR 1 1)) := by
  rw [kf_Cm 2 (by norm_num) le_rfl 1 le_rfl (by norm_num) _ corollary22_a.2.2.2]
  norm_num
  left
  rw [← kf_pp_sL]
  change _ = (HahnSeries.single (1 : ℤ) (1 : K)) ^ 2
  rw [HahnSeries.single_pow]
  norm_num

lemma kf_C22 : 𝓛 (Cm 2 2 2 : K⟦X⟧) = sL * σ₂ (zR 1 0) := by
  rw [kf_Cm 2 (by norm_num) le_rfl 2 (by norm_num) le_rfl _ corollary22_a.2.2.1]
  norm_num
  exact Or.inl kf_pp_sL

/-! ## The sums `𝔲_±` in any base -/

/-- `𝔲₊ = Σ_i q^{i²−i}u_{−2i}/(q)_{2i}` in the base `q` (`u κ` is `u_{−κ}`). -/
noncomputable def kf_uPq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ ((i : ℤ) ^ 2 - i) * u (2 * i) / (q; q)_(2 * i)

/-- `𝔲₋ = Σ_i q^{i²}u_{−2i−1}/(q)_{2i+1}` in the base `q`. -/
noncomputable def kf_uMq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ ((i : ℤ) ^ 2) * u (2 * i + 1) / (q; q)_(2 * i + 1)

lemma kf_uP_pp (u : ℕ → K⸨X⸩) : uP u = kf_uPq pp u := rfl

lemma kf_uM_pp (u : ℕ → K⸨X⸩) : uM u = kf_uMq pp u := rfl

lemma kf_σ_zpow' (z : ℤ) : σ₂ ((pp : K⸨X⸩) ^ z) = (Qt : K⸨X⸩) ^ z := by
  rw [map_zpow₀, kf_σ_pp]

/-- `X ↦ X²` carries the sums `𝔲_±` of v104 (base `Q = X`) to those in the base `Q = s²`. -/
lemma kf_σ_uP {u : ℕ → K⸨X⸩} (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    σ₂ (uP u) = kf_uPq Qt (fun κ ↦ σ₂ (u κ)) ∧ σ₂ (uM u) = kf_uMq Qt (fun κ ↦ σ₂ (u κ)) := by
  constructor
  · rw [uP, expandL_tsum (summable_g u hu (fun i ↦ (i : ℤ) ^ 2 - i) (fun i ↦ 2 * i)
      (fun i ↦ 2 * i) 1 fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]), kf_uPq]
    refine tsum_congr fun i ↦ ?_
    rw [map_div₀, map_mul, kf_σ_zpow', kf_σ_poch]
  · rw [uM, expandL_tsum (summable_g u hu (fun i ↦ (i : ℤ) ^ 2) (fun i ↦ 2 * i + 1)
      (fun i ↦ 2 * i + 1) 1 fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]), kf_uMq]
    refine tsum_congr fun i ↦ ?_
    rw [map_div₀, map_mul, kf_σ_zpow', kf_σ_poch]

/-- The lattice values `u_{−κ}` of `k = 1`, in `K((s))`. -/
noncomputable def kf_U (κ : ℕ) : K⸨X⸩ := 𝓛 (uK κ)

lemma kf_div2 {a b : ℤ} (h : a = 2 * b) : a / 2 = b := by omega

lemma kf_Xt_one (κ : ℕ) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = 2) (h : (2 : ℤ) ∣ κ + ρ - 1) :
    Xt (K := K) 2 κ 1 ρ = 1 := by
  rw [Xt_eq, XX_two_one _ (inv_ne_zero sL_ne_zero) κ ρ hρ h]

/-- `𝔐₁ = 𝔑_{1,1} = 𝔲₊` (Corollary 22 (b)), in `K((s))`, `Q = s²`. -/
lemma kf_frakN11 : frakN (K := K) 2 1 1 = kf_uPq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_uPq]
  · refine tsum_congr fun i ↦ ?_
    rw [frakT, kf_Xt_one _ _ (Or.inl rfl) (by push_cast; omega), map_Pinv, kf_U, Qt_eq,
      ← zpow_mul, div_eq_mul_inv, kf_div2 (b := 2 * ((i : ℤ) ^ 2 - i)) (by push_cast; ring)]
    ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rw [frakT, Xt_eq_zero_of_not_dvd]
    · simp
    · rintro ⟨d, hd⟩
      exact h ⟨d.toNat, by simp only; omega⟩

/-- `𝔐₂ = 𝔑_{1,2} = Q^{−1/2}𝔲₋` (Corollary 22 (b)), in `K((s))`, `Q = s²`. -/
lemma kf_frakN12 : frakN (K := K) 2 1 2 = sL⁻¹ * kf_uMq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_uMq, ← tsum_mul_left]
  · refine tsum_congr fun i ↦ ?_
    rw [frakT, kf_Xt_one _ _ (Or.inr rfl) (by push_cast; omega), map_Pinv, kf_U, Qt_eq,
      ← zpow_mul, div_eq_mul_inv, kf_div2 (b := 2 * (i : ℤ) ^ 2 - 1) (by push_cast; ring),
      zpow_sub₀ sL_ne_zero, zpow_one]
    ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rw [frakT, Xt_eq_zero_of_not_dvd]
    · simp
    · rintro ⟨d, hd⟩
      exact h ⟨(d - 1).toNat, by simp only; omega⟩

/-! ## Corollary 22 (b) -/

lemma kf_Icc12 : Icc (1 : ℤ) 2 = {1, 2} := by
  ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega

/-- Rogers' series at `Q = s²`: `σ₂ (zR a b)`. -/
local notation "𝔷" a:max b:max => expandL (K := K) 2 (zR a b)

/-- `Σ_ρ C_{ℓ,ρ}𝔐_ρ` is the right side of Theorem 111 of v104, at `Q = s²`. -/
lemma kf_sumC (A : ℤ → K⸨X⸩) :
    ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 1 ρ) * A ρ = 𝔷 0 0 * A 1 - sL * 𝔷 0 1 * A 2 ∧
      ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 2 ρ) * A ρ = sL * 𝔷 1 0 * A 2 - sL ^ 2 * 𝔷 1 1 * A 1 := by
  rw [kf_Icc12, sum_pair (by norm_num), sum_pair (by norm_num), kf_C11, kf_C12, kf_C21, kf_C22]
  constructor <;> ring

/-- **Corollary 22 (b)** (v145): `𝔐₁ = 𝔲₊` and `𝔐₂ = Q^{−1/2}𝔲₋` (the sums of v104), and
Theorem 111 of v104 for `F₁` is `R_{2,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ`: the sum `Σ_ρ C_{ℓ,ρ}𝔐_ρ` is
`z₀₀𝔲₊ − z₀₁𝔲₋` for `ℓ = 1` and `z₁₀𝔲₋ − Q·z₁₁𝔲₊` for `ℓ = 2`, the right sides of Theorem 111;
so `R_{2,ℓ}` equals them.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = 2`, `𝔐_ρ = 𝔑_{1,ρ}` (`frakN 2 1 ρ`) with
the lattice values `u_{−κ}` of `k = 1` (`uK`), `C_{ℓ,ρ}` as `Cm`, `R_{2,ℓ}` as `ruleB 0 ℓ 1`.
`𝔲_±` are the sums of v104 in the base `Q = s²` (`kf_uPq Qt`, `kf_uMq Qt`; at the base `Q = X`
they are `uP`, `uM` of `Theorem111.lean`, `kf_uP_pp`, and `X ↦ X²` carries one into the other,
`kf_σ_uP`); `z_{ab}` are Rogers' series `zR a b` at `X ↦ s²` (`expandL 2`). The last two clauses
come from Theorem 141 (c) with M29 (a) (`theorem141_c_B`, `m29a`), not from `theorem111`, whose
lattice values would have to be series in `Q`; `R_{2,ℓ}` of `Theorem111.lean` (`R1`) is not
matched with `ruleB`.

[formalises: v145 Corollary 22 (b)] -/
theorem corollary22_b :
    frakN (K := K) 2 1 1 = kf_uPq Qt kf_U ∧ frakN (K := K) 2 1 2 = sL⁻¹ * kf_uMq Qt kf_U ∧
    ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 1 ρ) * frakN 2 1 ρ =
      𝔷 0 0 * kf_uPq Qt kf_U - 𝔷 0 1 * kf_uMq Qt kf_U ∧
    ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 2 ρ) * frakN 2 1 ρ =
      𝔷 1 0 * kf_uMq Qt kf_U - Qt * 𝔷 1 1 * kf_uPq Qt kf_U ∧
    ruleB 0 1 1 = 𝔷 0 0 * kf_uPq Qt kf_U - 𝔷 0 1 * kf_uMq Qt kf_U ∧
    ruleB 0 2 1 = 𝔷 1 0 * kf_uMq Qt kf_U - Qt * 𝔷 1 1 * kf_uPq Qt kf_U := by
  have hs := sL_ne_zero (K := K)
  obtain ⟨h1, h2⟩ := kf_sumC (K := K) (frakN 2 1)
  have e1 : ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 1 ρ) * frakN 2 1 ρ =
      𝔷 0 0 * kf_uPq Qt kf_U - 𝔷 0 1 * kf_uMq Qt kf_U := by
    rw [h1, kf_frakN11, kf_frakN12]; field_simp
  have e2 : ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 2 ρ) * frakN 2 1 ρ =
      𝔷 1 0 * kf_uMq Qt kf_U - Qt * 𝔷 1 1 * kf_uPq Qt kf_U := by
    rw [h2, kf_frakN11, kf_frakN12, Qt_eq]; field_simp
  refine ⟨kf_frakN11, kf_frakN12, e1, e2, ?_, ?_⟩
  · rw [← e1]; exact (theorem141_c_B 0 1 le_rfl (by norm_num) (m29a 0 1 le_rfl (by norm_num))).1
  · rw [← e2]; exact (theorem141_c_B 0 2 (by norm_num) le_rfl (m29a 0 2 (by norm_num) le_rfl)).1

/-! ## Corollary 22 (c) -/

/-- **Corollary 22 (c)** (v145): for `k = 2`, Observation M30 (a) of v144 for the rows
`r = 1, 2, 3` is equivalent to Observation M15 of v105 for the series `B₅` (that is `F₁`), `A₃` and
`A₁` (that is `F₃`).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, for each `ℓ = 1, 2` (`β = 5 − 2ℓ`).
M15 for the three series is `rule(B₅) = −𝒩⁻_{(5,β)}`, `rule(A₃) = +𝒩⁻_{(3,β)}`,
`rule(A₁) = +𝒩⁻_{(1,β)}` (the form of `theorem145`); M30 (a) for the row `r` is
`Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)}` (the form of `corollary26_c`). The equivalence
is proved from Corollary 21 (b) at `k = 2` (`corollary21_b`, with M29 (a) for `k = 2`), without
using that both sides hold (they do: `theorem145`, `corollary26_c`).

[formalises: v145 Corollary 22 (c)] -/
theorem corollary22_c (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) :
    (ruleB 0 ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧
      ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        𝓛 (NminusG 2 3 (5 - 2 * ℓ)) ∧
      ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
        𝓛 (NminusG 2 1 (5 - 2 * ℓ))) ↔
    (∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 1 ρ = -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧
      ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 2 ρ = -(sL * 𝓛 (NminusG 2 3 (5 - 2 * ℓ))) ∧
      ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 3 ρ =
        -(sL ^ 2 * 𝓛 (NminusG 2 1 (5 - 2 * ℓ)))) := by
  have hs := sL_ne_zero (K := K)
  obtain ⟨a, b, c⟩ := corollary21_b h2 0 ℓ hℓ1 (by omega)
  rw [a, b, c]
  norm_num
  refine fun _ ↦ and_congr ?_ ?_ <;> constructor <;> intro h
  · rw [← h]; field_simp
  · rw [h]; field_simp
  · rw [← h]; field_simp
  · rw [h]; field_simp

/-! ## Corollary 26 (b) -/

/-- `z₀₀z₁₀ − Q·z₀₁z₁₁ = 1` at `Q = s²` (Lemma P83 at `X ↦ s²`). -/
lemma kf_det2 : 𝔷 0 0 * 𝔷 1 0 - Qt * 𝔷 0 1 * 𝔷 1 1 = (1 : K⸨X⸩) := by
  have h := congrArg (expandL (K := K) 2) (lemmaP83 (K := K))
  simpa only [map_sub, map_mul, kf_σ_pp, map_one] using h

/-- The rows of Observation M30 (a) for `k = 2`, solved for `𝔑_{r,1}`, `𝔑_{r,2}`
(`C_{ℓ,ρ}` has determinant `Q^{1/2}`): with `Y_β = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)}`,
`𝔑_{r,1} = z₁₀Y₃ + z₀₁Y₁` and `𝔑_{r,2} = Q^{1/2}z₁₁Y₃ + Q^{−1/2}z₀₀Y₁`. -/
lemma kf_rows_inv (h2 : (2 : K) ≠ 0) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 3) :
    frakN (K := K) 2 r 1 = 𝔷 1 0 * -(sL ^ (r - 1) * 𝓛 (NminusG 2 (7 - 2 * r) 3)) +
        𝔷 0 1 * -(sL ^ (r - 1) * 𝓛 (NminusG 2 (7 - 2 * r) 1)) ∧
      frakN (K := K) 2 r 2 = sL * 𝔷 1 1 * -(sL ^ (r - 1) * 𝓛 (NminusG 2 (7 - 2 * r) 3)) +
        sL⁻¹ * 𝔷 0 0 * -(sL ^ (r - 1) * 𝓛 (NminusG 2 (7 - 2 * r) 1)) := by
  have hs := sL_ne_zero (K := K)
  have hd := kf_det2 (K := K)
  rw [Qt_eq, zpow_two] at hd
  have y1 := corollary26_c (K := K) h2 1 r le_rfl (by norm_num) hr1 hr
  have y2 := corollary26_c (K := K) h2 2 r (by norm_num) le_rfl hr1 hr
  have hsX : 𝓛 (X : K⟦X⟧) = sL := rfl
  rw [show Icc (1 : ℕ) 2 = {1, 2} by rfl, sum_pair (by norm_num), map_mul, map_pow, hsX]
    at y1 y2
  push_cast at y1 y2
  rw [kf_C11, kf_C12] at y1
  rw [kf_C21, kf_C22] at y2
  norm_num at y1 y2
  set A := frakN (K := K) 2 r 1
  set B := frakN (K := K) 2 r 2
  constructor
  · linear_combination (𝔷 1 0) * y1 + (𝔷 0 1) * y2 - A * hd
  · field_simp
    linear_combination (sL ^ 2 * 𝔷 1 1) * y1 + (𝔷 0 0) * y2 - sL * B * hd

/-- **Corollary 26 (b)** (v150), the identity (★) of v104: `𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)}` and
`𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `𝔲_±` are the sums of v104 over the
lattice values of `k = 1` in the base `Q = s²` (`kf_uPq Qt kf_U`, `kf_uMq Qt kf_U`, as in
`corollary22_b`), `z_{ab}` Rogers' series at `X ↦ s²`, `𝒩⁻` as `NminusG`. The proof inverts the
matrix `C_{ℓ,ρ}` (determinant `Q^{1/2}` by Lemma P83, `kf_det2`) in the row `r = 1` of
Observation M30 (a) (`corollary26_c`, which is Theorem 146 at `k = 2`, equivalent to Theorem 145
by `corollary22_c`) and uses `𝔐₁ = 𝔲₊`, `𝔐₂ = Q^{−1/2}𝔲₋` (`corollary22_b`). The analogues for
`𝔴_±` ((★₃) of v105) and `𝔳_±` are not formalised; the rows `r = 2, 3` solved for `𝔑_{r,ρ}` in the
same way are `kf_rows_inv`, but `𝔑_{2,ρ}`, `𝔑_{3,ρ}` are not matched with `𝔴_±`, `𝔳_±`.

[formalises: v150 Corollary 26 (b, (★) for 𝔲±)] -/
theorem corollary26_b (h2 : (2 : K) ≠ 0) :
    kf_uPq Qt kf_U = -(𝔷 1 0 * 𝓛 (NminusG 2 5 3)) - 𝔷 0 1 * 𝓛 (NminusG 2 5 1) ∧
      kf_uMq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓛 (NminusG 2 5 3)) - 𝔷 0 0 * 𝓛 (NminusG 2 5 1) := by
  have hs := sL_ne_zero (K := K)
  obtain ⟨h1, h2'⟩ := kf_rows_inv (K := K) h2 1 le_rfl (by norm_num)
  norm_num at h1 h2'
  rw [kf_frakN11] at h1
  rw [kf_frakN12] at h2'
  constructor
  · rw [h1]; ring
  · have e : kf_uMq Qt kf_U = sL * (sL⁻¹ * kf_uMq (K := K) Qt kf_U) := by field_simp
    rw [e, h2', Qt_eq]
    field_simp
    ring

/-- **Corollary 22** (v145), (a), (b) and (c): `corollary22_a`, `corollary22_b`, `corollary22_c`.

Scope: as the three parts: (a) in `K⸨X⸩`, `Q = X`, over any field; (b), (c) in `K((s))`,
`Q = s²`, (c) for `K` a field with `2 ≠ 0` and `ℓ = 1, 2`; Rogers' series of (a) enter (b) through
`X ↦ s²` (`expandL 2`).

[formalises: v145 Corollary 22] -/
theorem corollary22 (h2 : (2 : K) ≠ 0) :
    (((pp : K⸨X⸩); pp)_∞ * zR (K := K) 0 0 = kf_N2 1 2 ∧
      ((pp : K⸨X⸩); pp)_∞ * zR (K := K) 0 1 = kf_N2 2 2 ∧
      ((pp : K⸨X⸩); pp)_∞ * zR (K := K) 1 0 = kf_N2 2 4 ∧
      ((pp : K⸨X⸩); pp)_∞ * zR (K := K) 1 1 = kf_N2 1 4) ∧
    (frakN (K := K) 2 1 1 = kf_uPq Qt kf_U ∧ frakN (K := K) 2 1 2 = sL⁻¹ * kf_uMq Qt kf_U ∧
      ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 1 ρ) * frakN 2 1 ρ =
        𝔷 0 0 * kf_uPq Qt kf_U - 𝔷 0 1 * kf_uMq Qt kf_U ∧
      ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 2 ρ) * frakN 2 1 ρ =
        𝔷 1 0 * kf_uMq Qt kf_U - Qt * 𝔷 1 1 * kf_uPq Qt kf_U ∧
      ruleB 0 1 1 = 𝔷 0 0 * kf_uPq Qt kf_U - 𝔷 0 1 * kf_uMq Qt kf_U ∧
      ruleB 0 2 1 = 𝔷 1 0 * kf_uMq Qt kf_U - Qt * 𝔷 1 1 * kf_uPq Qt kf_U) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 →
      ((ruleB 0 ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧
        ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
          𝓛 (NminusG 2 3 (5 - 2 * ℓ)) ∧
        ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
          𝓛 (NminusG 2 1 (5 - 2 * ℓ))) ↔
      (∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 1 ρ = -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧
        ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 2 ρ = -(sL * 𝓛 (NminusG 2 3 (5 - 2 * ℓ))) ∧
        ∑ ρ ∈ Icc (1 : ℤ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 3 ρ =
          -(sL ^ 2 * 𝓛 (NminusG 2 1 (5 - 2 * ℓ))))) :=
  ⟨corollary22_a, corollary22_b, fun ℓ h1 h2' ↦ corollary22_c h2 ℓ h1 h2'⟩

end MockTheta.V152
