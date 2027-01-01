module

public import MockTheta.LemmaP137
public import MockTheta.LemmaP211g
public import MockTheta.LatticeA
import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries

/-!
# Theorem 208 (v198): the row sums of the second family

The row sums `𝔑_{r,ρ}[V]` of v144 with the lattice values `V_{−κ} = ½Q^κ𝒜_{−κ}` of the second
family (v196) in place of `u_{−κ}`. Theorem 211 of v200 (`theorem211`) gives them the
constant-term form `V_{−κ} = −½Q^{κ/2}CT[Θ·E·H_κ·L̃(sz)]` (Observation M79 of v198), and the proof
of Lemma P137 of v151 goes through with `L̃` in place of `L`; Lemma P137 (ii) does not contain the
lattice values. With the folding of Lemma P211 (`lemmaP211`):
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r,β)}` for `(p, P) = (2k + 2, 2k + 1)`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## The lattice values `V_{−κ}` and the row sums `𝔑_{r,ρ}[V]` -/

/-- The lattice values of the second family, `V_{−κ} = ½Q^κ·𝒜_{−κ}` (v196). -/
noncomputable def uV (κ : ℕ) : K⟦X⟧ := C (2⁻¹ : K) * (X ^ (2 * κ) * Acal (-(κ : ℤ)))

/-- Observation M79 of v198 (Theorem 211 of v200): `V_{−κ} = −½·Q^{κ/2}·CT[Θ·E·H_κ·L̃(sz)]`. -/
lemma uV_eq (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (uV κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (H κ * (E * LszG γt))))) := by
  rw [uV, ← neg_neg (X ^ (2 * κ) * Acal (-(κ : ℤ)) : K⟦X⟧), ← theorem211 h2, ytG,
    show (Θ * (E * (H κ * LszG γt)) : ZR K) = Θ * (H κ * (E * LszG γt)) by ring]
  ring

/-- `ord V_{−κ} ≥ κ` in `Q`. -/
lemma dvd_uV (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ uV κ :=
  ⟨C (2⁻¹ : K) * Acal (-(κ : ℤ)), by rw [uV]; ring⟩

/-- The terms of `𝔑_{r,ρ}[V]`: `Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·V_{−κ}/(Q)_κ`. -/
noncomputable def frakTV (k : ℕ) (r ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ * 𝓛 (uV κ) * 𝓛 (Pinv κ)

/-- `𝔑_{r,ρ}[V] = Σ_κ Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·V_{−κ}/(Q)_κ` (v198), in `K((s))`. -/
noncomputable def frakNV (k : ℕ) (r ρ : ℤ) : K⸨X⸩ := ∑' κ : ℕ, frakTV k r ρ κ

lemma isCone_LszG (c : ℕ → K⟦X⟧) : IsCone (LszG c : ZR K) :=
  isCone_of_hasSum (hasSum_LszG c) fun n ↦ by
    rw [mul_assoc]; exact isCone_ι_mul _ (isCone_z_X _ _ (by simp))

lemma frakTV_eq (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (κ : ℕ) :
    (frakTV k r ρ κ : K⸨X⸩) =
      𝓛 (-C (2⁻¹ : K) * (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * (E * LszG γt))))) := by
  have hi := lemmaP135_i (K := K) k κ r ρ hρ1 hρ
  rw [frakTV, uV_eq h2]
  by_cases hp : ((κ : ℤ) + ρ - r) % 2 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (κ : ℤ) = ρ - r + 2 * c := ⟨((κ : ℤ) - (ρ - r)) / 2, by omega⟩
    have he : ((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2 = 2 * (c * (ρ - r + c)) + -κ :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have he4 : ((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4 = c * (ρ - r + c) :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have hY := hi.1.1 hp
    rw [he4, Qt_eq, ← zpow_mul] at hY
    rw [he, zpow_add₀ sL_ne_zero, mul_right_comm (sL ^ _) (sL ^ _), hY]
    simp only [map_mul, map_neg, map_pow]
    rw [show HahnSeries.ofPowerSeries ℤ K X = sL from rfl]
    have hk : (sL : K⸨X⸩) ^ (-(κ : ℤ)) * sL ^ κ = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
    linear_combination (-(HahnSeries.ofPowerSeries ℤ K (C 2⁻¹)) *
      HahnSeries.ofPowerSeries ℤ K (Y k κ r ρ) * HahnSeries.ofPowerSeries ℤ K (Pinv κ) *
      HahnSeries.ofPowerSeries ℤ K (CT (Θ * (H κ * (E * LszG γt))))) * hk
  · rw [(hi.1.2 hp).1, (hi.1.2 hp).2]
    simp

/-- **Lemma P137 (i)** of v151 with `V` (v198 §4): `𝔑_{r,ρ}[V]` converges in `K((s))`, and
`𝔑_{r,ρ}[V] = −½·Σ_{n≥1} γ̃_n·sⁿ·CT[zⁿ·E(z)·G_{r,ρ}(z)]`. -/
theorem lemmaP137V_i (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (frakTV k r ρ) (frakNV (K := K) k r ρ) ∧
    HasSum (fun n : ℕ ↦ γt n * X ^ n * CT (z n * E * G k r ρ))
      (CT (E * G (K := K) k r ρ * LszG γt)) ∧
    frakNV (K := K) k r ρ =
      𝓛 (-C (2⁻¹ : K) * CT (E * G k r ρ * LszG γt)) := by
  have hK := hasSum_kappa h2 k r ρ hρ1 hρ ((isCone_E (K := K)).mul (isCone_LszG γt))
  rw [show (G k r ρ * (E * LszG γt) : ZR K) = E * G k r ρ * LszG γt by ring] at hK
  have hT : HasSum (frakTV k r ρ)
      (𝓛 (-C (2⁻¹ : K) * CT (E * G k r ρ * LszG γt))) :=
    (hasSum_coe (hK.mul_left (-C (2⁻¹ : K)))).congr_fun fun κ ↦ by
      rw [frakTV_eq h2 k r ρ hρ1 hρ κ]
  have hN : frakNV (K := K) k r ρ = _ := hT.tsum_eq
  refine ⟨hN ▸ hT, ?_, hN⟩
  have := hasSum_CT ((hasSum_LszG (K := K) γt).mul_left (E * G k r ρ))
  refine this.congr_fun fun n ↦ ?_
  rw [show E * G k r ρ * (ι (γt n) * z n * X ^ n) =
    ι (γt n * X ^ n) * (z n * E * G (K := K) k r ρ) by rw [map_mul, map_pow, ι_X]; ring,
    CT_ι_mul]

/-- The double-sum family `Q^{ab+b(b+1)/2+n/2}·(b_β(n + r − 1) − b_β(n − r − 1))`,
`n = a + b + 1`. -/
noncomputable def famRV (k ℓ : ℕ) (r : ℤ) (q : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) *
    (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + r - 1) - bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - r - 1))

/-- `Σ_{a+b=n} Q^{ab+b(b+1)/2}·x = γ̃_{n+1}·x` along the antidiagonal (`b` the index of `γ̃`). -/
lemma sum_antidiag_famRV (k ℓ : ℕ) (r : ℤ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, famRV (K := K) k ℓ r p =
      γt (n + 1) * X ^ (n + 1) * (bβ k ℓ (((n + 1 : ℕ) : ℤ) + r - 1) -
        bβ k ℓ (((n + 1 : ℕ) : ℤ) - r - 1)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, γt,
    sum_mul, sum_mul]
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨a, rfl⟩ : ∃ a, n = a + b := ⟨n - b, by have := mem_range.1 hb; omega⟩
  simp only [famRV, Prod.swap_prod_mk, Nat.add_sub_cancel]
  rw [← pow_add, show b * (2 * (a + b + 1) - 1 - b) + (a + b + 1) =
    2 * a * b + b * (b + 1) + (a + b + 1) by
      rw [show 2 * (a + b + 1) - 1 - b = 2 * a + b + 1 by omega]; ring]
  push_cast
  ring_nf

lemma summable_famRV (k ℓ : ℕ) (r : ℤ) : Summable (famRV (K := K) k ℓ r) :=
  summable_rows _

/-- **Lemma P137 (iii)** of v151 with `V` (v198 §4):
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}·(b_β(n + r − 1) − b_β(n − r − 1))`. -/
theorem lemmaP137V_iii (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    HasSum (famRV (K := K) k ℓ r) (∑' q, famRV k ℓ r q) ∧
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNV k r ρ = 𝓛 (-C (2⁻¹ : K) * ∑' q, famRV k ℓ r q) := by
  have hS := (summable_famRV (K := K) k ℓ r).hasSum
  refine ⟨hS, ?_⟩
  set c : ℕ → K⟦X⟧ := fun n ↦ bβ k ℓ ((n : ℤ) + r - 1) - bβ k ℓ ((n : ℤ) - r - 1) with hc
  have hn : HasSum (fun n : ℕ ↦ γt n * X ^ n * c n)
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * LszG γt)) := by
    have := hasSum_sum (s := Icc 1 k) fun ρ hρ ↦
      ((lemmaP137V_i (K := K) h2 k r ρ (by rw [mem_Icc] at hρ; omega)
        (by rw [mem_Icc] at hρ; exact_mod_cast hρ.2)).2.1.mul_left (Cm k ℓ ρ))
    refine this.congr_fun fun n ↦ ?_
    simp only [hc]
    rw [← lemmaP137_ii k ℓ hℓ1 hℓ r n, mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring
  have hd : HasSum (fun n : ℕ ↦ γt (n + 1) * X ^ (n + 1) * c (n + 1)) (∑' q, famRV k ℓ r q) :=
    (hasSum_antidiag hS).congr_fun fun n ↦ by rw [sum_antidiag_famRV]
  have hd' : HasSum (fun n : ℕ ↦ γt n * X ^ n * c n) (∑' q, famRV k ℓ r q) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [γt] using hd
  rw [sum_congr rfl fun ρ hρ ↦ by
    rw [(lemmaP137V_i (K := K) h2 k r ρ (by rw [mem_Icc] at hρ; omega)
      (by rw [mem_Icc] at hρ; exact_mod_cast hρ.2)).2.2]]
  simp_rw [← map_mul, ← map_sum]
  congr 1
  rw [← hn.unique hd', mul_sum]
  exact sum_congr rfl fun ρ _ ↦ by ring

/-- **Theorem 208** (v198), the row sums: for every `k ≥ 1`, `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1` and
`β = 2k + 1 − 2ℓ`, with `(p, P) = (2k + 2, 2k + 1)`:
`Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r, β)}`.

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, in `K((s))`; `𝔑_{r,ρ}[V]` is `frakNV` (the row sums of
v144 with `V_{−κ} = ½Q^κ𝒜_{−κ}`, `uV`, in place of `u_{−κ}`), `C_{ℓ,ρ}` is `Cm`, `𝒩⁻` for
`(2k + 2, 2k + 1)` is `NminusS`. Observation M79, a hypothesis in v198, is Theorem 211 of v200
(`theorem211`), so the statement here has no hypothesis. The second half of the text (the rules
of `F₂`, `F₄` for `r = 1` and `r = k + 1`) is not stated here.

[formalises: v198 Theorem 208 (the row sums)]
[formalises: v200 Corollary 63 (the row sums)] -/
theorem theorem208_rows (h2 : (2 : K) ≠ 0) (k ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hr1 : 1 ≤ r)
    (hr : r ≤ k + 1) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNV k r ρ =
      -𝓛 (C (2⁻¹ : K) * (X ^ (r - 1) * NminusS k (2 * k + 2 - 2 * r) (2 * k + 1 - 2 * ℓ))) := by
  have h3 := lemmaP137V_iii h2 k ℓ hℓ1 hℓ r
  have h4 := lemmaP211 (K := K) k (r - 1) ℓ (by omega) hℓ1 hℓ
  have e : famRV (K := K) k ℓ r = fun q : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) *
      (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + ((r - 1 : ℕ) : ℤ)) -
        bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - ((r - 1 : ℕ) : ℤ) - 2)) := by
    funext q
    rw [famRV]
    push_cast [hr1]
    ring_nf
  rw [← e, show (2 * (k : ℤ) - 2 * ((r - 1 : ℕ) : ℤ)) = 2 * k + 2 - 2 * r by
    push_cast [hr1]; ring] at h4
  rw [h3.2, h4.tsum_eq, neg_mul, map_neg]

end MockTheta.RS
