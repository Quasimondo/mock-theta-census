module

public import MockTheta.Theorem215
public import MockTheta.Theorem208
import Mathlib.Tactic

/-!
# Corollary 68 of v205: the row sums of the homogeneous solutions

`𝔑_{r,ρ}[h] = Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·h_κ/(Q)_κ` (in the form `Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)`
of v144, as `frakNV` of v198 with `h_κ` in place of `V_{−κ}`). With `Q^{−κ/2}h_κ = CT[Θ·E·H_κ·ϑ]`
the proof of Lemma P137 (i) of v151 goes through with `ϑ` in place of `−½L(sz)` (`hasSum_kappa`
is stated for any `F` whose coefficient of `z^N` has order `≥ |N|`), and Lemma P137 (ii) of v151
gives the theta series.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The terms of `𝔑_{r,ρ}[h]`: `Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·h_κ/(Q)_κ`. -/
noncomputable def frakTh (k : ℕ) (r ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ * 𝓛 (hh κ) * 𝓛 (Pinv κ)

/-- `𝔑_{r,ρ}[h]`, in `K((s))`. -/
noncomputable def frakNh (k : ℕ) (r ρ : ℤ) : K⸨X⸩ := ∑' κ : ℕ, frakTh k r ρ κ

lemma hasSum_thU' : HasSum (fun n : ℤ ↦ (ι (X ^ (n.natAbs ^ 2)) * z n : ZR K)) thU :=
  hasSum_thU.summable.hasSum

lemma isCone_thU : IsCone (thU : ZR K) :=
  isCone_of_hasSum hasSum_thU' fun n ↦ by
    rw [map_pow, ι_X, mul_comm]
    exact isCone_z_X _ _ (by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_self_pow two_ne_zero n.natAbs)

lemma frakTh_eq (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (κ : ℕ) :
    (frakTh k r ρ κ : K⸨X⸩) = 𝓛 (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * (E * thU)))) := by
  have hi := lemmaP135_i (K := K) k κ r ρ hρ1 hρ
  rw [frakTh, hh, show (Θ * (E * (H κ * thU)) : ZR K) = Θ * (H κ * (E * thU)) by ring]
  by_cases hp : ((κ : ℤ) + ρ - r) % 2 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (κ : ℤ) = ρ - r + 2 * c := ⟨((κ : ℤ) - (ρ - r)) / 2, by omega⟩
    have he : ((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2 = 2 * (c * (ρ - r + c)) + -κ :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have he4 : ((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4 = c * (ρ - r + c) :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have hY := hi.1.1 hp
    rw [he4, Qt_eq, ← zpow_mul] at hY
    rw [he, zpow_add₀ sL_ne_zero, mul_right_comm (sL ^ _) (sL ^ _), hY]
    simp only [map_mul, map_pow]
    rw [show HahnSeries.ofPowerSeries ℤ K X = sL from rfl]
    have hk : (sL : K⸨X⸩) ^ (-(κ : ℤ)) * sL ^ κ = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
    linear_combination (HahnSeries.ofPowerSeries ℤ K (Y k κ r ρ) *
      HahnSeries.ofPowerSeries ℤ K (Pinv κ) *
      HahnSeries.ofPowerSeries ℤ K (CT (Θ * (H κ * (E * thU))))) * hk
  · rw [(hi.1.2 hp).1, (hi.1.2 hp).2]
    simp

/-- Lemma P137 (i) of v151 with `h`: `𝔑_{r,ρ}[h] = Σ_{n∈ℤ} Q^{n²/2}·CT[zⁿ·E(z)·G_{r,ρ}(z)]`. -/
theorem frakNh_eq (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (frakTh k r ρ) (frakNh (K := K) k r ρ) ∧
    HasSum (fun n : ℤ ↦ X ^ (n.natAbs ^ 2) * CT (z n * E * G k r ρ))
      (CT (E * G (K := K) k r ρ * thU)) ∧
    frakNh (K := K) k r ρ = 𝓛 (CT (E * G k r ρ * thU)) := by
  have hK := hasSum_kappa h2 k r ρ hρ1 hρ ((isCone_E (K := K)).mul isCone_thU)
  rw [show (G k r ρ * (E * thU) : ZR K) = E * G k r ρ * thU by ring] at hK
  have hT : HasSum (frakTh k r ρ) (𝓛 (CT (E * G k r ρ * thU))) :=
    (hasSum_coe hK).congr_fun fun κ ↦ by rw [frakTh_eq k r ρ hρ1 hρ κ]
  have hN : frakNh (K := K) k r ρ = _ := hT.tsum_eq
  refine ⟨hN ▸ hT, ?_, hN⟩
  have := hasSum_CT ((hasSum_thU' (K := K)).mul_left (E * G k r ρ))
  refine this.congr_fun fun n ↦ ?_
  rw [show E * G k r ρ * (ι (X ^ (n.natAbs ^ 2)) * z n) =
    ι (X ^ (n.natAbs ^ 2)) * (z n * E * G (K := K) k r ρ) by ring, CT_ι_mul]

/-- **Corollary 68** (v205): for every `k ≥ 1`, `1 ≤ ℓ ≤ k` and every integer `r`,
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[h] = Σ_{n∈ℤ} Q^{n²/2}·(b_β(n + r − 1) − b_β(n − r − 1))`.

Scope: `K` a field with `2 ≠ 0`, `Q = s²`; the row sums `𝔑_{r,ρ}[h]` (`frakNh`) in `K((s))` in the
form of v144 (`Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)`, which is `Q^{−κ/2}·Y_κ(r, ρ)` by
Lemma P135 (i)),
`h_κ` as `hh` (its size is not used: the double sum converges because the coefficient of `z^N` in
`E·ϑ` has order `≥ |N|`). The second form of the right side (the sum
over `t` and `ε`) is `corollary68_ii`.

[formalises: v205 Corollary 68 (first form)] -/
theorem corollary68 (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    HasSum (fun n : ℤ ↦ X ^ (n.natAbs ^ 2) * (bβ k ℓ (n + r - 1) - bβ k ℓ (n - r - 1)))
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) ∧
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNh k r ρ =
      𝓛 (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) := by
  have hρ' : ∀ ρ ∈ Icc 1 k, 1 ≤ (ρ : ℤ) ∧ (ρ : ℤ) ≤ k := fun ρ hρ ↦ by
    rw [mem_Icc] at hρ; exact ⟨by exact_mod_cast hρ.1, by exact_mod_cast hρ.2⟩
  refine ⟨?_, ?_⟩
  · have := hasSum_sum (s := Icc 1 k) fun ρ hρ ↦
      ((frakNh_eq (K := K) h2 k r ρ (hρ' ρ hρ).1 (hρ' ρ hρ).2).2.1.mul_left (Cm k ℓ ρ))
    refine this.congr_fun fun n ↦ ?_
    rw [← lemmaP137_ii k ℓ hℓ1 hℓ r n, mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring
  · rw [map_sum]
    exact sum_congr rfl fun ρ hρ ↦ by
      rw [(frakNh_eq (K := K) h2 k r ρ (hρ' ρ hρ).1 (hρ' ρ hρ).2).2.2]
      exact (map_mul _ _ _).symm

/-! ## The second form -/

/-- The exponent of `s` in `b_β(Pt + εℓ − 1)`: `((Pt + εℓ)² − ℓ²)/P + ℓ − 1`. -/
noncomputable def eβ (k ℓ : ℕ) (t ε : ℤ) : ℕ :=
  ((((2 * k + 1 : ℤ) * t + ε * ℓ) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1).toNat

/-- The term `ε(−1)ᵗQ^{((Pt+εℓ)² − ℓ²)/(2P) + (ℓ−1)/2}·(Q^{(Pt+εℓ−r)²/2} − Q^{(Pt+εℓ+r)²/2})`. -/
noncomputable def termβ (k ℓ : ℕ) (r t ε : ℤ) : K⟦X⟧ :=
  (ε : K⟦X⟧) * (t.negOnePow : K⟦X⟧) * X ^ eβ k ℓ t ε *
    (X ^ (((2 * k + 1 : ℤ) * t + ε * ℓ - r).natAbs ^ 2) -
      X ^ (((2 * k + 1 : ℤ) * t + ε * ℓ + r).natAbs ^ 2))

lemma bβ_plusT (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (t : ℤ) :
    bβ k ℓ ((2 * k + 1 : ℤ) * t + 1 * ℓ - 1) =
      (1 : K⟦X⟧) * (t.negOnePow : K⟦X⟧) * X ^ eβ k ℓ t 1 := by
  have hm : ((2 * k + 1 : ℤ) * t + 1 * ℓ - 1 + 1) % (2 * k + 1) = ℓ := by
    rw [show (2 * k + 1 : ℤ) * t + 1 * ℓ - 1 + 1 = ℓ + (2 * k + 1) * t by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hd : ((2 * k + 1 : ℤ) * t + 1 * ℓ - 1) / (2 * k + 1) = t := by
    rw [show (2 * k + 1 : ℤ) * t + 1 * ℓ - 1 = (ℓ - 1) + (2 * k + 1) * t by ring,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [bβ, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hm) h, hd, eβ,
    show (2 * k + 1 : ℤ) * t + 1 * ℓ - 1 + 1 = (2 * k + 1 : ℤ) * t + 1 * ℓ by ring]
  simp only [one_mul]

lemma bβ_minusT (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (t : ℤ) :
    bβ k ℓ ((2 * k + 1 : ℤ) * t + (-1) * ℓ - 1) =
      ((-1 : ℤ) : K⟦X⟧) * (t.negOnePow : K⟦X⟧) * X ^ eβ k ℓ t (-1) := by
  have hm : ((2 * k + 1 : ℤ) * t + (-1) * ℓ - 1 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ := by
    rw [show (2 * k + 1 : ℤ) * t + (-1) * ℓ - 1 + 1 = (2 * k + 1 - ℓ) + (2 * k + 1) * (t - 1) by
      ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hd : ((2 * k + 1 : ℤ) * t + (-1) * ℓ - 1) / (2 * k + 1) = t - 1 := by
    rw [show (2 * k + 1 : ℤ) * t + (-1) * ℓ - 1 = (2 * k - ℓ) + (2 * k + 1) * (t - 1) by ring,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hs : ((t - 1).negOnePow : K⟦X⟧) = -(t.negOnePow : K⟦X⟧) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]; push_cast; ring
  rw [bβ, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hm) h, hd, hs, eβ,
    show (2 * k + 1 : ℤ) * t + (-1) * ℓ - 1 + 1 =
    (2 * k + 1 : ℤ) * t + (-1) * ℓ by ring]
  push_cast; ring

lemma bβ_eq_zero (k ℓ : ℕ) (m : ℤ)
    (h : ∀ t : ℤ, ∀ b : Bool, m ≠ (2 * k + 1 : ℤ) * t + (if b then 1 else -1) * ℓ - 1) :
    (bβ k ℓ m : K⟦X⟧) = 0 := by
  rw [bβ, ite_eq_right_iff]
  rintro (hm | hm)
  · have e := Int.mul_ediv_add_emod (m + 1) (2 * k + 1)
    exact absurd (by simp only [↓reduceIte]; linarith) (h ((m + 1) / (2 * k + 1)) true)
  · have e := Int.mul_ediv_add_emod (m + 1) (2 * k + 1)
    exact absurd (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
      (h ((m + 1) / (2 * k + 1) + 1) false)

lemma tendsto_natAbs_sq : Tendsto (fun n : ℤ ↦ n.natAbs ^ 2) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ)) b).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hn
  have h1 : n.natAbs ≤ n.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
  simp only [Set.mem_Icc]
  omega

lemma g_inj (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℤ) :
    Function.Injective fun p : ℤ × Bool ↦
      (2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ + c := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ h
  simp only at h
  have hP : (0 : ℤ) < 2 * k + 1 := by omega
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · simp only [Prod.mk.injEq, and_true]; nlinarith
  · exfalso
    rcases lt_trichotomy t t' with h' | h' | h'
    · nlinarith
    · subst h'; omega
    · nlinarith
  · exfalso
    rcases lt_trichotomy t t' with h' | h' | h'
    · nlinarith
    · subst h'; omega
    · nlinarith
  · simp only [Prod.mk.injEq, and_true]; nlinarith

/-- Reindexing `Σ_n Q^{n²/2}·b_β(n + c)` by `n + c + 1 = Pt + εℓ`. -/
lemma hasSum_reindex (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℤ) :
    HasSum (fun p : ℤ × Bool ↦ (X : K⟦X⟧) ^ (((2 * k + 1 : ℤ) * p.1 +
      (if p.2 then 1 else -1) * ℓ - 1 - c).natAbs ^ 2) *
      bβ k ℓ ((2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ - 1))
      (∑' n : ℤ, X ^ (n.natAbs ^ 2) * bβ k ℓ (n + c)) := by
  set f : ℤ → K⟦X⟧ := fun n ↦ X ^ (n.natAbs ^ 2) * bβ k ℓ (n + c) with hf
  have hs : Summable f := summable_of_dvd' tendsto_natAbs_sq fun n ↦ dvd_mul_right _ _
  have hg := g_inj k ℓ hℓ1 hℓ (-1 - c)
  have := (hg.hasSum_iff (f := f) (a := ∑' n, f n) fun n hn ↦ by
    simp only [hf]
    rw [bβ_eq_zero k ℓ (n + c) fun t b he ↦ hn ⟨(t, b), by simp only; linarith⟩, mul_zero]).2
    hs.hasSum
  convert this using 1
  funext p
  simp only [hf, Function.comp_apply]
  rw [show (2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ - 1 - c =
    (2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ + (-1 - c) by ring,
    show (2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ - 1 =
    (2 * k + 1 : ℤ) * p.1 + (if p.2 then 1 else -1) * ℓ + (-1 - c) + c by ring]

/-- **Corollary 68** (v205), the second form: the theta series of `corollary68` is
`Σ_{t∈ℤ} Σ_{ε=±1} ε(−1)ᵗQ^{((Pt+εℓ)² − ℓ²)/(2P) + (ℓ−1)/2}·(Q^{(Pt+εℓ−r)²/2} − Q^{(Pt+εℓ+r)²/2})`.

Scope: as `corollary68`; the exponent `((Pt+εℓ)² − ℓ²)/(2P) + (ℓ−1)/2` of `Q` is written as the
exponent `eβ` of `s`, the sum over `ε` as the two terms `ε = 1`, `ε = −1`.

[formalises: v205 Corollary 68 (second form)] -/
theorem corollary68_ii (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    HasSum (fun t : ℤ ↦ termβ k ℓ r t 1 + termβ k ℓ r t (-1))
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) := by
  have hA := hasSum_reindex (K := K) k ℓ hℓ1 hℓ (r - 1)
  have hB := hasSum_reindex (K := K) k ℓ hℓ1 hℓ (-r - 1)
  have hsA : Summable fun n : ℤ ↦ (X : K⟦X⟧) ^ (n.natAbs ^ 2) * bβ k ℓ (n + (r - 1)) :=
    summable_of_dvd' tendsto_natAbs_sq fun n ↦ dvd_mul_right _ _
  have hsB : Summable fun n : ℤ ↦ (X : K⟦X⟧) ^ (n.natAbs ^ 2) * bβ k ℓ (n + (-r - 1)) :=
    summable_of_dvd' tendsto_natAbs_sq fun n ↦ dvd_mul_right _ _
  have hS : HasSum (fun n : ℤ ↦ X ^ (n.natAbs ^ 2) * (bβ k ℓ (n + r - 1) - bβ k ℓ (n - r - 1)))
      ((∑' n : ℤ, (X : K⟦X⟧) ^ (n.natAbs ^ 2) * bβ k ℓ (n + (r - 1))) -
        ∑' n : ℤ, X ^ (n.natAbs ^ 2) * bβ k ℓ (n + (-r - 1))) := by
    convert hsA.hasSum.sub hsB.hasSum using 1
    funext n
    rw [mul_sub, show n + r - 1 = n + (r - 1) by ring, show n - r - 1 = n + (-r - 1) by ring]
  rw [(corollary68 h2 k ℓ hℓ1 hℓ r).1.unique hS]
  have h := (hA.sub hB).prod_fiberwise fun t ↦ hasSum_fintype _
  convert h using 1
  funext t
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (2 * k + 1 : ℤ) * t + 1 * ℓ - 1 - (r - 1) = (2 * k + 1 : ℤ) * t + 1 * ℓ - r by ring,
    show (2 * k + 1 : ℤ) * t + 1 * ℓ - 1 - (-r - 1) = (2 * k + 1 : ℤ) * t + 1 * ℓ + r by ring,
    show (2 * k + 1 : ℤ) * t + -1 * ℓ - 1 - (r - 1) = (2 * k + 1 : ℤ) * t + -1 * ℓ - r by ring,
    show (2 * k + 1 : ℤ) * t + -1 * ℓ - 1 - (-r - 1) = (2 * k + 1 : ℤ) * t + -1 * ℓ + r by ring,
    bβ_plusT k ℓ hℓ1 hℓ t, bβ_minusT k ℓ hℓ1 hℓ t, termβ, termβ]
  push_cast
  ring

/-- **Corollary 68** (v205), both forms.

Scope: as `corollary68` and `corollary68_ii`.

[formalises: v205 Corollary 68] -/
theorem corollary68_whole (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNh k r ρ =
      𝓛 (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) ∧
    HasSum (fun n : ℤ ↦ X ^ (n.natAbs ^ 2) * (bβ k ℓ (n + r - 1) - bβ k ℓ (n - r - 1)))
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) ∧
    HasSum (fun t : ℤ ↦ termβ k ℓ r t 1 + termβ k ℓ r t (-1))
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * thU)) :=
  ⟨(corollary68 h2 k ℓ hℓ1 hℓ r).2, (corollary68 h2 k ℓ hℓ1 hℓ r).1,
    corollary68_ii h2 k ℓ hℓ1 hℓ r⟩

end MockTheta.RS
