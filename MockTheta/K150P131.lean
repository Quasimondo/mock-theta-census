module

public import MockTheta.K156N
public import MockTheta.LemmaP130
public import MockTheta.Theorem141c
public import MockTheta.K150W
import Mathlib.Tactic

/-!
# v150 Lemma P131: the Durfee sums `W` and the constant terms `CT[Θ·E·z^N·Ξ_ε]`

In `K[z, z⁻¹][[s]]`, `Q = s²`. Since `Q^{d²/4}` is a power of `s` only up to `Q^{ε/4}`
(`ε ≡ d mod 2`), we write `Ξ_ε` and `T_ε` with the factor `Q^{−ε/4}`:
`Ξ_ε = Σ_{d ≡ ε} s^{(d²−ε)/2}z^d`, `T_ε(m) = Σ_{N ≡ m+ε} s^{((N−m)²−ε)/2}·τ(N)`.
-/

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

@[expose] public section

namespace MockTheta.K150

open MockTheta.ZS MockTheta.KM MockTheta.RS MockTheta.V152

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- `[z^d]Q^{−ε/4}Ξ_ε = s^{(d²−ε)/2}` for `d ≡ ε mod 2`, else `0`. -/
noncomputable def kf_ξ (ε : ℕ) (d : ℤ) : K⟦X⟧ :=
  if (d - ε) % 2 = 0 then X ^ ((d ^ 2 - ε) / 2).toNat else 0

/-- `Q^{−ε/4}Ξ_ε(z) = Σ_{d ≡ ε} s^{(d²−ε)/2} z^d`. -/
noncomputable def kf_Ξ (ε : ℕ) : ZR K := ∑' d : ℤ, ι (kf_ξ ε d) * z d

/-- `Q^{−ε/4}T_ε(m) = Σ_N [z^{N−m}](Q^{−ε/4}Ξ_ε)·τ(N)`. -/
noncomputable def kf_Tz (ε : ℕ) (m : ℤ) : K⟦X⟧ := ∑' N : ℤ, kf_ξ ε (N - m) * τ N

/-- `U_j = z^j + z^{j−2} + ⋯ + z^{−j}`. -/
noncomputable def kf_Uj (j : ℕ) : ZR K := ∑ i ∈ range (j + 1), z ((j : ℤ) - 2 * i)

lemma kf_tend (ε : ℕ) : Tendsto (fun d : ℤ ↦ ((d ^ 2 - ε) / 2).toNat) cofinite atTop := by
  have := km_tendsto_quad 1 0 (-(ε : ℤ)) le_rfl
  refine tendsto_atTop.2 fun B ↦ (tendsto_atTop.1 this (2 * B + 2)).mono fun d hd ↦ ?_
  omega

lemma kf_ξ_dvd (ε : ℕ) (d : ℤ) : (X : K⟦X⟧) ^ ((d ^ 2 - ε) / 2).toNat ∣ kf_ξ ε d := by
  unfold kf_ξ; split_ifs <;> simp

lemma kf_hasSum_Ξ (ε : ℕ) : HasSum (fun d : ℤ ↦ ι (kf_ξ ε d) * z d) (kf_Ξ (K := K) ε) :=
  (km_summable (kf_tend ε) fun d ↦ by
    obtain ⟨g, hg⟩ := kf_ξ_dvd (K := K) ε d
    exact ⟨ι g * z d, by rw [hg, map_mul, map_pow, ι_X]; ring⟩).hasSum

lemma kf_summable_ξ (ε : ℕ) (c : ℤ → K⟦X⟧) : Summable (fun d ↦ kf_ξ ε d * c d) :=
  km_summable (kf_tend ε) fun d ↦ (kf_ξ_dvd ε d).mul_right _

lemma kf_hasSum_Tz (ε : ℕ) (m : ℤ) :
    HasSum (fun d : ℤ ↦ kf_ξ ε d * τ (m + d)) (kf_Tz (K := K) ε m) := by
  have h := (kf_summable_ξ (K := K) ε (fun d ↦ τ (m + d))).hasSum
  rw [kf_Tz, ← (Equiv.addLeft m).tsum_eq]
  convert h using 2 with d
  simp

/-- `CT[Θ·E·z^N·Ξ_ε] = Σ_d [z^d]Ξ_ε·θ_{N+d}`. -/
lemma kf_hasSum_CT (ε : ℕ) (N : ℤ) : HasSum (fun d : ℤ ↦ kf_ξ ε d * θN (N + d))
    (CT (Θ * E * z N * kf_Ξ ε) : K⟦X⟧) := by
  have h := hasSum_CT ((kf_hasSum_Ξ (K := K) ε).mul_left (Θ * E * z N))
  convert h using 2 with d
  rw [θN, ← CT_ι_mul]
  congr 1
  rw [z_add]; ring

/-- **Lemma P131 (ii, Ξ_ε)** (v150): `CT[Θ·E·z^N·Ξ_ε] = T_ε(N) − T_ε(N − 2)`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, for every integer `N` and every `ε`
(the parity class of `d`); both sides multiplied by `Q^{−ε/4}`, i.e. `Ξ_ε` and `T_ε` with the
coefficients `s^{(d²−ε)/2}` (`kf_Ξ`, `kf_Tz`). From Lemma P123 (ii), as in the addendum.

[formalises: v150 Lemma P131 (ii, Ξ_ε)] -/
theorem lemmaP131_ii_Ξ (ε : ℕ) (N : ℤ) :
    (CT (Θ * E * z N * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε N - kf_Tz ε (N - 2) := by
  refine (kf_hasSum_CT ε N).unique ?_
  convert (kf_hasSum_Tz (K := K) ε N).sub (kf_hasSum_Tz ε (N - 2)) using 1
  funext d
  rw [(lemmaP123_ii (N + d)).1, mul_sub]
  ring_nf

/-- **Lemma P131 (ii, U_j Ξ_ε)** (v150):
`CT[Θ·E·z^N·U_j·Ξ_ε] = T_ε(N + j) − T_ε(N − j − 2)`.

Scope: as for `lemmaP131_ii_Ξ` (both sides times `Q^{−ε/4}`), for every integer `N` and `j ≥ 0`;
`U_j = Σ_{i=0}^{j} z^{j−2i}` (`kf_Uj`). The sum over `i` telescopes.

[formalises: v150 Lemma P131 (ii, U_j Ξ_ε)] -/
theorem lemmaP131_ii_U (ε j : ℕ) (N : ℤ) :
    (CT (Θ * E * z N * kf_Uj j * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε (N + j) - kf_Tz ε (N - j - 2) := by
  have e : (Θ * E * z N * kf_Uj j * kf_Ξ ε : ZR K) =
      ∑ i ∈ range (j + 1), Θ * E * z (N + j - 2 * i) * kf_Ξ ε := by
    rw [kf_Uj, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (Θ * E), ← z_add]
    ring_nf
  rw [e, map_sum]
  simp_rw [lemmaP131_ii_Ξ]
  have := sum_range_sub' (fun i : ℕ ↦ (kf_Tz (K := K) ε (N + j - 2 * i))) (j + 1)
  convert this using 2 with i
  · congr 2; push_cast; ring
  · simp
  · rw [show N - j - 2 = N + j - 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring]

/-- **Lemma P131 (ii)** (v150): both identities.

Scope: as for `lemmaP131_ii_Ξ` and `lemmaP131_ii_U` (both sides times `Q^{−ε/4}`), all `N ∈ ℤ`,
`j ≥ 0`, both parities `ε`.

[formalises: v150 Lemma P131 (ii)] -/
theorem lemmaP131_ii (ε j : ℕ) (N : ℤ) :
    (CT (Θ * E * z N * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε N - kf_Tz ε (N - 2) ∧
      (CT (Θ * E * z N * kf_Uj j * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε (N + j) - kf_Tz ε (N - j - 2) :=
  ⟨lemmaP131_ii_Ξ ε N, lemmaP131_ii_U ε j N⟩

/-! ## Part (i) -/

lemma kf_sq_par (d : ℤ) : 2 ∣ d ^ 2 - d := by
  rcases Int.even_or_odd' d with ⟨k, rfl | rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨k * (2 * k + 1), by ring⟩

/-- `Σ_{κ−j ≡ ε} s^{((κ−j)²−ε)/2}·H_κ/(Q)_κ`. -/
noncomputable def kf_F (ε : ℕ) (j : ℤ) : ZR K := ∑' κ : ℕ, ι (kf_ξ ε (κ - j) * Pinv κ) * H κ

lemma kf_tend' (ε : ℕ) (j : ℤ) :
    Tendsto (fun κ : ℕ ↦ ((((κ : ℤ) - j) ^ 2 - ε) / 2).toNat) cofinite atTop :=
  (kf_tend ε).comp (Function.Injective.tendsto_cofinite
    (sub_left_injective.comp Nat.cast_injective))

lemma kf_hasSum_F (ε : ℕ) (j : ℤ) :
    HasSum (fun κ : ℕ ↦ ι (kf_ξ ε (κ - j) * Pinv κ) * H κ) (kf_F (K := K) ε j) :=
  (km_summable (kf_tend' ε j) fun κ ↦ by
    obtain ⟨g, hg⟩ := kf_ξ_dvd (K := K) ε (κ - j)
    exact ⟨ι (g * Pinv κ) * H κ, by rw [hg, map_mul, map_mul, map_mul, map_pow, ι_X]; ring⟩).hasSum

lemma kf_negOnePow_sq (d : ℤ) : ((d.negOnePow : ℤ) : K⸨X⸩) * (d.negOnePow : ℤ) = 1 := by
  rcases Int.units_eq_one_or d.negOnePow with h | h <;> rw [h] <;> simp

/-- The Durfee rectangle identity: `F_{0,ε} = Ξ_ε/(Q)∞`. -/
lemma kf_F_zero (ε : ℕ) (hε : ε < 2) : kf_F (K := K) ε 0 = ι ((Qinf : K⟦X⟧)⁻¹) * kf_Ξ ε := by
  refine ext_CT fun d ↦ ?_
  rw [mul_assoc, CT_ι_mul, CT_of_hasSum (kf_hasSum_Ξ ε) d]
  have h := hasSum_CT ((kf_hasSum_F (K := K) ε 0).mul_right (z (-d)))
  simp_rw [mul_assoc, CT_ι_mul, CT_H_z] at h
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  refine (hasSum_coe h).unique ?_
  have hd2 := kf_sq_par d
  by_cases hd : (d - ε) % 2 = 0
  · have h2 := (hasSum_inner (K := K) d).mul_left (((d.negOnePow : ℤ) : K⸨X⸩) *
      sL ^ ((d ^ 2 - ε) / 2))
    convert h2 using 1
    · funext κ
      have hκ2 := kf_sq_par (κ : ℤ)
      rw [map_mul, map_mul, map_gb]
      by_cases hg : ((κ : ℤ) + d) % 2 = 0 ∧ |d| ≤ κ
      · rw [kf_ξ, ite_eq_left (by omega), map_pow, ← Int.cast_negOnePow_natCast]
        have e1 : ((κ : ℤ) - 0) ^ 2 = (κ : ℤ) ^ 2 := by ring
        rw [e1, show 𝓛 X = sL from rfl, ← zpow_natCast,
          Int.toNat_of_nonneg (by
            have := Int.le_self_sq (κ : ℤ); generalize (κ : ℤ) ^ 2 = b at hκ2 this ⊢; omega)]
        have e2 : ((κ : ℤ) ^ 2 - ε) / 2 = (d ^ 2 - ε) / 2 + ((κ : ℤ) ^ 2 - d ^ 2) / 2 := by
          generalize (κ : ℤ) ^ 2 = b at hκ2 ⊢
          generalize d ^ 2 = a at hd2 ⊢
          omega
        have e3 : ((d.negOnePow : ℤ) : K⸨X⸩) * ((κ : ℤ).negOnePow : ℤ) = 1 := by
          rw [show (κ : ℤ).negOnePow = d.negOnePow from
            (Int.negOnePow_eq_iff _ _).2 ⟨((κ : ℤ) - d) / 2, by omega⟩]
          exact kf_negOnePow_sq d
        rw [e2, zpow_add₀ sL_ne_zero]
        linear_combination (-(sL ^ ((d ^ 2 - ε) / 2)) * sL ^ (((κ : ℤ) ^ 2 - d ^ 2) / 2) *
          𝓛 (Pinv κ) * gbq Qt κ d) * e3
      · rw [gbq, ite_eq_right hg]; simp
    · rw [map_mul, kf_ξ, ite_eq_left hd, map_pow, show 𝓛 X = sL from rfl, ← zpow_natCast,
        Int.toNat_of_nonneg (by
          have ha := Int.le_self_sq |d|; rw [sq_abs] at ha
          have := le_abs_self d; have := neg_le_abs d
          generalize d ^ 2 = a at hd2 ha ⊢; omega), map_Qinf_inv]
      linear_combination (-(sL ^ ((d ^ 2 - ε) / 2)) * (((Qt : K⸨X⸩); Qt)_∞)⁻¹) *
        kf_negOnePow_sq (K := K) d
  · rw [kf_ξ, ite_eq_right hd, mul_zero, map_zero]
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : K⸨X⸩)) 0) using 1
    funext κ
    unfold kf_ξ gb gbq
    split_ifs <;> first | omega | simp

lemma kf_ξ_shift (ε : ℕ) (hε : ε < 2) (n j : ℕ) :
    kf_ξ ε ((n : ℤ) - j - 1) * X ^ (2 * n) = X ^ (2 * j) * (kf_ξ ε ((n : ℤ) - j + 1) : K⟦X⟧) := by
  set m : ℤ := (n : ℤ) - j with hm
  unfold kf_ξ
  have hAB : (m + 1) ^ 2 = (m - 1) ^ 2 + 4 * m := by ring
  have hA := kf_sq_par (m - 1)
  have hA1 := Int.le_self_sq |m - 1|
  rw [sq_abs] at hA1
  have := le_abs_self (m - 1)
  have := neg_le_abs (m - 1)
  have hB1 := Int.le_self_sq |m + 1|
  rw [sq_abs, hAB] at hB1
  have := le_abs_self (m + 1)
  have := neg_le_abs (m + 1)
  generalize (m - 1) ^ 2 = A at hAB hA hA1 hB1
  rw [hAB]
  split_ifs with h1 h2 h2
  · rw [← pow_add, ← pow_add]
    congr 1
    omega
  · omega
  · omega
  · simp

/-- The recursion of the addendum, `W_{t/s} = Q^{−1/4}t(z + z⁻¹)W_t + (1 − t²)W_{ts}` at
`t = s^{−j}`: `(z + z⁻¹)F_j = F_{j+1} + (1 − Q^j)F_{j−1}`. -/
lemma kf_F_rec (ε : ℕ) (hε : ε < 2) (j : ℕ) : (z 1 + z (-1)) * kf_F (K := K) ε j =
    kf_F ε (j + 1) - ι (X ^ (2 * j)) * kf_F ε (j - 1) + kf_F ε (j - 1) := by
  set c : ℕ → K⟦X⟧ := fun κ ↦ kf_ξ ε ((κ : ℤ) - j) * Pinv κ with hc
  have hf := ((kf_hasSum_F (K := K) ε j).mul_left (z 1 + z (-1)))
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at hf
  -- the series `A = Σ_κ ξ(κ−j−1)(1 − Q^κ)/(Q)_κ·H_κ`
  have hg := (kf_hasSum_F (K := K) ε (j + 1)).sub
    ((kf_hasSum_F (K := K) ε (j - 1)).mul_left (ι (X ^ (2 * j))))
  have eg : ∀ κ : ℕ, ι (kf_ξ ε ((κ : ℤ) - (j + 1 : ℕ)) * Pinv κ) * H κ -
      ι (X ^ (2 * j)) * (ι (kf_ξ ε ((κ : ℤ) - (j - 1 : ℤ)) * Pinv κ) * H κ) =
      ι (kf_ξ ε ((κ : ℤ) - j - 1) * (1 - (X : K⟦X⟧) ^ (2 * κ)) * Pinv κ) * H (κ : ℕ) :=
    fun κ ↦ by
    have := kf_ξ_shift (K := K) ε hε κ j
    rw [show (κ : ℤ) - (j - 1 : ℤ) = κ - j + 1 by ring,
      show (κ : ℤ) - ((j + 1 : ℕ) : ℤ) = κ - j - 1 by push_cast; ring, ← mul_assoc, ← map_mul,
      ← sub_mul, ← map_sub]
    congr 2
    linear_combination (Pinv κ) * this
  simp_rw [show ∀ κ : ℕ, (κ : ℤ) - (j + 1) = κ - j - 1 from fun κ ↦ by ring] at hg
  have hg' : HasSum (fun κ : ℕ ↦
      ι (kf_ξ ε ((κ : ℤ) - j - 1) * (1 - (X : K⟦X⟧) ^ (2 * κ)) * Pinv κ) *
      H κ) (kf_F ε ((j : ℤ) + 1) - ι (X ^ (2 * j)) * kf_F ε ((j : ℤ) - 1)) := by
    convert hg using 2 with κ
    rw [← eg κ]; push_cast; ring_nf
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at hg'
  have ha : HasSum (fun κ : ℕ ↦ ι (c κ) * H (κ + 1))
      (kf_F ε ((j : ℤ) + 1) - ι (X ^ (2 * j)) * kf_F ε ((j : ℤ) - 1)) := by
    convert hg' using 1
    · funext κ
      rw [hc, mul_assoc, mul_comm (1 - _), ZS.Pinv_succ]
      simp only [show ((κ + 1 : ℕ) : ℤ) - j - 1 = κ - j by push_cast; ring]
    · simp
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at ha
  have hb := kf_hasSum_F (K := K) ε ((j : ℤ) - 1)
  have hab := ha.add hb
  have e : ∀ n : ℕ, (z 1 + z (-1)) * (ι (kf_ξ ε (((n + 1 : ℕ) : ℤ) - j) * Pinv (n + 1)) *
      H (n + 1)) = ι (c (n + 1)) * H (n + 1 + 1) +
        ι (kf_ξ ε ((n : ℤ) - ((j : ℤ) - 1)) * Pinv n) * H n := fun n ↦ by
    have e1 : (((n + 1 : ℕ) : ℤ) - j) = (n : ℤ) - ((j : ℤ) - 1) := by push_cast; ring
    rw [mul_left_comm, H_rec, mul_add, ← mul_assoc, ← map_mul, mul_assoc (kf_ξ _ _), ZS.Pinv_succ]
    simp only [hc, e1]
  simp_rw [e] at hf
  have := hf.unique hab
  rw [H_zero, mul_one] at this
  simp only [hc, Nat.cast_zero, zero_add, H_one] at this
  linear_combination this

lemma kf_F_eq (ε : ℕ) (hε : ε < 2) (j : ℕ) :
    kf_F (K := K) ε j = ι ((Qinf : K⟦X⟧)⁻¹) * H j * kf_Ξ ε := by
  suffices h : ∀ j : ℕ, kf_F (K := K) ε j = ι ((Qinf : K⟦X⟧)⁻¹) * H j * kf_Ξ ε ∧
      kf_F (K := K) ε ((j + 1 : ℕ) : ℤ) = ι ((Qinf : K⟦X⟧)⁻¹) * H (j + 1) * kf_Ξ ε from (h j).1
  intro j
  induction j with
  | zero =>
    have h0 := kf_F_zero (K := K) ε hε
    have h1 := kf_F_rec (K := K) ε hε 0
    simp only [Nat.cast_zero, mul_zero, pow_zero, map_one, one_mul, sub_add_cancel,
      zero_add] at h1
    refine ⟨by rw [Nat.cast_zero, h0, H_zero, mul_one], ?_⟩
    rw [Nat.cast_one, ← h1, h0, H_one]
    ring
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := kf_F_rec (K := K) ε hε (j + 1)
    have h2 := H_rec (K := K) j
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, ih.1, ih.2] at h1
    rw [show ((j + 1 + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
    rw [map_sub, map_one] at h2
    linear_combination (ι ((Qinf : K⟦X⟧)⁻¹) * kf_Ξ ε) * h2 - h1

/-- **Lemma P131 (i)** (v150): for every `j ≥ 0`,
`Σ_{κ≥0} Q^{κ²/4 − jκ/2}·H_κ(z)/(Q)_κ = Q^{−j²/4}·H_j(z)·Ξ(z)/(Q)∞`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, split by the parity `ε ∈ {0, 1}` of
`κ − j` (equivalently of the `z`-degree), and multiplied by `Q^{(j²−ε)/4}` so that all powers
are powers of `s`: `Σ_{κ−j ≡ ε} s^{((κ−j)²−ε)/2}·H_κ/(Q)_κ = H_j·(Q^{−ε/4}Ξ_ε)/(Q)∞`, as a
`HasSum` in the coefficientwise topology; the sum over both `ε` is the identity of the text
times `Q^{j²/4}`. The Durfee rectangle identity is proved (`cauchyQ`, through
`V152.hasSum_inner`), not assumed; the induction on `j` is the recursion of the addendum.

[formalises: v150 Lemma P131 (i)] -/
theorem lemmaP131_i (ε : ℕ) (hε : ε < 2) (j : ℕ) :
    HasSum (fun κ : ℕ ↦ ι (kf_ξ ε ((κ : ℤ) - j) * Pinv κ) * H κ)
      (ι ((Qinf : K⟦X⟧)⁻¹) * H j * kf_Ξ ε) :=
  kf_F_eq (K := K) ε hε j ▸ kf_hasSum_F ε j

/-! ## Part (iii) -/

lemma kf_H_U0 : (H 0 : ZR K) = kf_Uj 0 := by simp [kf_Uj, H_zero, z_zero]

lemma kf_H_U1 : (H 1 : ZR K) = kf_Uj 1 := by
  rw [H_one, kf_Uj, sum_range_succ, sum_range_one]; norm_num

lemma kf_H_U2 : (H 2 : ZR K) = kf_Uj 2 + ι (X ^ 2) * kf_Uj 0 := by
  have h := H_rec (K := K) 0
  rw [H_one, H_zero] at h
  have e : (z 1 + z (-1)) * (z 1 + z (-1)) = z 2 + 2 * z 0 + (z (-2) : ZR K) := by
    rw [mul_add, add_mul, add_mul, ← z_add, ← z_add, ← z_add, ← z_add]; norm_num; ring
  simp only [kf_Uj, sum_range_succ] at h e ⊢
  norm_num at h e ⊢
  simp only [z_zero, mul_one] at h e ⊢
  linear_combination e - h

/-- `CT[Θ·E·H_κ·L(sz)]`, the `κ`-th lattice value up to `−2s^{−κ}` (Theorem 144). -/
noncomputable def kf_c (κ : ℕ) : K⟦X⟧ := CT (Θ * (E * (H κ * Lsz)))

/-- (i) under `CT[Θ·E·L(sz)·]`. -/
lemma kf_hasSum_G (ε : ℕ) (hε : ε < 2) (j : ℕ) :
    HasSum (fun κ : ℕ ↦ kf_ξ ε ((κ : ℤ) - j) * Pinv κ * kf_c κ)
      ((Qinf : K⟦X⟧)⁻¹ * CT (Θ * (E * (Lsz * (H j * kf_Ξ ε))))) := by
  have h := hasSum_CT ((lemmaP131_i (K := K) ε hε j).mul_left (Θ * E * Lsz))
  convert h using 1
  · funext κ
    rw [kf_c, ← CT_ι_mul]
    congr 1; ring
  · rw [← CT_ι_mul]
    congr 1; ring

/-- `Q^{−ε/4}Γ_{j,ε} = Σ_n γ_n sⁿ·(T_ε(n + j) − T_ε(n − j − 2))·Q^{−ε/4}`. -/
noncomputable def kf_Γ (j ε : ℕ) : K⟦X⟧ :=
  ∑' n : ℕ, γ n * X ^ n * (kf_Tz ε ((n : ℤ) + j) - kf_Tz ε ((n : ℤ) - j - 2))

lemma kf_Γ_eq (j ε : ℕ) : CT (Θ * (E * (Lsz * (kf_Uj j * kf_Ξ ε)))) = (kf_Γ (K := K) j ε) := by
  have h := hasSum_CT (((hasSum_Lsz (K := K)).mul_right (kf_Uj j * kf_Ξ ε)).mul_left (Θ * E))
  rw [kf_Γ, show Θ * (E * (Lsz * (kf_Uj j * kf_Ξ ε))) = Θ * E * (Lsz * (kf_Uj j * kf_Ξ ε)) by
    ring, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have e : Θ * E * (ι (γ n) * z n * X ^ n * (kf_Uj j * kf_Ξ ε)) =
      ι (γ n * X ^ n) * (Θ * E * z n * kf_Uj j * kf_Ξ ε : ZR K) := by
    rw [map_mul, map_pow, ι_X]; ring
  rw [e, CT_ι_mul, lemmaP131_ii_U]

/-- The `κ`-th term of `−½·𝓛(G_{j,ε})`. -/
noncomputable def kf_tm (j ε κ : ℕ) : K⸨X⸩ :=
  𝓛 (-(C (2⁻¹ : K) * (kf_ξ ε ((κ : ℤ) - j) * Pinv κ * kf_c κ)))

lemma kf_hasSum_tm (ε : ℕ) (hε : ε < 2) (j a : ℕ) (ha2 : a < 2) (ha : (a + j + ε) % 2 = 0) :
    HasSum (fun i : ℕ ↦ kf_tm (K := K) j ε (2 * i + a))
      (𝓛 (-(C (2⁻¹ : K) * ((Qinf : K⟦X⟧)⁻¹ * CT (Θ * (E * (Lsz * (H j * kf_Ξ ε)))))))) := by
  have h := hasSum_coe (((kf_hasSum_G (K := K) ε hε j).mul_left (C (2⁻¹ : K))).neg)
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + a) := fun x y h ↦ by simp at h; omega
  refine (hinj.hasSum_iff fun κ hκ ↦ ?_).2 h
  have : kf_ξ (K := K) ε ((κ : ℤ) - j) = 0 := by
    rw [kf_ξ, ite_eq_right]
    intro h
    exact absurd ⟨(κ - a) / 2, show 2 * ((κ - a) / 2) + a = κ by omega⟩ hκ
  simp [this]

lemma kf_term (h2 : (2 : K) ≠ 0) (κ ε j : ℕ) (hε : ε < 2) (p r : ℤ)
    (hpar : ((κ : ℤ) - j - ε) % 2 = 0) (hexp' : ((κ : ℤ) - j) ^ 2 - ε = 2 * (2 * p + κ - r)) :
    (Qt : K⸨X⸩) ^ p * kf_U κ * 𝓛 (Pinv κ) = sL ^ r * kf_tm j ε κ := by
  have hexp : 2 * p + κ = r + (((κ : ℤ) - j) ^ 2 - ε) / 2 := by
    rw [hexp', Int.mul_ediv_cancel_left _ two_ne_zero]; ring
  have hm := kf_sq_par ((κ : ℤ) - j)
  have hnn : 0 ≤ (((κ : ℤ) - j) ^ 2 - ε) / 2 := by
    have ha := Int.le_self_sq |(κ : ℤ) - j|; rw [sq_abs] at ha
    have := le_abs_self ((κ : ℤ) - j); have := neg_le_abs ((κ : ℤ) - j)
    generalize ((κ : ℤ) - j) ^ 2 = A at hm ha ⊢; omega
  rw [kf_U, (theorem144 h2 κ).1, kf_tm, kf_ξ, ite_eq_left hpar, yt]
  simp only [map_neg, map_mul, map_pow]
  rw [show 𝓛 X = sL from rfl, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hnn, Qt_eq,
    ← zpow_mul, show kf_c κ = CT (Θ * (E * (H κ * Lsz))) from rfl]
  have key : (sL : K⸨X⸩) ^ (2 * p) * sL ^ (κ : ℤ) =
      sL ^ r * sL ^ ((((κ : ℤ) - j) ^ 2 - ε) / 2) := by
    rw [← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero, hexp]
  linear_combination (-(𝓛 (C (2⁻¹ : K))) * 𝓛 (CT (Θ * (E * (H κ * Lsz)))) * 𝓛 (Pinv κ)) * key

lemma kf_CT_H0 (ε : ℕ) : CT (Θ * (E * (Lsz * (H 0 * kf_Ξ ε)))) = (kf_Γ (K := K) 0 ε) := by
  rw [kf_H_U0, kf_Γ_eq]

lemma kf_CT_H1 (ε : ℕ) : CT (Θ * (E * (Lsz * (H 1 * kf_Ξ ε)))) = (kf_Γ (K := K) 1 ε) := by
  rw [kf_H_U1, kf_Γ_eq]

lemma kf_CT_H2 (ε : ℕ) : CT (Θ * (E * (Lsz * (H 2 * kf_Ξ ε)))) =
    (kf_Γ (K := K) 2 ε) + X ^ 2 * kf_Γ 0 ε := by
  rw [kf_H_U2, ← kf_Γ_eq, ← kf_Γ_eq, ← CT_ι_mul, ← map_add]
  congr 1; ring

lemma kf_fin {S : K⸨X⸩} {x : K⟦X⟧} (h : S = 𝓛 (-(C (2⁻¹ : K) * ((Qinf : K⟦X⟧)⁻¹ * x)))) :
    ((Qt : K⸨X⸩); Qt)_∞ * S = -𝓛 (C (2⁻¹ : K) * x) := by
  rw [h, ← kf_L_Qinf, ← map_mul, ← map_neg]
  congr 1
  linear_combination (-(C (2⁻¹ : K) * x)) * Qinf_mul_inv (K := K)

/-- **Lemma P131 (iii, 𝔲₊)** (v150): `(Q)∞·𝔲₊ = −½·Γ_{0,0}`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `𝔲₊` the single sum of v104 over the
lattice values `u_{−κ}` of `k = 1` (`uK`) in the base `Q = s²` (`kf_uPq Qt kf_U`, as in
Corollary 26 (b)); `Γ_{0,0} = Σ_n γ_n sⁿ(T₀(n) − T₀(n − 2))` (`kf_Γ`). Theorem 144 is proved
(`theorem144`), so this is unconditional.

[formalises: v150 Lemma P131 (iii, 𝔲₊)] -/
theorem lemmaP131_iii_uP (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_uPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 0 0) := by
  refine kf_fin ?_
  rw [kf_uPq, ← kf_CT_H0]
  refine HasSum.tsum_eq ?_
  convert kf_hasSum_tm (K := K) 0 (by norm_num) 0 0 (by norm_num) (by norm_num) using 1
  funext i
  rw [div_eq_mul_inv, ← map_Pinv, kf_term h2 (2 * i) 0 0 (by norm_num) _ 0 (by omega)
    (by push_cast; ring)]
  simp

/-- **Lemma P131 (iii, 𝔲₋)** (v150): `(Q)∞·𝔲₋ = −½·Q^{1/4}Γ_{0,1}`, i.e. `−½·s·(Q^{−1/4}Γ_{0,1})`.

Scope: as for `lemmaP131_iii_uP`: in `K((s))`, `Q = s²`, `2 ≠ 0`; `𝔲₋` the single sum of
v104/v105 over `uK` in the base `Q = s²` (`kf_uMq Qt kf_U`); `Γ_{j,ε}` written as `kf_Γ j ε`,
which is `Q^{−ε/4}Γ_{j,ε}` (so the powers `Q^{±1/4}` of the text are absorbed).

[formalises: v150 Lemma P131 (iii, 𝔲₋)] -/
theorem lemmaP131_iii_uM (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_uMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 0 1)) := by
  refine kf_fin ?_
  rw [kf_uMq]
  refine HasSum.tsum_eq ?_
  convert (kf_hasSum_tm (K := K) 1 (by norm_num) 0 1 (by norm_num) (by norm_num)).mul_left
    (sL : K⸨X⸩) using 1
  · funext i
    rw [div_eq_mul_inv, ← map_Pinv, kf_term h2 (2 * i + 1) 1 0 (by norm_num) _ 1 (by omega)
      (by push_cast; ring), zpow_one]
  · rw [kf_CT_H0, show (sL : K⸨X⸩) = 𝓛 X from rfl, ← map_mul]
    congr 1; ring

/-- **Lemma P131 (iii, 𝔴₊)** (v150): `(Q)∞·𝔴₊ = −½·Q^{−1/4}Γ_{1,1}`.

Scope: as for `lemmaP131_iii_uP`: in `K((s))`, `Q = s²`, `2 ≠ 0`; `𝔴₊` the single sum of
v104/v105 over `uK` in the base `Q = s²` (`kf_wPq Qt kf_U`); `Γ_{j,ε}` written as `kf_Γ j ε`,
which is `Q^{−ε/4}Γ_{j,ε}` (so the powers `Q^{±1/4}` of the text are absorbed).

[formalises: v150 Lemma P131 (iii, 𝔴₊)] -/
theorem lemmaP131_iii_wP (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 1 1) := by
  refine kf_fin ?_
  rw [kf_wPq, ← kf_CT_H1]
  refine HasSum.tsum_eq ?_
  convert kf_hasSum_tm (K := K) 1 (by norm_num) 1 0 (by norm_num) (by norm_num) using 1
  funext i
  rw [div_eq_mul_inv, ← map_Pinv, kf_term h2 (2 * i) 1 1 (by norm_num) _ 0 (by omega)
    (by push_cast; ring)]
  simp

/-- **Lemma P131 (iii, 𝔴₋)** (v150): `(Q)∞·𝔴₋ = −½·Q^{1/2}Γ_{1,0}`, `Q^{1/2} = s`.

Scope: as for `lemmaP131_iii_uP`: in `K((s))`, `Q = s²`, `2 ≠ 0`; `𝔴₋` the single sum of
v104/v105 over `uK` in the base `Q = s²` (`kf_wMq Qt kf_U`); `Γ_{j,ε}` written as `kf_Γ j ε`,
which is `Q^{−ε/4}Γ_{j,ε}` (so the powers `Q^{±1/4}` of the text are absorbed).

[formalises: v150 Lemma P131 (iii, 𝔴₋)] -/
theorem lemmaP131_iii_wM (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 1 0)) := by
  refine kf_fin ?_
  rw [kf_wMq]
  refine HasSum.tsum_eq ?_
  convert (kf_hasSum_tm (K := K) 0 (by norm_num) 1 1 (by norm_num) (by norm_num)).mul_left
    (sL : K⸨X⸩) using 1
  · funext i
    rw [div_eq_mul_inv, ← map_Pinv, kf_term h2 (2 * i + 1) 0 1 (by norm_num) _ 1 (by omega)
      (by push_cast; ring), zpow_one]
  · rw [kf_CT_H1, show (sL : K⸨X⸩) = 𝓛 X from rfl, ← map_mul]
    congr 1; ring

/-- **Lemma P131 (iii, 𝔳₋)** (v150): `(Q)∞·𝔳₋ = −½·Q^{5/4}Γ_{2,1}`.

Scope: as for `lemmaP131_iii_uP`: in `K((s))`, `Q = s²`, `2 ≠ 0`; `𝔳₋` the single sum of v104
over `uK` in the base `Q = s²` (`kf_vMq Qt kf_U`); `kf_Γ 2 1 = Q^{−1/4}Γ_{2,1}`, so the factor is
`Q^{3/2} = s³`. As in the addendum, `1/(Q)_{κ−1} = (1 − Q^κ)/(Q)_κ` splits the sum into the
parts with `H₂` and `H₀`, and `H₂ = U₂ + Q·U₀`.

[formalises: v150 Lemma P131 (iii, 𝔳₋)] -/
theorem lemmaP131_iii_vM (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 3 * kf_Γ 2 1)) := by
  refine kf_fin ?_
  rw [kf_vMq]
  refine HasSum.tsum_eq ?_
  convert ((kf_hasSum_tm (K := K) 1 (by norm_num) 2 1 (by norm_num) (by norm_num)).mul_left
    ((sL : K⸨X⸩) ^ 3)).sub ((kf_hasSum_tm (K := K) 1 (by norm_num) 0 1 (by norm_num)
      (by norm_num)).mul_left ((sL : K⸨X⸩) ^ 5)) using 1
  · funext i
    rw [div_eq_mul_inv, ← map_Pinv, ← V152.Pinv_succ (2 * i)]
    have e1 := kf_term h2 (2 * i + 1) 1 2 (by norm_num) (((i : ℤ) - 1) ^ 2) 3 (by omega)
      (by push_cast; ring)
    have e2 := kf_term h2 (2 * i + 1) 1 0 (by norm_num) ((i : ℤ) ^ 2 + 2) 5 (by omega)
      (by push_cast; ring)
    have e3 : (Qt : K⸨X⸩) ^ ((i : ℤ) ^ 2 + 2) =
        Qt ^ (((i : ℤ) - 1) ^ 2) * sL ^ (2 * (2 * i + 1)) := by
      rw [Qt_eq, ← zpow_mul, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ sL_ne_zero]
      congr 1; push_cast; ring
    rw [e3] at e2
    simp only [zpow_ofNat] at e1 e2
    linear_combination e1 - e2
  · rw [kf_CT_H2, kf_CT_H0, show (sL : K⸨X⸩) = 𝓛 X from rfl, ← map_pow, ← map_pow, ← map_mul,
      ← map_mul, ← map_sub]
    congr 1; ring

/-- **Lemma P131 (iii, 𝔳₊)** (v150): `(Q)∞·𝔳₊ = −½·Q·Γ_{2,0}`.

Scope: as for `lemmaP131_iii_vM`; `𝔳₊ = kf_vPq Qt kf_U` (`Σ_{i≥1}`, written with `i + 1`); the
term `κ = 0` of the two parts cancels.

[formalises: v150 Lemma P131 (iii, 𝔳₊)] -/
theorem lemmaP131_iii_vP (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 2 * kf_Γ 2 0)) := by
  refine kf_fin ?_
  rw [kf_vPq]
  refine HasSum.tsum_eq ?_
  have hA := kf_hasSum_tm (K := K) 0 (by norm_num) 2 0 (by norm_num) (by norm_num)
  have hB := kf_hasSum_tm (K := K) 0 (by norm_num) 0 0 (by norm_num) (by norm_num)
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at hA hB
  have hb : (sL : K⸨X⸩) ^ 2 * kf_tm 2 0 (2 * 0 + 0) = sL ^ 4 * kf_tm 0 0 (2 * 0 + 0) := by
    have x2 : kf_ξ (K := K) 0 (((2 * 0 + 0 : ℕ) : ℤ) - (2 : ℕ)) = X ^ 2 := by
      rw [kf_ξ]; norm_num
    have x0 : kf_ξ (K := K) 0 (((2 * 0 + 0 : ℕ) : ℤ) - (0 : ℕ)) = 1 := by
      rw [kf_ξ]; norm_num
    rw [kf_tm, kf_tm, x2, x0]
    simp only [map_neg, map_mul, map_pow, map_one]
    rw [show 𝓛 X = sL from rfl]
    ring
  convert (hA.mul_left ((sL : K⸨X⸩) ^ 2)).sub (hB.mul_left ((sL : K⸨X⸩) ^ 4)) using 1
  · funext i
    rw [div_eq_mul_inv, ← map_Pinv, ← V152.Pinv_succ (2 * i + 1),
      show 2 * (i + 1) + 0 = 2 * i + 2 by ring]
    have e1 := kf_term h2 (2 * i + 2) 0 2 (by norm_num) ((i : ℤ) * (i - 1)) 2 (by omega)
      (by push_cast; ring)
    have e2 := kf_term h2 (2 * i + 2) 0 0 (by norm_num) ((i : ℤ) ^ 2 + i + 2) 4 (by omega)
      (by push_cast; ring)
    have e3 : (Qt : K⸨X⸩) ^ ((i : ℤ) ^ 2 + i + 2) =
        Qt ^ ((i : ℤ) * (i - 1)) * sL ^ (2 * (2 * i + 1 + 1)) := by
      rw [Qt_eq, ← zpow_mul, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ sL_ne_zero]
      congr 1; push_cast; ring
    rw [e3] at e2
    simp only [zpow_ofNat] at e1 e2
    linear_combination e1 - e2
  · rw [mul_sub, mul_sub, hb, kf_CT_H2, kf_CT_H0, show (sL : K⸨X⸩) = 𝓛 X from rfl, ← map_pow,
      ← map_pow, ← map_mul, ← map_mul]
    rw [sub_sub_sub_cancel_right, ← map_sub]
    congr 1; ring

/-- **Lemma P131 (iii)** (v150): `(Q)∞·(𝔲₊, 𝔲₋, 𝔴₊, 𝔴₋, 𝔳₊, 𝔳₋) = −½·(Γ_{0,0}, Q^{1/4}Γ_{0,1},
Q^{−1/4}Γ_{1,1}, Q^{1/2}Γ_{1,0}, Q·Γ_{2,0}, Q^{5/4}Γ_{2,1})`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; the six sums over the lattice values `uK`
in the base `Q = s²` (`kf_uPq Qt kf_U`, …, `kf_vMq Qt kf_U`); `kf_Γ j ε = Q^{−ε/4}Γ_{j,ε}`, so the
factors become `1, s, 1, s, s², s³`. Unconditional: Theorem 144 is proved (`theorem144`).

[formalises: v150 Lemma P131 (iii)] -/
theorem lemmaP131_iii (h2 : (2 : K) ≠ 0) :
    ((Qt : K⸨X⸩); Qt)_∞ * kf_uPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 0 0) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_uMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 0 1)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 1 1) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 1 0)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 2 * kf_Γ 2 0)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 3 * kf_Γ 2 1)) :=
  ⟨lemmaP131_iii_uP h2, lemmaP131_iii_uM h2, lemmaP131_iii_wP h2, lemmaP131_iii_wM h2,
    lemmaP131_iii_vP h2, lemmaP131_iii_vM h2⟩

/-- **Lemma P131** (v150): (i), (ii) and (iii).

Scope: the scopes of `lemmaP131_i` (in `K[z, z⁻¹][[s]]`, by parity `ε ∈ {0, 1}`, times
`Q^{(j²−ε)/4}`), `lemmaP131_ii` (times `Q^{−ε/4}`) and `lemmaP131_iii` (in `K((s))`, `2 ≠ 0`); the
Durfee rectangle identity and Theorem 144, assumed in the text, are proved.

[formalises: v150 Lemma P131] -/
theorem lemmaP131 (h2 : (2 : K) ≠ 0) :
    (∀ ε j : ℕ, ε < 2 → HasSum (fun κ : ℕ ↦ ι (kf_ξ ε ((κ : ℤ) - j) * Pinv κ) * H κ)
      (ι ((Qinf : K⟦X⟧)⁻¹) * H j * kf_Ξ ε)) ∧
    (∀ (ε j : ℕ) (N : ℤ), (CT (Θ * E * z N * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε N - kf_Tz ε (N - 2) ∧
      (CT (Θ * E * z N * kf_Uj j * kf_Ξ ε) : K⟦X⟧) = kf_Tz ε (N + j) - kf_Tz ε (N - j - 2)) ∧
    (((Qt : K⸨X⸩); Qt)_∞ * kf_uPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 0 0) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_uMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 0 1)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * kf_Γ 1 1) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_wMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X * kf_Γ 1 0)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vPq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 2 * kf_Γ 2 0)) ∧
    ((Qt : K⸨X⸩); Qt)_∞ * kf_vMq Qt kf_U = -𝓛 (C (2⁻¹ : K) * (X ^ 3 * kf_Γ 2 1))) :=
  ⟨fun ε j hε ↦ lemmaP131_i ε hε j, fun ε j N ↦ lemmaP131_ii ε j N, lemmaP131_iii h2⟩

end MockTheta.K150
