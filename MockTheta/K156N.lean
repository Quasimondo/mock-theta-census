module

public import MockTheta.K156E
public import MockTheta.K156Cone
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156: the numerator `N = z⁻¹(ϑ_ρ − ϑ_{−ρ})`: coefficients, (RN), Lemma P149 (ii)
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `N(z) = z⁻¹(ϑ_ρ(z) − ϑ_{−ρ}(z))`. -/
noncomputable def km_Nn (k : ℕ) (ρ : ℤ) : ZR K := z (-1) * (ϑ k ρ - ϑ k (-ρ))

lemma km_co_ϑ_dvd (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (e : ℤ) :
    (X : K⟦X⟧) ^ (2 * e.natAbs) ∣ X ^ (2 * (4 * k + 4)) * km_co (ϑ k ρ) e := by
  have h := (hasSum_CT ((hasSum_ϑ (K := K) k ρ hρ).mul_right (z (-e)))).mul_left
    ((X : K⟦X⟧) ^ (2 * (4 * k + 4)))
  refine km_dvd_of_hasSum h fun j ↦ ?_
  rw [mul_assoc, ← z_add, CT_ι_mul_z]
  split_ifs with he
  · rw [← pow_add]
    refine pow_dvd_pow _ ?_
    have h2 := Int.toNat_of_nonneg ((abs_nonneg j).trans (aE_nonneg k ρ j hρ))
    have h3 : e = ρ - 2 * (k + 1) * j := by omega
    have h5 : |ρ * j| ≤ k * |j| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
    have h6 : ρ * j ≤ k * |j| := (le_abs_self _).trans h5
    have he : |e| ≤ |ρ| + 2 * (k + 1) * |j| := by
      rw [h3]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (k + 1))]
    have hq : 0 ≤ (|j| - 1) * (|j| - 2) := by
      rcases le_or_gt |j| 1 with h | h
      · have := abs_nonneg j
        rcases (show |j| = 0 ∨ |j| = 1 by omega) with h' | h' <;> rw [h'] <;> norm_num
      · exact mul_nonneg (by omega) (by omega)
    have hk : (0 : ℤ) ≤ k + 1 := by positivity
    have hj2 : j ^ 2 = |j| ^ 2 := (sq_abs j).symm
    zify
    rw [h2, aE, hj2]
    nlinarith [mul_nonneg hk hq, abs_nonneg j]
  · rw [mul_zero]; exact dvd_zero _

lemma km_hasSum_co_ϑ (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (e : ℤ) :
    HasSum (fun j ↦ if ρ - 2 * (k + 1) * j = e then (X : K⟦X⟧) ^ (2 * (aE k ρ j).toNat) else 0)
      (km_co (ϑ k ρ) e) := by
  have h := hasSum_CT ((hasSum_ϑ (K := K) k ρ hρ).mul_right (z (-e)))
  refine h.congr_fun fun j ↦ ?_
  rw [mul_assoc (ι _ : ZR K), ← z_add, CT_ι_mul_z]
  by_cases hj : ρ - 2 * (k + 1) * j = e
  · simp [hj]
  · simp [hj, show ρ - 2 * (k + 1) * j + -e ≠ 0 by omega]

lemma km_co_ϑ_at (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (j : ℤ) :
    km_co (ϑ k ρ : ZR K) (ρ - 2 * (k + 1) * j) = X ^ (2 * (aE k ρ j).toNat) := by
  refine ((km_hasSum_co_ϑ k ρ hρ _).unique ?_)
  convert hasSum_ite_eq j ((X : K⟦X⟧) ^ (2 * (aE k ρ j).toNat)) using 1
  funext j'
  by_cases h : j' = j
  · subst h; simp
  · have : ρ - 2 * (k + 1) * j' ≠ ρ - 2 * (k + 1) * j := by
      intro h'; apply h; nlinarith
    simp [h, this]

lemma km_co_ϑ_off (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) {e : ℤ} (he : ∀ j, ρ - 2 * (k + 1) * j ≠ e) :
    km_co (ϑ k ρ : ZR K) e = 0 := by
  refine ((km_hasSum_co_ϑ k ρ hρ e).unique ?_)
  simp [he]

lemma km_co_Nn (k : ℕ) (ρ : ℤ) (d : ℤ) :
    km_co (km_Nn k ρ : ZR K) d = km_co (ϑ k ρ) (d + 1) - km_co (ϑ k (-ρ)) (d + 1) := by
  rw [km_Nn, km_co_z_mul, km_co_sub, sub_neg_eq_add]

/-- The coefficients of `ϑ_ρ` vanish off the class `ρ mod 2`. -/
lemma km_co_ϑ_parity (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) {e : ℤ} (he : ¬ 2 ∣ e - ρ) :
    km_co (ϑ k ρ : ZR K) e = 0 :=
  km_co_ϑ_off k ρ hρ fun j h ↦ he ⟨-((k + 1) * j), by rw [← h]; ring⟩

lemma km_co_Nn_parity (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) {d : ℤ} (hd : ¬ 2 ∣ d - (ρ - 1)) :
    km_co (km_Nn k ρ : ZR K) d = 0 := by
  have h2 : |-ρ| ≤ k := by rwa [abs_neg]
  rw [km_co_Nn, km_co_ϑ_parity k ρ hρ (by intro h; apply hd; convert h using 1; ring),
    km_co_ϑ_parity k (-ρ) h2 (by
      intro h; apply hd; obtain ⟨c, hc⟩ := h; exact ⟨c - ρ, by linarith⟩), sub_zero]

/-- `(RN)` for `ϑ`: the coefficient at `e + 2(k+1)` is `Q^{e+k+1}` times that at `e`. -/
lemma km_co_ϑ_shift (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (e : ℤ) :
    km_Lp (km_co (ϑ k ρ : ZR K) (e + 2 * (k + 1))) =
      (sL : K⸨X⸩) ^ (2 * (e + k + 1)) * km_Lp (km_co (ϑ k ρ) e) := by
  by_cases he : ∃ j, ρ - 2 * (k + 1) * j = e
  · obtain ⟨j, rfl⟩ := he
    rw [show ρ - 2 * (k + 1) * j + 2 * (k + 1) = ρ - 2 * (k + 1) * (j - 1) by ring,
      km_co_ϑ_at k ρ hρ, km_co_ϑ_at k ρ hρ, map_pow, map_pow, km_Lp_X, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add₀ km_sL_ne]
    congr 1
    have h1 := km_aE_cast k ρ j hρ
    have h2 := km_aE_cast k ρ (j - 1) hρ
    push_cast
    rw [h1, h2, aE, aE]
    ring
  · simp only [not_exists] at he
    rw [km_co_ϑ_off k ρ hρ he, km_co_ϑ_off k ρ hρ (e := e + 2 * (k + 1)) fun j h ↦
      he (j + 1) (by linarith), map_zero, mul_zero]

/-- (RN): `N_{d+2(k+1)} = Q^{d+k+2}·N_d`. -/
lemma km_co_Nn_shift (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (d : ℤ) :
    km_Lp (km_co (km_Nn k ρ : ZR K) (d + 2 * (k + 1))) =
      (sL : K⸨X⸩) ^ (2 * (d + k + 2)) * km_Lp (km_co (km_Nn k ρ) d) := by
  have h2 : |-ρ| ≤ k := by rwa [abs_neg]
  rw [km_co_Nn, km_co_Nn, show d + 2 * (k + 1) + 1 = d + 1 + 2 * (k + 1) by ring, map_sub,
    map_sub, km_co_ϑ_shift k ρ hρ, km_co_ϑ_shift k (-ρ) h2,
    show d + 1 + k + 1 = d + k + 2 by ring]
  ring

/-- `j ↦ A j² + B j + C` tends to `∞` for `A ≥ 1`. -/
lemma km_tendsto_quad (A B C : ℤ) (hA : 1 ≤ A) :
    Tendsto (fun j : ℤ ↦ A * j ^ 2 + B * j + C) cofinite atTop := by
  refine tendsto_atTop.2 fun D ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(|B| + |C| + |D| + 1)) (|B| + |C| + |D| + 1)).subset fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hj
  rw [Set.mem_Icc, ← abs_le]
  by_contra h
  rw [not_le] at h
  have h1 : |j| ^ 2 ≤ A * j ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg j]
  have h2 : -(|B| * |j|) ≤ B * j := by
    rw [← abs_mul]; exact neg_abs_le _
  have h3 := neg_abs_le C
  have h4 := le_abs_self D
  nlinarith [abs_nonneg B, abs_nonneg C, abs_nonneg D]

/-- The sign `(±1)^e`: `(−1)^{be}`. -/
noncomputable abbrev km_χ (b e : ℤ) : K⟦X⟧ := (((b * e).negOnePow : ℤ) : K⟦X⟧)

/-- The term `(±1)^e s^{me}·Q^{aE}` of `ϑ(±s^m)` at the index `j`, with `e = ρ − c − 2(k+1)j`. -/
noncomputable def km_tϑ (k : ℕ) (ρ m b c j : ℤ) : K⸨X⸩ :=
  (sL : K⸨X⸩) ^ (m * (ρ - c - 2 * (k + 1) * j) + 2 * aE k ρ j) *
    km_Lp (km_χ b (ρ - c - 2 * (k + 1) * j))

lemma km_summable_tϑ (k : ℕ) (ρ m b c : ℤ) : Summable (km_tϑ (K := K) k ρ m b c) := by
  refine km_summableL ?_ _
  have := km_tendsto_quad (2 * (k + 1)) (-2 * ρ - 2 * m * (k + 1)) (m * (ρ - c)) (by omega)
  refine this.congr fun j ↦ ?_
  rw [aE]; ring

/-- `Σ_e (±1)^e s^{me}·[z^{e+c}]ϑ_ρ` as a sum over `j`. -/
lemma km_hasSum_evalϑ (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (m b c : ℤ) :
    HasSum (fun e ↦ (sL : K⸨X⸩) ^ (m * e) * km_Lp (km_χ b e * km_co (ϑ k ρ : ZR K) (e + c)))
      (∑' j, km_tϑ k ρ m b c j) := by
  have hinj : Function.Injective (fun j : ℤ ↦ ρ - c - 2 * (k + 1) * j) := by
    intro j j' h; simp only at h; nlinarith
  rw [← hinj.hasSum_iff]
  · refine (km_summable_tϑ k ρ m b c).hasSum.congr_fun fun j ↦ ?_
    simp only [Function.comp, km_tϑ]
    rw [show ρ - c - 2 * (k + 1) * j + c = ρ - 2 * (k + 1) * j by ring, km_co_ϑ_at k ρ hρ,
      map_mul, map_pow, km_Lp_X, ← zpow_natCast, zpow_add₀ km_sL_ne,
      show ((2 * (aE k ρ j).toNat : ℕ) : ℤ) = 2 * aE k ρ j by push_cast; rw [km_aE_cast k ρ j hρ]]
    ring
  · intro e he
    rw [km_co_ϑ_off k ρ hρ (e := e + c) fun j h ↦ he ⟨j, by simp only; omega⟩, mul_zero,
      map_zero, mul_zero]

/-- **Lemma P149 (ii)** (v156): `N(s^m) = N(−s^m) = 0` for every integer `m`, as
`Σ_e (±1)^e s^{me}·N_e = 0` in `K((s))` (the sign `(−1)^{be}`, `b = 0` or `1`).

Scope: `K` a field, `Q = s²`, `k ≥ 0`, `|ρ| ≤ k`, every integer `m` and `b`;
`N = z⁻¹(ϑ_ρ − ϑ_{−ρ})` is `km_Nn k ρ`, `N_e` its coefficient of `z^e`. The proof pairs the
term `j` of `ϑ_ρ` with the term `m − j` of `ϑ_{−ρ}` (in the indexing of `ϑ_{−ρ}` used here).

[formalises: v156 Lemma P149 (ii)] -/
theorem lemmaP149_ii (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (m b : ℤ) :
    HasSum (fun e ↦ (sL : K⸨X⸩) ^ (m * e) * km_Lp (km_χ b e * km_co (km_Nn k ρ : ZR K) e)) 0 := by
  have h2 : |-ρ| ≤ k := by rwa [abs_neg]
  have h := (km_hasSum_evalϑ (K := K) k ρ hρ m b 1).sub (km_hasSum_evalϑ k (-ρ) h2 m b 1)
  have heq : ∑' j, km_tϑ (K := K) k ρ m b 1 j = ∑' j, km_tϑ (K := K) k (-ρ) m b 1 j := by
    rw [← (Equiv.subLeft m).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.subLeft_apply, km_tϑ, km_χ]
    congr 2
    · rw [aE, aE]; ring
    · congr 2
      rw [Int.negOnePow_eq_iff]
      refine ⟨b * (ρ + (k + 1) * (2 * j - m)), by ring⟩
  rw [heq, sub_self] at h
  refine h.congr_fun fun e ↦ ?_
  rw [km_co_Nn, mul_sub, map_sub, mul_sub]

end MockTheta.KM
