module

public import MockTheta.K154Thm
public import MockTheta.K158P153
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158: `S` as a sum of simple fractions (Lemma P154)

`t_i(n) = (Q)_n·Q^{n+1}/((Q)_{n−i}(Q)_{n+i+1})` (`km_t`), `σ_i = Σ_{n≥i} t_i(n)` (`km_σ`),
`G_i(n)` (`km_G`), `𝒫_i = Σ_{|m|≤i} (−1)^m Q^{m(3m−1)/2}` (`km_P`), `w_i` (`km_w'`), in
`K⟦s⟧` with `Q = s²`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `(Q)_n` with `Q = s²`. -/
noncomputable abbrev km_pq (n : ℕ) : K⟦X⟧ := ((X ^ 2 : K⟦X⟧); X ^ 2)_n

/-- `t_i(n) = (Q)_n·Q^{n+1}/((Q)_{n−i}(Q)_{n+i+1})` for `n ≥ i`, and `0` for `n < i`. -/
noncomputable def km_t (i n : ℕ) : K⟦X⟧ :=
  if i ≤ n then km_pq n * X ^ (2 * (n + 1)) * Pinv (n - i) * Pinv (n + i + 1) else 0

/-- `G_i(n) = (Q)_n·Q^{i+1}(1 + Q^{i+1})/((Q)_{n−i−1}(Q)_{n+i+1})` for `n ≥ i + 1`, and `0` for
`n ≤ i` (`G_i(i) = 0`, `1/(Q)_{−1} = 0`). -/
noncomputable def km_G (i n : ℕ) : K⟦X⟧ :=
  if i + 1 ≤ n then km_pq n * (X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1)))) *
    Pinv (n - i - 1) * Pinv (n + i + 1) else 0

/-- `σ_i = Σ_{n≥i} t_i(n)`. -/
noncomputable def km_σ (i : ℕ) : K⟦X⟧ := ∑' n : ℕ, km_t i n

lemma km_pq_succ (n : ℕ) : (km_pq (n + 1) : K⟦X⟧) = km_pq n * (1 - X ^ (2 * (n + 1))) := by
  rw [km_pq, qPochhammer_succ']; ring

lemma km_t_eq (i n k : ℕ) (h : n = i + k) : km_t (K := K) i n =
    km_pq (i + k) * X ^ (2 * (i + k + 1)) * Pinv k * Pinv (2 * i + k + 1) := by
  subst h
  simp only [km_t, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  ring_nf

lemma km_t_lt (i n : ℕ) (h : n < i) : km_t (K := K) i n = 0 := by
  simp [km_t, show ¬ i ≤ n by omega]

lemma km_G_eq (i n k : ℕ) (h : n = i + k + 1) : km_G (K := K) i n =
    km_pq (i + k + 1) * (X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1)))) * Pinv k *
      Pinv (2 * i + k + 2) := by
  subst h
  simp only [km_G, show i + 1 ≤ i + k + 1 by omega, ↓reduceIte,
    show i + k + 1 - i - 1 = k by omega]
  ring_nf

lemma km_G_self (i : ℕ) : km_G (K := K) i i = 0 := by
  simp [km_G]

/-- **Lemma P154 (i)** (v158). For `i ≥ 0`, `n ≥ i`:
`t_i(n) + Q^{3i+3}·t_{i+1}(n) = G_i(n + 1) − G_i(n)`.

Scope: in `K⟦s⟧`, `K` any field, `Q = s²`; `t_{i+1}(i) = 0` and `G_i(i) = 0` are built into the
definitions (`km_t`, `km_G`).

[formalises: v158 Lemma P154 (i)] -/
theorem lemmaP154_i (i n : ℕ) (hn : i ≤ n) :
    km_t (K := K) i n + X ^ (6 * i + 6) * km_t (i + 1) n = km_G i (n + 1) - km_G i n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases k with _ | k
  · have p1 := Pinv_succ_ps (K := K) (2 * i + 1)
    have hp := km_pq_succ (K := K) i
    rw [km_t_eq i _ 0 rfl, km_t_lt (i + 1) _ (by omega), km_G_eq i _ 0 rfl,
      show i + 0 = i by omega, km_G_self, Pinv_zero]
    rw [show i + 0 + 1 = i + 1 by omega, hp, show 2 * i + 0 + 2 = 2 * i + 1 + 1 by omega, ← p1]
    ring
  · have p1 := Pinv_succ_ps (K := K) (2 * i + k + 2)
    have p2 := Pinv_succ_ps (K := K) k
    have hp := km_pq_succ (K := K) (i + k + 1)
    rw [km_t_eq i _ (k + 1) rfl, km_t_eq (i + 1) _ k (by omega), km_G_eq i _ (k + 1) (by omega),
      km_G_eq i _ k (by omega)]
    rw [show i + (k + 1) = i + k + 1 by omega, show i + 1 + k = i + k + 1 by omega,
      show i + k + 1 + 1 = i + k + 1 + 1 by omega, hp,
      show 2 * (i + 1) + k + 1 = 2 * i + k + 2 + 1 by omega,
      show 2 * i + (k + 1) + 1 = 2 * i + k + 2 by omega,
      show 2 * i + (k + 1) + 2 = 2 * i + k + 2 + 1 by omega, ← p1, ← p2]
    ring

lemma km_t_dvd (i n : ℕ) : (X : K⟦X⟧) ^ (2 * (n + 1)) ∣ km_t i n := by
  unfold km_t
  split_ifs
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _
  · exact dvd_zero _

lemma km_summable_t (i : ℕ) : Summable (km_t (K := K) i) :=
  km_summable (n := fun n ↦ n) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun n ↦
    (pow_dvd_pow _ (by omega)).trans (km_t_dvd i n)

/-- `X^{2(j+1)}` divides `G_i(i + j + 1) − Q^{i+1}(1 + Q^{i+1})/(Q)∞`. -/
lemma km_G_lim (i j : ℕ) : (X : K⟦X⟧) ^ (2 * (j + 1)) ∣
    km_G i (i + j + 1) - X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1))) * bInv PQ := by
  rw [km_G_eq i _ j rfl]
  set γ : K⟦X⟧ := X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1)))
  set B : K⟦X⟧ := bInv PQ
  obtain ⟨e1, he1⟩ := X_pow_dvd_bInv_sub_Pinv (K := K) j
  obtain ⟨e2, he2⟩ := (pow_dvd_pow (X : K⟦X⟧) (show 2 * (j + 1) ≤ 2 * (2 * i + j + 2 + 1) by
    omega)).trans (X_pow_dvd_bInv_sub_Pinv (K := K) (2 * i + j + 2))
  obtain ⟨e3, he3⟩ := (pow_dvd_pow (X : K⟦X⟧) (show 2 * (j + 1) ≤ 2 * (i + j + 1 + 1) by
    omega)).trans (X_pow_dvd_bInv_sub_Pinv (K := K) (i + j + 1))
  have ha := poch_mul_Pinv (K := K) (i + j + 1)
  have q1 : Pinv j = B - X ^ (2 * (j + 1)) * e1 := by linear_combination -he1
  have q2 : Pinv (2 * i + j + 2) = B - X ^ (2 * (j + 1)) * e2 := by linear_combination -he2
  have q3 : Pinv (i + j + 1) = B - X ^ (2 * (j + 1)) * e3 := by linear_combination -he3
  rw [q3] at ha
  rw [q1, q2]
  exact ⟨γ * km_pq (i + j + 1) * (-B * e1 - B * e2 + X ^ (2 * (j + 1)) * e1 * e2 + B * e3), by
    linear_combination γ * B * ha⟩

lemma km_hasSum_rel (i : ℕ) :
    HasSum (fun j ↦ km_t (K := K) i (i + j) + X ^ (6 * i + 6) * km_t (i + 1) (i + j))
      (X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1))) * bInv PQ) := by
  set L : K⟦X⟧ := X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1))) * bInv PQ
  set a : ℕ → K⟦X⟧ := fun j ↦ L - km_G (K := K) i (i + j) with ha
  set b : ℕ → K⟦X⟧ := fun j ↦ km_t (K := K) i (i + j) + X ^ (6 * i + 6) * km_t (i + 1) (i + j)
    with hb
  have hab : ∀ j, a j - a (j + 1) = b j := fun j ↦ by
    have := lemmaP154_i (K := K) i (i + j) (by omega)
    simp only [ha, hb]
    rw [show i + (j + 1) = i + j + 1 by omega]
    linear_combination -this
  have hbs : Summable b :=
    ((km_summable_t (K := K) i).comp_injective (add_right_injective i)).add
      (((km_summable_t (K := K) (i + 1)).comp_injective (add_right_injective i)).mul_left _)
  have hlim : Tendsto a atTop (𝓝 0) := by
    refine km_tendsto (n := fun j ↦ 2 * j) (tendsto_id.const_mul_atTop' (by norm_num)) fun j ↦ ?_
    rcases j with _ | j
    · simp
    · simp only [ha, sub_zero]
      rw [show i + (j + 1) = i + j + 1 by omega, ← neg_sub, dvd_neg]
      exact km_G_lim i j
  have h := km_hasSum_telescope a b hab hbs hlim
  simpa [ha, km_G_self] using h

lemma km_hasSum_σ0 : HasSum (km_t (K := K) 0) (bInv PQ - 1) := by
  set a : ℕ → K⟦X⟧ := fun j ↦ bInv PQ - Pinv j with ha
  have hab : ∀ j, a j - a (j + 1) = km_t 0 j := fun j ↦ by
    rw [km_t_eq 0 j j (by omega)]
    have h1 := Pinv_succ_ps (K := K) j
    have h2 : km_pq (K := K) j * Pinv j = 1 := poch_mul_Pinv j
    simp only [ha, zero_add, mul_zero]
    linear_combination h1 - X ^ (2 * (j + 1)) * Pinv (j + 1) * h2
  have hlim : Tendsto a atTop (𝓝 0) :=
    km_tendsto (n := fun j ↦ 2 * (j + 1))
      ((tendsto_add_atTop_nat 1).const_mul_atTop' (by norm_num)) fun j ↦ by
        simp only [ha, sub_zero]; exact X_pow_dvd_bInv_sub_Pinv j
  have h := km_hasSum_telescope a _ hab (km_summable_t 0) hlim
  simpa [ha, Pinv_zero] using h

/-- **Lemma P154 (ii)** (v158). `σ_i + Q^{3i+3}·σ_{i+1} = Q^{i+1}(1 + Q^{i+1})/(Q)∞`, and
`σ₀ = 1/(Q)∞ − 1`.

Scope: in `K⟦s⟧`, `K` any field, `Q = s²`; `σ_i = Σ_{n≥i} t_i(n)` is `km_σ` (a `tsum` over all
`n`, with `t_i(n) = 0` for `n < i`), `1/(Q)∞` is `bInv PQ`. Euler's identity for `σ₀` is proved
here by telescoping.

[formalises: v158 Lemma P154 (ii)] -/
theorem lemmaP154_ii (i : ℕ) :
    km_σ (K := K) i + X ^ (6 * i + 6) * km_σ (i + 1) =
      X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1))) * bInv PQ ∧
    km_σ (K := K) 0 = bInv PQ - 1 := by
  refine ⟨?_, km_hasSum_σ0.tsum_eq⟩
  have h1 := (hasSum_nat_add_iff' i).2 (km_summable_t (K := K) i).hasSum
  have h2 := (hasSum_nat_add_iff' i).2 (km_summable_t (K := K) (i + 1)).hasSum
  rw [sum_eq_zero fun n hn ↦ km_t_lt _ _ (by rw [mem_range] at hn; omega), sub_zero] at h1
  rw [sum_eq_zero fun n hn ↦ km_t_lt _ _ (by rw [mem_range] at hn; omega), sub_zero] at h2
  refine (h1.add (h2.mul_left (X ^ (6 * i + 6)))).unique ((km_hasSum_rel i).congr_fun fun j ↦ ?_)
  rw [add_comm j i]

/-- `𝒫_i = Σ_{|m|≤i} (−1)^m Q^{m(3m−1)/2}`, the partial sums of the pentagonal series. -/
noncomputable def km_P (i : ℕ) : K⟦X⟧ :=
  ∑ m ∈ Icc (-(i : ℤ)) i, (m.negOnePow : K⟦X⟧) * X ^ (m * (3 * m - 1)).toNat

/-- `w_i = (−1)ⁱQ^{i(i+1)/2}·σ_i`. -/
noncomputable def km_w' (i : ℕ) : K⟦X⟧ := (-1) ^ i * X ^ (i * (i + 1)) * km_σ i

lemma km_P_zero : km_P (K := K) 0 = 1 := by simp [km_P]

lemma km_P_succ (i : ℕ) : km_P (K := K) (i + 1) = km_P i +
    (-1) ^ (i + 1) * (X ^ ((i + 1) * (3 * i + 2)) + X ^ ((i + 1) * (3 * i + 4))) := by
  have e : Icc (-((i + 1 : ℕ) : ℤ)) (i + 1 : ℕ) =
      insert ((i + 1 : ℕ) : ℤ) (insert (-((i + 1 : ℕ) : ℤ)) (Icc (-(i : ℤ)) i)) := by
    ext m; simp only [mem_Icc, mem_insert]; push_cast; omega
  rw [km_P, e, sum_insert (by simp only [mem_insert, mem_Icc]; push_cast; omega),
    sum_insert (by simp only [mem_Icc]; push_cast; omega), ← km_P, Int.negOnePow_neg,
    km_negOnePow_nat]
  rw [show (((i + 1 : ℕ) : ℤ) * (3 * ((i + 1 : ℕ) : ℤ) - 1)).toNat = (i + 1) * (3 * i + 2) by
      rw [show ((i + 1 : ℕ) : ℤ) * (3 * ((i + 1 : ℕ) : ℤ) - 1) = (((i + 1) * (3 * i + 2) : ℕ) : ℤ)
        by push_cast; ring, Int.toNat_natCast],
    show (-((i + 1 : ℕ) : ℤ) * (3 * -((i + 1 : ℕ) : ℤ) - 1)).toNat = (i + 1) * (3 * i + 4) by
      rw [show -((i + 1 : ℕ) : ℤ) * (3 * -((i + 1 : ℕ) : ℤ) - 1) = (((i + 1) * (3 * i + 4) : ℕ) : ℤ)
        by push_cast; ring, Int.toNat_natCast]]
  ring

lemma km_σ_closed (i : ℕ) :
    X ^ (3 * i * (i + 1)) * km_σ (K := K) i = (-1) ^ i * (km_P i * bInv PQ - 1) := by
  induction i with
  | zero => simp [km_P_zero, (lemmaP154_ii (K := K) 0).2]
  | succ i ih =>
    have hii := (lemmaP154_ii (K := K) i).1
    have hP := km_P_succ (K := K) i
    have hs : ((-1 : K⟦X⟧) ^ (i + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination X ^ (3 * i * (i + 1)) * hii - ih - (-1) ^ (i + 1) * bInv PQ * hP +
      -(X ^ ((i + 1) * (3 * i + 2)) + X ^ ((i + 1) * (3 * i + 4))) * bInv PQ * hs

/-- **Lemma P154 (iii)** (v158). `σ_i = (−1)ⁱQ^{−3i(i+1)/2}·(𝒫_i/(Q)∞ − 1)`, so
`w_i = Q^{−i(i+1)}·(𝒫_i/(Q)∞ − 1)`.

Scope: in `K⟦s⟧`, `K` any field, `Q = s²`; both identities are stated multiplied by the power of
`Q` (`Q^{3i(i+1)/2}·σ_i = (−1)ⁱ(𝒫_i/(Q)∞ − 1)` and `Q^{i(i+1)}·w_i = 𝒫_i/(Q)∞ − 1`), which is
the same statement in `K((s))`; `𝒫_i` is `km_P`, `w_i` is `km_w'`, `1/(Q)∞` is `bInv PQ`.

[formalises: v158 Lemma P154 (iii)] -/
theorem lemmaP154_iii (i : ℕ) :
    X ^ (3 * i * (i + 1)) * km_σ (K := K) i = (-1) ^ i * (km_P i * bInv PQ - 1) ∧
    X ^ (2 * (i * (i + 1))) * km_w' (K := K) i = km_P i * bInv PQ - 1 := by
  refine ⟨km_σ_closed i, ?_⟩
  have h := km_σ_closed (K := K) i
  have hs : ((-1 : K⟦X⟧) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [km_w']
  linear_combination (-1) ^ i * h + (km_P i * bInv PQ - 1) * hs

end MockTheta.KM
