module

public import MockTheta.K158P154
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158: Lemma P154 (iv), the coefficients of `S`

The partial fractions `1/Π_{j≤n}(1 − c_jz)(1 − c_j/z) = Σ_{i≤n} A_{n,i}·(1/(1 − c_iz) +
1/(1 − c_i/z) − 1)`, `c_j = sQʲ`, are proved by Lagrange interpolation in `u = z + 1/z` over
`K((s))` (the nodes `u_i = c_i + 1/c_i`), and give the coefficients of `S`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The embedding `K⟦s⟧ → K((s))`. -/
noncomputable abbrev km_L : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K

/-- `c_j = sQʲ = s^{2j+1}` in `K((s))`. -/
noncomputable def km_c (j : ℕ) : K⸨X⸩ := sL ^ (2 * j + 1)

/-- The nodes `u_j = c_j + 1/c_j`. -/
noncomputable def km_u (j : ℕ) : K⸨X⸩ := km_c j + (km_c j)⁻¹

/-- `A_{n,i} = (−1)ⁱQ^{i(i+1)/2}/((Q)_{n−i}(Q)_{n+i+1})`. -/
noncomputable def km_A (n i : ℕ) : K⟦X⟧ :=
  (-1) ^ i * X ^ (i * (i + 1)) * Pinv (n - i) * Pinv (n + i + 1)

lemma km_L_X_pow (m : ℕ) : km_L ((X : K⟦X⟧) ^ m) = sL ^ m := by
  rw [map_pow]; rfl

lemma km_sL_pow_ne (m : ℕ) : (sL : K⸨X⸩) ^ m ≠ 0 := pow_ne_zero _ sL_ne_zero

lemma km_fac_lt (i j : ℕ) (h : j < i) : -km_c (K := K) j * (km_u i - km_u j) =
    km_L (K := K) (1 - X ^ (2 * (i + j + 1))) * (-(sL ^ (2 * (i - j)))⁻¹) *
      km_L (1 - X ^ (2 * (i - j))) := by
  simp only [map_sub, map_one, km_L_X_pow, km_u, km_c]
  have e1 : (sL : K⸨X⸩) ^ (2 * i + 1) = sL ^ (2 * j + 1) * sL ^ (2 * (i - j)) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (sL : K⸨X⸩) ^ (2 * (i + j + 1)) = sL ^ (2 * j + 1) * sL ^ (2 * j + 1) *
      sL ^ (2 * (i - j)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e1, e2]
  have := km_sL_pow_ne (K := K) (2 * j + 1)
  have := km_sL_pow_ne (K := K) (2 * (i - j))
  field_simp
  ring

lemma km_fac_gt (i j : ℕ) (h : i < j) : -km_c (K := K) j * (km_u i - km_u j) =
    km_L (K := K) (1 - X ^ (2 * (i + j + 1))) * km_L (1 - X ^ (2 * (j - i))) := by
  simp only [map_sub, map_one, km_L_X_pow, km_u, km_c]
  have e1 : (sL : K⸨X⸩) ^ (2 * j + 1) = sL ^ (2 * i + 1) * sL ^ (2 * (j - i)) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (sL : K⸨X⸩) ^ (2 * (i + j + 1)) = sL ^ (2 * i + 1) * sL ^ (2 * i + 1) *
      sL ^ (2 * (j - i)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e1, e2]
  have := km_sL_pow_ne (K := K) (2 * i + 1)
  have := km_sL_pow_ne (K := K) (2 * (j - i))
  field_simp
  ring

lemma km_erase_split (n i : ℕ) (hi : i ≤ n) :
    (range (n + 1)).erase i = range i ∪ Ico (i + 1) (n + 1) := by
  ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega

lemma km_erase_disj (i n : ℕ) : Disjoint (range i) (Ico (i + 1) (n + 1)) := by
  rw [disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega

lemma km_pq_prod (i : ℕ) : km_pq (K := K) i = ∏ k ∈ range i, (1 - X ^ (2 * (k + 1))) := by
  induction i with
  | zero => simp [km_pq]
  | succ i ih => rw [km_pq_succ, ih, prod_range_succ]

lemma km_L1 (i : ℕ) : ∏ j ∈ range i, (1 - (X : K⟦X⟧) ^ (2 * (i - j))) = km_pq i := by
  rw [km_pq_prod, ← prod_range_reflect]
  exact prod_congr rfl fun j hj ↦ by rw [mem_range] at hj; congr 2; omega

lemma km_L2 (i n : ℕ) :
    ∏ j ∈ Ico (i + 1) (n + 1), (1 - (X : K⟦X⟧) ^ (2 * (j - i))) = km_pq (n - i) := by
  rw [km_pq_prod, prod_Ico_eq_prod_range, show n + 1 - (i + 1) = n - i by omega]
  exact prod_congr rfl fun j _ ↦ by rw [show i + 1 + j - i = j + 1 by omega]

lemma km_L3 (i m : ℕ) :
    km_pq (K := K) i * ∏ j ∈ range m, (1 - X ^ (2 * (i + j + 1))) = km_pq (i + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, ← mul_assoc, ih, ← add_assoc, km_pq_succ]

lemma km_sum_tri (i : ℕ) : ∑ j ∈ range i, 2 * (i - j) = i * (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ', sum_congr rfl fun j _ ↦ show 2 * (i + 1 - (j + 1)) = 2 * (i - j) by omega,
      ih, Nat.sub_zero]
    ring

lemma km_prod_neg_inv (i : ℕ) : ∏ j ∈ range i, (-((sL : K⸨X⸩) ^ (2 * (i - j)))⁻¹) =
    (-1) ^ i * (sL ^ (i * (i + 1)))⁻¹ := by
  rw [prod_congr rfl fun j _ ↦ show -((sL : K⸨X⸩) ^ (2 * (i - j)))⁻¹ =
      (-1) * ((sL : K⸨X⸩) ^ (2 * (i - j)))⁻¹ by ring, prod_mul_distrib, prod_const, card_range,
    prod_inv_distrib, prod_pow_eq_pow_sum, km_sum_tri]

/-- The value of `(1 − c_i²)·Π_{j≠i}(1 + c_j² − c_j u)` at `u = u_i`, times `A_{n,i}`, is `1`. -/
lemma km_scalar (n i : ℕ) (hi : i ≤ n) :
    km_L (km_A n i * (1 - X ^ (2 * (2 * i + 1)))) *
      ∏ j ∈ (range (n + 1)).erase i, (-km_c (K := K) j * (km_u i - km_u j)) = 1 := by
  rw [km_erase_split n i hi, prod_union (km_erase_disj i n),
    prod_congr rfl fun j hj ↦ km_fac_lt i j (mem_range.1 hj),
    prod_congr rfl fun j hj ↦ km_fac_gt i j (by rw [mem_Ico] at hj; omega),
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, km_prod_neg_inv]
  simp only [← map_prod]
  rw [km_L1, km_L2]
  set F := fun j : ℕ ↦ (1 - (X : K⟦X⟧) ^ (2 * (i + j + 1)))
  have hR := Finset.mul_prod_erase (range (n + 1)) F (mem_range.2 (by omega : i < n + 1))
  rw [km_erase_split n i hi, prod_union (km_erase_disj i n)] at hR
  have h3 := km_L3 (K := K) i (n + 1)
  rw [show i + (n + 1) = n + i + 1 by omega] at h3
  have p1 : km_pq (K := K) (n - i) * Pinv (n - i) = 1 := poch_mul_Pinv _
  have p2 : km_pq (K := K) (n + i + 1) * Pinv (n + i + 1) = 1 := poch_mul_Pinv _
  have hF : F i = 1 - X ^ (2 * (2 * i + 1)) := by simp only [F]; ring_nf
  have hs : (sL : K⸨X⸩) ^ (i * (i + 1)) * (sL ^ (i * (i + 1)))⁻¹ = 1 :=
    mul_inv_cancel₀ (km_sL_pow_ne _)
  have hm : ((-1 : K⸨X⸩) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  set c : K⟦X⟧ := (-1) ^ i * X ^ (i * (i + 1))
  have key : km_A n i * (1 - X ^ (2 * (2 * i + 1))) * (∏ j ∈ range i, F j) *
      (∏ j ∈ Ico (i + 1) (n + 1), F j) * km_pq i * km_pq (n - i) = c := by
    rw [km_A, ← hF]
    linear_combination c * Pinv (n - i) * km_pq (n - i) * Pinv (n + i + 1) * km_pq i * hR +
      c * Pinv (n - i) * km_pq (n - i) * Pinv (n + i + 1) * h3 +
      c * Pinv (n - i) * km_pq (n - i) * p2 + c * p1
  have keyL := congrArg km_L key
  simp only [map_mul, map_pow, map_neg, map_one, c] at keyL
  rw [show km_L (X : K⟦X⟧) = sL from rfl] at keyL
  rw [map_mul]
  linear_combination (-1) ^ i * (sL ^ (i * (i + 1)))⁻¹ * keyL + ((-1 : K⸨X⸩) ^ i) ^ 2 * hs + hm

/-- The polynomial in `u` whose value at `u = z + 1/z` is
`Σ_i A_{n,i}(1 − c_i²)·Π_{j≠i}(1 − c_jz)(1 − c_j/z)`. -/
noncomputable def km_Pp (n : ℕ) : Polynomial K⟦X⟧ :=
  ∑ i ∈ range (n + 1), Polynomial.C (km_A n i * (1 - X ^ (2 * (2 * i + 1)))) *
    ∏ j ∈ (range (n + 1)).erase i,
      (Polynomial.C (1 + X ^ (2 * (2 * j + 1))) - Polynomial.C (X ^ (2 * j + 1)) * Polynomial.X)

lemma km_lin {F : Type*} [Field F] (c : F) (hc : c ≠ 0) :
    Polynomial.C (1 + c ^ 2) - Polynomial.C c * Polynomial.X =
      Polynomial.C (-c) * (Polynomial.X - Polynomial.C (c + c⁻¹)) := by
  have h : Polynomial.C c * Polynomial.C c⁻¹ = (1 : Polynomial F) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
  simp only [map_add, map_neg, map_one, map_pow]
  linear_combination -h

lemma km_c_ne (j : ℕ) : km_c (K := K) j ≠ 0 := km_sL_pow_ne _

lemma km_inj (n : ℕ) : Set.InjOn (km_u (K := K)) (range (n + 1) : Set ℕ) := by
  intro i hi k hk h
  by_contra hne
  have := km_scalar (K := K) n i (by simpa using hi)
  rw [prod_eq_zero (i := k) (mem_erase.2 ⟨Ne.symm hne, by simpa using hk⟩) (by rw [h, sub_self,
    mul_zero]), mul_zero] at this
  exact zero_ne_one this

lemma km_Pp_eq (n : ℕ) : km_Pp (K := K) n = 1 := by
  refine Polynomial.map_injective km_L HahnSeries.ofPowerSeries_injective ?_
  rw [Polynomial.map_one, ← Lagrange.sum_basis (km_inj (K := K) n) ⟨0, by simp⟩, km_Pp,
    Polynomial.map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hsc := km_scalar (K := K) n i (by rw [mem_range] at hi; omega)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  have e : ∀ j, Polynomial.map km_L (Polynomial.C (1 + X ^ (2 * (2 * j + 1))) -
      Polynomial.C (X ^ (2 * j + 1)) * Polynomial.X : Polynomial K⟦X⟧) =
      Polynomial.C (-km_c (K := K) j) * (Polynomial.X - Polynomial.C (km_u j)) := fun j ↦ by
    rw [km_u, ← km_lin _ (km_c_ne j)]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, map_add, map_one, km_L_X_pow, km_L_X_pow, km_c, ← pow_mul,
      mul_comm (2 * j + 1) 2]
  simp only [e, Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod, ← mul_assoc,
    ← Polynomial.C_mul]
  congr 2
  rw [prod_inv_distrib]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_assoc, ← prod_mul_distrib]
  exact hsc

/-! ## In `K[z, z⁻¹][[s]]` -/

/-- `1/(1 − c_iz) + 1/(1 − c_i/z) − 1 = Σ_N c_i^{|N|} z^N`, `c_i = sQⁱ`. -/
noncomputable def km_gg (i : ℕ) : ZR K :=
  bInv (1 - X ^ (2 * i + 1) * z 1) + bInv (1 - X ^ (2 * i + 1) * z (-1)) - 1

lemma km_isUnit_lin (m : ℕ) (hm : 1 ≤ m) (e : ℤ) : IsUnit (1 - X ^ m * z e : ZR K) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [show m ≠ 0 by omega]

lemma km_z_mul_inv : (z 1 * z (-1) : ZR K) = 1 := by rw [← z_add]; simp [z_zero]

lemma km_gg_mul (i : ℕ) : (1 - X ^ (2 * i + 1) * z 1) * (1 - X ^ (2 * i + 1) * z (-1)) *
    km_gg (K := K) i = 1 - X ^ (2 * (2 * i + 1)) := by
  have h1 := (km_isUnit_lin (K := K) (2 * i + 1) (by omega) 1).mul_bInv_cancel
  have h2 := (km_isUnit_lin (K := K) (2 * i + 1) (by omega) (-1)).mul_bInv_cancel
  have h3 := km_z_mul_inv (K := K)
  rw [km_gg]
  linear_combination (1 - X ^ (2 * i + 1) * z (-1)) * h1 + (1 - X ^ (2 * i + 1) * z 1) * h2 -
    X ^ (2 * (2 * i + 1)) * h3

lemma km_lin_ZR (j : ℕ) : ι (1 + (X : K⟦X⟧) ^ (2 * (2 * j + 1))) - ι (X ^ (2 * j + 1)) *
    (z 1 + z (-1)) = (1 - X ^ (2 * j + 1) * z 1) * (1 - X ^ (2 * j + 1) * z (-1) : ZR K) := by
  have h3 := km_z_mul_inv (K := K)
  simp only [map_add, map_one, map_pow, ι_X]
  linear_combination -(X : ZR K) ^ (2 * (2 * j + 1)) * h3

lemma km_poch_z (e : ℤ) (m : ℕ) :
    ((X * z e : ZR K); Q)_m = ∏ j ∈ range m, (1 - X ^ (2 * j + 1) * z e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [qPochhammer_succ', ih, prod_range_succ, Q]; ring

/-- `Σ_{i≤n} A_{n,i}·(1/(1 − c_iz) + 1/(1 − c_i/z) − 1) = 1/((sz; Q)_{n+1}(s/z; Q)_{n+1})`. -/
lemma km_partial (n : ℕ) :
    ∑ i ∈ range (n + 1), ι (km_A n i) * km_gg (K := K) i = km_D (n + 1) := by
  set D : ZR K :=
    ∏ j ∈ range (n + 1), ((1 - X ^ (2 * j + 1) * z 1) * (1 - X ^ (2 * j + 1) * z (-1)))
  have hD : km_D (K := K) (n + 1) * D = 1 := by
    simp only [D]
    rw [km_D, prod_mul_distrib, ← km_poch_z, ← km_poch_z]
    have u1 := (km_isUnit (K := K) (X * z 1) (by simp) (n + 1)).bInv_mul_cancel
    have u2 := (km_isUnit (K := K) (X * z (-1)) (by simp) (n + 1)).bInv_mul_cancel
    linear_combination (bInv ((X * z (-1) : ZR K); Q)_(n + 1) * ((X * z (-1) : ZR K); Q)_(n + 1))
      * u1 + u2
  have hev := congrArg (Polynomial.eval₂ ι (z 1 + z (-1))) (km_Pp_eq (K := K) n)
  rw [Polynomial.eval₂_one, km_Pp, Polynomial.eval₂_finsetSum] at hev
  have hS : D * ∑ i ∈ range (n + 1), ι (km_A n i) * km_gg (K := K) i = 1 := by
    rw [← hev, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finsetProd]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      km_lin_ZR]
    simp only [D]
    rw [← Finset.mul_prod_erase _ _ hi, map_mul]
    simp only [map_sub, map_one, map_pow, ι_X]
    linear_combination ι (km_A n i) * (∏ x ∈ (range (n + 1)).erase i,
      (1 - X ^ (2 * x + 1) * z 1) * (1 - X ^ (2 * x + 1) * z (-1) : ZR K)) * km_gg_mul (K := K) i
  calc ∑ i ∈ range (n + 1), ι (km_A n i) * km_gg (K := K) i
      = (D * ∑ i ∈ range (n + 1), ι (km_A n i) * km_gg (K := K) i) * km_D (n + 1) := by
        linear_combination -(∑ i ∈ range (n + 1), ι (km_A n i) * km_gg (K := K) i) * hD
    _ = km_D (n + 1) := by rw [hS, one_mul]

lemma km_CT_bInv (m : ℕ) (hm : 1 ≤ m) (e : ℤ) (he : e = 1 ∨ e = -1) (N : ℤ) :
    CT (bInv (1 - X ^ m * z e) * z (-N) : ZR K) =
      if 0 ≤ e * N then X ^ (m * (e * N).toNat) else 0 := by
  have h := hasSum_CT ((km_hasSum_geom (X ^ m * z e : ZR K) (by simp; omega)).mul_right (z (-N)))
  have hf : ∀ k : ℕ, CT ((X ^ m * z e : ZR K) ^ k * z (-N)) =
      if (k : ℤ) * e = N then X ^ (m * k) else 0 := fun k ↦ by
    rw [mul_pow, z_pow, ← pow_mul, show (X : ZR K) ^ (m * k) = ι (X ^ (m * k)) by
      rw [map_pow, ι_X], mul_assoc, ← z_add, CT_ι_mul_z]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [hf] at h
  refine h.unique ?_
  split_ifs with h0
  · convert hasSum_single (f := fun k : ℕ ↦ if (k : ℤ) * e = N then (X : K⟦X⟧) ^ (m * k) else 0)
      (e * N).toNat (fun k hk ↦ ite_eq_right_iff.2 fun hc ↦ absurd hc (by
        rcases he with rfl | rfl <;> omega)) using 1
    simp only [show ((e * N).toNat : ℤ) * e = N by rcases he with rfl | rfl <;> omega, ↓reduceIte]
  · convert hasSum_zero (α := K⟦X⟧) (β := ℕ) using 1
    funext k
    exact ite_eq_right_iff.2 fun hc ↦ absurd hc (by rcases he with rfl | rfl <;> omega)

lemma km_CT_gg (i : ℕ) (N : ℤ) :
    CT (km_gg (K := K) i * z (-N)) = X ^ ((2 * i + 1) * N.natAbs) := by
  rw [km_gg, sub_mul, add_mul, map_sub, map_add, km_CT_bInv _ (by omega) 1 (by simp),
    km_CT_bInv _ (by omega) (-1) (by simp), one_mul]
  have hz : CT (z (-N) : ZR K) = if -N = 0 then 1 else 0 := by
    simpa using CT_ι_mul_z (K := K) 1 (-N)
  rw [one_mul, hz]
  rcases le_or_gt 0 N with h | h
  · rcases eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · simp only [h, ↓reduceIte, show ¬ (0 ≤ -1 * N) by omega, show ¬ (-N = 0) by omega,
        add_zero, sub_zero]
      congr 2; omega
  · simp only [show ¬ (0 ≤ N) by omega, ↓reduceIte, show 0 ≤ -1 * N by omega,
      show ¬ (-N = 0) by omega, zero_add, sub_zero]
    congr 2; omega

/-- The double family `(−1)ⁱQ^{i(i+1)/2}·t_i(n)·c_i^{|N|}` over `(n, i)`. -/
noncomputable def km_fam (a : ℕ) (p : ℕ × ℕ) : K⟦X⟧ :=
  (-1) ^ p.2 * X ^ (p.2 * (p.2 + 1)) * km_t p.2 p.1 * X ^ ((2 * p.2 + 1) * a)

lemma km_summable_fam (a : ℕ) : Summable (km_fam (K := K) a) :=
  km_summable (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦ by
    obtain ⟨r, hr⟩ := km_t_dvd (K := K) p.2 p.1
    refine ⟨(-1) ^ p.2 * X ^ (p.2 * (p.2 + 1) + 2 * (p.1 + 1) - (p.1 + p.2)) * r *
      X ^ ((2 * p.2 + 1) * a), ?_⟩
    rw [km_fam, hr]
    have : p.2 * (p.2 + 1) + 2 * (p.1 + 1) = p.1 + p.2 + (p.2 * (p.2 + 1) + 2 * (p.1 + 1) -
      (p.1 + p.2)) := by have : p.2 ≤ p.2 * (p.2 + 1) := by nlinarith
                         omega
    have e : (X : K⟦X⟧) ^ (p.2 * (p.2 + 1)) * X ^ (2 * (p.1 + 1)) = X ^ (p.1 + p.2) *
        X ^ (p.2 * (p.2 + 1) + 2 * (p.1 + 1) - (p.1 + p.2)) := by
      rw [← pow_add, ← pow_add, ← this]
    linear_combination (-1) ^ p.2 * r * X ^ ((2 * p.2 + 1) * a) * e

lemma km_fiber_n (N : ℤ) (n : ℕ) : HasSum (fun i ↦ km_fam (K := K) N.natAbs (n, i))
    (CT (km_St n * z (-N))) := by
  have h0 : HasSum (fun i ↦ km_fam (K := K) N.natAbs (n, i))
      (∑ i ∈ range (n + 1), km_fam (K := K) N.natAbs (n, i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [mem_range] at hi
      simp only [km_fam, km_t_lt i n (by omega), mul_zero, zero_mul]
  convert h0 using 1
  rw [km_St, ← km_partial, mul_sum, sum_mul, sum_mul, map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [show ι (((X : K⟦X⟧) ^ 2; X ^ 2)_n) * (ι (km_A n i) * km_gg i) * X ^ (2 * (n + 1)) =
      ι (km_pq n * km_A n i * X ^ (2 * (n + 1))) * (km_gg (K := K) i) by
    simp only [map_mul, map_pow, ι_X]; ring, mul_assoc, CT_ι_mul, km_CT_gg, km_fam,
    km_t_eq i n (n - i) (by omega), km_A, show i + (n - i) = n by omega,
    show 2 * i + (n - i) + 1 = n + i + 1 by omega]
  ring

lemma km_fiber_i (a i : ℕ) : HasSum (fun n ↦ km_fam (K := K) a (n, i))
    (km_w' i * X ^ ((2 * i + 1) * a)) := by
  have := (((km_summable_t (K := K) i).hasSum).mul_left ((-1) ^ i * X ^ (i * (i + 1)))).mul_right
    (X ^ ((2 * i + 1) * a))
  exact this

/-- **Lemma P154 (iv)** (v158). For every integer `N` the coefficient of `zᴺ` in `S` is
`s^{|N|}·Σ_{i≥0} w_i·Q^{i|N|}`; that is, `S(z) = Σ_i w_i·(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z))`.

Scope: in `K[z, z⁻¹][[s]]`, `K` any field, `Q = s²`; `S` is `km_S` of v154 (Lemma P146),
`w_i` is `km_w'` (`(−1)ⁱQ^{i(i+1)/2}σ_i`, with its closed form in Lemma P154 (iii)). The
simple fraction is `km_gg i = 1/(1 − sQⁱz) + 1/(1 − sQⁱ/z) − 1`, which is
`(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z))` by `km_gg_mul`. The partial fractions of
`1/Π_{j≤n}(1 − c_jz)(1 − c_j/z)` are proved by Lagrange interpolation over `K((s))`.

[formalises: v158 Lemma P154 (iv)] -/
theorem lemmaP154_iv :
    (∀ N : ℤ, HasSum (fun i ↦ km_w' (K := K) i * X ^ (2 * i * N.natAbs))
        (∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs)) ∧
      CT (km_S * z (-N)) = X ^ N.natAbs * ∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs)) ∧
    HasSum (fun i ↦ ι (km_w' (K := K) i) * km_gg i) km_S := by
  have hw : ∀ i, (X : K⟦X⟧) ^ i ∣ km_w' i := fun i ↦
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _) _
  have hcoef : ∀ N : ℤ, HasSum (fun i ↦ km_w' (K := K) i * X ^ (2 * i * N.natAbs))
        (∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs)) ∧
      CT (km_S * z (-N)) = X ^ N.natAbs * ∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs) := by
    intro N
    set a := N.natAbs
    have hY : HasSum (fun i ↦ km_w' (K := K) i * X ^ (2 * i * a))
        (∑' i, km_w' (K := K) i * X ^ (2 * i * a)) :=
      (km_summable (n := fun i ↦ i) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
        fun i ↦ (hw i).mul_right _).hasSum
    refine ⟨hY, ?_⟩
    have hT := (km_summable_fam (K := K) a).hasSum
    have h1 := hT.prod_fiberwise (km_fiber_n N)
    have h2 := hasSum_CT ((km_hasSum_S (K := K)).mul_right (z (-N)))
    rw [h2.unique h1]
    have h3 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT).prod_fiberwise (km_fiber_i a)
    refine h3.unique ((hY.mul_left (X ^ a)).congr_fun fun i ↦ ?_)
    rw [show (2 * i + 1) * a = a + 2 * i * a by ring, pow_add]
    ring
  refine ⟨hcoef, ?_⟩
  have hs : Summable (fun i ↦ ι (km_w' (K := K) i) * km_gg i) :=
    km_summable (n := fun i ↦ i) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun i ↦ by
      obtain ⟨r, hr⟩ := hw i
      exact ⟨ι r * km_gg i, by rw [hr, map_mul, map_pow, ι_X]; ring⟩
  convert hs.hasSum using 1
  refine ext_CT fun d ↦ ?_
  have h := hasSum_CT (hs.hasSum.mul_right (z (-d)))
  rw [h.unique (((hcoef d).1.mul_left (X ^ d.natAbs)).congr_fun fun i ↦ ?_), (hcoef d).2]
  rw [mul_assoc, CT_ι_mul, km_CT_gg, show (2 * i + 1) * d.natAbs = d.natAbs + 2 * i * d.natAbs by
    ring, pow_add]
  ring

/-- **Lemma P154** (v158), all four parts: (i) `lemmaP154_i`, (ii) `lemmaP154_ii`,
(iii) `lemmaP154_iii`, (iv) `lemmaP154_iv`.

Scope: as in the four parts: `K` any field, `Q = s²`, (i)–(iii) in `K⟦s⟧` ((iii) multiplied by
the powers of `Q`), (iv) in `K[z, z⁻¹][[s]]`.

[formalises: v158 Lemma P154] -/
theorem lemmaP154 :
    (∀ i n : ℕ, i ≤ n →
      km_t (K := K) i n + X ^ (6 * i + 6) * km_t (i + 1) n = km_G i (n + 1) - km_G i n) ∧
    (∀ i : ℕ, km_σ (K := K) i + X ^ (6 * i + 6) * km_σ (i + 1) =
      X ^ (2 * (i + 1)) * (1 + X ^ (2 * (i + 1))) * bInv PQ) ∧
    km_σ (K := K) 0 = bInv PQ - 1 ∧
    (∀ i : ℕ, X ^ (3 * i * (i + 1)) * km_σ (K := K) i = (-1) ^ i * (km_P i * bInv PQ - 1) ∧
      X ^ (2 * (i * (i + 1))) * km_w' (K := K) i = km_P i * bInv PQ - 1) ∧
    (∀ N : ℤ, HasSum (fun i ↦ km_w' (K := K) i * X ^ (2 * i * N.natAbs))
        (∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs)) ∧
      CT (km_S * z (-N)) = X ^ N.natAbs * ∑' i, km_w' (K := K) i * X ^ (2 * i * N.natAbs)) ∧
    HasSum (fun i ↦ ι (km_w' (K := K) i) * km_gg i) km_S :=
  ⟨lemmaP154_i, fun i ↦ (lemmaP154_ii i).1, (lemmaP154_ii 0).2, lemmaP154_iii, lemmaP154_iv.1,
    lemmaP154_iv.2⟩

end MockTheta.KM
