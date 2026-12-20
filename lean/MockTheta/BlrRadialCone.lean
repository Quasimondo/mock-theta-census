module

public import MockTheta.Theorem103
public import MockTheta.Corollary57
public import MockTheta.BlrRadialBridge
import Mathlib.Tactic

/-!
# The single sums are the cone sums: paper Lemma 2.2, v197 Corollary 58 (a), (b)

In `K[[s]]`, `Q = s²`: `A′₀ = 𝔖₀ := Σ_n Q^{n+1}(Q)_n h_n` and `A′₋₁ = 𝔖₁ − 1`,
`𝔖₁ := Σ_n Q^{n+1}(Q)_n h_{n+1}`; with Theorem 103 (`MockTheta.ZS.theorem103`),
`P₁ = −½𝔖₀` and `P₃ = ½ − ½𝔖₁`. The proof uses the row sums
`R_k = Σ_M Q^{(k+1)M}(Q^{M+k+2})∞ = Σ_i Qⁱ(Q)_{k+i}[k+i; i]` of `MockTheta.ZS.P208_base`:
`A′₀ = Σ_k Q^{k+1}R_k`, `𝔖₀ = Σ_k Q^{k+1}R_k`, `𝔖₁ − 𝔖₀ = Σ_k Q^{2k+1}R_k`, and
`A′₋₁ = −(Q)∞ + Σ_k Q^{k+1}(R_k + Q^{k+2}R_{k+1})`.

Finally `𝔖_c` is the formal series `bld_Gf c ∈ ℤ⟦X⟧` of `BlrRadialBridge.lean` at `X = s²`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology
open MockTheta.BlrRoots MockTheta.ZS

variable {K : Type*} [Field K]

/-- `𝔖_c = Σ_n Q^{n+1}(Q)_n h_{n+c}(Q)` in `K[[s]]`, `Q = s²`. -/
noncomputable def bld_Sf (K : Type*) [Field K] (c : ℕ) : K⟦X⟧ :=
  ∑' n : ℕ, (X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c)

lemma bld_summable_Sf (c : ℕ) : Summable fun n : ℕ ↦
    (X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c) :=
  summable_of_dvd fun n ↦ (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).mul_right _

/-- The family `G(k, i) = Q^{(k+1)+ek+i}(Q)_{k+i}[k+i; i]`, `e ∈ {0, 1}`: by antidiagonals
`Σ_n Q^{n+1}(Q)_n Σ_k Q^{ek}[n; k]`, by rows `Σ_k Q^{(k+1)+ek} R_k`. -/
lemma bld_G_family (e : ℕ) (R : ℕ → K⟦X⟧)
    (hR : ∀ k, HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * i) *
      ((X ^ 2; X ^ 2)_(k + i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) i)) (R k)) :
    ∃ S : K⟦X⟧, HasSum (fun k ↦ (X : K⟦X⟧) ^ (2 * (k + 1) + 2 * e * k) * R k) S ∧
      HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n *
        ∑ k ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * e * k) * qChoose (X ^ 2 : K⟦X⟧) n k) S := by
  set G : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (2 * (p.1 + 1) + 2 * e * p.1 + 2 * p.2) *
    ((X ^ 2; X ^ 2)_(p.1 + p.2) * qChoose (X ^ 2 : K⟦X⟧) (p.1 + p.2) p.2) with hG
  have hs : Summable G := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have h1 := hs.hasSum.prod_fiberwise fun k ↦ by
    convert (hR k).mul_left (X ^ (2 * (k + 1) + 2 * e * k)) using 1
    funext i; simp only [hG]; rw [pow_add]; ring
  refine ⟨_, h1, ?_⟩
  convert hasSum_antidiag hs.hasSum using 2 with n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ G (a, b)), mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [hG]
  rw [show k + (n - k) = n by omega, qChoose_symm hk',
    show 2 * (k + 1) + 2 * e * k + 2 * (n - k) = 2 * (n + 1) + 2 * e * k by omega, pow_add]
  ring

lemma bld_h_eq (q : K⟦X⟧) (n : ℕ) :
    blc_h q n = ∑ k ∈ range (n + 1), q ^ (0 * k) * qChoose q n k := by
  rw [blc_h, blc_H]; exact sum_congr rfl fun k _ ↦ by simp

/-- `h_{n+1} = h_n + Σ_k Q^k [n; k]` (q-Pascal). -/
lemma bld_h_succ (q : K⟦X⟧) (n : ℕ) :
    blc_h q (n + 1) = blc_h q n + ∑ k ∈ range (n + 1), q ^ k * qChoose q n k := by
  rw [blc_h, blc_H, blc_h, blc_H, sum_range_succ' _ (n + 1)]
  simp only [one_pow, mul_one, qChoose_succ_succ, qChoose_zero, sum_add_distrib]
  rw [sum_range_succ' (fun k ↦ q ^ k * qChoose q n k), sum_range_succ
    (fun k ↦ q ^ (k + 1) * qChoose q n (k + 1)), qChoose_eq_zero_of_lt (lt_add_one n)]
  simp only [pow_zero, qChoose_zero, mul_zero, add_zero, one_mul]
  ring

/-- `A′₀ = Σ_k Q^{k+1} R_k`. -/
lemma bld_Ap0_rows (R : ℕ → K⟦X⟧)
    (hR : ∀ k, HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 1)))
      (R k)) :
    HasSum (fun k ↦ (X : K⟦X⟧) ^ (2 * (k + 1) + 2 * 0 * k) * R k) (Ap 0) := by
  have h := (hasSum_double (K := K)).mul_left PQ
  rw [← Ap] at h
  refine h.prod_fiberwise fun k ↦ ?_
  convert (hR k).mul_left (X ^ (2 * (k + 1))) using 1
  · funext M
    rw [show 2 * ((k + 1) * (M + 1)) = 2 * (k + 1) + 2 * (k + 1) * M by ring, pow_add,
      show k + M + 1 = M + k + 1 by ring]
    ring
  · ring_nf

/-- The double sum `Σ_{a,b≥1} Q^{ab}/(Q)_{a+b}` is `Σ_N (Ω′(N − 1)/(Q)_N) + 1`. -/
lemma bld_hasSum_double1 :
    HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2))
      ((∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -1)) + 1) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2)) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
  have h := hasSum_antidiag hs.hasSum
  have h0 := hasSum_Ap (K := K) (-1)
  rw [← hasSum_nat_add_iff' 2] at h0
  have e0 : (Pinv 0 : K⟦X⟧) * Ωp (((0 : ℕ) : ℤ) + -1) = -1 := by
    rw [show ((0 : ℕ) : ℤ) + -1 = Int.negSucc 0 by rfl]
    simp [Pinv, Ωp, qPochhammer_zero]
  have e1 : (Pinv 1 : K⟦X⟧) * Ωp (((1 : ℕ) : ℤ) + -1) = 0 := by
    rw [show ((1 : ℕ) : ℤ) + -1 = ((0 : ℕ) : ℤ) by norm_num]
    simp [Ωp]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, e0, e1, add_zero] at h0
  rw [sub_neg_eq_add] at h0
  suffices e : (fun n : ℕ ↦ Pinv (n + 2) * Ωp (((n + 2 : ℕ) : ℤ) + -1)) =
      (fun n ↦ ∑ p ∈ antidiagonal n,
        (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2)) by
    rw [e] at h0
    rw [h0.unique h]; exact hs.hasSum
  funext n
  rw [show ((n + 2 : ℕ) : ℤ) + -1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  change Pinv (n + 2) * ∑ a ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * ((a + 1) * (n + 1 - a))) = _
  rw [mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a ha ↦ ?_
  have := mem_range.mp ha
  rw [show a + (n - a) + 2 = n + 2 by omega, show n - a + 1 = n + 1 - a by omega, mul_comm]

/-- `A′₋₁ = −(Q)∞ + Σ_k Q^{k+1} R′_k`, `R′_k = Σ_M Q^{(k+1)M}(Q)∞/(Q)_{M+k+2}`. -/
lemma bld_Ap1_rows (R' : ℕ → K⟦X⟧)
    (hR : ∀ k, HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 2)))
      (R' k)) :
    HasSum (fun k ↦ (X : K⟦X⟧) ^ (2 * (k + 1)) * R' k) (Ap (-1) + PQ) := by
  have h := (bld_hasSum_double1 (K := K)).mul_left PQ
  rw [mul_add, mul_one, ← Ap] at h
  refine h.prod_fiberwise fun k ↦ ?_
  convert (hR k).mul_left (X ^ (2 * (k + 1))) using 1
  funext M
  rw [show 2 * ((k + 1) * (M + 1)) = 2 * (k + 1) + 2 * (k + 1) * M by ring, pow_add,
    show k + M + 2 = M + k + 2 by ring]
  ring

lemma bld_Sf_eq (c : ℕ) {S : K⟦X⟧} (e : ℕ)
    (h : HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n *
      ∑ k ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * e * k) * qChoose (X ^ 2 : K⟦X⟧) n k) S)
    (he : ∀ n, blc_h ((X : K⟦X⟧) ^ 2) (n + c) =
      ∑ k ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * e * k) * qChoose (X ^ 2 : K⟦X⟧) n k) :
    bld_Sf K c = S := by
  rw [bld_Sf]
  exact (h.congr_fun fun n ↦ by rw [he n]).tsum_eq

lemma bld_hasSum_R' (R : ℕ → K⟦X⟧)
    (hR1 : ∀ k, HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 1)))
      (R k)) (k : ℕ) :
    HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 2)))
      (R k + X ^ (2 * (k + 2)) * R (k + 1)) := by
  refine ((hR1 k).add ((hR1 (k + 1)).mul_left (X ^ (2 * (k + 2))))).congr_fun fun M ↦ ?_
  have hP := Pinv_succ (K := K) (M + k + 1)
  rw [show M + k + 1 + 1 = M + k + 2 by ring] at hP
  rw [show M + (k + 1) + 1 = M + k + 2 by ring]
  rw [← hP]
  have e1 : (X : K⟦X⟧) ^ (2 * (k + 2)) * X ^ (2 * (k + 1 + 1) * M) =
      X ^ (2 * (k + 1) * M) * X ^ (2 * (M + k + 1 + 1)) := by
    rw [← pow_add, ← pow_add]; ring_nf
  linear_combination (PQ * Pinv (M + k + 2)) * e1

lemma bld_R0 (R : ℕ → K⟦X⟧)
    (hR1 : ∀ k, HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 1)))
      (R k)) : (X : K⟦X⟧) ^ 2 * R 0 = 1 - PQ := by
  have h1 := (hR1 0).mul_left ((X : K⟦X⟧) ^ 2)
  have h2 := (hasSum_Pinv_pow (K := K))
  rw [← hasSum_nat_add_iff' 1] at h2
  have e0 : (Pinv 0 : K⟦X⟧) * X ^ (2 * 0) = 1 := by simp [Pinv, qPochhammer_zero]
  simp only [range_one, sum_singleton, e0] at h2
  have h3 := h2.mul_left PQ
  rw [mul_sub, PQ_mul_bInv, mul_one] at h3
  refine h1.unique (h3.congr_fun fun M ↦ ?_)
  have e1 : (X : K⟦X⟧) ^ 2 * X ^ (2 * (0 + 1) * M) = X ^ (2 * (M + 1)) := by
    rw [← pow_add]; ring_nf
  rw [show M + 0 + 1 = M + 1 by ring]
  linear_combination (PQ * Pinv (M + 1)) * e1

/-- **`A′₀ = 𝔖₀` and `A′₋₁ = 𝔖₁ − 1`.** -/
theorem bld_Ap_eq_Sf : (Ap 0 : K⟦X⟧) = bld_Sf K 0 ∧ (Ap (-1) : K⟦X⟧) = bld_Sf K 1 - 1 := by
  choose R hR1 hR2 using fun k ↦ P208_base (K := K) k
  obtain ⟨S0, hS0r, hS0n⟩ := bld_G_family 0 R hR2
  obtain ⟨T, hTr, hTn⟩ := bld_G_family 1 R hR2
  have hA0 := (bld_Ap0_rows R hR1).unique hS0r
  have hSf0 : bld_Sf K 0 = S0 := bld_Sf_eq 0 0 hS0n fun n ↦ by
    rw [add_zero, bld_h_eq]; simp
  have hSf1 : bld_Sf K 1 = S0 + T := by
    rw [bld_Sf]
    refine ((hS0n.add hTn).congr_fun fun n ↦ ?_).tsum_eq
    rw [bld_h_succ, bld_h_eq]
    simp only [zero_mul, pow_zero, mul_one, one_mul, ← pow_mul]
    ring
  have hA1 := bld_Ap1_rows _ (bld_hasSum_R' R hR1)
  have hR0 := bld_R0 R hR1
  have hTs := hTr
  rw [← hasSum_nat_add_iff' 1] at hTs
  simp only [range_one, sum_singleton] at hTs
  have hsplit : HasSum (fun k ↦ (X : K⟦X⟧) ^ (2 * (k + 1)) *
      (R k + X ^ (2 * (k + 2)) * R (k + 1))) (S0 + (T - X ^ (2 * (0 + 1) + 2 * 1 * 0) * R 0)) :=
    (hS0r.add hTs).congr_fun fun k ↦ by
      have e1 : (X : K⟦X⟧) ^ (2 * (k + 1 + 1) + 2 * 1 * (k + 1)) =
          X ^ (2 * (k + 1)) * X ^ (2 * (k + 2)) := by rw [← pow_add]; ring_nf
      rw [e1, show 2 * (k + 1) + 2 * 0 * k = 2 * (k + 1) by ring]
      ring
  have e := hA1.unique hsplit
  norm_num at e
  refine ⟨hA0.trans hSf0.symm, ?_⟩
  rw [hSf1]
  linear_combination e - hR0

/-- `𝔖_c` is `bld_Gf c` at `X = s²`: `Σ_k c_k s^{2k} = 𝔖_c`. -/
lemma bld_hasSum_Sf_Gf {c : ℕ} :
    HasSum (fun k : ℕ ↦ ((PowerSeries.coeff k (bld_Gf c) : ℤ) : K⟦X⟧) * X ^ (2 * k))
      (bld_Sf K c) := by
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ (((bld_p c p.1).coeff p.2 : ℤ) : K⟦X⟧) * X ^ (2 * p.2)
    with hF
  have hs : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    rcases lt_or_ge p.2 (p.1 + 1) with h | h
    · simp only [hF]; rw [bld_coeff_p_eq_zero c h]; simp
    · exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_left _ _)
  have hn : ∀ n, HasSum (fun k ↦ F (n, k))
      ((X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c)) := by
    intro n
    have ev : (bld_p c n).eval₂ (Int.castRingHom K⟦X⟧) (X ^ 2) =
        (X : K⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : K⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c) := by
      rw [← Polynomial.coe_eval₂RingHom, bld_p, map_mul, map_mul, map_pow, map_qPochhammer, blc_h,
        bld_map_blc_H]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_one, blc_h]
      rw [← pow_mul, mul_comm 2 (n + 1)]; ring
    rw [← ev, Polynomial.eval₂_eq_sum_range]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).congr_fun fun k ↦ ?_
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]; simp
    · simp only [hF, eq_intCast, ← pow_mul]
  have hk : ∀ k, HasSum (fun n ↦ F (n, k))
      (((PowerSeries.coeff k (bld_Gf c) : ℤ) : K⟦X⟧) * X ^ (2 * k)) := by
    intro k
    rw [bld_Gf, PowerSeries.coeff_mk, Int.cast_sum, sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [hF]; rw [bld_coeff_p_eq_zero c (by simp at hn; omega)]; simp
  have h1 := hs.hasSum.prod_fiberwise hn
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise fun k ↦ hk k
  rw [bld_Sf, h1.tsum_eq]
  exact h2

/-- The coefficients of `𝔖_c` in `s`: `c_k` at `s^{2k}`, `0` at odd powers. -/
noncomputable def bld_e (c : ℕ) (m : ℕ) : ℤ :=
  if Even m then PowerSeries.coeff (m / 2) (bld_Gf c) else 0

lemma bld_coeff_Sf (c m : ℕ) : PowerSeries.coeff m (bld_Sf K c) = (bld_e c m : K) := by
  have h := (bld_hasSum_Sf_Gf (K := K) (c := c))
  have h2 : HasSum (fun m : ℕ ↦ PowerSeries.C ((bld_e c m : ℤ) : K) * X ^ m) (bld_Sf K c) := by
    rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff fun m hm ↦ ?_]
    · refine h.congr_fun fun k ↦ ?_
      simp [bld_e]
    · have : ¬ Even m := fun ⟨r, hr⟩ ↦ hm ⟨r, by simp only; omega⟩
      simp [bld_e, this]
  rw [h2.unique (PowerSeries.DiscreteTopology.hasSum_C_mul_X_pow _), coeff_mk]

/-- **Corollary 58 (a)** (v197; the BLR paper's Lemma 2.2): `A′₀ = 𝔖₀` and `A′₋₁ = 𝔖₁ − 1`, where
`𝔖₀ = Σ_{n≥0} Q^{n+1}(Q)_n h_n(Q)` and `𝔖₁ = Σ_{n≥0} Q^{n+1}(Q)_n h_{n+1}(Q)`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `A′_j` is `Ap j` (v195, `Theorem213.lean`),
`h_n = blc_h`, `𝔖_c = bld_Sf K c`. Not v197's proof (Theorem 207 and the three-term relation at
`j = 0`) nor the paper's (generating functions), but the row sums of Lemma P208 (`P208_base`).
Not formalised: the consequence drawn in (a) that every `u_j` is `𝔞_j𝔖₀ + 𝔟_j𝔖₁ + 𝔠_j` (it
needs the three-term relation for `j ≥ 0`, of which only `j ≤ −1` is formalised).

[formalises: v197 Corollary 58 (a, the two identities)] -/
theorem corollary58_a : (Ap 0 : K⟦X⟧) = bld_Sf K 0 ∧ (Ap (-1) : K⟦X⟧) = bld_Sf K 1 - 1 :=
  bld_Ap_eq_Sf

/-- **Corollary 58 (b)** (v197): `P₁ = −½𝔖₀` and `P₃ = ½ − ½𝔖₁` for the cone sums `P₁`, `P₃`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` the
cone sums `Nminus 3 1`, `Nminus 1 1` of Theorem 103 (`MockTheta.ZS.theorem103`), stated as
`2P₁ = −𝔖₀`, `2P₃ = 1 − 𝔖₁`; given Theorem 103, as in v197. Nothing omitted.

[formalises: v197 Corollary 58 (b)] -/
theorem corollary58_b (h2 : (2 : K) ≠ 0) :
    2 * (Nminus 3 1 : K⟦X⟧) = -bld_Sf K 0 ∧ 2 * (Nminus 1 1 : K⟦X⟧) = 1 - bld_Sf K 1 := by
  obtain ⟨⟨D, hD, h1⟩, h3⟩ := theorem103 h2
  obtain ⟨e0, e1⟩ := bld_Ap_eq_Sf (K := K)
  refine ⟨?_, ?_⟩
  · rw [h1, hD.unique (hasSum_double (K := K)), ← e0, Ap]
  · rw [h3, e1]; ring

/-- The coefficients of the cone sums in `s`: `[s^m]P₁ = −e₀(m)/2`, `[s^m]P₃ = (δ_{m0} − e₁(m))/2`,
`e_c(2k) = [X^k] bld_Gf c`, `e_c(odd) = 0`. -/
lemma bld_coeff_Nminus (h2 : (2 : K) ≠ 0) (m : ℕ) :
    PowerSeries.coeff m (Nminus 3 1 : K⟦X⟧) = -(bld_e 0 m : K) / 2 ∧
      PowerSeries.coeff m (Nminus 1 1 : K⟦X⟧) =
        ((if m = 0 then 1 else 0) - (bld_e 1 m : K)) / 2 := by
  obtain ⟨c1, c3⟩ := corollary58_b h2
  have t1 := congrArg (PowerSeries.coeff m) c1
  have t3 := congrArg (PowerSeries.coeff m) c3
  rw [show (2 : K⟦X⟧) = PowerSeries.C (2 : K) from (map_ofNat _ 2).symm,
    PowerSeries.coeff_C_mul] at t1 t3
  rw [map_neg, bld_coeff_Sf] at t1
  rw [map_sub, bld_coeff_Sf, PowerSeries.coeff_one] at t3
  constructor
  · field_simp; linear_combination t1
  · field_simp; linear_combination t3

end MockTheta.BlrRadial
