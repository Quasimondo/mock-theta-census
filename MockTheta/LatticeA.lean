module

public import MockTheta.Theorem209
public import MockTheta.LemmaP207iii
import Mathlib.Tactic
public import Mathlib.RingTheory.PowerSeries.Expand
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean

/-!
# The lattice values `𝒜_j` of v196, and Theorem 211 of v200

`𝒜_j = Σ_{N≥0} (Q^{2N+2}; Q²)∞·Ω′(2N + j)`. The factors `(Q²; Q²)∞` and `1/(Q²; Q²)_N` are the
images of `(Q)∞` and `1/(Q)_N` under `s ↦ s²` (`ex2`, Mathlib's `PowerSeries.expand 2`), which is
continuous; so Euler's sum and the finite form of `Σ_i [1 − (Qⁱ)∞] = 𝔇` carry over from base `Q`
to base `Q²` without a second proof.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The substitution `s ↦ s²` -/

/-- `s ↦ s²` on `K[[s]]`, so `Q ↦ Q²`. -/
noncomputable abbrev ex2 : K⟦X⟧ →ₐ[K] K⟦X⟧ := PowerSeries.expand 2 two_ne_zero

lemma continuous_ex2 : Continuous (ex2 (K := K)) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 g) g).1
    tendsto_id
  refine (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).2 fun d ↦ ?_
  simp only [ex2, coeff_expand]
  split_ifs
  · exact (h (d / 2)).mono fun x hx ↦ by simpa using hx
  · exact Eventually.of_forall fun _ ↦ rfl

lemma hasSum_ex2 {ι : Type*} {f : ι → K⟦X⟧} {a : K⟦X⟧} (h : HasSum f a) :
    HasSum (fun i ↦ ex2 (f i)) (ex2 a) :=
  h.map (ex2 (K := K)) continuous_ex2

lemma ex2_X_pow (n : ℕ) : ex2 ((X : K⟦X⟧) ^ n) = X ^ (2 * n) := by
  rw [map_pow, ex2, expand_X, ← pow_mul]

/-- `(Q²; Q²)∞`. -/
noncomputable abbrev PQ2 : K⟦X⟧ := ex2 PQ

/-- `1/(Q²; Q²)_N`. -/
noncomputable abbrev P2 (N : ℕ) : K⟦X⟧ := ex2 (Pinv N)

lemma PQ2_eq : (PQ2 : K⟦X⟧) = ((X ^ 4 : K⟦X⟧); X ^ 4)_∞ := by
  rw [PQ2, PQ, map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ (by simp), ex2_X_pow]

lemma poch_mul_P2 (N : ℕ) : ((X ^ 4 : K⟦X⟧); X ^ 4)_N * P2 N = 1 := by
  have h := congrArg ex2 (poch_mul_Pinv (K := K) N)
  rwa [map_mul, map_one, map_qPochhammer, ex2_X_pow] at h

lemma P2_succ (l : ℕ) : P2 (l + 1) * (1 - X ^ (4 * (l + 1))) = (P2 l : K⟦X⟧) := by
  have h := congrArg ex2 (Pinv_succ (K := K) l)
  rw [map_mul, map_sub, map_one, ex2_X_pow] at h
  rw [show 4 * (l + 1) = 2 * (2 * (l + 1)) by ring]
  exact h

/-- Euler in base `Q²`: `Σ_N Q^{2N}/(Q²; Q²)_N = 1/(Q²; Q²)∞`. -/
lemma hasSum_P2_pow : HasSum (fun N : ℕ ↦ (P2 N * X ^ (4 * N) : K⟦X⟧)) (ex2 (bInv PQ)) := by
  convert hasSum_ex2 (hasSum_Pinv_pow (K := K)) using 2 with N
  rw [map_mul, ex2_X_pow, show 2 * (2 * N) = 4 * N by ring]

lemma PQ2_mul : (PQ2 : K⟦X⟧) * ex2 (bInv PQ) = 1 := by
  rw [PQ2, ← map_mul, PQ_mul_bInv, map_one]

/-- `(Q^{2j+2}; Q²)∞ = 1 + O(Q^{2j+2})`. -/
lemma X_pow_dvd_one_sub_PQ2_P2 (j : ℕ) : (X : K⟦X⟧) ^ (4 * (j + 1)) ∣ 1 - PQ2 * P2 j := by
  have h := map_dvd (ex2 (K := K)) (X_pow_dvd_one_sub_PQ_Pinv (K := K) j)
  rwa [ex2_X_pow, map_sub, map_one, map_mul, show 2 * (2 * (j + 1)) = 4 * (j + 1) by ring] at h

lemma ex2_frakD : ex2 (frakD : K⟦X⟧) = frakD2 := by
  have h : HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1)))) frakD :=
    (summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)).hasSum
  refine (hasSum_ex2 h).unique ?_
  convert hasSum_frakD2 (K := K) using 2 with p
  rw [ex2_X_pow]; ring_nf

/-- `Σ_{N<κ} (Q^{2N+2}; Q²)∞ = κ − 𝔇(Q²) + O(Q^{2κ})`. -/
lemma sum_PQ2_P2 (κ : ℕ) : ∃ c : K⟦X⟧,
    ∑ N ∈ range κ, PQ2 * P2 N = (κ : K⟦X⟧) - frakD2 + X ^ (4 * κ) * c := by
  obtain ⟨c, hc⟩ := sum_PQ_Pinv (K := K) κ
  refine ⟨ex2 c, ?_⟩
  have h := congrArg ex2 hc
  rw [map_sum, map_add, map_sub, map_natCast, ex2_frakD, map_mul, ex2_X_pow,
    show 2 * (2 * κ) = 4 * κ by ring] at h
  rw [← h]
  exact sum_congr rfl fun N _ ↦ (map_mul _ _ _).symm

/-! ## The lattice values -/

/-- The lattice values of v196: `𝒜_j = Σ_{N≥0} (Q^{2N+2}; Q²)∞·Ω′(2N + j)`, written with
`(Q^{2N+2}; Q²)∞ = (Q²; Q²)∞/(Q²; Q²)_N`; `V_j = ½Q^{−j}𝒜_j`. -/
noncomputable def Acal (j : ℤ) : K⟦X⟧ := PQ2 * ∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + j)

lemma summable_Acal (j : ℤ) :
    Summable (fun N : ℕ ↦ (P2 N * Ωp (2 * (N : ℤ) + j) : K⟦X⟧)) := by
  refine summable_of_dvd' (n := fun N : ℕ ↦ 2 * (2 * (N : ℤ) + j).toNat) ?_ fun N ↦
    Dvd.dvd.mul_left (X_pow_dvd_Ωp _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + j.natAbs)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

lemma hasSum_Acal (j : ℤ) : HasSum (fun N : ℕ ↦ (P2 N * Ωp (2 * (N : ℤ) + j) : K⟦X⟧))
    (∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + j)) := (summable_Acal j).hasSum

/-- **Lemma P209 (i)** (v196) at `j = −κ − 2`: `𝒜_{−κ−2} = (1 + Q^κ)·𝒜_{−κ} − 2` for every
`κ ≥ 0`. By `Ω′(K + 2) = Q^{K+2}(Ω′(K) + 2)` and summation by parts, as in v196.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝒜_j` as `Acal`; the relation
`𝒜_j = (1 + Q^{−j−2})𝒜_{j+2} − 2` for `j ≤ −2` (for `j ≥ −1` it has negative powers of `Q` and is
not stated).

[formalises: v196 Lemma P209 (i, j ≤ −2)] -/
theorem lemmaP209_i (κ : ℕ) :
    (Acal (-(κ : ℤ) - 2) : K⟦X⟧) = (1 + X ^ (2 * κ)) * Acal (-(κ : ℤ)) - 2 := by
  set Y : ℕ → K⟦X⟧ := fun N ↦ Ωp (2 * (N : ℤ) + (-(κ : ℤ) - 2)) with hY
  have hrec : ∀ N : ℕ, (X : K⟦X⟧) ^ (2 * κ) * (P2 N * Ωp (2 * (N : ℤ) + -(κ : ℤ))) =
      P2 N * Y N - (if N = 0 then 0 else P2 (N - 1) * Y N) + 2 * (P2 N * X ^ (4 * N)) := by
    intro N
    have h := Ωp_rec (K := K) (2 * N) κ
    push_cast at h
    rw [show 2 * (N : ℤ) + -(κ : ℤ) = 2 * (N : ℤ) - κ by ring, hY]
    simp only
    rw [show 2 * (N : ℤ) + (-(κ : ℤ) - 2) = 2 * (N : ℤ) - κ - 2 by ring,
      show 2 * (2 * N) = 4 * N by ring] at *
    rcases N with _ | N
    · simp only [ite_true, P2, Pinv, qPochhammer_zero, inv_one, map_one, one_mul] at h ⊢
      simp only [mul_zero, pow_zero, Nat.cast_zero] at h ⊢
      linear_combination h
    · have hP := P2_succ (K := K) N
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [mul_left_comm, h, ← hP]
      ring
  have hS2 : HasSum (fun N : ℕ ↦ if N = 0 then (0 : K⟦X⟧) else P2 (N - 1) * Y N)
      (∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + -(κ : ℤ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, range_one, sum_singleton,
      ite_true, sub_zero, hY]
    convert hasSum_Acal (K := K) (-(κ : ℤ)) using 2 with N
    congr 2; push_cast; ring
  have H2 := ((hasSum_Acal (K := K) (-(κ : ℤ) - 2)).sub hS2).add
    ((hasSum_P2_pow (K := K)).mul_left (2 : K⟦X⟧))
  have H1 := (hasSum_Acal (K := K) (-(κ : ℤ))).mul_left (X ^ (2 * κ))
  rw [← funext hrec] at H2
  have e := H1.unique H2
  have := congrArg (fun t ↦ (PQ2 : K⟦X⟧) * t) e
  rw [Acal, Acal]
  linear_combination -this - 2 * PQ2_mul (K := K)

/-- `Ω′(2r + e) = Q^{2r+e}γ_{2r+e}` has order at least `2r` in `Q`. -/
lemma X_pow_dvd_g (r e : ℕ) :
    (X : K⟦X⟧) ^ (4 * r) ∣ X ^ (2 * (2 * r + e)) * γ (2 * r + e) :=
  dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-- The sizes of the lattice values, for `κ = 2m + e`, `e ∈ {0, 1}`:
`𝒜_{−κ} = −κ + 2𝔇(Q²) + O(Q^{2m})`. As Lemma P204 of v195: split at `N = m + e`; the window
sums `Σ Ω′(2r + e)` of the two parts cancel. -/
lemma Acal_size (m e : ℕ) (he : e ≤ 1) : ∃ c : K⟦X⟧,
    -(Acal (-((2 * m + e : ℕ) : ℤ)) : K⟦X⟧) =
      ((2 * m + e : ℕ) : K⟦X⟧) - 2 * frakD2 + X ^ (4 * m) * c := by
  set f : ℕ → K⟦X⟧ := fun N ↦ P2 N * Ωp (2 * (N : ℤ) + -((2 * m + e : ℕ) : ℤ)) with hf
  set g : ℕ → K⟦X⟧ := fun r ↦ X ^ (2 * (2 * r + e)) * γ (2 * r + e) with hg
  have hs : Summable f := summable_Acal _
  have hsplit := hs.sum_add_tsum_nat_add (m + e)
  -- the part `N < m`, with `r = m − 1 − N`
  have hhead0 : ∑ N ∈ range m, f N = -∑ r ∈ range m, P2 (m - 1 - r) * (g r + 2) := by
    rw [← sum_range_reflect f m, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    simp only [hf, hg]
    rw [show 2 * ((m - 1 - r : ℕ) : ℤ) + -((2 * m + e : ℕ) : ℤ) =
        -((2 * r + e + 2 : ℕ) : ℤ) by push_cast; omega, Ωp_neg _ (by omega), V152.γ_rec]
    ring
  have hhead : ∑ N ∈ range (m + e), f N =
      -∑ r ∈ range m, P2 (m - 1 - r) * (g r + 2) - (e : K⟦X⟧) * P2 m := by
    interval_cases e
    · simp [hhead0]
    · rw [sum_range_succ, hhead0]
      simp only [hf]
      rw [show 2 * (m : ℤ) + -((2 * m + 1 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by push_cast; ring,
        Ωp_neg 1 le_rfl, V152.γ_one]
      push_cast; ring
  -- the part `N ≥ m + e`, with `M = N − m − e`
  have htail : ∀ M, f (M + (m + e)) = P2 (M + (m + e)) * g M := fun M ↦ by
    simp only [hf, hg]
    rw [show 2 * ((M + (m + e) : ℕ) : ℤ) + -((2 * m + e : ℕ) : ℤ) = ((2 * M + e : ℕ) : ℤ) by
      push_cast; ring, Ωp_nat]
  set G := ∑ r ∈ range m, g r with hG
  obtain ⟨c₁, hc₁⟩ := sum_PQ2_P2 (K := K) m
  have h₁ : PQ2 * ∑ r ∈ range m, (P2 (m - 1 - r) : K⟦X⟧) =
      (m : K⟦X⟧) - frakD2 + X ^ (4 * m) * c₁ := by
    rw [mul_sum, ← hc₁, ← sum_range_reflect]
    exact sum_congr rfl fun r hr ↦ by
      rw [mem_range] at hr; rw [show m - 1 - (m - 1 - r) = r by omega]
  obtain ⟨c₂, hc₂⟩ : (X : K⟦X⟧) ^ (4 * m) ∣
      PQ2 * ∑ r ∈ range m, P2 (m - 1 - r) * g r - G := by
    rw [mul_sum, hG, ← sum_sub_distrib]
    refine dvd_sum fun r hr ↦ ?_
    rw [mem_range] at hr
    obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ2_P2 (K := K) (m - 1 - r)
    obtain ⟨w, hw⟩ := X_pow_dvd_g (K := K) r e
    refine ⟨-(v * w), ?_⟩
    rw [show 4 * m = 4 * (m - 1 - r + 1) + 4 * r by omega, pow_add]
    simp only [hg]
    linear_combination (-(g r)) * hv - (X ^ (4 * (m - 1 - r + 1)) * v) * hw
  set T := ∑' M, f (M + (m + e)) with hT
  obtain ⟨c₃, hc₃⟩ : (X : K⟦X⟧) ^ (4 * m) ∣ PQ2 * T - G := by
    have h1 : HasSum (fun M ↦ PQ2 * f (M + (m + e))) (PQ2 * T) :=
      (((summable_nat_add_iff (m + e)).mpr hs).hasSum).mul_left PQ2
    have h2 : HasSum (fun M ↦ if M < m then g M else 0) G := by
      have h : HasSum (fun M ↦ if M < m then g M else 0)
          (∑ M ∈ range m, if M < m then g M else 0) :=
        hasSum_sum_of_ne_finset_zero fun M hM ↦ by rw [mem_range] at hM; simp [hM]
      have e : ∑ M ∈ range m, (if M < m then g M else 0) = G := by
        rw [hG]; exact sum_congr rfl fun M hM ↦ by rw [mem_range] at hM; simp [hM]
      rwa [e] at h
    refine X_pow_dvd_of_hasSum (h1.sub h2) fun M ↦ ?_
    simp only [htail]
    split_ifs with hM
    · obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ2_P2 (K := K) (M + (m + e))
      refine ⟨-(X ^ (4 * (M + (m + e) + 1) - 4 * m) * v * g M), ?_⟩
      have e : (X : K⟦X⟧) ^ (4 * (M + (m + e) + 1)) =
          X ^ (4 * m) * X ^ (4 * (M + (m + e) + 1) - 4 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [e] at hv
      linear_combination (-(g M)) * hv
    · obtain ⟨w, hw⟩ := X_pow_dvd_g (K := K) M e
      refine ⟨PQ2 * P2 (M + (m + e)) * X ^ (4 * M - 4 * m) * w, ?_⟩
      have e : (X : K⟦X⟧) ^ (4 * M) = X ^ (4 * m) * X ^ (4 * M - 4 * m) := by
        rw [← pow_add]; congr 1; omega
      simp only [hg]
      rw [hw, e]; ring
  obtain ⟨u, hu⟩ := X_pow_dvd_one_sub_PQ2_P2 (K := K) m
  have hA : (Acal (-((2 * m + e : ℕ) : ℤ)) : K⟦X⟧) = PQ2 * (∑ N ∈ range (m + e), f N + T) := by
    rw [Acal, hsplit]
  have hsum : PQ2 * ∑ r ∈ range m, (P2 (m - 1 - r) * (g r + 2) : K⟦X⟧) =
      PQ2 * ∑ r ∈ range m, P2 (m - 1 - r) * g r +
        2 * (PQ2 * ∑ r ∈ range m, (P2 (m - 1 - r) : K⟦X⟧)) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by ring
  refine ⟨-(e : K⟦X⟧) * X ^ 4 * u + 2 * c₁ + c₂ - c₃, ?_⟩
  rw [hA, hhead]
  have e4 : (X : K⟦X⟧) ^ (4 * (m + 1)) = X ^ 4 * X ^ (4 * m) := by ring
  rw [e4] at hu
  push_cast
  linear_combination hsum + 2 * h₁ + hc₂ - hc₃ - (e : K⟦X⟧) * hu

/-- **Lemma P209 (iii)** (v196), with the even case (Lemma P204 of v195 in base `Q²`, through
Lemma P209 (ii)) proved in the same way: `−𝒜_{−κ} = κ − 2𝔇(Q²) + O(Q^{κ−1})` for every `κ ≥ 1`
(for odd `κ` this is `𝒜_{−κ} = −κ + 2𝔇(Q²) + O(Q^{κ−1})`, that is (iii)).

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝒜_j` as `Acal`, `𝔇(Q²) = frakD2`; the error as an
explicit multiple of `Q^{κ−1}`. The proof is that of Lemma P204 of v195 for both parities at once
(split at `N = ⌈κ/2⌉`), not through (ii) and v195.

[formalises: v196 Lemma P209 (iii)] -/
theorem lemmaP209_iii (κ : ℕ) (hκ : 1 ≤ κ) : ∃ c : K⟦X⟧,
    -(Acal (-(κ : ℤ)) : K⟦X⟧) = (κ : K⟦X⟧) - 2 * frakD2 + X ^ (2 * (κ - 1)) * c := by
  obtain ⟨c, hc⟩ := Acal_size (K := K) (κ / 2) (κ % 2) (by omega)
  have hk : 2 * (κ / 2) + κ % 2 = κ := Nat.div_add_mod κ 2
  rw [hk] at hc
  refine ⟨X ^ (4 * (κ / 2) - 2 * (κ - 1)) * c, ?_⟩
  rw [hc, ← mul_assoc, ← pow_add]
  congr 3; omega

/-! ## Theorem 211 of v200 -/

/-- `Q^κ·d_κ` of v200: `ỹ_κ + Q^κ𝒜_{−κ}`. -/
noncomputable def dT (κ : ℕ) : K⟦X⟧ := ytG γt κ + X ^ (2 * κ) * Acal (-(κ : ℤ))

lemma dT_rec (κ : ℕ) : (dT (κ + 2) : K⟦X⟧) = X ^ 4 * (1 + X ^ (2 * κ)) * dT κ := by
  have h1 := theorem209 (K := K) κ
  have h2 := lemmaP209_i (K := K) κ
  rw [dT, dT, show -((κ + 2 : ℕ) : ℤ) = -(κ : ℤ) - 2 by push_cast; ring]
  linear_combination h1 + X ^ (2 * (κ + 2)) * h2

lemma dT_iter (κ m : ℕ) : (dT (κ + 2 * m) : K⟦X⟧) =
    X ^ (4 * m) * (∏ i ∈ range m, (1 + X ^ (2 * (κ + 2 * i)))) * dT κ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show κ + 2 * (m + 1) = κ + 2 * m + 2 by ring, dT_rec, ih, prod_range_succ]
    ring

/-- `d_κ = O(Q^{κ−1})` for `κ ≥ 1` (Theorem 210 and Lemma P209 (iii)). -/
lemma X_pow_dvd_dT (κ : ℕ) (hκ : 1 ≤ κ) : (X : K⟦X⟧) ^ (2 * κ + 2 * (κ - 1)) ∣ dT κ := by
  obtain ⟨c, hc⟩ := theorem210 (K := K) κ hκ
  obtain ⟨c', hc'⟩ := lemmaP209_iii (K := K) κ hκ
  refine ⟨X ^ (2 * κ - 2 * (κ - 1)) * c - c', ?_⟩
  have e : (X : K⟦X⟧) ^ (2 * κ) = X ^ (2 * (κ - 1)) * X ^ (2 * κ - 2 * (κ - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [dT, hc, pow_add]
  linear_combination (-(X : K⟦X⟧) ^ (2 * κ)) * hc' + X ^ (2 * κ) * c * e

lemma dT_start (h2 : (2 : K) ≠ 0) (κ : ℕ) : (dT κ : K⟦X⟧) = 0 := by
  ext d
  set m := d + 1 with hm
  set u : K⟦X⟧ := ∏ i ∈ range m, (1 + X ^ (2 * (κ + 2 * i))) with hu
  have hunit : IsUnit u := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, hu, map_prod]
    refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [map_add, map_one, map_pow, constantCoeff_X]
    rcases Nat.eq_zero_or_pos (2 * (κ + 2 * i)) with h | h
    · rw [h, pow_zero]; exact_mod_cast h2
    · rw [zero_pow h.ne', add_zero]; exact one_ne_zero
  have hdvd := X_pow_dvd_dT (K := K) (κ + 2 * m) (by omega)
  rw [dT_iter] at hdvd
  set b := 2 * (κ + 2 * m) + 2 * (κ + 2 * m - 1) - 4 * m with hb
  obtain ⟨c, hc⟩ := hdvd
  have hc' : (X : K⟦X⟧) ^ (4 * m) * (u * dT κ) = X ^ (4 * m) * (X ^ b * c) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add,
      show 4 * m + b = 2 * (κ + 2 * m) + 2 * (κ + 2 * m - 1) by omega, hu]
    exact hc
  have h3 : (X : K⟦X⟧) ^ b ∣ dT κ :=
    (hunit.dvd_mul_left).mp ⟨c, mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hc'⟩
  simpa using (PowerSeries.X_pow_dvd_iff.mp h3) d (by omega)

/-- **Theorem 211** (v200): `ỹ_κ = −Q^κ·𝒜_{−κ} = −2V_{−κ}` for every `κ ≥ 0`.

Scope: in `K[[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `ỹ_κ = s^κ·CT[Θ·E·H_κ·L̃(sz)]`
(`ytG γt κ`, the constant terms in `K[z, z⁻¹][[s]]`), `𝒜_j` as `Acal`. The proof of v200: both
sides satisfy the recurrence of step two (Theorem 209 of v199, Lemma P209 (i) of v196), and the
sizes (Theorem 210, Lemma P209 (iii)) force the two starting differences to vanish. The limit
argument is the congruence `d_{κ+2m} = Q^{2m}·(unit)·d_κ ≡ 0 mod Q^{2κ+4m−1}` for every `m`.
(`2 ≠ 0` is used for the factor `1 + Q⁰ = 2` at `κ = 0`.)

[formalises: v200 Theorem 211] -/
theorem theorem211 (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (ytG γt κ : K⟦X⟧) = -(X ^ (2 * κ) * Acal (-(κ : ℤ))) := by
  have := dT_start (K := K) h2 κ
  rw [dT] at this
  linear_combination this

end MockTheta.ZS
