module

public import MockTheta.LatticeA
public import MockTheta.LemmaP211
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean

/-!
# Lemma P208, Theorem 206 (a) at `x = 1`, (c) and Corollary 57 (a) of v196; Corollary 62 of v200

`𝒜₀ = −σ*(Q²)` and `𝒜₋₁ = −σ(−Q)`. Lemma P208 (i) is proved here not as in v196 (the
q-binomial theorem for `(Q^{k+1})_i` and a product of Gaussian binomials) but by expanding
`(Q)_{k+i} = (Q)∞·Σ_j Q^{(k+i+1)j}/(Q)_j` (Euler) and summing over `i` first:
`Σ_i [k+i; i]zⁱ = 1/(z)_{k+1}` (by q-Pascal and induction on `k`) at `z = Q^{j+1}`. The base `Q²`
of the lattice values is reached by `s ↦ s²` (`ex2`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Two expansions in base `Q` -/

lemma one_sub_X_pow_ne {m : ℕ} (hm : 0 < m) : (1 - X ^ m : K⟦X⟧) ≠ 0 := fun h ↦ by
  have := congrArg PowerSeries.constantCoeff h
  rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow hm.ne', map_zero] at this
  exact one_ne_zero (sub_zero (1 : K) ▸ this)

/-- Euler: `(Q)_n = (Q)∞·Σ_j Q^{(n+1)j}/(Q)_j`. -/
lemma hasSum_poch_expand (n : ℕ) : HasSum (fun j : ℕ ↦ PQ * (Pinv j * X ^ (2 * (n + 1) * j)))
    ((X ^ 2 : K⟦X⟧); X ^ 2)_n := by
  have ha : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ (2 * (n + 1))) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by omega)
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by omega)
  have h := hasSum_bInv_qPochhammerInf (R := K⟦X⟧) (X ^ (2 * (n + 1))) (X ^ 2) ha hq
  simp_rw [bInv_poch_X, ← pow_mul] at h
  have hs : (PQ : K⟦X⟧) = (X ^ 2; X ^ 2)_n * (X ^ (2 * (n + 1)); X ^ 2)_∞ := by
    rw [PQ, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n hq, ← pow_mul, ← pow_add]
    congr 3; ring
  have hu := (isUnit_qPochhammerInf (R := K⟦X⟧) (a := X ^ (2 * (n + 1))) (q := X ^ 2)
    ha hq).mul_bInv_cancel
  convert h.mul_left PQ using 1
  rw [hs, mul_assoc, hu, mul_one]

/-- `Σ_i [k+i; i]·zⁱ = 1/(z)_{k+1}` at `z = Q^{j+1}`: `(Q)_j/(Q)_{j+k+1}`. -/
lemma hasSum_qChoose_geom (k j : ℕ) : HasSum
    (fun i : ℕ ↦ qChoose (X ^ 2 : K⟦X⟧) (k + i) i * X ^ (2 * (j + 1) * i))
    (((X : K⟦X⟧) ^ 2; X ^ 2)_j * Pinv (j + k + 1)) := by
  induction k generalizing j with
  | zero =>
    have hg : (fun i : ℕ ↦ qChoose (X ^ 2 : K⟦X⟧) (0 + i) i * X ^ (2 * (j + 1) * i)) =
        fun i ↦ X ^ (2 * (j + 1) * i) := funext fun i ↦ by simp
    rw [hg]
    have hs : Summable (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * (j + 1) * i)) :=
      summable_of_dvd fun i ↦ pow_dvd_pow _ (by nlinarith)
    set S := ∑' i, (X : K⟦X⟧) ^ (2 * (j + 1) * i) with hS
    have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simp only [range_one, sum_singleton, mul_zero, pow_zero] at h1
    have h2 : HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * (j + 1) * (i + 1)))
        (X ^ (2 * (j + 1)) * S) := by
      convert hs.hasSum.mul_left (X ^ (2 * (j + 1))) using 1
      funext i; rw [← pow_add]; ring_nf
    have e := h1.unique h2
    have hP := Pinv_succ (K := K) j
    have hp := poch_mul_Pinv (K := K) j
    have hne := one_sub_X_pow_ne (K := K) (m := 2 * (j + 1)) (by omega)
    have hST : S = ((X : K⟦X⟧) ^ 2; X ^ 2)_j * Pinv (j + 0 + 1) := by
      refine mul_left_cancel₀ hne ?_
      rw [show j + 0 + 1 = j + 1 by ring, hS]
      linear_combination e - hp - ((X ^ 2; X ^ 2)_j) * hP
    rw [← hST]
    exact hs.hasSum
  | succ k ih =>
    have hs : Summable (fun i : ℕ ↦
        qChoose (X ^ 2 : K⟦X⟧) (k + 1 + i) i * X ^ (2 * (j + 1) * i)) :=
      summable_of_dvd fun i ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _
    set S := ∑' i, qChoose (X ^ 2 : K⟦X⟧) (k + 1 + i) i * X ^ (2 * (j + 1) * i) with hS
    have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simp only [range_one, sum_singleton, add_zero, qChoose_zero, one_mul, mul_zero,
      pow_zero] at h1
    have hT := (hasSum_nat_add_iff' 1).mpr (ih (j + 1))
    simp only [range_one, sum_singleton, add_zero, qChoose_zero, one_mul, mul_zero,
      pow_zero] at hT
    have h2 := (hs.hasSum.mul_left (X ^ (2 * (j + 1)))).add hT
    have e := h1.unique (by
      convert h2 using 1
      funext i
      rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by ring, qChoose_succ_succ,
        show k + 1 + i = k + (i + 1) by ring]
      rw [show 2 * (j + 1) * (i + 1) = 2 * (j + 1) + 2 * (j + 1) * i by ring,
        show 2 * (j + 1 + 1) * (i + 1) = 2 * (i + 1) + 2 * (j + 1) * (i + 1) by ring]
      simp only [pow_add, ← pow_mul]
      ring_nf)
    have hP : ((X : K⟦X⟧) ^ 2; X ^ 2)_(j + 1) = (X ^ 2; X ^ 2)_j * (1 - X ^ (2 * (j + 1))) := by
      rw [qPochhammer_succ', ← pow_succ', ← pow_mul]
    have hne := one_sub_X_pow_ne (K := K) (m := 2 * (j + 1)) (by omega)
    have hST : S = ((X : K⟦X⟧) ^ 2; X ^ 2)_j * Pinv (j + (k + 1) + 1) := by
      refine mul_left_cancel₀ hne ?_
      rw [show j + (k + 1) + 1 = j + 1 + k + 1 by ring, hS]
      linear_combination e + Pinv (j + 1 + k + 1) * hP
    rw [← hST]
    exact hs.hasSum

/-- (i′) in base `Q`: `Σ_M Q^{(k+1)M}(Q^{M+k+2})∞ = Σ_i Qⁱ(Q)_{k+i}[k+i; i]`. -/
lemma P208_base (k : ℕ) : ∃ R : K⟦X⟧,
    HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * M) * (PQ * Pinv (M + k + 1))) R ∧
    HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * i) *
      ((X ^ 2; X ^ 2)_(k + i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) i)) R := by
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (2 * p.1 + 2 * (k + p.1 + 1) * p.2) *
    (qChoose (X ^ 2 : K⟦X⟧) (k + p.1) p.1 * PQ * Pinv p.2) with hF
  have hs : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have hi : ∀ i, HasSum (fun j ↦ F (i, j)) ((X : K⟦X⟧) ^ (2 * i) *
      ((X ^ 2; X ^ 2)_(k + i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) i)) := fun i ↦ by
    convert (hasSum_poch_expand (K := K) (k + i)).mul_left
      (X ^ (2 * i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) i) using 1
    · funext j; simp only [hF]; rw [pow_add]; ring_nf
    · ring
  have hj : ∀ j, HasSum (fun i ↦ F (i, j))
      ((X : K⟦X⟧) ^ (2 * (k + 1) * j) * (PQ * Pinv (j + k + 1))) := fun j ↦ by
    convert (hasSum_qChoose_geom (K := K) k j).mul_left (PQ * Pinv j * X ^ (2 * (k + 1) * j))
      using 1
    · funext i; simp only [hF]
      rw [show 2 * i + 2 * (k + i + 1) * j = 2 * (k + 1) * j + 2 * (j + 1) * i by ring, pow_add]
      ring
    · linear_combination (-(X ^ (2 * (k + 1) * j) * PQ * Pinv (j + k + 1))) *
        poch_mul_Pinv (K := K) j
  have h1 := hs.hasSum.prod_fiberwise hi
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise fun j ↦ hj j
  refine ⟨_, ?_, h1⟩
  convert h2 using 2 with M

/-- **Lemma P208 (i)** (v196):
`Σ_{N>k} Q^{(k+1)N}(Q^{N+1})∞ = Q^{k(k+1)}Σ_{n≥k} Q^{n+1}(Q)_n[n; k]`, over `N = M + k + 1` and
`n = k + i`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `(Q^{N+1})∞ = (Q)∞/(Q)_N`; both sides as `HasSum` with
one value. Not v196's proof (q-binomial theorem for `(Q^{k+1})_i` and a product of Gaussian
binomials): Euler's expansion of `(Q)_{k+i}` and `Σ_i [k+i; i]zⁱ = 1/(z)_{k+1}` (`P208_base`).

[formalises: v196 Lemma P208 (i)] -/
theorem lemmaP208_i (k : ℕ) : ∃ S : K⟦X⟧,
    HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * (M + k + 1)) * (PQ * Pinv (M + k + 1))) S ∧
    HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k * (k + 1))) * (X ^ (2 * (k + i + 1)) *
      ((X ^ 2; X ^ 2)_(k + i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) k))) S := by
  obtain ⟨R, h1, h2⟩ := P208_base (K := K) k
  refine ⟨X ^ (2 * (k + 1) * (k + 1)) * R, ?_, ?_⟩
  · convert h1.mul_left (X ^ (2 * (k + 1) * (k + 1))) using 1
    funext M
    rw [show 2 * (k + 1) * (M + k + 1) = 2 * (k + 1) * (k + 1) + 2 * (k + 1) * M by ring, pow_add]
    ring
  · convert h2.mul_left (X ^ (2 * (k + 1) * (k + 1))) using 1
    funext i
    have hq := qChoose_symm (q := (X ^ 2 : K⟦X⟧)) (show i ≤ k + i by omega)
    rw [show k + i - i = k by omega] at hq
    rw [hq, show 2 * (k + 1) * (k + 1) = 2 * (k * (k + 1)) + 2 * (k + 1) by ring,
      show 2 * (k + i + 1) = 2 * (k + 1) + 2 * i by ring, pow_add, pow_add]
    ring

/-! ## Base `Q²` -/

lemma ex2_X_sq : ex2 ((X : K⟦X⟧) ^ 2) = X ^ 4 := by rw [ex2_X_pow]

/-- (i′) in base `Q²`. -/
lemma P208_base2 (k : ℕ) : ∃ R : K⟦X⟧,
    HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (4 * (k + 1) * M) * (PQ2 * P2 (M + k + 1))) R ∧
    HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (4 * i) *
      ((X ^ 4; X ^ 4)_(k + i) * qChoose (X ^ 4 : K⟦X⟧) (k + i) i)) R := by
  obtain ⟨R, h1, h2⟩ := P208_base (K := K) k
  refine ⟨ex2 R, ?_, ?_⟩
  · convert hasSum_ex2 h1 using 2 with M
    rw [map_mul, map_mul, ex2_X_pow]; ring_nf
  · convert hasSum_ex2 h2 using 2 with i
    rw [map_mul, map_mul, ex2_X_pow, map_qPochhammer, map_qChoose, ex2_X_sq]; ring_nf

/-- **Lemma P208 (ii)** (v196), in base `Q²` and with `d_k = c_{k+1}Q^{2k(k+1)}`:
`Σ_{N≥1} (Q^{2N+2}; Q²)∞·Σ_{k<N} d_k·Q^{2(k+1)(N−k)} =
Σ_{n≥0} Q^{2n+2}(Q²; Q²)_n·Σ_{k≤n} d_k[n; k]_{Q²}` for every sequence `d` (over `N = m + 1`).

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the statement of v196 in the variable `p = Q²`, with
`c_{k+1}p^{k(k+1)}` written as `d_k`, any sequence of power series (this covers the `c_m` of v196
whose products `c_mp^{mN}` and `c_{k+1}p^{k(k+1)}` are power series, the cases used there); both
sides as `HasSum` with one value. From (i) in base `Q` (`P208_base`) by `s ↦ s²` and the exchange
of v196 (sums over the antidiagonals of `ℕ × ℕ`).

[formalises: v196 Lemma P208 (ii, d_k power series)] -/
theorem lemmaP208_ii2 (d : ℕ → K⟦X⟧) : ∃ S : K⟦X⟧,
    HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
      ∑ k ∈ range (m + 1), d k * X ^ (4 * (k + 1) * (m + 1 - k))) S ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 4; X ^ 4)_n *
      ∑ k ∈ range (n + 1), d k * qChoose (X ^ 4 : K⟦X⟧) n k) S := by
  choose R hR1 hR2 using fun k ↦ P208_base2 (K := K) k
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (4 * (p.1 + 1) * (p.2 + 1)) *
    (d p.1 * (PQ2 * P2 (p.2 + p.1 + 1))) with hF
  set G : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (4 * (p.1 + 1) + 4 * p.2) *
    (d p.1 * ((X ^ 4; X ^ 4)_(p.1 + p.2) * qChoose (X ^ 4 : K⟦X⟧) (p.1 + p.2) p.2)) with hG
  have hsF : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have hsG : Summable G := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have hF1 := hsF.hasSum.prod_fiberwise fun k ↦ by
    convert (hR1 k).mul_left (d k * X ^ (4 * (k + 1))) using 1
    funext M; simp only [hF]
    rw [show 4 * (k + 1) * (M + 1) = 4 * (k + 1) + 4 * (k + 1) * M by ring, pow_add]; ring
  have hG1 := hsG.hasSum.prod_fiberwise fun k ↦ by
    convert (hR2 k).mul_left (d k * X ^ (4 * (k + 1))) using 1
    funext i; simp only [hG]; rw [pow_add]; ring
  have he : ∑' p, F p = ∑' p, G p := hF1.unique hG1
  refine ⟨∑' p, F p, ?_, ?_⟩
  · convert hasSum_antidiag hsF.hasSum using 2 with m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ F (a, b)), mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [hF]
    rw [show m - k + k + 1 = m + 1 by omega, show m - k + 1 = m + 1 - k by omega]
    ring
  · rw [he]
    convert hasSum_antidiag hsG.hasSum using 2 with n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ G (a, b)), mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [hG]
    rw [show k + (n - k) = n by omega, qChoose_symm (show k ≤ n from hk'),
      show 4 * (k + 1) + 4 * (n - k) = 4 * (n + 1) by omega]
    ring

/-! ## `𝒜₀ = −σ*(Q²)` -/

/-- `σ*(q) = −2·Σ_{n≥0} q^{n+1}(q²; q²)_n` (v101). -/
noncomputable def sigmaStar (q : K⟦X⟧) : K⟦X⟧ := -2 * ∑' n : ℕ, q ^ (n + 1) * (q ^ 2; q ^ 2)_n

/-- The window `Ω′(2N)` is symmetric: twice its first half. -/
lemma Ωp_even (N : ℕ) : (Ωp (2 * (N : ℤ)) : K⟦X⟧) =
    2 * ∑ k ∈ range N, X ^ (2 * ((k + 1) * (2 * N - k))) := by
  rw [show 2 * (N : ℤ) = ((N + N : ℕ) : ℤ) by push_cast; ring]
  change ∑ a ∈ range (N + N), (X : K⟦X⟧) ^ (2 * ((a + 1) * (N + N - a))) = _
  rw [sum_range_add, two_mul]
  congr 1
  · exact sum_congr rfl fun a _ ↦ by rw [show 2 * N = N + N by ring]
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun a ha ↦ ?_
    have := mem_range.1 ha
    rw [show N + (N - 1 - a) + 1 = N + N - a by omega,
      show N + N - (N + (N - 1 - a)) = a + 1 by omega, show 2 * N = N + N by ring]
    congr 1; ring

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 + 2 * k = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith [ih]

/-- `Σ_k Q^{k(k+1)}[n; k]_{Q²} = (−Q²; Q²)_n` (the finite q-binomial theorem). -/
lemma sum_qChoose_a (n : ℕ) : ∑ k ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * (k * (k + 1))) *
    qChoose (X ^ 4 : K⟦X⟧) n k = (-X ^ 4; X ^ 4)_n := by
  rw [qPochhammer_eq_sum_qChoose]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, ← pow_mul, ← pow_mul, mul_comm, mul_assoc, ← pow_add]
  congr 2
  have := two_mul_choose_two k
  nlinarith [this]

lemma poch_mul_neg (n : ℕ) : ((X : K⟦X⟧) ^ 4; X ^ 4)_n * (-X ^ 4; X ^ 4)_n = (X ^ 8; X ^ 8)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ← ih]
    ring

/-- The first half of `Ω′(2N)` as the left side of Lemma P208 (ii) with `d_k = Q^{k(k+1)}`. -/
lemma half_even (m : ℕ) : ∑ k ∈ range (m + 1), (X : K⟦X⟧) ^ (2 * (k * (k + 1))) *
    X ^ (4 * (k + 1) * (m + 1 - k)) =
      ∑ k ∈ range (m + 1), X ^ (2 * ((k + 1) * (2 * (m + 1) - k))) := by
  refine sum_congr rfl fun k hk ↦ ?_
  have := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  rw [← pow_add, show k + d + 1 - k = d + 1 by omega,
    show 2 * (k + d + 1) - k = k + 2 * d + 2 by omega]
  ring_nf

/-- **Theorem 206 (a)** (v196) at `x = 1`, for the variable `Q²`:
`Σ_{N≥1} (Q^{2N+2}; Q²)∞·Σ_{m=1}^{N} Q^{m(2N+1−m)} = Σ_{n≥0} Q^{2n+2}(Q⁴; Q⁴)_n`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the identity of v196 in the variable `p = Q²` (so
`p^{m(2N+1−m)/2} = Q^{m(2N+1−m)}`), with `x = 1` only; both sides as `HasSum` with one value. By
Lemma P208 (ii) and the finite q-binomial theorem, as in v196.

[formalises: v196 Theorem 206 (a, x = 1)] -/
theorem theorem206_a : ∃ S : K⟦X⟧,
    HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
      ∑ k ∈ range (m + 1), (X : K⟦X⟧) ^ (2 * ((k + 1) * (2 * (m + 1) - k)))) S ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 8; X ^ 8)_n) S := by
  obtain ⟨S, h1, h2⟩ := lemmaP208_ii2 (K := K) fun k ↦ X ^ (2 * (k * (k + 1)))
  refine ⟨S, ?_, ?_⟩
  · convert h1 using 2 with m; rw [half_even]
  · convert h2 using 2 with n; rw [sum_qChoose_a, mul_assoc, poch_mul_neg]

/-- **Corollary 57 (a)** (v196), first value: `𝒜₀ = −σ*(Q²)`. -/
theorem Acal_zero : (Acal 0 : K⟦X⟧) = -sigmaStar (X ^ 4) := by
  obtain ⟨S, h1, h2⟩ := theorem206_a (K := K)
  have hA := (hasSum_nat_add_iff' 1).mpr (hasSum_Acal (K := K) 0)
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, add_zero] at hA
  have h0 : (Ωp 0 : K⟦X⟧) = 0 := by simp [Ωp]
  rw [h0, mul_zero, sub_zero] at hA
  have e := (hA.mul_left (PQ2 : K⟦X⟧)).unique (by
    convert h1.mul_left 2 using 2 with m
    rw [Ωp_even]
    ring)
  have hσ : sigmaStar ((X : K⟦X⟧) ^ 4) = -2 * S := by
    rw [sigmaStar, ← h2.tsum_eq]
    congr 2; funext n; rw [← pow_mul, ← pow_mul]
  rw [Acal]
  simp only [add_zero]
  rw [e, hσ]; ring

/-! ## `𝒜₋₁ = −σ(−Q)` -/

/-- `σ(q) = 1 + Σ_{n≥0} (−1)ⁿq^{n+1}(q; q)_n` (v196). -/
noncomputable def sigmaQ (q : K⟦X⟧) : K⟦X⟧ := 1 + ∑' n : ℕ, (-1) ^ n * q ^ (n + 1) * (q; q)_n

/-- `Ω′(2m + 1) = 2·Σ_{a≤m} Q^{(a+1)(2m+1−a)} − Q^{(m+1)²}`: the window is symmetric about its
middle term `a = m`. -/
lemma Ωp_odd (m : ℕ) : (Ωp (2 * ((m + 1 : ℕ) : ℤ) + -1) : K⟦X⟧) =
    2 * ∑ k ∈ range (m + 1), X ^ (2 * ((k + 1) * (2 * m + 1 - k))) -
      X ^ (2 * ((m + 1) * (m + 1))) := by
  rw [show 2 * ((m + 1 : ℕ) : ℤ) + -1 = (((m + 1) + m : ℕ) : ℤ) by push_cast; ring]
  change ∑ a ∈ range ((m + 1) + m), (X : K⟦X⟧) ^ (2 * ((a + 1) * ((m + 1) + m - a))) = _
  rw [sum_range_add, two_mul, sum_range_succ (n := m)]
  have h2 : ∑ a ∈ range m, (X : K⟦X⟧) ^ (2 * ((m + 1 + a + 1) * (m + 1 + m - (m + 1 + a)))) =
      ∑ a ∈ range m, X ^ (2 * ((a + 1) * (2 * m + 1 - a))) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun a ha ↦ ?_
    have := mem_range.1 ha
    rw [show m + 1 + (m - 1 - a) + 1 = 2 * m + 1 - a by omega,
      show m + 1 + m - (m + 1 + (m - 1 - a)) = a + 1 by omega]
    congr 1; ring
  have h1 : ∑ a ∈ range m, (X : K⟦X⟧) ^ (2 * ((a + 1) * (m + 1 + m - a))) =
      ∑ a ∈ range m, X ^ (2 * ((a + 1) * (2 * m + 1 - a))) :=
    sum_congr rfl fun a _ ↦ by rw [show m + 1 + m = 2 * m + 1 by ring]
  have hm : 2 * m + 1 - m = m + 1 := by omega
  have hm' : m + 1 + m - m = m + 1 := by omega
  rw [h1, h2, sum_range_succ _ m]
  simp only [hm, hm']
  ring

lemma half_odd (m : ℕ) : ∑ k ∈ range (m + 1), (X : K⟦X⟧) ^ (2 * (k * k)) *
    X ^ (4 * (k + 1) * (m + 1 - k)) =
      X ^ 2 * ∑ k ∈ range (m + 1), X ^ (2 * ((k + 1) * (2 * m + 1 - k))) := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  rw [← pow_add, ← pow_add, show k + d + 1 - k = d + 1 by omega,
    show 2 * (k + d) + 1 - k = k + 2 * d + 1 by omega]
  congr 1; ring

/-- `Σ_k Q^{k²}[n; k]_{Q²} = (−Q; Q²)_n`. -/
lemma sum_qChoose_c (n : ℕ) : ∑ k ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * (k * k)) *
    qChoose (X ^ 4 : K⟦X⟧) n k = (-X ^ 2; X ^ 4)_n := by
  rw [qPochhammer_eq_sum_qChoose]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, ← pow_mul, ← pow_mul, mul_comm, mul_assoc, ← pow_add]
  congr 2
  have := two_mul_choose_two k
  nlinarith [this]

lemma bInv_P2 (N : ℕ) : bInv ((X : K⟦X⟧) ^ 4; X ^ 4)_N = P2 N :=
  bInv_eq_of_mul_eq_one (poch_mul_P2 N)

/-- Euler: `(−Q; Q²)∞ = Σ_N Q^{N²}/(Q²; Q²)_N`. -/
lemma hasSum_negQ : HasSum (fun N : ℕ ↦ (P2 N * X ^ (2 * (N * N)) : K⟦X⟧))
    ((-X ^ 2 : K⟦X⟧); X ^ 4)_∞ := by
  have h := hasSum_qPochhammerInf (R := K⟦X⟧) (q := X ^ 4) (-X ^ 2)
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by norm_num))
  convert h using 2 with N
  rw [qPochhammerInfInner, bInv_P2, neg_neg, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  have := two_mul_choose_two N
  nlinarith [this]

lemma negX_pow_even (m : ℕ) : ((-X ^ 2 : K⟦X⟧)) ^ (2 * m) = X ^ (4 * m) := by
  rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul]; ring_nf

/-- `(−Q; −Q)_{2m} = (Q²; Q²)_m(−Q; Q²)_m`. -/
lemma poch_negQ (m : ℕ) : ((-X ^ 2 : K⟦X⟧); -X ^ 2)_(2 * m) =
    (X ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ', pow_succ (-X ^ 2 : K⟦X⟧) (2 * m), negX_pow_even,
      ← pow_mul]
    ring

/-- The even terms of `σ(−Q) − 1`: `−Q^{2m+1}π_m`. -/
lemma sig_even (m : ℕ) : ((-1) ^ (2 * m) * (-X ^ 2) ^ (2 * m + 1) *
    (-X ^ 2; -X ^ 2)_(2 * m) : K⟦X⟧) =
      -(X ^ (4 * m + 2) * ((X ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m)) := by
  rw [poch_negQ, pow_mul (-1 : K⟦X⟧), neg_one_sq, one_pow, pow_succ, negX_pow_even]
  ring

/-- The odd terms of `σ(−Q) − 1`: `−Q^{2m+2}(1 + Q^{2m+1})π_m`. -/
lemma sig_odd (m : ℕ) : ((-1) ^ (2 * m + 1) * (-X ^ 2) ^ (2 * m + 1 + 1) *
    (-X ^ 2; -X ^ 2)_(2 * m + 1) : K⟦X⟧) =
      -(X ^ (4 * m + 4) * (1 + X ^ (4 * m + 2)) * ((X ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m)) := by
  rw [qPochhammer_succ', poch_negQ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, negX_pow_even,
    pow_succ (-1 : K⟦X⟧), pow_mul (-1 : K⟦X⟧), neg_one_sq, one_pow, negX_pow_even]
  ring

lemma tendsto_poch_negQ : Tendsto (fun m : ℕ ↦ ((X : K⟦X⟧) ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m)
    atTop (𝓝 (PQ2 * ((-X ^ 2 : K⟦X⟧); X ^ 4)_∞)) := by
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 4) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by norm_num)
  rw [PQ2_eq]
  exact (tendsto_qPochhammer_qPochhammerInf hq).mul (tendsto_qPochhammer_qPochhammerInf hq)

/-- The telescoping sum `Σ_m (π_m − π_{m+1}) = 1 − (Q²; Q²)∞(−Q; Q²)∞`, `π_m = (−Q; −Q)_{2m}`. -/
lemma hasSum_tele : HasSum (fun m : ℕ ↦ ((X : K⟦X⟧) ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m -
    (X ^ 4; X ^ 4)_(m + 1) * (-X ^ 2; X ^ 4)_(m + 1))
    (1 - PQ2 * ((-X ^ 2 : K⟦X⟧); X ^ 4)_∞) := by
  set π : ℕ → K⟦X⟧ := fun m ↦ (X ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m with hπ
  have hd : ∀ m, π m - π (m + 1) =
      π m * (X ^ (4 * m) * (X ^ 4 + X ^ 4 * X ^ (4 * m) * X ^ 2 - X ^ 2)) := fun m ↦ by
    simp only [hπ, qPochhammer_succ']
    rw [show ((X : K⟦X⟧) ^ 4) ^ m = X ^ (4 * m) by rw [← pow_mul]]
    ring
  have hs : Summable fun m ↦ π m - π (m + 1) :=
    summable_of_dvd fun m ↦ by
      rw [hd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have h1 := hs.hasSum.tendsto_sum_nat
  simp_rw [sum_range_sub'] at h1
  have h0 : π 0 = 1 := by simp [hπ]
  rw [h0] at h1
  have h2 := (tendsto_const_nhds (x := (1 : K⟦X⟧))).sub (tendsto_poch_negQ (K := K))
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

/-- **Theorem 206 (c)** (v196), second form: `𝒜₋₁ = −σ(−Q)`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝒜_j` as `Acal`, `σ` as `sigmaQ` (its series
`1 + Σ (−1)ⁿqⁿ⁺¹(q; q)_n` at `q = −Q`). v196's proof: Lemma P208 (ii) in base `Q²` with
`d_k = Q^{k²}` (here `c_a = Q^{−a²}` times `Q`), the finite q-binomial theorem, Euler's series for
`(−Q; Q²)∞`, and the telescoping `Σ q^{n+1}(q)_n = 1 − (q)∞` split into even and odd `n`. The
first form (with `w_N`) is not stated.

[formalises: v196 Theorem 206 (c, second form)] -/
theorem Acal_neg_one : (Acal (-1) : K⟦X⟧) = -sigmaQ (-X ^ 2) := by
  obtain ⟨S, h1, h2⟩ := lemmaP208_ii2 (K := K) fun k ↦ X ^ (2 * (k * k))
  set E : K⟦X⟧ := ((-X ^ 2 : K⟦X⟧); X ^ 4)_∞ with hE
  -- the lattice side
  have hA := (hasSum_nat_add_iff' 1).mpr (hasSum_Acal (K := K) (-1))
  have hm1 : (Ωp (2 * ((0 : ℕ) : ℤ) + -1) : K⟦X⟧) = -1 := by
    rw [show 2 * ((0 : ℕ) : ℤ) + -1 = -((1 : ℕ) : ℤ) by norm_num, Ωp_neg 1 le_rfl, V152.γ_one]
  have hP0 : (P2 0 : K⟦X⟧) = 1 := by simp [P2, Pinv]
  simp only [range_one, sum_singleton] at hA
  rw [hm1, hP0] at hA
  have hEu := (hasSum_nat_add_iff' 1).mpr (hasSum_negQ (K := K))
  simp only [range_one, sum_singleton, hP0, mul_zero, pow_zero, mul_one] at hEu
  have hL := ((hA.mul_left (X ^ 2 * PQ2)).add (hEu.mul_left (X ^ 2 * PQ2)))
  have eL := hL.unique (by
    convert h1.mul_left 2 using 2 with m
    rw [Ωp_odd, half_odd]
    ring)
  -- the σ side
  set π : ℕ → K⟦X⟧ := fun m ↦ (X ^ 4; X ^ 4)_m * (-X ^ 2; X ^ 4)_m with hπ
  set f : ℕ → K⟦X⟧ := fun n ↦ (-1) ^ n * (-X ^ 2) ^ (n + 1) * (-X ^ 2; -X ^ 2)_n with hf
  have hfe : ∀ m, f (2 * m) = -(X ^ (4 * m + 2) * π m) := fun m ↦ sig_even m
  have hfo : ∀ m, f (2 * m + 1) = -(X ^ (4 * m + 4) * (1 + X ^ (4 * m + 2)) * π m) :=
    fun m ↦ sig_odd m
  have hse : Summable fun m ↦ f (2 * m) := by
    simp_rw [hfe]
    exact summable_of_dvd fun m ↦ (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).neg_right
  have hso : Summable fun m ↦ f (2 * m + 1) := by
    simp_rw [hfo]
    exact summable_of_dvd fun m ↦
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _).neg_right
  have hT : (sigmaQ (-X ^ 2) : K⟦X⟧) = 1 + (∑' m, f (2 * m) + ∑' m, f (2 * m + 1)) := by
    rw [sigmaQ, ← (hse.hasSum.even_add_odd hso.hasSum).tsum_eq]
  have hσ := (hse.hasSum.add hso.hasSum).mul_left (X ^ 2)
  have eσ := hσ.unique (by
    have h3 := ((h2.mul_left 2).add ((hasSum_tele (K := K)).mul_left (X ^ 2))).neg
    convert h3 using 2 with m
    rw [hfe, hfo, sum_qChoose_c, qPochhammer_succ', qPochhammer_succ']
    simp only [hπ]
    rw [show ((X : K⟦X⟧) ^ 4) ^ m = X ^ (4 * m) by rw [← pow_mul]]
    ring)
  have hA1 : (Acal (-1) : K⟦X⟧) = PQ2 * ∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + -1) := rfl
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
  rw [hA1, hT]
  linear_combination eL + eσ

/-! ## Corollary 57 (a): all lattice values with `j ≤ 0` -/

/-- `𝒜_{−2κ−2} = −2(−Q²; Q²)_κ·σ*(Q²) − 2·Σ_{i=1}^{κ+1} (−Q^{2i}; Q²)_{κ+1−i}`. -/
lemma Acal_even (κ : ℕ) : (Acal (-((2 * (κ + 1) : ℕ) : ℤ)) : K⟦X⟧) =
    -(2 * (-X ^ 4; X ^ 4)_κ * sigmaStar (X ^ 4)) -
      2 * ∑ i ∈ range (κ + 1), (-X ^ (4 * (i + 1)); X ^ 4)_(κ - i) := by
  induction κ with
  | zero =>
    have h := lemmaP209_i (K := K) 0
    rw [show -((0 : ℕ) : ℤ) - 2 = -((2 * (0 + 1) : ℕ) : ℤ) by norm_num,
      show -((0 : ℕ) : ℤ) = 0 by simp, Acal_zero] at h
    rw [h]
    simp only [mul_zero, pow_zero, qPochhammer_zero, Nat.zero_sub]
    ring
  | succ κ ih =>
    have h := lemmaP209_i (K := K) (2 * (κ + 1))
    rw [show -((2 * (κ + 1) : ℕ) : ℤ) - 2 = -((2 * (κ + 1 + 1) : ℕ) : ℤ) by push_cast; ring,
      ih] at h
    rw [h, sum_range_succ (fun i ↦ ((-X ^ (4 * (i + 1)) : K⟦X⟧); X ^ 4)_(κ + 1 - i)) (κ + 1),
      show κ + 1 - (κ + 1) = 0 by omega, qPochhammer_zero, qPochhammer_succ' (n := κ)]
    have hs : ∀ i ∈ range (κ + 1), (1 + X ^ (2 * (2 * (κ + 1)))) *
        ((-X ^ (4 * (i + 1)) : K⟦X⟧); X ^ 4)_(κ - i) = (-X ^ (4 * (i + 1)); X ^ 4)_(κ + 1 - i) := by
      intro i hi
      have := mem_range.1 hi
      rw [show κ + 1 - i = κ - i + 1 by omega, qPochhammer_succ', ← pow_mul, neg_mul, ← pow_add]
      rw [show 4 * (i + 1) + 4 * (κ - i) = 2 * (2 * (κ + 1)) by omega]
      ring
    rw [← sum_congr rfl hs, ← mul_sum, ← pow_mul]
    rw [show 2 * (2 * (κ + 1)) = 4 + 4 * κ by ring, pow_add]
    ring

/-- `𝒜_{−2κ−1} = −(−Q; Q²)_κ·σ(−Q) − 2·Σ_{i=1}^{κ} (−Q^{2i+1}; Q²)_{κ−i}`. -/
lemma Acal_odd (κ : ℕ) : (Acal (-((2 * κ + 1 : ℕ) : ℤ)) : K⟦X⟧) =
    -((-X ^ 2; X ^ 4)_κ * sigmaQ (-X ^ 2)) -
      2 * ∑ i ∈ range κ, (-X ^ (4 * (i + 1) + 2); X ^ 4)_(κ - 1 - i) := by
  induction κ with
  | zero => simp [Acal_neg_one]
  | succ κ ih =>
    have h := lemmaP209_i (K := K) (2 * κ + 1)
    rw [show -((2 * κ + 1 : ℕ) : ℤ) - 2 = -((2 * (κ + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
      ih] at h
    rw [h, sum_range_succ (fun i ↦ ((-X ^ (4 * (i + 1) + 2) : K⟦X⟧); X ^ 4)_(κ + 1 - 1 - i)) κ,
      show κ + 1 - 1 - κ = 0 by omega, qPochhammer_zero, qPochhammer_succ' (n := κ)]
    have hs : ∀ i ∈ range κ, (1 + X ^ (2 * (2 * κ + 1))) *
        ((-X ^ (4 * (i + 1) + 2) : K⟦X⟧); X ^ 4)_(κ - 1 - i) =
          (-X ^ (4 * (i + 1) + 2); X ^ 4)_(κ + 1 - 1 - i) := by
      intro i hi
      have := mem_range.1 hi
      rw [show κ + 1 - 1 - i = κ - 1 - i + 1 by omega, qPochhammer_succ', ← pow_mul, neg_mul,
        ← pow_add]
      rw [show 4 * (i + 1) + 2 + 4 * (κ - 1 - i) = 2 * (2 * κ + 1) by omega]
      ring
    rw [← sum_congr rfl hs, ← mul_sum, ← pow_mul]
    rw [show 2 * (2 * κ + 1) = 2 + 4 * κ by ring, pow_add]
    ring

/-- **Corollary 57 (a)** (v196): all lattice values with `j ≤ 0`. `𝒜₀ = −σ*(Q²)`,
`𝒜₋₁ = −σ(−Q)`, and for `κ ≥ 1` (here `κ + 1`, and `κ` for the odd ones)
`𝒜_{−2κ} = −2(−Q²; Q²)_{κ−1}σ*(Q²) − 2Σ_{i=1}^{κ} (−Q^{2i}; Q²)_{κ−i}`,
`𝒜_{−2κ−1} = −(−Q; Q²)_κσ(−Q) − 2Σ_{i=1}^{κ} (−Q^{2i+1}; Q²)_{κ−i}`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `σ*`, `σ` as `sigmaStar`, `sigmaQ` (their series),
`𝒜_j` as `Acal`; the sums over `i` shifted to start at `0`. v196's proof: Theorem 205 of v195 is
replaced by Theorem 206 (a) at `x = 1` (`Acal_zero`, the five-line proof of v196), then
Theorem 206 (c) and Lemma P209 (i).

[formalises: v196 Corollary 57 (a)] -/
theorem corollary57_a :
    (Acal 0 : K⟦X⟧) = -sigmaStar (X ^ 4) ∧ (Acal (-1) : K⟦X⟧) = -sigmaQ (-X ^ 2) ∧
    (∀ κ : ℕ, (Acal (-((2 * (κ + 1) : ℕ) : ℤ)) : K⟦X⟧) =
      -(2 * (-X ^ 4; X ^ 4)_κ * sigmaStar (X ^ 4)) -
        2 * ∑ i ∈ range (κ + 1), (-X ^ (4 * (i + 1)); X ^ 4)_(κ - i)) ∧
    ∀ κ : ℕ, (Acal (-((2 * κ + 1 : ℕ) : ℤ)) : K⟦X⟧) =
      -((-X ^ 2; X ^ 4)_κ * sigmaQ (-X ^ 2)) -
        2 * ∑ i ∈ range κ, (-X ^ (4 * (i + 1) + 2); X ^ 4)_(κ - 1 - i) :=
  ⟨Acal_zero, Acal_neg_one, Acal_even, Acal_odd⟩

/-! ## Corollary 62 of v200 -/

/-- **Corollary 62** (v200): for `(p, P) = (4, 3)`, `𝒩⁻_{(2,1)} = σ*(Q²)` and `𝒩⁻_{(0,1)} = σ(−Q)`;
explicitly `σ*(Q²) = Σ_{|8n+2| < |6ν+1|} (−1)^{ν+n}Q^{ν(3ν+1)/2 − n(2n+1)}` and
`σ(−Q) = Σ_{|8n| < |6ν+1|} (−1)^{ν+n}Q^{ν(3ν+1)/2 − 2n²}` (`Nminus2`, `coneE2`).

Scope: in `K[[s]]`, `Q = s²`, `K` a field with `2 ≠ 0` (for Theorem 211); `σ*`, `σ` as
`sigmaStar`, `sigmaQ`, their q-series of v101 and v196. v200's proof: `ỹ₀ = 𝒩⁻_{(2,1)}`,
`ỹ₁ = Q·𝒩⁻_{(0,1)}` (Lemma P211 of v198, `ytG_cone`), Theorem 211, and Corollary 57 (a) of v196.

[formalises: v200 Corollary 62] -/
theorem corollary62 (h2 : (2 : K) ≠ 0) :
    (Nminus2 2 : K⟦X⟧) = sigmaStar (X ^ 4) ∧ (Nminus2 0 : K⟦X⟧) = sigmaQ (-X ^ 2) := by
  obtain ⟨c0, c1⟩ := ytG_cone (K := K)
  have t0 := theorem211 (K := K) h2 0
  have t1 := theorem211 (K := K) h2 1
  simp only [CharP.cast_eq_zero, neg_zero, mul_zero, pow_zero, one_mul, Nat.cast_one,
    mul_one] at t0 t1
  rw [Acal_zero] at t0
  rw [Acal_neg_one] at t1
  refine ⟨by rw [← c0, t0, neg_neg], ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
  rw [← c1, t1]; ring

end MockTheta.ZS
