module

public import MockTheta.Corollary57
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean

/-!
# v197 Theorem 207: the lattice values `A′_j`, `j ≥ 0`, as Rogers–Szegő sums

In `K[[s]]`, `Q = s²` (the convention of `ZS.Ap`):
`A′_j = Q^j·Σ_{n≥0} Q^{n+1}(Q)_n·h_n(Q^j) + Σ_{i=1}^{j} Q^{i(j+1−i)}(Q)_{j−i}` for `j ≥ 0`, with
`h_n(x) = Σ_k [n; k]x^k`. The proof of v197: split the window `1 ≤ a ≤ N + j` at `a = N`;
Lemma P208 (ii) of v196 on the part `a ≤ N` (here in base `Q`, `rk_P208_ii`, by the proof of
`ZS.lemmaP208_ii2` from `ZS.P208_base`), Euler on the part `a = N + i`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- Lemma P208 (ii) of v196 in base `Q = s²`, with `d_k = c_{k+1}Q^{k(k+1)}`. -/
lemma rk_P208_ii (d : ℕ → K⟦X⟧) : ∃ S : K⟦X⟧,
    HasSum (fun m : ℕ ↦ PQ * Pinv (m + 1) *
      ∑ k ∈ range (m + 1), d k * X ^ (2 * (k + 1) * (m + 1 - k))) S ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n *
      ∑ k ∈ range (n + 1), d k * qChoose (X ^ 2 : K⟦X⟧) n k) S := by
  choose R hR1 hR2 using fun k ↦ P208_base (K := K) k
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (2 * (p.1 + 1) * (p.2 + 1)) *
    (d p.1 * (PQ * Pinv (p.2 + p.1 + 1))) with hF
  set G : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (2 * (p.1 + 1) + 2 * p.2) *
    (d p.1 * ((X ^ 2; X ^ 2)_(p.1 + p.2) * qChoose (X ^ 2 : K⟦X⟧) (p.1 + p.2) p.2)) with hG
  have hsF : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have hsG : Summable G := summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_right _ _)
  have hF1 := hsF.hasSum.prod_fiberwise fun k ↦ by
    convert (hR1 k).mul_left (d k * X ^ (2 * (k + 1))) using 1
    funext M; simp only [hF]
    rw [show 2 * (k + 1) * (M + 1) = 2 * (k + 1) + 2 * (k + 1) * M by ring, pow_add]
    rw [show M + k + 1 = M + (k + 1) by ring]; ring
  have hG1 := hsG.hasSum.prod_fiberwise fun k ↦ by
    convert (hR2 k).mul_left (d k * X ^ (2 * (k + 1))) using 1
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
      show 2 * (k + 1) + 2 * (n - k) = 2 * (n + 1) by omega]
    ring

/-- The Rogers–Szegő polynomial `h_n(x) = Σ_k [n; k]x^k`. -/
noncomputable def rk_hRS (n : ℕ) (x : K⟦X⟧) : K⟦X⟧ :=
  ∑ k ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n k * x ^ k

/-- **Theorem 207** (v197): for every `j ≥ 0`,
`A′_j = Q^j·Σ_{n≥0} Q^{n+1}(Q)_n·h_n(Q^j) + Σ_{i=1}^{j} Q^{i(j+1−i)}(Q)_{j−i}`; equivalently
`u_j = ½Q^{−j}A′_j = ½Σ_n Q^{n+1}(Q)_n·h_n(Q^j) + ½Σ_{i=1}^{j} Q^{(i−1)(j−i)}(Q)_{j−i}`.

[formalises: v197 Theorem 207]

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the form `A′_j = …` of the proof (`A′ = ZS.Ap`),
which is the formula of §0 multiplied by `2Q^j`; the series over `n` as a `HasSum`, the sum over
`i` written with `i − 1`. -/
theorem theorem207 (j : ℕ) : ∃ T : K⟦X⟧,
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n * rk_hRS n (X ^ (2 * j)))
      T ∧
    Ap j = X ^ (2 * j) * T +
      ∑ i ∈ range j, X ^ (2 * ((i + 1) * (j - i))) * ((X : K⟦X⟧) ^ 2; X ^ 2)_(j - 1 - i) := by
  obtain ⟨S, h1, h2⟩ := rk_P208_ii (K := K) fun k ↦ X ^ (2 * j * (k + 1))
  have hT : Summable fun n : ℕ ↦
      (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n * rk_hRS n (X ^ (2 * j)) :=
    summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega)) _) _
  refine ⟨_, hT.hasSum, ?_⟩
  have hS : S = X ^ (2 * j) * ∑' n : ℕ,
      (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n * rk_hRS n (X ^ (2 * j)) := by
    refine h2.unique ((hT.hasSum.mul_left _).congr_fun fun n ↦ ?_)
    simp only [rk_hRS, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, show 2 * j * (k + 1) = 2 * j + 2 * j * k by ring, pow_add]
    ring
  rw [← hS]
  -- the part `a < N`
  set p1 : ℕ → K⟦X⟧ := fun N ↦ PQ * Pinv N *
    ∑ k ∈ range N, X ^ (2 * j * (k + 1)) * X ^ (2 * (k + 1) * (N - k)) with hp1
  have H1 : HasSum p1 S := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hp1] using h1
  -- the part `a = N + i`
  set p2 : ℕ → K⟦X⟧ := fun N ↦ ∑ i ∈ range j,
    X ^ (2 * ((i + 1) * (j - i))) * (PQ * (Pinv N * X ^ (2 * (j - 1 - i + 1) * N))) with hp2
  have H2 : HasSum p2
      (∑ i ∈ range j, X ^ (2 * ((i + 1) * (j - i))) * ((X : K⟦X⟧) ^ 2; X ^ 2)_(j - 1 - i)) :=
    hasSum_sum fun i _ ↦ (hasSum_poch_expand (K := K) (j - 1 - i)).mul_left _
  have H := (hasSum_Ap (K := K) j).mul_left PQ
  have e : ∀ N : ℕ, PQ * (Pinv N * Ωp ((N : ℤ) + (j : ℤ))) = p1 N + p2 N := fun N ↦ by
    rw [show (N : ℤ) + (j : ℤ) = ((N + j : ℕ) : ℤ) by push_cast; ring]
    change PQ * (Pinv N * ∑ a ∈ range (N + j), (X : K⟦X⟧) ^ (2 * ((a + 1) * (N + j - a)))) = _
    rw [sum_range_add, mul_add, mul_add, hp1, hp2]
    simp only
    congr 1
    · rw [mul_assoc]
      congr 2
      refine sum_congr rfl fun a ha ↦ ?_
      have := mem_range.1 ha
      rw [← pow_add, show N + j - a = (N - a) + j by omega]
      congr 1; ring
    · rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have := mem_range.1 hi
      rw [show N + j - (N + i) = j - i by omega, show j - 1 - i + 1 = j - i by omega]
      rw [show 2 * ((N + i + 1) * (j - i)) = 2 * ((i + 1) * (j - i)) + 2 * (j - i) * N by ring,
        pow_add]
      ring
  rw [funext e] at H
  have := H.unique (H1.add H2)
  rw [Ap]
  exact this

end MockTheta.RK
