module

public import MockTheta.N77C9R
public import MockTheta.N77D9Delta
public import MockTheta.N77H8M71
public import QSeries.Identities.RootPochAlt
import Mathlib.Tactic

/-!
# v187 Observation M72 at even order: `Δ_e = (−1)^{(e+1)/2}·2N·(Ψ(ζ) − R)` exactly

At `ζ = e(−1/N)`, `N = 2M`, with `B = Σ_{i<M}(−1)^i(−ζ; ζ)_i` (so `Ψ(ζ) = 2B`, Theorem 199 of
v191), `A = Σ_{i<M}(−ζ; ζ)_i` and `R = Σ_{k<M}Π_{j≤k}(−ζ^j/(1 + ζ^j))`:

* `QSeries.Identities.RootPochAlt.alt_sum_eq` with Lemma P183 (c) gives
  `A = (−1)^M e((M + 1)/4)(−ζ; ζ)_{M−1}(2B − R)` and hence, since
  `(−ζ; ζ)_{M−1}² e((M + 1)/4) = M e(−(M − 1)/4 + (M + 1)/4) = −M`,
  `Δ_e = 4(−1)^{M+k}(−ζ; ζ)_{M−1}A = (−1)^{k+1}·2N·(2B − R)` (`e = 2k + 1`, `n77_c9_Delta_eq`);
* `R = 2/3 + O(N^{−1/2})` (`n77_c9_R_bound`) and `Ψ(ζ) = −wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`
  (`n75_obsM72_size`) then give `Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2})`,
  `Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)(1 + O(N^{−1/2}))`, and
  `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48) + O(1)`, i.e. Cohen's `σ(e(−1/N)) = −√2N·e(−N/48) + O(1)`.
-/

@[expose] public section

open Filter Topology Finset Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 MockTheta.N6 QSeries.Identities.RootPochAlt

/-- `B = Σ_{i<M}(−1)^i(−ζ; ζ)_i` at `ζ = e(−1/N)`. -/
def n77_c9_B (M : ℕ) : ℂ :=
  ∑ i ∈ range M, (-1) ^ i * qPochhammer (-n77_c9_z M) (n77_c9_z M) i

/-- `A = Σ_{i<M}(−ζ; ζ)_i` at `ζ = e(−1/N)`. -/
def n77_c9_A (M : ℕ) : ℂ := ∑ i ∈ range M, qPochhammer (-n77_c9_z M) (n77_c9_z M) i

lemma n77_c9_z_eq (M : ℕ) : n77_c9_z M = cexp (-(2 * π * I / (2 * M : ℕ))) := by
  rw [n77_c9_z]; congr 1; push_cast; ring

lemma n77_c9_z_half {M : ℕ} (hM : 0 < M) : n77_c9_z M ^ M = -1 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [n77_c9_z_pow, show π * M / (2 * M) = π / 2 by field_simp,
    show -(2 * ((π / 2 : ℝ) : ℂ)) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

lemma n77_c9_one_add_ne {M j : ℕ} (hj : j < M) : 1 + n77_c9_z M ^ j ≠ 0 := by
  intro h
  have := n77_c9_norm_one_add hj
  rw [h, norm_zero] at this
  linarith [n77_c9_cos_pos hj]

/-- `(−ζ; ζ)_{M−1} = Π_{j<M−1}(1 + ζ^{j+1})`. -/
lemma n77_c9_poch_top (M : ℕ) : qPochhammer (-n77_c9_z M) (n77_c9_z M) (M - 1) =
    ∏ j ∈ range (M - 1), (1 + n77_c9_z M ^ (j + 1)) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  ring

/-- `Π_{j<M} ζ^{j+1} = e(−(M + 1)/4)`. -/
lemma n77_c9_prod_pow {M : ℕ} (hM : 0 < M) :
    ∏ j ∈ range M, n77_c9_z M ^ (j + 1) = cexp (-(π * I * (M + 1) / 2)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : ∀ j : ℕ, n77_c9_z M ^ (j + 1) = cexp (((j : ℂ) + 1) * (-(2 * π * I) / (2 * M))) :=
    fun j ↦ by rw [n77_c9_z, ← Complex.exp_nat_mul]; push_cast; ring_nf
  simp_rw [e]
  rw [← Complex.exp_sum, ← sum_mul]
  have hs : ∀ n : ℕ, ∑ j ∈ range n, ((j : ℂ) + 1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hs]
  congr 1
  field_simp

/-- `A = (−1)^M e((M + 1)/4)(−ζ; ζ)_{M−1}(2B − R)` at `ζ = e(−1/N)`. -/
theorem n77_c9_A_eq {M : ℕ} (hM : 0 < M) :
    n77_c9_A M = (-1) ^ M * cexp (π * I * (M + 1) / 2) *
      qPochhammer (-n77_c9_z M) (n77_c9_z M) (M - 1) * (2 * n77_c9_B M - n77_c9_R M) := by
  set z := n77_c9_z M with hz
  have hh := n77_c9_z_half hM
  have hid := alt_sum_eq hM hh (fun j hj ↦ n77_c9_one_add_ne hj)
  -- the constant `c_M`
  set P := ∏ j ∈ range (M - 1), (1 + z ^ (j + 1)) with hP
  have hPv : P = (Real.sqrt M : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) := rk_P183c_value hM
  have hD : ∏ j ∈ range M, (1 + z ^ j) = 2 * P := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [prod_range_succ', pow_zero]; simp only [hP, Nat.add_sub_cancel]; ring
  have hc : ∏ j ∈ range M, (-z ^ (j + 1) / (1 + z ^ j)) =
      (-1) ^ M * cexp (-(π * I * (M + 1) / 2)) / (2 * P) := by
    rw [prod_div_distrib, hD]
    congr 1
    rw [show ∏ j ∈ range M, -z ^ (j + 1) = ∏ j ∈ range M, ((-1) * z ^ (j + 1)) by
      simp, prod_mul_distrib, prod_const, card_range, hz, n77_c9_prod_pow hM]
  have hP0 : P ≠ 0 := by
    rw [hPv]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.2 (by exact_mod_cast hM)
    exact_mod_cast this.ne'
  have hR : n77_c9_R M = ∑ k ∈ range M, ∏ j ∈ range k, (-z ^ (j + 1) / (1 + z ^ (j + 1))) := rfl
  -- `A = (−1)^M e((M + 1)/4)·P·(2B − R)`
  have hA : n77_c9_A M = (-1) ^ M * cexp (π * I * (M + 1) / 2) * P *
      (2 * n77_c9_B M - n77_c9_R M) := by
    rw [hc] at hid
    have hB : n77_c9_B M = ∑ i ∈ range M, (-1) ^ i * (-z; z)_i := rfl
    have hA' : n77_c9_A M = ∑ i ∈ range M, (-z; z)_i := rfl
    rw [hB, hA', hR, hid]
    set A := ∑ i ∈ range M, (-z; z)_i
    set s : ℂ := (-1) ^ M
    set E := cexp (-(π * I * (M + 1) / 2))
    set E' := cexp (π * I * (M + 1) / 2)
    have hm1 : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    have hee : E' * E = 1 := by rw [← Complex.exp_add]; simp
    have h1 : 2 * (1 / 2 * ∑ k ∈ range M, ∏ j ∈ range k, (-z ^ (j + 1) / (1 + z ^ (j + 1))) +
        s * E / (2 * P) * A) - ∑ k ∈ range M, ∏ j ∈ range k, (-z ^ (j + 1) / (1 + z ^ (j + 1))) =
        s * E * A / P := by field_simp; ring
    rw [h1]
    calc A = (s * s) * (E' * E) * A * (P / P) := by rw [hm1, hee, div_self hP0]; ring
      _ = _ := by ring
  rw [n77_c9_poch_top]
  exact hA

/-- **The exact formula**: at `ζ = e(−1/N)`, `N = 2M`, for every `k` (`e = 2k + 1`):
`Δ_e = (−1)^{k+1}·2N·(2B − R)`, `2B = Ψ(ζ)`. -/
theorem n77_c9_Delta_eq {M : ℕ} (hM : 0 < M) (k : ℤ) :
    n75_e_Delta (n77_c9_z M) M k =
      -(2 * (2 * M : ℕ)) * (-1) ^ k * (2 * n77_c9_B M - n77_c9_R M) := by
  set z := n77_c9_z M with hz
  set P := ∏ j ∈ range (M - 1), (1 + z ^ (j + 1)) with hP
  have hPv : P = (Real.sqrt M : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) := rk_P183c_value hM
  have hA := n77_c9_A_eq hM
  rw [n77_c9_poch_top] at hA
  have hpt : qPochhammer (-z) z (M - 1) = P := n77_c9_poch_top M
  rw [n75_e_Delta, hpt, show ∑ i ∈ range M, qPochhammer (-z) z i = n77_c9_A M from rfl, hA]
  have hz2 : (-1 : ℂ) ^ ((M : ℤ) + k) = (-1) ^ M * (-1) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hm1 : ((-1 : ℂ) ^ M) * (-1) ^ M = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hPE : P * P * cexp (π * I * (M + 1) / 2) = -(M : ℂ) := by
    rw [hPv]
    have hs : ((Real.sqrt M : ℝ) : ℂ) * (Real.sqrt M : ℝ) = M := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    calc (Real.sqrt M : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) *
          ((Real.sqrt M : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8))) *
          cexp (π * I * (M + 1) / 2) =
        ((Real.sqrt M : ℝ) : ℂ) * (Real.sqrt M : ℝ) * cexp (π * I) := by
          rw [show π * I = 2 * π * I * (-((M : ℂ) - 1) / 8) + 2 * π * I * (-((M : ℂ) - 1) / 8) +
            π * I * (M + 1) / 2 by ring, Complex.exp_add, Complex.exp_add]; ring
      _ = -(M : ℂ) := by rw [hs, Complex.exp_pi_mul_I]; ring
  rw [hz2]
  push_cast
  linear_combination (4 * (-1) ^ k * (2 * n77_c9_B M - n77_c9_R M) * (P * P *
    cexp (π * I * (M + 1) / 2))) * hm1 + (4 * (-1) ^ k * (2 * n77_c9_B M - n77_c9_R M)) * hPE

end MockTheta.N77
