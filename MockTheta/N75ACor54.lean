module

public import MockTheta.N75AThm203
public import MockTheta.N75AThm199
public import MockTheta.N75AThm200
import Mathlib.Tactic

/-!
# v193 Corollary 54: `h = 1`

(a) `𝒢(N, 1) = (√3/6)·e(N/6)·(2 + (−1)^N)` (`n75_calG_one`), so
`Ψ(e(−1/N))·e(−1/(24N)) = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)` (`n75_cor54a`);
(b) for `N = 2M`: `Σ_{i<M} (−1)^i(−ζ; ζ)_i = ½ζ^{−1/24}[−e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`;
(c) for `N` odd: `Σ_{i<N} (−1)^i(−ζ; ζ)_i = (3/2)ζ^{−1/24}[−(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`.
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

lemma n75_phase_one (N : ℕ) (k : ℕ) :
    n75_phase N 1 (k : ℤ) = cexp (π * I * N / 3) ^ (k ^ 2) := by
  rw [n75_phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma n75_u_pow_three (N : ℕ) : cexp (π * I * N / 3) ^ 3 = (-1) ^ N := by
  rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (π * I * N / 3) = N * (π * I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- **Corollary 54 (a)**, the Gauss-type sum: `𝒢(N, 1) = (√3/6)·e(N/6)·(2 + (−1)^N)`. -/
theorem n75_calG_one (N : ℕ) :
    n75_calG N 1 = ((√3 / 6 : ℝ) : ℂ) * cexp (π * I * N / 3) * (2 + (-1) ^ N) := by
  set u := cexp (π * I * N / 3) with hu
  have h3 := n75_u_pow_three N
  rw [← hu] at h3
  have hp : ∀ k : ℕ, n75_phase N 1 ((k : ℤ) + 1) = u ^ ((k + 1) ^ 2) := by
    intro k
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, n75_phase_one]
  rw [n75_calG]
  simp only [hp, n75_sk]
  simp only [mul_one, sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num only
  have s1 : Real.sin (π / 3) = √3 / 2 := Real.sin_pi_div_three
  have s2 : Real.sin (π * 2 / 3) = √3 / 2 := by
    rw [show π * 2 / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have s3 : Real.sin (π * 3 / 3) = 0 := by
    rw [show π * 3 / 3 = π by ring, Real.sin_pi]
  have s4 : Real.sin (π * 4 / 3) = -(√3 / 2) := by
    rw [show π * 4 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have s5 : Real.sin (π * 5 / 3) = -(√3 / 2) := by
    rw [show π * 5 / 3 = -(π / 3) + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_pi_div_three]
  have s6 : Real.sin (π * 6 / 3) = 0 := by
    rw [show π * 6 / 3 = (2 : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi]
  rw [s1, s2, s3, s4, s5, s6]
  have e16 : u ^ 16 = u * u ^ 3 * (u ^ 3) ^ 4 := by ring
  have e25 : u ^ 25 = u * (u ^ 3) ^ 8 := by ring
  have e4 : u ^ 4 = u * u ^ 3 := by ring
  have e9 : u ^ 9 = (u ^ 3) ^ 3 := by ring
  have e36 : u ^ 36 = (u ^ 3) ^ 12 := by ring
  rw [e16, e25, e4, e9, e36, h3]
  have hm : ((-1 : ℂ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  generalize (-1 : ℂ) ^ N = m at hm ⊢
  push_cast
  linear_combination ((√3 : ℝ) : ℂ) * u * (m * (m ^ 2 + 1) / 3 +
    5 / 12 * (m ^ 6 + m ^ 4 + m ^ 2 + 1)) * hm

lemma n75_thm203_one {N : ℕ} (hN : 0 < N) :
    Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 ((-2 * cexp (π * I / 4) * ((√((N : ℝ) / 3) : ℝ) : ℂ) * n75_calG N 1 +
        n75_Lam N) / cexp (-(2 * π * I / (24 * N))))) := by
  have h := (n75_thm203 hN one_pos).2
  simp only [Nat.cast_one, mul_one, div_one] at h
  refine h.congr fun t ↦ ?_
  rw [ofReal_exp]; push_cast; rfl

lemma n75_lead {N : ℕ} :
    -2 * cexp (π * I / 4) * ((√((N : ℝ) / 3) : ℝ) : ℂ) * n75_calG N 1 =
      -(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
        cexp (π * I * N / 3) := by
  rw [n75_calG_one]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hs : √((N : ℝ) / 3) * (√3 / 6) = √(N : ℝ) / 6 := by
    rw [Real.sqrt_div' _ h3.le]
    have : √3 ≠ 0 := (Real.sqrt_pos.2 h3).ne'
    field_simp
  have hs' : ((√((N : ℝ) / 3) : ℝ) : ℂ) * ((√3 / 6 : ℝ) : ℂ) = ((√(N : ℝ) : ℝ) : ℂ) / 6 := by
    rw [← ofReal_mul, hs]; push_cast; ring
  linear_combination (-2 * cexp (π * I / 4) * cexp (π * I * N / 3) * (2 + (-1) ^ N)) * hs'

/-- **Corollary 54 (a)** of v193 (exact form): `Ψ(e(−1/N))·e(−1/(24N)) =
−(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)`, `Ψ(e(−1/N))` the radial limit.

Scope: as `n75_thm203` with `h = 1`. Not formalised here: the expansion
`Λ(N) = 2/3 + (5πi/54)N^{−1} + O(N^{−2})`.
[formalises: v193 Corollary 54 (a, the exact form)] -/
theorem n75_cor54a {N : ℕ} (hN : 0 < N) :
    n75_calG N 1 = ((√3 / 6 : ℝ) : ℂ) * cexp (π * I * N / 3) * (2 + (-1) ^ N) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 ((-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
        cexp (π * I * N / 3) + n75_Lam N) / cexp (-(2 * π * I / (24 * N))))) := by
  refine ⟨n75_calG_one N, ?_⟩
  rw [← n75_lead]
  exact n75_thm203_one hN

lemma n75_zeta_prim {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (cexp (-(2 * π * I / N))) N := by
  rw [Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp N hN.ne').inv

/-- **Corollary 54 (b)** of v193: for `N = 2M`, `ζ = e(−1/N)`:
`Σ_{i<M} (−1)^i(−ζ; ζ)_i = ½ζ^{−1/24}[−e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`.

Scope: `ζ^{−1/24} = e(1/(24N))`; from `n75_thm199_limit` (Theorem 199 of v191) and `n75_thm203`.
[formalises: v193 Corollary 54 (b)] -/
theorem n75_cor54b {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ range M, (-1) ^ i *
        qPochhammer (-cexp (-(2 * π * I / (2 * M : ℕ)))) (cexp (-(2 * π * I / (2 * M : ℕ)))) i =
      1 / 2 * cexp (2 * π * I / (24 * (2 * M : ℕ))) *
        (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * cexp (π * I * (2 * M : ℕ) / 3) +
          n75_Lam (2 * M : ℕ)) := by
  have hN : 0 < 2 * M := by positivity
  have h1 := n75_thm199_limit (n75_zeta_prim hN) hM
  have h2 := (n75_cor54a hN).2
  have e := tendsto_nhds_unique h1 h2
  have hev : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; simp
  rw [hev] at e
  have hE : cexp (2 * π * I / (24 * (2 * M : ℕ))) *
      cexp (-(2 * π * I / (24 * (2 * M : ℕ)))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE0 := Complex.exp_ne_zero (-(2 * π * I / (24 * (2 * M : ℕ))))
  rw [eq_div_iff hE0] at e
  linear_combination (1 / 2 * cexp (2 * π * I / (24 * (2 * M : ℕ)))) * e -
    (∑ i ∈ range M, (-1) ^ i *
        qPochhammer (-cexp (-(2 * π * I / (2 * M : ℕ)))) (cexp (-(2 * π * I / (2 * M : ℕ)))) i) * hE

/-- **Corollary 54 (c)** of v193: for `N` odd, `ζ = e(−1/N)`:
`Σ_{i<N} (−1)^i(−ζ; ζ)_i = (3/2)ζ^{−1/24}[−(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`.

Scope: `ζ^{−1/24} = e(1/(24N))`; from `n75_thm200` (Theorem 200 of v191) and `n75_thm203`.
[formalises: v193 Corollary 54 (c)] -/
theorem n75_cor54c {N : ℕ} (hN : Odd N) :
    ∑ i ∈ range N, (-1) ^ i * qPochhammer (-cexp (-(2 * π * I / N))) (cexp (-(2 * π * I / N))) i =
      3 / 2 * cexp (2 * π * I / (24 * N)) *
        (-(1 / 3) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) * cexp (π * I * N / 3) +
          n75_Lam N) := by
  have hN0 : 0 < N := hN.pos
  obtain ⟨-, h1, -, -, h5, -⟩ := n75_thm200 hN (n75_zeta_prim hN0)
  have h2 := (n75_cor54a hN0).2
  have e := tendsto_nhds_unique h1 h2
  rw [h5, hN.neg_one_pow] at e
  have hE : cexp (2 * π * I / (24 * N)) * cexp (-(2 * π * I / (24 * N))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE0 := Complex.exp_ne_zero (-(2 * π * I / (24 * N)))
  rw [eq_div_iff hE0] at e
  linear_combination (3 / 2 * cexp (2 * π * I / (24 * N))) * e -
    (∑ i ∈ range N, (-1) ^ i *
      qPochhammer (-cexp (-(2 * π * I / N))) (cexp (-(2 * π * I / N))) i) * hE

end MockTheta.N75
