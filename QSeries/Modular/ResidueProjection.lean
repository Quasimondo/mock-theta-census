module

public import QSeries.Modular.QSeriesBounds
import Mathlib.Tactic

/-!
# Projecting a `q`-series onto residue classes of the exponent

For `M > 0` and a finite set `S` of residues `s < M`, the coefficients
`projCoef M S j = (1/M) Σ_{s ∈ S} e(−sj/M)` satisfy

  `Σ_{j < M} projCoef M S j · e(nj/M) = [n mod M ∈ S]`   (`sum_projCoef_mul_cexp`),

by the orthogonality of the `M`-th roots of unity (`sum_range_cexp_int_mul`:
`Σ_{j < M} e(kj/M) = M` if `M ∣ k`, `0` otherwise). Hence, for polynomially bounded coefficients
`a` (`PolyBdC`), `Σ_{j < M} projCoef M S j · qser a (τ + j/M)` is the `q`-series of `a` restricted
to the exponents `n` with `n mod M ∈ S` (`qser_residueProj`), and the restricted coefficients are
again polynomially bounded (`polyBdC_residueProj`).
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped Real

namespace QSeries.Modular

/-- **Orthogonality of roots of unity**: `Σ_{j < M} e(kj/M) = M` if `M ∣ k`, and `0` otherwise. -/
theorem sum_range_cexp_int_mul {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, cexp (2 * π * I * k * j / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * π * I * k / M) with hζ
  have hpow : ∀ j : ℕ, cexp (2 * π * I * k * j / M) = ζ ^ j := fun j ↦ by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hζM : ζ ^ M = 1 := by
    rw [← hpow, Complex.exp_eq_one_iff]
    exact ⟨k, by field_simp⟩
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have h1 : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]; exact ⟨t, by push_cast; field_simp⟩
    simp [h1]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hk : (k : ℂ) = n * M := by
        have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        rw [div_eq_iff hM0] at hn
        exact mul_left_cancel₀ hπ (by linear_combination hn)
      exact h ⟨n, by exact_mod_cast (by rw [hk]; ring : (k : ℂ) = (M : ℂ) * n)⟩
    rw [geom_sum_eq h1, hζM, sub_self, zero_div]

/-- The projection coefficients `(1/M) Σ_{s ∈ S} e(−sj/M)`. -/
def projCoef (M : ℕ) (S : Finset ℕ) (j : ℕ) : ℂ :=
  (1 / M) * ∑ s ∈ S, cexp (-(2 * π * I * s * j / M))

/-- **The projection identity**: `Σ_{j < M} projCoef M S j · e(nj/M) = [n mod M ∈ S]` for a set
`S` of residues `s < M`. -/
theorem sum_projCoef_mul_cexp {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : ∀ s ∈ S, s < M)
    (n : ℕ) :
    ∑ j ∈ range M, projCoef M S j * cexp (2 * π * I * n * j / M) =
      if n % M ∈ S then 1 else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : ∀ j : ℕ, projCoef M S j * cexp (2 * π * I * n * j / M) =
      (1 / M) * ∑ s ∈ S, cexp (2 * π * I * ((n : ℤ) - s : ℤ) * j / M) := fun j ↦ by
    rw [projCoef, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h1, ← mul_sum]
  rw [sum_comm]
  simp_rw [sum_range_cexp_int_mul hM]
  have h2 : ∀ s ∈ S, ((M : ℤ) ∣ (n : ℤ) - s ↔ s = n % M) := fun s hs ↦ by
    have := hS s hs
    constructor
    · rintro ⟨t, ht⟩
      have e : (n : ℤ) % M = s := by
        rw [show (n : ℤ) = s + M * t by linarith, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)
      have e2 : ((n % M : ℕ) : ℤ) = (n : ℤ) % M := Int.natCast_mod n M
      exact_mod_cast (e2.trans e).symm
    · intro h
      rw [h]
      refine ⟨(n / M : ℕ), ?_⟩
      have h' : ((M * (n / M) + n % M : ℕ) : ℤ) = n := by exact_mod_cast Nat.div_add_mod n M
      push_cast at h' ⊢
      linear_combination -h'
  rw [sum_congr rfl fun s hs ↦ if_congr (h2 s hs) rfl rfl, sum_ite_eq']
  split_ifs <;> simp [hM0]

/-- The restriction of `a` to the exponents `n` with `n mod M ∈ S`. -/
def residueProj (M : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if n % M ∈ S then a n else 0

theorem polyBdC_residueProj {a : ℕ → ℂ} (ha : PolyBdC a) (M : ℕ) (S : Finset ℕ) :
    PolyBdC (residueProj M S a) := by
  obtain ⟨K, D, h⟩ := ha
  refine ⟨K, D, fun n ↦ ?_⟩
  unfold residueProj
  split_ifs
  · exact h n
  · exact (norm_zero (E := ℂ)).trans_le ((norm_nonneg (a n)).trans (h n))

/-- **Projection of a `q`-series onto residue classes**: for `PolyBdC a`, `M > 0`, residues
`s < M` in `S` and `Im τ > 0`,
`Σ_{j < M} projCoef M S j · qser a (τ + j/M) = qser (residueProj M S a) τ`. -/
theorem qser_residueProj {a : ℕ → ℂ} (ha : PolyBdC a) {M : ℕ} (hM : 0 < M) {S : Finset ℕ}
    (hS : ∀ s ∈ S, s < M) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ j ∈ range M, projCoef M S j * qser a (τ + j / M) = qser (residueProj M S a) τ := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum : ∀ j ∈ range M, Summable fun n : ℕ ↦
      projCoef M S j * (a n * cexp (2 * π * I * (τ + j / M) * n)) := fun j _ ↦
    ((qser_summable ha (τ := τ + j / M) (by simpa using hτ)).of_norm).mul_left _
  unfold qser
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  congr 1
  funext n
  have h1 : ∀ j : ℕ, projCoef M S j * (a n * cexp (2 * π * I * (τ + j / M) * n)) =
      a n * cexp (2 * π * I * τ * n) * (projCoef M S j * cexp (2 * π * I * n * j / M)) :=
    fun j ↦ by
      rw [show 2 * π * I * (τ + j / M) * n = 2 * π * I * τ * n + 2 * π * I * n * j / M by
        field_simp, Complex.exp_add]
      ring
  simp_rw [h1, ← mul_sum, sum_projCoef_mul_cexp hM hS, residueProj]
  split_ifs <;> simp

end QSeries.Modular
