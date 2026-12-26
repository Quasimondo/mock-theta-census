module

public import MockTheta.N77QRDP
import Mathlib.Tactic

/-!
# The first step of the chain sums, and the factors at `q = ρξ`

`H_N(k, ℓ; b; q) = n6_t278_cs … (k − 1) 0 0 0`; its first factor (from `n₀ = 0`, `c₀ = 0`) has the
trivial Gaussian binomial `[n₁; n₁] = 1`, so it is treated apart from the others
(`n77_qr_top`). The real majorants of the factors at `q = ρξ` (`n77_qr_fac`, `n77_qr_g`) and
`ρ^M = exp(−ε·M/m²)` with `ε = −log ρ^{m²}` (`n77_qr_rho_pow`).
-/

@[expose] public section

open Finset Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- **The first step**: if the first factor is at most `K·exp(ν·τ₀ − w₀·x₁)` and the later ones
satisfy the hypotheses of `n77_qr_cs_le`, then `cs (r + 1) 0 0 0` is at most
`(C₀(N + 1))^r·C₀·K(N + 1)·exp(ν(τ₀ + E_ν + max(s, 0)) + E₁ + M + max(s, 0))`,
`s = −w₀ − A + 2M`. -/
theorem n77_qr_top (b ℓ N m : ℕ) (hm : 0 < m) (fac' : ℕ → ℕ → ℕ → ℝ) (g' : ℕ → ℕ → ℝ)
    (κ : n77_qr_Coef) (r : ℕ) (ν C₀ K τ₀ w₀ : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hX : (N : ℝ) / m ≤ ν + 1)
    (hγ : ∀ i, 1 ≤ i → i ≤ r → 0 ≤ κ.γ i) (hγg : 0 ≤ κ.γg) (hag : 0 ≤ κ.ag)
    (hf : ∀ i p p' c, 1 ≤ i → i ≤ r → p ≤ p' → p' ≤ N → 0 ≤ fac' p p' c ∧
      fac' p p' c ≤ C₀ * exp (ν * κ.t i + κ.a i * ((p' : ℝ) / m - p / m) +
        κ.γ i * ((c : ℝ) / m) - κ.w i * ((p' : ℝ) / m)))
    (hg : ∀ p c, p ≤ N → 0 ≤ g' p c ∧
      g' p c ≤ C₀ * exp (ν * κ.tg + κ.ag * ((N : ℝ) / m - p / m) + κ.γg * ((c : ℝ) / m)))
    (htop : ∀ p, p ≤ N → 0 ≤ fac' 0 p 0 ∧ fac' 0 p 0 ≤ K * exp (ν * τ₀ - w₀ * ((p : ℝ) / m))) :
    0 ≤ N6.n6_t278_cs fac' b ℓ N g' (r + 1) 0 0 0 ∧
    N6.n6_t278_cs fac' b ℓ N g' (r + 1) 0 0 0 ≤ (C₀ * (N + 1)) ^ r * C₀ * K * (N + 1) *
      exp (ν * (τ₀ + κ.Ev r 1 + max (-w₀ - κ.Af r 1 + 2 * κ.Mf r 1) 0) + κ.E1 r 1 +
        κ.Mf r 1 + max (-w₀ - κ.Af r 1 + 2 * κ.Mf r 1) 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hDP := n77_qr_cs_le b ℓ N m r hm fac' g' κ ν C₀ hC₀ hX hγ hγg hag hf hg
  have hM := κ.Mf_nonneg hγ hγg r 1 le_rfl (by omega)
  set s := -w₀ - κ.Af r 1 + 2 * κ.Mf r 1 with hs
  set B : ℝ := (C₀ * (N + 1)) ^ r * C₀ * K * exp (ν * (τ₀ + κ.Ev r 1 + max s 0) + κ.E1 r 1 +
      κ.Mf r 1 + max s 0) with hB
  have hB0 : 0 ≤ B := by positivity
  simp only [N6.n6_t278_cs]
  have hterm : ∀ p ∈ Icc 0 N, 0 ≤ (if b ≤ 0 + 2 * p + N6.n6_t278_chi ℓ (0 + 1) then
      fac' 0 p 0 * N6.n6_t278_cs fac' b ℓ N g' r (0 + 1) p
        (0 + 2 * p + N6.n6_t278_chi ℓ (0 + 1) - b) else 0) ∧
      (if b ≤ 0 + 2 * p + N6.n6_t278_chi ℓ (0 + 1) then
      fac' 0 p 0 * N6.n6_t278_cs fac' b ℓ N g' r (0 + 1) p
        (0 + 2 * p + N6.n6_t278_chi ℓ (0 + 1) - b) else 0) ≤ B := by
    intro p hp
    have hpN := (mem_Icc.1 hp).2
    split_ifs with hb
    swap
    · exact ⟨le_rfl, hB0⟩
    set c₁ := 0 + 2 * p + N6.n6_t278_chi ℓ (0 + 1) - b
    have hc₁ : (c₁ : ℝ) ≤ 2 * p + 1 := by
      have : c₁ ≤ 2 * p + 1 := by have := n77_yy_chi_le ℓ (0 + 1); omega
      exact_mod_cast this
    obtain ⟨ht0, ht1⟩ := htop p hpN
    obtain ⟨hc0, hc1⟩ := hDP r 1 p c₁ le_rfl (by omega) hpN
    refine ⟨mul_nonneg ht0 hc0, (mul_le_mul ht1 hc1 hc0 (by positivity)).trans ?_⟩
    set x : ℝ := (p : ℝ) / m
    have hx : 0 ≤ x := by positivity
    have hxN : x ≤ ν + 1 := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hpN)
      hm'.le) hX
    have hcm : (c₁ : ℝ) / m ≤ 2 * x + 1 := by
      have h1 : (c₁ : ℝ) / m ≤ (2 * p + 1) / m := div_le_div_of_nonneg_right hc₁ hm'.le
      have h2 : ((2 : ℝ) * p + 1) / m = 2 * x + 1 / m := by simp only [x]; ring
      have h3 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hm
      linarith
    have hsx : s * x ≤ max s 0 * (ν + 1) := by
      calc s * x ≤ max s 0 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx
        _ ≤ max s 0 * (ν + 1) := mul_le_mul_of_nonneg_left hxN (le_max_right _ _)
    have hMc := mul_le_mul_of_nonneg_left hcm hM
    have hexp : (ν * τ₀ - w₀ * x) + (ν * κ.Ev r 1 + κ.E1 r 1 - κ.Af r 1 * x +
        κ.Mf r 1 * ((c₁ : ℝ) / m)) ≤ ν * (τ₀ + κ.Ev r 1 + max s 0) + κ.E1 r 1 +
          κ.Mf r 1 + max s 0 := by
      rw [hs] at hsx ⊢
      linear_combination hsx + hMc
    calc K * exp (ν * τ₀ - w₀ * x) * ((C₀ * (N + 1)) ^ r * C₀ *
          exp (ν * κ.Ev r 1 + κ.E1 r 1 - κ.Af r 1 * x + κ.Mf r 1 * ((c₁ : ℝ) / m)))
        = (C₀ * (N + 1)) ^ r * C₀ * K * exp ((ν * τ₀ - w₀ * x) + (ν * κ.Ev r 1 + κ.E1 r 1 -
            κ.Af r 1 * x + κ.Mf r 1 * ((c₁ : ℝ) / m))) := by
          simp only [exp_add, exp_sub]; ring
      _ ≤ B := by rw [hB]; gcongr
  refine ⟨sum_nonneg fun p hp ↦ (hterm p hp).1, ?_⟩
  refine (sum_le_sum fun p hp ↦ (hterm p hp).2).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.sub_zero]
  rw [hB]; push_cast; ring_nf; exact le_rfl

/-- The real majorant of the factor `x^{p'² + (1−b)p'}[p' − p + c; p' − p]_x` at `x = ρξ`. -/
def n77_qr_fac (K ρ : ℝ) (m p p' c : ℕ) : ℝ :=
  K * ρ ^ (p' ^ 2) * qChoose (ρ ^ (m * m)) ((p' - p) / m + c / m) ((p' - p) / m)

/-- The real majorant of the last factor `[N − p + c; N − p]_x` at `x = ρξ`. -/
def n77_qr_g (K ρ : ℝ) (m N p c : ℕ) : ℝ :=
  K * qChoose (ρ ^ (m * m)) ((N - p) / m + c / m) ((N - p) / m)

/-- `ρ^M = exp(−ε·M/m²)`, `ε = −log ρ^{m²}`. -/
lemma n77_qr_rho_pow {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m) (M : ℕ) :
    ρ ^ M = exp (-(-log (ρ ^ (m * m)) * (M / ((m : ℝ) * m)))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [log_pow, ← rpow_natCast, rpow_def_of_pos hρ]
  congr 1
  push_cast
  field_simp

/-- The Gaussian tangent: `−εx² ≤ u₀y²ν − 2u₀yx` for `εν ≥ u₀ > 0`. -/
lemma n77_qr_gauss {ε ν u₀ x y : ℝ} (hν : 0 < ν) (hu : u₀ ≤ ε * ν) (hu0 : 0 < u₀) :
    -(ε * x ^ 2) ≤ u₀ * y ^ 2 * ν - 2 * u₀ * y * x := by
  have h1 : u₀ / ν ≤ ε := by rw [div_le_iff₀ hν]; exact hu
  have h2 : -(ε * x ^ 2) ≤ -(u₀ / ν * x ^ 2) := by nlinarith [sq_nonneg x]
  have h3 : -(u₀ / ν * x ^ 2) ≤ u₀ * y ^ 2 * ν - 2 * u₀ * y * x := by
    have : 0 ≤ u₀ / ν * (x - y * ν) ^ 2 := by positivity
    have e : u₀ / ν * (x - y * ν) ^ 2 = u₀ / ν * x ^ 2 - 2 * u₀ * y * x + u₀ * y ^ 2 * ν := by
      field_simp; ring
    linarith
  linarith

/-- `⌊(p' − p)/m⌋ ≤ p'/m − p/m`. -/
lemma n77_qr_div_sub_le {m p p' : ℕ} (h : p ≤ p') :
    (((p' - p) / m : ℕ) : ℝ) ≤ (p' : ℝ) / m - p / m := by
  rw [← sub_div, ← Nat.cast_sub h]
  exact Nat.cast_div_le

end MockTheta.N77
