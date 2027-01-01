module

public import MockTheta.N77U4T324
public import QSeries.Modular.SignedTheta
import Mathlib.Tactic

/-!
# v282 Lemma P393: the eight functions and their theta-product forms

On `ℍ`, `q = e^{2πiτ}`, the functions of `v282` Lemma P393 (`docs/addendum-v282.md` §2):
`W₁,₁ = η(τ)³/η(2τ) q^{−1/60} ϑ₃(q) G(−q)`, `W₁,₂ = 2η(τ)³/η(2τ) q^{59/60} ψ(q²) H(q⁴)`,
`W₃,₁ = η(τ)³/η(2τ) q^{11/60} ϑ₃(q) H(−q)`, `W₃,₂ = 2η(τ)³/η(2τ) q^{11/60} ψ(q²) G(q⁴)`,
`T₁,₁ = η(τ)³/η(2τ) q^{−1/60} ϑ₄(q) G(q)`, `T₃,₁ = −η(τ)³/η(2τ) q^{11/60} ϑ₄(q) H(q)`,
`R_s = Σ_{n∈ℤ} (10n + s) q^{(10n+s)²/40}`.

With the signed theta series `S_{K,ν}(w) = Σ_n (−1)ⁿ e^{πi(Kn+ν)²w/K}` (`signedTheta`), so that
`ϑ₄(τ) = S_{1,0}(2τ)` (`n77_u5_th4_eq`):

* `W₁,₁ = ϑ₄(τ)ϑ₄(2τ)(S_{20,1}(τ) + S_{20,11}(τ))`,
  `W₃,₁ = ϑ₄(τ)ϑ₄(2τ)(S_{20,3}(τ) − S_{20,13}(τ))`,
* `W₁,₂ = 2ϑ₄(τ)S_{4,−1}(τ)S_{10,3}(2τ)`, `W₃,₂ = 2ϑ₄(τ)S_{4,−1}(τ)S_{10,1}(2τ)`
  (`n77_u5_W11_eq` …), by Jacobi's triple product and the Rogers–Ramanujan products
  (`n77_u4_AG`, `n77_u4_AH`); and from `v282` Theorem 324 (`n77_u4_thm324`, proved without
  modular forms) `R₁ = W₁,₁ + W₁,₂`, `T₁,₁ = W₁,₁ − W₁,₂`, `R₃ = W₃,₁ + W₃,₂`,
  `T₃,₁ = W₃,₁ − W₃,₂` (`n77_u5_R1_eq` …).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Modular

/-- `η(τ)³/η(2τ)`. -/
def n77_u5_pre (τ : ℂ) : ℂ := ModularForm.eta τ ^ 3 / ModularForm.eta (2 * τ)

/-- `W₁,₁ = η(τ)³/η(2τ) q^{−1/60} ϑ₃(q) G(−q)`. -/
def n77_u5_W11 (τ : ℂ) : ℂ :=
  n77_u5_pre τ * cexp (2 * π * I * τ * (-1 / 60)) * n77_u1_th3 (qOf τ) * n77_u1_G (-qOf τ)

/-- `W₁,₂ = 2η(τ)³/η(2τ) q^{59/60} ψ(q²) H(q⁴)`. -/
def n77_u5_W12 (τ : ℂ) : ℂ :=
  2 * n77_u5_pre τ * cexp (2 * π * I * τ * (59 / 60)) * n77_u1_psi (qOf τ ^ 2) *
    n77_u1_H (qOf τ ^ 4)

/-- `W₃,₁ = η(τ)³/η(2τ) q^{11/60} ϑ₃(q) H(−q)`. -/
def n77_u5_W31 (τ : ℂ) : ℂ :=
  n77_u5_pre τ * cexp (2 * π * I * τ * (11 / 60)) * n77_u1_th3 (qOf τ) * n77_u1_H (-qOf τ)

/-- `W₃,₂ = 2η(τ)³/η(2τ) q^{11/60} ψ(q²) G(q⁴)`. -/
def n77_u5_W32 (τ : ℂ) : ℂ :=
  2 * n77_u5_pre τ * cexp (2 * π * I * τ * (11 / 60)) * n77_u1_psi (qOf τ ^ 2) *
    n77_u1_G (qOf τ ^ 4)

/-- `T₁,₁ = η(τ)³/η(2τ) q^{−1/60} ϑ₄(q) G(q)`. -/
def n77_u5_T11 (τ : ℂ) : ℂ :=
  n77_u5_pre τ * cexp (2 * π * I * τ * (-1 / 60)) * n77_u3_th4 (qOf τ) * n77_u1_G (qOf τ)

/-- `T₃,₁ = −η(τ)³/η(2τ) q^{11/60} ϑ₄(q) H(q)`. -/
def n77_u5_T31 (τ : ℂ) : ℂ :=
  -(n77_u5_pre τ * cexp (2 * π * I * τ * (11 / 60)) * n77_u3_th4 (qOf τ) * n77_u1_H (qOf τ))

/-- `R_s = Σ_{n∈ℤ} (10n + s) q^{(10n+s)²/40}`. -/
def n77_u5_R (s : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, ((10 * n + s : ℤ) : ℂ) * cexp (2 * π * I * τ * ((10 * n + s : ℤ) : ℂ) ^ 2 / 40)

variable {τ : ℂ}

/-! ### Signed theta series as `q`-series -/

lemma n77_u5_term (K M : ℕ) (hK : 0 < K) (ν n e : ℤ)
    (h : (M : ℤ) * (K * n + ν) ^ 2 = 2 * K * e + M * ν ^ 2) (τ : ℂ) :
    cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * (M * τ) / K) =
      cexp (π * I * ((M * ν ^ 2 : ℤ) : ℂ) * τ / K) * qOf τ ^ e := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h' : (M : ℂ) * ((K * n + ν : ℤ) : ℂ) ^ 2 = 2 * K * e + M * ν ^ 2 := by
    exact_mod_cast h
  rw [qOf_zpow, ← Complex.exp_add]
  congr 1
  field_simp
  push_cast at h' ⊢
  linear_combination τ * h'

lemma n77_u5_im2 (hτ : 0 < τ.im) (M : ℕ) (hM : 0 < M) : 0 < ((M : ℂ) * τ).im := by
  simpa using mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) hτ

/-- `ϑ₄(q) = S_{1,0}(2τ)`. -/
lemma n77_u5_th4_eq (τ : ℂ) : n77_u3_th4 (qOf τ) = signedTheta 1 0 (2 * τ) := by
  rw [n77_u3_th4, signedTheta]
  refine tsum_congr fun n ↦ ?_
  rw [show ((2 : ℂ) * τ) = ((2 : ℕ) : ℂ) * τ by norm_num,
    n77_u5_term 1 2 one_pos 0 n (n ^ 2) (by ring) τ]
  simp

/-- `S_{4,−1}(τ) = q^{1/8} Σ(−1)ˢq^{2s²+s}`. -/
lemma n77_u5_S4_eq (τ : ℂ) :
    signedTheta 4 (-1) τ = cexp (π * I * τ / 4) * n77_u4_C (qOf τ) := by
  rw [signedTheta, n77_u4_C, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have := n77_u5_term 4 1 (by norm_num) (-1) (-n) (2 * n ^ 2 + n) (by ring) τ
  rw [Nat.cast_one, one_mul] at this
  rw [Equiv.neg_apply, this, n77_u4_negpow (m := -n) (m' := n) (by omega)]
  push_cast
  ring_nf

/-- `S_{10,ν}(2τ) = q^{ν²/10} Σ(−1)ⁿ(q⁴)^{n(5n+ν)/2}` for `ν = 2r − 1`. -/
lemma n77_u5_S10_eq (r : ℤ) (τ : ℂ) :
    signedTheta 10 (2 * r - 1) (2 * τ) = cexp (π * I * ((2 * (2 * r - 1) ^ 2 : ℤ) : ℂ) * τ / 10) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * (qOf τ ^ 4) ^ (n * (5 * n + (2 * r - 1)) / 2) := by
  rw [signedTheta, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := n77_u4_even_five n r
  have hm' : n * (5 * n + (2 * r - 1)) / 2 = m := by
    rw [show n * (5 * n + (2 * r - 1)) = m + m by rw [← hm]; ring]; omega
  have := n77_u5_term 10 2 (by norm_num) (2 * r - 1) n (4 * m)
    (by linear_combination (40 : ℤ) * hm) τ
  rw [show ((2 : ℂ) * τ) = ((2 : ℕ) : ℂ) * τ by norm_num, this, hm', n77_u4_pz]
  push_cast
  ring_nf

lemma n77_u5_term' (K : ℕ) (hK : 0 < K) (ν n e p : ℤ) (h : (K * n + ν) ^ 2 = 2 * K * e + p)
    (τ : ℂ) : cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * τ / K) =
      cexp (π * I * (p : ℂ) * τ / K) * qOf τ ^ e := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h' : ((K * n + ν : ℤ) : ℂ) ^ 2 = 2 * K * e + p := by exact_mod_cast h
  rw [qOf_zpow, ← Complex.exp_add]
  congr 1
  field_simp
  push_cast at h' ⊢
  linear_combination τ * h'

lemma n77_u5_summable_S {K : ℕ} (hK : 0 < K) (ν : ℤ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * τ / K))
      (signedTheta K ν τ) :=
  (hasSum_signedTheta hK ν hτ).summable.hasSum

/-- `S_{20,1}(τ) + S_{20,11}(τ) = q^{1/40} Σ(−1)ⁿ(−q)^{n(5n+1)/2}`. -/
lemma n77_u5_S20a_eq (hτ : 0 < τ.im) :
    signedTheta 20 1 τ + signedTheta 20 11 τ = cexp (π * I * τ / 20) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * (-qOf τ) ^ (n * (5 * n + 1) / 2) := by
  rw [← tsum_mul_left]
  refine (QSeries.Identities.HasSum.int_even_odd ?_ ?_).tsum_eq.symm
  · refine (n77_u5_summable_S (by norm_num) 1 hτ).congr_fun fun k ↦ ?_
    rw [n77_u5_term' 20 (by norm_num) 1 k (10 * k ^ 2 + k) 1 (by ring) τ,
      show 2 * k * (5 * (2 * k) + 1) / 2 = 10 * k ^ 2 + k by
        rw [show 2 * k * (5 * (2 * k) + 1) = 2 * (10 * k ^ 2 + k) by ring]; omega,
      n77_u4_negq_zpow (q := qOf τ), n77_u4_negpow (m := 10 * k ^ 2 + k) (m' := k) (by
        have : (10 * k ^ 2 + k) = 2 * (5 * k ^ 2) + k := by ring
        omega),
      zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
    push_cast; ring
  · refine (n77_u5_summable_S (by norm_num) 11 hτ).congr_fun fun k ↦ ?_
    rw [n77_u5_term' 20 (by norm_num) 11 k (10 * k ^ 2 + 11 * k + 3) 1 (by ring) τ,
      show (2 * k + 1) * (5 * (2 * k + 1) + 1) / 2 = 10 * k ^ 2 + 11 * k + 3 by
        rw [show (2 * k + 1) * (5 * (2 * k + 1) + 1) = 2 * (10 * k ^ 2 + 11 * k + 3) by ring]
        omega,
      n77_u4_negq_zpow (q := qOf τ), n77_u4_negpow (m := 10 * k ^ 2 + 11 * k + 3) (m' := k + 1) (by
        have : (10 * k ^ 2 + 11 * k + 3) = 2 * (5 * k ^ 2 + 5 * k + 1) + (k + 1) := by ring
        omega),
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul,
      show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
    push_cast; ring

/-- `S_{20,3}(τ) − S_{20,13}(τ) = q^{9/40} Σ(−1)ⁿ(−q)^{n(5n+3)/2}`. -/
lemma n77_u5_S20b_eq (hτ : 0 < τ.im) :
    signedTheta 20 3 τ - signedTheta 20 13 τ = cexp (π * I * 9 * τ / 20) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * (-qOf τ) ^ (n * (5 * n + 3) / 2) := by
  rw [← tsum_mul_left, sub_eq_add_neg]
  refine (QSeries.Identities.HasSum.int_even_odd ?_ ?_).tsum_eq.symm
  · refine (n77_u5_summable_S (by norm_num) 3 hτ).congr_fun fun k ↦ ?_
    rw [n77_u5_term' 20 (by norm_num) 3 k (10 * k ^ 2 + 3 * k) 9 (by ring) τ,
      show 2 * k * (5 * (2 * k) + 3) / 2 = 10 * k ^ 2 + 3 * k by
        rw [show 2 * k * (5 * (2 * k) + 3) = 2 * (10 * k ^ 2 + 3 * k) by ring]; omega,
      n77_u4_negq_zpow (q := qOf τ), n77_u4_negpow (m := 10 * k ^ 2 + 3 * k) (m' := k) (by
        have : (10 * k ^ 2 + 3 * k) = 2 * (5 * k ^ 2 + k) + k := by ring
        omega),
      zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
    push_cast; ring
  · refine (n77_u5_summable_S (by norm_num) 13 hτ).neg.congr_fun fun k ↦ ?_
    rw [n77_u5_term' 20 (by norm_num) 13 k (10 * k ^ 2 + 13 * k + 4) 9 (by ring) τ,
      show (2 * k + 1) * (5 * (2 * k + 1) + 3) / 2 = 10 * k ^ 2 + 13 * k + 4 by
        rw [show (2 * k + 1) * (5 * (2 * k + 1) + 3) = 2 * (10 * k ^ 2 + 13 * k + 4) by ring]
        omega,
      n77_u4_negq_zpow (q := qOf τ), n77_u4_negpow (m := 10 * k ^ 2 + 13 * k + 4) (m' := k) (by
        have : (10 * k ^ 2 + 13 * k + 4) = 2 * (5 * k ^ 2 + 6 * k + 2) + k := by ring
        omega),
      zpow_add₀ (by norm_num), zpow_mul,
      show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
    push_cast; ring

/-! ### Products -/

lemma n77_u5_q (hτ : 0 < τ.im) : qOf τ ≠ 0 ∧ ‖qOf τ‖ < 1 :=
  ⟨qOf_ne_zero τ, norm_qOf_lt_one hτ⟩

/-- `η(τ)³/η(2τ) = q^{1/24}(q; q)_∞³/(q²; q²)_∞`. -/
lemma n77_u5_pre_eq (hτ : 0 < τ.im) :
    n77_u5_pre τ = cexp (2 * π * I * τ / 24) * (qOf τ; qOf τ)_∞ ^ 3 /
      (qOf τ ^ 2; qOf τ ^ 2)_∞ := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have hq := norm_qOf_lt_one hτ
  have hP2 : (qOf τ ^ 2; qOf τ ^ 2)_∞ ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hq 2 (by norm_num))
      (n77_u4_norm_pow_lt hq 2 (by norm_num))
  rw [n77_u5_pre, eta_eq_qPochhammerInf hτ, eta_eq_qPochhammerInf h2,
    show qOf (2 * τ) = qOf τ ^ 2 by rw [qOf_pow]; norm_num]
  have hE : cexp (2 * π * I * (2 * τ) / 24) = cexp (2 * π * I * τ / 24) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hE]
  field_simp

lemma n77_u5_th4_two (τ : ℂ) : signedTheta 1 0 (4 * τ) = n77_u3_th4 (qOf τ ^ 2) := by
  rw [show (4 : ℂ) * τ = 2 * (2 * τ) by ring, ← n77_u5_th4_eq (2 * τ), qOf_pow]; norm_num

/-- The product identity behind `W₁,₁` and `W₃,₁`:
`q^{1/24}(q;q)³/(q²;q²) · (q²;q²)(−q;q²)² = ϑ₄(q)ϑ₄(q²)(−q;−q)_∞ q^{1/24}`. -/
lemma n77_u5_prodA (hτ : 0 < τ.im) :
    n77_u5_pre τ * n77_u1_th3 (qOf τ) =
      n77_u3_th4 (qOf τ) * n77_u3_th4 (qOf τ ^ 2) * (-qOf τ; -qOf τ)_∞ *
        cexp (2 * π * I * τ / 24) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  set q := qOf τ with hqdef
  have hq2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hPN := qPochhammerInf_mul_neg_an q hq
  have hN := qPochhammerInf_split_an (-q) hq
  have hNqq := qPochhammerInf_split_an (-q) hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring] at hNqq
  rw [show -q * q = -q ^ 2 by ring] at hN
  have hP : (q; q)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hq hq
  have hA : (-q; q ^ 2)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hnq hq2
  have hB : (-q ^ 2; q ^ 2)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt (by rwa [norm_neg]) hq2
  rw [n77_u5_pre_eq hτ, n77_u4_th3_eq hq0 hq, n77_u3_th4_eq hq, n77_u3_th4_eq hq2, hNqq, ← hPN,
    hN]
  field_simp
  ring

/-- The product identity behind `W₁,₂` and `W₃,₂`:
`q^{1/24}(q;q)³/(q²;q²) · ψ(q²) = ϑ₄(q)(q⁴;q⁴)²(q;q²)q^{1/24}`. -/
lemma n77_u5_prodB (hτ : 0 < τ.im) :
    n77_u5_pre τ * n77_u1_psi (qOf τ ^ 2) =
      n77_u3_th4 (qOf τ) * (qOf τ ^ 4; qOf τ ^ 4)_∞ ^ 2 * (qOf τ; qOf τ ^ 2)_∞ *
        cexp (2 * π * I * τ / 24) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  set q := qOf τ with hqdef
  have hq2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have hPN := qPochhammerInf_mul_neg_an q hq
  have hP4 := qPochhammerInf_mul_neg_an (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hP4
  have hS := qPochhammerInf_split_an q hq
  rw [show q * q = q ^ 2 by ring] at hS
  have hP : (q; q)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hq hq
  have hN : (-q; q)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt (by rwa [norm_neg]) hq
  have hB : (-q ^ 2; q ^ 2)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt (by rwa [norm_neg]) hq2
  have hEul : (q; q ^ 2)_∞ = ((-q; q)_∞)⁻¹ := by
    rw [← hPN] at hS
    have h1 : (q; q)_∞ * ((q; q ^ 2)_∞ * (-q; q)_∞ - 1) = 0 := by linear_combination -hS
    have h2 := (mul_eq_zero.1 h1).resolve_left hP
    field_simp
    linear_combination h2
  rw [n77_u5_pre_eq hτ, n77_u4_psi_eq hq0 hq, n77_u3_th4_eq hq, ← hP4, ← hPN, hEul]
  field_simp
  ring

lemma n77_u5_AG_neg (hτ : 0 < τ.im) : ∑' n : ℤ, (-1 : ℂ) ^ n * (-qOf τ) ^ (n * (5 * n + 1) / 2) =
    (-qOf τ; -qOf τ)_∞ * n77_u1_G (-qOf τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  exact n77_u4_AG _ (neg_ne_zero.2 hq0) (by rwa [norm_neg])

lemma n77_u5_AH_neg (hτ : 0 < τ.im) : ∑' n : ℤ, (-1 : ℂ) ^ n * (-qOf τ) ^ (n * (5 * n + 3) / 2) =
    (-qOf τ; -qOf τ)_∞ * n77_u1_H (-qOf τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  exact n77_u4_AH _ (neg_ne_zero.2 hq0) (by rwa [norm_neg])

/-- **Theta form of `W₁,₁`**: `W₁,₁(τ) = ϑ₄(τ)ϑ₄(2τ)(S_{20,1}(τ) + S_{20,11}(τ))`. -/
theorem n77_u5_W11_eq (hτ : 0 < τ.im) : n77_u5_W11 τ =
    signedTheta 1 0 (2 * τ) * signedTheta 1 0 (4 * τ) *
      (signedTheta 20 1 τ + signedTheta 20 11 τ) := by
  rw [← n77_u5_th4_eq, n77_u5_th4_two, n77_u5_S20a_eq hτ, n77_u5_AG_neg hτ, n77_u5_W11,
    mul_assoc (n77_u5_pre τ), mul_comm (cexp _), ← mul_assoc, n77_u5_prodA hτ]
  have hE : cexp (π * I * τ / 20) =
      cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (-1 / 60)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hE]; ring

/-- **Theta form of `W₃,₁`**: `W₃,₁(τ) = ϑ₄(τ)ϑ₄(2τ)(S_{20,3}(τ) − S_{20,13}(τ))`. -/
theorem n77_u5_W31_eq (hτ : 0 < τ.im) : n77_u5_W31 τ =
    signedTheta 1 0 (2 * τ) * signedTheta 1 0 (4 * τ) *
      (signedTheta 20 3 τ - signedTheta 20 13 τ) := by
  rw [← n77_u5_th4_eq, n77_u5_th4_two, n77_u5_S20b_eq hτ, n77_u5_AH_neg hτ, n77_u5_W31,
    mul_assoc (n77_u5_pre τ), mul_comm (cexp _), ← mul_assoc, n77_u5_prodA hτ]
  have hE : cexp (π * I * 9 * τ / 20) =
      cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (11 / 60)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hE]; ring

/-- **Theta form of `W₁,₂`**: `W₁,₂(τ) = 2ϑ₄(τ)S_{4,−1}(τ)S_{10,3}(2τ)`. -/
theorem n77_u5_W12_eq (hτ : 0 < τ.im) : n77_u5_W12 τ =
    2 * signedTheta 1 0 (2 * τ) * signedTheta 4 (-1) τ * signedTheta 10 3 (2 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  have h10 := n77_u5_S10_eq 2 τ
  norm_num at h10
  rw [← n77_u5_th4_eq, n77_u5_S4_eq, n77_u4_C_eq hq0 hq, h10,
    n77_u4_AH _ (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num)), n77_u5_W12]
  have hB := n77_u5_prodB hτ
  have hE : cexp (π * I * τ / 4) * cexp (π * I * 18 * τ / 10) =
      cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (59 / 60)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (2 * cexp (2 * π * I * τ * (59 / 60)) * n77_u1_H (qOf τ ^ 4)) * hB -
    (2 * n77_u3_th4 (qOf τ) * (qOf τ ^ 4; qOf τ ^ 4)_∞ ^ 2 * (qOf τ; qOf τ ^ 2)_∞ *
      n77_u1_H (qOf τ ^ 4)) * hE

/-- **Theta form of `W₃,₂`**: `W₃,₂(τ) = 2ϑ₄(τ)S_{4,−1}(τ)S_{10,1}(2τ)`. -/
theorem n77_u5_W32_eq (hτ : 0 < τ.im) : n77_u5_W32 τ =
    2 * signedTheta 1 0 (2 * τ) * signedTheta 4 (-1) τ * signedTheta 10 1 (2 * τ) := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  have h10 := n77_u5_S10_eq 1 τ
  norm_num at h10
  rw [← n77_u5_th4_eq, n77_u5_S4_eq, n77_u4_C_eq hq0 hq, h10,
    n77_u4_AG _ (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num)), n77_u5_W32]
  have hB := n77_u5_prodB hτ
  have hE : cexp (π * I * τ / 4) * cexp (π * I * 2 * τ / 10) =
      cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (11 / 60)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (2 * cexp (2 * π * I * τ * (11 / 60)) * n77_u1_G (qOf τ ^ 4)) * hB -
    (2 * n77_u3_th4 (qOf τ) * (qOf τ ^ 4; qOf τ ^ 4)_∞ ^ 2 * (qOf τ; qOf τ ^ 2)_∞ *
      n77_u1_G (qOf τ ^ 4)) * hE

/-! ### `R_s` and `T_{s,1}` through Theorem 324 -/

lemma n77_u5_R_series (s : ℤ) (hs : Odd s) (τ : ℂ) : n77_u5_R s τ =
    cexp (2 * π * I * τ * s ^ 2 / 40) *
      ∑' n : ℤ, ((10 * n + s : ℤ) : ℂ) * qOf τ ^ (n * (5 * n + s) / 2) := by
  rw [n77_u5_R, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨r, hr⟩ := hs
  obtain ⟨m, hm⟩ := n77_u4_even_five n (r + 1)
  have hm' : n * (5 * n + s) / 2 = m := by
    rw [show n * (5 * n + s) = m + m by rw [← hm, hr]; ring]; omega
  have hm2 : ((n : ℂ) * (5 * n + s)) = 2 * m := by
    have : n * (5 * n + s) = 2 * m := by rw [hr]; linear_combination hm
    exact_mod_cast this
  rw [hm', qOf_zpow, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (π * I * τ) * hm2

lemma n77_u5_pre_mul (hτ : 0 < τ.im) (s : ℤ) (hs : Odd s) (B : ℂ)
    (hB : B = (qOf τ ^ 2; qOf τ ^ 2)_∞ / (qOf τ; qOf τ)_∞ ^ 3 *
      ∑' n : ℤ, ((10 * n + s : ℤ) : ℂ) * qOf τ ^ (n * (5 * n + s) / 2)) :
    n77_u5_R s τ = n77_u5_pre τ * cexp (2 * π * I * τ * (s ^ 2 / 40 - 1 / 24)) * B := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  have hP : (qOf τ; qOf τ)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hq hq
  have hP2 : (qOf τ ^ 2; qOf τ ^ 2)_∞ ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hq 2 (by norm_num))
      (n77_u4_norm_pow_lt hq 2 (by norm_num))
  rw [n77_u5_R_series s hs, hB, n77_u5_pre_eq hτ]
  have hE : cexp (2 * π * I * τ * s ^ 2 / 40) =
      cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (s ^ 2 / 40 - 1 / 24)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hE]
  field_simp

/-- `R₁ = W₁,₁ + W₁,₂` (`v282` Theorem 324). -/
theorem n77_u5_R1_eq (hτ : 0 < τ.im) : n77_u5_R 1 τ = n77_u5_W11 τ + n77_u5_W12 τ := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨-, b1, -, -, -, -⟩ := n77_u4_thm324 hq0 hq
  obtain ⟨-, b2, -, -⟩ := n77_u1_thm323_2 hq0 hq
  rw [n77_u5_pre_mul hτ 1 odd_one _ (by rw [← b1]), b2, n77_u5_W11,
    n77_u5_W12]
  have h1 : cexp (2 * π * I * τ * ((1 : ℤ) ^ 2 / 40 - 1 / 24)) =
      cexp (2 * π * I * τ * (-1 / 60)) := by congr 1; push_cast; ring
  have h2 : cexp (2 * π * I * τ * ((1 : ℤ) ^ 2 / 40 - 1 / 24)) * qOf τ =
      cexp (2 * π * I * τ * (59 / 60)) := by
    rw [qOf, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← h2, h1]
  ring

/-- `R₃ = W₃,₁ + W₃,₂` (`v282` Theorem 324). -/
theorem n77_u5_R3_eq (hτ : 0 < τ.im) : n77_u5_R 3 τ = n77_u5_W31 τ + n77_u5_W32 τ := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨-, -, -, b1, -, -⟩ := n77_u4_thm324 hq0 hq
  obtain ⟨-, -, -, b2⟩ := n77_u1_thm323_2 hq0 hq
  rw [n77_u5_pre_mul hτ 3 (by decide) _ (by rw [← b1]), b2, n77_u5_W31,
    n77_u5_W32]
  have h1 : cexp (2 * π * I * τ * ((3 : ℤ) ^ 2 / 40 - 1 / 24)) =
      cexp (2 * π * I * τ * (11 / 60)) := by congr 1; push_cast; ring
  rw [h1]
  ring

/-- `T₁,₁ = W₁,₁ − W₁,₂` (the first Bajpai bridge identity, `v282` Theorem 324). -/
theorem n77_u5_T11_eq (hτ : 0 < τ.im) : n77_u5_T11 τ = n77_u5_W11 τ - n77_u5_W12 τ := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨-, -, -, -, b1, -⟩ := n77_u4_thm324 hq0 hq
  have h2 : cexp (2 * π * I * τ * (-1 / 60)) * qOf τ = cexp (2 * π * I * τ * (59 / 60)) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  rw [n77_u5_T11, n77_u5_W11, n77_u5_W12, ← h2]
  linear_combination (-(n77_u5_pre τ * cexp (2 * π * I * τ * (-1 / 60)))) * b1

/-- `T₃,₁ = W₃,₁ − W₃,₂` (the second Bajpai bridge identity, `v282` Theorem 324). -/
theorem n77_u5_T31_eq (hτ : 0 < τ.im) : n77_u5_T31 τ = n77_u5_W31 τ - n77_u5_W32 τ := by
  obtain ⟨hq0, hq⟩ := n77_u5_q hτ
  obtain ⟨-, -, -, -, -, b1⟩ := n77_u4_thm324 hq0 hq
  rw [n77_u5_T31, n77_u5_W31, n77_u5_W32]
  linear_combination (-(n77_u5_pre τ * cexp (2 * π * I * τ * (11 / 60)))) * b1

end MockTheta.N77
