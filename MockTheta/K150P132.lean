module

public import MockTheta.K145T142b
public import MockTheta.LemmaP83
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# v150 Lemmas P132 and P133: the theta coefficients `T_ε(m)`

In the base `t = X` with `Q = t⁶⁰` (all exponents of the text are in `ℤ/60`):
`τ(N) = (−1)^{⌊N/3⌋}Q^{N(N+2)/6}` (`0` for `N ≡ 2 mod 3`), `T_ε(m) = Σ_{N ≡ m+ε} Q^{(N−m)²/4}τ(N)`,
`ϑ_c = Σ_i Q^{(30i+c)²/60}`, and `T₁, …, T₄` the theta series of Theorem 118 at `Q = t⁶⁰`, the
images of `Tser a` (base `Q = X`) under `X ↦ X⁶⁰` (`QSeries.Identities.expandL`).
-/

open Finset Filter Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K150

open MockTheta.V104 MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-- `ϑ_c = Σ_{i∈ℤ} t^{(30i+c)²}`. -/
noncomputable def kf_ϑ (c : ℤ) : K⸨X⸩ := ∑' i : ℤ, (pp : K⸨X⸩) ^ ((30 * i + c) ^ 2)

lemma kf_summ_ϑ (c : ℤ) : Summable (fun i : ℤ ↦ (pp : K⸨X⸩) ^ ((30 * i + c) ^ 2)) :=
  (kf_summ (K := K) (a := 900) (b := 60 * c) (c := c ^ 2) (by norm_num)).congr fun i ↦ by ring_nf

lemma kf_ϑ_congr {c c' : ℤ} (h : c ≡ c' [ZMOD 30]) : kf_ϑ (K := K) c = kf_ϑ c' := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h.symm)
  rw [kf_ϑ, kf_ϑ, ← (Equiv.subRight k).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 1
  rw [show c = c' + 30 * k by omega]
  ring

lemma kf_ϑ_neg (c : ℤ) : kf_ϑ (K := K) (-c) = kf_ϑ c := by
  rw [kf_ϑ, kf_ϑ, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  simp only [Equiv.neg_apply]
  congr 1
  ring

lemma kf_ϑ_negc {c c' : ℤ} (h : c ≡ -c' [ZMOD 30]) : kf_ϑ (K := K) c = kf_ϑ c' := by
  rw [kf_ϑ_congr h, kf_ϑ_neg]

/-- `τ(N) = (−1)^{⌊N/3⌋}Q^{N(N+2)/6}` for `N ≢ 2 mod 3`, else `0`, with `Q = t⁶⁰`. -/
noncomputable def kf_τ (N : ℤ) : K⸨X⸩ :=
  if N % 3 = 2 then 0 else (-1 : K⸨X⸩) ^ (N / 3) * (pp : K⸨X⸩) ^ (10 * N * (N + 2))

/-- `T_ε(m) = Σ_{N ≡ m+ε mod 2} Q^{(N−m)²/4}·τ(N)`, `Q = t⁶⁰`. -/
noncomputable def kf_T (ε m : ℤ) : K⸨X⸩ :=
  ∑' N : ℤ, if (N - m - ε) % 2 = 0 then (pp : K⸨X⸩) ^ (15 * (N - m) ^ 2) * kf_τ N else 0

lemma kf_negone_two (k : ℤ) : (-1 : K⸨X⸩) ^ (2 * k) = 1 := by
  rw [zpow_mul]; simp

/-- The class `N = 6i + r` of `T_ε(m)`. -/
lemma kf_T_class (ε m : ℤ) (r : ℕ) (_hr : r < 6) :
    HasSum (fun i : ℤ ↦ (fun N : ℤ ↦ if (N - m - ε) % 2 = 0 then
        (pp : K⸨X⸩) ^ (15 * (N - m) ^ 2) * kf_τ N else 0) (6 * i + r))
      (if ((r : ℤ) - m - ε) % 2 = 0 ∧ (r : ℤ) % 3 ≠ 2 then
        (-1 : K⸨X⸩) ^ ((r : ℤ) / 3) * ((pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) *
          kf_ϑ (5 * r - 3 * m + 2)) else 0) := by
  split_ifs with h
  · have e : ∀ i : ℤ, (fun N : ℤ ↦ if (N - m - ε) % 2 = 0 then
        (pp : K⸨X⸩) ^ (15 * (N - m) ^ 2) * kf_τ N else 0) (6 * i + r) =
        (-1 : K⸨X⸩) ^ ((r : ℤ) / 3) * ((pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) *
          (pp : K⸨X⸩) ^ ((30 * i + (5 * r - 3 * m + 2)) ^ 2)) := by
      intro i
      simp only
      rw [ite_eq_left (by omega), kf_τ, ite_eq_right (by omega),
        show (6 * i + r) / 3 = 2 * i + (r : ℤ) / 3 by omega, zpow_add₀ (by norm_num),
        kf_negone_two, one_mul, mul_left_comm, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
      congr 2
      ring
    refine (HasSum.mul_left _ (HasSum.mul_left _ (kf_summ_ϑ (K := K) _).hasSum)).congr_fun ?_
    exact fun i ↦ e i
  · convert hasSum_zero with i
    simp only
    split_ifs with h1
    · rw [kf_τ, ite_eq_left (by omega), mul_zero]
    · rfl

/-- `T_ε(m) = Q^{m(m+2)/10 − 1/15}·Σ_r ±ϑ_{5r−3m+2}` over the classes `N ≡ r mod 6`. -/
lemma kf_T_sum (ε m : ℤ) : kf_T (K := K) ε m = ∑ r ∈ range 6,
    (if ((r : ℤ) - m - ε) % 2 = 0 ∧ (r : ℤ) % 3 ≠ 2 then
      (-1 : K⸨X⸩) ^ ((r : ℤ) / 3) * ((pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) *
        kf_ϑ (5 * r - 3 * m + 2)) else 0) := by
  set g : ℤ → K⸨X⸩ := fun N ↦ if (N - m - ε) % 2 = 0 then
    (pp : K⸨X⸩) ^ (15 * (N - m) ^ 2) * kf_τ N else 0
  have hr : ∀ r ∈ range 6, HasSum (fun N : ℤ ↦ if N % 6 = (r : ℤ) then g N else 0)
      (if ((r : ℤ) - m - ε) % 2 = 0 ∧ (r : ℤ) % 3 ≠ 2 then
        (-1 : K⸨X⸩) ^ ((r : ℤ) / 3) * ((pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) *
          kf_ϑ (5 * r - 3 * m + 2)) else 0) := by
    intro r hr
    have hr6 := mem_range.1 hr
    have hinj : Injective (fun i : ℤ ↦ 6 * i + r) := fun a b h ↦ by simp only at h; omega
    refine (hinj.hasSum_iff ?_).1 ?_
    · intro N hN
      rw [ite_eq_right]
      rintro hN6
      exact hN ⟨N / 6, by simp only; omega⟩
    · convert kf_T_class (K := K) ε m r hr6 using 1
      funext i
      simp only [comp_apply]
      rw [ite_eq_left (by omega)]
  have H := hasSum_sum hr
  have H' : HasSum g _ := H.congr_fun fun N : ℤ ↦ by
    rw [Finset.sum_eq_single_of_mem (N % 6).toNat (mem_range.2 (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb
      rw [ite_eq_right (by omega)]
  exact H'.tsum_eq

/-- `T_ε(m) = Q^{m(m+2)/10 − 1/15}(ϑ_{2−3m} − ϑ_{22−3m})` for `m + ε` even and
`Q^{m(m+2)/10 − 1/15}(ϑ_{7−3m} − ϑ_{17−3m})` for `m + ε` odd. -/
lemma kf_T_eq (ε m : ℤ) : kf_T (K := K) ε m = (pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) *
    (if (m + ε) % 2 = 0 then kf_ϑ (2 - 3 * m) - kf_ϑ (22 - 3 * m)
      else kf_ϑ (7 - 3 * m) - kf_ϑ (17 - 3 * m)) := by
  rw [kf_T_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one]
  by_cases h : (m + ε) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by norm_num⟩, ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨by omega, by norm_num⟩, ite_eq_right (by omega)]
    norm_num
    ring_nf
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_left ⟨by omega, by norm_num⟩,
      ite_eq_right (by omega),
      ite_eq_left ⟨by omega, by norm_num⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
    ring_nf

/-- `X ↦ X⁶⁰`, so that `Q = X` becomes `Q = t⁶⁰`. -/
local notation "σ" => expandL (K := K) 60

lemma kf_σ_pp : σ (pp : K⸨X⸩) = pp ^ 60 := expandL_X

lemma kf_σ_zpow (z : ℤ) : σ ((pp : K⸨X⸩) ^ z) = pp ^ (60 * z) := by
  rw [map_zpow₀, kf_σ_pp, ← zpow_natCast, ← zpow_mul]
  norm_num

/-- `T_a` of Theorem 118 at `Q = t⁶⁰`. -/
noncomputable def kf_R (a : ℤ) : K⸨X⸩ := σ (Tser a)

lemma kf_summ_Tt (a : ℤ) : Summable (Tt (K := K) a) :=
  ((kf_summ (K := K) (a := 15) (b := 5 - 3 * a) (c := 0) (by norm_num)).sub
    (kf_summ (K := K) (a := 15) (b := 5 + 3 * a) (c := a) (by norm_num))).congr fun n ↦ by
      rw [Tt]; ring_nf

/-- `T_a(t⁶⁰) = t^{−(5−3a)²}(ϑ_{5−3a} − ϑ_{5+3a})`. -/
lemma kf_R_eq (a : ℤ) : kf_R (K := K) a =
    (pp : K⸨X⸩) ^ (-(5 - 3 * a) ^ 2) * (kf_ϑ (5 - 3 * a) - kf_ϑ (5 + 3 * a)) := by
  have h1 : kf_R (K := K) a = ∑' n, σ (Tt a n) := by
    rw [kf_R, Tser]
    exact expandL_tsum (kf_summ_Tt a)
  have h2 := (kf_summ_ϑ (K := K) (5 - 3 * a)).tsum_sub (kf_summ_ϑ (K := K) (5 + 3 * a))
  rw [h1, kf_ϑ, kf_ϑ, ← h2, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Tt, map_sub, kf_σ_zpow, kf_σ_zpow, mul_sub, ← zpow_add₀ pp_ne_zero,
    ← zpow_add₀ pp_ne_zero]
  congr 2 <;> ring

/-- `ϑ_c = ϑ_d` when `c ≡ ±d mod 30`. -/
lemma kf_ϑ_eval (c d : ℤ) (h : (c - d) % 30 = 0 ∨ (c + d) % 30 = 0) :
    kf_ϑ (K := K) c = kf_ϑ d := by
  rcases h with h | h
  · exact kf_ϑ_congr (by unfold Int.ModEq; omega)
  · exact kf_ϑ_negc (by unfold Int.ModEq; omega)

lemma kf_R1 : kf_R (K := K) 1 = (pp : K⸨X⸩) ^ (-4 : ℤ) * (kf_ϑ 2 - kf_ϑ 8) := by
  rw [kf_R_eq]; norm_num

lemma kf_R2 : kf_R (K := K) 2 = (pp : K⸨X⸩) ^ (-1 : ℤ) * (kf_ϑ 1 - kf_ϑ 11) := by
  rw [kf_R_eq, kf_ϑ_eval (5 - 3 * 2) 1 (by norm_num)]; norm_num

lemma kf_R3 : kf_R (K := K) 3 = (pp : K⸨X⸩) ^ (-16 : ℤ) * (kf_ϑ 4 - kf_ϑ 14) := by
  rw [kf_R_eq, kf_ϑ_eval (5 - 3 * 3) 4 (by norm_num)]; norm_num

lemma kf_R4 : kf_R (K := K) 4 = (pp : K⸨X⸩) ^ (-49 : ℤ) * (kf_ϑ 7 - kf_ϑ 13) := by
  rw [kf_R_eq, kf_ϑ_eval (5 - 3 * 4) 7 (by norm_num), kf_ϑ_eval (5 + 3 * 4) 13 (by norm_num)]
  norm_num

lemma kf_pow_split (m : ℤ) : (pp : K⸨X⸩) ^ (6 * m * (m + 2) - 4) =
    (pp : K⸨X⸩) ^ (6 * m * (m + 2)) * (pp : K⸨X⸩) ^ (-4 : ℤ) := by
  rw [← zpow_add₀ pp_ne_zero]; ring_nf

/-- The value of `(T₀(m), Q^{1/4}T₁(m))` in Lemma P132. -/
noncomputable def kf_P132 (m : ℤ) : K⸨X⸩ × K⸨X⸩ :=
  if m % 5 = 0 ∨ m % 5 = 3 then (kf_R 1, (pp : K⸨X⸩) ^ (60 : ℤ) * kf_R 4)
  else if m % 5 = 1 ∨ m % 5 = 2 then
    ((pp : K⸨X⸩) ^ (12 : ℤ) * kf_R 3, (pp : K⸨X⸩) ^ (12 : ℤ) * kf_R 2)
  else (0, 0)

lemma kf_P132_case (m : ℤ) (ρ : ℤ) (hρ : m % 10 = ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 10) :
    kf_T (K := K) 0 m = (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2)) *
        (kf_P132 m).1 ∧
      (pp : K⸨X⸩) ^ (15 : ℤ) * kf_T 1 m =
        (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2)) * (kf_P132 m).2 := by
  have hp := pp_ne_zero (K := K)
  rw [kf_T_eq, kf_T_eq, kf_P132]
  interval_cases ρ
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (0 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 0 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_left (show (m + 0) % 2 = 0 by omega),
      ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
      kf_ϑ_eval (2 - 3 * m) 2 (by omega), kf_ϑ_eval (22 - 3 * m) 8 (by omega),
      kf_ϑ_eval (7 - 3 * m) 7 (by omega), kf_ϑ_eval (17 - 3 * m) 13 (by omega),
      kf_pow_split]
    rw [ite_eq_left (show m % 5 = 0 ∨ m % 5 = 3 by omega)]
    rw [kf_R1, kf_R4]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (0 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 0 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_right (show ¬((m + 0) % 2 = 0) by omega),
      ite_eq_left (show (m + 1) % 2 = 0 by omega),
      kf_ϑ_eval (7 - 3 * m) 4 (by omega), kf_ϑ_eval (17 - 3 * m) 14 (by omega),
      kf_ϑ_eval (2 - 3 * m) 1 (by omega), kf_ϑ_eval (22 - 3 * m) 11 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_left (show m % 5 = 1 ∨ m % 5 = 2 by omega)]
    rw [kf_R3, kf_R2]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (0 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 0 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_left (show (m + 0) % 2 = 0 by omega),
      ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
      kf_ϑ_eval (2 - 3 * m) 4 (by omega), kf_ϑ_eval (22 - 3 * m) 14 (by omega),
      kf_ϑ_eval (7 - 3 * m) 1 (by omega), kf_ϑ_eval (17 - 3 * m) 11 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_left (show m % 5 = 1 ∨ m % 5 = 2 by omega)]
    rw [kf_R3, kf_R2]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (0 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 0 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_right (show ¬((m + 0) % 2 = 0) by omega),
      ite_eq_left (show (m + 1) % 2 = 0 by omega),
      kf_ϑ_eval (7 - 3 * m) 2 (by omega), kf_ϑ_eval (17 - 3 * m) 8 (by omega),
      kf_ϑ_eval (2 - 3 * m) 7 (by omega), kf_ϑ_eval (22 - 3 * m) 13 (by omega),
      kf_pow_split]
    rw [ite_eq_left (show m % 5 = 0 ∨ m % 5 = 3 by omega)]
    rw [kf_R1, kf_R4]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (0 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 0 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_left (show (m + 0) % 2 = 0 by omega),
      ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
      kf_ϑ_eval (2 - 3 * m) 10 (by omega), kf_ϑ_eval (22 - 3 * m) 10 (by omega),
      kf_ϑ_eval (7 - 3 * m) 5 (by omega), kf_ϑ_eval (17 - 3 * m) 5 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_right (show ¬(m % 5 = 1 ∨ m % 5 = 2) by omega)]
    simp
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (1 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 1 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_right (show ¬((m + 0) % 2 = 0) by omega),
      ite_eq_left (show (m + 1) % 2 = 0 by omega),
      kf_ϑ_eval (7 - 3 * m) 8 (by omega), kf_ϑ_eval (17 - 3 * m) 2 (by omega),
      kf_ϑ_eval (2 - 3 * m) 13 (by omega), kf_ϑ_eval (22 - 3 * m) 7 (by omega),
      kf_pow_split]
    rw [ite_eq_left (show m % 5 = 0 ∨ m % 5 = 3 by omega)]
    rw [kf_R1, kf_R4]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp <;> ring
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (1 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 1 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_left (show (m + 0) % 2 = 0 by omega),
      ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
      kf_ϑ_eval (2 - 3 * m) 14 (by omega), kf_ϑ_eval (22 - 3 * m) 4 (by omega),
      kf_ϑ_eval (7 - 3 * m) 11 (by omega), kf_ϑ_eval (17 - 3 * m) 1 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_left (show m % 5 = 1 ∨ m % 5 = 2 by omega)]
    rw [kf_R3, kf_R2]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp <;> ring
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (1 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 1 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_right (show ¬((m + 0) % 2 = 0) by omega),
      ite_eq_left (show (m + 1) % 2 = 0 by omega),
      kf_ϑ_eval (7 - 3 * m) 14 (by omega), kf_ϑ_eval (17 - 3 * m) 4 (by omega),
      kf_ϑ_eval (2 - 3 * m) 11 (by omega), kf_ϑ_eval (22 - 3 * m) 1 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_left (show m % 5 = 1 ∨ m % 5 = 2 by omega)]
    rw [kf_R3, kf_R2]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp <;> ring
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (1 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 1 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_left (show (m + 0) % 2 = 0 by omega),
      ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
      kf_ϑ_eval (2 - 3 * m) 8 (by omega), kf_ϑ_eval (22 - 3 * m) 2 (by omega),
      kf_ϑ_eval (7 - 3 * m) 13 (by omega), kf_ϑ_eval (17 - 3 * m) 7 (by omega),
      kf_pow_split]
    rw [ite_eq_left (show m % 5 = 0 ∨ m % 5 = 3 by omega)]
    rw [kf_R1, kf_R4]
    simp only [zpow_neg, zpow_ofNat]
    constructor <;> field_simp <;> ring
  · have hs : (-1 : K⸨X⸩) ^ (m / 5) = (-1) ^ (1 : ℤ) := by
      rw [show m / 5 = 2 * (m / 10) + 1 by omega, zpow_add₀ (by norm_num), kf_negone_two,
        one_mul]
    rw [hs, ite_eq_right (show ¬((m + 0) % 2 = 0) by omega),
      ite_eq_left (show (m + 1) % 2 = 0 by omega),
      kf_ϑ_eval (7 - 3 * m) 10 (by omega), kf_ϑ_eval (17 - 3 * m) 10 (by omega),
      kf_ϑ_eval (2 - 3 * m) 5 (by omega), kf_ϑ_eval (22 - 3 * m) 5 (by omega),
      kf_pow_split]
    rw [ite_eq_right (show ¬(m % 5 = 0 ∨ m % 5 = 3) by omega),
        ite_eq_right (show ¬(m % 5 = 1 ∨ m % 5 = 2) by omega)]
    simp

/-- **Lemma P132** (v150): for every integer `m`, `(T₀(m), Q^{1/4}T₁(m))` equals
`(−1)^{⌊m/5⌋}Q^{m(m+2)/10}` times `(T₁, Q·T₄)` for `m ≡ 0, 3`, `Q^{1/5}(T₃, T₂)` for
`m ≡ 1, 2` and `(0, 0)` for `m ≡ 4 mod 5`.

Scope: the whole lemma, in the base `t = X` with `Q = t⁶⁰` (so `Q^{1/4} = t¹⁵`,
`Q^{m(m+2)/10} = t^{6m(m+2)}`, `Q^{1/5} = t¹²`), over any field; `τ`, `T_ε(m)` as in v150 §0
(`kf_τ`, `kf_T`) and `T₁, …, T₄` the theta series of Theorem 118 at `Q = t⁶⁰` (`kf_R a`, the
image of `Tser a` under `X ↦ X⁶⁰`). The value is `kf_P132 m`.

[formalises: v150 Lemma P132] -/
theorem lemmaP132 (m : ℤ) :
    kf_T (K := K) 0 m = (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2)) *
        (kf_P132 m).1 ∧
      (pp : K⸨X⸩) ^ (15 : ℤ) * kf_T 1 m =
        (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2)) * (kf_P132 m).2 :=
  kf_P132_case m (m % 10) rfl (by omega) (by omega)

/-- `(Q)∞` at `Q = t⁶⁰`: the image of `(X; X)_∞` under `X ↦ X⁶⁰`, which is `(t⁶⁰; t⁶⁰)_∞`. -/
noncomputable def kf_E : K⸨X⸩ := σ ((pp : K⸨X⸩); pp)_∞

lemma kf_E_eq : kf_E (K := K) = ((pp : K⸨X⸩) ^ 60; (pp : K⸨X⸩) ^ 60)_∞ := by
  rw [kf_E, expandL_qPochhammerInf _ isTopNil_pp, kf_σ_pp]

/-- `T₁T₂ − Q·T₃T₄ = (Q)∞²` at `Q = t⁶⁰` (Theorem 118 and Lemma P83, transported). -/
lemma kf_det : kf_R (K := K) 1 * kf_R 2 - (pp : K⸨X⸩) ^ (60 : ℤ) * kf_R 3 * kf_R 4 =
    kf_E ^ 2 := by
  obtain ⟨h2, h3, h1, h4⟩ := theorem118 (K := K)
  have h : Tser (K := K) 1 * Tser 2 - pp * Tser 3 * Tser 4 = ((pp : K⸨X⸩); pp)_∞ ^ 2 := by
    rw [← h1, ← h2, ← h3, ← h4]
    linear_combination ((pp : K⸨X⸩); pp)_∞ ^ 2 * lemmaP83 (K := K)
  have := congrArg σ h
  simp only [map_sub, map_mul, map_pow, kf_σ_pp] at this
  rw [kf_R, kf_R, kf_R, kf_R, kf_E, zpow_ofNat, ← this]

/-- `b₃(m)` for `P = 5`: `(−1)^{⌊m/5⌋}Q^{m(m+2)/10}` for `m ≡ 0, 3 mod 5`, else `0` (`Q = t⁶⁰`). -/
noncomputable def kf_b3 (m : ℤ) : K⸨X⸩ :=
  if m % 5 = 0 ∨ m % 5 = 3 then (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2)) else 0

/-- `b₁(m)` for `P = 5`: `(−1)^{⌊m/5⌋}Q^{m(m+2)/10 + 1/5}` for `m ≡ 1, 2 mod 5`, else `0`. -/
noncomputable def kf_b1 (m : ℤ) : K⸨X⸩ :=
  if m % 5 = 1 ∨ m % 5 = 2 then
    (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2) + 12) else 0

/-- **Lemma P133** (v150): with `P = 5`, for every integer `m`,
`T₂·T₀(m) − Q^{1/4}·T₃·T₁(m) = (Q)∞²·b₃(m)` and `Q^{1/4}·T₁·T₁(m) − Q·T₄·T₀(m) = (Q)∞²·b₁(m)`.

Scope: the whole lemma, in the base `t = X` with `Q = t⁶⁰`, over any field, with the notation
of `lemmaP132`; `(Q)∞ = kf_E = (t⁶⁰; t⁶⁰)_∞` and `b₃ = kf_b3`, `b₁ = kf_b1` (v150 §0, `P = 5`).
Theorem 118 and Lemma P83 are used as proved (`theorem118`, `lemmaP83`).

[formalises: v150 Lemma P133] -/
theorem lemmaP133 (m : ℤ) :
    kf_R (K := K) 2 * kf_T 0 m - (pp : K⸨X⸩) ^ (15 : ℤ) * kf_R 3 * kf_T 1 m =
        kf_E ^ 2 * kf_b3 m ∧
      (pp : K⸨X⸩) ^ (15 : ℤ) * kf_R 1 * kf_T 1 m - (pp : K⸨X⸩) ^ (60 : ℤ) * kf_R 4 * kf_T 0 m =
        kf_E ^ 2 * kf_b1 m := by
  obtain ⟨h0, h1⟩ := lemmaP132 (K := K) m
  have hd := kf_det (K := K)
  set S := (-1 : K⸨X⸩) ^ (m / 5) * (pp : K⸨X⸩) ^ (6 * m * (m + 2))
  have e1 : kf_R (K := K) 2 * kf_T 0 m - (pp : K⸨X⸩) ^ (15 : ℤ) * kf_R 3 * kf_T 1 m =
      kf_R 2 * (S * (kf_P132 m).1) - kf_R 3 * (S * (kf_P132 m).2) := by
    rw [← h0, ← h1]; ring
  have e2 : (pp : K⸨X⸩) ^ (15 : ℤ) * kf_R 1 * kf_T 1 m -
      (pp : K⸨X⸩) ^ (60 : ℤ) * kf_R 4 * kf_T 0 m =
      kf_R 1 * (S * (kf_P132 m).2) - (pp : K⸨X⸩) ^ (60 : ℤ) * kf_R 4 * (S * (kf_P132 m).1) := by
    rw [← h0, ← h1]; ring
  have hp12 : (pp : K⸨X⸩) ^ (6 * m * (m + 2) + 12) =
      (pp : K⸨X⸩) ^ (6 * m * (m + 2)) * (pp : K⸨X⸩) ^ (12 : ℤ) := zpow_add₀ pp_ne_zero _ _
  rw [e1, e2, kf_P132, kf_b3, kf_b1]
  by_cases hA : m % 5 = 0 ∨ m % 5 = 3
  · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_right (show ¬(m % 5 = 1 ∨ m % 5 = 2) by omega)]
    constructor
    · linear_combination S * hd
    · ring
  · rw [ite_eq_right hA, ite_eq_right hA]
    by_cases hB : m % 5 = 1 ∨ m % 5 = 2
    · rw [ite_eq_left hB, ite_eq_left hB, hp12]
      constructor
      · ring
      · linear_combination S * (pp : K⸨X⸩) ^ (12 : ℤ) * hd
    · rw [ite_eq_right hB, ite_eq_right hB]
      simp

end MockTheta.K150
