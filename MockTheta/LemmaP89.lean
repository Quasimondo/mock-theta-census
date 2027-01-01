module

public import MockTheta.Theorem111
import Mathlib.Tactic

/-!
# Lemma P89 (v109): `H_n(2, ℓ; 0; q)` is bilinear in the kernel `ω`

`ω(x) = Σ_{s≥0} q^{s²/4}xˢ/(q)_s` with even and odd parts `E`, `O`; `r = q^{1/2}`. Lemma P89:
`H_n(2, 1; 0; q) = E(r)E(−q^{n+1}) + O(r)O(−q^{n+1})` and
`q^{1/4}H_n(2, 2; 0; q) = O(1)E(−q^{n+1}) + E(1)O(−q^{n+1})`.

To keep the exponents integral, write `O(x) = q^{1/4}·Õ(x)` with
`Õ(x) = Σ_t q^{t²+t}x^{2t+1}/(q)_{2t+1}` (`omO`) and `E = omE`.
Then `E(1) = z₀₀`, `Õ(1) = z₀₁`, `E(r) = z₁₀`, `O(r) = q^{3/4}z₁₁`, and the
two identities read `H_n(2, 1; 0) = z₁₀E(x) + q·z₁₁Õ(x)`, `H_n(2, 2; 0) = z₀₁E(x) + z₀₀Õ(x)`
at `x = −q^{n+1}`.

The proof is that of v109: `[n+m+χ; c] = (q^{n−m+1})_c/(q)_c` (`c = 2m + χ`, also for `m > n`,
where both vanish) is expanded by the q-binomial theorem; the double sum over `(m, j)` is split by
the parity of `j` and factors (`hasSum_collapse` of Theorem 111).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V109

open Theorem31 PropN V107 V104

variable {K : Type*} [Field K]

/-- `H_n(2, ℓ; 0; q) = Σ_{m≥0} q^{m²+m}[n+m+χ; 2m+χ]`, `χ = ℓ − 1` (the terms with `m > n`
vanish). -/
noncomputable def H2 (χ n : ℕ) : K⸨X⸩ :=
  ∑ m ∈ range (n + 1), (pp : K⸨X⸩) ^ (m ^ 2 + m) * qChoose (pp : K⸨X⸩) (n + m + χ) (2 * m + χ)

/-- The even part of `ω`: `E(x) = Σ_t q^{t²}x^{2t}/(q)_{2t}`. -/
noncomputable def omE (x : K⸨X⸩) : K⸨X⸩ :=
  ∑' t : ℕ, (pp : K⸨X⸩) ^ (t ^ 2) * x ^ (2 * t) / (pp; pp)_(2 * t)

/-- The odd part of `ω` without `q^{1/4}`: `O(x) = q^{1/4}Õ(x)`,
`Õ(x) = Σ_t q^{t²+t}x^{2t+1}/(q)_{2t+1}`. -/
noncomputable def omO (x : K⸨X⸩) : K⸨X⸩ :=
  ∑' t : ℕ, (pp : K⸨X⸩) ^ (t ^ 2 + t) * x ^ (2 * t + 1) / (pp; pp)_(2 * t + 1)

/-- `(q^{N−c+1}; q)_c = [N; c](q)_c`, also for `c > N` (both sides vanish). -/
lemma poch_zpow (N c : ℕ) :
    ((pp : K⸨X⸩) ^ ((N : ℤ) - c + 1); pp)_c = qChoose (pp : K⸨X⸩) N c * (pp; pp)_c := by
  rcases le_or_gt c N with h | h
  · have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩)) h
    have hA := qPochhammer_add' (a := (pp : K⸨X⸩)) (q := (pp : K⸨X⸩)) (N - c) c
    rw [show N - c + c = N by omega] at hA
    have he : (pp : K⸨X⸩) ^ ((N : ℤ) - c + 1) = pp * pp ^ (N - c) := by
      rw [show (N : ℤ) - c + 1 = ((N - c + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ']
    rw [he]
    have hne := poch_ne (K := K) (N - c)
    apply mul_right_cancel₀ hne
    rw [mul_comm _ (pp; pp)_(N - c), ← hA, ← hP]
  · rw [qChoose_eq_zero_of_lt h, zero_mul]
    have hA := qPochhammer_add' (a := (pp : K⸨X⸩) ^ ((N : ℤ) - c + 1)) (q := (pp : K⸨X⸩))
      (c - N - 1) (N + 1 - 0)
    rw [show c - N - 1 + (N + 1 - 0) = c by omega] at hA
    rw [hA, show N + 1 - 0 = N + 1 by omega, qPochhammer_succ]
    have h1 : (pp : K⸨X⸩) ^ ((N : ℤ) - c + 1) * pp ^ (c - N - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, show (N : ℤ) - c + 1 + ((c - N - 1 : ℕ) : ℤ) = 0
        by omega, zpow_zero]
    rw [h1, sub_self, zero_mul, mul_zero]

/-- The terms of the double sum: `q^{m²+m}/(q)_c·(−1)ʲ[c; j]q^{j(j−1)/2+(n−m+1)j}`. -/
noncomputable def TH (n χ : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((x.1 : ℤ) ^ 2 + x.1) / (pp; pp)_(2 * x.1 + χ) *
    ((-1) ^ x.2 * qChoose (pp : K⸨X⸩) (2 * x.1 + χ) x.2 *
      (pp : K⸨X⸩) ^ (((x.2.choose 2 : ℕ) : ℤ) + ((n : ℤ) - x.1 + 1) * x.2) * 1)

lemma TH_zero_of_lt (n χ m j : ℕ) (h : 2 * m + χ < j) : TH (K := K) n χ (m, j) = 0 := by
  simp only [TH]
  rw [qChoose_eq_zero_of_lt (q := (pp : K⸨X⸩)) h]
  ring

/-- The rows: `Σ_j TH(m, j) = q^{m²+m}[n+m+χ; 2m+χ]`. -/
lemma row_TH (n χ m : ℕ) :
    ∑ j ∈ range (2 * m + χ + 1), TH (K := K) n χ (m, j) =
      (pp : K⸨X⸩) ^ (m ^ 2 + m) * qChoose (pp : K⸨X⸩) (n + m + χ) (2 * m + χ) := by
  have hq := qPochhammer_eq_sum_qChoose (a := (pp : K⸨X⸩) ^ ((n : ℤ) - m + 1))
    (q := (pp : K⸨X⸩)) (n := 2 * m + χ)
  have hz := poch_zpow (K := K) (n + m + χ) (2 * m + χ)
  rw [show ((n + m + χ : ℕ) : ℤ) - ((2 * m + χ : ℕ) : ℤ) + 1 = (n : ℤ) - m + 1 by push_cast; ring]
    at hz
  rw [hz] at hq
  have hc := poch_ne (K := K) (2 * m + χ)
  have e : (pp : K⸨X⸩) ^ (m ^ 2 + m) * qChoose (pp : K⸨X⸩) (n + m + χ) (2 * m + χ) =
      (pp : K⸨X⸩) ^ ((m : ℤ) ^ 2 + m) / (pp; pp)_(2 * m + χ) *
        (qChoose (pp : K⸨X⸩) (n + m + χ) (2 * m + χ) * (pp; pp)_(2 * m + χ)) := by
    rw [show (m : ℤ) ^ 2 + m = ((m ^ 2 + m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp
  rw [e, hq, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [TH]
  rw [zpow_add₀ pp_ne_zero (((j.choose 2 : ℕ) : ℤ)) (((n : ℤ) - m + 1) * j), zpow_natCast,
    neg_pow ((pp : K⸨X⸩) ^ ((n : ℤ) - m + 1)) j,
    ← zpow_natCast ((pp : K⸨X⸩) ^ ((n : ℤ) - m + 1)) j, ← zpow_mul]
  ring

lemma summable_TH (n χ : ℕ) : Summable (TH (K := K) n χ) :=
  summable_of_E (fun x ↦ (x.1 : ℤ) ^ 2 + x.1 +
      ((((x.2.choose 2 : ℕ) : ℤ) + ((n : ℤ) - x.1 + 1) * x.2)))
    (fun x ↦ v_term _ _ _ _ (by simp)) fun x ↦ by
      have h := two_choose x.2
      have hn : (0 : ℤ) ≤ n := by positivity
      push_cast at h ⊢
      nlinarith [sq_nonneg (2 * (x.1 : ℤ) - x.2), mul_nonneg hn (by positivity : (0 : ℤ) ≤ x.2),
        sq_nonneg (x.2 : ℤ)]

lemma H2_eq_tsum (n χ : ℕ) : H2 (K := K) χ n = ∑' x, TH (K := K) n χ x := by
  rw [← tsum_rows (summable_TH n χ) (fun m ↦ 2 * m + χ) (fun m j h ↦ TH_zero_of_lt n χ m j h),
    H2, tsum_eq_sum (s := range (n + 1)) fun m hm ↦ ?_]
  · exact sum_congr rfl fun m _ ↦ (row_TH n χ m).symm
  · rw [row_TH, qChoose_eq_zero_of_lt (by simp only [mem_range, not_lt] at hm; omega), mul_zero]

lemma omE_eq (n : ℕ) : omE (-(pp : K⸨X⸩) ^ (n + 1)) = ∑' t : ℕ,
    1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 0) := by
  refine tsum_congr fun t ↦ ?_
  rw [show (t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0 =
    ((t ^ 2 + 2 * (n + 1) * t : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul,
    Even.neg_pow ⟨1, rfl⟩, ← pow_mul, ← pow_mul, pow_add]
  ring_nf

lemma omO_eq (n : ℕ) : omO (-(pp : K⸨X⸩) ^ (n + 1)) = ∑' t : ℕ,
    -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t + (n + 1 : ℕ)) /
      (pp; pp)_(2 * t + 1) := by
  refine tsum_congr fun t ↦ ?_
  rw [show (t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t + (n + 1 : ℕ) =
    ((t ^ 2 + t + (n + 1) * (2 * t + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Odd.neg_pow ⟨t, rfl⟩, ← pow_mul, pow_add]
  ring

lemma tsum_g (A B : ℕ) (k : ℤ) (E : ℕ → ℤ) (hE : ∀ a, E a = (a : ℤ) ^ 2 + A * a + B * a + k) :
    Summable (fun a : ℕ ↦ (pp : K⸨X⸩) ^ E a * 1 / (pp; pp)_(2 * a + B)) ∧
      ∑' a : ℕ, (pp : K⸨X⸩) ^ E a * 1 / (pp; pp)_(2 * a + B) = pp ^ k * zR A B := by
  have h : (fun a : ℕ ↦ (pp : K⸨X⸩) ^ E a * 1 / (pp; pp)_(2 * a + B)) =
      fun a : ℕ ↦ 1 * (pp : K⸨X⸩) ^ ((a : ℤ) ^ 2 + A * a + B * a + k) / (pp; pp)_(2 * a + B) := by
    funext a; rw [hE]; ring
  rw [h, tsum_zR, one_mul]
  exact ⟨summable_f A B 1 (by simp) k, rfl⟩

/-- **Lemma P89** (v109), `ℓ = 1`: `H_n(2, 1; 0; q) = z₁₀E(−q^{n+1}) + q·z₁₁Õ(−q^{n+1})`, i.e.
`E(r)E(−q^{n+1}) + O(r)O(−q^{n+1})`. -/
theorem lemmaP89_one (n : ℕ) :
    H2 (K := K) 0 n = zR 1 0 * omE (-(pp : K⸨X⸩) ^ (n + 1)) +
      pp * zR 1 1 * omO (-(pp : K⸨X⸩) ^ (n + 1)) := by
  obtain ⟨sg₁, tg₁⟩ := tsum_g (K := K) 1 0 0 (fun a ↦ (a : ℤ) ^ 2 + a) fun a ↦ by push_cast; ring
  obtain ⟨sg₂, tg₂⟩ := tsum_g (K := K) 1 1 1 (fun a ↦ ((a : ℤ) + 1) ^ 2) fun a ↦ by
    push_cast; ring
  have hS := hasSum_collapse (summable_TH (K := K) n 0) (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2 + 1, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 0
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t - 1), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TH_zero_of_lt n 0 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun a ↦ (pp : K⸨X⸩) ^ ((a : ℤ) ^ 2 + a) * 1 / (pp; pp)_(2 * a + 0))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t +
      (n + 1 : ℕ)) / (pp; pp)_(2 * t + 1))
    (g₂ := fun a ↦ (pp : K⸨X⸩) ^ (((a : ℤ) + 1) ^ 2) * 1 / (pp; pp)_(2 * a + 1))
    (fun ⟨t, a⟩ ↦ by
      have h := two_choose (2 * t)
      have := fact_aux (K := K) (2 * t) (2 * a) 1 (by rw [pow_mul]; simp)
        (((t + a : ℕ) : ℤ) ^ 2 + (t + a : ℕ))
        ((((2 * t).choose 2 : ℕ) : ℤ) + ((n : ℤ) - (t + a : ℕ) + 1) * (2 * t : ℕ))
        ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0) ((a : ℤ) ^ 2 + a)
        (by push_cast at h ⊢; linarith) 1
      simp only [TH]
      rw [show 2 * (t + a) + 0 = 2 * t + 2 * a by ring, this]
      rfl)
    (fun ⟨t, a⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * a + 1) (-1) (by rw [pow_succ, pow_mul]; simp)
        (((t + a + 1 : ℕ) : ℤ) ^ 2 + (t + a + 1 : ℕ))
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) + ((n : ℤ) - (t + a + 1 : ℕ) + 1) * (2 * t + 1 : ℕ))
        ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t + (n + 1 : ℕ))
        (((a : ℤ) + 1) ^ 2) (by push_cast at h ⊢; linarith) 1
      simp only [TH]
      rw [show 2 * (t + a + 1) + 0 = 2 * t + 1 + (2 * a + 1) by ring, this])
    (summable_f (2 * (n + 1)) 0 1 (by simp) 0) sg₁
    (summable_f (2 * (n + 1)) 1 (-1) (by simp) (n + 1 : ℕ)) sg₂
  rw [H2_eq_tsum, hS.tsum_eq, tg₁, tg₂, omE_eq, omO_eq, zpow_zero, zpow_one]
  ring

/-- **Lemma P89** (v109), `ℓ = 2`: `H_n(2, 2; 0; q) = z₀₁E(−q^{n+1}) + z₀₀Õ(−q^{n+1})`, i.e.
`q^{1/4}H_n(2, 2; 0; q) = O(1)E(−q^{n+1}) + E(1)O(−q^{n+1})`. -/
theorem lemmaP89_two (n : ℕ) :
    H2 (K := K) 1 n = zR 0 1 * omE (-(pp : K⸨X⸩) ^ (n + 1)) +
      zR 0 0 * omO (-(pp : K⸨X⸩) ^ (n + 1)) := by
  obtain ⟨sg₁, tg₁⟩ := tsum_g (K := K) 0 1 0 (fun a ↦ (a : ℤ) ^ 2 + a) fun a ↦ by push_cast; ring
  obtain ⟨sg₂, tg₂⟩ := tsum_g (K := K) 0 0 0 (fun a ↦ (a : ℤ) ^ 2) fun a ↦ by push_cast; ring
  have hS := hasSum_collapse (summable_TH (K := K) n 1) (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 1
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TH_zero_of_lt n 1 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun a ↦ (pp : K⸨X⸩) ^ ((a : ℤ) ^ 2 + a) * 1 / (pp; pp)_(2 * a + 1))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t +
      (n + 1 : ℕ)) / (pp; pp)_(2 * t + 1))
    (g₂ := fun a ↦ (pp : K⸨X⸩) ^ ((a : ℤ) ^ 2) * 1 / (pp; pp)_(2 * a + 0))
    (fun ⟨t, a⟩ ↦ by
      have h := two_choose (2 * t)
      have := fact_aux (K := K) (2 * t) (2 * a + 1) 1 (by rw [pow_mul]; simp)
        (((t + a : ℕ) : ℤ) ^ 2 + (t + a : ℕ))
        ((((2 * t).choose 2 : ℕ) : ℤ) + ((n : ℤ) - (t + a : ℕ) + 1) * (2 * t : ℕ))
        ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (0 : ℕ) * t + 0) ((a : ℤ) ^ 2 + a)
        (by push_cast at h ⊢; linarith) 1
      simp only [TH]
      rw [show 2 * (t + a) + 1 = 2 * t + (2 * a + 1) by ring, this]
      rfl)
    (fun ⟨t, a⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * a) (-1) (by rw [pow_succ, pow_mul]; simp)
        (((t + a : ℕ) : ℤ) ^ 2 + (t + a : ℕ))
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) + ((n : ℤ) - (t + a : ℕ) + 1) * (2 * t + 1 : ℕ))
        ((t : ℤ) ^ 2 + ((2 * (n + 1) : ℕ) : ℤ) * t + (1 : ℕ) * t + (n + 1 : ℕ))
        ((a : ℤ) ^ 2) (by push_cast at h ⊢; linarith) 1
      simp only [TH]
      rw [show 2 * (t + a) + 1 = 2 * t + 1 + 2 * a by ring, this]
      rfl)
    (summable_f (2 * (n + 1)) 0 1 (by simp) 0) sg₁
    (summable_f (2 * (n + 1)) 1 (-1) (by simp) (n + 1 : ℕ)) sg₂
  rw [H2_eq_tsum, hS.tsum_eq, tg₁, tg₂, omE_eq, omO_eq, zpow_zero]
  ring

/-- The form `Σ_m q^{m²+m}[n+m+χ; n−m]` of `H_n(2, ℓ; 0; q)` (symmetry of `[N; k]`). -/
lemma H2_symm (χ n : ℕ) : H2 (K := K) χ n = ∑ m ∈ range (n + 1),
    (pp : K⸨X⸩) ^ (m ^ 2 + m) * qChoose (pp : K⸨X⸩) (n + m + χ) (n - m) := by
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' : m ≤ n := by simp only [mem_range] at hm; omega
  rw [← qChoose_symm (q := (pp : K⸨X⸩)) (show 2 * m + χ ≤ n + m + χ by omega),
    show n + m + χ - (2 * m + χ) = n - m by omega]

/-- **Lemma P89** (v109): `H_n(2, 1; 0; q) = E(r)E(−q^{n+1}) + O(r)O(−q^{n+1})` and
`q^{1/4}H_n(2, 2; 0; q) = O(1)E(−q^{n+1}) + E(1)O(−q^{n+1})` for `n ≥ 0`, where
`ω(x) = Σ q^{s²/4}xˢ/(q)_s = E(x) + O(x)` and `r = q^{1/2}`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology. The quarter
powers are divided out: `O = q^{1/4}·omO`, and the values `E(1) = z₀₀`, `O(1) = q^{1/4}z₀₁`,
`E(r) = z₁₀`, `O(r) = q^{3/4}z₁₁` (v104) are inserted, so the identities read
`H_n(2, 1; 0) = z₁₀·omE(−q^{n+1}) + q·z₁₁·omO(−q^{n+1})`,
`H_n(2, 2; 0) = z₀₁·omE(−q^{n+1}) + z₀₀·omO(−q^{n+1})` (`zR`). `H_n(2, ℓ; 0; q)` is
`Σ_m q^{m²+m}[n+m+χ; 2m+χ]` as in the proof (`H2`; equal to `Σ_m q^{m²+m}[n+m+χ; n−m]`,
`H2_symm`); its identity with the general definition (1.1) of the paper is not formalised.

[formalises: v109 Lemma P89] -/
theorem lemmaP89 (n : ℕ) :
    H2 (K := K) 0 n = zR 1 0 * omE (-(pp : K⸨X⸩) ^ (n + 1)) +
      pp * zR 1 1 * omO (-(pp : K⸨X⸩) ^ (n + 1)) ∧
    H2 (K := K) 1 n = zR 0 1 * omE (-(pp : K⸨X⸩) ^ (n + 1)) +
      zR 0 0 * omO (-(pp : K⸨X⸩) ^ (n + 1)) :=
  ⟨lemmaP89_one n, lemmaP89_two n⟩

end MockTheta.V109
