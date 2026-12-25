module

public import MockTheta.N73AThm33
import Mathlib.Tactic

/-!
# Observation F1 of v38: the third equivalent form, in the false theta functions `A`, `B`

Notation of v38 and of `MockTheta.N73AThm33`: `r = e^{πiτ}`, `Θ̂ = (Θ₁, −Θ₇)ᵀ`
(`N60.n60a_Theta`), and the false theta functions of Lawrence–Zagier type (v38, by their series)

  `A(q) = Σ_{n>0} χ_A(n)·q^{(n²−1)/120}`,  `B(q) = Σ_{n>0} χ_B(n)·q^{(n²−49)/120}`

(`n73a_falseA`, `n73a_falseB`; `χ_A`, `χ_B` are `N26.n26_p4_chiA`, `N26.n26_p4_chiB`).

* `n73a_chi1_A`, `n73a_chi7_B`: `χ₁(n) = (−1)^{(n²−1)/120}·χ_A(n)`,
  `χ₇(n) = (−1)^{(n²−49)/120}·χ_B(n)` (and `n² ≡ 1`, resp. `49 (mod 120)` where `χ_A`, `χ_B` are
  non-zero): the sign is the action of `T`, `r ↦ −r`;
* `n73a_Theta_AB`: for `Im τ < 0`,
  `½Θ̂(τ) = (r^{−1/120}·½A(−1/r), r^{−49/120}·(−½B(−1/r)))ᵀ`;
* `n73a_obsF1_third`, `n73a_obsF1_whole`: **Observation F1** with its third form: the other side
  of `φ₀(r)` is `½A(−1/r)`, that of `φ₁(r)` is `−½B(−1/r)`.
-/

@[expose] public section

open Complex Set Matrix QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N16

/-- `A(q) = Σ_{n>0} χ_A(n)·q^{(n²−1)/120}` (v38). -/
def n73a_falseA (q : ℂ) : ℂ := ∑' n : ℕ, (n26_p4_chiA n : ℂ) * q ^ ((n ^ 2 - 1) / 120)

/-- `B(q) = Σ_{n>0} χ_B(n)·q^{(n²−49)/120}` (v38). -/
def n73a_falseB (q : ℂ) : ℂ := ∑' n : ℕ, (n26_p4_chiB n : ℂ) * q ^ ((n ^ 2 - 49) / 120)

theorem n73a_res1 : ∀ m : Fin 120,
    (n26_p4_chiA (m : ℕ) = 0 → n60a_chi1 (m : ℕ) = 0) ∧
    (n26_p4_chiA (m : ℕ) ≠ 0 → (m : ℕ) ^ 2 % 120 = 1 ∧
      n60a_chi1 (m : ℕ) = (-1) ^ (((m : ℕ) ^ 2 - 1) / 120) * n26_p4_chiA (m : ℕ)) := by
  decide +kernel

theorem n73a_res7 : ∀ m : Fin 120,
    (n26_p4_chiB (m : ℕ) = 0 → n60a_chi7 (m : ℕ) = 0) ∧
    (n26_p4_chiB (m : ℕ) ≠ 0 → (m : ℕ) ^ 2 % 120 = 49 ∧
      n60a_chi7 (m : ℕ) = (-1) ^ (((m : ℕ) ^ 2 - 49) / 120) * n26_p4_chiB (m : ℕ)) := by
  decide +kernel

lemma n73a_neg_one_pow_res (n c : ℕ) (hc : c ≤ (n % 120) ^ 2) :
    ((-1 : ℤ)) ^ ((n ^ 2 - c) / 120) = (-1) ^ (((n % 120) ^ 2 - c) / 120) := by
  set m := n % 120
  set j := n / 120
  have hn : n = 120 * j + m := (Nat.div_add_mod n 120).symm
  have hn2 : n ^ 2 = 120 * (2 * (60 * j ^ 2 + j * m)) + m ^ 2 := by rw [hn]; ring
  rw [hn2, Nat.add_sub_assoc hc, Nat.mul_add_div (by norm_num), pow_add, pow_mul]
  simp

lemma n73a_emod_nat (n : ℕ) (d : ℤ) (hd : d ∣ 120) :
    ((n % 120 : ℕ) : ℤ) % d = (n : ℤ) % d := by
  push_cast; exact Int.emod_emod_of_dvd _ hd

/-- `χ₁(n) = (−1)^{(n²−1)/120}·χ_A(n)`, and `n² ≡ 1 (mod 120)` where `χ_A(n) ≠ 0`. -/
theorem n73a_chi1_A (n : ℕ) :
    (n26_p4_chiA n = 0 → n60a_chi1 n = 0) ∧
    (n26_p4_chiA n ≠ 0 → n ^ 2 % 120 = 1 ∧
      n60a_chi1 n = (-1) ^ ((n ^ 2 - 1) / 120) * n26_p4_chiA n) := by
  have hA : n26_p4_chiA n = n26_p4_chiA ((n % 120 : ℕ) : ℤ) := by
    simp only [n26_p4_chiA, n73a_emod_nat n 60 (by norm_num)]
  have h1 : n60a_chi1 n = n60a_chi1 ((n % 120 : ℕ) : ℤ) := by
    simp only [n60a_chi1, n73a_emod_nat n 120 dvd_rfl]
  obtain ⟨r0, r1⟩ := n73a_res1 ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩
  simp only at r0 r1
  rw [hA, h1]
  refine ⟨r0, fun h ↦ ?_⟩
  obtain ⟨hsq, he⟩ := r1 h
  have hle : 1 ≤ (n % 120) ^ 2 := by
    rcases Nat.eq_zero_or_pos (n % 120) with h0 | h0
    · rw [h0] at hsq; simp at hsq
    · exact Nat.one_le_pow _ _ h0
  refine ⟨by rw [Nat.pow_mod]; exact hsq, ?_⟩
  rw [he, n73a_neg_one_pow_res n 1 hle]

/-- `χ₇(n) = (−1)^{(n²−49)/120}·χ_B(n)`, and `n² ≡ 49 (mod 120)` where `χ_B(n) ≠ 0`. -/
theorem n73a_chi7_B (n : ℕ) :
    (n26_p4_chiB n = 0 → n60a_chi7 n = 0) ∧
    (n26_p4_chiB n ≠ 0 → n ^ 2 % 120 = 49 ∧
      n60a_chi7 n = (-1) ^ ((n ^ 2 - 49) / 120) * n26_p4_chiB n) := by
  have hB : n26_p4_chiB n = n26_p4_chiB ((n % 120 : ℕ) : ℤ) := by
    simp only [n26_p4_chiB, n73a_emod_nat n 60 (by norm_num)]
  have h7 : n60a_chi7 n = n60a_chi7 ((n % 120 : ℕ) : ℤ) := by
    simp only [n60a_chi7, n73a_emod_nat n 120 dvd_rfl]
  obtain ⟨r0, r1⟩ := n73a_res7 ⟨n % 120, Nat.mod_lt _ (by norm_num)⟩
  simp only at r0 r1
  rw [hB, h7]
  refine ⟨r0, fun h ↦ ?_⟩
  obtain ⟨hsq, he⟩ := r1 h
  have hle : 49 ≤ (n % 120) ^ 2 := by
    have := Nat.mod_le ((n % 120) ^ 2) 120
    omega
  refine ⟨by rw [Nat.pow_mod]; exact hsq, ?_⟩
  rw [he, n73a_neg_one_pow_res n 49 hle]

/-- The term identity: if `n² = 120k + c`, then
`e^{−πin²τ/120} = e^{−πicτ/120}·(−1)^k·(−1/r)^k`, `1/r = e^{−πiτ}`. -/
lemma n73a_term (τ : ℂ) (n k c : ℕ) (h : n ^ 2 = 120 * k + c) :
    cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120)) =
      qOf (-(c : ℂ) * τ / 240) * ((-1) ^ k * (-(qOf (τ / 2))⁻¹) ^ k) := by
  have hc : ((n : ℂ)) ^ 2 = 120 * k + c := by exact_mod_cast h
  rw [← mul_pow, neg_one_mul, neg_neg, qOf, qOf, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_add, hc]
  congr 1; ring

lemma n73a_sq_neg_one_pow (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

/-- `½Θ̂(τ) = (r^{−1/120}·½A(−1/r), r^{−49/120}·(−½B(−1/r)))ᵀ`, `r = e^{πiτ}`, termwise (as
`tsum`s; both series converge for `Im τ < 0`). -/
theorem n73a_Theta_AB (τ : ℂ) :
    (1 / 2 : ℂ) • n60a_Theta τ =
      ![qOf (-τ / 240) * ((1 / 2) * n73a_falseA (-(qOf (τ / 2))⁻¹)),
        qOf (-49 * τ / 240) * (-((1 / 2) * n73a_falseB (-(qOf (τ / 2))⁻¹)))] := by
  set y := -(qOf (τ / 2))⁻¹
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [n60a_Theta, n73a_falseA]
    repeat rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [n60a_chiHat, n60a_c1, Matrix.cons_val_zero]
    obtain ⟨h0, h1⟩ := n73a_chi1_A n
    by_cases hA : n26_p4_chiA n = 0
    · rw [h0 hA, hA]; simp
    · obtain ⟨hsq, he⟩ := h1 hA
      have hk : n ^ 2 = 120 * ((n ^ 2 - 1) / 120) + 1 := by omega
      have e1 : qOf (-((1 : ℕ) : ℂ) * τ / 240) = qOf (-τ / 240) := by congr 1; push_cast; ring
      rw [he, n73a_term τ n _ 1 hk, e1]
      push_cast
      linear_combination (1 / 2 * qOf (-τ / 240) * (n26_p4_chiA n : ℂ) *
        y ^ ((n ^ 2 - 1) / 120)) * n73a_sq_neg_one_pow ((n ^ 2 - 1) / 120)
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [n60a_Theta, n73a_falseB]
    repeat (first | rw [← tsum_mul_left] | rw [← tsum_neg])
    refine tsum_congr fun n ↦ ?_
    simp only [n60a_chiHat, n60a_c7, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    obtain ⟨h0, h1⟩ := n73a_chi7_B n
    by_cases hB : n26_p4_chiB n = 0
    · rw [h0 hB, hB]; simp
    · obtain ⟨hsq, he⟩ := h1 hB
      have hk : n ^ 2 = 120 * ((n ^ 2 - 49) / 120) + 49 := by omega
      have e1 : qOf (-((49 : ℕ) : ℂ) * τ / 240) = qOf (-49 * τ / 240) := by
        congr 1
      rw [he, n73a_term τ n _ 49 hk, e1]
      push_cast
      linear_combination (-(1 / 2) * qOf (-49 * τ / 240) * (n26_p4_chiB n : ℂ) *
        y ^ ((n ^ 2 - 49) / 120)) * n73a_sq_neg_one_pow ((n ^ 2 - 49) / 120)

/-- **Observation F1** of v38, third form: below the axis the unique solution
`G = ½·(N + c·𝒮·N′)` of the continued law is
`G(τ) = (r^{−1/120}·½A(−1/r), r^{−49/120}·(−½B(−1/r)))ᵀ`, `r = e^{πiτ}`: in the form
`Φ̃ = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ`, the other side of `φ₀(r)` is `½A(−1/r)` and that of
`φ₁(r)` is `−½B(−1/r)`.

Scope: `N` as in `n73a_obsF1` (a holomorphic function on the cut plane equal to
`Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ)` above the axis); `A`, `B` are `n73a_falseA`, `n73a_falseB`
(the series of v38), `r^α = qOf (α·τ/2)` as in `n73a_Phi`.
[formalises: v38 Observation F1 (third form)] -/
theorem n73a_obsF1_third (N : ℂ → Fin 2 → ℂ) (hN : DifferentiableOn ℂ N slitPlane)
    (hNu : ∀ τ : ℂ, 0 < τ.im →
      N τ = n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ))) :
    ∀ τ : ℂ, τ.im < 0 →
      (1 / 2 : ℂ) • (N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ))) =
        ![qOf (-τ / 240) * ((1 / 2) * n73a_falseA (-(qOf (τ / 2))⁻¹)),
          qOf (-49 * τ / 240) * (-((1 / 2) * n73a_falseB (-(qOf (τ / 2))⁻¹)))] := fun τ hτ ↦ by
  rw [((n73a_obsF1 N hN hNu).1 τ hτ).1, n73a_Theta_AB]

/-- **Observation F1** of v38 (whole): for `Im τ < 0` the unique solution `G = ½·(N + c·𝒮·N′)`
of the continued law is `½·(Θ₁, −Θ₇)`; equivalently `N(τ) + c(τ)·𝒮·N(−1/τ) = (Θ₁, −Θ₇)(τ)`
(`= 0` above the axis), `N(τ) = ½·[Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ)]`, and in the original functions the
other sides of `φ₀(r)`, `φ₁(r)` are `½A(−1/r)`, `−½B(−1/r)`.

Scope: as in `n73a_obsF1` and `n73a_obsF1_third`; the numerical verification of the text is not
part of the statement.
[formalises: v38 Observation F1] -/
theorem n73a_obsF1_whole (N : ℂ → Fin 2 → ℂ) (hN : DifferentiableOn ℂ N slitPlane)
    (hNu : ∀ τ : ℂ, 0 < τ.im →
      N τ = n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ))) :
    (∀ τ : ℂ, τ.im < 0 →
      (1 / 2 : ℂ) • (N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ))) =
        (1 / 2 : ℂ) • n60a_Theta τ ∧
      N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ)) = n60a_Theta τ ∧
      N τ = (1 / 2 : ℂ) • (n60a_Theta τ - eichlerC τ • (n26_p4_S *ᵥ n60a_Theta (-1 / τ))) ∧
      (1 / 2 : ℂ) • (N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ))) =
        ![qOf (-τ / 240) * ((1 / 2) * n73a_falseA (-(qOf (τ / 2))⁻¹)),
          qOf (-49 * τ / 240) * (-((1 / 2) * n73a_falseB (-(qOf (τ / 2))⁻¹)))]) ∧
    ∀ τ : ℂ, 0 < τ.im → N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ)) = 0 := by
  obtain ⟨h1, h2⟩ := n73a_obsF1 N hN hNu
  exact ⟨fun τ hτ ↦ ⟨(h1 τ hτ).1, (h1 τ hτ).2.1, (h1 τ hτ).2.2,
    n73a_obsF1_third N hN hNu τ hτ⟩, h2⟩

end MockTheta.N73

end
