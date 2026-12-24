module

public import MockTheta.K142P114
public import MockTheta.K139
import Mathlib.Tactic

/-!
# v142: Theorem 137 (a), (b), (d) and Corollary 18

The sequences `a, b, c, e` of Theorem 131 (b), `A, B, c°, e°` of Theorem 132 (b), `g, h, g°, h°`
of Theorem 133 (b) and `G, H, G°, H°` of Theorem 134 (b) (all defined by their recurrences and
initial values in `K137T131`, `K138`, `K139`) are the finitized characters `X_L(r, s)` of
Lemma P114. The proof follows v142 §2: the system (S) in the index `m` (`kf_SS`), elimination of
`x₂` ((E1), (E2), (E3)), and uniqueness of the solutions of the two systems.
-/

@[expose] public section

open Finset

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-! ## Uniqueness for the two systems -/

/-- A pair of sequences with the recurrences of Theorem 131 (b) is `kf_seq`. -/
lemma kf_seq_uniq (Q x₀ y₀ x₁ y₁ : K) (u v : ℕ → K) (h0 : u 0 = x₀ ∧ v 0 = y₀)
    (h1 : u 1 = x₁ ∧ v 1 = y₁)
    (hu : ∀ m : ℕ, u (m + 2) = (1 + Q) * u (m + 1) - Q * (1 - Q ^ (2 * m + 1)) * u m -
      Q ^ (2 * m + 2) * v m)
    (hv : ∀ m : ℕ, v (m + 2) = (1 + Q) * v (m + 1) - Q * (1 - Q ^ (2 * m + 2)) * v m -
      Q ^ (2 * m + 4) * u (m + 1)) (m : ℕ) :
    u m = (kf_seq Q x₀ y₀ x₁ y₁ m).1 ∧ v m = (kf_seq Q x₀ y₀ x₁ y₁ m).2 := by
  have key : ∀ m : ℕ, (u m = (kf_seq Q x₀ y₀ x₁ y₁ m).1 ∧ v m = (kf_seq Q x₀ y₀ x₁ y₁ m).2) ∧
      (u (m + 1) = (kf_seq Q x₀ y₀ x₁ y₁ (m + 1)).1 ∧
        v (m + 1) = (kf_seq Q x₀ y₀ x₁ y₁ (m + 1)).2) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [kf_seq] using h0, by simpa [kf_seq] using h1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_, ?_⟩
      · rw [hu, ih.1.1, ih.1.2, ih.2.1]; simp only [kf_seq]
      · rw [hv, ih.1.2, ih.2.1, ih.2.2]; simp only [kf_seq]
  exact (key m).1

/-- A pair of sequences with the recurrences of Theorem 132 (b) is `kf_seqO`. -/
lemma kf_seqO_uniq (Q x₀ y₀ x₁ y₁ : K) (u v : ℕ → K) (h0 : u 0 = x₀ ∧ v 0 = y₀)
    (h1 : u 1 = x₁ ∧ v 1 = y₁)
    (hu : ∀ m : ℕ, u (m + 2) = (1 + Q) * u (m + 1) - Q * (1 - Q ^ (2 * m + 2)) * u m -
      Q ^ (2 * m + 2) * v m)
    (hv : ∀ m : ℕ, v (m + 2) = (1 + Q) * v (m + 1) - Q * (1 - Q ^ (2 * m + 3)) * v m -
      Q ^ (2 * m + 6) * u (m + 1)) (m : ℕ) :
    u m = (kf_seqO Q x₀ y₀ x₁ y₁ m).1 ∧ v m = (kf_seqO Q x₀ y₀ x₁ y₁ m).2 := by
  have key : ∀ m : ℕ, (u m = (kf_seqO Q x₀ y₀ x₁ y₁ m).1 ∧
      v m = (kf_seqO Q x₀ y₀ x₁ y₁ m).2) ∧
      (u (m + 1) = (kf_seqO Q x₀ y₀ x₁ y₁ (m + 1)).1 ∧
        v (m + 1) = (kf_seqO Q x₀ y₀ x₁ y₁ (m + 1)).2) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [kf_seqO] using h0, by simpa [kf_seqO] using h1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_, ?_⟩
      · rw [hu, ih.1.1, ih.1.2, ih.2.1]; simp only [kf_seqO]
      · rw [hv, ih.1.2, ih.2.1, ih.2.2]; simp only [kf_seqO]
  exact (key m).1

/-! ## The system (S) in the index `m` -/

/-- `X_{2m+σ}(r, s)`. -/
noncomputable def kf_xs (Q : K) (σ : ℕ) (r s : ℤ) (m : ℕ) : K := kf_X Q (2 * (m : ℤ) + σ) r s

/-- (S) of Lemma P114 (f) at `L = 2m + 2 + σ`, with `x₁[m] = X_{2m+σ}(1, s)`,
`x₂[m] = X_{2m+σ}(2, 5 − s)`, `x₃[m] = X_{2m+σ}(3, s)`; `α = δ + 1` and `ε` of v142 §2. -/
lemma kf_SS (Q : K) (hQ : Q ≠ 0) (s : ℤ) (σ α ε : ℕ) (hα : 2 * (α : ℤ) + s = σ + 3)
    (hε : 2 * (ε : ℤ) + 1 = σ + s) (m : ℕ) :
    kf_xs Q σ 1 s (m + 1) = kf_xs Q σ 1 s m + Q ^ (m + α) * kf_xs Q σ 2 (5 - s) m ∧
    kf_xs Q σ 2 (5 - s) (m + 1) = kf_xs Q σ 2 (5 - s) m + Q ^ (m + ε) * kf_xs Q σ 1 s m +
      Q ^ (m + 1 + α) * kf_xs Q σ 3 s m ∧
    kf_xs Q σ 3 s (m + 1) = kf_xs Q σ 3 s m + Q ^ (m + ε) * kf_xs Q σ 2 (5 - s) m +
      Q ^ (2 * m + 2 * ε) * kf_xs Q σ 1 s m := by
  obtain ⟨h1, h2, h3⟩ := kf_XS Q hQ (L := 2 * ((m + 1 : ℕ) : ℤ) + σ) (s := s) (by omega)
    (by push_cast; omega)
  simp only [kf_xs]
  rw [show 2 * ((m + 1 : ℕ) : ℤ) + σ - 2 = 2 * (m : ℤ) + σ by push_cast; ring] at h1 h2 h3
  rw [show (2 * ((m + 1 : ℕ) : ℤ) + σ + 1 - s) / 2 = ((m + α : ℕ) : ℤ) by push_cast; omega,
    zpow_natCast] at h1
  rw [show (2 * ((m + 1 : ℕ) : ℤ) + σ - 3 + s) / 2 = ((m + ε : ℕ) : ℤ) by push_cast; omega,
    show (2 * ((m + 1 : ℕ) : ℤ) + σ + 3 - s) / 2 = ((m + 1 + α : ℕ) : ℤ) by push_cast; omega,
    zpow_natCast, zpow_natCast] at h2
  rw [show (2 * ((m + 1 : ℕ) : ℤ) + σ - 3 + s) / 2 = ((m + ε : ℕ) : ℤ) by push_cast; omega,
    show 2 * ((m + 1 : ℕ) : ℤ) + σ - 3 + s = ((2 * m + 2 * ε : ℕ) : ℤ) by push_cast; omega,
    zpow_natCast, zpow_natCast] at h3
  exact ⟨h1, h2, h3⟩

/-- (E1) and (E3) of v142 §2, and (E2) multiplied by `Q^α`. -/
lemma kf_E123 (Q : K) (hQ : Q ≠ 0) (s : ℤ) (σ α ε : ℕ) (hα : 2 * (α : ℤ) + s = σ + 3)
    (hε : 2 * (ε : ℤ) + 1 = σ + s) (m : ℕ) :
    kf_xs Q σ 1 s (m + 2) = (1 + Q) * kf_xs Q σ 1 s (m + 1) - Q * kf_xs Q σ 1 s m +
      Q ^ (2 * m + 1 + α + ε) * kf_xs Q σ 1 s m + Q ^ (2 * m + 2 + 2 * α) * kf_xs Q σ 3 s m ∧
    kf_xs Q σ 3 s (m + 2) = (1 + Q) * kf_xs Q σ 3 s (m + 1) - Q * kf_xs Q σ 3 s m +
      Q ^ (2 * m + 2 + α + ε) * kf_xs Q σ 3 s m +
        Q ^ (2 * m + 2 + 2 * ε) * kf_xs Q σ 1 s (m + 1) ∧
    Q ^ α * (kf_xs Q σ 3 s (m + 1) - kf_xs Q σ 3 s m) =
      Q ^ ε * (kf_xs Q σ 1 s (m + 1) - kf_xs Q σ 1 s m) +
        Q ^ (2 * m + 2 * ε + α) * kf_xs Q σ 1 s m := by
  obtain ⟨a1, a2, a3⟩ := kf_SS Q hQ s σ α ε hα hε m
  obtain ⟨b1, -, b3⟩ := kf_SS Q hQ s σ α ε hα hε (m + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [b1, a2]
    linear_combination (-Q) * a1
  · rw [b3, a2]
    linear_combination (-Q) * a3
  · rw [a3]
    linear_combination (-Q ^ ε) * a1

/-! ## Initial values -/

lemma kf_X0v (Q : K) :
    kf_X Q 0 1 1 = 1 ∧ kf_X Q 0 2 2 = 1 ∧ kf_X Q 0 3 3 = 1 ∧ kf_X Q 0 1 3 = 0 ∧
      kf_X Q 0 3 1 = 0 ∧ kf_X Q 0 2 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [kf_X_zero Q (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;>
    norm_num

lemma kf_X1v (Q : K) (hQ : Q ≠ 0) :
    kf_X Q 1 1 2 = 1 ∧ kf_X Q 1 2 3 = 1 ∧ kf_X Q 1 3 2 = 1 ∧ kf_X Q 1 1 4 = 0 ∧
      kf_X Q 1 2 1 = 1 ∧ kf_X Q 1 3 4 = 1 := by
  obtain ⟨h11, h22, h33, h13, h31, h24⟩ := kf_X0v Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kf_Xe1 Q hQ le_rfl (by norm_num)]; norm_num [h33]
  · rw [kf_Xe2 Q hQ le_rfl (by norm_num)]; norm_num [h22, h13]
  · rw [kf_Xe3 Q hQ le_rfl (by norm_num)]; norm_num [h13, h22]
  · rw [kf_Xe1 Q hQ le_rfl (by norm_num)]; norm_num [h31]
  · rw [kf_Xe2 Q hQ le_rfl (by norm_num)]; norm_num [h24, h11]
  · rw [kf_Xe3 Q hQ le_rfl (by norm_num)]; norm_num [h11, h24]

lemma kf_xs_zero (Q : K) (σ : ℕ) (r s : ℤ) : kf_xs Q σ r s 0 = kf_X Q σ r s := by
  simp [kf_xs]

/-! ## Theorem 137 (a) -/

/-- The case `s = 1`: `(x₁, −Q²x₃)` is `(a, c)`. -/
lemma kf_T137_s1 (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_xs Q 0 1 1 m = kf_a Q m ∧ -Q ^ 2 * kf_xs Q 0 3 1 m = kf_c Q m := by
  obtain ⟨h11, -, -, -, h31, h24⟩ := kf_X0v Q
  obtain ⟨a1, -, a3⟩ := kf_SS Q hQ 1 0 1 0 (by norm_num) (by norm_num) 0
  simp only [kf_xs_zero, Nat.cast_zero, show (5 : ℤ) - 1 = 4 by norm_num, h11, h31, h24] at a1 a3
  exact kf_seq_uniq Q _ _ _ _ (fun m ↦ kf_xs Q 0 1 1 m) (fun m ↦ -Q ^ 2 * kf_xs Q 0 3 1 m)
    (by simp [kf_xs_zero, h11, h31]) (by simp only [a1, a3]; norm_num)
    (fun m ↦ by linear_combination (kf_E123 Q hQ 1 0 1 0 (by norm_num) (by norm_num) m).1)
    (fun m ↦ by linear_combination (-Q ^ 2) * (kf_E123 Q hQ 1 0 1 0 (by norm_num)
      (by norm_num) m).2.1) m

/-- The case `s = 3`: `(−x₁, x₃)` is `(b, e)`. -/
lemma kf_T137_s3 (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    -kf_xs Q 0 1 3 m = kf_b Q m ∧ kf_xs Q 0 3 3 m = kf_ee Q m := by
  obtain ⟨-, h22, h33, h13, -, -⟩ := kf_X0v Q
  obtain ⟨a1, -, a3⟩ := kf_SS Q hQ 3 0 0 1 (by norm_num) (by norm_num) 0
  simp only [kf_xs_zero, Nat.cast_zero, show (5 : ℤ) - 3 = 2 by norm_num, h13, h22, h33] at a1 a3
  exact kf_seq_uniq Q _ _ _ _ (fun m ↦ -kf_xs Q 0 1 3 m) (fun m ↦ kf_xs Q 0 3 3 m)
    (by simp [kf_xs_zero, h13, h33]) (by simp only [a1, a3]; norm_num)
    (fun m ↦ by linear_combination (-1 : K) * (kf_E123 Q hQ 3 0 0 1 (by norm_num)
      (by norm_num) m).1)
    (fun m ↦ by linear_combination (kf_E123 Q hQ 3 0 0 1 (by norm_num) (by norm_num) m).2.1) m

/-- The case `s = 2`: `(x₁, −Q²x₃)` is the solution of the odd system with the initial values
`(1, −Q²)`, `(1 + Q, −Q² − Q³ − Q⁴)`. -/
lemma kf_T137_s2 (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_xs Q 1 1 2 m = (kf_seqO Q 1 (-Q ^ 2) (1 + Q) (-Q ^ 2 - Q ^ 3 - Q ^ 4) m).1 ∧
      -Q ^ 2 * kf_xs Q 1 3 2 m = (kf_seqO Q 1 (-Q ^ 2) (1 + Q) (-Q ^ 2 - Q ^ 3 - Q ^ 4) m).2 := by
  obtain ⟨h12, h23, h32, -, -, -⟩ := kf_X1v Q hQ
  obtain ⟨a1, -, a3⟩ := kf_SS Q hQ 2 1 1 1 (by norm_num) (by norm_num) 0
  simp only [kf_xs_zero, Nat.cast_one, show (5 : ℤ) - 2 = 3 by norm_num, h12, h23, h32] at a1 a3
  exact kf_seqO_uniq Q _ _ _ _ (fun m ↦ kf_xs Q 1 1 2 m) (fun m ↦ -Q ^ 2 * kf_xs Q 1 3 2 m)
    (by simp [kf_xs_zero, h12, h32]) (by simp only [a1, a3]; constructor <;> ring)
    (fun m ↦ by linear_combination (kf_E123 Q hQ 2 1 1 1 (by norm_num) (by norm_num) m).1)
    (fun m ↦ by linear_combination (-Q ^ 2) * (kf_E123 Q hQ 2 1 1 1 (by norm_num)
      (by norm_num) m).2.1) m

/-- The case `s = 4`: `(x₁, −x₃)` is `(B, e°)`. -/
lemma kf_T137_s4 (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_xs Q 1 1 4 m = kf_B Q m ∧ -kf_xs Q 1 3 4 m = kf_eo Q m := by
  obtain ⟨-, -, -, h14, h21, h34⟩ := kf_X1v Q hQ
  obtain ⟨a1, -, a3⟩ := kf_SS Q hQ 4 1 0 2 (by norm_num) (by norm_num) 0
  simp only [kf_xs_zero, Nat.cast_one, show (5 : ℤ) - 4 = 1 by norm_num, h14, h21, h34] at a1 a3
  exact kf_seqO_uniq Q _ _ _ _ (fun m ↦ kf_xs Q 1 1 4 m) (fun m ↦ -kf_xs Q 1 3 4 m)
    (by simp [kf_xs_zero, h14, h34]) (by simp only [a1, a3]; constructor <;> ring)
    (fun m ↦ by linear_combination (kf_E123 Q hQ 4 1 0 2 (by norm_num) (by norm_num) m).1)
    (fun m ↦ by linear_combination (-1 : K) * (kf_E123 Q hQ 4 1 0 2 (by norm_num)
      (by norm_num) m).2.1) m

/-- `(A + (1 + Q)B, c° + (1 + Q)e°)` solves the odd system with the initial values
`(1, −Q²)`, `(1 + Q, −Q² − Q³ − Q⁴)`. -/
lemma kf_AB_seqO (Q : K) (m : ℕ) :
    kf_A Q m + (1 + Q) * kf_B Q m =
        (kf_seqO Q 1 (-Q ^ 2) (1 + Q) (-Q ^ 2 - Q ^ 3 - Q ^ 4) m).1 ∧
      kf_co Q m + (1 + Q) * kf_eo Q m =
        (kf_seqO Q 1 (-Q ^ 2) (1 + Q) (-Q ^ 2 - Q ^ 3 - Q ^ 4) m).2 := by
  refine kf_seqO_uniq Q _ _ _ _ (fun m ↦ kf_A Q m + (1 + Q) * kf_B Q m)
    (fun m ↦ kf_co Q m + (1 + Q) * kf_eo Q m) ?_ ?_ (fun m ↦ ?_) (fun m ↦ ?_) m
  · simp [kf_A, kf_B, kf_co, kf_eo, kf_seqO]; ring
  · simp [kf_A, kf_B, kf_co, kf_eo, kf_seqO]; ring
  · simp only [kf_A, kf_B, kf_co, kf_eo, kf_seqO]; ring
  · simp only [kf_A, kf_B, kf_co, kf_eo, kf_seqO]; ring

/-- **Theorem 137 (a)**: for all `m ≥ 0`, `a_m = X_{2m}(1, 1)`, `b_m = −X_{2m}(1, 3)`,
`c_m = −Q²·X_{2m}(3, 1)`, `e_m = X_{2m}(3, 3)`, `A_m + (1 + Q)B_m = X_{2m+1}(1, 2)`,
`B_m = X_{2m+1}(1, 4)`, `c°_m + (1 + Q)e°_m = −Q²·X_{2m+1}(3, 2)`, `e°_m = −X_{2m+1}(3, 4)`.
Over a field `K` with `Q ≠ 0`; the sequences are those of Theorems 131 (b) and 132 (b)

Scope: over a field `K` with `Q ≠ 0` (the addendum: polynomials in `Q`); `a, b, c, e`, `A, B, c°,
e°` are `kf_a`, …, `kf_eo` (recurrences and initial values of Theorems 131 (b), 132 (b)), `X_L(r,
s)` is `kf_X`; nothing is left out.

[formalises: v142 Theorem 137 (a)] -/
theorem kf_thm137a (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_a Q m = kf_X Q (2 * m) 1 1 ∧ kf_b Q m = -kf_X Q (2 * m) 1 3 ∧
    kf_c Q m = -Q ^ 2 * kf_X Q (2 * m) 3 1 ∧ kf_ee Q m = kf_X Q (2 * m) 3 3 ∧
    kf_A Q m + (1 + Q) * kf_B Q m = kf_X Q (2 * m + 1) 1 2 ∧
    kf_B Q m = kf_X Q (2 * m + 1) 1 4 ∧
    kf_co Q m + (1 + Q) * kf_eo Q m = -Q ^ 2 * kf_X Q (2 * m + 1) 3 2 ∧
    kf_eo Q m = -kf_X Q (2 * m + 1) 3 4 := by
  obtain ⟨s1a, s1c⟩ := kf_T137_s1 Q hQ m
  obtain ⟨s3b, s3e⟩ := kf_T137_s3 Q hQ m
  obtain ⟨s2a, s2c⟩ := kf_T137_s2 Q hQ m
  obtain ⟨s4b, s4e⟩ := kf_T137_s4 Q hQ m
  obtain ⟨ab1, ab2⟩ := kf_AB_seqO Q m
  simp only [kf_xs, Nat.cast_zero, Nat.cast_one, add_zero] at s1a s1c s3b s3e s2a s2c s4b s4e
  refine ⟨s1a.symm, ?_, s1c.symm, s3e.symm, ab1.trans s2a.symm, s4b.symm, ab2.trans s2c.symm,
    ?_⟩
  · rw [← s3b]
  · rw [← s4e]

/-! ## Theorem 137 (d) and Corollary 18 -/

lemma kf_T137_P (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_A Q m + (1 + Q) * kf_B Q m = kf_xs Q 1 1 2 m ∧
      kf_co Q m + (1 + Q) * kf_eo Q m = -Q ^ 2 * kf_xs Q 1 3 2 m :=
  ⟨(kf_AB_seqO Q m).1.trans (kf_T137_s2 Q hQ m).1.symm,
    (kf_AB_seqO Q m).2.trans (kf_T137_s2 Q hQ m).2.symm⟩

/-- **Theorem 137 (d)**: the first-order relations
`c_{m+1} − c_m = −Q·a_{m+1} + Q(1 − Q^{2m+1})·a_m`, the same for `(b, e)`,
`c°_{m+1} − c°_m = −Q²·A_{m+1} + Q²(1 − Q^{2m+2})·A_m` and the same for `(B, e°)`. Over a field
`K` with `Q ≠ 0`

Scope: over a field `K` with `Q ≠ 0`; the sequences are `kf_a`, …, `kf_eo` of Theorems 131 (b), 132
(b); nothing is left out.

[formalises: v142 Theorem 137 (d)] -/
theorem kf_thm137d (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_c Q (m + 1) - kf_c Q m = -Q * kf_a Q (m + 1) + Q * (1 - Q ^ (2 * m + 1)) * kf_a Q m ∧
    kf_ee Q (m + 1) - kf_ee Q m = -Q * kf_b Q (m + 1) + Q * (1 - Q ^ (2 * m + 1)) * kf_b Q m ∧
    kf_co Q (m + 1) - kf_co Q m =
      -Q ^ 2 * kf_A Q (m + 1) + Q ^ 2 * (1 - Q ^ (2 * m + 2)) * kf_A Q m ∧
    kf_eo Q (m + 1) - kf_eo Q m =
      -Q ^ 2 * kf_B Q (m + 1) + Q ^ 2 * (1 - Q ^ (2 * m + 2)) * kf_B Q m := by
  have dc : kf_c Q (m + 1) - kf_c Q m =
      -Q * kf_a Q (m + 1) + Q * (1 - Q ^ (2 * m + 1)) * kf_a Q m := by
    rw [← (kf_T137_s1 Q hQ m).1, ← (kf_T137_s1 Q hQ m).2, ← (kf_T137_s1 Q hQ (m + 1)).1,
      ← (kf_T137_s1 Q hQ (m + 1)).2]
    linear_combination (-Q) * (kf_E123 Q hQ 1 0 1 0 (by norm_num) (by norm_num) m).2.2
  have de : kf_ee Q (m + 1) - kf_ee Q m =
      -Q * kf_b Q (m + 1) + Q * (1 - Q ^ (2 * m + 1)) * kf_b Q m := by
    rw [← (kf_T137_s3 Q hQ m).1, ← (kf_T137_s3 Q hQ m).2, ← (kf_T137_s3 Q hQ (m + 1)).1,
      ← (kf_T137_s3 Q hQ (m + 1)).2]
    linear_combination (kf_E123 Q hQ 3 0 0 1 (by norm_num) (by norm_num) m).2.2
  have deo : kf_eo Q (m + 1) - kf_eo Q m =
      -Q ^ 2 * kf_B Q (m + 1) + Q ^ 2 * (1 - Q ^ (2 * m + 2)) * kf_B Q m := by
    rw [← (kf_T137_s4 Q hQ m).1, ← (kf_T137_s4 Q hQ m).2, ← (kf_T137_s4 Q hQ (m + 1)).1,
      ← (kf_T137_s4 Q hQ (m + 1)).2]
    linear_combination (-1 : K) * (kf_E123 Q hQ 4 1 0 2 (by norm_num) (by norm_num) m).2.2
  have dR : (kf_co Q (m + 1) + (1 + Q) * kf_eo Q (m + 1)) - (kf_co Q m + (1 + Q) * kf_eo Q m) =
      -Q ^ 2 * (kf_A Q (m + 1) + (1 + Q) * kf_B Q (m + 1)) +
        Q ^ 2 * (1 - Q ^ (2 * m + 2)) * (kf_A Q m + (1 + Q) * kf_B Q m) := by
    rw [(kf_T137_P Q hQ m).1, (kf_T137_P Q hQ m).2, (kf_T137_P Q hQ (m + 1)).1,
      (kf_T137_P Q hQ (m + 1)).2]
    linear_combination (-Q) * (kf_E123 Q hQ 2 1 1 1 (by norm_num) (by norm_num) m).2.2
  exact ⟨dc, de, by linear_combination dR - (1 + Q) * deo, deo⟩

/-- **Corollary 18**: for all `i, m ≥ 0`,
`J(i, m+1) − J(i, m) = −Q·K(i, m+1) + Q(1 − Q^{2m+1})·K(i, m)` and
`J°(i, m+1) − J°(i, m) = −Q·K°(i, m+1) + Q(1 − Q^{2m+2})·K°(i, m)`. Over a field `K` with
`Q ≠ 0`; `K, J, K°, J°` are the double sums of v137, v138

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K, J, K°, J°` are
the finite double sums `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`; nothing is left out.

[formalises: v142 Corollary 18] -/
theorem kf_cor18 (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) (m : ℕ) :
    kf_Jm Q i (m + 1) - kf_Jm Q i m =
      -Q * kf_K Q i (m + 1) + Q * (1 - Q ^ (2 * m + 1)) * kf_K Q i m ∧
    kf_Jo Q i (m + 1) - kf_Jo Q i m =
      -Q * kf_Ko Q i (m + 1) + Q * (1 - Q ^ (2 * m + 2)) * kf_Ko Q i m := by
  obtain ⟨dc, de, dco, deo⟩ := kf_thm137d Q hQ m
  obtain ⟨k0, j0⟩ := kf_thm131b Q hQ hi m
  obtain ⟨k1, j1⟩ := kf_thm131b Q hQ hi (m + 1)
  obtain ⟨u0, v0⟩ := kf_thm132b Q hQ hi m
  obtain ⟨u1, v1⟩ := kf_thm132b Q hQ hi (m + 1)
  refine ⟨?_, ?_⟩
  · rw [k0, j0, k1, j1]
    linear_combination kf_K Q i 0 * dc + kf_Jm Q i 0 * de
  · have h : Q * (kf_Jo Q i (m + 1) - kf_Jo Q i m -
        (-Q * kf_Ko Q i (m + 1) + Q * (1 - Q ^ (2 * m + 2)) * kf_Ko Q i m)) = 0 := by
      rw [u0, u1]
      linear_combination v1 - v0 + kf_Ko Q i 0 * dco + kf_Ko Q i 1 * deo
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hQ)

/-! ## Lemma P114 (e), (f) in the index `m` -/

lemma kf_zn (Q : K) (k c : ℕ) : Q ^ (-(k : ℤ) - c) = (Q ^ (k + c))⁻¹ := by
  rw [show -(k : ℤ) - c = -((k + c : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

lemma kf_xs_e1o (Q : K) (hQ : Q ≠ 0) (m : ℕ) {s s' : ℤ} (hs : s + s' = 5) (hp : 2 ∣ s) :
    kf_xs Q 1 1 s m = kf_xs Q 0 3 s' m := by
  simp only [kf_xs]
  rw [kf_Xe1 Q hQ (by omega) (by push_cast; omega),
    show 2 * (m : ℤ) + ((1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + ((0 : ℕ) : ℤ) by push_cast; ring,
    show 5 - s = s' by omega]

lemma kf_xs_e1e (Q : K) (hQ : Q ≠ 0) (m : ℕ) {s s' : ℤ} (hs : s + s' = 5)
    (hp : 2 ∣ s + 1) :
    kf_xs Q 0 1 s (m + 1) = kf_xs Q 1 3 s' m := by
  simp only [kf_xs]
  rw [kf_Xe1 Q hQ (by omega) (by push_cast; omega),
    show 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + ((1 : ℕ) : ℤ) by push_cast; ring,
    show 5 - s = s' by omega]

lemma kf_xs_e2o (Q : K) (hQ : Q ≠ 0) (m k : ℕ) {s s' : ℤ} (hs : s + s' = 5)
    (hk : 2 * (k : ℤ) = 2 * m - 1 + s) :
    kf_xs Q 1 2 s m = kf_xs Q 0 2 s' m + Q ^ k * kf_xs Q 0 1 s m := by
  simp only [kf_xs]
  rw [kf_Xe2 Q hQ (by omega) (by push_cast; omega),
    show 2 * (m : ℤ) + ((1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + ((0 : ℕ) : ℤ) by push_cast; ring,
    show 5 - s = s' by omega,
    show (2 * (m : ℤ) + ((1 : ℕ) : ℤ) - 2 + s) / 2 = (k : ℤ) by push_cast; omega, zpow_natCast]

lemma kf_xs_e2e (Q : K) (hQ : Q ≠ 0) (m k : ℕ) {s s' : ℤ} (hs : s + s' = 5)
    (hk : 2 * (k : ℤ) = 2 * m + s) :
    kf_xs Q 0 2 s (m + 1) = kf_xs Q 1 2 s' m + Q ^ k * kf_xs Q 1 1 s m := by
  simp only [kf_xs]
  rw [kf_Xe2 Q hQ (by omega) (by push_cast; omega),
    show 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + ((1 : ℕ) : ℤ) by push_cast; ring,
    show 5 - s = s' by omega,
    show (2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 2 + s) / 2 = (k : ℤ) by push_cast; omega,
    zpow_natCast]

lemma kf_xs_e4 (Q : K) (hQ : Q ≠ 0) (σ m k : ℕ) (hm : 1 ≤ 2 * m + σ) {s s' : ℤ}
    (hs : s + s' = 5) (hk : 2 * (k : ℤ) = 2 * m + σ - 4 + s) :
    kf_xs Q σ 4 s m = Q ^ k * kf_xs Q σ 1 s' m := by
  simp only [kf_xs]
  rw [(kf_Xe4 Q hQ (by omega) (by omega)).2, show 5 - s = s' by omega,
    show (2 * (m : ℤ) + σ - 4 + s) / 2 = (k : ℤ) by omega, zpow_natCast]

lemma kf_xs_De (Q : K) (hQ : Q ≠ 0) (m k₁ k₂ : ℕ) {s s' : ℤ} (hs : s + s' = 5)
    (hk₁ : 2 * (k₁ : ℤ) = 2 * m + 4 - s) (hk₂ : 2 * (k₂ : ℤ) = 2 * m + s) :
    kf_xs Q 0 2 s (m + 1) - kf_xs Q 0 2 s m =
      Q ^ k₁ * kf_xs Q 0 1 s' m + Q ^ k₂ * kf_xs Q 1 1 s m := by
  have h := kf_XD Q hQ (L := 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) (s := s) (by omega)
    (by push_cast; omega)
  rw [show 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 2 = 2 * (m : ℤ) + ((0 : ℕ) : ℤ) by
      push_cast; ring,
    show 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + ((1 : ℕ) : ℤ) by push_cast; ring,
    show 5 - s = s' by omega,
    show (2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + 2 - s) / 2 = (k₁ : ℤ) by push_cast; omega,
    show (2 * (m : ℤ) + ((0 : ℕ) : ℤ) + s) / 2 = (k₂ : ℤ) by push_cast; omega,
    zpow_natCast, zpow_natCast] at h
  simp only [kf_xs]
  exact h

lemma kf_xs_Do (Q : K) (hQ : Q ≠ 0) (m k₁ k₂ : ℕ) {s s' : ℤ} (hs : s + s' = 5)
    (hk₁ : 2 * (k₁ : ℤ) = 2 * m + 5 - s) (hk₂ : 2 * (k₂ : ℤ) = 2 * m + 1 + s) :
    kf_xs Q 1 2 s (m + 1) - kf_xs Q 1 2 s m =
      Q ^ k₁ * kf_xs Q 1 1 s' m + Q ^ k₂ * kf_xs Q 0 1 s (m + 1) := by
  have h := kf_XD Q hQ (L := 2 * ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) (s := s) (by omega)
    (by push_cast; omega)
  rw [show 2 * ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 2 = 2 * (m : ℤ) + ((1 : ℕ) : ℤ) by
      push_cast; ring,
    show 2 * ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 1 = 2 * ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by
      push_cast; ring,
    show 5 - s = s' by omega,
    show (2 * ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) + 2 - s) / 2 = (k₁ : ℤ) by push_cast; omega,
    show (2 * (m : ℤ) + ((1 : ℕ) : ℤ) + s) / 2 = (k₂ : ℤ) by push_cast; omega,
    zpow_natCast, zpow_natCast] at h
  simp only [kf_xs]
  exact h

/-! ## Theorem 137 (b) -/

lemma kf_zn2 (Q : K) (m : ℕ) : Q ^ (-(m : ℤ) - 2) = (Q ^ (m + 2))⁻¹ := kf_zn Q m 2

lemma kf_zn1 (Q : K) (m : ℕ) : Q ^ (-(m : ℤ) - 1) = (Q ^ (m + 1))⁻¹ := kf_zn Q m 1

/-- `g_m = X_{2m+1}(2, 1)`. -/
lemma kf_g_X (Q : K) (hQ : Q ≠ 0) (m : ℕ) : kf_g Q m = kf_xs Q 1 2 1 m := by
  have a3 := (kf_SS Q hQ 1 0 1 0 (by norm_num) (by norm_num) m).2.2
  rw [show (5 : ℤ) - 1 = 4 by norm_num] at a3
  rw [kf_g, ← (kf_T137_s1 Q hQ m).2, ← (kf_T137_s1 Q hQ (m + 1)).2,
    show -(m : ℤ) - 2 = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    kf_xs_e2o Q hQ m m (s' := 4) (by norm_num) (by ring)]
  field_simp
  linear_combination Q ^ 2 * a3

/-- `h_m = −Q⁻¹·X_{2m+1}(2, 3)`. -/
lemma kf_h_X (Q : K) (hQ : Q ≠ 0) (m : ℕ) : kf_h Q m = -Q⁻¹ * kf_xs Q 1 2 3 m := by
  have a3 := (kf_SS Q hQ 3 0 0 1 (by norm_num) (by norm_num) m).2.2
  rw [show (5 : ℤ) - 3 = 2 by norm_num] at a3
  rw [kf_h, ← (kf_T137_s3 Q hQ m).2, ← (kf_T137_s3 Q hQ (m + 1)).2,
    show -(m : ℤ) - 2 = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    kf_xs_e2o Q hQ m (m + 1) (s' := 2) (by norm_num) (by push_cast; ring)]
  field_simp
  linear_combination (-Q) * a3

/-- `g°_m + (1 + Q)h°_m = X_{2m}(2, 2)`. -/
lemma kf_goho_X (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_go Q m + (1 + Q) * kf_ho Q m = kf_xs Q 0 2 2 m := by
  rcases m with _ | k
  · rw [kf_xs_zero, Nat.cast_zero, (kf_X0v Q).2.1]; simp [kf_go, kf_ho]
  have a3 := (kf_SS Q hQ 2 1 1 1 (by norm_num) (by norm_num) k).2.2
  rw [show (5 : ℤ) - 2 = 3 by norm_num] at a3
  have r0 := (kf_T137_P Q hQ k).2
  have r1 := (kf_T137_P Q hQ (k + 1)).2
  simp only [kf_go, kf_ho]
  rw [show -((k + 1 : ℕ) : ℤ) - 2 = -((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    kf_xs_e2e Q hQ k (k + 1) (s' := 3) (by norm_num) (by push_cast; ring)]
  field_simp
  linear_combination r0 - r1 + Q ^ 2 * a3

/-- `h°_m = Q⁻¹·X_{2m}(2, 4)`. -/
lemma kf_ho_X (Q : K) (hQ : Q ≠ 0) (m : ℕ) : kf_ho Q m = Q⁻¹ * kf_xs Q 0 2 4 m := by
  rcases m with _ | k
  · rw [kf_xs_zero, Nat.cast_zero, (kf_X0v Q).2.2.2.2.2]; simp [kf_ho]
  have a3 := (kf_SS Q hQ 4 1 0 2 (by norm_num) (by norm_num) k).2.2
  rw [show (5 : ℤ) - 4 = 1 by norm_num] at a3
  simp only [kf_ho]
  rw [← (kf_T137_s4 Q hQ k).2, ← (kf_T137_s4 Q hQ (k + 1)).2,
    show -((k + 1 : ℕ) : ℤ) - 2 = -((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    kf_xs_e2e Q hQ k (k + 2) (s' := 1) (by norm_num) (by push_cast; ring)]
  field_simp
  linear_combination Q * a3

lemma kf_xs_e4z (Q : K) (hQ : Q ≠ 0) (σ m : ℕ) (hm : 1 ≤ 2 * m + σ) {s s' k : ℤ}
    (hs : s + s' = 5) (hk : 2 * k = 2 * m + σ - 4 + s) :
    kf_xs Q σ 4 s m = Q ^ k * kf_xs Q σ 1 s' m := by
  simp only [kf_xs]
  rw [(kf_Xe4 Q hQ (by omega) (by omega)).2, show 5 - s = s' by omega,
    show (2 * (m : ℤ) + σ - 4 + s) / 2 = k by omega]

/-- `G_n = X_{2n+3}(1, 4) = X_{2n+2}(3, 1) = Q^{−n}·X_{2n+3}(4, 1)`, `n = n' − 1`. -/
lemma kf_G_X (Q : K) (hQ : Q ≠ 0) (n' : ℕ) :
    kf_G Q n' = kf_xs Q 1 1 4 n' ∧ kf_G Q n' = kf_xs Q 0 3 1 n' ∧
      kf_G Q n' = Q ^ (1 - (n' : ℤ)) * kf_xs Q 1 4 1 n' := by
  have hG : kf_G Q n' = kf_xs Q 1 1 4 n' := by
    have D := kf_xs_Do Q hQ n' (n' + 2) (n' + 1) (s := 1) (s' := 4) (by norm_num)
      (by push_cast; ring) (by push_cast; ring)
    rw [sub_eq_iff_eq_add] at D
    rw [kf_G, kf_g_X Q hQ, kf_g_X Q hQ, ← (kf_T137_s1 Q hQ (n' + 1)).1, kf_zn2, D]
    field_simp
    ring
  refine ⟨hG, hG.trans (kf_xs_e1o Q hQ n' (by norm_num) (by norm_num)), ?_⟩
  rw [kf_xs_e4z Q hQ 1 n' (by omega) (s' := 4) (k := (n' : ℤ) - 1) (by norm_num)
    (by push_cast; ring), ← mul_assoc, ← zpow_add₀ hQ, show 1 - (n' : ℤ) + (n' - 1) = 0 by ring,
    zpow_zero, one_mul, hG]

/-- `H_n = −Q⁻²·X_{2n+3}(1, 2) = −Q⁻²·X_{2n+2}(3, 3) = −Q^{−n−3}·X_{2n+3}(4, 3)`,
`n = n' − 1`. -/
lemma kf_H_X (Q : K) (hQ : Q ≠ 0) (n' : ℕ) :
    kf_H Q n' = -(Q ^ 2)⁻¹ * kf_xs Q 1 1 2 n' ∧ kf_H Q n' = -(Q ^ 2)⁻¹ * kf_xs Q 0 3 3 n' ∧
      kf_H Q n' = -Q ^ (-(n' : ℤ) - 2) * kf_xs Q 1 4 3 n' := by
  have hH : kf_H Q n' = -(Q ^ 2)⁻¹ * kf_xs Q 1 1 2 n' := by
    have D := kf_xs_Do Q hQ n' (n' + 1) (n' + 2) (s := 3) (s' := 2) (by norm_num)
      (by push_cast; ring) (by push_cast; ring)
    rw [sub_eq_iff_eq_add] at D
    rw [kf_H, kf_h_X Q hQ, kf_h_X Q hQ, ← (kf_T137_s3 Q hQ (n' + 1)).1, kf_zn2, D]
    field_simp
    ring
  refine ⟨hH, hH.trans (by rw [kf_xs_e1o Q hQ n' (s' := 3) (by norm_num) (by norm_num)]), ?_⟩
  rw [kf_xs_e4 Q hQ 1 n' n' (by omega) (s' := 2) (by norm_num) (by push_cast; ring), hH,
    kf_zn2]
  field_simp
  ring

/-- `G°_n + (1 + Q)H°_n = X_{2n+2}(1, 3) = Q^{−n}·X_{2n+2}(4, 2)`, and `= X_{2n+1}(3, 2)` for
`n ≥ 0`, `n = n' − 1`. -/
lemma kf_GoHo_X (Q : K) (hQ : Q ≠ 0) (n' : ℕ) :
    kf_Go Q n' + (1 + Q) * kf_Ho Q n' = kf_xs Q 0 1 3 n' ∧
      kf_Go Q n' + (1 + Q) * kf_Ho Q n' = Q ^ (1 - (n' : ℤ)) * kf_xs Q 0 4 2 n' ∧
      (∀ j : ℕ, n' = j + 1 → kf_Go Q n' + (1 + Q) * kf_Ho Q n' = kf_xs Q 1 3 2 j) := by
  have h : kf_Go Q n' + (1 + Q) * kf_Ho Q n' = kf_xs Q 0 1 3 n' := by
    have D := kf_xs_De Q hQ n' (n' + 1) (n' + 1) (s := 2) (s' := 3) (by norm_num)
      (by push_cast; ring) (by push_cast; ring)
    have P1 := kf_goho_X Q hQ (n' + 1)
    have P0 := kf_goho_X Q hQ n'
    have hAB := (kf_T137_P Q hQ n').1
    have hZ : (Q ^ (n' + 1))⁻¹ * Q ^ (n' + 1) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hQ)
    rw [kf_Go, kf_Ho, kf_zn1]
    linear_combination (Q ^ (n' + 1))⁻¹ * (P1 - P0) - hAB + (Q ^ (n' + 1))⁻¹ * D +
      (kf_xs Q 0 1 3 n' + kf_xs Q 1 1 2 n') * hZ
  refine ⟨h, ?_, fun j hj ↦ ?_⟩
  · rcases n' with _ | j
    · rw [h, kf_xs_zero, kf_xs_zero, Nat.cast_zero, (kf_X0v Q).2.2.2.1,
        kf_X_zero Q (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · rw [kf_xs_e4z Q hQ 0 (j + 1) (by omega) (s' := 3) (k := (j : ℤ)) (by norm_num)
        (by push_cast; ring), ← mul_assoc, ← zpow_add₀ hQ,
        show 1 - ((j + 1 : ℕ) : ℤ) + j = 0 by push_cast; ring, zpow_zero, one_mul, h]
  · subst hj
    rw [h, kf_xs_e1e Q hQ j (s' := 2) (by norm_num) (by norm_num)]

/-- `H°_n = Q⁻²·X_{2n+2}(1, 1) = Q^{−n−3}·X_{2n+2}(4, 4)`, and `= Q⁻²·X_{2n+1}(3, 4)` for
`n ≥ 0`, `n = n' − 1`. -/
lemma kf_Ho_X (Q : K) (hQ : Q ≠ 0) (n' : ℕ) :
    kf_Ho Q n' = (Q ^ 2)⁻¹ * kf_xs Q 0 1 1 n' ∧
      kf_Ho Q n' = Q ^ (-(n' : ℤ) - 2) * kf_xs Q 0 4 4 n' ∧
      (∀ j : ℕ, n' = j + 1 → kf_Ho Q n' = (Q ^ 2)⁻¹ * kf_xs Q 1 3 4 j) := by
  have h : kf_Ho Q n' = (Q ^ 2)⁻¹ * kf_xs Q 0 1 1 n' := by
    have D := kf_xs_De Q hQ n' n' (n' + 2) (s := 4) (s' := 1) (by norm_num)
      (by ring) (by push_cast; ring)
    rw [sub_eq_iff_eq_add] at D
    rw [kf_Ho, kf_ho_X Q hQ, kf_ho_X Q hQ, ← (kf_T137_s4 Q hQ n').1, D,
      kf_zn1]
    field_simp
    ring
  refine ⟨h, ?_, fun j hj ↦ ?_⟩
  · rcases n' with _ | j
    · rw [h, kf_xs_zero, kf_xs_zero, Nat.cast_zero, (kf_X0v Q).1,
        kf_X_zero Q (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · rw [kf_xs_e4 Q hQ 0 (j + 1) (j + 1) (by omega) (s' := 1) (by norm_num) (by push_cast; ring),
        h, kf_zn2]
      field_simp
      ring
  · subst hj
    rw [h, kf_xs_e1e Q hQ j (s' := 4) (by norm_num) (by norm_num)]

/-- **Theorem 137 (b)**: for all `m ≥ 0` and `n ≥ −1` (`n' = n + 1 ≥ 0`), with
`kf_xs Q σ r s m = X_{2m+σ}(r, s)`: `g_m = X_{2m+1}(2, 1)`, `h_m = −Q⁻¹·X_{2m+1}(2, 3)`,
`g°_m + (1 + Q)h°_m = X_{2m}(2, 2)`, `h°_m = Q⁻¹·X_{2m}(2, 4)`, and the formulas for `G_n`,
`H_n`, `G°_n + (1 + Q)H°_n`, `H°_n` (each in all its forms). Over a field `K` with `Q ≠ 0`; the
sequences are those of Theorems 133 (b) and 134 (b)

Scope: over a field `K` with `Q ≠ 0`; `g, h, g°, h°, G, H, G°, H°` are `kf_g`, …, `kf_Ho` (v139,
indexed by `n' = n + 1` for `G, H, G°, H°`), `kf_xs Q σ r s m = X_{2m+σ}(r, s)`; nothing is left
out.

[formalises: v142 Theorem 137 (b)] -/
theorem kf_thm137b (Q : K) (hQ : Q ≠ 0) (m n' : ℕ) :
    kf_g Q m = kf_xs Q 1 2 1 m ∧ kf_h Q m = -Q⁻¹ * kf_xs Q 1 2 3 m ∧
    kf_go Q m + (1 + Q) * kf_ho Q m = kf_xs Q 0 2 2 m ∧ kf_ho Q m = Q⁻¹ * kf_xs Q 0 2 4 m ∧
    (kf_G Q n' = kf_xs Q 1 1 4 n' ∧ kf_G Q n' = kf_xs Q 0 3 1 n' ∧
      kf_G Q n' = Q ^ (1 - (n' : ℤ)) * kf_xs Q 1 4 1 n') ∧
    (kf_H Q n' = -(Q ^ 2)⁻¹ * kf_xs Q 1 1 2 n' ∧ kf_H Q n' = -(Q ^ 2)⁻¹ * kf_xs Q 0 3 3 n' ∧
      kf_H Q n' = -Q ^ (-(n' : ℤ) - 2) * kf_xs Q 1 4 3 n') ∧
    (kf_Go Q n' + (1 + Q) * kf_Ho Q n' = kf_xs Q 0 1 3 n' ∧
      kf_Go Q n' + (1 + Q) * kf_Ho Q n' = Q ^ (1 - (n' : ℤ)) * kf_xs Q 0 4 2 n' ∧
      (∀ j : ℕ, n' = j + 1 → kf_Go Q n' + (1 + Q) * kf_Ho Q n' = kf_xs Q 1 3 2 j)) ∧
    (kf_Ho Q n' = (Q ^ 2)⁻¹ * kf_xs Q 0 1 1 n' ∧
      kf_Ho Q n' = Q ^ (-(n' : ℤ) - 2) * kf_xs Q 0 4 4 n' ∧
      (∀ j : ℕ, n' = j + 1 → kf_Ho Q n' = (Q ^ 2)⁻¹ * kf_xs Q 1 3 4 j)) :=
  ⟨kf_g_X Q hQ m, kf_h_X Q hQ m, kf_goho_X Q hQ m, kf_ho_X Q hQ m, kf_G_X Q hQ n',
    kf_H_X Q hQ n', kf_GoHo_X Q hQ n', kf_Ho_X Q hQ n'⟩

end MockTheta.K4
