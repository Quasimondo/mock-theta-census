module

public import MockTheta.N45T289
import Mathlib.Tactic

/-!
# v259 Theorem 290: the state integral on the whole lattice `b·ℤ + b⁻¹·ℤ`

Notation of v12/v18 (`N21Defs.lean`): `Im x > 0`, `b = x^{1/2}` (`Z9.z9_b`), `q = e(x)`
(`qOf x`), `p = e^{−πi/x}` (`N21.n21_p`), `I(u) = n21_I x δ u`. The numbers `λ_{m,n}` are
defined (`n50_lam`) by the two three-term recurrences of (B1), run forwards and backwards from
the four values of v259 Theorem 289:

* `n50_lat_zseq A B y₀ y₁ : ℤ → ℂ` is the solution of `y_m = A_m·(y_{m+1} + B·y_{m+2})` with
  `y_0 = y₀`, `y_1 = y₁` (forwards `y_{m+2} = (y_m/A_m − y_{m+1})/B`, backwards directly);
  `n50_lat_zseq_rec` (it solves the recurrence) and `n50_lat_unique` (it is the only solution);
* rows `n = 0, 1`: `A_m = q^m·q^{1/2}`, `B = q^{1/2}` from `λ_{0,0} = 1`, `λ_{1,0}` resp.
  `λ_{0,1}`, `λ_{1,1}`; columns: `A_n = p^{−2n−1}`, `B = p⁻¹` from the two rows;
* `n50_lat_Esp`: the `ℤ`-span of the functions `x ↦ κ·e^{πi(αx + β/x)}`, `κ ∈ {1, φ}`, `α, β ∈ ℚ`,
  that is, the finite sums of such terms with `κ ∈ ℤ[φ]`; it is closed under multiplication by
  `φ` and by the exponentials (`n50_lat_Esp_mulE`, `n50_lat_Esp_mulφ`).

`n50_theorem290`: `I(m·b + n/b) = λ_{m,n}·I(0)` for all `m, n ∈ ℤ`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular MockTheta.N21
open scoped Real

noncomputable section

namespace MockTheta.N50

/-! ### Two-sided solutions of a three-term recurrence -/

/-- Forward pairs `(y_k, y_{k+1})`, `k ≥ 0`. -/
def n50_lat_fw (A : ℤ → ℂ) (B y₀ y₁ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (y₀, y₁)
  | k + 1 => ((n50_lat_fw A B y₀ y₁ k).2,
      ((n50_lat_fw A B y₀ y₁ k).1 / A k - (n50_lat_fw A B y₀ y₁ k).2) / B)

/-- Backward pairs `(y_{−k}, y_{−k+1})`, `k ≥ 0`. -/
def n50_lat_bw (A : ℤ → ℂ) (B y₀ y₁ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (y₀, y₁)
  | k + 1 => (A (-(k : ℤ) - 1) * ((n50_lat_bw A B y₀ y₁ k).1 + B * (n50_lat_bw A B y₀ y₁ k).2),
      (n50_lat_bw A B y₀ y₁ k).1)

/-- The solution `(y_m)_{m ∈ ℤ}` of `y_m = A_m·(y_{m+1} + B·y_{m+2})` with `y_0 = y₀`,
`y_1 = y₁`. -/
def n50_lat_zseq (A : ℤ → ℂ) (B y₀ y₁ : ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then (n50_lat_fw A B y₀ y₁ m.toNat).1 else (n50_lat_bw A B y₀ y₁ (-m).toNat).1

section Zseq

variable (A : ℤ → ℂ) (B y₀ y₁ : ℂ)

lemma n50_lat_zseq_nat (k : ℕ) : n50_lat_zseq A B y₀ y₁ k = (n50_lat_fw A B y₀ y₁ k).1 := by
  simp [n50_lat_zseq]

lemma n50_lat_zseq_neg (k : ℕ) :
    n50_lat_zseq A B y₀ y₁ (-(k : ℤ)) = (n50_lat_bw A B y₀ y₁ k).1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [n50_lat_zseq, n50_lat_fw, n50_lat_bw]
  · have : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    simp only [n50_lat_zseq, this, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma n50_lat_zseq_zero : n50_lat_zseq A B y₀ y₁ 0 = y₀ := by
  simpa [n50_lat_fw] using n50_lat_zseq_nat A B y₀ y₁ 0

lemma n50_lat_zseq_one : n50_lat_zseq A B y₀ y₁ 1 = y₁ := by
  simpa [n50_lat_fw] using n50_lat_zseq_nat A B y₀ y₁ 1

lemma n50_lat_bw_snd (k : ℕ) :
    (n50_lat_bw A B y₀ y₁ k).2 = n50_lat_zseq A B y₀ y₁ (1 - k) := by
  cases k with
  | zero => simp [n50_lat_bw, n50_lat_zseq_one]
  | succ j =>
    rw [show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring, n50_lat_zseq_neg]
    rfl

/-- The two-sided sequence solves the recurrence. -/
theorem n50_lat_zseq_rec (hA : ∀ m, A m ≠ 0) (hB : B ≠ 0) (m : ℤ) :
    n50_lat_zseq A B y₀ y₁ m =
      A m * (n50_lat_zseq A B y₀ y₁ (m + 1) + B * n50_lat_zseq A B y₀ y₁ (m + 2)) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      n50_lat_zseq_nat, n50_lat_zseq_nat, n50_lat_zseq_nat]
    simp only [n50_lat_fw]
    have := hA k
    field_simp
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    subst hk
    rw [n50_lat_zseq_neg, show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring,
      n50_lat_zseq_neg, show -((k + 1 : ℕ) : ℤ) + 2 = 1 - (k : ℤ) by push_cast; ring,
      ← n50_lat_bw_snd]
    simp only [n50_lat_bw]
    congr 1
    push_cast; ring_nf

/-- Two solutions of the recurrence which agree at `0` and `1` agree everywhere. -/
theorem n50_lat_unique {A : ℤ → ℂ} {B : ℂ} (hA : ∀ m, A m ≠ 0) (hB : B ≠ 0) {f g : ℤ → ℂ}
    (hf : ∀ m, f m = A m * (f (m + 1) + B * f (m + 2)))
    (hg : ∀ m, g m = A m * (g (m + 1) + B * g (m + 2))) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  have key : ∀ m : ℤ, f m = g m ∧ f (m + 1) = g (m + 1) := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have e1 := hf i
      have e2 := hg i
      rw [ih.1, ih.2] at e1
      have hAi := hA i
      have h3 : f (i + 2) = g (i + 2) := by
        have := e1.symm.trans e2
        have h' : A i * B * (f (i + 2) - g (i + 2)) = 0 := by linear_combination this
        have := (mul_eq_zero.1 h').resolve_left (mul_ne_zero hAi hB)
        linear_combination this
      rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]
      exact h3
    | pred i ih =>
      refine ⟨?_, by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1⟩
      rw [hf, hg, show -(i : ℤ) - 1 + 1 = -i by ring, show -(i : ℤ) - 1 + 2 = -i + 1 by ring,
        ih.1, ih.2]
  funext m
  exact (key m).1

/-- A solution of the recurrence is the two-sided sequence of its values at `0`, `1`. -/
theorem n50_lat_eq_zseq {A : ℤ → ℂ} {B : ℂ} (hA : ∀ m, A m ≠ 0) (hB : B ≠ 0) {f : ℤ → ℂ}
    (hf : ∀ m, f m = A m * (f (m + 1) + B * f (m + 2))) :
    f = n50_lat_zseq A B (f 0) (f 1) :=
  n50_lat_unique hA hB hf (n50_lat_zseq_rec A B _ _ hA hB)
    (n50_lat_zseq_zero A B _ _).symm (n50_lat_zseq_one A B _ _).symm

end Zseq

/-! ### Finite sums of exponentials with coefficients in `ℤ[φ]` -/

/-- `x ↦ e^{πi(αx + β/x)}`. -/
def n50_latE (α β : ℚ) (x : ℂ) : ℂ := cexp (π * I * ((α : ℂ) * x + (β : ℂ) / x))

/-- The generators `x ↦ e^{πi(αx + β/x)}` and `x ↦ φ·e^{πi(αx + β/x)}`. -/
def n50_lat_gen : Set (ℂ → ℂ) :=
  {f | ∃ α β : ℚ, f = n50_latE α β ∨ f = fun x ↦ (Real.goldenRatio : ℂ) * n50_latE α β x}

/-- The finite sums `Σ κ_j·e^{πi(α_j x + β_j/x)}` with `κ_j ∈ ℤ[φ]`, `α_j, β_j ∈ ℚ` (functions
of `x`): the `ℤ`-span of `n50_lat_gen`. -/
def n50_lat_Esp : Submodule ℤ (ℂ → ℂ) := Submodule.span ℤ n50_lat_gen

lemma n50_latE_mul (α β α₁ β₁ : ℚ) (x : ℂ) :
    n50_latE α β x * n50_latE α₁ β₁ x = n50_latE (α + α₁) (β + β₁) x := by
  rw [n50_latE, n50_latE, n50_latE, ← Complex.exp_add]; congr 1; push_cast; ring

lemma n50_latE_mem (α β : ℚ) : n50_latE α β ∈ n50_lat_Esp :=
  Submodule.subset_span ⟨α, β, Or.inl rfl⟩

lemma n50_lat_phiE_mem (α β : ℚ) :
    (fun x ↦ (Real.goldenRatio : ℂ) * n50_latE α β x) ∈ n50_lat_Esp :=
  Submodule.subset_span ⟨α, β, Or.inr rfl⟩

lemma n50_lat_gold_sq : (Real.goldenRatio : ℂ) * Real.goldenRatio = Real.goldenRatio + 1 := by
  have := Real.goldenRatio_sq
  rw [sq] at this
  exact_mod_cast this

lemma n50_lat_gold_inv : (Real.goldenRatio : ℂ)⁻¹ = Real.goldenRatio - 1 := by
  have h : (Real.goldenRatio : ℂ) * (Real.goldenRatio - 1) = 1 := by
    linear_combination n50_lat_gold_sq
  exact inv_eq_of_mul_eq_one_right h

/-- Multiplication by an exponential preserves `n50_lat_Esp`. -/
lemma n50_lat_Esp_mulE (α β : ℚ) {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) :
    (fun x ↦ n50_latE α β x * f x) ∈ n50_lat_Esp := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α₁, β₁, rfl | rfl⟩ := hg
    · simp only [n50_latE_mul]; exact n50_latE_mem _ _
    · simp only [mul_left_comm _ (Real.goldenRatio : ℂ), n50_latE_mul]
      exact n50_lat_phiE_mem _ _
  | zero => convert n50_lat_Esp.zero_mem using 1; funext x; simp
  | add g₁ g₂ _ _ h₁ h₂ =>
    convert n50_lat_Esp.add_mem h₁ h₂ using 1; funext x; simp [mul_add]
  | smul n g _ h =>
    have := n50_lat_Esp.smul_mem n h
    convert this using 1
    funext x; simp [zsmul_eq_mul]; ring

/-- Multiplication by `φ` preserves `n50_lat_Esp`. -/
lemma n50_lat_Esp_mulφ {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) :
    (fun x ↦ (Real.goldenRatio : ℂ) * f x) ∈ n50_lat_Esp := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α₁, β₁, rfl | rfl⟩ := hg
    · exact n50_lat_phiE_mem _ _
    · have := n50_lat_Esp.add_mem (n50_lat_phiE_mem α₁ β₁) (n50_latE_mem α₁ β₁)
      convert this using 1
      funext x; simp only [Pi.add_apply]; rw [← mul_assoc, n50_lat_gold_sq]; ring
  | zero => convert n50_lat_Esp.zero_mem using 1; funext x; simp
  | add g₁ g₂ _ _ h₁ h₂ =>
    convert n50_lat_Esp.add_mem h₁ h₂ using 1; funext x; simp [mul_add]
  | smul n g _ h =>
    have := n50_lat_Esp.smul_mem n h
    convert this using 1
    funext x; simp [zsmul_eq_mul]; ring

lemma n50_lat_Esp_mulφinv {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) :
    (fun x ↦ (Real.goldenRatio : ℂ)⁻¹ * f x) ∈ n50_lat_Esp := by
  have := n50_lat_Esp.sub_mem (n50_lat_Esp_mulφ hf) hf
  convert this using 1
  funext x; simp only [Pi.sub_apply]; rw [n50_lat_gold_inv]; ring

lemma n50_lat_Esp_neg {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) : (fun x ↦ -f x) ∈ n50_lat_Esp :=
  n50_lat_Esp.neg_mem hf

lemma n50_lat_Esp_one : (fun _ ↦ (1 : ℂ)) ∈ n50_lat_Esp := by
  convert n50_latE_mem 0 0 using 1
  funext x; simp [n50_latE]

/-- Functions in `n50_lat_Esp` are continuous at every `x ≠ 0`. -/
lemma n50_lat_Esp_continuousAt {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt f x₀ := by
  have hE : ∀ α β : ℚ, ContinuousAt (n50_latE α β) x₀ := fun α β ↦ by
    unfold n50_latE
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.mul continuousAt_id |>.add
        (continuousAt_const.div continuousAt_id hx₀)))
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α₁, β₁, rfl | rfl⟩ := hg
    · exact hE α₁ β₁
    · exact continuousAt_const.mul (hE α₁ β₁)
  | zero => exact continuousAt_const
  | add g₁ g₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul n g _ h => exact h.const_smul n

/-- The two-sided sequence of a recurrence whose coefficients are exponentials stays in
`n50_lat_Esp`. -/
theorem n50_lat_zseq_mem (A : ℂ → ℤ → ℂ) (B : ℂ → ℂ) (y₀ y₁ : ℂ → ℂ) (h₀ : y₀ ∈ n50_lat_Esp)
    (h₁ : y₁ ∈ n50_lat_Esp)
    (hA : ∀ m, ∀ f ∈ n50_lat_Esp, (fun x ↦ A x m * f x) ∈ n50_lat_Esp)
    (hAi : ∀ m, ∀ f ∈ n50_lat_Esp, (fun x ↦ f x / A x m) ∈ n50_lat_Esp)
    (hB : ∀ f ∈ n50_lat_Esp, (fun x ↦ B x * f x) ∈ n50_lat_Esp)
    (hBi : ∀ f ∈ n50_lat_Esp, (fun x ↦ f x / B x) ∈ n50_lat_Esp) (m : ℤ) :
    (fun x ↦ n50_lat_zseq (A x) (B x) (y₀ x) (y₁ x) m) ∈ n50_lat_Esp := by
  have hfw : ∀ k : ℕ, (fun x ↦ (n50_lat_fw (A x) (B x) (y₀ x) (y₁ x) k).1) ∈ n50_lat_Esp ∧
      (fun x ↦ (n50_lat_fw (A x) (B x) (y₀ x) (y₁ x) k).2) ∈ n50_lat_Esp := by
    intro k
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      exact hBi _ (n50_lat_Esp.sub_mem (hAi k _ ih.1) ih.2)
  have hbw : ∀ k : ℕ, (fun x ↦ (n50_lat_bw (A x) (B x) (y₀ x) (y₁ x) k).1) ∈ n50_lat_Esp ∧
      (fun x ↦ (n50_lat_bw (A x) (B x) (y₀ x) (y₁ x) k).2) ∈ n50_lat_Esp := by
    intro k
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      exact ⟨hA _ _ (n50_lat_Esp.add_mem ih.1 (hB _ ih.2)), ih.1⟩
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simpa only [n50_lat_zseq_nat] using (hfw k).1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    simpa only [n50_lat_zseq_neg] using (hbw k).1

/-! ### The numbers `λ_{m,n}` -/

/-- The row coefficient `q^m·q^{1/2}`. -/
def n50_lat_rowA (x : ℂ) (m : ℤ) : ℂ := qOf x ^ m * qOf (x / 2)

/-- The column coefficient `p^{−2n−1}`. -/
def n50_lat_colA (x : ℂ) (n : ℤ) : ℂ := n21_p x ^ (-2 * n - 1)

/-- `λ_{1,0} = φ⁻¹·q^{−3/10}`. -/
def n50_lat_l10 (x : ℂ) : ℂ := (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5))

/-- `λ_{0,1} = φ⁻¹·p^{3/5}`. -/
def n50_lat_l01 (x : ℂ) : ℂ := (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x)))

/-- `λ_{1,1} = −q^{−3/10}·p^{3/5}`. -/
def n50_lat_l11 (x : ℂ) : ℂ := -cexp (-(3 * π * I * (x + 1 / x) / 5))

/-- The rows `n = 0` (`y₀ = 1`, `y₁ = λ_{1,0}`) and `n = 1` (`y₀ = λ_{0,1}`, `y₁ = λ_{1,1}`):
solutions of `λ_m = q^{m+1/2}(λ_{m+1} + q^{1/2}λ_{m+2})`. -/
def n50_lat_row (x y₀ y₁ : ℂ) : ℤ → ℂ := n50_lat_zseq (n50_lat_rowA x) (qOf (x / 2)) y₀ y₁

/-- `λ_{m,n}` of v259 Theorem 290: the column `m` solves
`λ_n = p^{−2n−1}(λ_{n+1} + p⁻¹λ_{n+2})` with `λ_{m,0}`, `λ_{m,1}` from the two rows. -/
def n50_lam (x : ℂ) (m n : ℤ) : ℂ :=
  n50_lat_zseq (n50_lat_colA x) (n21_p x)⁻¹ (n50_lat_row x 1 (n50_lat_l10 x) m)
    (n50_lat_row x (n50_lat_l01 x) (n50_lat_l11 x) m) n

lemma n50_lat_rowA_ne (x : ℂ) (m : ℤ) : n50_lat_rowA x m ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (qOf_ne_zero _)) (qOf_ne_zero _)

lemma n50_lat_colA_ne (x : ℂ) (n : ℤ) : n50_lat_colA x n ≠ 0 := zpow_ne_zero _ (n21_p_ne x)

lemma n50_lat_rowA_E (x : ℂ) (m : ℤ) : n50_lat_rowA x m = n50_latE (2 * m + 1) 0 x := by
  rw [n50_lat_rowA, n50_latE, qOf, qOf, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n50_lat_colA_E (x : ℂ) (n : ℤ) : n50_lat_colA x n = n50_latE 0 (2 * n + 1) x := by
  rw [n50_lat_colA, n21_p_eq, n50_latE, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma n50_lat_qhalf_E (x : ℂ) : qOf (x / 2) = n50_latE 1 0 x := by
  rw [qOf, n50_latE]; congr 1; push_cast; ring

lemma n50_lat_pinv_E (x : ℂ) : (n21_p x)⁻¹ = n50_latE 0 1 x := by
  rw [n21_p_eq, n50_latE, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n50_latE_inv (α β : ℚ) (x : ℂ) : (n50_latE α β x)⁻¹ = n50_latE (-α) (-β) x := by
  rw [n50_latE, n50_latE, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n50_lat_Esp_divE (α β : ℚ) {f : ℂ → ℂ} (hf : f ∈ n50_lat_Esp) :
    (fun x ↦ f x / n50_latE α β x) ∈ n50_lat_Esp := by
  have := n50_lat_Esp_mulE (-α) (-β) hf
  convert this using 1
  funext x; rw [div_eq_mul_inv, n50_latE_inv, mul_comm]

lemma n50_lat_row_mem {y₀ y₁ : ℂ → ℂ} (h₀ : y₀ ∈ n50_lat_Esp) (h₁ : y₁ ∈ n50_lat_Esp) (m : ℤ) :
    (fun x ↦ n50_lat_row x (y₀ x) (y₁ x) m) ∈ n50_lat_Esp := by
  refine n50_lat_zseq_mem (fun x ↦ n50_lat_rowA x) (fun x ↦ qOf (x / 2)) y₀ y₁ h₀ h₁
    (fun m f hf ↦ ?_) (fun m f hf ↦ ?_) (fun f hf ↦ ?_) (fun f hf ↦ ?_) m
  · simp only [n50_lat_rowA_E]; exact n50_lat_Esp_mulE _ _ hf
  · simp only [n50_lat_rowA_E]; exact n50_lat_Esp_divE _ _ hf
  · simp only [n50_lat_qhalf_E]; exact n50_lat_Esp_mulE _ _ hf
  · simp only [n50_lat_qhalf_E]; exact n50_lat_Esp_divE _ _ hf

lemma n50_lat_l10_mem : n50_lat_l10 ∈ n50_lat_Esp := by
  have := n50_lat_Esp_mulφinv (n50_latE_mem (-3 / 5) 0)
  convert this using 1
  funext x; rw [n50_lat_l10, n50_latE]; congr 2; push_cast; ring

lemma n50_lat_l01_mem : n50_lat_l01 ∈ n50_lat_Esp := by
  have := n50_lat_Esp_mulφinv (n50_latE_mem 0 (-3 / 5))
  convert this using 1
  funext x; rw [n50_lat_l01, n50_latE]; congr 2; push_cast; field_simp; ring

lemma n50_lat_l11_mem : n50_lat_l11 ∈ n50_lat_Esp := by
  have := n50_lat_Esp_neg (n50_latE_mem (-3 / 5) (-3 / 5))
  convert this using 1
  funext x; rw [n50_lat_l11, n50_latE]; congr 2; push_cast; ring

/-- Every `λ_{m,n}` is a finite sum `Σ κ·e^{πi(αx + β/x)}`, `κ ∈ ℤ[φ]`, `α, β ∈ ℚ`. -/
theorem n50_lam_mem (m n : ℤ) : (fun x ↦ n50_lam x m n) ∈ n50_lat_Esp := by
  refine n50_lat_zseq_mem (fun x ↦ n50_lat_colA x) (fun x ↦ (n21_p x)⁻¹) _ _
    (n50_lat_row_mem n50_lat_Esp_one n50_lat_l10_mem m)
    (n50_lat_row_mem n50_lat_l01_mem n50_lat_l11_mem m)
    (fun m f hf ↦ ?_) (fun m f hf ↦ ?_) (fun f hf ↦ ?_) (fun f hf ↦ ?_) n
  · simp only [n50_lat_colA_E]; exact n50_lat_Esp_mulE _ _ hf
  · simp only [n50_lat_colA_E]; exact n50_lat_Esp_divE _ _ hf
  · simp only [n50_lat_pinv_E]; exact n50_lat_Esp_mulE _ _ hf
  · simp only [n50_lat_pinv_E]; exact n50_lat_Esp_divE _ _ hf

lemma n50_lam_row0 (x : ℂ) (m : ℤ) : n50_lam x m 0 = n50_lat_row x 1 (n50_lat_l10 x) m :=
  n50_lat_zseq_zero _ _ _ _

lemma n50_lam_row1 (x : ℂ) (m : ℤ) :
    n50_lam x m 1 = n50_lat_row x (n50_lat_l01 x) (n50_lat_l11 x) m :=
  n50_lat_zseq_one _ _ _ _

/-- The row recurrence for the rows `n = 0, 1` (every `x`). -/
lemma n50_lat_row_rec (x y₀ y₁ : ℂ) (m : ℤ) :
    n50_lat_row x y₀ y₁ m = qOf x ^ m * qOf (x / 2) *
      (n50_lat_row x y₀ y₁ (m + 1) + qOf (x / 2) * n50_lat_row x y₀ y₁ (m + 2)) :=
  n50_lat_zseq_rec _ _ _ _ (n50_lat_rowA_ne x) (qOf_ne_zero _) m

/-- The column recurrence (every `x`). -/
lemma n50_lam_col_rec (x : ℂ) (m n : ℤ) :
    n50_lam x m n = n21_p x ^ (-2 * n - 1) *
      (n50_lam x m (n + 1) + (n21_p x)⁻¹ * n50_lam x m (n + 2)) :=
  n50_lat_zseq_rec _ _ _ _ (n50_lat_colA_ne x) (inv_ne_zero (n21_p_ne x)) n

/-! ### The state integral on the lattice -/

variable {x : ℂ} {δ : ℝ}

lemma n50_exp_row (hx : 0 < x.im) (m n : ℤ) :
    cexp (2 * π * I * ((m : ℂ) * z9_b x + n / z9_b x) * z9_b x) = qOf x ^ m := by
  have hb := z9_b_ne_zero hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have e : ((m : ℂ) * z9_b x + n / z9_b x) * z9_b x = m * x + n := by
    rw [add_mul, div_mul_cancel₀ _ hb, mul_assoc, hbb]
  have : 2 * π * I * ((m : ℂ) * z9_b x + n / z9_b x) * z9_b x =
      m * (2 * π * I * x) + n * (2 * π * I) := by
    rw [mul_assoc (2 * π * I), e]; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one, qOf]

lemma n50_exp_col (hx : 0 < x.im) (m n : ℤ) :
    cexp (2 * π * I * ((m : ℂ) * z9_b x + n / z9_b x) / z9_b x) = n21_p x ^ (-2 * n) := by
  have hb := z9_b_ne_zero hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have hx0 := z9_ne_zero hx
  have e : ((m : ℂ) * z9_b x + n / z9_b x) / z9_b x = m + n / x := by
    rw [add_div, mul_div_assoc, div_self hb, mul_one, div_div, hbb]
  have : 2 * π * I * ((m : ℂ) * z9_b x + n / z9_b x) / z9_b x =
      ((-2 * n : ℤ) : ℂ) * (-(π * I / x)) + m * (2 * π * I) := by
    rw [mul_div_assoc, e]; push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    n21_p_eq]

/-- The ratios `I(m·b + n/b)/I(0)` satisfy both recurrences. -/
lemma n50_ratio_rec (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (m n : ℤ) :
    n21_I x δ (m * z9_b x + n / z9_b x) = qOf x ^ m * qOf (x / 2) *
        (n21_I x δ ((m + 1 : ℤ) * z9_b x + n / z9_b x) +
          qOf (x / 2) * n21_I x δ ((m + 2 : ℤ) * z9_b x + n / z9_b x)) ∧
    n21_I x δ (m * z9_b x + n / z9_b x) = n21_p x ^ (-2 * n - 1) *
        (n21_I x δ (m * z9_b x + (n + 1 : ℤ) / z9_b x) +
          (n21_p x)⁻¹ * n21_I x δ (m * z9_b x + (n + 2 : ℤ) / z9_b x)) := by
  obtain ⟨hc, hr⟩ := n21_thmB hx hδ hδ' ((m : ℂ) * z9_b x + n / z9_b x) |>.1
  have hp := n21_p_ne x
  constructor
  · rw [hr, n50_exp_row hx]
    have e1 : (m : ℂ) * z9_b x + n / z9_b x + z9_b x = ((m + 1 : ℤ) : ℂ) * z9_b x + n / z9_b x := by
      push_cast; ring
    have e2 : (m : ℂ) * z9_b x + n / z9_b x + 2 * z9_b x =
        ((m + 2 : ℤ) : ℂ) * z9_b x + n / z9_b x := by push_cast; ring
    rw [e1, e2]; ring
  · rw [hc, n50_exp_col hx]
    have e1 : (m : ℂ) * z9_b x + n / z9_b x + 1 / z9_b x =
        m * z9_b x + ((n + 1 : ℤ) : ℂ) / z9_b x := by push_cast; ring
    have e2 : (m : ℂ) * z9_b x + n / z9_b x + 2 / z9_b x =
        m * z9_b x + ((n + 2 : ℤ) : ℂ) / z9_b x := by push_cast; ring
    have e3 : n21_p x ^ (-2 * n - 1) = (n21_p x)⁻¹ * n21_p x ^ (-2 * n) := by
      rw [sub_eq_add_neg, zpow_add₀ hp, zpow_neg_one, mul_comm]
    rw [e1, e2, e3]

lemma n50_I0_ne (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_I x δ 0 ≠ 0 := by
  rw [(N45.n45_theorem289 hx hδ hδ').1]
  have : (2 : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast N45.n45_sin_pos.ne')
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) this

/-- `I(m·b + n/b) = λ_{m,n}·I(0)`. -/
lemma n50_I_lat (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (m n : ℤ) :
    n21_I x δ (m * z9_b x + n / z9_b x) = n50_lam x m n * n21_I x δ 0 := by
  obtain ⟨t0, t1, tb, tb1⟩ := N45.n45_theorem289 hx hδ hδ'
  have h0 := n50_I0_ne hx hδ hδ'
  set r : ℤ → ℤ → ℂ := fun m n ↦ n21_I x δ (m * z9_b x + n / z9_b x) / n21_I x δ 0 with hr
  have hrow : ∀ n m, r m n = n50_lat_rowA x m * (r (m + 1) n + qOf (x / 2) * r (m + 2) n) := by
    intro n m
    simp only [hr, n50_lat_rowA]
    rw [(n50_ratio_rec hx hδ hδ' m n).1]; ring
  have hcol : ∀ m n, r m n = n50_lat_colA x n * (r m (n + 1) + (n21_p x)⁻¹ * r m (n + 2)) := by
    intro m n
    simp only [hr, n50_lat_colA]
    rw [(n50_ratio_rec hx hδ hδ' m n).2]; ring
  have r00 : r 0 0 = 1 := by simp [hr, h0]
  have r10 : r 1 0 = n50_lat_l10 x := by
    simp only [hr]; push_cast; rw [one_mul, zero_div, add_zero, tb, n50_lat_l10]; field_simp
  have r01 : r 0 1 = n50_lat_l01 x := by
    simp only [hr]; push_cast; rw [zero_mul, zero_add, t1, n50_lat_l01]; field_simp
  have r11 : r 1 1 = n50_lat_l11 x := by
    simp only [hr]; push_cast; rw [one_mul, tb1, n50_lat_l11]; field_simp
  have hR0 : (fun m ↦ r m 0) = n50_lat_row x 1 (n50_lat_l10 x) := by
    rw [n50_lat_eq_zseq (n50_lat_rowA_ne x) (qOf_ne_zero _) (hrow 0), r00, r10]; rfl
  have hR1 : (fun m ↦ r m 1) = n50_lat_row x (n50_lat_l01 x) (n50_lat_l11 x) := by
    rw [n50_lat_eq_zseq (n50_lat_rowA_ne x) (qOf_ne_zero _) (hrow 1), r01, r11]; rfl
  have hC : (r m) = fun n ↦ n50_lam x m n := by
    rw [n50_lat_eq_zseq (n50_lat_colA_ne x) (inv_ne_zero (n21_p_ne x)) (hcol m)]
    funext n
    rw [n50_lam, ← congrFun hR0 m, ← congrFun hR1 m]
  have := congrFun hC n
  simp only [hr] at this
  rw [← this]; field_simp

/-- **v259 Theorem 290.** For `Im x > 0` and `m, n ∈ ℤ`: `I(m·b + n/b) = λ_{m,n}·I(0)`, where
`λ_{m,n} = λ_{m,n}(x)` are determined by `λ_{0,0} = 1`, `λ_{1,0} = φ⁻¹q^{−3/10}`,
`λ_{0,1} = φ⁻¹p^{3/5}`, `λ_{1,1} = −q^{−3/10}p^{3/5}`,
`λ_{m,n} = q^{m+1/2}(λ_{m+1,n} + q^{1/2}λ_{m+2,n})`,
`λ_{m,n} = p^{−2n−1}(λ_{m,n+1} + p⁻¹λ_{m,n+2})`; each `λ_{m,n}` is a finite sum of terms
`κ·e^{πi(αx + β/x)}` with `κ ∈ ℤ[φ]` and `α, β ∈ ℚ`.

[formalises: v259 Theorem 290]

Scope: `I` is `n21_I x δ` (over `L = e^{−iδ}ℝ`, any `0 < δ < π/2 − arg b`), `b = z9_b x`,
`q^α = e^{2πiαx}` (`qOf (α·x)`, `q^m = qOf x ^ m`), `p = n21_p x = e^{−πi/x}`,
`q^{−3/10} = e^{−3πix/5}`, `p^{3/5} = e^{−3πi/(5x)}`. `λ_{m,n}` is the explicit function
`n50_lam x m n`, built from the four values by the recurrences (rows `n = 0, 1` in `m`, then
columns in `n`, both forwards and backwards); "determined by" is the uniqueness clause (any
`μ : ℤ → ℤ → ℂ` with the four values and the two recurrences is `n50_lam x`). The last clause
is uniform in `x`: the function `x ↦ λ_{m,n}(x)` lies in `n50_lat_Esp`, the `ℤ`-span of
`x ↦ e^{πi(αx + β/x)}` and `x ↦ φ·e^{πi(αx + β/x)}` (`α, β ∈ ℚ`). -/
theorem n50_theorem290 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    (n50_lam x 0 0 = 1 ∧
      n50_lam x 1 0 = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5)) ∧
      n50_lam x 0 1 = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) ∧
      n50_lam x 1 1 = -cexp (-(3 * π * I * (x + 1 / x) / 5))) ∧
    (∀ m n : ℤ, n50_lam x m n = qOf x ^ m * qOf (x / 2) *
      (n50_lam x (m + 1) n + qOf (x / 2) * n50_lam x (m + 2) n)) ∧
    (∀ m n : ℤ, n50_lam x m n = n21_p x ^ (-2 * n - 1) *
      (n50_lam x m (n + 1) + (n21_p x)⁻¹ * n50_lam x m (n + 2))) ∧
    (∀ μ : ℤ → ℤ → ℂ, μ 0 0 = 1 → μ 1 0 = n50_lat_l10 x → μ 0 1 = n50_lat_l01 x →
      μ 1 1 = n50_lat_l11 x →
      (∀ m n : ℤ, μ m n = qOf x ^ m * qOf (x / 2) * (μ (m + 1) n + qOf (x / 2) * μ (m + 2) n)) →
      (∀ m n : ℤ, μ m n = n21_p x ^ (-2 * n - 1) * (μ m (n + 1) + (n21_p x)⁻¹ * μ m (n + 2))) →
      μ = n50_lam x) ∧
    (∀ m n : ℤ, n21_I x δ (m * z9_b x + n / z9_b x) = n50_lam x m n * n21_I x δ 0) ∧
    (∀ m n : ℤ, (fun y ↦ n50_lam y m n) ∈ n50_lat_Esp) := by
  have h0 := n50_I0_ne hx hδ hδ'
  have hI := n50_I_lat hx hδ hδ'
  have hlam : ∀ m n : ℤ, n50_lam x m n =
      n21_I x δ (m * z9_b x + n / z9_b x) / n21_I x δ 0 := fun m n ↦ by
    rw [hI]; field_simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun m n ↦ ?_, n50_lam_col_rec x, ?_, hI, n50_lam_mem⟩
  · rw [n50_lam_row0, n50_lat_row, n50_lat_zseq_zero]
  · rw [n50_lam_row0, n50_lat_row, n50_lat_zseq_one, n50_lat_l10]
  · rw [n50_lam_row1, n50_lat_row, n50_lat_zseq_zero, n50_lat_l01]
  · rw [n50_lam_row1, n50_lat_row, n50_lat_zseq_one, n50_lat_l11]
  · rw [hlam, hlam, hlam, (n50_ratio_rec hx hδ hδ' m n).1]; ring
  · intro μ m00 m10 m01 m11 hrow hcol
    have hR0 : (fun m ↦ μ m 0) = n50_lat_row x 1 (n50_lat_l10 x) := by
      rw [n50_lat_eq_zseq (n50_lat_rowA_ne x) (qOf_ne_zero _) (fun m ↦ hrow m 0), m00, m10]; rfl
    have hR1 : (fun m ↦ μ m 1) = n50_lat_row x (n50_lat_l01 x) (n50_lat_l11 x) := by
      rw [n50_lat_eq_zseq (n50_lat_rowA_ne x) (qOf_ne_zero _) (fun m ↦ hrow m 1), m01, m11]; rfl
    funext m n
    have := congrFun (n50_lat_eq_zseq (n50_lat_colA_ne x) (inv_ne_zero (n21_p_ne x))
      (fun n ↦ hcol m n)) n
    rw [this, n50_lam, ← congrFun hR0 m, ← congrFun hR1 m]

end MockTheta.N50
