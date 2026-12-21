module

public import MockTheta.LemmaP130
public import MockTheta.Theorem209
import Mathlib.Tactic

/-!
# Lemma P211 of v198 at `P = 3`: `ỹ₀` and `ỹ₁` as cone sums of `(4, 3)`

`ỹ_c = Σ_{a,b≥0} Q^{ab+b(b+1)/2+(n+c)/2}(τ(n + c) − τ(n − 2 − c))`, `n = a + b + 1`, for `c = 0, 1`
(`CT[Θ·E·zⁿ] = τ(n) − τ(n − 2)`, Lemma P123 of v148), and the folding of v198 maps the quadrant
`a, b ≥ 0` one to one onto the cone `|X| < |Y|` of `(p, P) = (4, 3)`, two rows for the two terms.
The cone has no point with `|X| = |Y|` (`X` even, `Y` odd). So `ỹ₀ = 𝒩⁻_{(2,1)}` and
`ỹ₁ = Q·𝒩⁻_{(0,1)}`: the second half of the proof of Corollary 59 of v198.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The cone sums of `(p, P) = (4, 3)`, `β = 1` -/

/-- The exponent of `s` in the cone sums of `(4, 3)` with `β = 1`: `ν(3ν + 1) − n′(4n′ + α)`, that
is `(4Y² − 3X² + 3α² − 4)/48` with `X = 8n′ + α`, `Y = 6ν + 1` (`coneE2_eq`). -/
def coneE2 (α ν n' : ℤ) : ℤ := ν * (3 * ν + 1) - n' * (4 * n' + α)

lemma coneE2_eq (α ν n' : ℤ) : 48 * coneE2 α ν n' =
    4 * (6 * ν + 1) ^ 2 - 3 * (8 * n' + α) ^ 2 + 3 * α ^ 2 - 4 := by
  rw [coneE2]; ring

/-- The term `w·(−1)^{ν+n′}·Q^{(4Y² − 3X² + 3α² − 4)/96}` of `𝒩⁻_{(α,1)}` at `p = (ν, n′)` for
`|X| ≤ |Y|`, and `0` otherwise; `w = 1` for `|X| < |Y|`, `w = ½` for `|X| = |Y|`. -/
noncomputable def coneT2 (α : ℤ) (p : ℤ × ℤ) : K⟦X⟧ :=
  if |8 * p.2 + α| ≤ |6 * p.1 + 1| then
    (if |8 * p.2 + α| < |6 * p.1 + 1| then 1 else C (2⁻¹ : K)) *
      ((p.1 + p.2).negOnePow : K⟦X⟧) * X ^ (coneE2 α p.1 p.2).toNat
  else 0

/-- The negative cone sum of v196 for `(p, P) = (4, 3)` and `β = 1`:
`𝒩⁻_{(α,1)} = Σ_{(ν,n′) ∈ ℤ², |X| ≤ |Y|} w·(−1)^{ν+n′}Q^{(4Y² − 3X² + 3α² − 4)/96}`,
`X = 8n′ + α`, `Y = 6ν + 1`. -/
noncomputable def Nminus2 (α : ℤ) : K⟦X⟧ := ∑' p : ℤ × ℤ, coneT2 α p

/-! ## The coordinates `(X, |Y|)` -/

/-- The term at the point `(X, A)`, `A = |Y|`, times `Q^c`. -/
noncomputable def Dt2 (α : ℤ) (c : ℕ) (q : ℤ × ℤ) : K⟦X⟧ :=
  if q.1 % 8 = α ∧ (q.2 % 6 = 1 ∨ q.2 % 6 = 5) ∧ |q.1| < q.2 then
    ((νA q.2 + (q.1 - α) / 8).negOnePow : K⟦X⟧) *
      X ^ ((coneE2 α (νA q.2) ((q.1 - α) / 8)).toNat + 2 * c)
  else 0

/-- The row with `X < 0`: the term `Q^{ab+b(b+1)/2+(n+c)/2}τ(n + c)`. -/
lemma Dt2_neg (c : ℕ) (hc : c ≤ 1) (a b : ℕ) :
    (Dt2 (2 - 2 * c) c (-(8 * b + 6 + 2 * c), 2 * a + 8 * b + 7 + 2 * c) : K⟦X⟧) =
      X ^ (2 * a * b + b * (b + 1) + (a + b + 1) + c) * τ ((a + b + 1 + c : ℕ) : ℤ) := by
  set N : ℤ := ((a + b + 1 + c : ℕ) : ℤ) with hN
  obtain ⟨k, r, hr, hk⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ N = 3 * k + r :=
    ⟨N / 3, N % 3, by omega, by omega⟩
  have ha : (a : ℤ) = 3 * k + r - b - 1 - c := by omega
  have hn' : (-(8 * (b : ℤ) + 6 + 2 * c) - (2 - 2 * c)) / 8 = -b - 1 := by omega
  have hc1 : (-(8 * (b : ℤ) + 6 + 2 * c)) % 8 = 2 - 2 * c := by omega
  have hcone : |(-(8 * (b : ℤ) + 6 + 2 * c))| < 2 * a + 8 * b + 7 + 2 * c := by
    rw [abs_of_neg (by omega)]; omega
  have hab0 : (0 : ℤ) ≤ 2 * a * b + b * (b + 1) := by positivity
  have hc' : (c : ℤ) ≤ 1 := by exact_mod_cast hc
  rcases hr with rfl | rfl | rfl
  · have hA : (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 5 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 7 + 2 * c) = -(k + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 := by omega
      simp only [νA, h1, ↓reduceIte]
      omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = k * (3 * k + 2) := by
      rw [hk, show (3 * k + 0) * (3 * k + 0 + 2) = 3 * (k * (3 * k + 2)) by ring]; omega
    simp only [Dt2, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, or_true]
    have hs : (-(k + b + 1) + (-(b : ℤ) - 1)).negOnePow = k.negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 (by rw [Int.even_iff]; omega)
    have hk0 : 0 ≤ k := by omega
    have he : coneE2 (2 - 2 * c) (-(k + b + 1)) (-(b : ℤ) - 1) =
        2 * a * b + b * (b + 1) + (a + b + 1) + c + k * (3 * k + 2) - 2 * c := by
      rw [coneE2, ha]; ring
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    have h0 : 0 ≤ k * (3 * k + 2) := by positivity
    zify
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 7 + 2 * c) = k + b + 1 := by
      simp only [νA, hA, ↓reduceIte]
      omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = (3 * k + 1) * (k + 1) := by
      rw [hk, show (3 * k + 1) * (3 * k + 1 + 2) = 3 * ((3 * k + 1) * (k + 1)) by ring]; omega
    simp only [Dt2, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, true_or]
    have hs : (k + b + 1 + (-(b : ℤ) - 1)).negOnePow = k.negOnePow := by congr 1; ring
    have hk0 : 0 ≤ k := by omega
    have he : coneE2 (2 - 2 * c) (k + b + 1) (-(b : ℤ) - 1) =
        2 * a * b + b * (b + 1) + (a + b + 1) + c + (3 * k + 1) * (k + 1) - 2 * c := by
      rw [coneE2, ha]; ring
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    have h0 : 0 ≤ (3 * k + 1) * (k + 1) := by positivity
    zify
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : ¬ ((2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 ∨
        (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 5) := by omega
    have h3 : N % 3 = 2 := by omega
    simp only [Dt2, τ, hA, h3, ↓reduceIte, false_and, and_false, mul_zero]

/-- The row with `X ≥ 0`: the term `−Q^{ab+b(b+1)/2+(n+c)/2}τ(n − 2 − c)`. -/
lemma Dt2_pos (c : ℕ) (hc : c ≤ 1) (a b : ℕ) :
    (Dt2 (2 - 2 * c) c (8 * b + 2 - 2 * c, 2 * a + 8 * b + 3 - 2 * c) : K⟦X⟧) =
      -(X ^ (2 * a * b + b * (b + 1) + (a + b + 1) + c) *
        τ (((a + b + 1 : ℕ) : ℤ) - 2 - c)) := by
  set N : ℤ := ((a + b + 1 : ℕ) : ℤ) - 2 - c with hN
  obtain ⟨k, r, hr, hk⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ N = 3 * k + r :=
    ⟨N / 3, N % 3, by omega, by omega⟩
  have ha : (a : ℤ) = 3 * k + r + 1 + c - b := by omega
  have hn' : (8 * (b : ℤ) + 2 - 2 * c - (2 - 2 * c)) / 8 = b := by omega
  have hc1 : (8 * (b : ℤ) + 2 - 2 * c) % 8 = 2 - 2 * c := by omega
  have hc' : (c : ℤ) ≤ 1 := by exact_mod_cast hc
  have hcone : |8 * (b : ℤ) + 2 - 2 * c| < 2 * a + 8 * b + 3 - 2 * c := by
    rw [abs_of_nonneg (by omega)]; omega
  have hab0 : (0 : ℤ) ≤ 2 * a * b + b * (b + 1) := by positivity
  rcases hr with rfl | rfl | rfl
  · have hA : (2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 5 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 3 - 2 * c) = -(k + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 1 := by omega
      simp only [νA, h1, ↓reduceIte]
      omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = k * (3 * k + 2) := by
      rw [hk, show (3 * k + 0) * (3 * k + 0 + 2) = 3 * (k * (3 * k + 2)) by ring]; omega
    simp only [Dt2, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, or_true]
    have hs : ((-(k + b + 1) + (b : ℤ)).negOnePow : K⟦X⟧) = -(k.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (k + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have h0 : 0 ≤ k * (3 * k + 2) := by nlinarith [sq_nonneg (3 * k + 1)]
    have he : coneE2 (2 - 2 * c) (-(k + b + 1)) (b : ℤ) =
        2 * a * b + b * (b + 1) + (a + b + 1) + c + k * (3 * k + 2) - 2 * c := by
      rw [coneE2, ha]; ring
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : (2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 1 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 3 - 2 * c) = k + b + 1 := by
      simp only [νA, hA, ↓reduceIte]
      omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = (3 * k + 1) * (k + 1) := by
      rw [hk, show (3 * k + 1) * (3 * k + 1 + 2) = 3 * ((3 * k + 1) * (k + 1)) by ring]; omega
    simp only [Dt2, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, true_or]
    have hs : ((k + b + 1 + (b : ℤ)).negOnePow : K⟦X⟧) = -(k.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (k + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have h0 : 0 ≤ (3 * k + 1) * (k + 1) := by nlinarith [sq_nonneg (3 * k + 2)]
    have he : coneE2 (2 - 2 * c) (k + b + 1) (b : ℤ) =
        2 * a * b + b * (b + 1) + (a + b + 1) + c + (3 * k + 1) * (k + 1) - 2 * c := by
      rw [coneE2, ha]; ring
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : ¬ ((2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 1 ∨
        (2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 5) := by omega
    have h3 : N % 3 = 2 := by omega
    simp only [Dt2, τ, hA, h3, ↓reduceIte, false_and, and_false, mul_zero, neg_zero]

/-! ## Folding the quadrant onto the cone -/

/-- The two rows of terms: `Q^{ab+b(b+1)/2+(n+c)/2}τ(n + c)` (left) and
`−Q^{ab+b(b+1)/2+(n+c)/2}τ(n − 2 − c)` (right), `n = a + b + 1`. -/
noncomputable def fam2 (c : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → K⟦X⟧
  | .inl p => X ^ (2 * p.1 * p.2 + p.2 * (p.2 + 1) + (p.1 + p.2 + 1) + c) *
      τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ)
  | .inr p => -(X ^ (2 * p.1 * p.2 + p.2 * (p.2 + 1) + (p.1 + p.2 + 1) + c) *
      τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c))

/-- The point `(X, |Y|)` of a term (the table of v198 §3 with `j = c`). -/
def ψ2 (c : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ
  | .inl (a, b) => (-(8 * (b : ℤ) + 6 + 2 * c), 2 * (a : ℤ) + 8 * b + 7 + 2 * c)
  | .inr (a, b) => (8 * (b : ℤ) + 2 - 2 * c, 2 * (a : ℤ) + 8 * b + 3 - 2 * c)

lemma Dt2_ψ2 (c : ℕ) (hc : c ≤ 1) (x : (ℕ × ℕ) ⊕ (ℕ × ℕ)) :
    (Dt2 (2 - 2 * c) c (ψ2 c x) : K⟦X⟧) = fam2 c x := by
  rcases x with ⟨a, b⟩ | ⟨a, b⟩
  · exact Dt2_neg c hc a b
  · exact Dt2_pos c hc a b

lemma ψ2_injective (c : ℕ) : Function.Injective (ψ2 c) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [ψ2, Prod.mk.injEq] at h
  · rw [Sum.inl.injEq, Prod.mk.injEq]; omega
  · omega
  · omega
  · rw [Sum.inr.injEq, Prod.mk.injEq]; omega

lemma Dt2_ne_zero {α : ℤ} {c : ℕ} {q : ℤ × ℤ} (h : (Dt2 α c q : K⟦X⟧) ≠ 0) :
    q.1 % 8 = α ∧ (q.2 % 6 = 1 ∨ q.2 % 6 = 5) ∧ |q.1| < q.2 := by
  by_contra h'
  exact h (by simp only [Dt2, h', ↓reduceIte])

lemma Dt2_range (c : ℕ) (q : ℤ × ℤ)
    (h : (Dt2 (2 - 2 * c) c q : K⟦X⟧) ≠ 0) : q ∈ Set.range (ψ2 c) := by
  obtain ⟨X', A⟩ := q
  obtain ⟨h1, h2, h3⟩ := Dt2_ne_zero h
  simp only at h1 h2 h3
  rcases lt_or_ge X' 0 with hX | hX
  · rw [abs_of_neg hX] at h3
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = (-X' - 6 - 2 * c) / 8 :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (A + X' - 1) / 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨.inl (a, b), ?_⟩
    simp only [ψ2, Prod.mk.injEq]
    omega
  · rw [abs_of_nonneg hX] at h3
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = (X' - 2 + 2 * c) / 8 :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (A - X' - 1) / 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨.inr (a, b), ?_⟩
    simp only [ψ2, Prod.mk.injEq]
    omega

/-- The point `(X, |Y|)` of the cone point `(ν, n′)`. -/
def ρ2 (α : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (8 * p.2 + α, |6 * p.1 + 1|)

lemma ρ2_injective (α : ℤ) : Function.Injective (ρ2 α) := by
  rintro ⟨ν, n'⟩ ⟨μ, m'⟩ h
  simp only [ρ2, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases abs_cases (6 * ν + 1) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases abs_cases (6 * μ + 1) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2] at h2 <;> rw [Prod.mk.injEq] <;> omega

/-- On the cone points the term is `Q^c` times the term of `𝒩⁻`; there is no edge. -/
lemma Dt2_ρ2 (c : ℕ) (hc : c ≤ 1) (p : ℤ × ℤ) :
    (Dt2 (2 - 2 * c) c (ρ2 (2 - 2 * c) p) : K⟦X⟧) = X ^ (2 * c) * coneT2 (2 - 2 * c) p := by
  obtain ⟨ν, n'⟩ := p
  have hX : (8 * n' + (2 - 2 * (c : ℤ))) % 8 = 2 - 2 * c := by omega
  have hn : (8 * n' + (2 - 2 * (c : ℤ)) - (2 - 2 * c)) / 8 = n' := by omega
  have hA : |6 * ν + 1| % 6 = 1 ∨ |6 * ν + 1| % 6 = 5 := by
    rcases abs_cases (6 * ν + 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have hν : νA |6 * ν + 1| = ν := by
    rcases abs_cases (6 * ν + 1) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · have : (6 * ν + 1) % 6 = 1 := by omega
      simp only [νA, this, ↓reduceIte]; omega
    · have : ¬ (-(6 * ν + 1)) % 6 = 1 := by omega
      simp only [νA, this, ↓reduceIte]; omega
  have hne : |8 * n' + (2 - 2 * (c : ℤ))| ≠ |6 * ν + 1| := by
    rcases abs_cases (8 * n' + (2 - 2 * (c : ℤ))) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases abs_cases (6 * ν + 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;> omega
  simp only [Dt2, ρ2, coneT2, hX, hn, hA, hν, true_and]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, h.le, ↓reduceIte, one_mul, pow_add]
    ring
  · simp only [not_lt.2 h.le, not_le.2 h, ↓reduceIte, mul_zero]

lemma Dt2_off (c : ℕ) (q : ℤ × ℤ) (hq : q ∉ Set.range (ρ2 (2 - 2 * c))) :
    (Dt2 (2 - 2 * c) c q : K⟦X⟧) = 0 := by
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := Dt2_ne_zero hne
  obtain ⟨X', A⟩ := q
  simp only at h1 h2 h3
  have hA0 : 0 ≤ A := (abs_nonneg _).trans h3.le
  refine hq ⟨(νA A, (X' - (2 - 2 * c)) / 8), ?_⟩
  simp only [ρ2, Prod.mk.injEq]
  refine ⟨by omega, ?_⟩
  by_cases h6 : A % 6 = 1
  · simp only [νA, h6, ↓reduceIte]
    rw [abs_of_nonneg (by omega)]; omega
  · simp only [νA, h6, ↓reduceIte]
    rw [abs_of_neg (by omega)]; omega

/-- The folding: if the double sum (both rows) has the sum `S`, then the cone sum is summable and
`S = Q^c·𝒩⁻_{(2−2c, 1)}`. -/
theorem fold2 (c : ℕ) (hc : c ≤ 1) {S : K⟦X⟧} (h : HasSum (fam2 c) S) :
    Summable (coneT2 (K := K) (2 - 2 * c)) ∧ S = X ^ (2 * c) * Nminus2 (2 - 2 * c) := by
  have h1 : HasSum (Dt2 (K := K) (2 - 2 * c) c) S := by
    rw [← (ψ2_injective c).hasSum_iff fun q hq ↦ by
      by_contra hne; exact hq (Dt2_range c q hne)]
    convert h using 1
    exact funext (Dt2_ψ2 c hc)
  have h4 : HasSum (fun p ↦ X ^ (2 * c) * coneT2 (K := K) (2 - 2 * c) p) S := by
    rw [← (ρ2_injective (2 - 2 * c)).hasSum_iff fun q hq ↦ Dt2_off c q hq] at h1
    convert h1 using 1
    exact funext fun p ↦ (Dt2_ρ2 c hc p).symm
  have hs : Summable (coneT2 (K := K) (2 - 2 * c)) := summable_of_X_pow_mul (2 * c) h4.summable
  refine ⟨hs, ?_⟩
  rw [← h4.tsum_eq, Nminus2, hs.tsum_mul_left]

/-! ## `ỹ₀` and `ỹ₁` as double sums -/

lemma hasSum_CT_z_LszG (m : ℤ) : HasSum (fun n : ℕ ↦ γt n * X ^ n * θN (n + m))
    (CT (Θ * (E * (z m * LszG γt))) : K⟦X⟧) := by
  have h := hasSum_CT ((hasSum_LszG (K := K) γt).mul_left (Θ * E * z m))
  rw [show (Θ * (E * (z m * LszG γt)) : ZR K) = Θ * E * z m * LszG γt by ring]
  convert h using 1
  funext n
  rw [θN, ← CT_ι_mul]
  congr 1
  rw [map_mul, map_pow, ι_X, z_add]
  ring

/-- `ỹ_c = Σ_n γ̃_n s^{n+c}(τ(n + c) − τ(n − 2 − c))` for `c = 0, 1`. -/
lemma hasSum_ytG (c : ℕ) (hc : c ≤ 1) : HasSum (fun n : ℕ ↦ γt n * X ^ n * X ^ c *
    (τ ((n : ℤ) + c) - τ ((n : ℤ) - 2 - c))) (ytG γt c : K⟦X⟧) := by
  interval_cases c
  · have h := hasSum_CT_z_LszG (K := K) 0
    rw [z_zero, one_mul] at h
    rw [ytG, H_zero, one_mul, pow_zero, one_mul]
    convert h using 1
    funext n
    rw [(lemmaP123_ii _).1]
    push_cast; ring_nf
  · have h := (hasSum_CT_z_LszG (K := K) 1).add (hasSum_CT_z_LszG (K := K) (-1))
    rw [← map_add, ← mul_add, ← mul_add, ← add_mul] at h
    rw [ytG, H_one, pow_one]
    convert h.mul_left X using 1
    funext n
    rw [(lemmaP123_ii _).1, (lemmaP123_ii _).1]
    push_cast; ring_nf

/-- The term `Q^{ab+b(b+1)/2+(n+c)/2}(τ(n + c) − τ(n − 2 − c))`, `n = a + b + 1`. -/
noncomputable def dterm2 (c : ℕ) (p : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * p.1 * p.2 + p.2 * (p.2 + 1) + (p.1 + p.2 + 1) + c) *
    (τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ) - τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c))

lemma summable_fam2 (c : ℕ) (g : ℕ × ℕ → K⟦X⟧) : Summable fun p : ℕ × ℕ ↦
    (X : K⟦X⟧) ^ (2 * p.1 * p.2 + p.2 * (p.2 + 1) + (p.1 + p.2 + 1) + c) * g p :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

lemma hasSum_dterm2 (c : ℕ) (hc : c ≤ 1) : HasSum (dterm2 (K := K) c) (ytG γt c) := by
  have hs : Summable (dterm2 (K := K) c) := summable_fam2 c _
  have h1 := hasSum_antidiag hs.hasSum
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_ytG (K := K) c hc)
  simp only [range_one, sum_singleton, γt_zero, zero_mul, sub_zero] at h2
  have h3 : HasSum (fun m ↦ ∑ p ∈ antidiagonal m, dterm2 (K := K) c p) (ytG γt c) := by
    convert h2 using 1
    funext m
    rw [← Finset.Nat.sum_antidiagonal_swap]
    change ∑ p ∈ antidiagonal m, dterm2 (K := K) c (p.2, p.1) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ dterm2 (K := K) c (b, a)),
      γt, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
    rw [dterm2]
    simp only
    rw [show j + d - j = d by omega, show d + j + 1 = j + d + 1 by ring,
      show 2 * (j + d + 1) - 1 - j = j + 2 * d + 1 by omega,
      show 2 * d * j + j * (j + 1) + (j + d + 1) + c = j * (j + 2 * d + 1) + (j + d + 1) + c by
        ring, pow_add, pow_add]
    push_cast
    ring_nf
  rw [h3.unique h1]
  exact hs.hasSum

lemma hasSum_fam2 (c : ℕ) (hc : c ≤ 1) : HasSum (fam2 (K := K) c) (ytG γt c) := by
  have hl : Summable (fam2 (K := K) c ∘ Sum.inl) :=
    summable_fam2 c fun p ↦ τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ)
  have hr : Summable (fam2 (K := K) c ∘ Sum.inr) := by
    convert summable_fam2 (K := K) c fun p ↦ -τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c) using 1
    funext p
    simp only [Function.comp_apply, fam2]
    ring
  have h := hl.hasSum.add hr.hasSum
  have he : ytG γt c = ∑' p, (fam2 (K := K) c ∘ Sum.inl) p + ∑' p, (fam2 c ∘ Sum.inr) p := by
    refine (hasSum_dterm2 c hc).unique ?_
    convert h using 1
    exact funext fun p ↦ by rw [dterm2]; simp only [Function.comp_apply, fam2]; ring
  rw [he]
  exact hl.hasSum.sum hr.hasSum

/-- **Lemma P211** (v198) at `P = 3`, `β = 1`, `j = c ∈ {0, 1}`:
`Q^{j/2}·𝒩⁻_{(α,1)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}(τ(n + j) − τ(n − j − 2))`, `α = 2 − 2j`,
`n = a + b + 1`, `b₁ = τ`; here multiplied by `s^j`, so that no half powers occur.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `𝒩⁻_{(α,1)}` for `(p, P) = (4, 3)` as `Nminus2`
(summable; its weight `½` on `|X| = |Y|` is never used, there is no such point); the double sum
as `HasSum` over `ℕ × ℕ`. Only `P = 3`, the case the proof of Corollary 59 uses; for `P ≥ 5`
not stated.

[formalises: v198 Lemma P211 (P = 3)] -/
theorem lemmaP211_P3 (c : ℕ) (hc : c ≤ 1) :
    HasSum (dterm2 (K := K) c) (X ^ (2 * c) * Nminus2 (2 - 2 * c)) := by
  rw [← (fold2 c hc (hasSum_fam2 (K := K) c hc)).2]
  exact hasSum_dterm2 c hc

/-- `ỹ₀ = 𝒩⁻_{(2,1)}` and `ỹ₁ = Q·𝒩⁻_{(0,1)}` for `(p, P) = (4, 3)`: the step of the proof of
Corollary 59 of v198 (from Lemma P123 of v148 and Lemma P211). -/
theorem ytG_cone : (ytG γt 0 : K⟦X⟧) = Nminus2 2 ∧ (ytG γt 1 : K⟦X⟧) = X ^ 2 * Nminus2 0 := by
  have h0 := (fold2 (K := K) 0 (by norm_num) (hasSum_fam2 0 (by norm_num))).2
  have h1 := (fold2 (K := K) 1 le_rfl (hasSum_fam2 1 le_rfl)).2
  norm_num at h0 h1
  exact ⟨h0, h1⟩

end MockTheta.ZS
