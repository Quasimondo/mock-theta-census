module

public import MockTheta.LemmaP123
public import MockTheta.LemmaP129
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P130 and Theorem 144 (v149): the two starting values

The double sums `Σ_{a,b≥0} Q^{ab+n/2}θ_n` and `Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1})`,
`n = a + b + 1`, are twice the negative cone sums `P₁ = 𝒩⁻_{(3,1)}` and `Q·P₃ = Q·𝒩⁻_{(1,1)}` of
`k = 1`. The proof folds the quadrant along `a = b` onto the cone `|X| ≤ |Y|`: the terms with
`a ≥ b` go one to one to the cone points, in the coordinates `(X, |Y|)` (`Dt`, `ψ`), and the terms
with `a < b` once more to the points inside the cone (the flag of `Dt`), which gives the weight
`½` on the edge.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The cone sums of `k = 1` -/

/-- Twice the exponent `(5Y² − 3X² + 3α₀² − 5β₀²)/120` of the cone sums of `k = 1` (`p = 5`,
`p′ = 3`), that is the exponent of `s = Q^{1/2}`: `ν(3ν + β₀) − n′(5n′ + α₀)`, with `X = 10n′ + α₀`,
`Y = 6ν + β₀` (`coneE_eq`). -/
def coneE (α₀ β₀ ν n' : ℤ) : ℤ := ν * (3 * ν + β₀) - n' * (5 * n' + α₀)

lemma coneE_eq (α₀ β₀ ν n' : ℤ) : 60 * coneE α₀ β₀ ν n' =
    5 * (6 * ν + β₀) ^ 2 - 3 * (10 * n' + α₀) ^ 2 + 3 * α₀ ^ 2 - 5 * β₀ ^ 2 := by
  rw [coneE]; ring

/-- The term `w·(−1)^{ν+n′}·Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120}` of `𝒩⁻` at `p = (ν, n′)`, for
`|X| ≤ |Y|` and `0` otherwise; `w = 1` for `|X| < |Y|`, `w = ½` for `|X| = |Y|`. Here `Q = s²`. -/
noncomputable def coneT (α₀ β₀ : ℤ) (p : ℤ × ℤ) : K⟦X⟧ :=
  if |10 * p.2 + α₀| ≤ |6 * p.1 + β₀| then
    (if |10 * p.2 + α₀| < |6 * p.1 + β₀| then 1 else C (2⁻¹ : K)) *
      ((p.1 + p.2).negOnePow : K⟦X⟧) * X ^ (coneE α₀ β₀ p.1 p.2).toNat
  else 0

/-- The negative cone sum of `k = 1` (`docs/blr-components-theorems-v1.md` §0.2, `p = 5`,
`p′ = 3`):
`𝒩⁻_{(α₀,β₀)} = Σ_{(ν,n′) ∈ ℤ², |X| ≤ |Y|} w·(−1)^{ν+n′}Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120}`,
`X = 10n′ + α₀`, `Y = 6ν + β₀`, `w = ½` on `|X| = |Y|` and `1` inside. `P₁ = 𝒩⁻_{(3,1)}`,
`P₃ = 𝒩⁻_{(1,1)}`. -/
noncomputable def Nminus (α₀ β₀ : ℤ) : K⟦X⟧ := ∑' p : ℤ × ℤ, coneT α₀ β₀ p

/-! ## The coordinates `(X, |Y|)` -/

/-- For `A ≡ ±1 mod 6`, the `ν` with `|6ν + 1| = A`. -/
def νA (A : ℤ) : ℤ := if A % 6 = 1 then (A - 1) / 6 else (-A - 1) / 6

/-- The term at the point `(X, A)` (`A = |Y|`, `β₀ = 1`) with the flag `t`: the points of the cone
for `t = false`, those inside the cone for `t = true`; times `Q^c`. -/
noncomputable def Dt (α₀ : ℤ) (c : ℕ) (q : (ℤ × ℤ) × Bool) : K⟦X⟧ :=
  if q.1.1 % 10 = α₀ ∧ (q.1.2 % 6 = 1 ∨ q.1.2 % 6 = 5) ∧
      (|q.1.1| < q.1.2 ∨ (q.2 = false ∧ |q.1.1| = q.1.2)) then
    ((νA q.1.2 + (q.1.1 - α₀) / 10).negOnePow : K⟦X⟧) *
      X ^ ((coneE α₀ 1 (νA q.1.2) ((q.1.1 - α₀) / 10)).toNat + 2 * c)
  else 0

/-- The row of the table with `X < 0`: the term `Q^{ab+(n+c)/2}τ(n + c)` at `a ≥ b`. -/
lemma Dt_neg (c : ℕ) (hc : c ≤ 1) (a b : ℕ) (hab : b ≤ a) (t : Bool) (ht : t = true → b < a) :
    (Dt (3 - 2 * c) c ((-(10 * b + 7 + 2 * c), 2 * a + 8 * b + 7 + 2 * c), t) : K⟦X⟧) =
      X ^ (2 * a * b + (a + b + 1) + c) * τ ((a + b + 1 + c : ℕ) : ℤ) := by
  set N : ℤ := ((a + b + 1 + c : ℕ) : ℤ) with hN
  obtain ⟨k, r, hr, hk⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ N = 3 * k + r :=
    ⟨N / 3, N % 3, by omega, by omega⟩
  have ha : (a : ℤ) = 3 * k + r - b - 1 - c := by omega
  have hn' : (-(10 * (b : ℤ) + 7 + 2 * c) - (3 - 2 * c)) / 10 = -b - 1 := by omega
  rcases hr with rfl | rfl | rfl
  · have hA : (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 5 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 7 + 2 * c) = -(k + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 := by omega
      simp only [νA, h1, ↓reduceIte]
      omega
    have hc1 : (-(10 * (b : ℤ) + 7 + 2 * c)) % 10 = 3 - 2 * c := by omega
    have hcone : |(-(10 * (b : ℤ) + 7 + 2 * c))| < 2 * a + 8 * b + 7 + 2 * c ∨
        (t = false ∧ |(-(10 * (b : ℤ) + 7 + 2 * c))| = 2 * a + 8 * b + 7 + 2 * c) := by
      rw [abs_of_neg (by omega)]
      cases t
      · rcases eq_or_lt_of_le hab with h | h
        · right; exact ⟨rfl, by omega⟩
        · left; omega
      · left; have := ht rfl; omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = k * (3 * k + 2) := by
      rw [hk, show (3 * k + 0) * (3 * k + 0 + 2) = 3 * (k * (3 * k + 2)) by ring]; omega
    simp only [Dt, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, or_true]
    have hs : (-(k + b + 1) + (-(b : ℤ) - 1)).negOnePow = k.negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 (by rw [Int.even_iff]; omega)
    have hk0 : 0 ≤ k := by omega
    have he : coneE (3 - 2 * c) 1 (-(k + b + 1)) (-(b : ℤ) - 1) =
        2 * a * b + (a + b + 1) + c + k * (3 * k + 2) - 2 * c := by
      rw [coneE, ha]; ring
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    have h0 : 0 ≤ k * (3 * k + 2) := by positivity
    zify
    have hab0 : (0 : ℤ) ≤ 2 * a * b := by positivity
    have hc' : (c : ℤ) ≤ 1 := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 := by omega
    have hν : νA (2 * (a : ℤ) + 8 * b + 7 + 2 * c) = k + b + 1 := by
      simp only [νA, hA, ↓reduceIte]
      omega
    have hc1 : (-(10 * (b : ℤ) + 7 + 2 * c)) % 10 = 3 - 2 * c := by omega
    have hcone : |(-(10 * (b : ℤ) + 7 + 2 * c))| < 2 * a + 8 * b + 7 + 2 * c ∨
        (t = false ∧ |(-(10 * (b : ℤ) + 7 + 2 * c))| = 2 * a + 8 * b + 7 + 2 * c) := by
      rw [abs_of_neg (by omega)]
      cases t
      · rcases eq_or_lt_of_le hab with h | h
        · right; exact ⟨rfl, by omega⟩
        · left; omega
      · left; have := ht rfl; omega
    have h3 : N % 3 ≠ 2 := by omega
    have h4 : N / 3 = k := by omega
    have h5 : N * (N + 2) / 3 = (3 * k + 1) * (k + 1) := by
      rw [hk, show (3 * k + 1) * (3 * k + 1 + 2) = 3 * ((3 * k + 1) * (k + 1)) by ring]; omega
    simp only [Dt, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, true_or]
    have hs : (k + b + 1 + (-(b : ℤ) - 1)).negOnePow = k.negOnePow := by congr 1; ring
    have hk0 : 0 ≤ k := by omega
    have he : coneE (3 - 2 * c) 1 (k + b + 1) (-(b : ℤ) - 1) =
        2 * a * b + (a + b + 1) + c + (3 * k + 1) * (k + 1) - 2 * c := by
      rw [coneE, ha]; ring
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    have h0 : 0 ≤ (3 * k + 1) * (k + 1) := by positivity
    zify
    have hab0 : (0 : ℤ) ≤ 2 * a * b := by positivity
    have hc' : (c : ℤ) ≤ 1 := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : ¬ ((2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 1 ∨
        (2 * (a : ℤ) + 8 * b + 7 + 2 * c) % 6 = 5) := by omega
    have h3 : N % 3 = 2 := by omega
    simp only [Dt, τ, hA, h3, ↓reduceIte, false_and, and_false, mul_zero]

/-- The row of the table with `X > 0`: the term `−Q^{ab+(n+c)/2}τ(n − 2 − c)` at `a ≥ b`. -/
lemma Dt_pos (c : ℕ) (hc : c ≤ 1) (a b : ℕ) (hab : b ≤ a) (t : Bool) (ht : t = true → b < a) :
    (Dt (3 - 2 * c) c ((10 * b + 3 - 2 * c, 2 * a + 8 * b + 3 - 2 * c), t) : K⟦X⟧) =
      -(X ^ (2 * a * b + (a + b + 1) + c) * τ (((a + b + 1 : ℕ) : ℤ) - 2 - c)) := by
  set N : ℤ := ((a + b + 1 : ℕ) : ℤ) - 2 - c with hN
  obtain ⟨k, r, hr, hk⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ N = 3 * k + r :=
    ⟨N / 3, N % 3, by omega, by omega⟩
  have ha : (a : ℤ) = 3 * k + r + 1 + c - b := by omega
  have hn' : (10 * (b : ℤ) + 3 - 2 * c - (3 - 2 * c)) / 10 = b := by omega
  have hc1 : (10 * (b : ℤ) + 3 - 2 * c) % 10 = 3 - 2 * c := by omega
  have hcone : |10 * (b : ℤ) + 3 - 2 * c| < 2 * a + 8 * b + 3 - 2 * c ∨
      (t = false ∧ |10 * (b : ℤ) + 3 - 2 * c| = 2 * a + 8 * b + 3 - 2 * c) := by
    rw [abs_of_pos (by omega)]
    cases t
    · rcases eq_or_lt_of_le hab with h | h
      · right; exact ⟨rfl, by omega⟩
      · left; omega
    · left; have := ht rfl; omega
  have hab0 : (0 : ℤ) ≤ 2 * a * b := by positivity
  have hc' : (c : ℤ) ≤ 1 := by exact_mod_cast hc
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
    simp only [Dt, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, or_true]
    have hs : ((-(k + b + 1) + (b : ℤ)).negOnePow : K⟦X⟧) = -(k.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (k + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have h0 : 0 ≤ k * (3 * k + 2) := by nlinarith [sq_nonneg (3 * k + 1)]
    have he : coneE (3 - 2 * c) 1 (-(k + b + 1)) (b : ℤ) =
        2 * a * b + (a + b + 1) + c + k * (3 * k + 2) - 2 * c := by
      rw [coneE, ha]; ring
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
    simp only [Dt, τ, hc1, hA, hcone, h3, h4, h5, hν, hn', ↓reduceIte, true_and, true_or]
    have hs : ((k + b + 1 + (b : ℤ)).negOnePow : K⟦X⟧) = -(k.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (k + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have h0 : 0 ≤ (3 * k + 1) * (k + 1) := by nlinarith [sq_nonneg (3 * k + 2)]
    have he : coneE (3 - 2 * c) 1 (k + b + 1) (b : ℤ) =
        2 * a * b + (a + b + 1) + c + (3 * k + 1) * (k + 1) - 2 * c := by
      rw [coneE, ha]; ring
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [he]; linarith), he]
    ring
  · have hA : ¬ ((2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 1 ∨
        (2 * (a : ℤ) + 8 * b + 3 - 2 * c) % 6 = 5) := by omega
    have h3 : N % 3 = 2 := by omega
    simp only [Dt, τ, hA, h3, ↓reduceIte, false_and, and_false, mul_zero, neg_zero]

/-! ## Folding the quadrant onto the cone -/

/-- The two families of terms of the double sum: `Q^{ab+(n+c)/2}τ(n + c)` (left) and
`−Q^{ab+(n+c)/2}τ(n − 2 − c)` (right), `n = a + b + 1`; `c = 0` for (α), `c = 1` for (β). -/
noncomputable def fam (c : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → K⟦X⟧
  | .inl p => X ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + c) * τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ)
  | .inr p => -(X ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + c) *
      τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c))

/-- The point `(X, |Y|)` of a term of the double sum (by the table of v149 with `a ≥ b`, after
ordering `a`, `b`), and the flag `a < b`. -/
def ψ (c : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → (ℤ × ℤ) × Bool
  | .inl (a, b) => ((-(10 * ((min a b : ℕ) : ℤ) + 7 + 2 * (c : ℤ)),
      2 * ((max a b : ℕ) : ℤ) + 8 * ((min a b : ℕ) : ℤ) + 7 + 2 * (c : ℤ)), decide (a < b))
  | .inr (a, b) => ((10 * ((min a b : ℕ) : ℤ) + 3 - 2 * (c : ℤ),
      2 * ((max a b : ℕ) : ℤ) + 8 * ((min a b : ℕ) : ℤ) + 3 - 2 * (c : ℤ)), decide (a < b))

lemma Dt_ψ (c : ℕ) (hc : c ≤ 1) (x : (ℕ × ℕ) ⊕ (ℕ × ℕ)) :
    (Dt (3 - 2 * c) c (ψ c x) : K⟦X⟧) = fam c x := by
  rcases x with ⟨a, b⟩ | ⟨a, b⟩
  · rcases le_or_gt b a with h | h
    · simp only [ψ, fam, min_eq_right h, max_eq_left h, decide_eq_false (not_lt.2 h)]
      exact Dt_neg c hc a b h false (by simp)
    · simp only [ψ, fam, min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      rw [Dt_neg c hc b a h.le true (fun _ ↦ h)]
      congr 2 <;> ring_nf
  · rcases le_or_gt b a with h | h
    · simp only [ψ, fam, min_eq_right h, max_eq_left h, decide_eq_false (not_lt.2 h)]
      exact Dt_pos c hc a b h false (by simp)
    · simp only [ψ, fam, min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      rw [Dt_pos c hc b a h.le true (fun _ ↦ h)]
      congr 3 <;> ring_nf

lemma ψ_injective (c : ℕ) : Function.Injective (ψ c) := by
  have key : ∀ a b a' b' : ℕ, min a b = min a' b' → max a b = max a' b' →
      decide (a < b) = decide (a' < b') → (a, b) = (a', b') := by
    intro a b a' b' h1 h2 h3
    rcases lt_or_ge a b with h | h <;> rcases lt_or_ge a' b' with h' | h' <;>
      simp only [h, h', decide_true, decide_false, not_lt.2, Bool.true_eq_false,
        Bool.false_eq_true] at h3
    · rw [Prod.mk.injEq]; omega
    · rw [Prod.mk.injEq]; omega
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [ψ, Prod.mk.injEq] at h
  · rw [key a b a' b' (by omega) (by omega) h.2]
  · omega
  · omega
  · rw [key a b a' b' (by omega) (by omega) h.2]

lemma Dt_ne_zero {c : ℕ} {q : (ℤ × ℤ) × Bool} (h : (Dt (3 - 2 * c) c q : K⟦X⟧) ≠ 0) :
    q.1.1 % 10 = 3 - 2 * c ∧ (q.1.2 % 6 = 1 ∨ q.1.2 % 6 = 5) ∧
      (|q.1.1| < q.1.2 ∨ (q.2 = false ∧ |q.1.1| = q.1.2)) := by
  by_contra h'
  exact h (by simp only [Dt, h', ↓reduceIte])

lemma Dt_range (c : ℕ) (q : (ℤ × ℤ) × Bool)
    (h : (Dt (3 - 2 * c) c q : K⟦X⟧) ≠ 0) : q ∈ Set.range (ψ c) := by
  obtain ⟨⟨X', A⟩, t⟩ := q
  obtain ⟨h1, h2, h3⟩ := Dt_ne_zero h
  simp only at h1 h2 h3
  have hle : |X'| ≤ A := by rcases h3 with h3 | h3 <;> [exact h3.le; exact h3.2.le]
  rcases lt_or_gt_of_ne (show X' ≠ 0 by omega) with hX | hX
  · rw [abs_of_neg hX] at hle h3
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = (-X' - 7 - 2 * c) / 10 :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (A + X') / 2 + b := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    cases t
    · refine ⟨.inl (a, b), ?_⟩
      have hba : b ≤ a := by omega
      simp only [ψ, min_eq_right hba, max_eq_left hba, decide_eq_false (not_lt.2 hba),
        Prod.mk.injEq, and_true]
      omega
    · have h3' : -X' < A := by rcases h3 with h3 | h3 <;> [exact h3; exact absurd h3.1 (by simp)]
      refine ⟨.inl (b, a), ?_⟩
      have hba : b < a := by omega
      simp only [ψ, min_eq_left hba.le, max_eq_right hba.le, decide_eq_true hba,
        Prod.mk.injEq, and_true]
      omega
  · rw [abs_of_pos hX] at hle h3
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = (X' - 3 + 2 * c) / 10 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (A - X') / 2 + b := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    cases t
    · refine ⟨.inr (a, b), ?_⟩
      have hba : b ≤ a := by omega
      simp only [ψ, min_eq_right hba, max_eq_left hba, decide_eq_false (not_lt.2 hba),
        Prod.mk.injEq, and_true]
      omega
    · have h3' : X' < A := by rcases h3 with h3 | h3 <;> [exact h3; exact absurd h3.1 (by simp)]
      refine ⟨.inr (b, a), ?_⟩
      have hba : b < a := by omega
      simp only [ψ, min_eq_left hba.le, max_eq_right hba.le, decide_eq_true hba,
        Prod.mk.injEq, and_true]
      omega

/-- The point `(X, |Y|)` of the cone point `(ν, n′)` (`β₀ = 1`). -/
def ρ (α₀ : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (10 * p.2 + α₀, |6 * p.1 + 1|)

lemma ρ_injective (α₀ : ℤ) : Function.Injective (ρ α₀) := by
  rintro ⟨ν, n'⟩ ⟨μ, m'⟩ h
  simp only [ρ, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases abs_cases (6 * ν + 1) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases abs_cases (6 * μ + 1) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2] at h2 <;> rw [Prod.mk.injEq] <;> omega

lemma two_mul_C_inv (h2 : (2 : K) ≠ 0) : (2 : K⟦X⟧) * C (2⁻¹ : K) = 1 := by
  rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul, mul_inv_cancel₀ h2,
    map_one]

lemma Dt_ρ (c : ℕ) (hc : c ≤ 1) (h2 : (2 : K) ≠ 0) (p : ℤ × ℤ) :
    (Dt (3 - 2 * c) c (ρ (3 - 2 * c) p, false) + Dt (3 - 2 * c) c (ρ (3 - 2 * c) p, true) :
      K⟦X⟧) = 2 * (X ^ (2 * c) * coneT (3 - 2 * c) 1 p) := by
  obtain ⟨ν, n'⟩ := p
  have hX : (10 * n' + (3 - 2 * (c : ℤ))) % 10 = 3 - 2 * c := by omega
  have hn : (10 * n' + (3 - 2 * (c : ℤ)) - (3 - 2 * c)) / 10 = n' := by omega
  have hA : |6 * ν + 1| % 6 = 1 ∨ |6 * ν + 1| % 6 = 5 := by
    rcases abs_cases (6 * ν + 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have hν : νA |6 * ν + 1| = ν := by
    rcases abs_cases (6 * ν + 1) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · have : (6 * ν + 1) % 6 = 1 := by omega
      simp only [νA, this, ↓reduceIte]; omega
    · have : ¬ (-(6 * ν + 1)) % 6 = 1 := by omega
      simp only [νA, this, ↓reduceIte]; omega
  simp only [Dt, ρ, coneT, hX, hn, hA, hν, true_and]
  rcases lt_trichotomy |10 * n' + (3 - 2 * (c : ℤ))| |6 * ν + 1| with h | h | h
  · simp only [h, h.le, true_or, ↓reduceIte, one_mul, pow_add]
    ring
  · simp only [h, lt_irrefl, le_refl, false_or, and_true, ↓reduceIte, Bool.true_eq_false,
      add_zero, pow_add]
    linear_combination (-(↑↑(ν + n').negOnePow * X ^ (coneE (3 - 2 * ↑c) 1 ν n').toNat *
      X ^ (2 * c) : K⟦X⟧)) * two_mul_C_inv h2
  · simp only [not_lt.2 h.le, h.ne', not_le.2 h, false_or, and_false, ↓reduceIte, add_zero,
      mul_zero]

lemma Dt_off (c : ℕ) (q : ℤ × ℤ) (hq : q ∉ Set.range (ρ (3 - 2 * c))) :
    (Dt (3 - 2 * c) c (q, false) + Dt (3 - 2 * c) c (q, true) : K⟦X⟧) = 0 := by
  suffices h : ∀ t, (Dt (3 - 2 * c) c (q, t) : K⟦X⟧) = 0 by rw [h, h, add_zero]
  intro t
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := Dt_ne_zero hne
  obtain ⟨X', A⟩ := q
  simp only at h1 h2 h3
  have hle : |X'| ≤ A := by rcases h3 with h3 | h3 <;> [exact h3.le; exact h3.2.le]
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hle
  refine hq ⟨(νA A, (X' - (3 - 2 * c)) / 10), ?_⟩
  simp only [ρ, Prod.mk.injEq]
  refine ⟨by omega, ?_⟩
  by_cases h6 : A % 6 = 1
  · simp only [νA, h6, ↓reduceIte]
    rw [abs_of_nonneg (by omega)]; omega
  · simp only [νA, h6, ↓reduceIte]
    rw [abs_of_neg (by omega)]; omega

lemma summable_of_X_pow_mul {ι : Type*} {f : ι → K⟦X⟧} (j : ℕ)
    (h : Summable fun i ↦ (X : K⟦X⟧) ^ j * f i) : Summable f := by
  obtain ⟨S, hS⟩ := h
  refine ⟨PowerSeries.mk fun d ↦ coeff (d + j) S, ?_⟩
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at hS ⊢
  intro d
  filter_upwards [hS (d + j)] with t ht
  rw [coeff_mk, ← ht, ← Finset.mul_sum, coeff_X_pow_mul]

/-- The folding: if the double sum (both families) has the sum `S`, then the cone sum is
summable and `S = 2Q^c·𝒩⁻_{(3−2c, 1)}`. -/
theorem fold (c : ℕ) (hc : c ≤ 1) (h2 : (2 : K) ≠ 0) {S : K⟦X⟧} (h : HasSum (fam c) S) :
    Summable (coneT (K := K) (3 - 2 * c) 1) ∧ S = 2 * X ^ (2 * c) * Nminus (3 - 2 * c) 1 := by
  have h1 : HasSum (Dt (K := K) (3 - 2 * c) c) S := by
    rw [← (ψ_injective c).hasSum_iff fun q hq ↦ by
      by_contra hne; exact hq (Dt_range c q hne)]
    convert h using 1
    exact funext (Dt_ψ c hc)
  have h3 : HasSum (fun q : ℤ × ℤ ↦ Dt (K := K) (3 - 2 * c) c (q, false) +
      Dt (3 - 2 * c) c (q, true)) S :=
    h1.prod_fiberwise fun q ↦ by
      simpa [Fintype.sum_bool, add_comm] using
        hasSum_fintype fun t ↦ Dt (K := K) (3 - 2 * c) c (q, t)
  have h4 : HasSum (fun p ↦ 2 * (X ^ (2 * c) * coneT (K := K) (3 - 2 * c) 1 p)) S := by
    rw [← (ρ_injective (3 - 2 * c)).hasSum_iff fun q hq ↦ Dt_off c q hq] at h3
    convert h3 using 1
    exact funext fun p ↦ (Dt_ρ c hc h2 p).symm
  have hs : Summable (coneT (K := K) (3 - 2 * c) 1) := by
    refine summable_of_X_pow_mul (2 * c) ?_
    convert h4.summable.mul_left (C (2⁻¹ : K)) using 1
    funext p
    rw [← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul]
  refine ⟨hs, ?_⟩
  rw [← h4.tsum_eq, Nminus, (hs.mul_left _).tsum_mul_left, hs.tsum_mul_left, mul_assoc]

/-! ## `ỹ₀` and `ỹ₁` as double sums -/

lemma hasSum_CT_z_Lsz (m : ℤ) : HasSum (fun n : ℕ ↦ γ n * X ^ n * θN (n + m))
    (CT (Θ * (E * (z m * Lsz))) : K⟦X⟧) := by
  have h := hasSum_CT ((hasSum_Lsz (K := K)).mul_left (Θ * E * z m))
  rw [show (Θ * (E * (z m * Lsz)) : ZR K) = Θ * E * z m * Lsz by ring]
  convert h using 1
  funext n
  rw [θN, ← CT_ι_mul]
  congr 1
  rw [map_mul, map_pow, ι_X, z_add]
  ring

/-- `ỹ_c = Σ_n γ_n s^{n+c}(τ(n + c) − τ(n − 2 − c))` for `c = 0, 1`. -/
lemma hasSum_yt (c : ℕ) (hc : c ≤ 1) : HasSum (fun n : ℕ ↦ γ n * X ^ n * X ^ c *
    (τ ((n : ℤ) + c) - τ ((n : ℤ) - 2 - c))) (yt c : K⟦X⟧) := by
  interval_cases c
  · have h := hasSum_CT_z_Lsz (K := K) 0
    rw [z_zero, one_mul] at h
    rw [yt, H_zero, one_mul, pow_zero, one_mul]
    convert h using 1
    funext n
    rw [(lemmaP123_ii _).1]
    push_cast; ring_nf
  · have h := (hasSum_CT_z_Lsz (K := K) 1).add (hasSum_CT_z_Lsz (K := K) (-1))
    rw [← map_add, ← mul_add, ← mul_add, ← add_mul] at h
    rw [yt, H_one, pow_one]
    convert h.mul_left X using 1
    funext n
    rw [(lemmaP123_ii _).1, (lemmaP123_ii _).1]
    push_cast; ring_nf

/-- The term `Q^{ab+(n+c)/2}(τ(n + c) − τ(n − 2 − c))` of the double sum, `n = a + b + 1`. -/
noncomputable def dterm (c : ℕ) (p : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + c) *
    (τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ) - τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c))

lemma dterm_eq (c : ℕ) (p : ℕ × ℕ) :
    (dterm c p : K⟦X⟧) = fam c (.inl p) + fam c (.inr p) := by
  rw [dterm, fam, fam]; ring

lemma summable_fam (c : ℕ) (g : ℕ × ℕ → K⟦X⟧) :
    Summable fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + c) * g p :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦
    (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

lemma hasSum_dterm (c : ℕ) (hc : c ≤ 1) : HasSum (dterm (K := K) c) (yt c) := by
  have hs : Summable (dterm (K := K) c) := summable_fam c _
  have h1 := hasSum_antidiag hs.hasSum
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_yt (K := K) c hc)
  simp only [range_one, sum_singleton, γ, range_zero, sum_empty, zero_mul, sub_zero] at h2
  have h3 : HasSum (fun m ↦ ∑ p ∈ antidiagonal m, dterm (K := K) c p) (yt c) := by
    convert h2 using 1
    funext m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ dterm (K := K) c (a, b)),
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [dterm]
    simp only
    rw [show j + (m - j) + 1 = m + 1 by omega, show m + 1 - 1 - j = m - j by omega,
      show 2 * j * (m - j) + (m + 1) + c = 2 * (j * (m - j)) + (m + 1) + c by ring,
      pow_add, pow_add]
    push_cast
    ring_nf
  rw [h3.unique h1]
  exact hs.hasSum

lemma hasSum_fam (c : ℕ) (hc : c ≤ 1) : HasSum (fam (K := K) c) (yt c) := by
  have hl : Summable (fam (K := K) c ∘ Sum.inl) :=
    summable_fam c fun p ↦ τ ((p.1 + p.2 + 1 + c : ℕ) : ℤ)
  have hr : Summable (fam (K := K) c ∘ Sum.inr) := by
    convert summable_fam (K := K) c fun p ↦ -τ (((p.1 + p.2 + 1 : ℕ) : ℤ) - 2 - c) using 1
    funext p
    simp only [Function.comp_apply, fam]
    ring
  have h := hl.hasSum.add hr.hasSum
  have he : yt c = ∑' p, (fam (K := K) c ∘ Sum.inl) p + ∑' p, (fam c ∘ Sum.inr) p := by
    refine (hasSum_dterm c hc).unique ?_
    convert h using 1
    exact funext fun p ↦ dterm_eq c p
  rw [he]
  exact hl.hasSum.sum hr.hasSum

/-- **Lemma P130 (α)** (v149): `2P₁ = Σ_{a,b≥0} Q^{ab+n/2}θ_n = ỹ₀`, `n = a + b + 1`.

Scope: in `K[[s]]`, `Q = s²`, over a field `K` with `2 ≠ 0` (for the weight `½` of the cone sum);
`P₁ = 𝒩⁻_{(3,1)}` the negative cone sum of `k = 1` (`Nminus`, summable), `θ_n` the constant terms
of Lemma P123 (`θN`), `ỹ₀ = CT[Θ(z)E(z)L(sz)]` (`yt`); the double sum as `HasSum` over `ℕ × ℕ`.
The folding onto the cone is the injection `ψ` into the points `(X, |Y|)` with a flag for
`a < b`, and `ρ` from `(ν, n′)` to `(X, |Y|)`.

[formalises: v149 Lemma P130 (α)] -/
theorem lemmaP130_α (h2 : (2 : K) ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) *
      θN ((p.1 + p.2 + 1 : ℕ) : ℤ)) (2 * Nminus 3 1) ∧ yt 0 = 2 * (Nminus 3 1 : K⟦X⟧) := by
  have hf := (fold (K := K) 0 (by norm_num) h2 (hasSum_fam 0 (by norm_num))).2
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero, pow_zero, mul_one] at hf
  refine ⟨?_, hf⟩
  rw [← hf]
  convert hasSum_dterm (K := K) 0 (by norm_num) using 1
  funext p
  rw [dterm, (lemmaP123_ii _).1]
  push_cast; ring_nf

/-- **Lemma P130 (β)** (v149): `2Q·P₃ = Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1}) = ỹ₁`,
`n = a + b + 1`.

Scope: in `K[[s]]`, `Q = s²`, over a field `K` with `2 ≠ 0`; `P₃ = 𝒩⁻_{(1,1)}` (`Nminus`),
`ỹ₁ = Q^{1/2}CT[Θ(z)E(z)H₁(z)L(sz)]` (`yt`); the double sum as `HasSum` over `ℕ × ℕ`.

[formalises: v149 Lemma P130 (β)] -/
theorem lemmaP130_β (h2 : (2 : K) ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + 1) *
      (θN ((p.1 + p.2 + 1 : ℕ) + 1 : ℤ) + θN ((p.1 + p.2 + 1 : ℕ) - 1 : ℤ)))
      (2 * X ^ 2 * Nminus 1 1) ∧ yt 1 = 2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧) := by
  have hf := (fold (K := K) 1 le_rfl h2 (hasSum_fam 1 le_rfl)).2
  norm_num at hf
  refine ⟨?_, hf⟩
  rw [← hf]
  convert hasSum_dterm (K := K) 1 le_rfl using 1
  funext p
  rw [dterm, (lemmaP123_ii _).1, (lemmaP123_ii _).1]
  push_cast; ring_nf

/-- **Lemma P130** (v149): `2P₁ = Σ_{a,b≥0} Q^{ab+n/2}θ_n = ỹ₀` and
`2Q·P₃ = Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1}) = ỹ₁`, `n = a + b + 1`.

Scope: in `K[[s]]`, `Q = s²`, over a field `K` with `2 ≠ 0`; `P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}`
the negative cone sums of `k = 1` (`Nminus`); the double sums as `HasSum` over `ℕ × ℕ`. The
remark that no automorphism of the form is needed is not a statement.

[formalises: v149 Lemma P130] -/
theorem lemmaP130 (h2 : (2 : K) ≠ 0) :
    (HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) *
      θN ((p.1 + p.2 + 1 : ℕ) : ℤ)) (2 * Nminus 3 1) ∧ yt 0 = 2 * (Nminus 3 1 : K⟦X⟧)) ∧
    (HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + 1) *
      (θN ((p.1 + p.2 + 1 : ℕ) + 1 : ℤ) + θN ((p.1 + p.2 + 1 : ℕ) - 1 : ℤ)))
      (2 * X ^ 2 * Nminus 1 1) ∧ yt 1 = 2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧)) :=
  ⟨lemmaP130_α h2, lemmaP130_β h2⟩

/-! ## Theorem 144 -/

/-- The lattice values of `k = 1`: `uK κ = u_{−κ}`, with `u₀ = −P₁`, `u₋₁ = −Q·P₃` and
`u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}` (v149 Theorem 144, v148). -/
noncomputable def uK : ℕ → K⟦X⟧
  | 0 => -Nminus 3 1
  | 1 => -(X ^ 2 * Nminus 1 1)
  | κ + 2 => X ^ (2 * (κ + 2)) * (uK κ - 1) + X ^ 2 * uK (κ + 1)

/-- **Theorem 144** (v149): for every `κ ≥ 0`,
`u_{−κ} = −½·ỹ_κ = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)]`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, over a field `K` with `2 ≠ 0`; `u_{−κ}` defined from the cone
sums `P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` and the three-term relation (`uK`); `ỹ_κ` is `yt κ`, which
is `Q^{κ/2}·CT[Θ·E·H_κ·L(sz)]` by definition. From (γ) (`theorem144_γ`) and Lemma P130.

[formalises: v149 Theorem 144] -/
theorem theorem144 (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * yt κ) ∧
      (yt κ : K⟦X⟧) = X ^ κ * CT (Θ * (E * (H κ * Lsz))) := by
  have key : ∀ κ, 2 * (uK κ : K⟦X⟧) = -yt κ ∧ 2 * (uK (κ + 1) : K⟦X⟧) = -yt (κ + 1) := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [uK, (lemmaP130_α h2).2]; ring
      · rw [uK, (lemmaP130_β h2).2]; ring
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      rw [uK, theorem144_γ]
      linear_combination X ^ (2 * (κ + 2)) * ih.1 + X ^ 2 * ih.2
  refine ⟨?_, rfl⟩
  rw [show (uK κ : K⟦X⟧) = -(-(C (2⁻¹ : K) * (2 * uK κ))) by
    rw [neg_neg, ← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul], (key κ).1]
  ring

end MockTheta.ZS
