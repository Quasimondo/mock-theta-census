module

public import QSeries.LinearAlgebra.SingularMinMax
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# A certificate for a lower bound on a singular value of a matrix

For `A : Matrix (Fin N) (Fin k) ℂ` whose rows are, up to factors `z_κ` with `|z_κ| ≥ 1`, the rows
of a real matrix `B`, and real vectors `V_1, …, V_r ∈ ℝ^k`, put `W = B·V` and

  `G_{ij} = Σ_κ W_{κi}W_{κj} − c²·Σ_ℓ V_{iℓ}V_{jℓ}`.

If `G` is strictly diagonally dominant (`G_{ii} > Σ_{j≠i}|G_{ij}|`), then
`c ≤ σ_{r−1}(A)`, the singular value number `r − 1` (from `0`) of `A : ℂ^k → ℂ^N`
(`le_singularValues_of_gram`). With enclosures `|B_{κℓ} − b_{κℓ}| ≤ β_{κℓ}` the dominance follows
from a check on the rational data `b, β, V` (`gramOK`, `gram_dom_of_check`).
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Finset Module ComplexConjugate

/-- `|Σ_i y_i a_i|² = Σ_{i,j} a_i a_j Re(ȳ_i y_j)` for real `a`. -/
lemma normSq_sum_real {r : ℕ} (y : Fin r → ℂ) (a : Fin r → ℝ) :
    ‖∑ i, y i * a i‖ ^ 2 = ∑ i, ∑ j, a i * a j * (conj (y i) * y j).re := by
  have hw : ∀ w : ℂ, Complex.normSq w = (conj w * w).re := fun w ↦ by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, hw, map_sum, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal]
  rw [show conj (y i) * (a i : ℂ) * (y j * a j) = ((a i * a j : ℝ) : ℂ) * (conj (y i) * y j) by
    push_cast; ring, Complex.re_ofReal_mul]

/-- **Diagonal dominance**: a real symmetric `G` with `G_{ii} > Σ_{j≠i}|G_{ij}|` gives a positive
Hermitian form on `ℂ^r ∖ {0}`. -/
lemma gram_pos {r : ℕ} (G : Fin r → Fin r → ℝ) (hsym : ∀ i j, G i j = G j i)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else |G i j|) < G i i) (y : Fin r → ℂ) (hy : y ≠ 0) :
    0 < ∑ i, ∑ j, G i j * (conj (y i) * y j).re := by
  set off : Fin r → Fin r → ℝ := fun i j ↦ if j = i then 0 else |G i j|
  have hoff : ∀ i j, off i j = off j i := fun i j ↦ by
    simp only [off]
    by_cases h : j = i
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hsym]
  have hterm : ∀ i j, G i j * (conj (y i) * y j).re ≥
      (if j = i then G i i * ‖y i‖ ^ 2 else 0) - off i j * (‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2 := by
    intro i j
    by_cases h : j = i
    · subst h
      simp only [off, ite_true, zero_mul, zero_div, sub_zero]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    · simp only [off, h, ite_false, zero_sub]
      have h1 : |(conj (y i) * y j).re| ≤ ‖y i‖ * ‖y j‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      have h2 : ‖y i‖ * ‖y j‖ ≤ (‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖y i‖ - ‖y j‖)]
      have h3 : -(|G i j| * |(conj (y i) * y j).re|) ≤ G i j * (conj (y i) * y j).re := by
        rw [← abs_mul]; exact neg_abs_le _
      nlinarith [abs_nonneg (G i j), abs_nonneg (conj (y i) * y j).re]
  have hsum : ∑ i, ∑ j, G i j * (conj (y i) * y j).re ≥
      ∑ i, (G i i - ∑ j, off i j) * ‖y i‖ ^ 2 := by
    have e1 : ∑ i, ∑ j, off i j * (‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2 =
        ∑ i, (∑ j, off i j) * ‖y i‖ ^ 2 := by
      have e2 : ∑ i, ∑ j, off i j * ‖y j‖ ^ 2 = ∑ i, ∑ j, off i j * ‖y i‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hoff]
      simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div, e2,
        Finset.sum_mul]
      ring
    calc ∑ i, ∑ j, G i j * (conj (y i) * y j).re
        ≥ ∑ i, ∑ j, ((if j = i then G i i * ‖y i‖ ^ 2 else 0) -
            off i j * (‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
      _ = ∑ i, (G i i - ∑ j, off i j) * ‖y i‖ ^ 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e1]
          rw [← Finset.sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i0, hi0⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  refine lt_of_lt_of_le ?_ hsum
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (by linarith [hdom i]) (by positivity))
    ⟨i0, Finset.mem_univ _, mul_pos (by linarith [hdom i0]) (by positivity)⟩

lemma sum3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ i, ∑ j, ∑ κ, f i j κ = ∑ κ, ∑ i, ∑ j, f i j κ := by
  calc _ = ∑ i, ∑ κ, ∑ j, f i j κ := sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The matrix `G` of the certificate. -/
noncomputable def gramG {N k r : ℕ} (B : Matrix (Fin N) (Fin k) ℝ) (V : Fin r → Fin k → ℝ)
    (c2 : ℝ) (i j : Fin r) : ℝ :=
  ∑ κ, (∑ ℓ, B κ ℓ * V i ℓ) * (∑ ℓ, B κ ℓ * V j ℓ) - c2 * ∑ ℓ, V i ℓ * V j ℓ

/-- The span of the `V_i` (dimension `r`) on which `c‖x‖ ≤ ‖A x‖`, under the hypotheses of
`le_singularValues_of_gram`. -/
theorem gram_span_bound {N k r : ℕ} (A : Matrix (Fin N) (Fin k) ℂ)
    (B : Matrix (Fin N) (Fin k) ℝ) (hAB : ∀ κ, ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ∀ ℓ, A κ ℓ = z * B κ ℓ)
    (V : Fin r → Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else |gramG B V (c ^ 2) i j|) < gramG B V (c ^ 2) i i) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin k)), finrank ℂ U = r ∧
      ∀ x ∈ U, c * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  choose z hz1 hz using hAB
  set T := Matrix.toEuclideanLin A
  set v : Fin r → EuclideanSpace ℂ (Fin k) := fun i ↦ WithLp.toLp 2 fun ℓ ↦ (V i ℓ : ℂ)
  set G := gramG B V (c ^ 2)
  have hsym : ∀ i j, G i j = G j i := fun i j ↦ by
    simp only [G, gramG]
    rw [show ∑ ℓ, V i ℓ * V j ℓ = ∑ ℓ, V j ℓ * V i ℓ from sum_congr rfl fun _ _ ↦ mul_comm _ _]
    congr 1
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- the key inequality for `x = Σ y_i v_i`
  have key : ∀ y : Fin r → ℂ, ‖T (∑ i, y i • v i)‖ ^ 2 - c ^ 2 * ‖∑ i, y i • v i‖ ^ 2 ≥
      ∑ i, ∑ j, G i j * (conj (y i) * y j).re := by
    intro y
    have hx : ∀ ℓ, (∑ i, y i • v i) ℓ = ∑ i, y i * V i ℓ := fun ℓ ↦ by
      simp [v]
    have hTx : ∀ κ, (T (∑ i, y i • v i)) κ =
        z κ * ∑ i, y i * (∑ ℓ, B κ ℓ * V i ℓ) := by
      intro κ
      simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hz κ, hx, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl fun ℓ _ ↦ by ring
    have hn1 : ‖∑ i, y i • v i‖ ^ 2 = ∑ ℓ, ∑ i, ∑ j, V i ℓ * V j ℓ * (conj (y i) * y j).re := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun ℓ _ ↦ by rw [hx, normSq_sum_real y (fun i ↦ V i ℓ)]
    have hn2 : ‖T (∑ i, y i • v i)‖ ^ 2 ≥
        ∑ κ, ∑ i, ∑ j, (∑ ℓ, B κ ℓ * V i ℓ) * (∑ ℓ, B κ ℓ * V j ℓ) * (conj (y i) * y j).re := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_le_sum fun κ _ ↦ ?_
      rw [hTx, norm_mul, mul_pow, ← normSq_sum_real y (fun i ↦ ∑ ℓ, B κ ℓ * V i ℓ)]
      have h1 := hz1 κ
      have h0 := norm_nonneg (∑ i, y i * ((∑ ℓ, B κ ℓ * V i ℓ : ℝ) : ℂ))
      have : (1 : ℝ) ≤ ‖z κ‖ ^ 2 := by nlinarith
      push_cast
      nlinarith [sq_nonneg ‖∑ i, y i * ∑ ℓ, (B κ ℓ : ℂ) * (V i ℓ : ℂ)‖]
    have hG : ∑ i, ∑ j, G i j * (conj (y i) * y j).re =
        ∑ κ, ∑ i, ∑ j, (∑ ℓ, B κ ℓ * V i ℓ) * (∑ ℓ, B κ ℓ * V j ℓ) * (conj (y i) * y j).re -
          c ^ 2 * ∑ ℓ, ∑ i, ∑ j, V i ℓ * V j ℓ * (conj (y i) * y j).re := by
      have e1 : ∀ i j, G i j * (conj (y i) * y j).re =
          ∑ κ, (∑ ℓ, B κ ℓ * V i ℓ) * (∑ ℓ, B κ ℓ * V j ℓ) * (conj (y i) * y j).re -
            c ^ 2 * ∑ ℓ, V i ℓ * V j ℓ * (conj (y i) * y j).re := fun i j ↦ by
        simp only [G, gramG]; rw [sub_mul, Finset.sum_mul, mul_assoc, Finset.sum_mul]
      simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum3]; congr 2; exact sum3 _
    rw [hG, hn1]
    linarith
  -- independence and the bound on the span
  have hpos : ∀ y : Fin r → ℂ, y ≠ 0 →
      0 < ‖T (∑ i, y i • v i)‖ ^ 2 - c ^ 2 * ‖∑ i, y i • v i‖ ^ 2 :=
    fun y hy ↦ lt_of_lt_of_le (gram_pos G hsym hdom y hy) (key y)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    by_contra hne
    have hy0 : y ≠ 0 := fun h ↦ hne fun i ↦ by rw [h]; rfl
    have := hpos y hy0
    rw [hy, map_zero, norm_zero] at this
    simp at this
  set U := Submodule.span ℂ (Set.range v)
  have hU : finrank ℂ U = r := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  have h1 : c ^ 2 * ‖∑ i, y i • v i‖ ^ 2 ≤ ‖T (∑ i, y i • v i)‖ ^ 2 := by
    by_cases hy : y = 0
    · subst hy; simp
    · linarith [hpos y hy]
  have h2 : (c * ‖∑ i, y i • v i‖) ^ 2 ≤ ‖T (∑ i, y i • v i)‖ ^ 2 := by
    rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2

/-- **The certificate**: rows of `A` are `z_κ·B_κ` with `|z_κ| ≥ 1`, and `G` (with `c²`) is
strictly diagonally dominant; then `c ≤ σ_{r−1}(A)`. -/
theorem le_singularValues_of_gram {N k r : ℕ} (hr : 0 < r) (A : Matrix (Fin N) (Fin k) ℂ)
    (B : Matrix (Fin N) (Fin k) ℝ) (hAB : ∀ κ, ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ∀ ℓ, A κ ℓ = z * B κ ℓ)
    (V : Fin r → Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else |gramG B V (c ^ 2) i j|) < gramG B V (c ^ 2) i i) :
    c ≤ (Matrix.toEuclideanLin A).singularValues (r - 1) := by
  obtain ⟨U, hU, h⟩ := gram_span_bound A B hAB V hc hdom
  exact le_singularValues_of_forall_le _ U (by omega) hc h

/-- Rows with factors of norm `≥ 1` only increase `‖A x‖`. -/
lemma norm_toEuclideanLin_le_of_rows {N k : ℕ} (A B : Matrix (Fin N) (Fin k) ℂ)
    (hAB : ∀ κ, ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ∀ ℓ, A κ ℓ = z * B κ ℓ) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanLin B x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  choose z hz1 hz using hAB
  have hrow : ∀ κ, (Matrix.toEuclideanLin A x) κ = z κ * (Matrix.toEuclideanLin B x) κ := by
    intro κ
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hz κ, Finset.mul_sum]
    exact sum_congr rfl fun ℓ _ ↦ by simp [mul_assoc]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun κ _ ↦ ?_
  rw [hrow, norm_mul, mul_pow]
  have := hz1 κ
  have h0 := sq_nonneg ‖(Matrix.toEuclideanLin B x) κ‖
  have h1 : 1 ≤ ‖z κ‖ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- With `|E_{κℓ}| ≤ β_κ` and `k·Σ_κ β_κ² ≤ ε²`: `‖E x‖ ≤ ε‖x‖`. -/
lemma norm_toEuclideanLin_le_of_entries {N k : ℕ} (E : Matrix (Fin N) (Fin k) ℂ)
    (β : Fin N → ℝ) (hE : ∀ κ ℓ, ‖E κ ℓ‖ ≤ β κ) {ε : ℝ} (hε : 0 ≤ ε)
    (hβ : k * ∑ κ, β κ ^ 2 ≤ ε ^ 2) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanLin E x‖ ≤ ε * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have hrow : ∀ κ, ‖(Matrix.toEuclideanLin E x) κ‖ ^ 2 ≤ β κ ^ 2 * (k * ‖x‖ ^ 2) := by
    intro κ
    have h1 : ‖(Matrix.toEuclideanLin E x) κ‖ ≤ β κ * ∑ ℓ, ‖x ℓ‖ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hE κ ℓ) (norm_nonneg _)
    have h2 : (∑ ℓ, ‖x ℓ‖) ^ 2 ≤ k * ‖x‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
        (f := fun ℓ ↦ ‖x ℓ‖)
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [EuclideanSpace.norm_sq_eq]
      exact this
    calc ‖(Matrix.toEuclideanLin E x) κ‖ ^ 2 ≤ (β κ * ∑ ℓ, ‖x ℓ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = β κ ^ 2 * (∑ ℓ, ‖x ℓ‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ κ, ‖(Matrix.toEuclideanLin E x) κ‖ ^ 2 ≤ ∑ κ, β κ ^ 2 * (k * ‖x‖ ^ 2) :=
        sum_le_sum fun κ _ ↦ hrow κ
    _ = (k * ∑ κ, β κ ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]; ring
    _ ≤ ε ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hβ (by positivity)
    _ = (ε * ‖x‖) ^ 2 := by ring

/-- **The certificate with approximate data**: rows of `A` are `z_κ·B_κ` with `|z_κ| ≥ 1` and
complex `B`; the real matrix `B₀` approximates `B` (`|B_{κℓ} − B₀_{κℓ}| ≤ β_κ`,
`k·Σβ_κ² ≤ ε²`), and `G(B₀, V)` with `(c + ε)²` is strictly diagonally dominant; then
`c ≤ σ_{r−1}(A)`. -/
theorem le_singularValues_of_gram_approx {N k r : ℕ} (hr : 0 < r)
    (A B : Matrix (Fin N) (Fin k) ℂ) (hAB : ∀ κ, ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ∀ ℓ, A κ ℓ = z * B κ ℓ)
    (B₀ : Matrix (Fin N) (Fin k) ℝ) (β : Fin N → ℝ) (hB : ∀ κ ℓ, ‖B κ ℓ - B₀ κ ℓ‖ ≤ β κ)
    {ε : ℝ} (hε : 0 ≤ ε) (hβ : k * ∑ κ, β κ ^ 2 ≤ ε ^ 2)
    (V : Fin r → Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else |gramG B₀ V ((c + ε) ^ 2) i j|) <
      gramG B₀ V ((c + ε) ^ 2) i i) :
    c ≤ (Matrix.toEuclideanLin A).singularValues (r - 1) := by
  set A₀ : Matrix (Fin N) (Fin k) ℂ := fun κ ℓ ↦ (B₀ κ ℓ : ℂ)
  obtain ⟨U, hU, h⟩ := gram_span_bound A₀ B₀ (fun κ ↦ ⟨1, by simp, fun ℓ ↦ by simp [A₀]⟩) V
    (by positivity) hdom
  refine le_singularValues_of_forall_le _ U (by omega) hc fun x hx ↦ ?_
  have h1 := h x hx
  have h2 := norm_toEuclideanLin_le_of_rows A B hAB x
  have h3 := norm_toEuclideanLin_le_of_entries (B - A₀) β (fun κ ℓ ↦ hB κ ℓ) hε hβ x
  have h4 : Matrix.toEuclideanLin A₀ x =
      Matrix.toEuclideanLin B x - Matrix.toEuclideanLin (B - A₀) x := by
    rw [map_sub, LinearMap.sub_apply]; abel
  have h5 := norm_sub_le (Matrix.toEuclideanLin B x) (Matrix.toEuclideanLin (B - A₀) x)
  rw [← h4] at h5
  nlinarith

end QSeries.LinearAlgebra
