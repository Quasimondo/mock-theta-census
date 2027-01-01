module

public import MockTheta.N74EM32
import Mathlib.Tactic

/-!
# Observation M35 (a) of v148: kernel-checked certificate

For `12 ≤ r ≤ 82` and `0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1` (582 cases) the dual sequence of `π̃` satisfies
`π̃̂_r ≡ −2Q^{⌈r/2⌉−1}Σ_{j≤J}(−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})Σ_{|n|≤j}(−1)ⁿQ^{n(3n−1)/2}` modulo
`Q^{⌈r/2⌉−1+b_r(J+1)}`; with Observation M32 (a) this gives the dual sequence of `π = π̃ − c`.
Same method as `N74EM32.lean`: evaluation at `Q = 2^{330}` modulo `2^{330·700}`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt
open scoped QTheory PowerSeries PowerSeries.DiscreteTopology

namespace MockTheta.N74

/-- `Σ_{j=0}^{J}(−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})·Σ_{|n|≤j}(−1)ⁿQ^{n(3n−1)/2}`. -/
noncomputable def n74_e_T (r J : ℕ) : ℤ[X] :=
  ∑ j ∈ range (J + 1), (-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1)) * n74_e_pent j

/-- The value of `n74_e_T r J` at `Q = 2^B`. -/
def n74_e_Tv (B r J : ℕ) : ℤ :=
  n74_e_rsumZ (fun j ↦ (-1) ^ j * (2 ^ (B * n74_e_b r j) - 2 ^ (B * (n74_e_b r j + 2 * j + 1))) *
    n74_e_pentv B j) (J + 1)

lemma n74_e_eval_T (B r J : ℕ) : (n74_e_T r J).eval (2 ^ B) = n74_e_Tv B r J := by
  rw [n74_e_Tv, n74_e_rsumZ_eq, n74_e_T, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_sub, eval_X, n74_e_eval_pent, ← pow_mul]
  ring_nf

lemma n74_e_tl_T (L r J : ℕ) : tl L (n74_e_T r J) ≤ (J + 1) * (2 * (2 * J + 1)) := by
  refine (tl_sum L _ _).trans ?_
  have : ∀ j ∈ range (J + 1), tl L ((-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1)) *
      n74_e_pent j) ≤ 2 * (2 * J + 1) := fun j hj ↦ by
    have hj' := mem_range.1 hj
    refine (tl_mul L _ _).trans ?_
    have h1 : tl L ((-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1))) ≤ 2 := by
      have := n74_e_tl_S L r 0
      simpa [n74_e_S] using
        (show tl L ((-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1))) ≤ 2 from by
          have h1 : ((-1 : ℤ[X]) ^ j) = C ((-1) ^ j) := by simp
          rw [h1, mul_assoc, tl_C_mul]
          have : ((-1 : ℤ) ^ j).natAbs = 1 := by simp
          rw [this, one_mul]
          refine (tl_X_pow_mul L _ _).trans ((tl_sub L _ _).trans ?_)
          have := tl_one L
          have := tl_X_pow L (2 * j + 1)
          omega)
    exact Nat.mul_le_mul h1 ((n74_e_tl_pent L j).trans (by omega))
  refine (sum_le_sum this).trans ?_
  simp

/-- `π̃_κ` (κ ≤ 82, as `y₈₂, …, y₀` of its dual) at `Q = 2^{330}` modulo `2^{330·700}`. -/
def n74_e_histB : List ℕ :=
  (n74_e_st 330 (2 ^ (330 * 700)) (fun n row ↦
    n74_e_rsum (fun m ↦ row.getD m 0 * 2 ^ (330 * m)) (n + 1) % 2 ^ (330 * 700)) 0 (2 ^ 330)
    83).2.1

/-- One case `(r, J)` of Observation M35 (a) at `Q = 2^{330}`. -/
def n74_e_caseB (hist : List ℕ) (r J : ℕ) : Bool :=
  decide ((r + 1) / 2 - 1 + n74_e_b r (J + 1) + r / 2 ≤ 700) &&
  ((((hist.getD (82 - r) 0 : ℕ) : ℤ) - 2 ^ (330 * (r / 2)) *
    (-2 * 2 ^ (330 * ((r + 1) / 2 - 1)) * n74_e_Tv 330 r J)) %
      2 ^ (330 * ((r + 1) / 2 - 1 + n74_e_b r (J + 1) + r / 2)) == 0)

/-- All 582 cases. -/
def n74_e_checkB : Bool := (List.range' 12 71).all fun r ↦
  (List.range ((2 * r - 7) / 10)).all fun J ↦ n74_e_caseB n74_e_histB r J

set_option maxRecDepth 100000 in
theorem n74_e_checkB_true : n74_e_checkB = true := by decide +kernel

set_option exponentiation.threshold 600 in
lemma n74_e_histB_spec (r : ℕ) (hr : r ≤ 82) :
    ((n74_e_histB.getD (82 - r) 0 : ℕ) : ℤ) ≡ (n74_e_y n74_e_pt r).eval (2 ^ 330)
      [ZMOD (2 : ℤ) ^ (330 * 700)] := by
  have key : ∀ M : ℕ, 0 < M → ∀ j < 83, (((n74_e_st 330 M (fun n row ↦
      n74_e_rsum (fun m ↦ row.getD m 0 * 2 ^ (330 * m)) (n + 1) % M) 0 (2 ^ 330) 83).2.1.getD j
      0 : ℕ) : ℤ) ≡ (n74_e_y n74_e_pt (83 - 1 - j)).eval (2 ^ 330) [ZMOD M] := fun M hM ↦
    (n74_e_st_spec 330 M hM n74_e_h 0 X _ 0 (2 ^ 330)
      (by simp only [Nat.cast_zero, eval_zero]; rfl) (by push_cast; rw [eval_X])
      (fun n row hrow ↦ by
        refine (n74_e_mod_modEq _ _).trans ?_
        rw [n74_e_h, eval_finsetSum]
        refine n74_e_rsum_modEq _ _ _ fun m _ ↦ ?_
        simp only [eval_mul, eval_pow, eval_X, n74_e_eval_qChoose]
        push_cast
        rw [pow_mul]
        exact (hrow m).mul (Int.ModEq.refl _)) 83).2.2.1
  have := key (2 ^ (330 * 700)) (Nat.pos_of_ne_zero (by positivity)) (82 - r) (by omega)
  rw [show 83 - 1 - (82 - r) = r by omega] at this
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

set_option exponentiation.threshold 600 in
/-- The part of Observation M35 (a) about `π̃`, as coefficients of polynomials. -/
theorem n74_e_observationM35_a_pt (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 82) (J : ℕ)
    (hJ : J ≤ (2 * r - 7) / 10 - 1) (i : ℕ) (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    (n74_e_dual n74_e_pt r).coeff i =
      (C (-2) * X ^ ((r + 1) / 2 - 1) * n74_e_T r J).coeff i := by
  have hc := n74_e_checkB_true
  simp only [n74_e_checkB, List.all_eq_true, List.mem_range', List.mem_range] at hc
  have hcase := hc r ⟨r - 12, by omega, by omega⟩ J (by omega)
  simp only [n74_e_caseB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
  obtain ⟨hL, hmod⟩ := hcase
  set a := (r + 1) / 2 - 1
  set N := a + n74_e_b r (J + 1)
  set P : ℤ[X] := C (-2) * X ^ a * n74_e_T r J
  have hP : P.eval (2 ^ 330) = -2 * 2 ^ (330 * a) * n74_e_Tv 330 r J := by
    simp only [P, eval_mul, eval_C, eval_pow, eval_X]
    rw [n74_e_eval_T, ← pow_mul]
  have hty : tl (N + r / 2) (n74_e_y n74_e_pt r) ≤ 16 ^ 82 :=
    (n74_e_tl_y _ 121 (n74_e_tl_pt _) n74_e_hG r (by omega)).trans
      (Nat.pow_le_pow_right (by norm_num) hr2)
  have htP : tl (N + r / 2) P ≤ 2 * (15 * (2 * 29)) := by
    have hJ14 : J ≤ 14 := by omega
    refine (tl_mul _ _ _).trans ?_
    have h1 : tl (N + r / 2) (C (-2) * X ^ a) ≤ 2 := by
      rw [tl_C_mul]; simpa using tl_X_pow (N + r / 2) a
    have h3 := n74_e_tl_T (N + r / 2) r J
    have h4 : (J + 1) * (2 * (2 * J + 1)) ≤ 15 * (2 * 29) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_le_mul h1 (h3.trans h4)
  have hb : 2 * (tl (N + r / 2) (n74_e_y n74_e_pt r) + tl (N + r / 2) P) < 2 ^ 330 := by
    have : 2 * (16 ^ 82 + 2 * (15 * (2 * 29))) < 2 ^ 330 := by norm_num
    omega
  have hdec := n74_e_decode (B := 330) (L := 700) (L' := N + r / 2) (k := r / 2) hL
    (n74_e_y n74_e_pt r) P _ _ (n74_e_histB_spec r hr2) hP hb hmod
  rw [n74_e_coeff_dual n74_e_dvd_pt, hdec (i + r / 2) (by omega), coeff_X_pow_mul]

lemma n74_e_y_sub (x x' : ℕ → ℤ[X]) (n : ℕ) :
    n74_e_y (fun κ ↦ x κ - x' κ) n = n74_e_y x n - n74_e_y x' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [n74_e_y_eq, n74_e_y_eq x, n74_e_y_eq x']
    have : ∀ m ∈ range (n / 2), X ^ (m + 1) * qChoose X n (m + 1) *
        n74_e_y (fun κ ↦ x κ - x' κ) (n - 2 * (m + 1)) = X ^ (m + 1) * qChoose X n (m + 1) *
        n74_e_y x (n - 2 * (m + 1)) - X ^ (m + 1) * qChoose X n (m + 1) *
        n74_e_y x' (n - 2 * (m + 1)) := fun m hm ↦ by
      rw [ih _ (by have := mem_range.1 hm; omega)]; ring
    rw [sum_congr rfl this, sum_sub_distrib]
    ring

/-- **Observation M35 (a)** (v148): for `12 ≤ r ≤ 82` and `0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1`,
`π̃̂_r ≡ −2Q^{⌈r/2⌉−1}Σ_{j=0}^{J}(−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})Σ_{|n|≤j}(−1)ⁿQ^{n(3n−1)/2}` modulo
`Q^{⌈r/2⌉−1+b_r(J+1)}`; and, with Observation M32 (a), the dual sequence of `π = π̃ − c` is
`−2Q^{⌈r/2⌉−1}Σ_j(−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})((Q)∞ + Σ_{|n|≤j}(−1)ⁿQ^{n(3n−1)/2})` there.

Scope: in `ℤ[Q]`, `ℤ[[Q]]`; `π̃_κ` is `n74_e_pt`, `π_κ` is taken as `π̃_κ − c_κ` (the identity
`π = −c + π̃` proved in v148 §4 is not re-derived from the recurrence of `π`); the dual sequences
are `n74_e_dual`. Kernel-checked (`n74_e_checkB_true`, `n74_e_checkA_true`); no proof for
general `r`. Part (b) is `n74_e_observationM35_b` (`N74EM35b.lean`).

[formalises: v148 Observation M35 (a)] -/
theorem n74_e_observationM35_a (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 82) (J : ℕ)
    (hJ : J ≤ (2 * r - 7) / 10 - 1) (i : ℕ) (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    (n74_e_dual n74_e_pt r).coeff i =
      (C (-2) * X ^ ((r + 1) / 2 - 1) * n74_e_T r J).coeff i ∧
    (n74_e_dual (fun κ ↦ n74_e_pt κ - n74_e_c κ) r).coeff i =
      PowerSeries.coeff i (-2 * PowerSeries.X ^ ((r + 1) / 2 - 1) *
        ((PowerSeries.X; PowerSeries.X)_∞ * ((n74_e_S r J : ℤ[X]) : ℤ⟦X⟧) +
          ((n74_e_T r J : ℤ[X]) : ℤ⟦X⟧))) := by
  have h1 := n74_e_observationM35_a_pt r hr1 hr2 J hJ i hi
  refine ⟨h1, ?_⟩
  have hdvd : ∀ n, X ^ (n / 2) ∣ (fun κ ↦ n74_e_pt κ - n74_e_c κ) n :=
    fun n ↦ dvd_sub (n74_e_dvd_pt n) (n74_e_dvd_c n)
  have h2 := n74_e_observationM32_a r hr1 (by omega) J hJ i hi
  rw [n74_e_coeff_dual hdvd, n74_e_y_sub, coeff_sub, ← n74_e_coeff_dual n74_e_dvd_pt,
    ← n74_e_coeff_dual n74_e_dvd_c, h1, h2, n74_e_A, ← Polynomial.coeff_coe]
  rw [show (-2 * PowerSeries.X ^ ((r + 1) / 2 - 1) *
      ((PowerSeries.X; PowerSeries.X)_∞ * ((n74_e_S r J : ℤ[X]) : ℤ⟦X⟧) +
        ((n74_e_T r J : ℤ[X]) : ℤ⟦X⟧)) : ℤ⟦X⟧) =
      ((C (-2) * X ^ ((r + 1) / 2 - 1) * n74_e_T r J : ℤ[X]) : ℤ⟦X⟧) -
      2 * PowerSeries.X ^ ((r + 1) / 2 - 1) * (PowerSeries.X; PowerSeries.X)_∞ *
        ((n74_e_S r J : ℤ[X]) : ℤ⟦X⟧) by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X]
    simp only [map_neg, map_ofNat]
    ring, map_sub]

end MockTheta.N74
