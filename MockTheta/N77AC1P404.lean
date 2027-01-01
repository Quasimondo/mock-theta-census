module

public import QSeries.Identities.PentagonalQBinomial
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# v286 Lemma P404 (1): the mod-3 finite q-binomial identities, and their Bailey pairs

Over any commutative ring, with the Gaussian binomial `[M; m]_q` extended by `0` outside
`0 ≤ m ≤ M` (`gz`, from `QSeries.Identities.PentagonalQBinomial`) and `q^e = q^{e.toNat}` for
integer exponents (`n77_ac1_pz`; every exponent used is `≥ 0`):

  `A(N) = Σ_{k∈ℤ} (q^{3k²−k}[2N; N+3k] − q^{3k²+k}[2N; N+3k+1]) = q^{N²}`   (`n77_ac1_A_eq`),
  `B(N) = Σ_{k∈ℤ} q^{3k²+2k}([2N+1; N+3k+1] − [2N+1; N+3k+2]) = q^{N²+N}`  (`n77_ac1_B_eq`),

by the two q-Pascal recurrences `B(N) = q^N A(N)`, `A(N+1) = q^{N+1} B(N)` (the proof of the
text). Over a field with `(q; q)_k ≠ 0` for all `k`, dividing by `(q; q)_{2N}`, `(q; q)_{2N+1}`
and grouping the pairs `{N − r, N + r}`, `{N − r, N + r + 1}` gives the two Bailey pairs of the
proof of v286 Theorem 330 (a): relative to `a = 1` with `β_N = q^{N²}/(q; q)_{2N}`
(`n77_ac1_bp0`) and relative to `a = q` with `β_N = (1 − q)q^{N²+N}/(q; q)_{2N+1}`
(`n77_ac1_bp1`). The `α` are given through their two-sided versions `α̃ : ℤ → R`
(`α_0 = α̃(0)`, `α_r = α̃(r) + α̃(−r)`, resp. `α_r = ψ̃(r) + ψ̃(−r−1)`); their closed forms are
`n77_ac1_al0_three` etc.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Identities.PentagonalQBinomial

section ring

variable {R : Type*} [CommRing R] (q : R)

/-- `q^e` for an integer exponent (`q^0` for `e < 0`). -/
def n77_ac1_pz (e : ℤ) : R := q ^ e.toNat

lemma n77_ac1_pz_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    n77_ac1_pz q a * n77_ac1_pz q b = n77_ac1_pz q (a + b) := by
  unfold n77_ac1_pz; rw [← pow_add]; congr 1; omega

lemma n77_ac1_pz_nat (e : ℕ) : n77_ac1_pz q (e : ℤ) = q ^ e := by simp [n77_ac1_pz]

lemma n77_ac1_nn (k c : ℤ) (hc : |c| ≤ 3) : 0 ≤ 3 * k ^ 2 + c * k := by
  have := abs_le.mp hc
  rcases lt_trichotomy k 0 with h | rfl | h
  · have h1 : 3 * k + c ≤ 0 := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le h1]
  · simp
  · have h1 : 0 ≤ 3 * k + c := by omega
    nlinarith [mul_nonneg h.le h1]

lemma n77_ac1_nnA (k : ℤ) : 0 ≤ 3 * k ^ 2 - k := by
  have := n77_ac1_nn k (-1) (by norm_num); linarith

lemma n77_ac1_nnB (k : ℤ) : 0 ≤ 3 * k ^ 2 + k := by
  have := n77_ac1_nn k 1 (by norm_num); linarith

lemma n77_ac1_nnC (k : ℤ) : 0 ≤ 3 * k ^ 2 + 2 * k := n77_ac1_nn k 2 (by norm_num)

lemma n77_ac1_gz_symm (M : ℕ) (m : ℤ) : gz q M m = gz q M (M - m) := by
  rcases lt_or_ge m 0 with h | h
  · rw [gz_neg q h, gz_gt q (by omega)]
  rcases lt_or_ge (M : ℤ) m with h' | h'
  · rw [gz_gt q h', gz_neg q (by omega)]
  rw [gz_of_nonneg q h, gz_of_nonneg q (by omega)]
  have := qChoose_symm (q := q) (n := M) (k := m.toNat) (by omega)
  rw [← this]; congr 1; omega

lemma n77_ac1_pz_mul_gz {M : ℕ} {m a b c : ℤ} (ha : 0 ≤ a)
    (h : 0 ≤ m → m ≤ M → 0 ≤ b ∧ a + b = c) :
    n77_ac1_pz q a * (n77_ac1_pz q b * gz q M m) = n77_ac1_pz q c * gz q M m := by
  rcases lt_or_ge m 0 with h1 | h1
  · simp [gz_neg q h1]
  rcases lt_or_ge (M : ℤ) m with h2 | h2
  · simp [gz_gt q h2]
  obtain ⟨hb, hc⟩ := h h1 h2
  rw [← mul_assoc, n77_ac1_pz_add q ha hb, hc]

lemma n77_ac1_pz_gz {M : ℕ} {m a b : ℤ} (h : 0 ≤ m → m ≤ M → a = b) :
    n77_ac1_pz q a * gz q M m = n77_ac1_pz q b * gz q M m := by
  rcases lt_or_ge m 0 with h1 | h1
  · simp [gz_neg q h1]
  rcases lt_or_ge (M : ℤ) m with h2 | h2
  · simp [gz_gt q h2]
  rw [h h1 h2]

lemma n77_ac1_gz_far {M N : ℕ} (hM : M ≤ 2 * N + 2) {k d : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 2)
    (hk : ((N : ℤ) + 1) < |k|) : gz q M (N + 3 * k + d) = 0 := by
  rcases lt_abs.mp hk with h | h
  · exact gz_gt q (by omega)
  · exact gz_neg q (by omega)

/-- A function on `ℤ` vanishing for `|k| > L` has finite support. -/
lemma n77_ac1_fin {M : Type*} [AddCommMonoid M] (f : ℤ → M) (L : ℤ)
    (h : ∀ k : ℤ, L < |k| → f k = 0) : Function.HasFiniteSupport f :=
  (Set.finite_Icc (-L) L).subset fun k hk ↦ by
    by_contra hc
    simp only [Set.mem_Icc, not_and_or, not_le] at hc
    exact hk (h k (lt_abs.mpr (by omega)))

/-- `A(N) = Σ_{k∈ℤ} (q^{3k²−k}[2N; N+3k] − q^{3k²+k}[2N; N+3k+1])`. -/
def n77_ac1_A (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (3 * k ^ 2 - k) * gz q (2 * N) (N + 3 * k) -
    n77_ac1_pz q (3 * k ^ 2 + k) * gz q (2 * N) (N + 3 * k + 1))

/-- `B(N) = Σ_{k∈ℤ} q^{3k²+2k}([2N+1; N+3k+1] − [2N+1; N+3k+2])`. -/
def n77_ac1_B (N : ℕ) : R :=
  ∑ᶠ k : ℤ, n77_ac1_pz q (3 * k ^ 2 + 2 * k) *
    (gz q (2 * N + 1) (N + 3 * k + 1) - gz q (2 * N + 1) (N + 3 * k + 2))

/-- The reflection `k ↦ −k − 1` of `ℤ`. -/
def n77_ac1_refl : ℤ ≃ ℤ where
  toFun k := -k - 1
  invFun k := -k - 1
  left_inv k := by simp
  right_inv k := by simp

/-- The reflection `k ↦ −k` of `ℤ`. -/
def n77_ac1_negE : ℤ ≃ ℤ := Equiv.neg ℤ

/-- The shift `k ↦ k + 1` of `ℤ`. -/
def n77_ac1_shiftE : ℤ ≃ ℤ := Equiv.addRight 1

/-- Step 1 of the proof: `B(N) = q^N A(N)`. -/
theorem n77_ac1_B_eq_A (N : ℕ) : n77_ac1_B q N = q ^ N * n77_ac1_A q N := by
  set G : ℤ → R := fun m ↦ gz q (2 * N) m with hG
  have hfar : ∀ {k d : ℤ}, -1 ≤ d → d ≤ 2 → ((N : ℤ) + 1) < |k| → G (N + 3 * k + d) = 0 :=
    fun h1 h2 hk ↦ n77_ac1_gz_far q (by omega) h1 h2 hk
  have hfar0 : ∀ {k : ℤ}, ((N : ℤ) + 1) < |k| → G (N + 3 * k) = 0 := fun hk ↦ by
    simpa using hfar (d := 0) (by norm_num) (by norm_num) hk
  -- the termwise identity
  have hterm : ∀ k : ℤ, n77_ac1_pz q (3 * k ^ 2 + 2 * k) *
      (gz q (2 * N + 1) (N + 3 * k + 1) - gz q (2 * N + 1) (N + 3 * k + 2)) =
      n77_ac1_pz q (3 * k ^ 2 - k + N) * G (N + 3 * k) -
        n77_ac1_pz q (3 * k ^ 2 + 5 * k + 2 + N) * G (N + 3 * k + 2) := by
    intro k
    have h1 := gz_pascal2 q (2 * N) (N + 3 * k + 1)
    have h2 := gz_pascal1 q (2 * N) (N + 3 * k + 2)
    simp only [add_sub_cancel_right, show (N : ℤ) + 3 * k + 2 - 1 = N + 3 * k + 1 by ring]
      at h1 h2
    rw [h1, h2]
    have ha := n77_ac1_nn k 2 (by norm_num)
    have e1 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k)
      (b := ((2 * N : ℕ) : ℤ) + 1 - (N + 3 * k + 1)) (c := 3 * k ^ 2 - k + N) ha
      (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
    have e2 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k + 2)
      (b := N + 3 * k + 2) (c := 3 * k ^ 2 + 5 * k + 2 + N) ha
      (fun h _ ↦ ⟨h, by ring⟩)
    simp only [n77_ac1_pz] at e1 e2 ⊢
    rw [hG]; simp only
    linear_combination e1 - e2
  have hU : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 - k + N) * G (N + 3 * k) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfar0 hk]
  have hV : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 + 5 * k + 2 + N) * G (N + 3 * k + 2) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfar (d := 2) (by norm_num) le_rfl hk]
  have hU' : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 - k) * G (N + 3 * k) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfar0 hk]
  have hW : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 + k) * G (N + 3 * k + 1) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfar (d := 1) (by norm_num) (by norm_num) hk]
  rw [n77_ac1_B, finsum_congr hterm, finsum_sub_distrib hU hV, n77_ac1_A,
    finsum_sub_distrib hU' hW, mul_sub, mul_finsum' _ _ hU', mul_finsum' _ _ hW]
  congr 1
  · refine finsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← n77_ac1_pz_nat q N, n77_ac1_pz_add q (by positivity) (n77_ac1_nnA k)]
    congr 2; ring
  · rw [← finsum_comp_equiv n77_ac1_refl]
    refine finsum_congr fun k ↦ ?_
    simp only [n77_ac1_refl, Equiv.coe_fn_mk, hG]
    rw [n77_ac1_gz_symm q (2 * N) (N + 3 * (-k - 1) + 2), ← mul_assoc, ← n77_ac1_pz_nat q N,
      n77_ac1_pz_add q (by positivity) (n77_ac1_nnB k)]
    congr 2
    · ring
    · push_cast; ring

/-- Step 2 of the proof: `A(N + 1) = q^{N+1} B(N)`. -/
theorem n77_ac1_A_succ (N : ℕ) : n77_ac1_A q (N + 1) = q ^ (N + 1) * n77_ac1_B q N := by
  set G : ℤ → R := fun m ↦ gz q (2 * N + 1) m with hG
  set H : ℤ → R := fun m ↦ gz q (2 * (N + 1)) m with hH
  have hfarG : ∀ {k d : ℤ}, -1 ≤ d → d ≤ 2 → ((N : ℤ) + 1) < |k| → G (N + 3 * k + d) = 0 :=
    fun h1 h2 hk ↦ n77_ac1_gz_far q (by omega) h1 h2 hk
  have hfarH : ∀ {k d : ℤ}, -1 ≤ d → d ≤ 2 → ((N : ℤ) + 1) < |k| → H (N + 3 * k + d) = 0 :=
    fun h1 h2 hk ↦ n77_ac1_gz_far q (by omega) h1 h2 hk
  -- rewrite `A(N+1)` with the symmetry in the second sum
  have hA : n77_ac1_A q (N + 1) =
      ∑ᶠ k : ℤ, n77_ac1_pz q (3 * k ^ 2 - k) * (H (N + 3 * k + 1) - H (N + 3 * k)) := by
    have hX : Function.HasFiniteSupport fun k : ℤ ↦ n77_ac1_pz q (3 * k ^ 2 - k) *
        gz q (2 * (N + 1)) ((N + 1 : ℕ) + 3 * k) :=
      n77_ac1_fin _ (N + 1) fun k hk ↦ by
        have h := hfarH (d := 1) (by norm_num) (by norm_num) hk
        simp only [hH] at h
        rw [show ((N + 1 : ℕ) : ℤ) + 3 * k = N + 3 * k + 1 by push_cast; ring, h, mul_zero]
    have hY : Function.HasFiniteSupport fun k : ℤ ↦ n77_ac1_pz q (3 * k ^ 2 + k) *
        gz q (2 * (N + 1)) ((N + 1 : ℕ) + 3 * k + 1) :=
      n77_ac1_fin _ (N + 1) fun k hk ↦ by
        have h := hfarH (d := 2) (by norm_num) le_rfl hk
        simp only [hH] at h
        rw [show ((N + 1 : ℕ) : ℤ) + 3 * k + 1 = N + 3 * k + 2 by push_cast; ring, h, mul_zero]
    have hX' : Function.HasFiniteSupport fun k : ℤ ↦
        n77_ac1_pz q (3 * k ^ 2 - k) * H (N + 3 * k + 1) :=
      n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfarH (d := 1) (by norm_num) (by norm_num) hk]
    have hY' : Function.HasFiniteSupport fun k : ℤ ↦ n77_ac1_pz q (3 * k ^ 2 - k) * H (N + 3 * k) :=
      n77_ac1_fin _ (N + 1) fun k hk ↦ by
        simpa using congrArg (n77_ac1_pz q (3 * k ^ 2 - k) * ·)
          (hfarH (d := 0) (by norm_num) (by norm_num) hk)
    rw [n77_ac1_A, finsum_sub_distrib hX hY]
    simp_rw [mul_sub]
    rw [finsum_sub_distrib hX' hY']
    congr 1
    · refine finsum_congr fun k ↦ ?_
      simp only [hH]; congr 2; push_cast; ring
    · rw [← finsum_comp_equiv n77_ac1_negE]
      refine finsum_congr fun k ↦ ?_
      simp only [n77_ac1_negE, Equiv.neg_apply, hH]
      rw [n77_ac1_gz_symm q (2 * (N + 1))]
      congr 2
      · ring
      · push_cast; ring
  have hterm : ∀ k : ℤ, n77_ac1_pz q (3 * k ^ 2 - k) * (H (N + 3 * k + 1) - H (N + 3 * k)) =
      n77_ac1_pz q (3 * k ^ 2 + 2 * k + N + 1) * G (N + 3 * k + 1) -
        n77_ac1_pz q (3 * k ^ 2 - 4 * k + N + 2) * G (N + 3 * k - 1) := by
    intro k
    have h1 := gz_pascal1 q (2 * N + 1) (N + 3 * k + 1)
    have h2 := gz_pascal2 q (2 * N + 1) (N + 3 * k)
    simp only [add_sub_cancel_right] at h1 h2
    simp only [hH, hG, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    rw [h1, h2]
    have ha : 0 ≤ 3 * k ^ 2 - k := by have := n77_ac1_nn k (-1) (by norm_num); linarith
    have e1 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k + 1)
      (b := N + 3 * k + 1) (c := 3 * k ^ 2 + 2 * k + N + 1) ha
      (fun h _ ↦ ⟨h, by ring⟩)
    have e2 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k - 1)
      (b := ((2 * N + 1 : ℕ) : ℤ) + 1 - (N + 3 * k)) (c := 3 * k ^ 2 - 4 * k + N + 2) ha
      (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
    simp only [n77_ac1_pz] at e1 e2 ⊢
    linear_combination e1 - e2
  have hU : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 + 2 * k + N + 1) * G (N + 3 * k + 1) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfarG (d := 1) (by norm_num) (by norm_num) hk]
  have hV : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 - 4 * k + N + 2) * G (N + 3 * k - 1) :=
    n77_ac1_fin _ (N + 2) fun k hk ↦ by
      have : G (N + 3 * k + -1) = 0 := by
        rcases lt_abs.mp hk with h | h
        · exact gz_gt q (by omega)
        · exact gz_neg q (by omega)
      simp [← sub_eq_add_neg] at this; simp [this]
  have hU' : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 + 2 * k) * G (N + 3 * k + 1) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfarG (d := 1) (by norm_num) (by norm_num) hk]
  have hW : Function.HasFiniteSupport fun k : ℤ ↦
      n77_ac1_pz q (3 * k ^ 2 + 2 * k) * G (N + 3 * k + 2) :=
    n77_ac1_fin _ (N + 1) fun k hk ↦ by simp [hfarG (d := 2) (by norm_num) le_rfl hk]
  rw [hA, finsum_congr hterm, finsum_sub_distrib hU hV, n77_ac1_B]
  simp_rw [mul_sub]
  rw [finsum_sub_distrib hU' hW, mul_sub, mul_finsum' _ _ hU', mul_finsum' _ _ hW]
  have hpos := n77_ac1_nn
  congr 1
  · refine finsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← n77_ac1_pz_nat q (N + 1), n77_ac1_pz_add q (by positivity) (n77_ac1_nnC k)]
    simp only [hG]; congr 2; push_cast; ring
  · rw [← finsum_comp_equiv n77_ac1_shiftE]
    refine finsum_congr fun k ↦ ?_
    simp only [n77_ac1_shiftE, Equiv.coe_addRight, hG]
    rw [← mul_assoc, ← n77_ac1_pz_nat q (N + 1), n77_ac1_pz_add q (by positivity) (n77_ac1_nnC k)]
    congr 2
    · push_cast; ring
    · ring

/-- **v286 Lemma P404 (1)**, both identities: `A(N) = q^{N²}`, `B(N) = q^{N²+N}`, over every
commutative ring (`gz` is the Gaussian binomial, `0` outside `0 ≤ r ≤ M`).
[formalises: v286 Lemma P404 (1)] -/
theorem n77_ac1_A_B_eq (N : ℕ) :
    n77_ac1_A q N = q ^ (N ^ 2) ∧ n77_ac1_B q N = q ^ (N ^ 2 + N) := by
  induction N with
  | zero =>
    have hA : n77_ac1_A q 0 = 1 := by
      rw [n77_ac1_A, finsum_eq_single _ 0]
      · simp [n77_ac1_pz, gz_zero_right, gz_gt q (show ((0 : ℕ) : ℤ) < 1 by norm_num)]
      · intro k hk
        have h1 : gz q (2 * 0) ((0 : ℕ) + 3 * k) = 0 := by
          rcases lt_or_gt_of_ne hk with h | h
          · exact gz_neg q (by omega)
          · exact gz_gt q (by omega)
        have h2 : gz q (2 * 0) ((0 : ℕ) + 3 * k + 1) = 0 := by
          rcases lt_or_ge k 0 with h | h
          · exact gz_neg q (by omega)
          · exact gz_gt q (by omega)
        simp only [Nat.cast_zero, zero_add, mul_zero] at h1 h2
        simp [h1, h2]
    refine ⟨by simpa using hA, ?_⟩
    rw [n77_ac1_B_eq_A, hA]; simp
  | succ N ih =>
    have hA : n77_ac1_A q (N + 1) = q ^ ((N + 1) ^ 2) := by
      rw [n77_ac1_A_succ, ih.2, ← pow_add]; congr 1; ring
    refine ⟨hA, ?_⟩
    rw [n77_ac1_B_eq_A, hA, ← pow_add]; congr 1; ring

/-- The `A`-identity of **v286 Lemma P404 (1)**: `A(N) = q^{N²}`. -/
theorem n77_ac1_A_eq (N : ℕ) : n77_ac1_A q N = q ^ (N ^ 2) := (n77_ac1_A_B_eq q N).1

/-- The `B`-identity of **v286 Lemma P404 (1)**: `B(N) = q^{N²+N}`. -/
theorem n77_ac1_B_eq (N : ℕ) : n77_ac1_B q N = q ^ (N ^ 2 + N) := (n77_ac1_A_B_eq q N).2

lemma n77_ac1_pz_eq {e : ℤ} {n : ℕ} (h : e = n) : n77_ac1_pz q e = q ^ n := by
  simp [n77_ac1_pz, h]

/-- Splitting a finitely supported sum over `ℤ` by residues mod `3`. -/
lemma n77_ac1_finsum_three {M : Type*} [AddCommMonoid M] (f : ℤ → M)
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ t, f t = ∑ᶠ k, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  rw [← finsum_comp_equiv (Int.divModEquiv 3).symm, finsum_curry]
  · refine finsum_congr fun k ↦ ?_
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    simp [Int.divModEquiv, mul_comm]
  · have hfin : ((Int.divModEquiv 3).symm ⁻¹' Function.support f).Finite :=
      hf.preimage (Equiv.injective _).injOn
    exact hfin.subset fun p hp ↦ hp

/-- Folding a sum over `|t| ≤ L` onto `0 ≤ r ≤ L`. -/
lemma n77_ac1_sum_Icc_fold {M : Type*} [AddCommMonoid M] (f : ℤ → M) (L : ℕ) :
    ∑ t ∈ Icc (-(L : ℤ)) L, f t = f 0 + ∑ r ∈ range L, (f (r + 1) + f (-(r + 1))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hI : Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert ((L : ℤ) + 1) (insert (-((L : ℤ) + 1)) (Icc (-(L : ℤ)) L)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_range_succ]
    abel

/-- Folding a sum over `−L ≤ t ≤ L − 1` onto the pairs `{r, −r − 1}`. -/
lemma n77_ac1_sum_Icc_fold1 {M : Type*} [AddCommMonoid M] (f : ℤ → M) (L : ℕ) :
    ∑ t ∈ Icc (-(L : ℤ)) (L - 1), f t = ∑ r ∈ range L, (f r + f (-r - 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hI : Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) - 1 : ℤ) =
        insert (L : ℤ) (insert (-(L : ℤ) - 1) (Icc (-(L : ℤ)) (L - 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_range_succ]
    abel

end ring

section field

variable {F : Type*} [Field F] (q : F)

/-- The two-sided `α̃` of the pair for `χ₀`: `α̃(3k) = q^{3k²−k}`, `α̃(3k+1) = −q^{3k²+k}`,
`α̃(3k+2) = 0`. -/
def n77_ac1_at (t : ℤ) : F :=
  if t % 3 = 0 then n77_ac1_pz q (3 * (t / 3) ^ 2 - t / 3)
  else if t % 3 = 1 then -n77_ac1_pz q (3 * (t / 3) ^ 2 + t / 3) else 0

/-- The `α` of the Bailey pair relative to `1` for `χ₀`: `α_0 = 1`, `α_r = α̃(r) + α̃(−r)`. -/
def n77_ac1_al0 (r : ℕ) : F :=
  if r = 0 then n77_ac1_at q 0 else n77_ac1_at q r + n77_ac1_at q (-(r : ℤ))

/-- The two-sided `ψ̃` of the pair for `χ₁`: `ψ̃(3k) = q^{3k²+2k}`, `ψ̃(3k+1) = −q^{3k²+2k}`,
`ψ̃(3k+2) = 0`. -/
def n77_ac1_ps (s : ℤ) : F :=
  if s % 3 = 0 then n77_ac1_pz q (3 * (s / 3) ^ 2 + 2 * (s / 3))
  else if s % 3 = 1 then -n77_ac1_pz q (3 * (s / 3) ^ 2 + 2 * (s / 3)) else 0

/-- The `α` of the Bailey pair relative to `q` for `χ₁`: `α_r = ψ̃(r) + ψ̃(−r−1)`. -/
def n77_ac1_al1 (r : ℕ) : F := n77_ac1_ps q r + n77_ac1_ps q (-(r : ℤ) - 1)

lemma n77_ac1_at_three (k : ℤ) :
    n77_ac1_at q (3 * k) = n77_ac1_pz q (3 * k ^ 2 - k) ∧
      n77_ac1_at q (3 * k + 1) = -n77_ac1_pz q (3 * k ^ 2 + k) ∧ n77_ac1_at q (3 * k + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n77_ac1_at] <;>
    simp [show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega,
      show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
      show (3 * k + 2) % 3 = 2 by omega]

lemma n77_ac1_ps_three (k : ℤ) :
    n77_ac1_ps q (3 * k) = n77_ac1_pz q (3 * k ^ 2 + 2 * k) ∧
      n77_ac1_ps q (3 * k + 1) = -n77_ac1_pz q (3 * k ^ 2 + 2 * k) ∧
        n77_ac1_ps q (3 * k + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n77_ac1_ps] <;>
    simp [show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega,
      show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
      show (3 * k + 2) % 3 = 2 by omega]

/-- `A(N) = Σ_{t∈ℤ} α̃(t)[2N; N+t]`. -/
lemma n77_ac1_A_at (N : ℕ) :
    n77_ac1_A q N = ∑ᶠ t : ℤ, n77_ac1_at q t * gz q (2 * N) (N + t) := by
  rw [n77_ac1_finsum_three]
  · refine finsum_congr fun k ↦ ?_
    obtain ⟨h0, h1, h2⟩ := n77_ac1_at_three q k
    rw [h0, h1, h2]; ring_nf
  · refine n77_ac1_fin _ N fun t ht ↦ ?_
    rcases lt_abs.mp ht with h | h
    · rw [gz_gt q (by omega), mul_zero]
    · rw [gz_neg q (by omega), mul_zero]

/-- `B(N) = Σ_{s∈ℤ} ψ̃(s)[2N+1; N+1+s]`. -/
lemma n77_ac1_B_ps (N : ℕ) :
    n77_ac1_B q N = ∑ᶠ s : ℤ, n77_ac1_ps q s * gz q (2 * N + 1) (N + 1 + s) := by
  rw [n77_ac1_finsum_three]
  · refine finsum_congr fun k ↦ ?_
    obtain ⟨h0, h1, h2⟩ := n77_ac1_ps_three q k
    rw [h0, h1, h2]; ring_nf
  · refine n77_ac1_fin _ (N + 1) fun t ht ↦ ?_
    rcases lt_abs.mp ht with h | h
    · rw [gz_gt q (by omega), mul_zero]
    · rw [gz_neg q (by omega), mul_zero]

/-- `A(N) = Σ_{r≤N} α_r[2N; N+r]`. -/
lemma n77_ac1_A_al0 (N : ℕ) :
    n77_ac1_A q N = ∑ r ∈ range (N + 1), n77_ac1_al0 q r * gz q (2 * N) (N + r) := by
  rw [n77_ac1_A_at, finsum_eq_sum_of_support_subset (s := Icc (-(N : ℤ)) N)]
  · rw [n77_ac1_sum_Icc_fold, sum_range_succ']
    simp only [n77_ac1_al0, ↓reduceIte, Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [add_mul, n77_ac1_gz_symm q (2 * N) (N + -((r : ℤ) + 1))]
    push_cast; ring_nf
  · intro t ht
    simp only [Function.mem_support, coe_Icc, Set.mem_Icc] at ht ⊢
    by_contra hc
    rcases not_and_or.mp hc with h | h
    · exact ht (by rw [gz_neg q (by omega), mul_zero])
    · exact ht (by rw [gz_gt q (by omega), mul_zero])

/-- `B(N) = Σ_{r≤N} α_r[2N+1; N+1+r]`. -/
lemma n77_ac1_B_al1 (N : ℕ) :
    n77_ac1_B q N = ∑ r ∈ range (N + 1), n77_ac1_al1 q r * gz q (2 * N + 1) (N + 1 + r) := by
  rw [n77_ac1_B_ps,
    finsum_eq_sum_of_support_subset (s := Icc (-((N + 1 : ℕ) : ℤ)) (((N + 1 : ℕ) : ℤ) - 1))]
  · rw [n77_ac1_sum_Icc_fold1]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [n77_ac1_al1, add_mul, n77_ac1_gz_symm q (2 * N + 1) (N + 1 + (-(r : ℤ) - 1))]
    push_cast; ring_nf
  · intro t ht
    simp only [Function.mem_support, coe_Icc, Set.mem_Icc] at ht ⊢
    by_contra hc
    rcases not_and_or.mp hc with h | h
    · exact ht (by rw [gz_neg q (by push_cast at h; omega), mul_zero])
    · exact ht (by rw [gz_gt q (by push_cast at h ⊢; omega), mul_zero])

variable {q}

/-- The Bailey pair relative to `a = 1` of the proof of v286 Theorem 330 (a, `χ₀`):
`β_N = q^{N²}/(q; q)_{2N}`. -/
theorem n77_ac1_bp0 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair 1 q (n77_ac1_al0 q) fun N ↦ q ^ (N ^ 2) / (q; q)_(2 * N) := by
  intro N
  dsimp only
  rw [← n77_ac1_A_eq q N, n77_ac1_A_al0, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [one_mul, binv_eq (hq _), binv_eq (hq _)]
  have := gz_natCast q (N := 2 * N) (m := N + r) (by omega) hq
  push_cast at this
  rw [this, show 2 * N - (N + r) = N - r by omega]
  have := hq (2 * N); have := hq (N + r); have := hq (N - r)
  field_simp

/-- The Bailey pair relative to `a = q` of the proof of v286 Theorem 330 (a, `χ₁`):
`β_N = (1 − q)q^{N²+N}/(q; q)_{2N+1}`. -/
theorem n77_ac1_bp1 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair q q (n77_ac1_al1 q)
      fun N ↦ (1 - q) * q ^ (N ^ 2 + N) / (q; q)_(2 * N + 1) := by
  intro N
  dsimp only
  rw [← n77_ac1_B_eq q N, n77_ac1_B_al1, mul_sum, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hqq : (q * q; q)_(N + r) ≠ 0 := qq_ne q hq _
  rw [binv_eq (hq _), binv_eq hqq]
  have := gz_natCast q (N := 2 * N + 1) (m := N + 1 + r) (by omega) hq
  push_cast at this
  rw [this, show 2 * N + 1 - (N + 1 + r) = N - r by omega,
    show N + 1 + r = N + r + 1 by ring, qpoch_succ_eq q (N + r)]
  have h1 : (1 - q) ≠ 0 := one_sub_ne q hq
  have := hq (2 * N + 1); have := hq (N - r)
  field_simp

end field

end MockTheta.N77
