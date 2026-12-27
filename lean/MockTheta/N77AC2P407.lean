module

public import MockTheta.N77AC1P404
import Mathlib.Tactic

/-!
# v287 Lemma P407: the seventh-order finite q-binomial identities, and their Bailey pairs

Over any commutative ring, with the Gaussian binomial `[M; m]_q` extended by `0` outside
`0 ≤ m ≤ M` (`gz`) and `q^e = q^{e.toNat}` (`n77_ac1_pz`; every exponent used is `≥ 0`):

  `D(N)  = Σ_k (q^{6k²+k}[2N; N+3k] − q^{6k²+5k+1}[2N; N+3k+1]) = 1`,
  `C₀(N) = Σ_k (q^{6k²−2k}[2N; N+3k] − q^{6k²+2k}[2N; N+3k+1]) = q^N`,
  `C₁(N) = Σ_k (q^{6k²+k}[2N+1; N+3k+1] − q^{6k²+5k+1}[2N+1; N+3k+2]) = 1`,
  `C₂(N) = Σ_k q^{6k²+4k}([2N+1; N+3k+1] − [2N+1; N+3k+2]) = q^N`.

The text derives `D = 1`, `C₁ = 1` from v286 Lemma P404 (1) by `q ↦ q⁻¹`; over a ring we use
the two q-Pascal steps that the reversal turns the proof of P404 (1) into: with the
intermediate sums `C₁'`, `E`, `X` (the text's displayed forms), `D(N+1) = X(N) = C₁'(N) = E(N) =
D(N)`, `C₁ = C₁'`, `C₂(N) = q^N E(N)` and `C₀(N+1) = q^{N+1}X(N)` (the text's steps 3, 4).
Over a field with `(q; q)_k ≠ 0` the identities give the three Bailey pairs of the proof of
v287 Theorem 334 (`n77_ac2_bpC0`, `n77_ac2_bpC1`, `n77_ac2_bpC2`), with two-sided `α̃`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Identities.PentagonalQBinomial

section ring

variable {R : Type*} [CommRing R] (q : R)

lemma n77_ac2_nn6 (k c : ℤ) (hc : |c| ≤ 6) : 0 ≤ 6 * k ^ 2 + c * k := by
  have := abs_le.mp hc
  rcases lt_trichotomy k 0 with h | rfl | h
  · have h1 : 6 * k + c ≤ 0 := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le h1]
  · simp
  · have h1 : 0 ≤ 6 * k + c := by omega
    nlinarith [mul_nonneg h.le h1]

lemma n77_ac2_nnK (k : ℤ) : 0 ≤ 6 * k ^ 2 + k := by
  have := n77_ac2_nn6 k 1 (by norm_num); linarith

lemma n77_ac2_nnP (k : ℤ) : 0 ≤ 6 * k ^ 2 + 5 * k + 1 := by
  rcases le_or_gt 0 k with h | h
  · positivity
  · nlinarith

lemma n77_ac2_nnQ (k : ℤ) : 0 ≤ 6 * k ^ 2 + 7 * k + 2 := by
  rcases le_or_gt 0 k with h | h
  · positivity
  · nlinarith

lemma n77_ac2_nnM (k : ℤ) : 0 ≤ 6 * k ^ 2 - 5 * k + 1 := by
  rcases le_or_gt 1 k with h | h
  · nlinarith
  · nlinarith

/-- Finite support of `k ↦ c(k)·[M; N + 3k + d]` for `M ≤ 2N + 2`, `−1 ≤ d ≤ 2`. -/
lemma n77_ac2_fs {M N : ℕ} (hM : M ≤ 2 * N + 2) (c : ℤ → R) (m : ℤ → ℤ) (d : ℤ)
    (hd1 : -1 ≤ d) (hd2 : d ≤ 2) (hm : ∀ k, m k = N + 3 * k + d) :
    Function.HasFiniteSupport fun k ↦ c k * gz q M (m k) :=
  n77_ac1_fin _ (N + 1) fun k hk ↦ by rw [hm, n77_ac1_gz_far q hM hd1 hd2 hk, mul_zero]

/-- Reindexing the subtracted half of a finitely supported difference. -/
lemma n77_ac2_sub_refl (U V W : ℤ → R) (e : ℤ ≃ ℤ) (hU : Function.HasFiniteSupport U)
    (hV : Function.HasFiniteSupport V) (h : ∀ k, V (e k) = W k) :
    ∑ᶠ k, (U k - V k) = ∑ᶠ k, (U k - W k) := by
  have hW : Function.HasFiniteSupport W := by
    have hWe : W = V ∘ e := funext fun k ↦ (h k).symm
    rw [hWe]
    exact (hV.preimage e.injective.injOn).subset fun k hk ↦ hk
  rw [finsum_sub_distrib hU hV, finsum_sub_distrib hU hW]
  congr 1
  rw [← finsum_comp_equiv e]
  exact finsum_congr h

lemma n77_ac2_fs_sub {U V : ℤ → R} (hU : Function.HasFiniteSupport U)
    (hV : Function.HasFiniteSupport V) : Function.HasFiniteSupport fun k ↦ U k - V k :=
  (hU.union hV).subset (Function.support_sub U V)

/-- `D(N) = Σ_k (q^{6k²+k}[2N; N+3k] − q^{6k²+5k+1}[2N; N+3k+1])`. -/
def n77_ac2_D (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * N) (N + 3 * k) -
    n77_ac1_pz q (6 * k ^ 2 + 5 * k + 1) * gz q (2 * N) (N + 3 * k + 1))

/-- `E(N) = Σ_k (q^{6k²+k}[2N; N+3k] − q^{6k²+7k+2}[2N; N+3k+2])`. -/
def n77_ac2_E7 (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * N) (N + 3 * k) -
    n77_ac1_pz q (6 * k ^ 2 + 7 * k + 2) * gz q (2 * N) (N + 3 * k + 2))

/-- `C₀(N) = Σ_k (q^{6k²−2k}[2N; N+3k] − q^{6k²+2k}[2N; N+3k+1])`. -/
def n77_ac2_C0 (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 - 2 * k) * gz q (2 * N) (N + 3 * k) -
    n77_ac1_pz q (6 * k ^ 2 + 2 * k) * gz q (2 * N) (N + 3 * k + 1))

/-- `C₁(N) = Σ_k (q^{6k²+k}[2N+1; N+3k+1] − q^{6k²+5k+1}[2N+1; N+3k+2])`. -/
def n77_ac2_C1 (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * N + 1) (N + 3 * k + 1) -
    n77_ac1_pz q (6 * k ^ 2 + 5 * k + 1) * gz q (2 * N + 1) (N + 3 * k + 2))

/-- `C₁'(N) = Σ_k (q^{6k²+k}[2N+1; N+3k+1] − q^{6k²+7k+2}[2N+1; N+3k+2])`. -/
def n77_ac2_C1r (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * N + 1) (N + 3 * k + 1) -
    n77_ac1_pz q (6 * k ^ 2 + 7 * k + 2) * gz q (2 * N + 1) (N + 3 * k + 2))

/-- `X(N) = Σ_k (q^{6k²+k}[2N+1; N+3k+1] − q^{6k²−5k+1}[2N+1; N+3k−1])`. -/
def n77_ac2_X7 (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * N + 1) (N + 3 * k + 1) -
    n77_ac1_pz q (6 * k ^ 2 - 5 * k + 1) * gz q (2 * N + 1) (N + 3 * k - 1))

/-- `C₂(N) = Σ_k q^{6k²+4k}([2N+1; N+3k+1] − [2N+1; N+3k+2])` (distributed). -/
def n77_ac2_C2 (N : ℕ) : R :=
  ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + 4 * k) * gz q (2 * N + 1) (N + 3 * k + 1) -
    n77_ac1_pz q (6 * k ^ 2 + 4 * k) * gz q (2 * N + 1) (N + 3 * k + 2))

/-- `X(N) = C₁'(N)` (shift `k ↦ k + 1` in the second half). -/
lemma n77_ac2_X7_eq (N : ℕ) : n77_ac2_X7 q N = n77_ac2_C1r q N := by
  unfold n77_ac2_X7 n77_ac2_C1r
  refine n77_ac2_sub_refl _ _ _ n77_ac1_shiftE
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 1) 1 (by norm_num) (by norm_num)
      fun _ ↦ rfl)
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k - 1) (-1) le_rfl (by norm_num)
      fun _ ↦ by ring) fun k ↦ ?_
  simp only [n77_ac1_shiftE, Equiv.coe_addRight]
  congr 2 <;> ring

/-- `C₁'(N) = E(N)` (q-Pascal, termwise). -/
lemma n77_ac2_C1r_eq (N : ℕ) : n77_ac2_C1r q N = n77_ac2_E7 q N := by
  unfold n77_ac2_C1r n77_ac2_E7
  refine finsum_congr fun k ↦ ?_
  have h1 := gz_pascal1 q (2 * N) (N + 3 * k + 1)
  have h2 := gz_pascal2 q (2 * N) (N + 3 * k + 2)
  simp only [add_sub_cancel_right, show (N : ℤ) + 3 * k + 2 - 1 = N + 3 * k + 1 by ring]
    at h1 h2
  rw [h1, h2]
  have e1 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k + 1)
    (b := N + 3 * k + 1) (c := 6 * k ^ 2 + 4 * k + N + 1) (n77_ac2_nnK k)
    (fun h _ ↦ ⟨by omega, by ring⟩)
  have e2 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k + 1)
    (b := ((2 * N : ℕ) : ℤ) + 1 - (N + 3 * k + 2)) (c := 6 * k ^ 2 + 4 * k + N + 1)
    (n77_ac2_nnQ k) (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
  simp only [n77_ac1_pz] at e1 e2 ⊢
  linear_combination e1 - e2

/-- `E(N) = D(N)` (reflection `k ↦ −k − 1` in the second half). -/
lemma n77_ac2_E7_eq (N : ℕ) : n77_ac2_E7 q N = n77_ac2_D q N := by
  unfold n77_ac2_E7 n77_ac2_D
  refine n77_ac2_sub_refl _ _ _ n77_ac1_refl
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k) 0 (by norm_num) (by norm_num)
      fun _ ↦ by ring)
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 2) 2 (by norm_num) le_rfl
      fun _ ↦ rfl) fun k ↦ ?_
  simp only [n77_ac1_refl, Equiv.coe_fn_mk]
  rw [n77_ac1_gz_symm q (2 * N) (N + 3 * (-k - 1) + 2)]
  congr 2
  · ring
  · push_cast; ring

/-- `D(N + 1) = X(N)` (reflection `k ↦ −k`, then q-Pascal). -/
lemma n77_ac2_D_succ (N : ℕ) : n77_ac2_D q (N + 1) = n77_ac2_X7 q N := by
  set H : ℤ → R := fun m ↦ gz q (2 * N + 1 + 1) m with hH
  have hD : n77_ac2_D q (N + 1) = ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 + k) * H (N + 3 * k + 1) -
      n77_ac1_pz q (6 * k ^ 2 - 5 * k + 1) * H (N + 3 * k)) := by
    unfold n77_ac2_D
    have e : ∀ k : ℤ, n77_ac1_pz q (6 * k ^ 2 + k) * gz q (2 * (N + 1)) ((N + 1 : ℕ) + 3 * k) =
        n77_ac1_pz q (6 * k ^ 2 + k) * H (N + 3 * k + 1) := fun k ↦ by
      simp only [hH, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]; congr 2; push_cast; ring
    simp only [e]
    refine n77_ac2_sub_refl _ _ _ n77_ac1_negE
      (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 1) 1 (by norm_num)
        (by norm_num)
        fun _ ↦ rfl)
      (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ ((N + 1 : ℕ) : ℤ) + 3 * k + 1) 2
        (by norm_num) le_rfl
        fun _ ↦ by push_cast; ring) fun k ↦ ?_
    simp only [n77_ac1_negE, Equiv.neg_apply, hH, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    rw [n77_ac1_gz_symm q (2 * N + 1 + 1)]
    congr 2
    · ring
    · push_cast; ring
  rw [hD]
  unfold n77_ac2_X7
  refine finsum_congr fun k ↦ ?_
  have h1 := gz_pascal2 q (2 * N + 1) (N + 3 * k + 1)
  have h2 := gz_pascal1 q (2 * N + 1) (N + 3 * k)
  simp only [add_sub_cancel_right] at h1 h2
  simp only [hH]
  rw [h1, h2]
  have e1 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k)
    (b := ((2 * N + 1 : ℕ) : ℤ) + 1 - (N + 3 * k + 1)) (c := 6 * k ^ 2 - 2 * k + N + 1)
    (n77_ac2_nnK k) (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
  have e2 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k)
    (b := N + 3 * k) (c := 6 * k ^ 2 - 2 * k + N + 1) (n77_ac2_nnM k)
    (fun h _ ↦ ⟨h, by ring⟩)
  simp only [n77_ac1_pz] at e1 e2 ⊢
  linear_combination e1 - e2

/-- `C₁(N) = C₁'(N)` (reflection `k ↦ −k − 1` in the second half). -/
lemma n77_ac2_C1_eq (N : ℕ) : n77_ac2_C1 q N = n77_ac2_C1r q N := by
  unfold n77_ac2_C1 n77_ac2_C1r
  refine (n77_ac2_sub_refl _ _ _ n77_ac1_refl
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 1) 1 (by norm_num) (by norm_num)
      fun _ ↦ rfl)
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 2) 2 (by norm_num) le_rfl
      fun _ ↦ rfl) fun k ↦ ?_).symm
  simp only [n77_ac1_refl, Equiv.coe_fn_mk]
  rw [n77_ac1_gz_symm q (2 * N + 1) (N + 3 * (-k - 1) + 2)]
  congr 2
  · ring
  · push_cast; ring

/-- `C₂(N) = q^N E(N)` (q-Pascal, termwise). -/
lemma n77_ac2_C2_eq (N : ℕ) : n77_ac2_C2 q N = q ^ N * n77_ac2_E7 q N := by
  unfold n77_ac2_C2 n77_ac2_E7
  rw [mul_finsum' _ _ (n77_ac2_fs_sub
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k) 0 (by norm_num) (by norm_num)
      fun _ ↦ by ring)
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 2) 2 (by norm_num) le_rfl
      fun _ ↦ rfl))]
  refine finsum_congr fun k ↦ ?_
  have h1 := gz_pascal2 q (2 * N) (N + 3 * k + 1)
  have h2 := gz_pascal1 q (2 * N) (N + 3 * k + 2)
  simp only [add_sub_cancel_right, show (N : ℤ) + 3 * k + 2 - 1 = N + 3 * k + 1 by ring]
    at h1 h2
  rw [h1, h2]
  have ha := n77_ac2_nn6 k 4 (by norm_num)
  have e1 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k)
    (b := ((2 * N : ℕ) : ℤ) + 1 - (N + 3 * k + 1)) (c := 6 * k ^ 2 + k + N) ha
    (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
  have e2 := n77_ac1_pz_mul_gz q (M := 2 * N) (m := N + 3 * k + 2)
    (b := N + 3 * k + 2) (c := 6 * k ^ 2 + 7 * k + 2 + N) ha (fun h _ ↦ ⟨h, by ring⟩)
  have e3 : q ^ N * n77_ac1_pz q (6 * k ^ 2 + k) = n77_ac1_pz q (6 * k ^ 2 + k + N) := by
    rw [← n77_ac1_pz_nat q N, mul_comm, n77_ac1_pz_add q (n77_ac2_nnK k)
      (by positivity)]
  have e4 : q ^ N * n77_ac1_pz q (6 * k ^ 2 + 7 * k + 2) =
      n77_ac1_pz q (6 * k ^ 2 + 7 * k + 2 + N) := by
    rw [← n77_ac1_pz_nat q N, mul_comm, n77_ac1_pz_add q (n77_ac2_nnQ k) (by positivity)]
  simp only [n77_ac1_pz] at e1 e2 e3 e4 ⊢
  linear_combination e1 - e2 - gz q (2 * N) (N + 3 * k) * e3 +
    gz q (2 * N) (N + 3 * k + 2) * e4

/-- `C₀(N + 1) = q^{N+1} X(N)` (reflection `k ↦ −k`, then q-Pascal). -/
lemma n77_ac2_C0_succ (N : ℕ) : n77_ac2_C0 q (N + 1) = q ^ (N + 1) * n77_ac2_X7 q N := by
  set H : ℤ → R := fun m ↦ gz q (2 * N + 1 + 1) m with hH
  have hC : n77_ac2_C0 q (N + 1) = ∑ᶠ k : ℤ, (n77_ac1_pz q (6 * k ^ 2 - 2 * k) *
      H (N + 3 * k + 1) - n77_ac1_pz q (6 * k ^ 2 - 2 * k) * H (N + 3 * k)) := by
    unfold n77_ac2_C0
    have e : ∀ k : ℤ, n77_ac1_pz q (6 * k ^ 2 - 2 * k) *
        gz q (2 * (N + 1)) ((N + 1 : ℕ) + 3 * k) =
        n77_ac1_pz q (6 * k ^ 2 - 2 * k) * H (N + 3 * k + 1) := fun k ↦ by
      simp only [hH, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]; congr 2; push_cast; ring
    simp only [e]
    refine n77_ac2_sub_refl _ _ _ n77_ac1_negE
      (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 1) 1 (by norm_num)
        (by norm_num)
        fun _ ↦ rfl)
      (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ ((N + 1 : ℕ) : ℤ) + 3 * k + 1) 2
        (by norm_num) le_rfl
        fun _ ↦ by push_cast; ring) fun k ↦ ?_
    simp only [n77_ac1_negE, Equiv.neg_apply, hH, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    rw [n77_ac1_gz_symm q (2 * N + 1 + 1)]
    congr 2
    · ring
    · push_cast; ring
  rw [hC]
  unfold n77_ac2_X7
  rw [mul_finsum' _ _ (n77_ac2_fs_sub
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k + 1) 1 (by norm_num) (by norm_num)
      fun _ ↦ rfl)
    (n77_ac2_fs q (N := N) (by omega) _ (fun k ↦ (N : ℤ) + 3 * k - 1) (-1) le_rfl (by norm_num)
      fun _ ↦ by ring))]
  refine finsum_congr fun k ↦ ?_
  have h1 := gz_pascal1 q (2 * N + 1) (N + 3 * k + 1)
  have h2 := gz_pascal2 q (2 * N + 1) (N + 3 * k)
  simp only [add_sub_cancel_right] at h1 h2
  simp only [hH]
  rw [h1, h2]
  have ha := n77_ac2_nn6 k (-2) (by norm_num)
  have e1 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k + 1)
    (a := 6 * k ^ 2 - 2 * k) (b := N + 3 * k + 1) (c := 6 * k ^ 2 + k + (N + 1)) (by linarith)
    (fun h _ ↦ ⟨h, by ring⟩)
  have e2 := n77_ac1_pz_mul_gz q (M := 2 * N + 1) (m := N + 3 * k - 1)
    (a := 6 * k ^ 2 - 2 * k) (b := ((2 * N + 1 : ℕ) : ℤ) + 1 - (N + 3 * k))
    (c := 6 * k ^ 2 - 5 * k + 1 + (N + 1)) (by linarith)
    (fun _ h ↦ ⟨by push_cast at h ⊢; omega, by push_cast; ring⟩)
  have e3 : q ^ (N + 1) * n77_ac1_pz q (6 * k ^ 2 + k) =
      n77_ac1_pz q (6 * k ^ 2 + k + (N + 1)) := by
    rw [← n77_ac1_pz_nat q (N + 1), mul_comm, n77_ac1_pz_add q (n77_ac2_nnK k)
      (by positivity)]
    push_cast; ring_nf
  have e4 : q ^ (N + 1) * n77_ac1_pz q (6 * k ^ 2 - 5 * k + 1) =
      n77_ac1_pz q (6 * k ^ 2 - 5 * k + 1 + (N + 1)) := by
    rw [← n77_ac1_pz_nat q (N + 1), mul_comm, n77_ac1_pz_add q (n77_ac2_nnM k) (by positivity)]
    push_cast; ring_nf
  simp only [n77_ac1_pz] at e1 e2 e3 e4 ⊢
  linear_combination e1 - e2 - gz q (2 * N + 1) (N + 3 * k + 1) * e3 +
    gz q (2 * N + 1) (N + 3 * k - 1) * e4

lemma n77_ac2_D_zero : n77_ac2_D q 0 = 1 := by
  rw [n77_ac2_D, finsum_eq_single _ 0]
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

lemma n77_ac2_C0_zero : n77_ac2_C0 q 0 = 1 := by
  rw [n77_ac2_C0, finsum_eq_single _ 0]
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

lemma n77_ac2_D_eq (N : ℕ) : n77_ac2_D q N = 1 := by
  induction N with
  | zero => exact n77_ac2_D_zero q
  | succ N ih =>
    rw [n77_ac2_D_succ, n77_ac2_X7_eq, n77_ac2_C1r_eq, n77_ac2_E7_eq, ih]

/-- **v287 Lemma P407**: `D(N) = 1`, `C₁(N) = 1`, `C₂(N) = q^N`, `C₀(N) = q^N` for all `N ≥ 0`,
over every commutative ring (`gz` is the Gaussian binomial, `0` outside `0 ≤ r ≤ M`).
Scope: proved by q-Pascal recurrences that need no `q⁻¹` (the text replaces `q` by `q⁻¹` in
v286 Lemma P404 (1); the recurrences used are the reversed ones), so v286 P404 is not used.
[formalises: v287 Lemma P407] -/
theorem n77_ac2_lemmaP407 (N : ℕ) :
    n77_ac2_D q N = 1 ∧ n77_ac2_C1 q N = 1 ∧ n77_ac2_C2 q N = q ^ N ∧
      n77_ac2_C0 q N = q ^ N := by
  refine ⟨n77_ac2_D_eq q N, ?_, ?_, ?_⟩
  · rw [n77_ac2_C1_eq, n77_ac2_C1r_eq, n77_ac2_E7_eq, n77_ac2_D_eq]
  · rw [n77_ac2_C2_eq, n77_ac2_E7_eq, n77_ac2_D_eq, mul_one]
  · cases N with
    | zero => rw [n77_ac2_C0_zero, pow_zero]
    | succ N =>
      rw [n77_ac2_C0_succ, n77_ac2_X7_eq, n77_ac2_C1r_eq, n77_ac2_E7_eq, n77_ac2_D_eq, mul_one]

end ring

section field

variable {F : Type*} [Field F] (q : F)

/-- The two-sided `α̃` with exponents `e₀`, `e₁`: `α̃(3k) = q^{e₀(k)}`, `α̃(3k+1) = −q^{e₁(k)}`,
`α̃(3k+2) = 0`. -/
def n77_ac2_at (e0 e1 : ℤ → ℤ) (t : ℤ) : F :=
  if t % 3 = 0 then n77_ac1_pz q (e0 (t / 3))
  else if t % 3 = 1 then -n77_ac1_pz q (e1 (t / 3)) else 0

/-- `α` relative to `a = 1`: `α_0 = α̃(0)`, `α_r = α̃(r) + α̃(−r)`. -/
def n77_ac2_al (e0 e1 : ℤ → ℤ) (r : ℕ) : F :=
  if r = 0 then n77_ac2_at q e0 e1 0 else n77_ac2_at q e0 e1 r + n77_ac2_at q e0 e1 (-(r : ℤ))

/-- `α` relative to `a = q`: `α_r = α̃(r) + α̃(−r − 1)`. -/
def n77_ac2_alq (e0 e1 : ℤ → ℤ) (r : ℕ) : F :=
  n77_ac2_at q e0 e1 r + n77_ac2_at q e0 e1 (-(r : ℤ) - 1)

lemma n77_ac2_at_three (e0 e1 : ℤ → ℤ) (k : ℤ) :
    n77_ac2_at q e0 e1 (3 * k) = n77_ac1_pz q (e0 k) ∧
      n77_ac2_at q e0 e1 (3 * k + 1) = -n77_ac1_pz q (e1 k) ∧
        n77_ac2_at q e0 e1 (3 * k + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n77_ac2_at] <;>
    simp [show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega,
      show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
      show (3 * k + 2) % 3 = 2 by omega]

/-- The even sums as sums over `r ≤ N` against `[2N; N+r]`. -/
lemma n77_ac2_sum_al (e0 e1 : ℤ → ℤ) (N : ℕ) :
    ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N) (N + 3 * k) -
      n77_ac1_pz q (e1 k) * gz q (2 * N) (N + 3 * k + 1)) =
      ∑ r ∈ range (N + 1), n77_ac2_al q e0 e1 r * gz q (2 * N) (N + r) := by
  have hat : ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N) (N + 3 * k) -
      n77_ac1_pz q (e1 k) * gz q (2 * N) (N + 3 * k + 1)) =
      ∑ᶠ t : ℤ, n77_ac2_at q e0 e1 t * gz q (2 * N) (N + t) := by
    refine Eq.trans ?_ (n77_ac1_finsum_three _ ?_).symm
    · refine finsum_congr fun k ↦ ?_
      obtain ⟨h0, h1, h2⟩ := n77_ac2_at_three q e0 e1 k
      rw [h0, h1, h2]; ring_nf
    · refine n77_ac1_fin _ N fun t ht ↦ ?_
      rcases lt_abs.mp ht with h | h
      · rw [gz_gt q (by omega), mul_zero]
      · rw [gz_neg q (by omega), mul_zero]
  rw [hat, finsum_eq_sum_of_support_subset (s := Icc (-(N : ℤ)) N)]
  · rw [n77_ac1_sum_Icc_fold, sum_range_succ']
    simp only [n77_ac2_al, ↓reduceIte, Nat.cast_zero, add_zero]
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

/-- The odd sums as sums over `r ≤ N` against `[2N+1; N+1+r]`. -/
lemma n77_ac2_sum_alq (e0 e1 : ℤ → ℤ) (N : ℕ) :
    ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N + 1) (N + 3 * k + 1) -
      n77_ac1_pz q (e1 k) * gz q (2 * N + 1) (N + 3 * k + 2)) =
      ∑ r ∈ range (N + 1), n77_ac2_alq q e0 e1 r * gz q (2 * N + 1) (N + 1 + r) := by
  have hps : ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N + 1) (N + 3 * k + 1) -
      n77_ac1_pz q (e1 k) * gz q (2 * N + 1) (N + 3 * k + 2)) =
      ∑ᶠ s : ℤ, n77_ac2_at q e0 e1 s * gz q (2 * N + 1) (N + 1 + s) := by
    refine Eq.trans ?_ (n77_ac1_finsum_three _ ?_).symm
    · refine finsum_congr fun k ↦ ?_
      obtain ⟨h0, h1, h2⟩ := n77_ac2_at_three q e0 e1 k
      rw [h0, h1, h2]; ring_nf
    · refine n77_ac1_fin _ (N + 1) fun t ht ↦ ?_
      rcases lt_abs.mp ht with h | h
      · rw [gz_gt q (by omega), mul_zero]
      · rw [gz_neg q (by omega), mul_zero]
  rw [hps,
    finsum_eq_sum_of_support_subset (s := Icc (-((N + 1 : ℕ) : ℤ)) (((N + 1 : ℕ) : ℤ) - 1))]
  · rw [n77_ac1_sum_Icc_fold1]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [n77_ac2_alq, add_mul, n77_ac1_gz_symm q (2 * N + 1) (N + 1 + (-(r : ℤ) - 1))]
    push_cast; ring_nf
  · intro t ht
    simp only [Function.mem_support, coe_Icc, Set.mem_Icc] at ht ⊢
    by_contra hc
    rcases not_and_or.mp hc with h | h
    · exact ht (by rw [gz_neg q (by push_cast at h; omega), mul_zero])
    · exact ht (by rw [gz_gt q (by push_cast at h ⊢; omega), mul_zero])

variable {q}

/-- A Bailey pair relative to `a = 1` from an even sum with closed form `s(N)`:
`β_N = s(N)/(q; q)_{2N}`. -/
theorem n77_ac2_bp_one (hq : ∀ k, (q; q)_k ≠ 0) (e0 e1 : ℤ → ℤ) (s : ℕ → F)
    (hs : ∀ N : ℕ, ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N) (N + 3 * k) -
      n77_ac1_pz q (e1 k) * gz q (2 * N) (N + 3 * k + 1)) = s N) :
    Bailey.IsBaileyPair 1 q (n77_ac2_al q e0 e1) fun N ↦ s N / (q; q)_(2 * N) := by
  intro N
  dsimp only
  rw [← hs N, n77_ac2_sum_al, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [one_mul, binv_eq (hq _), binv_eq (hq _)]
  have := gz_natCast q (N := 2 * N) (m := N + r) (by omega) hq
  push_cast at this
  rw [this, show 2 * N - (N + r) = N - r by omega]
  have := hq (2 * N); have := hq (N + r); have := hq (N - r)
  field_simp

/-- A Bailey pair relative to `a = q` from an odd sum with closed form `s(N)`:
`β_N = (1 − q)s(N)/(q; q)_{2N+1}`. -/
theorem n77_ac2_bp_q (hq : ∀ k, (q; q)_k ≠ 0) (e0 e1 : ℤ → ℤ) (s : ℕ → F)
    (hs : ∀ N : ℕ, ∑ᶠ k : ℤ, (n77_ac1_pz q (e0 k) * gz q (2 * N + 1) (N + 3 * k + 1) -
      n77_ac1_pz q (e1 k) * gz q (2 * N + 1) (N + 3 * k + 2)) = s N) :
    Bailey.IsBaileyPair q q (n77_ac2_alq q e0 e1)
      fun N ↦ (1 - q) * s N / (q; q)_(2 * N + 1) := by
  intro N
  dsimp only
  rw [← hs N, n77_ac2_sum_alq, mul_sum, sum_div]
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

/-- The Bailey pair for `𝓕₀` relative to `a = 1`: `β_N = q^N/(q; q)_{2N}`, from `C₀(N) = q^N`. -/
theorem n77_ac2_bpC0 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair 1 q (n77_ac2_al q (fun k ↦ 6 * k ^ 2 - 2 * k) (fun k ↦ 6 * k ^ 2 + 2 * k))
      fun N ↦ q ^ N / (q; q)_(2 * N) :=
  n77_ac2_bp_one hq _ _ _ fun N ↦ (n77_ac2_lemmaP407 q N).2.2.2

/-- The Bailey pair for `𝓕₁` relative to `a = q`: `β_N = (1 − q)/(q; q)_{2N+1}`, from
`C₁(N) = 1`. -/
theorem n77_ac2_bpC1 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair q q
      (n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + k) (fun k ↦ 6 * k ^ 2 + 5 * k + 1))
      fun N ↦ (1 - q) * 1 / (q; q)_(2 * N + 1) :=
  n77_ac2_bp_q hq _ _ (fun _ ↦ 1) fun N ↦ (n77_ac2_lemmaP407 q N).2.1

/-- The Bailey pair for `𝓕₂` relative to `a = q`: `β_N = (1 − q)q^N/(q; q)_{2N+1}`, from
`C₂(N) = q^N`. -/
theorem n77_ac2_bpC2 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair q q
      (n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + 4 * k) (fun k ↦ 6 * k ^ 2 + 4 * k))
      fun N ↦ (1 - q) * q ^ N / (q; q)_(2 * N + 1) :=
  n77_ac2_bp_q hq _ _ _ fun N ↦ (n77_ac2_lemmaP407 q N).2.2.1

end field

end MockTheta.N77
