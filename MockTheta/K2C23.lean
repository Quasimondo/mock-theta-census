module

public import MockTheta.Corollary23
public import MockTheta.K143Det
public import MockTheta.Theorem141c
import Mathlib.Tactic

/-!
# Corollary 23 (v146), parts (b) and (c), and the whole corollary

(a) is `corollary23_a_whole` (`Corollary23.lean`). Here:

(b) `det C = Q^{k(k−1)/4} ≠ 0` (from `corollary20_det`, the Macdonald identity of type `C_k`;
the text's argument by orders needs only `≠ 0`), and the dimensions of the spans of the
coefficient sequences. By (a), `R_{k,ℓ} = Σ_κ h_ℓ(κ)·u_{−κ}` with
`h_ℓ(κ) = Σ_ρ C_{ℓ,ρ}·w_ρ(κ)`, `w_ρ(κ) = Q^{(κ²−2κ−(ρ−1)²)/4}X̃_κ(1, ρ)/(Q)_κ` (`k2_h`, `k2_w`,
`ruleB_eq_tsum_h`), and `R^{(3)}_{k,ℓ} = Σ_λ h³_ℓ(λ)·U_λ` with the lattice values
`U_λ = Λ_u[Q·x^λ·φ̃₁(x/Q)]` of `𝔐³` (`k2_h3`, `R3_eq_tsum_h3`). For each parity of `κ` the `k`
sequences span a space of dimension `⌈k/2⌉` resp. `⌊k/2⌋`: `w_ρ` vanishes unless
`ρ ≡ κ + 1`, `w_ρ(κ) = 0` for `κ < ρ − 1` and `X̃_{ρ−1}(1, ρ) = 1` (so the `w_ρ` of one parity
are linearly independent), and `C` is invertible.

(c) Observation M15 for `B_α`, `A_α` is the identity between the collapsed sums and the cone sums;
for `F₁ = B_{2k+1}`, `A₃`, `F₃ = A₁` it is Observation M30 (a) for the rows `r = 1, k, k + 1`;
Observation M11 for `F₁(k, ℓ)`, `1 ≤ ℓ ≤ k`, is equivalent to `𝔐_ρ = −Σ_ℓ (C⁻¹)_{ρ,ℓ}𝒩⁻_{(2k+1,β)}`,
and for `F₃` to `𝔐³_ρ = −Q^{−1/2}Σ_ℓ (C⁻¹)_{ρ,ℓ}𝒩⁻_{(1,β)}`.
-/

@[expose] public section

open Finset PowerSeries Module
open scoped QTheory LaurentSeries

namespace MockTheta.K2C23

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.Paths

/-! ## Linear algebra -/

section LA

variable {L : Type*} [Field L]

/-- Sequences with distinct first non-zero indices are linearly independent. -/
lemma k2_li_tri {k : ℕ} (g : Fin k → ℕ → L) (P : Finset (Fin k)) (idx : Fin k → ℕ)
    (hinj : Set.InjOn idx P) (hne : ∀ ρ ∈ P, g ρ (idx ρ) ≠ 0)
    (hz : ∀ ρ ∈ P, ∀ m < idx ρ, g ρ m = 0) :
    LinearIndependent L (fun ρ : P ↦ g ρ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne'
  push Not at hne'
  set S := (Finset.univ : Finset P).filter (fun ρ ↦ a ρ ≠ 0)
  have hS : S.Nonempty := by obtain ⟨ρ, hρ⟩ := hne'; exact ⟨ρ, by simp [S, hρ]⟩
  obtain ⟨ρ0, hρ0, hmin⟩ := S.exists_min_image (fun ρ ↦ idx ρ) hS
  have h0 := congrFun ha (idx ρ0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single ρ0 (fun ρ _ hρ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
  · exact mul_ne_zero (by simpa [S] using hρ0) (hne _ ρ0.2) h0
  · by_cases haρ : a ρ = 0
    · simp [haρ]
    · have h1 := hmin ρ (by simp [S, haρ])
      have h2 : idx ρ0 ≠ idx ρ := fun h ↦ hρ (Subtype.ext (hinj ρ.2 ρ0.2 h.symm))
      rw [hz ρ ρ.2 _ (lt_of_le_of_ne h1 h2), mul_zero]

/-- If `f_ℓ = Σ_ρ M_{ℓ,ρ}g_ρ` with `M` invertible, `g_ρ = 0` off `P` and the `g_ρ`, `ρ ∈ P`,
linearly independent, then the `f_ℓ` span a space of dimension `|P|`. -/
lemma k2_finrank {k : ℕ} (M : Matrix (Fin k) (Fin k) L) (hM : M.det ≠ 0) (g f : Fin k → ℕ → L)
    (P : Finset (Fin k)) (hzero : ∀ ρ ∉ P, g ρ = 0)
    (hli : LinearIndependent L (fun ρ : P ↦ g ρ)) (hf : ∀ ℓ, f ℓ = ∑ ρ, M ℓ ρ • g ρ) :
    finrank L (Submodule.span L (Set.range f)) = P.card := by
  have hspan : Submodule.span L (Set.range f) =
      Submodule.span L (Set.range fun ρ : P ↦ g ρ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨ℓ, rfl⟩
      rw [hf ℓ]
      refine Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ ?_
      by_cases hρ : ρ ∈ P
      · exact Submodule.subset_span ⟨⟨ρ, hρ⟩, rfl⟩
      · rw [hzero ρ hρ]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, rfl⟩
      have hI : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
      have : g ρ = ∑ ℓ, M⁻¹ ρ ℓ • f ℓ := by
        simp_rw [hf, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hI, Matrix.one_apply, ite_smul, one_smul,
          zero_smul]
        simp
      change g ρ ∈ _
      rw [this]
      exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

lemma k2_card_range (k π : ℕ) :
    ((range k).filter fun i ↦ i % 2 = π % 2).card =
      if π % 2 = 0 then (k + 1) / 2 else k / 2 := by
  induction k with
  | zero => split_ifs <;> simp
  | succ k ih =>
    rw [range_add_one, filter_insert]
    split_ifs at ih ⊢ with h1 h2 h2 <;> simp_all <;> omega

lemma k2_card_parity (k π : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i.val % 2 = π % 2).card =
      if π % 2 = 0 then (k + 1) / 2 else k / 2 := by
  rw [← k2_card_range]
  refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
    (fun n hn ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_range] at hi ⊢
    exact ⟨i.2, hi⟩
  · simp only [Finset.mem_filter, mem_range] at hn
    exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

end LA

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## `X̃_κ(1, ρ)` below and on the diagonal -/

lemma k2_gbq_self {R : Type*} [CommSemiring R] (q : R) (κ : ℕ) : gbq q κ κ = 1 := by
  rw [gbq]
  split_ifs with h
  · rw [show (((κ : ℤ) + κ) / 2).toNat = κ by omega, qChoose_self]
  · exact absurd ⟨by omega, by simp⟩ h

lemma k2_mcases (k : ℕ) (j : ℤ) :
    j = 0 ∨ ((k : ℤ) + 1) * j ≥ k + 1 ∨ ((k : ℤ) + 1) * j ≤ -(k + 1) := by
  rcases lt_trichotomy j 0 with h | h | h
  · right; right; nlinarith
  · left; exact h
  · right; left; nlinarith

lemma k2_far1 (k κ : ℕ) (ρ j : ℤ) (hρ : ρ ≤ k) (hκ : (κ : ℤ) + 1 ≤ ρ) (hj : j ≠ 0) :
    (κ : ℤ) < |ρ - 1 - 2 * ((k : ℤ) + 1) * j| := by
  rw [lt_abs]
  rcases k2_mcases k j with h | h | h
  · exact absurd h hj
  · right; nlinarith
  · left; nlinarith

lemma k2_far2 (k κ : ℕ) (ρ j : ℤ) (hρ : ρ ≤ k) (hκ : (κ : ℤ) + 1 ≤ ρ) :
    (κ : ℤ) < |-ρ - 1 - 2 * ((k : ℤ) + 1) * j| := by
  rw [lt_abs]
  rcases k2_mcases k j with h | h | h
  · subst h; right; linarith
  · right; nlinarith
  · left; nlinarith

lemma k2_Xt_below (k κ : ℕ) (ρ : ℤ) (hρ : ρ ≤ k) (hκ : (κ : ℤ) + 1 < ρ) :
    Xt (K := K) k κ 1 ρ = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [gbq_out _ _ _ (k2_far2 k κ ρ j hρ hκ.le)]
  by_cases hj : j = 0
  · subst hj
    rw [gbq_out _ _ _ (by rw [abs_of_nonneg (by omega)]; omega)]
    ring
  · rw [gbq_out _ _ _ (k2_far1 k κ ρ j hρ hκ.le hj)]; ring

lemma k2_Xt_diag (k κ : ℕ) (ρ : ℤ) (hρ : ρ ≤ k) (hκ : (κ : ℤ) + 1 = ρ) :
    Xt (K := K) k κ 1 ρ = 1 := by
  rw [Xt, sum_eq_single (0 : ℤ)]
  · rw [gbq_out _ _ _ (k2_far2 k κ ρ 0 hρ hκ.le), show ρ - 1 - 2 * ((k : ℤ) + 1) * 0 = κ by omega,
      k2_gbq_self]
    simp
  · intro j _ hj
    rw [gbq_out _ _ _ (k2_far1 k κ ρ j hρ hκ.le hj), gbq_out _ _ _ (k2_far2 k κ ρ j hρ hκ.le)]
    ring
  · intro h
    refine absurd ?_ h
    have := abs_nonneg ρ
    have : (0 : ℤ) ≤ κ := by positivity
    simp only [win, mem_Icc]
    constructor <;> push_cast <;> omega

lemma k2_Pinv_ne (n : ℕ) : 𝓛 (Pinv n) ≠ 0 := by
  rw [map_Pinv]; exact inv_ne_zero (isBase_Qt.poch_ne_zero n)

/-! ## The coefficient sequences of `R_{k,ℓ}` -/

/-- `w_ρ(κ) = Q^{(κ²−2κ−(ρ−1)²)/4}X̃_κ(1, ρ)/(Q)_κ`. -/
noncomputable def k2_w (k : ℕ) (ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2)) * Xt k κ 1 ρ * 𝓛 (Pinv κ)

/-- The coefficient of `u_{−κ}` in `R_{k,ℓ}`: `h_ℓ(κ) = Σ_ρ C_{ℓ,ρ}·w_ρ(κ)`. -/
noncomputable def k2_h (k ℓ : ℕ) (κ : ℕ) : K⸨X⸩ :=
  ∑ ρ ∈ Icc (1 : ℤ) k, 𝓛 (Cm k ℓ ρ) * k2_w k ρ κ

lemma frakT_eq_w (k : ℕ) (ρ : ℤ) (κ : ℕ) : frakT (K := K) k 1 ρ κ = k2_w k ρ κ * 𝓛 (uK κ) := by
  rw [frakT, k2_w]; ring

/-- `R_{k,ℓ} = Σ_κ h_ℓ(κ)·u_{−κ}`. -/
theorem ruleB_eq_tsum_h (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ruleB K' ℓ 1 = ∑' κ : ℕ, k2_h (K' + 2) ℓ κ * 𝓛 (uK κ) := by
  rw [(corollary23_a_whole h2 K' ℓ hℓ1 hℓ).1.1]
  have hs : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), Summable fun κ ↦
      𝓛 (Cm (K' + 2) ℓ ρ) * frakT (K := K) (K' + 2) 1 ρ κ := fun ρ hρ ↦ by
    obtain ⟨h1, h3⟩ := mem_Icc.1 hρ
    exact ((theorem141_b (K := K) (K' + 2) 1 ρ (by omega) (by push_cast; omega)).2.1).mul_left _
  simp_rw [frakN, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun κ ↦ ?_
  rw [k2_h, sum_mul]
  exact sum_congr rfl fun ρ _ ↦ by rw [frakT_eq_w]; ring

lemma k2_sum_fin {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℤ → M) :
    ∑ ρ ∈ Icc (1 : ℤ) k, F ρ = ∑ j : Fin k, F ((j : ℤ) + 1) := by
  rw [sum_Icc_int, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun j ↦ F ((j : ℤ) + 1))]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring_nf

lemma k2_sum_fin2 {M : Type*} [AddCommMonoid M] (K' : ℕ) (F : ℤ → M) :
    ∑ ρ ∈ Icc (1 : ℤ) ((K' : ℤ) + 2), F ρ = ∑ j : Fin (K' + 2), F ((j : ℤ) + 1) := by
  rw [show ((K' : ℤ) + 2) = ((K' + 2 : ℕ) : ℤ) by push_cast; rfl, k2_sum_fin]

/-- The matrix `C = (C_{ℓ,ρ})` over `K((s))`, `ℓ = i + 1`, `ρ = j + 1`. -/
noncomputable def k2_C (k : ℕ) : Matrix (Fin k) (Fin k) K⸨X⸩ :=
  Matrix.of fun i j : Fin k ↦ 𝓛 (Cm k ((i : ℕ) + 1) ((j : ℤ) + 1))

lemma k2_C_det [CharZero K] (k : ℕ) : (k2_C (K := K) k).det = 𝓛 (X ^ (k * (k - 1) / 2)) := by
  rw [← corollary20_det, RingHom.map_det]
  rfl

lemma k2_C_det_ne [CharZero K] (k : ℕ) : (k2_C (K := K) k).det ≠ 0 := by
  rw [k2_C_det, Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  exact pow_ne_zero _ X_ne_zero

lemma k2_w_parity (k κ : ℕ) (ρ : ℤ) (h : ¬ (2 : ℤ) ∣ κ + ρ - 1) : k2_w (K := K) k ρ κ = 0 := by
  rw [k2_w, Xt_eq_zero_of_not_dvd k κ ρ h]; ring

/-- The dimension count: `g_i(κ) = a_i(κ)·X̃_κ(1, i + 1)/(Q)_κ` with `a_i(κ) ≠ 0`, and
`f_ℓ = Σ_i M_{ℓ,i}g_i` with `det M ≠ 0`; then for `π ∈ {0, 1}` the `k` sequences
`m ↦ f_ℓ(2m + π)` span a space of dimension `⌈k/2⌉` (`π = 0`) or `⌊k/2⌋` (`π = 1`). -/
lemma k2_finrank_gen (k π : ℕ) (hπ : π < 2) (a : Fin k → ℕ → K⸨X⸩) (ha : ∀ i κ, a i κ ≠ 0)
    (M : Matrix (Fin k) (Fin k) K⸨X⸩) (hM : M.det ≠ 0) (f : Fin k → ℕ → K⸨X⸩)
    (hf : ∀ ℓ κ, f ℓ κ =
      ∑ i, M ℓ i * (a i κ * Xt k κ 1 ((i : ℤ) + 1) * 𝓛 (Pinv κ))) :
    finrank K⸨X⸩ (Submodule.span K⸨X⸩ (Set.range fun ℓ ↦ fun m : ℕ ↦ f ℓ (2 * m + π))) =
      if π % 2 = 0 then (k + 1) / 2 else k / 2 := by
  set g : Fin k → ℕ → K⸨X⸩ :=
    fun i m ↦ a i (2 * m + π) * Xt k (2 * m + π) 1 ((i : ℤ) + 1) * 𝓛 (Pinv (2 * m + π))
  set P := (Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i.val % 2 = π % 2
  rw [← k2_card_parity k π]
  refine k2_finrank M hM g _ P (fun i hi ↦ ?_) ?_ fun ℓ ↦ ?_
  · funext m
    simp only [g, Pi.zero_apply]
    rw [Xt_eq_zero_of_not_dvd _ _ _ fun h ↦ hi ?_]
    · ring
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    push_cast at h
    omega
  · refine k2_li_tri g P (fun i ↦ ((i : ℕ) - π) / 2) (fun i hi i' hi' h ↦ ?_)
      (fun i hi ↦ ?_) (fun i hi m hm ↦ ?_)
    · simp only [P, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
      exact Fin.ext (by simp only at h; omega)
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hκ : 2 * (((i : ℕ) - π) / 2) + π = (i : ℕ) := by omega
      simp only [g]
      rw [hκ, k2_Xt_diag k _ _ (by have := i.2; omega) (by ring), mul_one]
      exact mul_ne_zero (ha _ _) (k2_Pinv_ne _)
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [g]
      rw [k2_Xt_below k _ _ (by have := i.2; omega) (by push_cast; omega)]
      ring
  · funext m
    rw [hf, Finset.sum_apply]
    rfl

/-- The span of the `k` sequences `m ↦ h_ℓ(2m + π)` has dimension `⌈k/2⌉` for `π = 0` and
`⌊k/2⌋` for `π = 1`. -/
theorem k2_finrank_h [CharZero K] (k π : ℕ) (hπ : π < 2) :
    finrank K⸨X⸩ (Submodule.span K⸨X⸩
      (Set.range fun ℓ : Fin k ↦ fun m : ℕ ↦ k2_h (K := K) k ((ℓ : ℕ) + 1) (2 * m + π))) =
      if π % 2 = 0 then (k + 1) / 2 else k / 2 := by
  refine k2_finrank_gen k π hπ
    (fun i κ ↦ sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((i : ℤ) + 1 - 1) ^ 2) / 2)))
    (fun i κ ↦ zpow_ne_zero _ sL_ne_zero) (k2_C k) (k2_C_det_ne k) _ fun ℓ κ ↦ ?_
  rw [k2_h, k2_sum_fin]
  rfl

/-! ## The coefficient sequences of `R^{(3)}_{k,ℓ}` -/

/-- `Λ_u[Q·x^λ·φ̃₁(x/Q)] = u_{−(λ+1)}`: the lattice value of the term `λ` of `𝔐³_ρ` for `α = 1`. -/
lemma k2_U (l : ℕ) : Lam (uZ (K := K)) (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) *
      LaurentPolynomial.T l * sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹
        (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0)) = 𝓛 (uK (l + 1)) := by
  have e : ∀ (a b : K⸨X⸩) (m n : ℤ), LaurentPolynomial.C a * LaurentPolynomial.T m *
      (LaurentPolynomial.C b * LaurentPolynomial.T n) =
        LaurentPolynomial.C (a * b) * LaurentPolynomial.T (m + n) := by
    intro a b m n; rw [LaurentPolynomial.T_add, map_mul]; ring
  rw [phiV_zero, sb_T, e, Lam_CT,
    show -((l : ℤ) + 1) = -((l + 1 : ℕ) : ℤ) by push_cast; ring, uZ_neg]
  simp [sU_val, sL_ne_zero]

/-- `w³_ρ(λ) = Q^{((λ+1)²−6(λ+1)−(ρ−k+1)²−2k+2)/4}X̃_λ(1, k + 1 − ρ)/(Q)_λ`. -/
noncomputable def k2_w3 (k : ℕ) (ρ : ℤ) (l : ℕ) : K⸨X⸩ :=
  sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
    Xt k l 1 ((k : ℤ) + 1 - ρ) * 𝓛 (Pinv l)

/-- The coefficient of `u_{−κ}`, `κ = λ + 1`, in `R^{(3)}_{k,ℓ}`:
`h³_ℓ(λ) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}·w³_ρ(λ)`. -/
noncomputable def k2_h3 (k ℓ : ℕ) (l : ℕ) : K⸨X⸩ :=
  -sL * ∑ ρ ∈ Icc (1 : ℤ) k, 𝓛 (Cm k ℓ ρ) * k2_w3 k ρ l

/-- `R^{(3)}_{k,ℓ} = Σ_λ h³_ℓ(λ)·u_{−(λ+1)}`. -/
theorem R3_eq_tsum_h3 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    R3 K' ℓ = ∑' l : ℕ, k2_h3 (K' + 2) ℓ l * 𝓛 (uK (l + 1)) := by
  rw [(corollary23_a_whole h2 K' ℓ hℓ1 hℓ).2.1]
  have hs : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), Summable fun l ↦
      -sL * (𝓛 (Cm (K' + 2) ℓ ρ) * frakM3t (K := K) (K' + 2) 0 ρ l) := fun ρ hρ ↦ by
    obtain ⟨h1, h3⟩ := mem_Icc.1 hρ
    exact ((summable_frakM3t h2 (K' + 2) 0 ρ h1 (by push_cast; omega)).mul_left _).mul_left _
  simp_rw [frakM3, mul_sum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun l ↦ ?_
  rw [k2_h3, mul_sum, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [frakM3t, k2_U, k2_w3]
  push_cast
  ring

/-- For each parity `π` of `λ = κ − 1` the `k` sequences `m ↦ h³_ℓ(2m + π)` span a space of
dimension `⌈k/2⌉` if `κ + k` is even and `⌊k/2⌋` if it is odd. -/
theorem k2_finrank_h3 [CharZero K] (k π : ℕ) (hπ : π < 2) :
    finrank K⸨X⸩ (Submodule.span K⸨X⸩
      (Set.range fun ℓ : Fin k ↦ fun m : ℕ ↦ k2_h3 (K := K) k ((ℓ : ℕ) + 1) (2 * m + π))) =
      if (π + 1 + k) % 2 = 0 then (k + 1) / 2 else k / 2 := by
  have e : (if (π + 1 + k) % 2 = 0 then (k + 1) / 2 else k / 2) =
      if π % 2 = 0 then (k + 1) / 2 else k / 2 := by split_ifs <;> omega
  rw [e]
  refine k2_finrank_gen k π hπ
    (fun i l ↦ sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (1 - (i : ℤ)) ^ 2 - 2 * k + 2)
      / 2)) (fun i κ ↦ zpow_ne_zero _ sL_ne_zero)
    ((-(sL : K⸨X⸩)) • (k2_C (K := K) k).submatrix id Fin.revPerm) ?_ _ fun ℓ l ↦ ?_
  · rw [Matrix.det_smul, Matrix.det_permute', Fintype.card_fin]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 sL_ne_zero)) (mul_ne_zero ?_ (k2_C_det_ne k))
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))) with h | h <;>
      simp [h]
  · rw [k2_h3, k2_sum_fin, mul_sum, ← (Equiv.sum_comp Fin.revPerm _)]
    refine sum_congr rfl fun i _ ↦ ?_
    have hv : (((Fin.revPerm i : Fin k) : ℕ) : ℤ) + 1 = (k : ℤ) - i := by
      rw [Fin.revPerm_apply, Fin.val_rev]; have := i.2; omega
    simp only [k2_w3, k2_C, Matrix.smul_apply, Matrix.submatrix_apply, id, Matrix.of_apply,
      smul_eq_mul, hv]
    rw [show (k : ℤ) + 1 - ((k : ℤ) - i) = (i : ℤ) + 1 by ring]
    ring

/-! ## (c) -/

lemma k2_solve {k : ℕ} (M : Matrix (Fin k) (Fin k) K⸨X⸩) (hM : M.det ≠ 0)
    (v w : Fin k → K⸨X⸩) :
    (∀ i, ∑ j, M i j * v j = w i) ↔ ∀ j, v j = ∑ i, M⁻¹ j i * w i := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  change (∀ i, M.mulVec v i = w i) ↔ ∀ j, v j = (M⁻¹).mulVec w j
  rw [← funext_iff, ← funext_iff]
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- (c), Observation M11 for `F₁`: `R_{k,ℓ} = T_ℓ` for `1 ≤ ℓ ≤ k` iff
`𝔐_ρ = Σ_ℓ (C⁻¹)_{ρ,ℓ}T_ℓ` for `1 ≤ ρ ≤ k` (`𝔐_ρ = 𝔑_{1,ρ}`). -/
theorem k2_M11_F1 [CharZero K] (K' : ℕ) (T : ℕ → K⸨X⸩) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ruleB K' ℓ 1 = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakN (K' + 2) 1 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * T ((i : ℕ) + 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [← k2_solve _ (k2_C_det_ne _)]
  constructor
  · intro h i
    rw [← h _ (by omega) (by omega), (corollary23_a_whole h2 K' _ (by omega) (by omega)).1.1,
      k2_sum_fin2]
    rfl
  · intro h ℓ h1 h3
    obtain ⟨i, rfl⟩ : ∃ i : Fin (K' + 2), (i : ℕ) + 1 = ℓ := ⟨⟨ℓ - 1, by omega⟩, by simp; omega⟩
    rw [← h i, (corollary23_a_whole h2 K' _ h1 h3).1.1, k2_sum_fin2]
    rfl

/-- (c), Observation M11 for `F₃`: `R^{(3)}_{k,ℓ} = T_ℓ` for `1 ≤ ℓ ≤ k` iff
`𝔐³_ρ = −Q^{−1/2}Σ_ℓ (C⁻¹)_{ρ,ℓ}T_ℓ` for `1 ≤ ρ ≤ k`. -/
theorem k2_M11_F3 [CharZero K] (K' : ℕ) (T : ℕ → K⸨X⸩) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → R3 K' ℓ = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakM3 (K' + 2) 0 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * (-sL⁻¹ * T ((i : ℕ) + 1)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hs := sL_ne_zero (K := K)
  rw [← k2_solve _ (k2_C_det_ne _)]
  have key : ∀ ℓ (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ K' + 2), (R3 K' ℓ = T ℓ ↔
      ∑ j : Fin (K' + 2), k2_C (K' + 2) ⟨ℓ - 1, by omega⟩ j * frakM3 (K' + 2) 0 ((j : ℤ) + 1) =
        -sL⁻¹ * T ℓ) := fun ℓ h1 h3 ↦ by
    rw [(corollary23_a_whole h2 K' ℓ h1 h3).2.1, k2_sum_fin2]
    simp only [k2_C, Matrix.of_apply, show ℓ - 1 + 1 = ℓ by omega]
    constructor
    · rintro h; rw [← h]; field_simp
    · rintro h; rw [h]; field_simp
  constructor
  · intro h i
    have := (key _ (by omega) (by omega)).1 (h ((i : ℕ) + 1) (by omega) (by omega))
    simpa using this
  · intro h ℓ h1 h3
    refine (key ℓ h1 h3).2 ?_
    have := h ⟨ℓ - 1, by omega⟩
    simpa [show ℓ - 1 + 1 = ℓ by omega] using this

/-- **Corollary 23 (b)** (v146): `det C = Q^{k(k−1)/4} ≠ 0`; `R_{k,ℓ} = Σ_κ h_ℓ(κ)u_{−κ}` and
`R^{(3)}_{k,ℓ} = Σ_λ h³_ℓ(λ)u_{−(λ+1)}`, and for each parity the `k` coefficient sequences span a
space of dimension `⌈k/2⌉` (even `κ`) and `⌊k/2⌋` (odd `κ`), and for `R^{(3)}` (`κ = λ + 1`)
`⌈k/2⌉` if `κ + k` is even and `⌊k/2⌋` if it is odd.

Scope: over `K((s))`, `Q = s²`, `K` a field of characteristic zero (in place of
`ℚ((Q^{1/2}))`), `k = K' + 2`. `det C` is computed exactly (Corollary 20 (det) of v143, the
Macdonald identity), which gives `Q^{k(k−1)/4}·(1 + O(Q^{1/2}))`. "The coefficient of `u_{−κ}`"
is the coefficient `h_ℓ(κ)` (`k2_h`, `k2_h3`) of the expansion given by (a); the span is that of
the sequences `m ↦ h_ℓ(2m + π)`, `π = 0, 1`, in `ℕ → K((s))`.

[formalises: v146 Corollary 23 (b)] -/
theorem corollary23_b [CharZero K] (K' : ℕ) :
    (k2_C (K := K) (K' + 2)).det = 𝓛 (X ^ ((K' + 2) * (K' + 2 - 1) / 2)) ∧
    (k2_C (K := K) (K' + 2)).det ≠ 0 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      ruleB K' ℓ 1 = ∑' κ : ℕ, k2_h (K := K) (K' + 2) ℓ κ * 𝓛 (uK κ) ∧
      R3 K' ℓ = ∑' l : ℕ, k2_h3 (K := K) (K' + 2) ℓ l * 𝓛 (uK (l + 1))) ∧
    ∀ π < 2,
      finrank K⸨X⸩ (Submodule.span K⸨X⸩ (Set.range fun ℓ : Fin (K' + 2) ↦
        fun m : ℕ ↦ k2_h (K := K) (K' + 2) ((ℓ : ℕ) + 1) (2 * m + π))) =
        (if π % 2 = 0 then (K' + 2 + 1) / 2 else (K' + 2) / 2) ∧
      finrank K⸨X⸩ (Submodule.span K⸨X⸩ (Set.range fun ℓ : Fin (K' + 2) ↦
        fun m : ℕ ↦ k2_h3 (K := K) (K' + 2) ((ℓ : ℕ) + 1) (2 * m + π))) =
        (if (π + 1 + (K' + 2)) % 2 = 0 then (K' + 2 + 1) / 2 else (K' + 2) / 2) :=
  ⟨k2_C_det _, k2_C_det_ne _,
    fun ℓ h1 h3 ↦ ⟨ruleB_eq_tsum_h two_ne_zero K' ℓ h1 h3, R3_eq_tsum_h3 two_ne_zero K' ℓ h1 h3⟩,
    fun π hπ ↦ ⟨k2_finrank_h _ π hπ, k2_finrank_h3 _ π hπ⟩⟩

/-- **Corollary 23 (c)** (v146): Observation M15 for `B_α`, `A_α` is the identity between the
collapsed sums `Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]`, `−Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]` and the right side; for
`F₁ = B_{2k+1}`, `A₃`, `F₃ = A₁` it is the identity of the rows `r = 1, k, k + 1`
(Observation M30 (a)); and Observation M11 for `F₁` (`R_{k,ℓ} = −𝒩⁻_{(2k+1, 2k+1−2ℓ)}`) is
equivalent to `𝔐_ρ = −Σ_ℓ (C⁻¹)_{ρ,ℓ}𝒩⁻_{(2k+1, 2k+1−2ℓ)}`, and likewise for `F₃`, for every
right side `T_ℓ`: `R^{(3)}_{k,ℓ} = T_ℓ` for all `ℓ` iff `𝔐³_ρ = −Q^{−1/2}Σ_ℓ (C⁻¹)_{ρ,ℓ}T_ℓ`.

Scope: `K((s))`, `Q = s²`, `K` of characteristic zero, `k = K' + 2`; the right sides of M15
are arbitrary series `T` (the statement is an equivalence for each of them); `𝔐_ρ = 𝔑_{1,ρ}`
(`frakN`), `𝔐³_ρ = 𝔐³_ρ[φ₁]` (`frakM3 k 0`), `C⁻¹` is the inverse of `k2_C`.

[formalises: v146 Corollary 23 (c)] -/
theorem corollary23_c [CharZero K] (K' : ℕ) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ∀ T : K⸨X⸩,
      (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) = T ↔
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ = T) ∧
      (∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) = T ↔
        -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ = T) ∧
      (ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = T ↔
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ = T) ∧
      (ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = T ↔
        -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ = T) ∧
      (ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) = T ↔
        -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ = T)) ∧
    ((∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ruleB K' ℓ 1 =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ↔
      ∀ j : Fin (K' + 2), frakN (K' + 2) 1 ((j : ℤ) + 1) =
        -∑ i, (k2_C (K' + 2))⁻¹ j i * 𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * (((i : ℕ) + 1 : ℕ) : ℤ)))) ∧
    (∀ T : ℕ → K⸨X⸩, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ruleB K' ℓ 1 = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakN (K' + 2) 1 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * T ((i : ℕ) + 1)) ∧
    (∀ T : ℕ → K⸨X⸩, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → R3 K' ℓ = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakM3 (K' + 2) 0 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * (-sL⁻¹ * T ((i : ℕ) + 1))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨fun ℓ h1 h3 T ↦ ?_, ?_, k2_M11_F1 K', k2_M11_F3 K'⟩
  · have A := corollary23_a_whole h2 K' ℓ h1 h3
    exact ⟨fun r ↦ by rw [A.1.2.1 r], fun n ↦ by rw [A.1.2.2 n], by rw [A.2.2.1],
      by rw [A.2.2.2.1], by rw [A.2.2.2.2]⟩
  · rw [k2_M11_F1 K']
    refine forall_congr' fun j ↦ ?_
    simp_rw [mul_neg, sum_neg_distrib]

/-- **Corollary 23** (v146), whole: (a) `corollary23_a_whole`, (b) `corollary23_b`,
(c) `corollary23_c`.

Scope: as the parts: `K((s))`, `Q = s²`, `K` a field of characteristic zero, `k = K' + 2`; the
classical Durfee rectangle identity behind Lemma P117 is proved (Lemma P117 of v143).

[formalises: v146 Corollary 23] -/
theorem corollary23 [CharZero K] (K' : ℕ) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      (ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
      (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
      ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
        -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ) ∧
      (R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ ∧
      ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) *
          ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ ∧
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
        -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ)) ∧
    ((k2_C (K := K) (K' + 2)).det = 𝓛 (X ^ ((K' + 2) * (K' + 2 - 1) / 2)) ∧
    (k2_C (K := K) (K' + 2)).det ≠ 0 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      ruleB K' ℓ 1 = ∑' κ : ℕ, k2_h (K := K) (K' + 2) ℓ κ * 𝓛 (uK κ) ∧
      R3 K' ℓ = ∑' l : ℕ, k2_h3 (K := K) (K' + 2) ℓ l * 𝓛 (uK (l + 1))) ∧
    ∀ π < 2,
      finrank K⸨X⸩ (Submodule.span K⸨X⸩ (Set.range fun ℓ : Fin (K' + 2) ↦
        fun m : ℕ ↦ k2_h (K := K) (K' + 2) ((ℓ : ℕ) + 1) (2 * m + π))) =
        (if π % 2 = 0 then (K' + 2 + 1) / 2 else (K' + 2) / 2) ∧
      finrank K⸨X⸩ (Submodule.span K⸨X⸩ (Set.range fun ℓ : Fin (K' + 2) ↦
        fun m : ℕ ↦ k2_h3 (K := K) (K' + 2) ((ℓ : ℕ) + 1) (2 * m + π))) =
        (if (π + 1 + (K' + 2)) % 2 = 0 then (K' + 2 + 1) / 2 else (K' + 2) / 2)) ∧
    ((∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ∀ T : K⸨X⸩,
      (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) = T ↔
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ = T) ∧
      (∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) = T ↔
        -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ = T) ∧
      (ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = T ↔
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ = T) ∧
      (ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) = T ↔
        -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ = T) ∧
      (ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) = T ↔
        -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ = T)) ∧
    ((∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ruleB K' ℓ 1 =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ↔
      ∀ j : Fin (K' + 2), frakN (K' + 2) 1 ((j : ℤ) + 1) =
        -∑ i, (k2_C (K' + 2))⁻¹ j i * 𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * (((i : ℕ) + 1 : ℕ) : ℤ)))) ∧
    (∀ T : ℕ → K⸨X⸩, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → ruleB K' ℓ 1 = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakN (K' + 2) 1 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * T ((i : ℕ) + 1)) ∧
    (∀ T : ℕ → K⸨X⸩, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K' + 2 → R3 K' ℓ = T ℓ) ↔
      ∀ j : Fin (K' + 2), frakM3 (K' + 2) 0 ((j : ℤ) + 1) =
        ∑ i, (k2_C (K' + 2))⁻¹ j i * (-sL⁻¹ * T ((i : ℕ) + 1)))) :=
  ⟨fun ℓ h1 h3 ↦ corollary23_a_whole two_ne_zero K' ℓ h1 h3, corollary23_b K', corollary23_c K'⟩

end MockTheta.K2C23
