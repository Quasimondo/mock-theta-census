module

public import MockTheta.Theorem147
import Mathlib.Tactic

/-!
# Lemma P143 (v153): the double sums for `a` and for `P − a`

With `P = 2k + 1`, `β = P − 2ℓ`, `b_β` of v150/v151 (`bβ`), `γ_n` (`γ`) and, in `K((s))`,
`𝒰(a) = Σ_{n≥1} γ_n·s^{n−a}·b_β(n + a)`, `𝒲(a) = 𝒰(a) − Q^{−a−1}·𝒰(−a − 2)`,
`c(m) = s^{−m}·b_β(m)` and
`w_c(n) = s^{−k−1}·Σ_{i=0}^{c}(s^{c−2i}·b_β(n + k − c + 2i) − s^{2i−c}·b_β(n − k − 2 − c + 2i))`.

`c(m)` has order `≥ 0` for every `m`, so it is a power series (`cβ`); `𝒲(a)` is the image of the
power series `Σ_n γ_n·(Qⁿc(a + n) + c(a − n))` (`Wβ_eq`), and parts (ii), (iii) are proved for
these power series.
-/

@[expose] public section

open Finset PowerSeries Filter
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## `c(m) = s^{−m}b_β(m)` -/

/-- `c(m) = s^{−m}·b_β(m)`, as a power series. -/
noncomputable def cβ (k ℓ : ℕ) (m : ℤ) : K⟦X⟧ :=
  if (m + 1) % (2 * k + 1) = ℓ ∨ (m + 1) % (2 * k + 1) = 2 * k + 1 - ℓ then
    ((m / (2 * k + 1)).negOnePow : K⟦X⟧) *
      X ^ (((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1 - m).toNat
  else 0

/-- The order bound of `c(m)`. -/
def gβ (k ℓ : ℕ) (m : ℤ) : ℕ := (((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1 - m).toNat

lemma X_pow_gβ_dvd (k ℓ : ℕ) (m : ℤ) : (X : K⟦X⟧) ^ gβ k ℓ m ∣ cβ k ℓ m := by
  rw [cβ, gβ]; split_ifs
  · exact dvd_mul_left _ _
  · exact dvd_zero _

lemma tendsto_gβ (k ℓ : ℕ) : Tendsto (gβ k ℓ) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-((b : ℤ) + 2) * (2 * k + 1) - ℓ ^ 2 - 2)
    (((b : ℤ) + 3) * (2 * k + 1) + ℓ ^ 2 + 2)).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, gβ] at hm
  have hP : (0 : ℤ) < 2 * k + 1 := by positivity
  have h1 : ((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) < b + m + 2 := by omega
  rw [Int.ediv_lt_iff_lt_mul hP] at h1
  rw [Set.mem_Icc]
  have hb : (0 : ℤ) ≤ b := by positivity
  have hl : (0 : ℤ) ≤ (ℓ : ℤ) ^ 2 := by positivity
  constructor
  · by_contra h
    push Not at h
    have hm1 : m + 1 < 0 := by nlinarith
    have hsq : -(m + 1) ≤ (m + 1) ^ 2 := by nlinarith
    have hmP : m * (2 * k + 1) < 0 := by nlinarith
    nlinarith
  · by_contra h
    push Not at h
    have hm0 : (0 : ℤ) < m := by nlinarith
    have hmm := mul_lt_mul_of_pos_left h hm0
    nlinarith

section facts

variable (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
include hℓ1 hℓ

lemma cβ_plus (t : ℤ) : (cβ k ℓ ((2 * k + 1) * t + ℓ - 1) : K⟦X⟧) =
    sx t (ebp k ℓ t - ((2 * k + 1) * t + ℓ - 1)) := by
  have hm : ((2 * k + 1) * t + ℓ - 1 + 1) % (2 * k + 1) = ℓ :=
    emod_of_eq t (by ring) (by omega) (by omega)
  simp only [cβ, hm, true_or, ↓reduceIte, sx]
  rw [ediv_of_eq t (c := (ℓ : ℤ) - 1) (by ring) (by omega) (by omega)]
  congr 3
  rw [ediv_of_eq ((2 * k + 1) * t ^ 2 + 2 * t * ℓ) (by ring) le_rfl (by omega), ebp]

lemma cβ_minus (t : ℤ) : (cβ k ℓ ((2 * k + 1) * t - ℓ - 1) : K⟦X⟧) =
    sx (t - 1) (ebm k ℓ t - ((2 * k + 1) * t - ℓ - 1)) := by
  have hm : ((2 * k + 1) * t - ℓ - 1 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ :=
    emod_of_eq (t - 1) (by ring) (by omega) (by omega)
  simp only [cβ, hm, or_true, ↓reduceIte, sx]
  rw [ediv_of_eq (t - 1) (c := 2 * k + 1 - ℓ - 1) (by ring) (by omega) (by omega)]
  congr 3
  rw [ediv_of_eq ((2 * k + 1) * t ^ 2 - 2 * t * ℓ) (by ring) le_rfl (by omega), ebm]

omit hℓ1 hℓ in
lemma cβ_off (m : ℤ) (h : ∀ t : ℤ, m ≠ (2 * k + 1) * t + ℓ - 1 ∧ m ≠ (2 * k + 1) * t - ℓ - 1) :
    (cβ k ℓ m : K⟦X⟧) = 0 := by
  rw [cβ, ite_eq_right_iff]
  have e := Int.mul_ediv_add_emod (m + 1) (2 * k + 1)
  rintro (h' | h')
  · exact absurd (by rw [h'] at e; linarith) (h ((m + 1) / (2 * k + 1))).1
  · exact absurd (by rw [h'] at e; linarith) (h ((m + 1) / (2 * k + 1) + 1)).2

omit hℓ1 hℓ in
/-- Every `m` lies on one of the two progressions or on neither. -/
lemma cases_m (m : ℤ) : (∃ t : ℤ, m = (2 * k + 1) * t + ℓ - 1) ∨
    (∃ t : ℤ, m = (2 * k + 1) * t - ℓ - 1) ∨
    (∀ t : ℤ, m ≠ (2 * k + 1) * t + ℓ - 1 ∧ m ≠ (2 * k + 1) * t - ℓ - 1) := by
  by_cases h1 : ∃ t : ℤ, m = (2 * k + 1) * t + ℓ - 1
  · exact Or.inl h1
  by_cases h2 : ∃ t : ℤ, m = (2 * k + 1) * t - ℓ - 1
  · exact Or.inr (Or.inl h2)
  push Not at h1 h2
  exact Or.inr (Or.inr fun t ↦ ⟨h1 t, h2 t⟩)

omit hℓ1 hℓ in
lemma 𝓛_sx {σ E : ℤ} (h : 0 ≤ E) : 𝓛 (sx σ E : K⟦X⟧) = (σ.negOnePow : K⸨X⸩) * sL ^ E := by
  rw [sx, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, ← zpow_natCast, Int.toNat_of_nonneg h]
  congr 1
  exact map_intCast _ _

lemma ebp_sub (t : ℤ) : 0 ≤ ebp k ℓ t - ((2 * k + 1) * t + ℓ - 1) := by
  rw [show ebp k ℓ t - ((2 * k + 1) * t + ℓ - 1) = t * ((2 * k + 1) * (t - 1) + 2 * ℓ) by
    rw [ebp]; ring]
  rcases le_or_gt t 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by nlinarith)
  · exact mul_nonneg h.le (by nlinarith)

lemma ebm_sub (t : ℤ) : 0 ≤ ebm k ℓ t - ((2 * k + 1) * t - ℓ - 1) := by
  rw [show ebm k ℓ t - ((2 * k + 1) * t - ℓ - 1) = (t - 1) * ((2 * k + 1) * t - 2 * ℓ) by
    rw [ebm]; ring]
  rcases le_or_gt t 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
  · exact mul_nonneg (by omega) (by nlinarith)

/-- `c(m) = s^{−m}·b_β(m)` in `K((s))`. -/
lemma 𝓛_cβ (m : ℤ) : 𝓛 (cβ k ℓ m) = sL ^ (-m) * 𝓛 (bβ k ℓ m) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rcases cases_m k ℓ m with ⟨t, rfl⟩ | ⟨t, rfl⟩ | h
  · rw [cβ_plus k ℓ hℓ1 hℓ, bβ_plus k ℓ hℓ1 hℓ, 𝓛_sx (ebp_sub k ℓ hℓ1 hℓ t),
      𝓛_sx ((abs_nonneg t).trans (ebp_ge k ℓ hℓ1 hℓ t)), mul_left_comm, ← zpow_add₀ hs]
    ring_nf
  · rw [cβ_minus k ℓ hℓ1 hℓ, bβ_minus k ℓ hℓ1 hℓ, 𝓛_sx (ebm_sub k ℓ hℓ1 hℓ t),
      𝓛_sx ((abs_nonneg t).trans (ebm_ge k ℓ hℓ1 hℓ t)), mul_left_comm, ← zpow_add₀ hs]
    ring_nf
  · simp only [cβ_off k ℓ m h, bβ_off k ℓ m h, map_zero, mul_zero]

omit hℓ1 hℓ in
lemma sx_neg_sub (t E : ℤ) : (sx (-t - 1) E : K⟦X⟧) = -sx t E := by
  rw [sx, sx, show -t - 1 = -(t + 1) by ring, Int.negOnePow_neg, Int.negOnePow_succ]
  push_cast; ring

/-- **(i)**, first statement: `b_β(−m − 2) = −b_β(m)`. -/
lemma bβ_neg (m : ℤ) : (bβ k ℓ (-m - 2) : K⟦X⟧) = -bβ k ℓ m := by
  rcases cases_m k ℓ m with ⟨t, rfl⟩ | ⟨t, rfl⟩ | h
  · rw [show -((2 * k + 1) * t + ℓ - 1) - 2 = (2 * k + 1) * (-t) - ℓ - 1 by ring,
      bβ_minus k ℓ hℓ1 hℓ, bβ_plus k ℓ hℓ1 hℓ, show ebm k ℓ (-t) = ebp k ℓ t by
        rw [ebm, ebp]; ring, sx_neg_sub]
  · rw [show -((2 * k + 1) * t - ℓ - 1) - 2 = (2 * k + 1) * (-t) + ℓ - 1 by ring,
      bβ_plus k ℓ hℓ1 hℓ, bβ_minus k ℓ hℓ1 hℓ, show ebp k ℓ (-t) = ebm k ℓ t by
        rw [ebm, ebp]; ring, show -t = -(t - 1) - 1 by ring, sx_neg_sub]
  · rw [bβ_off k ℓ m h, neg_zero]
    refine bβ_off k ℓ _ fun t ↦ ⟨fun h' ↦ (h (-t)).2 (by linear_combination -h'),
      fun h' ↦ (h (-t)).1 (by linear_combination -h')⟩

/-- **(i)**, second statement: `b_β(m + P) = −Q^{m+P/2+1}·b_β(m)`, in `K((s))`. -/
lemma bβ_shift (m : ℤ) :
    𝓛 (bβ k ℓ (m + (2 * k + 1))) = -(sL ^ (2 * m + (2 * k + 1) + 2) * 𝓛 (bβ k ℓ m)) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rcases cases_m k ℓ m with ⟨t, rfl⟩ | ⟨t, rfl⟩ | h
  · rw [show (2 * k + 1) * t + ℓ - 1 + (2 * k + 1) = (2 * k + 1) * (t + 1) + ℓ - 1 by ring,
      bβ_plus k ℓ hℓ1 hℓ, bβ_plus k ℓ hℓ1 hℓ,
      𝓛_sx ((abs_nonneg _).trans (ebp_ge k ℓ hℓ1 hℓ _)),
      𝓛_sx ((abs_nonneg _).trans (ebp_ge k ℓ hℓ1 hℓ _)), Int.negOnePow_succ, mul_left_comm,
      ← zpow_add₀ hs, ebp, ebp]
    push_cast; ring_nf
  · rw [show (2 * k + 1) * t - ℓ - 1 + (2 * k + 1) = (2 * k + 1) * (t + 1) - ℓ - 1 by ring,
      bβ_minus k ℓ hℓ1 hℓ, bβ_minus k ℓ hℓ1 hℓ,
      𝓛_sx ((abs_nonneg _).trans (ebm_ge k ℓ hℓ1 hℓ _)),
      𝓛_sx ((abs_nonneg _).trans (ebm_ge k ℓ hℓ1 hℓ _)), show t + 1 - 1 = t - 1 + 1 by ring,
      Int.negOnePow_succ, mul_left_comm, ← zpow_add₀ hs, ebm, ebm]
    push_cast; ring_nf
  · rw [bβ_off k ℓ m h, bβ_off k ℓ _ fun t ↦
      ⟨fun h' ↦ (h (t - 1)).1 (by linear_combination h'),
        fun h' ↦ (h (t - 1)).2 (by linear_combination h')⟩]
    simp

/-- **(i)**, third statement: `c(P − 2 − m) = c(m)`. -/
lemma cβ_symm (m : ℤ) : (cβ k ℓ (2 * k + 1 - 2 - m) : K⟦X⟧) = cβ k ℓ m := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rw [𝓛_cβ k ℓ hℓ1 hℓ, 𝓛_cβ k ℓ hℓ1 hℓ, show (2 * k + 1 - 2 - m : ℤ) = (-m - 2) + (2 * k + 1) by
    ring, bβ_shift k ℓ hℓ1 hℓ, bβ_neg k ℓ hℓ1 hℓ, map_neg]
  simp only [mul_neg, neg_neg, ← mul_assoc, ← zpow_add₀ hs]
  congr 2
  ring

omit hℓ1 in
/-- **(i)**, fourth statement: for `0 ≤ m ≤ P − 2`, `c(m) = 1` if `m = ℓ − 1` or
`m = P − ℓ − 1`, and `0` otherwise. -/
lemma cβ_small {m : ℤ} (h0 : 0 ≤ m) (h1 : m ≤ 2 * k - 1) :
    (cβ k ℓ m : K⟦X⟧) = if m = ℓ - 1 ∨ m = 2 * k - ℓ then 1 else 0 := by
  have hm : (m + 1) % (2 * k + 1) = m + 1 := emod_of_eq 0 (by ring) (by omega) (by omega)
  have hd : m / (2 * k + 1) = 0 := ediv_of_eq 0 (by ring) h0 (by omega)
  rw [cβ, hm, hd]
  by_cases hc : m = ℓ - 1 ∨ m = 2 * k - ℓ
  · have hc' : m + 1 = ℓ ∨ m + 1 = 2 * k + 1 - ℓ := by omega
    have he : ((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1 - m = 0 := by
      rcases hc with rfl | rfl
      · rw [show ((ℓ : ℤ) - 1 + 1) ^ 2 - (ℓ : ℤ) ^ 2 = 0 by ring, Int.zero_ediv]; ring
      · rw [ediv_of_eq (c := 0) (2 * k + 1 - 2 * ℓ) (by ring) le_rfl (by omega)]; ring
    simp only [hc, hc', he, ↓reduceIte, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_mul, Int.toNat_zero, pow_zero]
  · have hc' : ¬ (m + 1 = ℓ ∨ m + 1 = 2 * k + 1 - ℓ) := by omega
    simp only [hc, hc', ↓reduceIte]

end facts

/-! ## `γ_n` -/

lemma γ_zero : (γ 0 : K⟦X⟧) = 0 := by simp [γ]

lemma γ_one : (γ 1 : K⟦X⟧) = 1 := by simp [γ]

/-- `γ_{n+2} = Qⁿγ_n + 2`. -/
lemma γ_rec (n : ℕ) : (γ (n + 2) : K⟦X⟧) = X ^ (2 * n) * γ n + 2 := by
  rw [γ, sum_range_succ, sum_range_succ', γ, mul_sum]
  have e : ∀ j ∈ range n, (X : K⟦X⟧) ^ (2 * ((j + 1) * (n + 2 - 1 - (j + 1)))) =
      X ^ (2 * n) * X ^ (2 * (j * (n - 1 - j))) := fun j hj ↦ by
    have := mem_range.mp hj
    rw [← pow_add]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
    rw [show j + 1 + d + 2 - 1 - (j + 1) = d + 1 by omega, show j + 1 + d - 1 - j = d by omega]
    ring
  rw [sum_congr rfl e]
  simp only [zero_mul, mul_zero, pow_zero, show n + 2 - 1 - (n + 1) = 0 by omega]
  ring

/-! ## The sums `𝒰(a)`, `𝒲(a)`, `w_c(n)` -/

/-- `𝒰(a) = Σ_{n≥1} γ_n·s^{n−a}·b_β(n + a)` (the term `n = 0` vanishes, `γ_0 = 0`). -/
noncomputable def Uβ (k ℓ : ℕ) (a : ℤ) : K⸨X⸩ :=
  ∑' n : ℕ, 𝓛 (γ n) * sL ^ ((n : ℤ) - a) * 𝓛 (bβ k ℓ (n + a))

/-- `𝒲(a) = 𝒰(a) − Q^{−a−1}·𝒰(−a − 2)`. -/
noncomputable def Wβ (k ℓ : ℕ) (a : ℤ) : K⸨X⸩ :=
  Uβ k ℓ a - sL ^ (-2 * a - 2) * Uβ k ℓ (-a - 2)

/-- `w_c(n) = s^{−k−1}·Σ_{i=0}^{c}(s^{c−2i}·b_β(n + k − c + 2i) −
s^{2i−c}·b_β(n − k − 2 − c + 2i))`. -/
noncomputable def wβ (k ℓ c : ℕ) (n : ℤ) : K⸨X⸩ :=
  sL ^ (-(k : ℤ) - 1) * ∑ i ∈ range (c + 1),
    (sL ^ ((c : ℤ) - 2 * i) * 𝓛 (bβ k ℓ (n + k - c + 2 * i)) -
      sL ^ (2 * (i : ℤ) - c) * 𝓛 (bβ k ℓ (n - k - 2 - c + 2 * i)))

/-- The power series `Σ_n γ_n·(Qⁿc(a + n) + c(a − n))`, whose image is `𝒲(a)`. -/
noncomputable def WA (k ℓ : ℕ) (a : ℤ) : K⟦X⟧ :=
  ∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (a + n) + cβ k ℓ (a - n))

lemma tendsto_nat_cofinite : Tendsto (fun n : ℕ ↦ n) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]; exact tendsto_id

lemma summable_cβ (k ℓ : ℕ) {e : ℕ → ℤ} (he : Function.Injective e) (p : ℕ → K⟦X⟧) :
    Summable fun n ↦ p n * cβ k ℓ (e n) :=
  summable_of_dvd' ((tendsto_gβ k ℓ).comp he.tendsto_cofinite) fun n ↦
    (X_pow_gβ_dvd k ℓ (e n)).trans (dvd_mul_left _ _)

lemma summable_X2 (f : ℕ → K⟦X⟧) : Summable fun n : ℕ ↦ X ^ (2 * n) * f n :=
  summable_of_dvd' tendsto_nat_cofinite fun n ↦
    (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

lemma inj_add (a : ℤ) : Function.Injective fun n : ℕ ↦ a + n := fun _ _ h ↦ by simpa using h

lemma inj_sub (a : ℤ) : Function.Injective fun n : ℕ ↦ a - n := fun _ _ h ↦ by simpa using h

lemma summable_WA (k ℓ : ℕ) (a : ℤ) :
    Summable fun n : ℕ ↦ (γ n * (X ^ (2 * n) * cβ k ℓ (a + n) + cβ k ℓ (a - n)) : K⟦X⟧) := by
  have h1 := summable_X2 (K := K) fun n ↦ γ n * cβ k ℓ (a + n)
  have h2 := summable_cβ (K := K) k ℓ (inj_sub a) fun n ↦ γ n
  convert h1.add h2 using 2 with n
  ring

section sums

variable (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
include hℓ1 hℓ

lemma 𝓛_bβ (m : ℤ) : 𝓛 (bβ k ℓ m) = sL ^ m * 𝓛 (cβ k ℓ m) := by
  rw [𝓛_cβ k ℓ hℓ1 hℓ, ← mul_assoc, ← zpow_add₀ sL_ne_zero, add_neg_cancel, zpow_zero, one_mul]

lemma term_U (a : ℤ) (n : ℕ) : 𝓛 (γ n * (X ^ (2 * n) * cβ k ℓ (a + n))) =
    𝓛 (γ n) * sL ^ ((n : ℤ) - a) * 𝓛 (bβ k ℓ (n + a)) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rw [𝓛_bβ k ℓ hℓ1 hℓ, add_comm (n : ℤ) a, map_mul, map_mul, map_pow,
    show (𝓛 X : K⸨X⸩) = sL from rfl]
  simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_natCast]
  field_simp
  ring

lemma hasSum_Uβ (a : ℤ) : HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ ((n : ℤ) - a) *
    𝓛 (bβ k ℓ (n + a))) (Uβ k ℓ a) := by
  have hs : Summable fun n : ℕ ↦ (γ n * (X ^ (2 * n) * cβ k ℓ (a + n)) : K⟦X⟧) := by
    convert summable_X2 (K := K) (fun n ↦ γ n * cβ k ℓ (a + n)) using 2 with n; ring
  have h := hasSum_coe hs.hasSum
  simp only [term_U k ℓ hℓ1 hℓ] at h
  rw [Uβ]; exact h.summable.hasSum

/-- `𝒲(a)` is the image of `Σ_n γ_n·(Qⁿc(a + n) + c(a − n))`. -/
lemma Wβ_eq (a : ℤ) : Wβ k ℓ a = 𝓛 (WA k ℓ a) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have h1 := hasSum_Uβ (K := K) k ℓ hℓ1 hℓ a
  have h2 := (hasSum_Uβ (K := K) k ℓ hℓ1 hℓ (-a - 2)).mul_left (sL ^ (-2 * a - 2))
  have hW := hasSum_coe (summable_WA (K := K) k ℓ a).hasSum
  refine (h1.sub h2).unique (hW.congr_fun fun n ↦ ?_)
  rw [mul_add, map_add, term_U k ℓ hℓ1 hℓ, map_mul,
    show (n : ℤ) + (-a - 2) = -(a - n) - 2 by ring, bβ_neg k ℓ hℓ1 hℓ, map_neg,
    𝓛_bβ k ℓ hℓ1 hℓ (a - n)]
  simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_neg, zpow_natCast, two_mul, neg_add, neg_mul]
  field_simp
  ring

/-- Lemma P134 (v150) with the double sum over `a, b ≥ 0` grouped by `n = a + b + 1`. -/
lemma hasSum_P134γ (h2 : (2 : K) ≠ 0) (j : ℕ) (hj : j ≤ k) :
    HasSum (fun n : ℕ ↦ γ n * X ^ n * (bβ k ℓ (n + j) - bβ k ℓ (n - j - 2)))
      (2 * X ^ j * NminusG k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) : K⟦X⟧) := by
  have h := lemmaP134 (K := K) k j ℓ hj hℓ1 hℓ h2
  set D : ℕ → K⟦X⟧ := fun n ↦ bβ k ℓ ((n : ℤ) + j) - bβ k ℓ ((n : ℤ) - j - 2) with hD
  set F : ℕ × ℕ → K⟦X⟧ := fun q ↦ (X : K⟦X⟧) ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) *
    (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j) - bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2)) with hF
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  have hg := h'.sigma fun n ↦ hasSum_fintype _
  have hG : ∀ n : ℕ, ∑ c : antidiagonal n, F c = γ (n + 1) * X ^ (n + 1) * D (n + 1) :=
    fun n ↦ by
    rw [sum_coe_sort (antidiagonal n) F]
    have e : ∀ q ∈ antidiagonal n, F q = X ^ (2 * q.1 * q.2) * (X ^ (n + 1) * D (n + 1)) := by
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      simp only [hF, hD]
      rw [show q.1 + q.2 + 1 = n + 1 by omega, show (q.1 : ℤ) + q.2 + 1 = ((n + 1 : ℕ) : ℤ) by
        push_cast; omega, pow_add]
      ring
    rw [sum_congr rfl e, ← sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ (X : K⟦X⟧) ^ (2 * p * q)) n, γ, mul_assoc]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 - 1 - i = n - i by omega, mul_assoc]
  have hg' : HasSum (fun n : ℕ ↦ γ (n + 1) * X ^ (n + 1) * D (n + 1))
      (2 * X ^ j * NminusG k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ)) := by
    convert hg using 2 with n
    rw [← hG n]
    rfl
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [sum_range_one, γ_zero, zero_mul, zero_mul, sub_zero]
  exact hg'

/-- **Lemma P143 (ii)**: `𝒲(a) = 2·𝒩⁻_{(P−2a,β)}` for `0 ≤ a ≤ k`. -/
lemma Wβ_N (h2 : (2 : K) ≠ 0) (a : ℕ) (ha : a ≤ k) :
    Wβ k ℓ a = 2 * 𝓛 (NminusG k (2 * k + 1 - 2 * a) (2 * k + 1 - 2 * ℓ)) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have h := hasSum_coe (hasSum_P134γ k ℓ hℓ1 hℓ h2 a ha)
  have hW := (hasSum_coe (summable_WA (K := K) k ℓ a).hasSum).mul_left (sL ^ (a : ℤ))
  have e := h.unique (hW.congr_fun fun n ↦ ?_)
  · rw [Wβ_eq k ℓ hℓ1 hℓ]
    rw [map_mul, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_ofNat] at e
    have hsa : (sL : K⸨X⸩) ^ (a : ℤ) ≠ 0 := zpow_ne_zero _ hs
    rw [zpow_natCast] at e hsa
    apply mul_left_cancel₀ hsa
    rw [WA, ← e]
    ring
  · rw [map_mul, map_mul, map_sub, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_mul, map_add,
      map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl,
      show ((n : ℤ) - a - 2) = -((a : ℤ) - n) - 2 by ring, bβ_neg k ℓ hℓ1 hℓ, map_neg,
      𝓛_bβ k ℓ hℓ1 hℓ, 𝓛_bβ k ℓ hℓ1 hℓ, add_comm (n : ℤ) a]
    simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_natCast]
    field_simp
    ring

omit hℓ1 hℓ in
/-- `Σ_{i<N} [a + i = T] = [a ≤ T < a + N]`. -/
lemma sum_ite_add (a N T : ℕ) :
    ∑ i ∈ range N, (if a + i = T then (1 : K⟦X⟧) else 0) = if a ≤ T ∧ T < a + N then 1 else 0 := by
  split_ifs with h
  · rw [sum_eq_single (T - a)]
    · simp only [show a + (T - a) = T by omega, ↓reduceIte]
    · intro b _ hb
      simp only [show ¬ (a + b = T) by omega, ↓reduceIte]
    · intro hn; exact absurd (mem_range.2 (by omega)) hn
  · exact sum_eq_zero fun i hi ↦ by
      have := mem_range.1 hi
      simp only [show ¬ (a + i = T) by omega, ↓reduceIte]

omit hℓ1 in
/-- `Σ_{i<P−2a} c(a + i) = [ℓ ≥ a + 1] + [ℓ ≥ a]` for `1 ≤ a ≤ k`. -/
lemma sum_cβ_window (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ k) :
    ∑ i ∈ range (2 * k + 1 - 2 * a), (cβ k ℓ ((a : ℤ) + i) : K⟦X⟧) =
      (if a + 1 ≤ ℓ then 1 else 0) + (if a ≤ ℓ then 1 else 0) := by
  have e : ∀ i ∈ range (2 * k + 1 - 2 * a), (cβ k ℓ ((a : ℤ) + i) : K⟦X⟧) =
      (if a + i = ℓ - 1 then 1 else 0) + (if a + i = 2 * k - ℓ then 1 else 0) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [cβ_small k ℓ hℓ (by positivity) (by omega)]
    split_ifs <;> first | (exfalso; omega) | simp
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_add, sum_ite_add]
  congr 1
  · simp only [show (a ≤ ℓ - 1 ∧ ℓ - 1 < a + (2 * k + 1 - 2 * a)) = (a + 1 ≤ ℓ) from
      propext (by omega)]
  · simp only [show (a ≤ 2 * k - ℓ ∧ 2 * k - ℓ < a + (2 * k + 1 - 2 * a)) = (a ≤ ℓ) from
      propext (by omega)]

/-- **Lemma P143 (iii)**, for the power series `𝒲`: for `1 ≤ a ≤ k`,
`𝒲(P − a) = 𝒲(a) + 2·([ℓ ≥ a + 1] + [ℓ ≥ a])`. -/
lemma WA_refl (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ k) :
    (WA k ℓ (2 * k + 1 - a : ℤ) : K⟦X⟧) =
      WA k ℓ (a : ℤ) + 2 * ((if a + 1 ≤ ℓ then 1 else 0) + (if a ≤ ℓ then 1 else 0)) := by
  set A : ℤ := (a : ℤ) with hA
  have inj : ∀ d : ℤ, Function.Injective fun n : ℕ ↦ A + n + d := fun d x y h ↦ by simpa using h
  have inj' : ∀ d : ℤ, Function.Injective fun n : ℕ ↦ A - n + d := fun d x y h ↦ by simpa using h
  have sA1 : Summable fun n : ℕ ↦ (γ n * (X ^ (2 * n) * cβ k ℓ (A + n)) : K⟦X⟧) := by
    convert summable_X2 (K := K) (fun n ↦ γ n * cβ k ℓ (A + n)) using 2 with n; ring
  have sA2 : Summable fun n : ℕ ↦ (γ n * cβ k ℓ (A - n) : K⟦X⟧) :=
    summable_cβ k ℓ (inj_sub A) _
  have sB1 : Summable fun n : ℕ ↦ (γ n * cβ k ℓ (A + n + -2) : K⟦X⟧) :=
    summable_cβ k ℓ (inj (-2)) _
  have sB2 : Summable fun n : ℕ ↦ (γ n * (X ^ (2 * n) * cβ k ℓ (A - n + -2)) : K⟦X⟧) := by
    convert summable_X2 (K := K) (fun n ↦ γ n * cβ k ℓ (A - n + -2)) using 2 with n; ring
  have sC1 : Summable fun n : ℕ ↦ (cβ k ℓ (A + n) : K⟦X⟧) := by
    simpa using summable_cβ (K := K) k ℓ (inj_add A) fun _ ↦ 1
  have sC2 : Summable fun n : ℕ ↦ (cβ k ℓ (A - n + -2) : K⟦X⟧) := by
    simpa using summable_cβ (K := K) k ℓ (inj' (-2)) fun _ ↦ 1
  -- the two sides
  have hWa : (WA k ℓ A : K⟦X⟧) = (∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A + n))) +
      ∑' n : ℕ, γ n * cβ k ℓ (A - n) := by
    rw [WA, ← sA1.tsum_add sA2]; congr 1; funext n; ring
  have hWP : (WA k ℓ (2 * k + 1 - A) : K⟦X⟧) =
      (∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A - n + -2))) +
        ∑' n : ℕ, γ n * cβ k ℓ (A + n + -2) := by
    rw [WA, ← sB2.tsum_add sB1]; congr 1; funext n
    rw [show (2 * k + 1 - A) + n = 2 * k + 1 - 2 - (A - n + -2) by ring, cβ_symm k ℓ hℓ1 hℓ,
      show (2 * k + 1 - A) - n = 2 * k + 1 - 2 - (A + n + -2) by ring, cβ_symm k ℓ hℓ1 hℓ]
    ring
  -- the shift by two in `Σ γ_n c(a + n − 2)`
  have hB1 : ∑' n : ℕ, (γ n * cβ k ℓ (A + n + -2) : K⟦X⟧) = cβ k ℓ (A - 1) +
      ∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A + n)) + 2 * ∑' n : ℕ, cβ k ℓ (A + n) := by
    have h := (hasSum_nat_add_iff' 2).2 sB1.hasSum
    have h' : HasSum (fun n : ℕ ↦ (γ (n + 2) * cβ k ℓ (A + ((n + 2 : ℕ) : ℤ) + -2) : K⟦X⟧))
        (∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A + n)) + 2 * ∑' n : ℕ, cβ k ℓ (A + n)) := by
      convert sA1.hasSum.add (sC1.hasSum.mul_left 2) using 1
      funext n
      rw [γ_rec, show A + ((n + 2 : ℕ) : ℤ) + -2 = A + n by push_cast; ring]
      ring
    have e := h.unique h'
    simp only [sum_range_succ, sum_range_zero, zero_add, γ_zero, γ_one, zero_mul, one_mul,
      Nat.cast_zero, Nat.cast_one] at e
    rw [show A + 1 + -2 = A - 1 by ring] at e
    linear_combination e
  -- the shift by two in `Σ γ_n c(a − n)`
  have hA2 : ∑' n : ℕ, (γ n * cβ k ℓ (A - n) : K⟦X⟧) = cβ k ℓ (A - 1) +
      ∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A - n + -2)) + 2 * ∑' n : ℕ, cβ k ℓ (A - n + -2) := by
    have h := (hasSum_nat_add_iff' 2).2 sA2.hasSum
    have h' : HasSum (fun n : ℕ ↦ (γ (n + 2) * cβ k ℓ (A - ((n + 2 : ℕ) : ℤ)) : K⟦X⟧))
        (∑' n : ℕ, γ n * (X ^ (2 * n) * cβ k ℓ (A - n + -2)) +
          2 * ∑' n : ℕ, cβ k ℓ (A - n + -2)) := by
      convert sB2.hasSum.add (sC2.hasSum.mul_left 2) using 1
      funext n
      rw [γ_rec, show A - ((n + 2 : ℕ) : ℤ) = A - n + -2 by push_cast; ring]
      ring
    have e := h.unique h'
    simp only [sum_range_succ, sum_range_zero, zero_add, γ_zero, γ_one, zero_mul, one_mul,
      Nat.cast_zero, Nat.cast_one] at e
    linear_combination e
  -- `Σ_n c(a − n − 2) = Σ_n c(P − a + n)`
  have hC : ∑' n : ℕ, (cβ k ℓ (A - n + -2) : K⟦X⟧) = ∑' n : ℕ, (cβ k ℓ (A + n) : K⟦X⟧) -
      ∑ i ∈ range (2 * k + 1 - 2 * a), cβ k ℓ (A + i) := by
    have h := (hasSum_nat_add_iff' (2 * k + 1 - 2 * a)).2 sC1.hasSum
    refine (sC2.hasSum.congr_fun fun n ↦ ?_).unique h
    rw [← cβ_symm k ℓ hℓ1 hℓ]
    congr 1
    rw [hA]
    push_cast [show 2 * a ≤ 2 * k + 1 by omega]
    ring
  rw [hWa, hWP, hB1, hA2, hC, sum_cβ_window k ℓ hℓ a ha1 ha]
  ring

/-- **Lemma P143 (iii)**: for `1 ≤ a ≤ k`, `𝒲(P − a) = 𝒲(a) + 2·([ℓ ≥ a + 1] + [ℓ ≥ a])`. -/
lemma Wβ_refl (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ k) :
    (Wβ k ℓ (2 * k + 1 - a : ℤ) : K⸨X⸩) =
      Wβ k ℓ (a : ℤ) + 2 * ((if a + 1 ≤ ℓ then 1 else 0) + (if a ≤ ℓ then 1 else 0)) := by
  rw [Wβ_eq k ℓ hℓ1 hℓ, Wβ_eq k ℓ hℓ1 hℓ, WA_refl k ℓ hℓ1 hℓ a ha1 ha]
  simp only [map_add, map_mul, map_ofNat]
  split_ifs <;> simp

/-- **Lemma P143 (iv)**, first statement: for every `c`,
`Σ_{n≥1} γ_n·sⁿ·w_c(n) = s⁻¹·Σ_{i=0}^{c} 𝒲(k − c + 2i)` (the term `n = 0` vanishes). -/
lemma hasSum_wβ (c : ℕ) : HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n)
    ((sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (c + 1), Wβ k ℓ ((k : ℤ) - c + 2 * i)) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have H := hasSum_sum (s := range (c + 1)) fun i _ ↦
    ((hasSum_Uβ (K := K) k ℓ hℓ1 hℓ ((k : ℤ) - c + 2 * i)).mul_left sL⁻¹).sub
      ((hasSum_Uβ (K := K) k ℓ hℓ1 hℓ (-((k : ℤ) + c - 2 * i) - 2)).mul_left
        (sL⁻¹ * sL ^ (-2 * ((k : ℤ) + c - 2 * i) - 2)))
  convert H using 1
  · funext n
    rw [wβ, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show (n : ℤ) + ((k : ℤ) - c + 2 * i) = n + k - c + 2 * i by ring,
      show (n : ℤ) + (-((k : ℤ) + c - 2 * i) - 2) = n - k - 2 - c + 2 * i by ring,
      show -2 * ((k : ℤ) + c - 2 * i) - 2 = i + i + i + i - k - k - c - c - 2 by ring,
      show (n : ℤ) - (-((k : ℤ) + c - 2 * i) - 2) = n + k + c - i - i + 2 by ring,
      show (n : ℤ) - ((k : ℤ) - c + 2 * i) = n - k + c - i - i by ring,
      show (c : ℤ) - 2 * i = c - i - i by ring, show 2 * (i : ℤ) - c = i + i - c by ring]
    simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_neg, zpow_natCast, zpow_ofNat]
    field_simp
  · rw [mul_sum]
    simp only [Wβ, mul_sub, sum_sub_distrib]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [show (((c + 1 - 1 - i : ℕ) : ℤ)) = c - i by push_cast [show i ≤ c by omega]; ring]
    rw [show -2 * ((k : ℤ) - c + 2 * (c - i)) - 2 = -2 * ((k : ℤ) + c - 2 * i) - 2 by ring,
      show -((k : ℤ) - c + 2 * (c - i)) - 2 = -((k : ℤ) + c - 2 * i) - 2 by ring]
    ring

omit hℓ1 hℓ in
/-- `Σ_{i≤c} [2i = t] = [0 ≤ t ≤ 2c, t even]`. -/
lemma sum_ite_two (c : ℕ) (t : ℤ) :
    ∑ i ∈ range (c + 1), (if 2 * (i : ℤ) = t then (1 : K⟦X⟧) else 0) =
      if 0 ≤ t ∧ t ≤ 2 * c ∧ t % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · rw [sum_eq_single (t / 2).toNat]
    · simp only [show 2 * (((t / 2).toNat : ℕ) : ℤ) = t by omega, ↓reduceIte]
    · intro b _ hb
      simp only [show ¬ (2 * (b : ℤ) = t) by omega, ↓reduceIte]
    · intro hn; exact absurd (mem_range.2 (by omega)) hn
  · exact sum_eq_zero fun i hi ↦ by
      have := mem_range.1 hi
      simp only [show ¬ (2 * (i : ℤ) = t) by omega, ↓reduceIte]

/-- **Lemma P143 (iv)**, second statement: for `0 ≤ c ≤ k − 1`, `w_c(0) = 2s⁻¹·[c ≥ k − ℓ]`. -/
lemma wβ_zero (c : ℕ) (hc : c + 1 ≤ k) :
    wβ k ℓ c 0 = 2 * (sL : K⸨X⸩)⁻¹ * (if k - ℓ ≤ c then 1 else 0) := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have hsum : ∑ i ∈ range (c + 1), (cβ k ℓ ((k : ℤ) - c + 2 * i) : K⟦X⟧) =
      if k - ℓ ≤ c then 1 else 0 := by
    have e : ∀ i ∈ range (c + 1), (cβ k ℓ ((k : ℤ) - c + 2 * i) : K⟦X⟧) =
        (if 2 * (i : ℤ) = ℓ - 1 - k + c then 1 else 0) +
          (if 2 * (i : ℤ) = k - ℓ + c then 1 else 0) := by
      intro i hi
      have := mem_range.1 hi
      rw [cβ_small k ℓ hℓ (by omega) (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_two, sum_ite_two]
    split_ifs <;> first | (exfalso; omega) | simp
  have hneg : ∑ i ∈ range (c + 1), (sL : K⸨X⸩) ^ (2 * (i : ℤ) - c) *
      𝓛 (bβ k ℓ ((0 : ℤ) - k - 2 - c + 2 * i)) =
      -∑ i ∈ range (c + 1), sL ^ ((c : ℤ) - 2 * i) * 𝓛 (bβ k ℓ ((0 : ℤ) + k - c + 2 * i)) := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [show (((c + 1 - 1 - i : ℕ)) : ℤ) = c - i by push_cast [show i ≤ c by omega]; ring,
      show (0 : ℤ) - k - 2 - c + 2 * (c - i) = -((0 : ℤ) + k - c + 2 * i) - 2 by ring,
      bβ_neg k ℓ hℓ1 hℓ, map_neg, show 2 * ((c : ℤ) - i) - c = c - 2 * i by ring]
    ring
  have hterm : ∀ i ∈ range (c + 1), (sL : K⸨X⸩) ^ (-(k : ℤ) - 1) *
      (sL ^ ((c : ℤ) - 2 * i) * 𝓛 (bβ k ℓ ((0 : ℤ) + k - c + 2 * i))) =
      sL⁻¹ * 𝓛 (cβ k ℓ ((k : ℤ) - c + 2 * i)) := by
    intro i _
    rw [𝓛_bβ k ℓ hℓ1 hℓ, show (0 : ℤ) + k - c + 2 * i = k - c + 2 * i by ring, ← mul_assoc,
      ← mul_assoc, ← zpow_add₀ hs, ← zpow_add₀ hs,
      show -(k : ℤ) - 1 + (c - 2 * i) + (k - c + 2 * i) = -1 by ring, zpow_neg_one]
  rw [wβ, sum_sub_distrib, hneg, sub_neg_eq_add, ← two_mul, mul_left_comm, mul_sum,
    sum_congr rfl hterm, ← mul_sum, ← map_sum, hsum]
  split_ifs <;> simp

end sums

/-! ## The lemma -/

/-- **Lemma P143 (i)** (v153). `b_β(−m − 2) = −b_β(m)`, `b_β(m + P) = −Q^{m+P/2+1}·b_β(m)`,
`c(P − 2 − m) = c(m)`, and for `0 ≤ m ≤ P − 2`: `c(m) = 1` if `m = ℓ − 1` or `m = P − ℓ − 1`,
`c(m) = 0` otherwise.

Scope: `K` any field, `1 ≤ ℓ ≤ k`, `P = 2k + 1`; `b_β` as `bβ` (v150, in `K[[s]]`), the second
statement in `K((s))`. `c(m) = s^{−m}b_β(m)` is the power series `cβ` (its order is `≥ 0`), with
`c(m) = s^{−m}b_β(m)` as the first conjunct. Proved on the two progressions `m + 1 ≡ ±ℓ` (P136).

[formalises: v153 Lemma P143 (i)] -/
theorem lemmaP143_i (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    (∀ m : ℤ, 𝓛 (cβ k ℓ m) = sL ^ (-m) * 𝓛 (bβ k ℓ m)) ∧
    (∀ m : ℤ, (bβ k ℓ (-m - 2) : K⟦X⟧) = -bβ k ℓ m) ∧
    (∀ m : ℤ, 𝓛 (bβ k ℓ (m + (2 * k + 1))) = -(sL ^ (2 * m + (2 * k + 1) + 2) * 𝓛 (bβ k ℓ m))) ∧
    (∀ m : ℤ, (cβ k ℓ (2 * k + 1 - 2 - m) : K⟦X⟧) = cβ k ℓ m) ∧
    (∀ m : ℤ, 0 ≤ m → m ≤ 2 * k - 1 →
      (cβ k ℓ m : K⟦X⟧) = if m = ℓ - 1 ∨ m = 2 * k - ℓ then 1 else 0) :=
  ⟨𝓛_cβ k ℓ hℓ1 hℓ, bβ_neg k ℓ hℓ1 hℓ, bβ_shift k ℓ hℓ1 hℓ, cβ_symm k ℓ hℓ1 hℓ,
    fun _ h0 h1 ↦ cβ_small k ℓ hℓ h0 h1⟩

/-- **Lemma P143 (ii)** (v153). `𝒲(a) = 2·𝒩⁻_{(P−2a,β)}` for `0 ≤ a ≤ k`.

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ k`; `𝒰`, `𝒲` as `Uβ`, `Wβ` (the sum
over `n ≥ 1` as a sum over `n ≥ 0`, the term `n = 0` being `0`), `𝒩⁻` as `NminusG` (Lemma P134).
From Lemma P134 with `j = a`, the double sum grouped by `n = a + b + 1` (`hasSum_P134γ`).

[formalises: v153 Lemma P143 (ii)] -/
theorem lemmaP143_ii (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a : ℕ)
    (ha : a ≤ k) : Wβ k ℓ a = 2 * 𝓛 (NminusG k (2 * k + 1 - 2 * a) (2 * k + 1 - 2 * ℓ)) :=
  Wβ_N k ℓ hℓ1 hℓ h2 a ha

/-- **Lemma P143 (iii)** (v153). For `1 ≤ a ≤ k`:
`𝒲(P − a) = 𝒲(a) + 2·([ℓ ≥ a + 1] + [ℓ ≥ a])`.

Scope: in `K((s))`, `K` any field, `1 ≤ ℓ ≤ k`; `𝒲` as `Wβ`. The proof is that of the text, on
the power series `Σ_n γ_n(Qⁿc(a + n) + c(a − n))` (`Wβ_eq`, `WA_refl`).

[formalises: v153 Lemma P143 (iii)] -/
theorem lemmaP143_iii (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ k) :
    (Wβ k ℓ (2 * k + 1 - a : ℤ) : K⸨X⸩) =
      Wβ k ℓ (a : ℤ) + 2 * ((if a + 1 ≤ ℓ then 1 else 0) + (if a ≤ ℓ then 1 else 0)) :=
  Wβ_refl k ℓ hℓ1 hℓ a ha1 ha

/-- **Lemma P143 (iv)** (v153). For every `c ≥ 0`:
`Σ_{n≥1} γ_n·sⁿ·w_c(n) = s⁻¹·Σ_{i=0}^{c} 𝒲(k − c + 2i)`; for `0 ≤ c ≤ k − 1`:
`w_c(0) = 2s⁻¹·[c ≥ k − ℓ]`.

Scope: in `K((s))`, `K` any field, `1 ≤ ℓ ≤ k`; `w_c` as `wβ`, the sum as `HasSum` over `n ≥ 0`
(the term `n = 0` is `0`). The first statement holds for every `c`, not only `c ≤ k`.

[formalises: v153 Lemma P143 (iv)] -/
theorem lemmaP143_iv (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    (∀ c : ℕ, HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n)
      ((sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (c + 1), Wβ k ℓ ((k : ℤ) - c + 2 * i))) ∧
    (∀ c : ℕ, c + 1 ≤ k → wβ k ℓ c 0 = 2 * (sL : K⸨X⸩)⁻¹ * (if k - ℓ ≤ c then 1 else 0)) :=
  ⟨hasSum_wβ k ℓ hℓ1 hℓ, wβ_zero k ℓ hℓ1 hℓ⟩

/-- **Lemma P143** (v153), all four parts.

Scope: as in `lemmaP143_i` to `lemmaP143_iv`: `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ k`.

[formalises: v153 Lemma P143] -/
theorem lemmaP143 (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    ((∀ m : ℤ, 𝓛 (cβ k ℓ m) = sL ^ (-m) * 𝓛 (bβ k ℓ m)) ∧
      (∀ m : ℤ, (bβ k ℓ (-m - 2) : K⟦X⟧) = -bβ k ℓ m) ∧
      (∀ m : ℤ, 𝓛 (bβ k ℓ (m + (2 * k + 1))) =
        -(sL ^ (2 * m + (2 * k + 1) + 2) * 𝓛 (bβ k ℓ m))) ∧
      (∀ m : ℤ, (cβ k ℓ (2 * k + 1 - 2 - m) : K⟦X⟧) = cβ k ℓ m) ∧
      (∀ m : ℤ, 0 ≤ m → m ≤ 2 * k - 1 →
        (cβ k ℓ m : K⟦X⟧) = if m = ℓ - 1 ∨ m = 2 * k - ℓ then 1 else 0)) ∧
    (∀ a : ℕ, a ≤ k → Wβ k ℓ a = 2 * 𝓛 (NminusG k (2 * k + 1 - 2 * a) (2 * k + 1 - 2 * ℓ))) ∧
    (∀ a : ℕ, 1 ≤ a → a ≤ k → (Wβ k ℓ (2 * k + 1 - a : ℤ) : K⸨X⸩) =
      Wβ k ℓ (a : ℤ) + 2 * ((if a + 1 ≤ ℓ then 1 else 0) + (if a ≤ ℓ then 1 else 0))) ∧
    ((∀ c : ℕ, HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n)
      ((sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (c + 1), Wβ k ℓ ((k : ℤ) - c + 2 * i))) ∧
    (∀ c : ℕ, c + 1 ≤ k → wβ k ℓ c 0 = 2 * (sL : K⸨X⸩)⁻¹ * (if k - ℓ ≤ c then 1 else 0))) :=
  ⟨lemmaP143_i k ℓ hℓ1 hℓ, lemmaP143_ii h2 k ℓ hℓ1 hℓ, lemmaP143_iii k ℓ hℓ1 hℓ,
    lemmaP143_iv k ℓ hℓ1 hℓ⟩

end MockTheta.V152
