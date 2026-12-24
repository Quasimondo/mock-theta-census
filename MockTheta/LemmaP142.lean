module

public import MockTheta.LemmaP141
public import MockTheta.LemmaP143
public import MockTheta.LemmaP135iv
import Mathlib.Tactic

/-!
# Lemma P142 (v153): the row sums with the raised index

(ii) `s^{−ρ}(ϑ_{ρ′} − ϑ_{−ρ′})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s)` with `ρ′ = k + 1 − ρ`,
coefficient by coefficient.

(iii) For every integer `n`:
`½Σ_ρ C_{ℓ,ρ}s^{−ρ}Σ_i E_i(s^{−(n+i)} − s^{n+i})a_{c,ρ′}(n + i) = w_c(n)`, where
`a_{c,ρ′}(N) = 2[z^N]U_c(ϑ_{ρ′} − ϑ_{−ρ′})`, so that the summand is `(s^{−N} − s^N)·[z^N]U_c(…)`.

(i) The sums over `κ` with `M″[U_cH_κ]` and `Σ(U_cH_κ)`, by Lemma P141 and Lemma P135 (iii),
(iv).

The proof of (iii) is coefficientwise: `E·Σ_ρ C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹B_β` (Lemma P136),
`E_{−i} = E_i`, the quasi-periodicity of the theta coefficients and (ii) replace the products at
`z/s` and `sz` of the text.
-/

@[expose] public section

open Finset PowerSeries Filter
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## Orders in `K((s))` -/

/-- `x = s^n·g` with `g` a power series: `ord x ≥ n`. -/
def OrdGe (x : K⸨X⸩) (n : ℤ) : Prop := ∃ g : K⟦X⟧, x = sL ^ n * 𝓛 g

lemma sL_eq : (𝓛 (X : K⟦X⟧)) = sL := rfl

lemma coe_X_pow (t : ℕ) : 𝓛 ((X : K⟦X⟧) ^ t) = (sL : K⸨X⸩) ^ (t : ℤ) := by
  rw [map_pow, sL_eq, zpow_natCast]

lemma OrdGe.mono {x : K⸨X⸩} {n m : ℤ} (h : OrdGe x n) (hm : m ≤ n) : OrdGe x m := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨X ^ (n - m).toNat * g, ?_⟩
  rw [map_mul, coe_X_pow, Int.toNat_of_nonneg (by omega), ← mul_assoc, ← zpow_add₀ sL_ne_zero]
  congr 2; ring

lemma OrdGe.add {x y : K⸨X⸩} {n : ℤ} (hx : OrdGe x n) (hy : OrdGe y n) : OrdGe (x + y) n := by
  obtain ⟨g, rfl⟩ := hx; obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add, mul_add]⟩

lemma OrdGe.neg {x : K⸨X⸩} {n : ℤ} (hx : OrdGe x n) : OrdGe (-x) n := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨-g, by rw [map_neg, mul_neg]⟩

lemma OrdGe.sub {x y : K⸨X⸩} {n : ℤ} (hx : OrdGe x n) (hy : OrdGe y n) : OrdGe (x - y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma OrdGe.mul {x y : K⸨X⸩} {n m : ℤ} (hx : OrdGe x n) (hy : OrdGe y m) :
    OrdGe (x * y) (n + m) := by
  obtain ⟨g, rfl⟩ := hx; obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ sL_ne_zero]; ring⟩

lemma ordGe_zero (n : ℤ) : OrdGe (0 : K⸨X⸩) n := ⟨0, by simp⟩

lemma ordGe_coe (g : K⟦X⟧) : OrdGe (𝓛 g) 0 := ⟨g, by simp⟩

lemma ordGe_coe_of_dvd {g : K⟦X⟧} {t : ℕ} (h : (X : K⟦X⟧) ^ t ∣ g) : OrdGe (𝓛 g) t := by
  obtain ⟨g', rfl⟩ := h
  exact ⟨g', by rw [map_mul, coe_X_pow]⟩

lemma ordGe_zpow (a : ℤ) : OrdGe ((sL : K⸨X⸩) ^ a) a := ⟨1, by simp⟩

lemma OrdGe.sum {α : Type*} {s : Finset α} {f : α → K⸨X⸩} {n : ℤ}
    (h : ∀ i ∈ s, OrdGe (f i) n) : OrdGe (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_zero n
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- A family whose orders tend to infinity is summable in `K((s))`. -/
lemma summable_of_ordGe {α : Type*} {f : α → K⸨X⸩} {φ : α → ℤ}
    (hφ : Tendsto φ cofinite atTop) (h : ∀ a, OrdGe (f a) (φ a)) : Summable f := by
  classical
  have hfin : {a | ¬ 0 ≤ φ a}.Finite := by
    have := hφ.eventually (eventually_ge_atTop 0)
    exact this
  set m : ℤ := -∑ a ∈ hfin.toFinset, |φ a|
  have hm : ∀ a, m ≤ φ a := by
    intro a
    by_cases ha : 0 ≤ φ a
    · have : 0 ≤ ∑ a ∈ hfin.toFinset, |φ a| := sum_nonneg fun _ _ ↦ abs_nonneg _
      omega
    · have hmem : a ∈ hfin.toFinset := by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ha
      have := single_le_sum (f := fun a ↦ |φ a|) (fun _ _ ↦ abs_nonneg _) hmem
      have := neg_abs_le (φ a)
      omega
  choose g hg using h
  set n : α → ℕ := fun a ↦ (φ a - m).toNat
  have hn : Tendsto n cofinite atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hφ (b + m)] with a ha
    simp only [n]; omega
  have hs : Summable fun a ↦ (X : K⟦X⟧) ^ n a * g a :=
    summable_of_dvd' hn fun a ↦ dvd_mul_right _ _
  refine ((hasSum_coe hs.hasSum).mul_left ((sL : K⸨X⸩) ^ m)).summable.congr fun a ↦ ?_
  rw [hg a, map_mul, coe_X_pow, ← mul_assoc, ← zpow_add₀ sL_ne_zero]
  simp only [n]
  rw [Int.toNat_of_nonneg (by have := hm a; omega)]
  congr 2; ring

/-! ## The coefficients of the theta series -/

/-- The coefficient of `z^M` in `ϑ_ρ`: `Q^{(k+1)j² − ρj}` if `M = ρ − 2(k+1)j`. -/
noncomputable def th (k : ℕ) (ρ M : ℤ) : K⟦X⟧ :=
  if (ρ - M) % (2 * (k + 1)) = 0 then X ^ (2 * (aE k ρ ((ρ - M) / (2 * (k + 1)))).toNat) else 0

lemma th_of (k : ℕ) (ρ M j : ℤ) (h : ρ - M = 2 * (k + 1) * j) :
    (th k ρ M : K⟦X⟧) = X ^ (2 * (aE k ρ j).toNat) := by
  have hP : (0 : ℤ) < 2 * (k + 1) := by positivity
  have h1 : (ρ - M) % (2 * (k + 1)) = 0 := by rw [h]; exact Int.mul_emod_right _ _
  have h2 : (ρ - M) / (2 * (k + 1)) = j := by rw [h]; exact Int.mul_ediv_cancel_left _ hP.ne'
  simp only [th, h1, h2, ↓reduceIte]

lemma th_none (k : ℕ) (ρ M : ℤ) (h : ∀ j : ℤ, ρ - M ≠ 2 * (k + 1) * j) :
    (th k ρ M : K⟦X⟧) = 0 := by
  rw [th]
  split_ifs with h1
  · exact absurd (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm (h _)
  · rfl

lemma th_cases (k : ℕ) (ρ M : ℤ) :
    (∃ j, ρ - M = 2 * (k + 1) * j ∧ (th k ρ M : K⟦X⟧) = X ^ (2 * (aE k ρ j).toNat)) ∨
      (th k ρ M : K⟦X⟧) = 0 := by
  by_cases h : ∃ j : ℤ, ρ - M = 2 * (k + 1) * j
  · obtain ⟨j, hj⟩ := h; exact Or.inl ⟨j, hj, th_of k ρ M j hj⟩
  · push Not at h; exact Or.inr (th_none k ρ M h)

lemma CT_ϑ_th (k : ℕ) (ρ M : ℤ) (hρ : |ρ| ≤ k) : CT (ϑ (K := K) k ρ * z (-M)) = th k ρ M := by
  have h := hasSum_CT ((hasSum_ϑ (K := K) k ρ hρ).mul_right (z (-M)))
  simp only [mul_assoc, ← z_add, CT_ι_mul_z] at h
  refine h.unique ?_
  rcases th_cases (K := K) k ρ M with ⟨j, hj, he⟩ | he
  · rw [he]
    convert hasSum_ite_eq j (X ^ (2 * (aE k ρ j).toNat) : K⟦X⟧) using 1
    funext j'
    by_cases hj' : j' = j
    · subst hj'; simp only [show ρ - 2 * ((k + 1) * j') + -M = 0 by linarith, ↓reduceIte]
    · simp only [hj', ↓reduceIte, ite_eq_right_iff]
      intro h0
      exfalso; apply hj'
      have : 2 * ((k : ℤ) + 1) * j' = 2 * (k + 1) * j := by linarith
      exact mul_left_cancel₀ (by positivity) this
  · rw [he]
    convert hasSum_zero using 1
    funext j
    simp only [ite_eq_right_iff]
    intro h0
    rw [th_of k ρ M j (by linarith)] at he
    exact absurd he (pow_ne_zero _ X_ne_zero)

lemma aE_toNat (k : ℕ) (ρ j : ℤ) (hρ : |ρ| ≤ k) : ((aE k ρ j).toNat : ℤ) = aE k ρ j :=
  Int.toNat_of_nonneg (le_trans (abs_nonneg j) (aE_nonneg k ρ j hρ))

lemma coe_th_of (k : ℕ) (ρ M j : ℤ) (hρ : |ρ| ≤ k) (h : ρ - M = 2 * (k + 1) * j) :
    𝓛 (th k ρ M) = (sL : K⸨X⸩) ^ (2 * aE k ρ j) := by
  rw [th_of k ρ M j h, coe_X_pow]; push_cast; rw [aE_toNat k ρ j hρ]

/-- `ϑ_ρ(1/z) = ϑ_{−ρ}(z)`. -/
lemma th_neg (k : ℕ) (ρ M : ℤ) : (th k (-ρ) (-M) : K⟦X⟧) = th k ρ M := by
  by_cases h : ∃ j : ℤ, ρ - M = 2 * (k + 1) * j
  · obtain ⟨j, hj⟩ := h
    rw [th_of k ρ M j hj, th_of k (-ρ) (-M) (-j) (by linarith)]
    congr 3; simp only [aE]; ring
  · push Not at h
    rw [th_none k ρ M h, th_none]
    intro j hj; exact h (-j) (by linarith)

/-- `ϑ_ρ(Qz) = Q^{−(k+1)}z^{−2(k+1)}ϑ_ρ(z)`, coefficientwise:
`[z^M]ϑ_ρ = Q^{M−k−1}·[z^{M−2(k+1)}]ϑ_ρ`. -/
lemma th_shift (k : ℕ) (ρ M : ℤ) (hρ : |ρ| ≤ k) :
    𝓛 (th k ρ M) = (sL : K⸨X⸩) ^ (2 * (M - k - 1)) * 𝓛 (th k ρ (M - 2 * (k + 1))) := by
  by_cases h : ∃ j : ℤ, ρ - M = 2 * (k + 1) * j
  · obtain ⟨j, hj⟩ := h
    rw [coe_th_of k ρ M j hρ hj, coe_th_of k ρ (M - 2 * (k + 1)) (j + 1) hρ (by linarith),
      ← zpow_add₀ sL_ne_zero]
    congr 1; simp only [aE]; linear_combination 2 * hj
  · push Not at h
    rw [th_none k ρ M h, th_none, map_zero, mul_zero]
    intro j hj; exact h (j - 1) (by linarith)

/-- Lemma P142 (ii), coefficientwise, first half:
`s^{−ρ}[z^M]ϑ_{ρ′} = s^{−M−k−1}[z^{M+k+1}]ϑ_{−ρ}`. -/
lemma th_prime1 (k : ℕ) (ρ M : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (sL : K⸨X⸩) ^ (-ρ) * 𝓛 (th k (k + 1 - ρ) M) =
      sL ^ (-(M + k + 1)) * 𝓛 (th k (-ρ) (M + k + 1)) := by
  have ha : |(k : ℤ) + 1 - ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have hb : |-ρ| ≤ k := by rw [abs_neg, abs_le]; constructor <;> omega
  by_cases h : ∃ i : ℤ, (k + 1 - ρ) - M = 2 * (k + 1) * i
  · obtain ⟨i, hi⟩ := h
    rw [coe_th_of k _ M i ha hi, coe_th_of k (-ρ) (M + k + 1) (i - 1) hb (by linarith),
      ← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]
    congr 1; simp only [aE]; linear_combination (-1 : ℤ) * hi
  · push Not at h
    rw [th_none k _ M h, th_none, map_zero, mul_zero, mul_zero]
    intro j hj; exact h (j + 1) (by linarith)

/-- Lemma P142 (ii), coefficientwise, second half:
`s^{−ρ}[z^M]ϑ_{−ρ′} = s^{−M−k−1}[z^{M+k+1}]ϑ_ρ`. -/
lemma th_prime2 (k : ℕ) (ρ M : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (sL : K⸨X⸩) ^ (-ρ) * 𝓛 (th k (-(k + 1 - ρ)) M) =
      sL ^ (-(M + k + 1)) * 𝓛 (th k ρ (M + k + 1)) := by
  have ha : |-((k : ℤ) + 1 - ρ)| ≤ k := by rw [abs_neg, abs_le]; constructor <;> omega
  have hb : |ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  by_cases h : ∃ i : ℤ, -(k + 1 - ρ) - M = 2 * (k + 1) * i
  · obtain ⟨i, hi⟩ := h
    rw [coe_th_of k _ M i ha hi, coe_th_of k ρ (M + k + 1) i hb (by linarith),
      ← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]
    congr 1; simp only [aE]; linear_combination (-1 : ℤ) * hi
  · push Not at h
    rw [th_none k _ M h, th_none, map_zero, mul_zero, mul_zero]
    intro j hj; exact h j (by linarith)

/-- `ord [z^M]ϑ_ρ ≥ |M| − 3k`. -/
lemma dvd_th (k : ℕ) (ρ M : ℤ) (hρ : |ρ| ≤ k) :
    (X : K⟦X⟧) ^ (|M| - 3 * k).toNat ∣ th k ρ M := by
  by_cases h : ∃ j : ℤ, ρ - M = 2 * (k + 1) * j
  · obtain ⟨j, hj⟩ := h
    rw [th_of k ρ M j hj]
    refine pow_dvd_pow _ ?_
    have hA : (k + 1) * j ^ 2 - k * |j| ≤ aE k ρ j := by
      have h1 : ρ * j ≤ k * |j| := by
        calc ρ * j ≤ |ρ * j| := le_abs_self _
          _ = |ρ| * |j| := abs_mul _ _
          _ ≤ k * |j| := mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
      rw [aE]; linarith
    have hM : |M| ≤ k + 2 * (k + 1) * |j| := by
      have e : M = ρ - 2 * (k + 1) * j := by linarith
      rw [e]
      have := abs_sub ρ (2 * (k + 1) * j)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (k + 1))] at this
      linarith
    have hq := quad_bound1 k |j| (abs_nonneg j)
    rw [← sq_abs j] at hA
    have := aE_toNat k ρ j hρ
    have : |M| - 3 * k ≤ 2 * aE k ρ j := by nlinarith
    omega
  · push Not at h
    rw [th_none k ρ M h]; exact dvd_zero _

/-! ## `E` and `Σ_ρ C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ})` -/

/-- `E_i`, the coefficient of `zⁱ` in `E(z)`. -/
noncomputable def Ec (i : ℤ) : K⟦X⟧ := CT (E * z (-i))

lemma gb_neg (κ : ℕ) (t : ℤ) : (gb κ (-t) : K⟦X⟧) = gb κ t := by
  simp only [gb, gbq, abs_neg]
  by_cases h : ((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ
  · have h' : ((κ : ℤ) + -t) % 2 = 0 ∧ |t| ≤ κ := ⟨by omega, h.2⟩
    simp only [h, h', and_self, ↓reduceIte]
    have hm : (((κ : ℤ) + -t) / 2).toNat = κ - (((κ : ℤ) + t) / 2).toNat := by
      rw [abs_le] at h; omega
    rw [hm, qChoose_symm (by rw [abs_le] at h; omega)]
  · have h' : ¬ (((κ : ℤ) + -t) % 2 = 0 ∧ |t| ≤ κ) := fun h' ↦ h ⟨by omega, h'.2⟩
    simp only [h, h', ↓reduceIte]

lemma hasSum_Ec (i : ℤ) : HasSum (fun n : ℕ ↦ Pinv n * X ^ n * gb n i) (Ec (K := K) i) := by
  have h := hasSum_CT ((hasSum_E (K := K)).mul_right (z (-i)))
  refine h.congr_fun fun n ↦ ?_
  rw [show (ι (Pinv n) * X ^ n * H n * z (-i) : ZR K) = ι (Pinv n * X ^ n) * (H n * z (-i)) by
    rw [map_mul, map_pow, ι_X]; ring, CT_ι_mul, CT_H_z]

lemma Ec_neg (i : ℤ) : (Ec (-i) : K⟦X⟧) = Ec i :=
  (hasSum_Ec (K := K) (-i)).unique ((hasSum_Ec i).congr_fun fun n ↦ by rw [gb_neg])

lemma dvd_Ec (i : ℤ) : (X : K⟦X⟧) ^ i.natAbs ∣ Ec i := dvd_of_isCone isCone_E i

/-- `𝒟 = Σ_ρ C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ})`. -/
noncomputable def Dsum (k ℓ : ℕ) : ZR K := ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * (ϑ k ρ - ϑ k (-ρ))

/-- The coefficient of `z^M` in `𝒟`. -/
noncomputable def dC (k ℓ : ℕ) (M : ℤ) : K⟦X⟧ :=
  ∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * (th k ρ M - th k (-ρ) M)

lemma abs_rho {k : ℕ} {ρ : ℕ} (hρ : ρ ∈ Icc 1 k) : |(ρ : ℤ)| ≤ k := by
  rw [mem_Icc] at hρ; rw [abs_of_nonneg (by omega)]; exact_mod_cast hρ.2

lemma abs_neg_rho {k : ℕ} {ρ : ℕ} (hρ : ρ ∈ Icc 1 k) : |-(ρ : ℤ)| ≤ k := by
  rw [abs_neg]; exact abs_rho hρ

lemma CT_Dsum (k ℓ : ℕ) (M : ℤ) : CT (Dsum (K := K) k ℓ * z (-M)) = dC k ℓ M := by
  rw [Dsum, dC, sum_mul, map_sum]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [mul_assoc, CT_ι_mul, sub_mul, map_sub, CT_ϑ_th k ρ M (abs_rho hρ),
    CT_ϑ_th k (-ρ) M (abs_neg_rho hρ)]

lemma z_sub_ne : (z (-1) - z 1 : ZR K) ≠ 0 := by
  intro h
  have := congrArg (fun f ↦ CT (f * z 1)) h
  simp only [sub_mul, ← z_add, map_sub, zero_mul, map_zero] at this
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, z_zero] at this
  have h0 := CT_ι_mul_z (K := K) 1 0
  have h2 := CT_ι_mul_z (K := K) 1 2
  rw [map_one, one_mul, z_zero] at h0
  rw [map_one, one_mul] at h2
  rw [h0, h2] at this
  simp at this

/-- `E·𝒟 = −z⁻¹B_β` (Lemma P136 with `r = 1`). -/
lemma E_Dsum (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    (E * Dsum k ℓ : ZR K) = -(z (-1) * Bβ k ℓ) := by
  have h := (lemmaP136 (K := K) k ℓ hℓ1 hℓ).2.2 1
  have e : ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * G k 1 ρ = (z (-1) - z 1) * (Dsum k ℓ : ZR K) := by
    rw [Dsum, mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by rw [G]; ring
  rw [e, show (z (1 - 1) - z (-1 - 1) : ZR K) = (z (-1) - z 1) * -z (-1) by
    rw [mul_neg, sub_mul, ← z_add, ← z_add]; norm_num] at h
  refine mul_left_cancel₀ (z_sub_ne (K := K)) ?_
  rw [← mul_assoc, mul_comm (z (-1) - z 1) E, mul_assoc, h]; ring

/-- `Σ_i E_i·d(M − i) = −b_β(−M − 1)`. -/
lemma hasSum_E_dC (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (M : ℤ) :
    HasSum (fun i : ℤ ↦ Ec i * dC k ℓ (M - i)) (-(bβ (K := K) k ℓ (-M - 1))) := by
  have h := hasSum_CT ((hasSum_fourier (E : ZR K)).mul_right (Dsum k ℓ * z (-M)))
  rw [← mul_assoc, E_Dsum k ℓ hℓ1 hℓ, neg_mul, map_neg,
    show (z (-1) * Bβ k ℓ * z (-M) : ZR K) = Bβ k ℓ * z (-M - 1) by
      rw [sub_eq_add_neg, z_add]; ring,
    CT_Bβ_z] at h
  refine h.congr_fun fun i ↦ ?_
  rw [show (ι (CT (E * z (-i))) * z i * (Dsum k ℓ * z (-M)) : ZR K) =
    ι (CT (E * z (-i))) * (Dsum k ℓ * z (-(M - i))) by
      rw [show -(M - i) = i + -M by ring, z_add]; ring, CT_ι_mul, CT_Dsum, Ec]

lemma dC_shift (k ℓ : ℕ) (M : ℤ) :
    𝓛 (dC k ℓ M) = (sL : K⸨X⸩) ^ (2 * (M - k - 1)) * 𝓛 (dC k ℓ (M - 2 * (k + 1))) := by
  rw [dC, dC, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [map_mul, map_mul, map_sub, map_sub, th_shift k ρ M (abs_rho hρ),
    th_shift k (-ρ) M (abs_neg_rho hρ)]
  ring

lemma dvd_dC (k ℓ : ℕ) (M : ℤ) : (X : K⟦X⟧) ^ (|M| - 3 * k).toNat ∣ dC k ℓ M :=
  dvd_sum fun ρ hρ ↦ dvd_mul_of_dvd_right
    (dvd_sub (dvd_th k ρ M (abs_rho hρ)) (dvd_th k (-ρ) M (abs_neg_rho hρ))) _

/-! ## Part (iii) -/

/-- `[z^N]U_c(ϑ_ρ − ϑ_{−ρ}) = Σ_{m=0}^{c} [z^{N−c+2m}](ϑ_ρ − ϑ_{−ρ})`. -/
noncomputable def ud (k c : ℕ) (ρ N : ℤ) : K⟦X⟧ :=
  ∑ m ∈ range (c + 1), (th k ρ (N - c + 2 * m) - th k (-ρ) (N - c + 2 * m))

/-- `Σ_ρ C_{ℓ,ρ}s^{−ρ}·½(s^{−N} − s^N)a_{c,ρ′}(N)`, with
`a_{c,ρ′}(N) = 2[z^N]U_c(ϑ_{ρ′} − ϑ_{−ρ′})`. -/
noncomputable def AC (k ℓ c : ℕ) (N : ℤ) : K⸨X⸩ :=
  ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
    ((sL ^ (-N) - sL ^ N) * 𝓛 (ud k c ((k : ℤ) + 1 - ρ) N)))

lemma AC_eq (k ℓ c : ℕ) (N : ℤ) : (AC k ℓ c N : K⸨X⸩) = ∑ m ∈ range (c + 1),
    -((sL ^ (-N) - sL ^ N) * (sL ^ (-(N + (k + 1 - c + 2 * m))) *
      𝓛 (dC k ℓ (N + (k + 1 - c + 2 * m))))) := by
  have key : ∀ ρ ∈ Icc 1 k, ∀ m : ℕ, (sL : K⸨X⸩) ^ (-(ρ : ℤ)) *
      𝓛 (th k ((k : ℤ) + 1 - ρ) (N - c + 2 * m) - th k (-((k : ℤ) + 1 - ρ)) (N - c + 2 * m)) =
      -(sL ^ (-(N + (k + 1 - c + 2 * m))) *
        𝓛 (th k ρ (N + (k + 1 - c + 2 * m)) - th k (-ρ) (N + (k + 1 - c + 2 * m)))) := by
    intro ρ hρ m
    rw [mem_Icc] at hρ
    have h1 := th_prime1 (K := K) k ρ (N - c + 2 * m) (by exact_mod_cast hρ.1)
      (by exact_mod_cast hρ.2)
    have h2 := th_prime2 (K := K) k ρ (N - c + 2 * m) (by exact_mod_cast hρ.1)
      (by exact_mod_cast hρ.2)
    rw [show N - c + 2 * m + k + 1 = N + (k + 1 - c + 2 * m) by ring] at h1 h2
    rw [map_sub, mul_sub, h1, h2, map_sub]; ring
  rw [AC]
  simp only [ud, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [dC, map_sum, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [show 𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(ρ : ℤ)) * ((sL ^ (-N) - sL ^ N) *
      𝓛 (th k ((k : ℤ) + 1 - ρ) (N - c + 2 * m) - th k (-((k : ℤ) + 1 - ρ)) (N - c + 2 * m)))) =
      𝓛 (Cm k ℓ ρ) * (sL ^ (-N) - sL ^ N) * ((sL : K⸨X⸩) ^ (-(ρ : ℤ)) *
      𝓛 (th k ((k : ℤ) + 1 - ρ) (N - c + 2 * m) - th k (-((k : ℤ) + 1 - ρ)) (N - c + 2 * m)))
      by ring, key ρ hρ m, map_mul]
  ring

/-- One `m`: the sum over `i` of `E_i·(s^{−N} − s^N)·s^{−N−e}·d(N + e)`, `N = n + i`. -/
lemma hasSum_m (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n e : ℤ) :
    HasSum (fun i : ℤ ↦ 𝓛 (Ec i) * -((sL ^ (-(n + i)) - sL ^ (n + i)) *
      (sL ^ (-(n + i + e)) * 𝓛 (dC k ℓ (n + i + e)))))
      ((sL : K⸨X⸩) ^ (e - 2 * k - 2) * 𝓛 (bβ k ℓ (2 * k + 1 - n - e)) -
        sL ^ (-e) * 𝓛 (bβ k ℓ (-n - e - 1))) := by
  have hs := sL_ne_zero (K := K)
  have hA : ∀ M : ℤ, HasSum (fun i : ℤ ↦ 𝓛 (Ec i * dC k ℓ (M + i)))
      (𝓛 (-(bβ (K := K) k ℓ (-M - 1)))) := fun M ↦ by
    have h := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_E_dC (K := K) k ℓ hℓ1 hℓ M)
    refine hasSum_coe (h.congr_fun fun i ↦ ?_)
    simp only [Function.comp_apply, Equiv.neg_apply, Ec_neg, sub_neg_eq_add]
  have A := (hA (n + e)).mul_left ((sL : K⸨X⸩) ^ (-e))
  have B := (hA (n + e - 2 * (k + 1))).mul_left ((sL : K⸨X⸩) ^ (e - 2 * k - 2))
  convert A.sub B using 1
  · funext i
    have hD := dC_shift (K := K) k ℓ (n + i + e)
    rw [show n + i + e - 2 * (k + 1) = n + e - 2 * (k + 1) + i by ring] at hD
    rw [show n + e + i = n + i + e by ring, map_mul, map_mul, hD]
    simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_neg, zpow_natCast, two_mul, zpow_one]
    field_simp
    ring
  · rw [map_neg, map_neg, show -(n + e - 2 * (k + 1)) - 1 = 2 * k + 1 - n - e by ring,
      show -(n + e) - 1 = -n - e - 1 by ring]
    ring

/-- **Lemma P142 (iii)**, coefficientwise:
`Σ_i E_i·Σ_ρ C_{ℓ,ρ}s^{−ρ}(s^{−(n+i)} − s^{n+i})[z^{n+i}]U_c(ϑ_{ρ′} − ϑ_{−ρ′}) = w_c(n)`. -/
lemma hasSum_AC (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) (n : ℤ) :
    HasSum (fun i : ℤ ↦ 𝓛 (Ec i) * AC k ℓ c (n + i)) (wβ k ℓ c n) := by
  have hs := sL_ne_zero (K := K)
  have h := hasSum_sum (s := range (c + 1)) fun m _ ↦
    hasSum_m (K := K) k ℓ hℓ1 hℓ n (k + 1 - c + 2 * m)
  convert h using 1
  · funext i
    rw [AC_eq, mul_sum]
  · rw [wβ, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have b1 := bβ_neg (K := K) k ℓ hℓ1 hℓ (n + k - c + 2 * m)
    have b2 := bβ_neg (K := K) k ℓ hℓ1 hℓ (n - k - 2 - c + 2 * m)
    rw [show -(n + k - c + 2 * m) - 2 = -n - (k + 1 - c + 2 * m) - 1 by ring] at b1
    rw [show -(n - k - 2 - c + 2 * m) - 2 = 2 * k + 1 - n - (k + 1 - c + 2 * m) by ring] at b2
    rw [b1, b2, map_neg, map_neg]
    simp only [zpow_add₀ hs, zpow_sub₀ hs, zpow_neg, zpow_natCast, two_mul, zpow_one]
    field_simp
    ring

/-! ## Part (i): the sums over `κ` -/

lemma natDegree_zetaA {A : Type*} [CommRing A] (Q : A) (p : Polynomial A) :
    (zetaA Q p).natDegree ≤ p.natDegree + 1 := by
  have h1 : (Polynomial.X * p).natDegree ≤ p.natDegree + 1 :=
    (Polynomial.natDegree_mul_le).trans (by
      have := Polynomial.natDegree_X_le (R := A); omega)
  have h2 : (p.comp (Polynomial.C Q * Polynomial.X)).natDegree ≤ p.natDegree := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have : (Polynomial.C Q * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C]; have := Polynomial.natDegree_X_le (R := A); omega)
    calc p.natDegree * (Polynomial.C Q * Polynomial.X).natDegree ≤ p.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ = p.natDegree := mul_one _
  have h3 : (Polynomial.divX (p - p.comp (Polynomial.C Q * Polynomial.X))).natDegree ≤
      p.natDegree := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    have := Polynomial.natDegree_sub_le p (p.comp (Polynomial.C Q * Polynomial.X))
    omega
  exact (Polynomial.natDegree_add_le _ _).trans (by omega)

lemma natDegree_UopA {A : Type*} [CommRing A] (Q : A) (n : ℕ) :
    ∀ p : Polynomial A, (UopA Q n p).natDegree ≤ p.natDegree + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    match n with
    | 0 => simp [UopA]
    | 1 => exact natDegree_zetaA Q p
    | m + 2 =>
      rw [UopA]
      have h1 := ih (m + 1) (by omega) (zetaA Q p)
      have h2 := ih m (by omega) p
      have h3 := natDegree_zetaA Q p
      exact (Polynomial.natDegree_sub_le _ _).trans (by omega)

/-- `CT[Θ·g·𝐓f] = Σ_λ b_λs^{−λ−1}CT[Θ·g·H_{λ+1}]`. -/
lemma pairL_Traise (g : ZR K) (b : Polynomial K⸨X⸩) : pairL g (Traise b) =
    b.sum fun l c ↦ c * (sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * 𝓛 (CT (Θ * (g * H (l + 1)))) := by
  induction b using Polynomial.induction_on' with
  | add p p' hp hp' =>
    rw [Traise_add, pairL_add, hp, hp', Polynomial.sum_add_index]
    · intro; simp
    · intros; ring
  | monomial l c =>
    rw [Traise_monomial, pairL_monomial, Polynomial.sum_monomial_index]
    simp

/-- `CT[Θ·F·f] = Σ_N f_N·CT[Θ·z^N·f]`. -/
lemma hasSum_pairL (F : ZR K) (b : Polynomial K⸨X⸩) :
    HasSum (fun N : ℤ ↦ 𝓛 (CT (F * z (-N))) * pairL (z N) b) (pairL F b) := by
  induction b using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [pairL_add, mul_add]; exact hp.add hp'
  | monomial κ c =>
    simp only [pairL_monomial]
    have h := hasSum_coe (hasSum_CT (((hasSum_fourier F).mul_right (H κ)).mul_left Θ))
    refine (h.mul_left c).congr_fun fun N ↦ ?_
    rw [show (Θ * (ι (CT (F * z (-N))) * z N * H κ) : ZR K) =
      ι (CT (F * z (-N))) * (Θ * (z N * H κ)) by ring, CT_ι_mul,
      map_mul (HahnSeries.ofPowerSeries ℤ K)]
    ring

/-- `[z^{−N}]U_c(ϑ_ρ − ϑ_{−ρ}) = −[z^N]U_c(ϑ_ρ − ϑ_{−ρ})`. -/
lemma ud_neg (k c : ℕ) (ρ N : ℤ) : (ud k c ρ (-N) : K⟦X⟧) = -ud k c ρ N := by
  rw [ud, ud, ← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  have := mem_range.1 hm
  rw [show (((c + 1 - 1 - m : ℕ)) : ℤ) = c - m by push_cast [show m ≤ c by omega]; ring,
    show -N - c + 2 * ((c : ℤ) - m) = -(N - c + 2 * m) by ring, ← th_neg k (-ρ), neg_neg,
    ← th_neg k ρ (-(N - c + 2 * (m : ℤ))), neg_neg]
  ring

lemma CT_Uz_D (k c : ℕ) (ρ M : ℤ) (hρ : |ρ| ≤ k) :
    CT (Uz c * (ϑ k ρ - ϑ k (-ρ)) * z (-M) : ZR K) = ud k c ρ M := by
  rw [Uz, sum_mul, sum_mul, map_sum, ud]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show (z ((c : ℤ) - 2 * m) * (ϑ k ρ - ϑ k (-ρ)) * z (-M) : ZR K) =
    (ϑ k ρ - ϑ k (-ρ)) * z (-(M - c + 2 * m)) by rw [mul_comm (z _), mul_assoc, ← z_add]; ring_nf,
    sub_mul, map_sub, CT_ϑ_th k ρ _ hρ, CT_ϑ_th k (-ρ) _ (by rwa [abs_neg])]

/-- `CT[G_{c+1,ρ}·U_n] = 2[z^{n+1}]U_c(ϑ_ρ − ϑ_{−ρ})`. -/
lemma CT_G_Uz (k c n : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) :
    CT (G k ((c : ℤ) + 1) ρ * Uz n : ZR K) = 2 * ud k c ρ ((n : ℤ) + 1) := by
  have e1 : (z (-((c : ℤ) + 1)) - z ((c : ℤ) + 1) : ZR K) = (z (-1) - z 1) * Uz c := by
    rw [Uz_G]
  have e2 : (G k ((c : ℤ) + 1) ρ * Uz n : ZR K) =
      Uz c * (ϑ k ρ - ϑ k (-ρ)) * z (-((n : ℤ) + 1)) -
        Uz c * (ϑ k ρ - ϑ k (-ρ)) * z (-(-((n : ℤ) + 1))) := by
    rw [G, e1, neg_neg, show ((z (-1) - z 1) * Uz c * (ϑ k ρ - ϑ k (-ρ)) * Uz n : ZR K) =
      Uz c * (ϑ k ρ - ϑ k (-ρ)) * ((z (-1) - z 1) * Uz n) by ring, Uz_G]
    ring
  rw [e2, map_sub, CT_Uz_D k c ρ _ hρ, CT_Uz_D k c ρ _ hρ, ud_neg]
  ring

/-- `Σ_κ Y_κ(1, ρ)·CT[Θ·H_κ·U_c·U_n]/(Q)_κ = CT[G_{c+1,ρ}·U_n]`. -/
lemma hasSum_kappa_UU (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (c n : ℕ) :
    HasSum (fun κ : ℕ ↦ 𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz c * Uz n)))))
      (𝓛 (CT (G k ((c : ℤ) + 1) ρ * Uz n))) := by
  have h := (hasSum_kappa_U h2 k ρ hρ1 hρ c (isCone_Uz_X (K := K) n)).mul_left
    ((sL : K⸨X⸩) ^ (-(n : ℤ)))
  have hX : (X : ZR K) ^ n = ι (X ^ n) := by rw [map_pow, ι_X]
  have hs : (sL : K⸨X⸩) ^ (-(n : ℤ)) * 𝓛 (X ^ n) = 1 := by
    rw [coe_X_pow, ← zpow_add₀ sL_ne_zero, neg_add_cancel, zpow_zero]
  convert h using 1
  · funext κ
    rw [show (Θ * (H κ * (Uz c * (Uz n * X ^ n))) : ZR K) =
      ι (X ^ n) * (Θ * (H κ * (Uz c * Uz n))) by rw [← hX]; ring, CT_ι_mul,
      show Y k κ 1 ρ * Pinv κ * (X ^ n * CT (Θ * (H κ * (Uz c * Uz n)))) =
        X ^ n * (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz c * Uz n)))) by ring,
      map_mul (HahnSeries.ofPowerSeries ℤ K) (X ^ n), ← mul_assoc ((sL : K⸨X⸩) ^ (-(n : ℤ))), hs,
      one_mul]
  · rw [show (G k ((c : ℤ) + 1) ρ * (Uz n * X ^ n) : ZR K) =
      ι (X ^ n) * (G k ((c : ℤ) + 1) ρ * Uz n) by rw [← hX]; ring, CT_ι_mul,
      map_mul (HahnSeries.ofPowerSeries ℤ K) (X ^ n), ← mul_assoc ((sL : K⸨X⸩) ^ (-(n : ℤ))), hs,
      one_mul]

/-- The coefficient vector of `U_c·H_λ` (`Hsum` of it is `U_c(z)H_λ(z)`), in `K((s))`. -/
noncomputable def bU (c l : ℕ) : Polynomial K⸨X⸩ :=
  (UopA ((X : K⟦X⟧) ^ 2) c (Polynomial.X ^ l)).map 𝓛

lemma pairL_Uz_bU (n c l : ℕ) :
    pairL (Uz n) (bU c l) = 𝓛 (CT (Θ * (H l * (Uz c * Uz n)))) := by
  rw [bU, pairL_map, Hsum_UopA, Hsum_X_pow]
  congr 2; ring

/-- The sum over `κ` for fixed `N`. -/
lemma hasSum_fiberN (h2 : (2 : K) ≠ 0) (k c : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (N : ℤ) :
    HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * pairL (z N) (Traise (bU c l)))
      (((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (ud k c ρ N)) := by
  have hρa : |ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat HahnSeries.C 2).symm]
    exact (map_ne_zero _).2 h2
  have P := (lemmaP141.{_, 0} (K := K) h2).2
  -- the case `N = n + 1`
  have pos : ∀ n : ℕ, HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) *
      pairL (z ((n + 1 : ℕ) : ℤ)) (Traise (bU c l)))
      (((sL : K⸨X⸩) ^ (-((n + 1 : ℕ) : ℤ)) - sL ^ ((n + 1 : ℕ) : ℤ)) *
        𝓛 (ud k c ρ ((n + 1 : ℕ) : ℤ))) := by
    intro n
    have h := (hasSum_kappa_UU h2 k ρ hρ1 hρ c n).mul_left
      ((2 : K⸨X⸩)⁻¹ * ((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)))
    rw [CT_G_Uz k c n ρ hρa] at h
    convert h using 1
    · funext l
      have e := P.1 n (bU c l)
      rw [pairL_Uz_bU] at e
      rw [show pairL (z ((n + 1 : ℕ) : ℤ)) (Traise (bU c l)) =
        2⁻¹ * (((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)) *
          𝓛 (CT (Θ * (H l * (Uz c * Uz n))))) by rw [← e]; field_simp]
      simp only [map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring
    · rw [map_mul, map_ofNat]
      push_cast
      rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]
      field_simp
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, N = -((n + 1 : ℕ) : ℤ) := ⟨(-N - 1).toNat, by omega⟩
    subst hn
    convert pos n using 1
    · funext l; rw [P.2.2.1]
    · rw [ud_neg, neg_neg, map_neg]; ring
  · have e : ∀ l : ℕ, 𝓛 (Y k l 1 ρ * Pinv l) * pairL (z 0) (Traise (bU c l)) = (0 : K⸨X⸩) :=
      fun l ↦ by rw [P.2.1, mul_zero]
    rw [show ((sL : K⸨X⸩) ^ (-(0 : ℤ)) - sL ^ (0 : ℤ)) = 0 by simp, zero_mul]
    simp only [e]
    exact hasSum_zero
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, N = ((n + 1 : ℕ) : ℤ) := ⟨(N - 1).toNat, by omega⟩
    subst hn; exact pos n

/-- The orders of the terms of the double family. -/
lemma ordGe_term (k c : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) {F : ZR K} (hF : IsCone F) (l : ℕ) (N : ℤ) :
    OrdGe (𝓛 (Y k l 1 ρ * Pinv l * CT (F * z (-N))) * pairL (z N) (Traise (bU c l)))
      (max ((l : ℤ) - 5 * k - 3) (|N| - 5 * k - c - 4)) := by
  rw [pairL_Traise, Polynomial.sum_def, mul_sum]
  refine OrdGe.sum fun m hm ↦ ?_
  have hdeg : m ≤ l + c := by
    have h1 := Polynomial.le_natDegree_of_mem_supp m hm
    have h2 : ((UopA ((X : K⟦X⟧) ^ 2) c (Polynomial.X ^ l)).map 𝓛).natDegree ≤
        (UopA ((X : K⟦X⟧) ^ 2) c (Polynomial.X ^ l)).natDegree := Polynomial.natDegree_map_le
    have h3 := natDegree_UopA ((X : K⟦X⟧) ^ 2) c (Polynomial.X ^ l)
    rw [Polynomial.natDegree_X_pow] at h3
    rw [bU] at h1
    omega
  rw [mul_comm (z N), ← μ]
  by_cases hs : |N| < ((m + 1 : ℕ) : ℤ)
  · rw [μ_small N (m + 1) hs, map_zero, mul_zero, mul_zero]; exact ordGe_zero _
  · push Not at hs
    have hY := ordGe_coe_of_dvd (lemmaP135_iv (K := K) k l 1 ρ hρ)
    have hf := ordGe_coe_of_dvd (dvd_of_isCone hF N)
    have hc : OrdGe ((bU (K := K) c l).coeff m) 0 := by
      rw [bU, Polynomial.coeff_map]; exact ordGe_coe _
    have ht := (((hY.mul (ordGe_coe (Pinv l))).mul hf).mul
      ((hc.mul (ordGe_zpow (-(m : ℤ) - 1))).mul (ordGe_coe (μ N (m + 1)))))
    rw [← map_mul, ← map_mul] at ht
    refine ht.mono ?_
    have e1 : (((l : ℤ) - |1| - 5 * k - 2).toNat : ℤ) ≥ (l : ℤ) - 5 * k - 3 := by
      rw [abs_one]; omega
    have e2 : ((N.natAbs : ℕ) : ℤ) = |N| := Int.natCast_natAbs N
    push_cast at hs
    rw [e2]
    omega

/-- **Lemma P142 (i)**, the interchange: for `F` with the cone property and `1 ≤ ρ ≤ k`,
`Σ_κ Y_κ(1, ρ)·CT[Θ·F·𝐓(U_cH_κ)]/(Q)_κ = Σ_N F_N·(s^{−N} − s^N)·[z^N]U_c(ϑ_ρ − ϑ_{−ρ})`. -/
lemma hasSum_K1 (h2 : (2 : K) ≠ 0) (k c : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) {F : ZR K}
    (hF : IsCone F) : ∃ V : K⸨X⸩,
    HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * pairL F (Traise (bU c l))) V ∧
    HasSum (fun N : ℤ ↦ 𝓛 (CT (F * z (-N))) *
      (((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (ud k c ρ N))) V := by
  have hρa : |ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  set h : ℕ × ℤ → K⸨X⸩ := fun p ↦
    𝓛 (Y k p.1 1 ρ * Pinv p.1 * CT (F * z (-p.2))) * pairL (z p.2) (Traise (bU c p.1)) with hh
  have hφ : Tendsto (fun p : ℕ × ℤ ↦ max ((p.1 : ℤ) - 5 * k - 3) (|p.2| - 5 * k - c - 4))
      cofinite atTop := by
    refine tendsto_atTop_mono (fun p ↦ ?_) (tendsto_atTop_add_const_right _ (-(5 * k + c + 4 : ℤ))
      (tendsto_natCast_atTop_atTop.comp tendsto_max_natAbs))
    simp only [Function.comp_apply]
    rcases le_total p.1 p.2.natAbs with hp | hp
    · rw [max_eq_right hp]; have := Int.natCast_natAbs p.2; omega
    · rw [max_eq_left hp]; omega
  have hsum : Summable h := summable_of_ordGe hφ fun p ↦ ordGe_term k c ρ hρa hF p.1 p.2
  refine ⟨∑' p, h p, hsum.hasSum.prod_fiberwise fun l ↦ ?_, ?_⟩
  · have := (hasSum_pairL F (Traise (bU c l))).mul_left (𝓛 (Y k l 1 ρ * Pinv l))
    refine this.congr_fun fun N ↦ ?_
    simp only [hh, map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring
  · refine ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hsum.hasSum).prod_fiberwise fun N ↦ ?_
    have := (hasSum_fiberN h2 k c ρ hρ1 hρ N).mul_left (𝓛 (CT (F * z (-N))))
    refine this.congr_fun fun l ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hh,
      map_mul (HahnSeries.ofPowerSeries ℤ K)]
    ring

/-! ## The rows summed with `C_{ℓ,ρ}s^{−ρ}` -/

/-- The interchange summed over `ρ` with `C_{ℓ,ρ}s^{−ρ}`, at `ρ′ = k + 1 − ρ`. -/
lemma hasSum_rows (h2 : (2 : K) ≠ 0) (k ℓ c : ℕ) {F : ZR K} (hF : IsCone F) : ∃ V : K⸨X⸩,
    HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
      (𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) * pairL F (Traise (bU c l))))) V ∧
    HasSum (fun N : ℤ ↦ 𝓛 (CT (F * z (-N))) * AC k ℓ c N) V := by
  have hV : ∀ ρ ∈ Icc 1 k, ∃ V : K⸨X⸩,
      HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) *
        pairL F (Traise (bU c l))) V ∧
      HasSum (fun N : ℤ ↦ 𝓛 (CT (F * z (-N))) *
        (((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (ud k c ((k : ℤ) + 1 - ρ) N))) V := by
    intro ρ hρ
    rw [mem_Icc] at hρ
    exact hasSum_K1 h2 k c _ (by omega) (by omega) hF
  choose! V hV1 hV2 using hV
  refine ⟨∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) * V ρ),
    hasSum_sum fun ρ hρ ↦ ((hV1 ρ hρ).mul_left _).mul_left _, ?_⟩
  have h := hasSum_sum fun ρ hρ ↦ ((hV2 ρ hρ).mul_left
    ((sL : K⸨X⸩) ^ (-(ρ : ℤ)))).mul_left (𝓛 (Cm k ℓ ρ))
  refine h.congr_fun fun N ↦ ?_
  rw [AC, mul_sum]
  exact sum_congr rfl fun ρ _ ↦ by ring

lemma ordGe_ud (k c : ℕ) (ρ N : ℤ) (hρ : |ρ| ≤ k) :
    OrdGe (𝓛 (ud k c ρ N) : K⸨X⸩) (|N| - c - 3 * k) := by
  rw [ud, map_sum]
  refine OrdGe.sum fun m hm ↦ ?_
  have hm' := mem_range.1 hm
  have hM : |N| - c ≤ |N - c + 2 * (m : ℤ)| := by
    have := abs_sub_abs_le_abs_sub N (N - c + 2 * (m : ℤ))
    rw [show N - (N - c + 2 * (m : ℤ)) = c - 2 * m by ring] at this
    have : |(c : ℤ) - 2 * m| ≤ c := by rw [abs_le]; constructor <;> omega
    linarith
  rw [map_sub]
  refine OrdGe.sub ((ordGe_coe_of_dvd (dvd_th k ρ _ hρ)).mono ?_)
    ((ordGe_coe_of_dvd (dvd_th k (-ρ) _ (by rwa [abs_neg]))).mono ?_) <;> omega

lemma ordGe_AC (k ℓ c : ℕ) (N : ℤ) :
    OrdGe (AC k ℓ c N : K⸨X⸩) (-(c : ℤ) - 4 * k) := by
  rw [AC]
  refine OrdGe.sum fun ρ hρ ↦ ?_
  rw [mem_Icc] at hρ
  have hρ' : |(k : ℤ) + 1 - ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have hN1 : OrdGe ((sL : K⸨X⸩) ^ (-N) - sL ^ N) (-|N|) :=
    OrdGe.sub ((ordGe_zpow _).mono (by rw [neg_le_neg_iff]; exact le_abs_self N))
      ((ordGe_zpow _).mono (neg_abs_le N))
  have h := (ordGe_coe (Cm k ℓ ρ)).mul ((ordGe_zpow (-(ρ : ℤ))).mul
    (hN1.mul (ordGe_ud (K := K) k c _ N hρ')))
  exact h.mono (by omega)

lemma ordGe_γ (n : ℕ) : OrdGe (𝓛 (γ n) * (sL : K⸨X⸩) ^ n) n := by
  have := (ordGe_coe (γ (K := K) n)).mul (ordGe_zpow (K := K) n)
  rw [zero_add, zpow_natCast] at this
  exact this

/-- `[z^N](E(z)L(sz)) = Σ_n γ_n sⁿ E_{N−n}`. -/
lemma hasSum_ELsz (N : ℤ) : HasSum (fun n : ℕ ↦ 𝓛 (γ n) * (sL : K⸨X⸩) ^ n * 𝓛 (Ec (N - n)))
    (𝓛 (CT (E * Lsz * z (-N)))) := by
  have h := hasSum_coe (hasSum_CT ((hasSum_Lsz (K := K)).mul_left E |>.mul_right (z (-N))))
  refine h.congr_fun fun n ↦ ?_
  rw [show (E * (ι (γ n) * z n * X ^ n) * z (-N) : ZR K) =
      ι (γ n * X ^ n) * (E * z (-(N - n))) by
    rw [map_mul, map_pow, ι_X, show -(N - n) = (n : ℤ) + -N by ring, z_add]; ring,
    CT_ι_mul, ← Ec, map_mul, map_mul, map_pow, sL_eq]

/-- For `A` of order bounded below:
`Σ_N [z^N](E(z)L(sz))·A(N) = Σ_n γ_n sⁿ·Σ_i E_i·A(n + i)`, all sums convergent. -/
lemma hasSum_rearr_gen (A : ℤ → K⸨X⸩) (b : ℤ) (hA : ∀ N, OrdGe (A N) b) : ∃ T : K⸨X⸩,
    HasSum (fun N : ℤ ↦ 𝓛 (CT (E * Lsz * z (-N))) * A N) T ∧
    (∀ n : ℕ, Summable fun i : ℤ ↦ 𝓛 (Ec i) * A (n + i)) ∧
    HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * ∑' i : ℤ, 𝓛 (Ec i) * A (n + i)) T := by
  set g : ℕ × ℤ → K⸨X⸩ := fun p ↦ 𝓛 (γ p.1) * sL ^ p.1 * (𝓛 (Ec p.2) * A (p.1 + p.2))
    with hg
  have hφ : Tendsto (fun p : ℕ × ℤ ↦ (p.1 : ℤ) + |p.2| + b) cofinite atTop := by
    refine tendsto_atTop_mono (fun p ↦ ?_) (tendsto_atTop_add_const_right _ b
      (tendsto_natCast_atTop_atTop.comp tendsto_max_natAbs))
    simp only [Function.comp_apply]
    have := Int.natCast_natAbs p.2
    rcases le_total p.1 p.2.natAbs with hp | hp
    · rw [max_eq_right hp]; omega
    · rw [max_eq_left hp]; omega
  have hsum : Summable g := summable_of_ordGe hφ fun p ↦ by
    have h := (ordGe_γ (K := K) p.1).mul ((ordGe_coe_of_dvd (dvd_Ec (K := K) p.2)).mul
      (hA (p.1 + p.2)))
    rw [hg]
    refine h.mono ?_
    have := Int.natCast_natAbs p.2
    omega
  have hfib : ∀ n : ℕ, Summable fun i : ℤ ↦ 𝓛 (Ec i) * A (n + i) := fun n ↦ by
    have hψ : Tendsto (fun i : ℤ ↦ |i| + b) cofinite atTop := by
      refine tendsto_atTop.2 fun t ↦ eventually_cofinite.2 ?_
      refine (Set.finite_Icc (b - t) (t - b)).subset fun i hi ↦ ?_
      simp only [Set.mem_ofPred_eq, not_le] at hi
      simp only [Set.mem_Icc]
      constructor <;> cases abs_cases i <;> omega
    refine summable_of_ordGe hψ fun i ↦ ?_
    have h := (ordGe_coe_of_dvd (dvd_Ec (K := K) i)).mul (hA (n + i))
    refine h.mono ?_
    have := Int.natCast_natAbs i
    omega
  let e : ℕ × ℤ ≃ ℤ × ℕ :=
    { toFun := fun p ↦ ((p.1 : ℤ) + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by simp }
  refine ⟨∑' p, g p, ?_, hfib, hsum.hasSum.prod_fiberwise fun n ↦ ?_⟩
  · have h2 := (e.symm.hasSum_iff.2 hsum.hasSum)
    refine h2.prod_fiberwise fun N ↦ ?_
    have := (hasSum_ELsz (K := K) N).mul_right (A N)
    refine this.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, hg, e, Equiv.coe_fn_symm_mk]
    rw [show (n : ℤ) + (N - n) = N by ring]; ring
  · exact (hfib n).hasSum.mul_left (𝓛 (γ n) * (sL : K⸨X⸩) ^ n)

/-- `Σ_N [z^N](E(z)L(sz))·A_c(N) = Σ_n γ_n sⁿ·w_c(n)`. -/
lemma hasSum_rearr (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) : ∃ T : K⸨X⸩,
    HasSum (fun N : ℤ ↦ 𝓛 (CT (E * Lsz * z (-N))) * AC k ℓ c N) T ∧
    HasSum (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n) T := by
  obtain ⟨T, h1, -, h2⟩ := hasSum_rearr_gen (AC (K := K) k ℓ c) _ (ordGe_AC k ℓ c)
  refine ⟨T, h1, h2.congr_fun fun n ↦ ?_⟩
  rw [(hasSum_AC (K := K) k ℓ hℓ1 hℓ c n).tsum_eq]

/-! ## The statements -/

lemma ordGe_aN (k c : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) (N : ℤ) :
    OrdGe (((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (2 * ud k c ρ N)) (-(c : ℤ) - 3 * k) := by
  have hN1 : OrdGe ((sL : K⸨X⸩) ^ (-N) - sL ^ N) (-|N|) :=
    OrdGe.sub ((ordGe_zpow _).mono (by rw [neg_le_neg_iff]; exact le_abs_self N))
      ((ordGe_zpow _).mono (neg_abs_le N))
  have h := hN1.mul (((ordGe_coe (2 : K⟦X⟧))).mul (ordGe_ud (K := K) k c ρ N hρ))
  rw [← map_mul] at h
  exact h.mono (by omega)

/-- **Lemma P142 (i)** (v153). For `1 ≤ ρ′ ≤ k` and `c ≥ 0`:
`R_c(ρ′) = −¼·Σ_{n≥1} γ_n sⁿ·Σ_i E_i·(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i)` and
`S_c(ρ′) = ¼·Σ_i E_i·(s^{−i} − s^i)·a_{c,ρ′}(i)`, all sums convergent.

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`. The term `κ` of `R_c(ρ′)` is
`Y_κ(1, ρ′)/(Q)_κ·M″[U_cH_κ]` with `M″[f] = M[𝐓f] = −½CT[Θ·E·L(sz)·𝐓f]`, that of `S_c(ρ′)`
has `Σ(U_cH_κ) = ½CT[Θ·E·𝐓(U_cH_κ)]` (Lemma P141 (iii)); `𝐓` is `Traise` on the coefficient
vectors in the basis `H_λ`, `U_cH_κ` is `bU c κ` (`Hsum_UopA`), `CT[Θ·F·f]` is `pairL F`,
`E_i = CT[E·z^{−i}]` (`Ec`), `a_{c,ρ′}(N) = CT[U_{N−1}G_{c+1,ρ′}]` is `2·ud` (`CT_G_Uz`:
twice the coefficient of `z^N` in `U_c(ϑ_{ρ′} − ϑ_{−ρ′})`). The sum over `n ≥ 1` is written over
`n ≥ 0` (`γ₀ = 0`). Summability: the family over `(κ, N)` (`N = n + i`) has order at least
`max(κ, |N| − c) − 5k − 4` (Lemma P135 (iv), `μ_{N,λ} = 0` for `|N| < λ`), and the family over
`(n, i)` order at least `n + |i| − c − 3k`; the sum over `κ` for fixed `N` is Lemma P141 (ii)
with Lemma P135 (iii) (`hasSum_kappa_U` at `F = U_n·Xⁿ`).

[formalises: v153 Lemma P142 (i)] -/
theorem lemmaP142_i (h2 : (2 : K) ≠ 0) (k c : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ n : ℕ, Summable fun i : ℤ ↦ 𝓛 (Ec i) *
      (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
    Summable (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * ∑' i : ℤ, 𝓛 (Ec i) *
      (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
    HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * (-2⁻¹ * pairL (E * Lsz) (Traise (bU c l))))
      (-4⁻¹ * ∑' n : ℕ, 𝓛 (γ n) * sL ^ n * ∑' i : ℤ, 𝓛 (Ec i) *
        (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
    Summable (fun i : ℤ ↦ 𝓛 (Ec i) * (((sL : K⸨X⸩) ^ (-i) - sL ^ i) * 𝓛 (2 * ud k c ρ i))) ∧
    HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * (2⁻¹ * pairL E (Traise (bU c l))))
      (4⁻¹ * ∑' i : ℤ, 𝓛 (Ec i) * (((sL : K⸨X⸩) ^ (-i) - sL ^ i) * 𝓛 (2 * ud k c ρ i))) := by
  have hρa : |ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat HahnSeries.C 2).symm]
    exact (map_ne_zero _).2 h2
  have h4 : (4 : K⸨X⸩) ≠ 0 := by
    rw [show (4 : K⸨X⸩) = 2 * 2 by norm_num]; exact mul_ne_zero h2' h2'
  have hA2 : ∀ N, ((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (2 * ud k c ρ N) =
      2 * (((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (ud k c ρ N)) := fun N ↦ by
    rw [map_mul, map_ofNat]; ring
  obtain ⟨V, hV1, hV2⟩ := hasSum_K1 h2 k c ρ hρ1 hρ ((isCone_E (K := K)).mul isCone_Lsz)
  obtain ⟨T, hT1, hfib, hT2⟩ := hasSum_rearr_gen
    (fun N ↦ ((sL : K⸨X⸩) ^ (-N) - sL ^ N) * 𝓛 (2 * ud k c ρ N)) _
    fun N ↦ ordGe_aN (K := K) k c ρ hρa N
  have hTV : T = 2 * V := hT1.unique ((hV2.mul_left 2).congr_fun fun N ↦ by rw [hA2]; ring)
  obtain ⟨V', hV1', hV2'⟩ := hasSum_K1 h2 k c ρ hρ1 hρ (isCone_E (K := K))
  have hS : HasSum (fun i : ℤ ↦ 𝓛 (Ec i) *
      (((sL : K⸨X⸩) ^ (-i) - sL ^ i) * 𝓛 (2 * ud k c ρ i))) (2 * V') :=
    (hV2'.mul_left 2).congr_fun fun N ↦ by rw [hA2, Ec]; ring
  refine ⟨hfib, hT2.summable, ?_, hS.summable, ?_⟩
  · rw [hT2.tsum_eq, hTV, show (-4⁻¹ : K⸨X⸩) * (2 * V) = -2⁻¹ * V by field_simp; ring]
    exact (hV1.mul_left (-2⁻¹)).congr_fun fun l ↦ by ring
  · rw [hS.tsum_eq, show (4⁻¹ : K⸨X⸩) * (2 * V') = 2⁻¹ * V' by field_simp; ring]
    exact (hV1'.mul_left 2⁻¹).congr_fun fun l ↦ by ring

/-- **Lemma P142 (ii)** (v153), coefficient by coefficient: for `1 ≤ ρ ≤ k`, `ρ′ = k + 1 − ρ`
and every `M`,
`s^{−ρ}[z^M](ϑ_{ρ′} − ϑ_{−ρ′}) = −s^{−(M+k+1)}[z^{M+k+1}](ϑ_ρ − ϑ_{−ρ})`, which is the
coefficient of `z^M` in `s^{−ρ}(ϑ_{ρ′} − ϑ_{−ρ′})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s)`.

Scope: in `K((s))`, `K` any field; `ϑ_ρ` in `K[z, z⁻¹][[s]]` (`ϑ`, `Q = s²`). The substitution
`z ↦ z/s` is not defined on that ring, so the identity is stated for each coefficient.

[formalises: v153 Lemma P142 (ii)] -/
theorem lemmaP142_ii (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (M : ℤ) :
    (sL : K⸨X⸩) ^ (-ρ) * 𝓛 (CT ((ϑ k (k + 1 - ρ) - ϑ k (-(k + 1 - ρ))) * z (-M))) =
      -(sL ^ (-(M + k + 1)) * 𝓛 (CT ((ϑ k ρ - ϑ k (-ρ)) * z (-(M + k + 1))))) := by
  have ha : |(k : ℤ) + 1 - ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have ha' : |-((k : ℤ) + 1 - ρ)| ≤ k := by rwa [abs_neg]
  have hb : |ρ| ≤ k := by rw [abs_le]; constructor <;> omega
  have hb' : |-ρ| ≤ k := by rwa [abs_neg]
  simp only [sub_mul, map_sub]
  rw [CT_ϑ_th k _ _ ha, CT_ϑ_th k _ _ ha', CT_ϑ_th k _ _ hb, CT_ϑ_th k _ _ hb', mul_sub,
    th_prime1 k ρ M hρ1 hρ, th_prime2 k ρ M hρ1 hρ]
  ring

/-- **Lemma P142 (iii)** (v153). For `c ≥ 0` and every integer `n`:
`½Σ_ρ C_{ℓ,ρ}s^{−ρ}·Σ_i E_i(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i) = w_c(n)`.

Scope: in `K((s))`, `K` any field, `1 ≤ ℓ ≤ k`. `E_i = CT[E·z^{−i}]` (`Ec`), the summand
`½Σ_ρ C_{ℓ,ρ}s^{−ρ}(s^{−N} − s^N)a_{c,ρ′}(N)` is `AC` (`½a_{c,ρ′}` as `ud`), the sum over `i` is
a `HasSum` over `ℤ`, `w_c` is `wβ` (Lemma P143). The proof is coefficientwise: by (ii) the sum
over `ρ` is `−s^{−(N+e)}d(N + e)` with `d(M) = [z^M]Σ_ρ C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ})` and
`e = k + 1 − c + 2m`; `Σ_i E_i·d(M + i) = −b_β(−M − 1)` is Lemma P136 (`E·𝒟 = −z⁻¹B_β`), and
the part with `s^{N}` is brought to the same form by `d(M) = s^{2(M−k−1)}d(M − 2k − 2)` (the
quasi-periodicity of the theta coefficients), with `b_β(−m − 2) = −b_β(m)` at the end.

[formalises: v153 Lemma P142 (iii)] -/
theorem lemmaP142_iii (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) (n : ℤ) :
    HasSum (fun i : ℤ ↦ 𝓛 (Ec i) * AC k ℓ c (n + i)) (wβ k ℓ c n : K⸨X⸩) :=
  hasSum_AC k ℓ hℓ1 hℓ c n

/-- **Lemma P142** (v153), the sums over `ρ` (the conclusion "Hence …"): for `c ≥ 0`,
`Σ_ρ C_{ℓ,ρ}s^{−ρ}R_c(ρ′) = −½Σ_{n≥1} γ_n sⁿ·w_c(n)` and
`Σ_ρ C_{ℓ,ρ}s^{−ρ}S_c(ρ′) = ½·w_c(0)`, with the sums over `κ` convergent.

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ k`, `Q = s²`. The term `κ` of
`R_c(ρ′)` is `Y_κ(1, ρ′)/(Q)_κ·M″[U_cH_κ]` with `M″[f] = M[𝐓f] = −½CT[Θ·E·L(sz)·𝐓f]` written
as `−2⁻¹·pairL (E·L(sz)) (Traise …)`; that of `S_c(ρ′)` has `Σ(U_cH_κ) = ½CT[Θ·E·𝐓(U_cH_κ)]`
(Lemma P141 (iii)). The sum over `ρ` is taken inside the sum over `κ`. The sum over `n` is the
`tsum` of a summable family over `n ≥ 0` (the term `n = 0` is `0`). From (i) and (iii); the
regrouping of `Σ_N [z^N](E·L(sz))·…` into `Σ_n γ_n sⁿ Σ_i E_i·…` uses that the family over
`(n, i)` has order at least `n + |i| − c − 4k` (`hasSum_rearr`).

[formalises: v153 Lemma P142 (the sums over ρ)] -/
theorem lemmaP142_sums (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) :
    Summable (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n) ∧
    HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
      (𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) *
        (-2⁻¹ * pairL (E * Lsz) (Traise (bU c l))))))
      (-2⁻¹ * ∑' n : ℕ, 𝓛 (γ n) * sL ^ n * wβ k ℓ c n) ∧
    HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
      (𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) * (2⁻¹ * pairL E (Traise (bU c l))))))
      (2⁻¹ * wβ k ℓ c 0) := by
  obtain ⟨V, hV1, hV2⟩ := hasSum_rows h2 k ℓ c ((isCone_E (K := K)).mul isCone_Lsz)
  obtain ⟨T, hT1, hT2⟩ := hasSum_rearr (K := K) k ℓ hℓ1 hℓ c
  obtain ⟨V', hV1', hV2'⟩ := hasSum_rows h2 k ℓ c (isCone_E (K := K))
  have hVT : V = T := hV2.unique hT1
  have hV' : V' = wβ k ℓ c 0 := hV2'.unique ((hasSum_AC (K := K) k ℓ hℓ1 hℓ c 0).congr_fun
    fun N ↦ by rw [zero_add, Ec])
  refine ⟨hT2.summable, ?_, ?_⟩
  · rw [hT2.tsum_eq, ← hVT]
    refine (hV1.mul_left (-2⁻¹)).congr_fun fun l ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring
  · rw [← hV']
    refine (hV1'.mul_left 2⁻¹).congr_fun fun l ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring

/-- **Lemma P142** (v153), all parts: (i), (ii), (iii) and the sums over `ρ`.

Scope: as in `lemmaP142_i`, `lemmaP142_ii`, `lemmaP142_iii`, `lemmaP142_sums`: in `K((s))`,
`K` a field with `2 ≠ 0`, `Q = s²`, `1 ≤ ℓ ≤ k`, `c ≥ 0`; (ii) coefficient by coefficient.

[formalises: v153 Lemma P142] -/
theorem lemmaP142 (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) :
    (∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ k →
      (∀ n : ℕ, Summable fun i : ℤ ↦ 𝓛 (Ec i) *
        (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
      Summable (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * ∑' i : ℤ, 𝓛 (Ec i) *
        (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
      HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * (-2⁻¹ * pairL (E * Lsz) (Traise (bU c l))))
        (-4⁻¹ * ∑' n : ℕ, 𝓛 (γ n) * sL ^ n * ∑' i : ℤ, 𝓛 (Ec i) *
          (((sL : K⸨X⸩) ^ (-(n + i)) - sL ^ (n + i)) * 𝓛 (2 * ud k c ρ (n + i)))) ∧
      Summable (fun i : ℤ ↦ 𝓛 (Ec i) * (((sL : K⸨X⸩) ^ (-i) - sL ^ i) * 𝓛 (2 * ud k c ρ i))) ∧
      HasSum (fun l : ℕ ↦ 𝓛 (Y k l 1 ρ * Pinv l) * (2⁻¹ * pairL E (Traise (bU c l))))
        (4⁻¹ * ∑' i : ℤ, 𝓛 (Ec i) * (((sL : K⸨X⸩) ^ (-i) - sL ^ i) * 𝓛 (2 * ud k c ρ i)))) ∧
    (∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ k → ∀ M : ℤ,
      (sL : K⸨X⸩) ^ (-ρ) * 𝓛 (CT ((ϑ k (k + 1 - ρ) - ϑ k (-(k + 1 - ρ))) * z (-M))) =
        -(sL ^ (-(M + k + 1)) * 𝓛 (CT ((ϑ k ρ - ϑ k (-ρ)) * z (-(M + k + 1)))))) ∧
    (∀ n : ℤ, HasSum (fun i : ℤ ↦ 𝓛 (Ec i) * AC k ℓ c (n + i)) (wβ k ℓ c n : K⸨X⸩)) ∧
    (Summable (fun n : ℕ ↦ 𝓛 (γ n) * sL ^ n * wβ k ℓ c n) ∧
      HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
        (𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) *
          (-2⁻¹ * pairL (E * Lsz) (Traise (bU c l))))))
        (-2⁻¹ * ∑' n : ℕ, 𝓛 (γ n) * sL ^ n * wβ k ℓ c n) ∧
      HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) *
        (𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) * (2⁻¹ * pairL E (Traise (bU c l))))))
        (2⁻¹ * wβ k ℓ c 0)) :=
  ⟨fun ρ h1 h ↦ lemmaP142_i h2 k c ρ h1 h, fun ρ h1 h M ↦ lemmaP142_ii k ρ h1 h M,
    lemmaP142_iii k ℓ hℓ1 hℓ c, lemmaP142_sums h2 k ℓ hℓ1 hℓ c⟩

end MockTheta.V152
