module

public import MockTheta.LemmaP135
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P136 (v151): the collapse is a product of two theta series
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- Two series in `K[z, z⁻¹][[s]]` with the same coefficients of every `z^d` are equal. -/
lemma ext_CT {f g : ZR K} (h : ∀ d : ℤ, CT (f * z (-d)) = CT (g * z (-d))) : f = g := by
  ext n d
  have := congrArg (coeff n) (h d)
  rw [coeff_CT, coeff_CT, z, coeff_mul_C, coeff_mul_C,
    show (LaurentPolynomial.T (-d) : LaurentPolynomial K) = AddMonoidAlgebra.single (-d) 1 from rfl,
    AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply] at this
  simpa using this

/-! ## `J` -/

/-- `J(z) = Σ_n (−1)ⁿQ^{n²/2}zⁿ` (v151), `Q^{n²/2} = s^{n²}`. -/
noncomputable def J : ZR K := ∑' n : ℤ, ι ((n.negOnePow : K⟦X⟧) * X ^ (n ^ 2).toNat) * z n

lemma add_two_choose (m : ℕ) : m + 2 * m.choose 2 = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith

theorem hasSum_J : HasSum (fun n : ℤ ↦ ι ((n.negOnePow : K⟦X⟧) * X ^ (n ^ 2).toNat) * z n)
    (((Q; Q)_∞ * (X * z 1; Q)_∞ * (X * z (-1); Q)_∞ : ZR K)) := by
  have hab : (X * z 1 : ZR K) * (X * z (-1)) = Q := by
    rw [Q, mul_mul_mul_comm, ← z_add, show (1 : ℤ) + -1 = 0 by norm_num, z_zero, mul_one, sq]
  have h := jacobi_triple_product_hasSum' isTopNil_Q hab
  convert h using 1
  funext n
  have key : ∀ (m : ℕ) (e : ℤ), (-(X * z e : ZR K)) ^ m * Q ^ m.choose 2 =
      ((-1) ^ m : ZR K) * X ^ (m ^ 2) * z (m * e) := by
    intro m e
    rw [neg_pow, mul_pow, z_pow, Q, ← pow_mul, ← add_two_choose m, pow_add]
    ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [abPow_nat, Int.natAbs_natCast, key, mul_one, map_mul, map_pow, ι_X,
      show ((m : ℤ) ^ 2).toNat = m ^ 2 by rfl]
    simp
  · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, key, map_mul, map_pow, ι_X,
      show ((-(m : ℤ)) ^ 2).toNat = m ^ 2 by rw [neg_sq]; rfl, Int.negOnePow_neg]
    simp

lemma J_eq : (J : ZR K) = (Q; Q)_∞ * (X * z 1; Q)_∞ * (X * z (-1); Q)_∞ := hasSum_J.tsum_eq

lemma isTopNil_X2 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).mpr (by norm_num)

/-- `J = (Q)∞/E`. -/
theorem J_mul_E : (J : ZR K) * E = ι (((X : K⟦X⟧) ^ 2; X ^ 2)_∞) := by
  have u1 := isUnit_qPochhammerInf (isTopNil_X.mul_right (z 1 : ZR K)) isTopNil_Q
  have u2 := isUnit_qPochhammerInf (isTopNil_X.mul_right (z (-1) : ZR K)) isTopNil_Q
  rw [J_eq, E, map_qPochhammerInf (ι (K := K)) PowerSeries.DiscreteTopology.continuous_map _
    isTopNil_X2, map_pow, ι_X, ← Q]
  calc _ = (Q; Q)_∞ * ((X * z 1; Q)_∞ * bInv (X * z 1; Q)_∞) *
        ((X * z (-1); Q)_∞ * bInv ((X * z (-1) : ZR K); Q)_∞) := by ring
    _ = _ := by rw [u1.mul_bInv_cancel, u2.mul_bInv_cancel, mul_one, mul_one]

/-- The coefficient of `z^w` in `J`: `(−1)^w Q^{w²/2}`. -/
lemma CT_J (w : ℤ) : CT ((J : ZR K) * z (-w)) = (w.negOnePow : K⟦X⟧) * X ^ (w ^ 2).toNat := by
  have h := hasSum_CT ((hasSum_J (K := K)).mul_right (z (-w)))
  rw [← J_eq] at h
  simp only [mul_assoc, ← z_add, CT_ι_mul_z] at h
  refine h.unique ?_
  convert hasSum_ite_eq w ((w.negOnePow : K⟦X⟧) * X ^ (w ^ 2).toNat) using 1
  funext n
  by_cases hn : n = w
  · subst hn; simp
  · simp only [hn, ↓reduceIte, ite_eq_right_iff]; intro h; omega

/-! ## `B_β` -/

/-- `B_β(z) = Σ_m b_β(m)z^{−m}` (v151), with `b_β` of v150 (`bβ`). -/
noncomputable def Bβ (k ℓ : ℕ) : ZR K := ∑' m : ℤ, ι (bβ k ℓ m) * z (-m)

/-- The exponent of `s` in `b_β(m)`. -/
def eB (k ℓ : ℕ) (m : ℤ) : ℕ := (((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1).toNat

lemma tendsto_eB (k ℓ : ℕ) : Tendsto (eB k ℓ) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-((b : ℤ) + 1) * (2 * k + 1) - ℓ ^ 2 - 1)
    (((b : ℤ) + 1) * (2 * k + 1) + ℓ ^ 2)).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, eB] at hm
  have hP : (0 : ℤ) < 2 * k + 1 := by positivity
  have h1 : ((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) < b + 1 := by omega
  rw [Int.ediv_lt_iff_lt_mul hP] at h1
  have h2 : |m + 1| ≤ (m + 1) ^ 2 := by have := Int.le_self_sq |m + 1|; rwa [sq_abs] at this
  rw [Set.mem_Icc]
  constructor <;> nlinarith [abs_le.1 (le_refl |m + 1|), le_abs_self (m + 1), neg_abs_le (m + 1)]

lemma bβ_eq (k ℓ : ℕ) (m : ℤ) : (bβ k ℓ m : K⟦X⟧) =
    (if (m + 1) % (2 * k + 1) = ℓ ∨ (m + 1) % (2 * k + 1) = 2 * k + 1 - ℓ then
      ((m / (2 * k + 1)).negOnePow : K⟦X⟧) else 0) * X ^ eB k ℓ m := by
  rw [bβ, eB]; split_ifs <;> simp

lemma hasSum_Bβ (k ℓ : ℕ) : HasSum (fun m : ℤ ↦ ι (bβ k ℓ m) * z (-m)) (Bβ (K := K) k ℓ) := by
  refine Summable.hasSum ?_
  have := PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop (tendsto_eB k ℓ)
    (f := fun m : ℤ ↦ ι (if (m + 1) % (2 * k + 1) = ℓ ∨ (m + 1) % (2 * k + 1) = 2 * k + 1 - ℓ then
      ((m / (2 * k + 1)).negOnePow : K⟦X⟧) else 0) * (z (-m) : ZR K)) (q := X)
  convert this using 2 with m
  rw [bβ_eq, map_mul, map_pow, ι_X]; ring

/-- The coefficient of `z^e` in `J·B_β`: `Σ_m b_β(m)·(−1)^{m+e}Q^{(m+e)²/2}`. -/
lemma hasSum_CT_JB (k ℓ : ℕ) (e : ℤ) : HasSum (fun m : ℤ ↦ bβ k ℓ m *
    (((m + e).negOnePow : K⟦X⟧) * X ^ ((m + e) ^ 2).toNat)) (CT (J * Bβ k ℓ * z (-e))) := by
  have h := hasSum_CT (((hasSum_Bβ (K := K) k ℓ).mul_left J).mul_right (z (-e)))
  convert h using 1
  funext m
  rw [show J * (ι (bβ k ℓ m) * z (-m)) * z (-e) = ι (bβ k ℓ m) * (J * z (-(m + e))) by
    rw [neg_add, z_add]; ring, CT_ι_mul, CT_J]

/-! ## The numerators `N^{(k)}(ρ, σ)` -/

/-- The exponents of `Q` in `N^{(k)}(ρ, σ)`. -/
def e1 (k : ℕ) (ρ σ n : ℤ) : ℤ := n * ((k + 1) * (2 * k + 1) * n + (2 * k + 1) * ρ - (k + 1) * σ)

def e2 (k : ℕ) (ρ σ n : ℤ) : ℤ := ((k + 1) * n + ρ) * ((2 * k + 1) * n + σ)

/-- `N^{(k)}(ρ, σ) = Σ_n (Q^{n((k+1)(2k+1)n + (2k+1)ρ − (k+1)σ)} − Q^{((k+1)n + ρ)((2k+1)n + σ)})`,
the numerators of the characters of `M(k+1, 2k+1)` (v144, v151). -/
noncomputable def Nk (k : ℕ) (ρ σ : ℤ) : K⟦X⟧ :=
  ∑' n : ℤ, (X ^ (2 * (e1 k ρ σ n).toNat) - X ^ (2 * (e2 k ρ σ n).toNat))

lemma e1_ge (k : ℕ) (ρ ℓ n : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    |n| ≤ e1 k ρ (2 * ℓ) n := by
  have hk : (0 : ℤ) ≤ k := by positivity
  have c1 : (2 * k + 1) * ρ - (k + 1) * (2 * ℓ) ≥ 1 - (k + 1) * (2 * k + 1) := by nlinarith
  have c2 : (2 * k + 1) * ρ - (k + 1) * (2 * ℓ) ≤ (k + 1) * (2 * k + 1) - 1 := by nlinarith
  rw [e1]
  rcases le_or_gt 0 n with hn | hn
  · rw [abs_of_nonneg hn]
    rcases hn.eq_or_lt with rfl | hn; · simp
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ k + 1)
      (by positivity : (0 : ℤ) ≤ 2 * k + 1)) (by omega : (0 : ℤ) ≤ n - 1)]
  · rw [abs_of_neg hn]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ k + 1)
      (by positivity : (0 : ℤ) ≤ 2 * k + 1)) (by omega : (0 : ℤ) ≤ -n - 1)]

lemma e2_ge (k : ℕ) (ρ ℓ n : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    |n| ≤ e2 k ρ (2 * ℓ) n := by
  have hk : (0 : ℤ) ≤ k := by positivity
  rw [e2]
  rcases le_or_gt 0 n with hn | hn
  · rw [abs_of_nonneg hn]
    nlinarith [mul_nonneg hk hn, mul_nonneg (mul_nonneg hk hn) hn]
  · rw [abs_of_neg hn]
    have h1 : (k + 1) * n + ρ ≤ n := by nlinarith
    have h2 : (2 * k + 1) * n + 2 * ℓ ≤ -1 := by nlinarith
    nlinarith

lemma tendsto_toNat {f : ℤ → ℤ} (hf : ∀ n, |n| ≤ f n) :
    Tendsto (fun n ↦ 2 * (f n).toNat) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ)) b).subset fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hj
  have := hf j
  rw [Set.mem_Icc, ← abs_le]; omega

lemma hasSum_X_pow {f : ℤ → ℤ} (hf : ∀ n, |n| ≤ f n) :
    HasSum (fun n ↦ (X : K⟦X⟧) ^ (2 * (f n).toNat)) (∑' n, X ^ (2 * (f n).toNat)) := by
  refine Summable.hasSum ?_
  have := PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop (tendsto_toNat hf)
    (f := fun _ : ℤ ↦ (1 : K⟦X⟧)) (q := X)
  simpa using this

/-- `(−1)^{ℓ−ρ}·Q^{((ℓ−ρ)² + ℓ − 1)/2}·N^{(k)}(ρ, 2ℓ)`, that is `(Q)∞·C_{ℓ,ρ}` (v144). -/
noncomputable def Cco (k ℓ : ℕ) (ρ : ℤ) : K⟦X⟧ :=
  (((ℓ : ℤ) - ρ).negOnePow : K⟦X⟧) * X ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat) * Nk k ρ (2 * ℓ)

/-! ## Comparing coefficients -/

lemma mul_eq_small {a w M : ℤ} (hM : 0 < M) (h : a = M * w) (ha : |a| < M) : w = 0 := by
  rw [abs_lt] at ha
  rcases lt_trichotomy w 0 with hw | hw | hw
  · nlinarith
  · exact hw
  · nlinarith

lemma ϑc_of (k : ℕ) (ρ d j : ℤ) (B : ℕ) (h : ρ - 2 * (k + 1) * j = d) (hj : j ∈ win B) :
    (ϑc k ρ d (win B) : K⟦X⟧) = X ^ (2 * (aE k ρ j).toNat) := by
  rw [ϑc, sum_eq_single j]
  · simp only [h, ↓reduceIte]
  · intro j' _ hj'
    rw [ite_eq_right_iff]
    intro h'
    exfalso; apply hj'
    have := mul_eq_small (a := 0) (w := j' - j) (M := 2 * (k + 1)) (by positivity)
      (by linarith) (by simp)
    omega
  · exact fun h' ↦ absurd hj h'

lemma ϑc_none (k : ℕ) (ρ d : ℤ) (S : Finset ℤ) (h : ∀ j, ρ - 2 * (k + 1) * j ≠ d) :
    (ϑc k ρ d S : K⟦X⟧) = 0 :=
  sum_eq_zero fun j _ ↦ by rw [ite_eq_right_iff]; exact fun h' ↦ absurd h' (h j)

/-- `(−1)^σ·s^E`. -/
noncomputable def sx (σ E : ℤ) : K⟦X⟧ := (σ.negOnePow : K⟦X⟧) * X ^ E.toNat

lemma sx_mul {σ₁ σ₂ E₁ E₂ : ℤ} (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    (sx σ₁ E₁ : K⟦X⟧) * sx σ₂ E₂ = sx (σ₁ + σ₂) (E₁ + E₂) := by
  rw [sx, sx, sx, Int.negOnePow_add, Int.toNat_add h₁ h₂, pow_add]; push_cast; ring

lemma sx_congr {σ₁ σ₂ E₁ E₂ : ℤ} (hσ : Even (σ₁ - σ₂)) (hE : E₁ = E₂) :
    (sx σ₁ E₁ : K⟦X⟧) = sx σ₂ E₂ := by
  rw [sx, sx, (Int.negOnePow_eq_iff σ₁ σ₂).2 hσ, hE]

lemma neg_sx (σ E : ℤ) : -(sx σ E : K⟦X⟧) = sx (σ + 1) E := by
  rw [sx, sx, Int.negOnePow_succ]; push_cast; ring

lemma X_pow_two_toNat (a : ℤ) (ha : 0 ≤ a) : (X : K⟦X⟧) ^ (2 * a.toNat) = sx 0 (2 * a) := by
  rw [sx, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul,
    Int.toNat_mul (by norm_num) ha]
  norm_num

lemma summable_sx (σ : ℤ → ℤ) {E : ℤ → ℤ} (hE : ∀ t, |t| ≤ E t) :
    Summable fun t ↦ (sx (σ t) (E t) : K⟦X⟧) := by
  have ht : Tendsto (fun t ↦ (E t).toNat) cofinite atTop := by
    refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
    refine (Set.finite_Icc (-(b : ℤ)) b).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hj
    have := hE j
    rw [Set.mem_Icc, ← abs_le]; omega
  exact PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop ht

/-! ## `b_β` on the two progressions `m + 1 ≡ ±ℓ mod P` -/

section bβ
variable (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
include hℓ1 hℓ

/-- The exponent of `s` in `b_β(Pt + ℓ − 1)`. -/
def ebp (t : ℤ) : ℤ := (2 * k + 1) * t ^ 2 + 2 * t * ℓ + ℓ - 1

def ebm (t : ℤ) : ℤ := (2 * k + 1) * t ^ 2 - 2 * t * ℓ + ℓ - 1

omit hℓ1 hℓ in
lemma ebp_ge (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (t : ℤ) : |t| ≤ ebp k ℓ t := by
  rw [ebp]
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]
    have h1 : (2 * k + 1) * t + 2 * ℓ + 1 ≤ 0 := by nlinarith
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -t)
      (by omega : (0 : ℤ) ≤ -((2 * k + 1) * t + 2 * ℓ + 1))]

omit hℓ1 hℓ in
lemma ebm_ge (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (t : ℤ) : |t| ≤ ebm k ℓ t := by
  rw [ebm]
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
    rcases h.eq_or_lt with rfl | h; · simp; omega
    have h1 : 0 ≤ (2 * k + 1) * t - 2 * ℓ - 1 := by nlinarith
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ t) h1]
  · rw [abs_of_neg h]; nlinarith

lemma bβ_plus (t : ℤ) : (bβ k ℓ ((2 * k + 1) * t + ℓ - 1) : K⟦X⟧) = sx t (ebp k ℓ t) := by
  have hm : ((2 * k + 1) * t + ℓ - 1 + 1) % (2 * k + 1) = ℓ :=
    emod_of_eq t (by ring) (by omega) (by omega)
  simp only [bβ, hm, true_or, ↓reduceIte, sx]
  rw [ediv_of_eq t (c := (ℓ : ℤ) - 1) (by ring) (by omega) (by omega)]
  congr 3
  rw [ediv_of_eq ((2 * k + 1) * t ^ 2 + 2 * t * ℓ) (by ring) le_rfl (by omega), ebp]

lemma bβ_minus (t : ℤ) : (bβ k ℓ ((2 * k + 1) * t - ℓ - 1) : K⟦X⟧) = sx (t - 1) (ebm k ℓ t) := by
  have hm : ((2 * k + 1) * t - ℓ - 1 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ :=
    emod_of_eq (t - 1) (by ring) (by omega) (by omega)
  simp only [bβ, hm, or_true, ↓reduceIte, sx]
  rw [ediv_of_eq (t - 1) (c := 2 * k + 1 - ℓ - 1) (by ring) (by omega) (by omega)]
  congr 3
  rw [ediv_of_eq ((2 * k + 1) * t ^ 2 - 2 * t * ℓ) (by ring) le_rfl (by omega), ebm]

omit hℓ1 hℓ in
lemma bβ_off (m : ℤ) (h : ∀ t : ℤ, m ≠ (2 * k + 1) * t + ℓ - 1 ∧ m ≠ (2 * k + 1) * t - ℓ - 1) :
    (bβ k ℓ m : K⟦X⟧) = 0 := by
  rw [bβ, ite_eq_right_iff]
  have e := Int.mul_ediv_add_emod (m + 1) (2 * k + 1)
  rintro (h' | h')
  · exact absurd (by rw [h'] at e; linarith) (h ((m + 1) / (2 * k + 1))).1
  · exact absurd (by rw [h'] at e; linarith) (h ((m + 1) / (2 * k + 1) + 1)).2

/-- A family supported on the two progressions is summed progression by progression. -/
lemma hasSum_split {g : ℤ → K⟦X⟧} (hg : ∀ m, bβ (K := K) k ℓ m = 0 → g m = 0) {A B : K⟦X⟧}
    (hA : HasSum (fun t ↦ g ((2 * k + 1) * t + ℓ - 1)) A)
    (hB : HasSum (fun t ↦ g ((2 * k + 1) * t - ℓ - 1)) B) : HasSum g (A + B) := by
  let φ : ℤ ⊕ ℤ → ℤ := Sum.elim (fun t ↦ (2 * k + 1) * t + ℓ - 1) (fun t ↦ (2 * k + 1) * t - ℓ - 1)
  have hP : (0 : ℤ) < 2 * k + 1 := by positivity
  have hP0 : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have cross : ∀ t t' : ℤ, (2 * k + 1) * t + ℓ - 1 ≠ (2 * k + 1) * t' - ℓ - 1 := by
    intro t t' h
    have := mul_eq_small (a := 2 * ℓ) (w := t' - t) hP (by linarith)
      (by rw [abs_of_pos (by omega)]; omega)
    have : t' = t := by omega
    subst this; omega
  have hφ : Function.Injective φ := by
    rintro (t | t) (t' | t') h <;> simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (mul_left_cancel₀ hP0 (by linarith))
    · exact absurd h (cross t t')
    · exact absurd h.symm (cross t' t)
    · exact congrArg _ (mul_left_cancel₀ hP0 (by linarith))
  have hoff : ∀ m ∉ Set.range φ, g m = 0 := fun m hm ↦ hg m (bβ_off k ℓ m fun t ↦
    ⟨fun h ↦ hm ⟨Sum.inl t, h.symm⟩, fun h ↦ hm ⟨Sum.inr t, h.symm⟩⟩)
  exact (hφ.hasSum_iff hoff).mp (HasSum.sum hA hB)

end bβ

/-! ## The coefficient of `z^d` on the right -/

section cases
variable (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)

/-- The terms of the coefficient of `z^{d+1}` in `J·B_β`. -/
noncomputable def gJB (d m : ℤ) : K⟦X⟧ :=
  bβ k ℓ m * (((m + (d + 1)).negOnePow : K⟦X⟧) * X ^ ((m + (d + 1)) ^ 2).toNat)

lemma gJB_off (d m : ℤ) (h : (bβ k ℓ m : K⟦X⟧) = 0) : (gJB k ℓ d m : K⟦X⟧) = 0 := by
  rw [gJB, h, zero_mul]

include hℓ1 hℓ

lemma gJB_plus (d t : ℤ) : (gJB k ℓ d ((2 * k + 1) * t + ℓ - 1) : K⟦X⟧) =
    sx (ℓ + d) (ebp k ℓ t + ((2 * k + 1) * t + ℓ + d) ^ 2) := by
  rw [gJB, bβ_plus k ℓ hℓ1 hℓ, ← sx, sx_mul ((abs_nonneg _).trans (ebp_ge k ℓ hℓ1 hℓ t))
    (sq_nonneg _)]
  exact sx_congr ⟨(k + 1) * t, by ring⟩ (by ring)

lemma gJB_minus (d t : ℤ) : (gJB k ℓ d ((2 * k + 1) * t - ℓ - 1) : K⟦X⟧) =
    sx (ℓ + d + 1) (ebm k ℓ t + ((2 * k + 1) * t - ℓ + d) ^ 2) := by
  rw [gJB, bβ_minus k ℓ hℓ1 hℓ, ← sx, sx_mul ((abs_nonneg _).trans (ebm_ge k ℓ hℓ1 hℓ t))
    (sq_nonneg _)]
  exact sx_congr ⟨(k + 1) * t - ℓ - 1, by ring⟩ (by ring)


lemma hasSum_N1 (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (fun n ↦ (X : K⟦X⟧) ^ (2 * (e1 k ρ (2 * ℓ) n).toNat))
      (∑' n, X ^ (2 * (e1 k ρ (2 * ℓ) n).toNat)) :=
  hasSum_X_pow fun n ↦ e1_ge k ρ ℓ n hρ1 hρ (by omega) (by omega)

lemma hasSum_N2 (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (fun n ↦ (X : K⟦X⟧) ^ (2 * (e2 k ρ (2 * ℓ) n).toNat))
      (∑' n, X ^ (2 * (e2 k ρ (2 * ℓ) n).toNat)) :=
  hasSum_X_pow fun n ↦ e2_ge k ρ ℓ n hρ1 hρ (by omega) (by omega)

lemma Nk_eq (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) : (Nk k ρ (2 * ℓ) : K⟦X⟧) =
    ∑' n, X ^ (2 * (e1 k ρ (2 * ℓ) n).toNat) - ∑' n, X ^ (2 * (e2 k ρ (2 * ℓ) n).toNat) :=
  by rw [Nk, Summable.tsum_sub (hasSum_N1 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).summable
    (hasSum_N2 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).summable]

omit hℓ in
lemma cc_nonneg (ρ : ℤ) : 0 ≤ ((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 := by nlinarith [sq_nonneg ((ℓ : ℤ) - ρ)]

/-- Case `d = ρ − 2(k+1)j`. -/
lemma hasSum_caseA (ρ j : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (gJB k ℓ (ρ - 2 * (k + 1) * j))
      (-(Cco k ℓ ρ * X ^ (2 * (aE k ρ j).toNat)) : K⟦X⟧) := by
  set d := ρ - 2 * (k + 1) * j with hd
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have ha := (abs_nonneg j).trans (aE_nonneg k ρ j hρa)
  have hc := cc_nonneg ℓ hℓ1 ρ
  set c := sx (K := K) ((ℓ : ℤ) - ρ) (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * aE k ρ j)
  have h2 := ((hasSum_N2 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).mul_left c)
  have h1 := ((hasSum_N1 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).mul_left (-c))
  rw [← (Equiv.subRight j).hasSum_iff] at h1 h2
  have := hasSum_split k ℓ hℓ1 hℓ (gJB_off k ℓ d) (h2.congr_fun ?_) (h1.congr_fun ?_)
  · convert this using 1
    have hcc : sx ((ℓ : ℤ) - ρ) (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1) * sx 0 (2 * aE k ρ j) = c := by
      rw [sx_mul hc (by linarith)]; exact sx_congr ⟨0, by ring⟩ (by ring)
    rw [Cco, Nk_eq k ℓ hℓ1 hℓ ρ hρ1 hρ, X_pow_two_toNat _ ha, ← sx]
    linear_combination (-(∑' n, (X : K⟦X⟧) ^ (2 * (e1 k ρ (2 * ℓ) n).toNat)) +
      ∑' n, (X : K⟦X⟧) ^ (2 * (e2 k ρ (2 * ℓ) n).toNat)) * hcc
  · intro t
    have he := e2_ge k ρ ℓ (t - j) hρ1 hρ (by omega) (by omega)
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [gJB_plus k ℓ hℓ1 hℓ, X_pow_two_toNat _ (by linarith [abs_nonneg (t - j)]),
      sx_mul (by linarith) (by linarith [abs_nonneg (t - j)])]
    refine sx_congr ⟨ρ - (k + 1) * j, by rw [hd]; ring⟩ ?_
    rw [hd, ebp, e2, aE]; ring
  · intro t
    have he := e1_ge k ρ ℓ (t - j) hρ1 hρ (by omega) (by omega)
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [gJB_minus k ℓ hℓ1 hℓ, X_pow_two_toNat _ (by linarith [abs_nonneg (t - j)]), neg_mul,
      sx_mul (by linarith) (by linarith [abs_nonneg (t - j)]), neg_sx]
    refine sx_congr ⟨ρ - (k + 1) * j, by rw [hd]; ring⟩ ?_
    rw [hd, ebm, e1, aE]; ring

/-- Case `d = −ρ − 2(k+1)j`. -/
lemma hasSum_caseB (ρ j : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (gJB k ℓ (-ρ - 2 * (k + 1) * j)) (Cco k ℓ ρ * X ^ (2 * (aE k (-ρ) j).toNat) : K⟦X⟧) := by
  set d := -ρ - 2 * (k + 1) * j with hd
  have hρa : |-ρ| ≤ k := by rw [abs_neg, abs_of_pos (by omega)]; exact hρ
  have ha := (abs_nonneg j).trans (aE_nonneg k (-ρ) j hρa)
  have hc := cc_nonneg ℓ hℓ1 ρ
  set c := sx (K := K) ((ℓ : ℤ) - ρ) (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * aE k (-ρ) j)
  have h1 := ((hasSum_N1 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).mul_left c)
  have h2 := ((hasSum_N2 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).mul_left (-c))
  rw [← (Equiv.subLeft j).hasSum_iff] at h1 h2
  have := hasSum_split k ℓ hℓ1 hℓ (gJB_off k ℓ d) (h1.congr_fun ?_) (h2.congr_fun ?_)
  · convert this using 1
    have hcc : sx ((ℓ : ℤ) - ρ) (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1) * sx 0 (2 * aE k (-ρ) j) = c := by
      rw [sx_mul hc (by linarith)]; exact sx_congr ⟨0, by ring⟩ (by ring)
    rw [Cco, Nk_eq k ℓ hℓ1 hℓ ρ hρ1 hρ, X_pow_two_toNat _ ha, ← sx]
    linear_combination (∑' n, (X : K⟦X⟧) ^ (2 * (e1 k ρ (2 * ℓ) n).toNat) -
      ∑' n, (X : K⟦X⟧) ^ (2 * (e2 k ρ (2 * ℓ) n).toNat)) * hcc
  · intro t
    have he := e1_ge k ρ ℓ (j - t) hρ1 hρ (by omega) (by omega)
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    rw [gJB_plus k ℓ hℓ1 hℓ, X_pow_two_toNat _ (by linarith [abs_nonneg (j - t)]),
      sx_mul (by linarith) (by linarith [abs_nonneg (j - t)])]
    refine sx_congr ⟨-(k + 1) * j, by rw [hd]; ring⟩ ?_
    rw [hd, ebp, e1, aE]; ring
  · intro t
    have he := e2_ge k ρ ℓ (j - t) hρ1 hρ (by omega) (by omega)
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    rw [gJB_minus k ℓ hℓ1 hℓ, X_pow_two_toNat _ (by linarith [abs_nonneg (j - t)]), neg_mul,
      sx_mul (by linarith) (by linarith [abs_nonneg (j - t)]), neg_sx]
    refine sx_congr ⟨-(k + 1) * j, by rw [hd]; ring⟩ ?_
    rw [hd, ebm, e2, aE]; ring

/-- The cases `d ≡ 0` and `d ≡ k + 1 mod 2(k+1)`: the two progressions cancel. -/
lemma hasSum_caseC (d j c : ℤ) (hd : d = c - 2 * (k + 1) * j) (hc : c = 0 ∨ c = k + 1) :
    HasSum (gJB (K := K) k ℓ d) 0 := by
  set w := 2 * j - (if c = 0 then 0 else 1) with hw
  have hS : Summable fun t ↦ (gJB (K := K) k ℓ d ((2 * k + 1) * t + ℓ - 1)) := by
    simp_rw [gJB_plus k ℓ hℓ1 hℓ]
    have hsq := fun t : ℤ ↦ sq_nonneg ((2 * k + 1) * t + ℓ + d)
    exact summable_sx _ fun t ↦ (ebp_ge k ℓ hℓ1 hℓ t).trans (by linarith [hsq t])
  have hA := hS.hasSum
  have hB : HasSum (fun t ↦ gJB (K := K) k ℓ d ((2 * k + 1) * t - ℓ - 1))
      (-∑' t, gJB k ℓ d ((2 * k + 1) * t + ℓ - 1)) := by
    rw [← (Equiv.subLeft w).hasSum_iff]
    refine hA.neg.congr_fun fun t ↦ ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    rw [gJB_plus k ℓ hℓ1 hℓ, gJB_minus k ℓ hℓ1 hℓ, neg_sx]
    refine sx_congr ⟨0, by ring⟩ ?_
    rw [hw, ebp, ebm, hd]
    rcases hc with rfl | rfl
    · simp only [↓reduceIte]; ring
    · simp only [show ((k : ℤ) + 1 = 0) = False by apply propext; constructor <;> intro h <;>
        [omega; exact h.elim], ↓reduceIte]
      ring
  simpa using hasSum_split k ℓ hℓ1 hℓ (gJB_off k ℓ d) hA hB

end cases

/-! ## The coefficient of `z^d` on the left -/

/-- The coefficient of `z^d` in `Σ_ρ (Q)∞C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ})`. -/
noncomputable def lhsC (k ℓ : ℕ) (d : ℤ) (B : ℕ) : K⟦X⟧ :=
  ∑ ρ ∈ Icc 1 k, Cco k ℓ ρ * (ϑc k ρ d (win B) - ϑc k (-ρ) d (win B))

lemma ϑc_zero_of (k : ℕ) (ρ d c j : ℤ) (S : Finset ℤ) (hd : d = c - 2 * (k + 1) * j)
    (hc : |ρ - c| < 2 * (k + 1)) (hne : ρ ≠ c) : (ϑc k ρ d S : K⟦X⟧) = 0 := by
  refine ϑc_none k ρ d S fun j' h ↦ hne ?_
  have := mul_eq_small (a := ρ - c) (w := j' - j) (M := 2 * (k + 1)) (by positivity)
    (by rw [hd] at h; linarith) hc
  have : j' = j := by omega
  subst this; linarith

lemma mem_win_of (k : ℕ) (ρ d j : ℤ) (h : ρ - 2 * (k + 1) * j = d) (hρ : |ρ| ≤ k) :
    j ∈ win (d.natAbs + k) := by
  rw [win, mem_Icc]
  push_cast
  have := neg_abs_le ρ; have := le_abs_self ρ; have := neg_abs_le d; have := le_abs_self d
  have hk : (0 : ℤ) ≤ k := by positivity
  rcases le_or_gt 0 j with hj | hj
  · constructor <;> nlinarith [mul_nonneg hk hj]
  · constructor <;> nlinarith [mul_nonneg hk (le_of_lt (neg_pos.2 hj))]

lemma lhs_zero (k ℓ : ℕ) (d c j : ℤ) (hd : d = c - 2 * (k + 1) * j) (hc : c = 0 ∨ c = k + 1) :
    (lhsC k ℓ d (d.natAbs + k) : K⟦X⟧) = 0 := by
  refine sum_eq_zero fun ρ hρ ↦ ?_
  rw [mem_Icc] at hρ
  rw [ϑc_zero_of k ρ d c j _ hd (by rw [abs_lt]; omega) (by omega),
    ϑc_zero_of k (-ρ) d c j _ hd (by rw [abs_lt]; omega) (by omega), sub_zero, mul_zero]

lemma lhs_pos (k ℓ : ℕ) (d c j : ℤ) (hd : d = c - 2 * (k + 1) * j) (h1 : 1 ≤ c) (h2 : c ≤ k) :
    (lhsC k ℓ d (d.natAbs + k) : K⟦X⟧) = Cco k ℓ c * X ^ (2 * (aE k c j).toNat) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
  rw [lhsC, sum_eq_single n]
  · rw [ϑc_of k n d j _ (by rw [hd]) (mem_win_of k n d j (by rw [hd])
      (by rw [abs_of_nonneg (by omega)]; exact h2)),
      ϑc_zero_of k (-(n : ℤ)) d n j _ hd (by rw [abs_lt]; omega) (by omega), sub_zero]
  · intro ρ hρ hne
    rw [mem_Icc] at hρ
    rw [ϑc_zero_of k ρ d n j _ hd (by rw [abs_lt]; omega) (by omega),
      ϑc_zero_of k (-ρ) d n j _ hd (by rw [abs_lt]; omega) (by omega), sub_zero, mul_zero]
  · intro h; exact absurd (mem_Icc.2 ⟨by omega, by omega⟩) h

lemma lhs_neg (k ℓ : ℕ) (d c j : ℤ) (hd : d = c - 2 * (k + 1) * j) (h1 : -(k : ℤ) ≤ c)
    (h2 : c ≤ -1) :
    (lhsC k ℓ d (d.natAbs + k) : K⟦X⟧) = -(Cco k ℓ (-c) * X ^ (2 * (aE k c j).toNat)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = -n := ⟨(-c).toNat, by omega⟩
  rw [lhsC, sum_eq_single n]
  · rw [neg_neg, ϑc_of k (-(n : ℤ)) d j _ (by rw [hd]) (mem_win_of k (-(n : ℤ)) d j (by rw [hd])
      (by rw [abs_neg, abs_of_nonneg (by omega)]; omega)),
      ϑc_zero_of k n d (-n) j _ hd (by rw [abs_lt]; omega) (by omega), zero_sub, mul_neg]
  · intro ρ hρ hne
    rw [mem_Icc] at hρ
    rw [ϑc_zero_of k ρ d (-n) j _ hd (by rw [abs_lt]; omega) (by omega),
      ϑc_zero_of k (-ρ) d (-n) j _ hd (by rw [abs_lt]; omega) (by omega), sub_zero, mul_zero]
  · intro h; exact absurd (mem_Icc.2 ⟨by omega, by omega⟩) h

/-- The coefficients of `z^d` agree: `Σ_m b_β(m)(−1)^{m+d+1}Q^{(m+d+1)²/2}` is minus the
coefficient on the left. -/
lemma hasSum_gJB (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (d : ℤ) :
    HasSum (gJB (K := K) k ℓ d) (-lhsC k ℓ d (d.natAbs + k)) := by
  have hM : (0 : ℤ) < 2 * (k + 1) := by positivity
  have e := Int.mul_ediv_add_emod d (2 * (k + 1))
  have h0 := Int.emod_nonneg d hM.ne'
  have h1 := Int.emod_lt_of_pos d hM
  set q := d / (2 * (k + 1))
  set r := d % (2 * (k + 1))
  obtain ⟨c, j, hd, hc1, hc2⟩ : ∃ c j : ℤ, d = c - 2 * (k + 1) * j ∧ -(k : ℤ) ≤ c ∧ c ≤ k + 1 := by
    rcases le_or_gt r (k + 1) with h | h
    · exact ⟨r, -q, by linarith, by omega, h⟩
    · exact ⟨r - 2 * (k + 1), -q - 1, by linarith, by omega, by omega⟩
  rcases (show c = 0 ∨ c = k + 1 ∨ (1 ≤ c ∧ c ≤ k) ∨ c ≤ -1 by omega) with hc | hc | hc | hc
  · rw [lhs_zero k ℓ d c j hd (Or.inl hc), neg_zero]
    exact hasSum_caseC k ℓ hℓ1 hℓ d j c hd (Or.inl hc)
  · rw [lhs_zero k ℓ d c j hd (Or.inr hc), neg_zero]
    exact hasSum_caseC k ℓ hℓ1 hℓ d j c hd (Or.inr hc)
  · rw [lhs_pos k ℓ d c j hd hc.1 hc.2, hd]
    exact hasSum_caseA k ℓ hℓ1 hℓ c j hc.1 hc.2
  · rw [lhs_neg k ℓ d c j hd hc1 hc, neg_neg, hd]
    have := hasSum_caseB (K := K) k ℓ hℓ1 hℓ (-c) j (by omega) (by omega)
    rwa [neg_neg] at this

/-! ## Lemma P136 -/

/-- `(Q)∞` in `K[[s]]`. -/
noncomputable def Qinf : K⟦X⟧ := ((X : K⟦X⟧) ^ 2; X ^ 2)_∞

lemma Qinf_mul_inv : (Qinf : K⟦X⟧) * Qinf⁻¹ = 1 := by
  refine PowerSeries.mul_inv_cancel _ ?_
  exact ((isUnit_qPochhammerInf isTopNil_X2 isTopNil_X2).map constantCoeff).ne_zero

/-- The matrix `C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)² + ℓ − 1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞` (v144). -/
noncomputable def Cm (k ℓ : ℕ) (ρ : ℤ) : K⟦X⟧ := Cco k ℓ ρ * Qinf⁻¹

lemma CT_sum_ϑ (k ℓ : ℕ) (d : ℤ) : CT ((∑ ρ ∈ Icc 1 k, ι (Cco k ℓ ρ) * (ϑ k ρ - ϑ k (-ρ))) *
    z (-d)) = (lhsC k ℓ d (d.natAbs + k) : K⟦X⟧) := by
  rw [sum_mul, map_sum, lhsC]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [mem_Icc] at hρ
  have hρa : |(ρ : ℤ)| ≤ k := by rw [abs_of_nonneg (by omega)]; exact_mod_cast hρ.2
  have hB : ∀ e : ℤ, |e| ≤ k → |d| + |e| ≤ ((d.natAbs + k : ℕ) : ℤ) := fun e he ↦ by
    push_cast; linarith
  rw [mul_assoc, CT_ι_mul, sub_mul, map_sub, CT_ϑ k ρ d hρa _ (hB _ hρa),
    CT_ϑ k (-ρ) d (by rwa [abs_neg]) _ (hB _ (by rwa [abs_neg]))]

/-- **Lemma P136** (v151). For `k ≥ 1`, `1 ≤ ℓ ≤ k`, `P = 2k + 1`, `β = P − 2ℓ`:
`Σ_{ρ=1}^{k} (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)(ϑ_ρ(z) − ϑ_{−ρ}(z)) = −z⁻¹J(z)B_β(z)`,
`J(z) = (Q)∞/E(z)`, and for every integer `r`
`E(z)·Σ_ρ C_{ℓ,ρ}G_{r,ρ}(z) = (z^{r−1} − z^{−r−1})·B_β(z)`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` any field; `Q^{1/2}`-powers as powers of `s`.
`N^{(k)}(ρ, σ)` as a `tsum` over `ℤ` (`Nk`), `J` and `B_β` as `tsum`s over `ℤ` (`J`, `Bβ`, with
`b_β` of v150, `bβ`); `J = (Q)∞/E` as `J·E = (Q)∞`. `C_{ℓ,ρ}` is `Cm`. The proof compares the
coefficients of `z^d` in the four classes of `d mod 2(k+1)`.

[formalises: v151 Lemma P136] -/
theorem lemmaP136 (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    ∑ ρ ∈ Icc 1 k, ι (Cco k ℓ ρ) * (ϑ k ρ - ϑ k (-ρ)) = -(z (-1) * J * Bβ (K := K) k ℓ) ∧
    (J : ZR K) * E = ι Qinf ∧
    ∀ r : ℤ, E * ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * G k r ρ =
      (z (r - 1) - z (-r - 1)) * Bβ (K := K) k ℓ := by
  have h1 : ∑ ρ ∈ Icc 1 k, ι (Cco k ℓ ρ) * (ϑ k ρ - ϑ k (-ρ)) =
      -(z (-1) * J * Bβ (K := K) k ℓ) := by
    refine ext_CT fun d ↦ ?_
    rw [CT_sum_ϑ, show -(z (-1) * J * Bβ k ℓ) * z (-d) = -(J * Bβ k ℓ * z (-(d + 1)) : ZR K) by
      rw [neg_add, z_add]; ring, map_neg,
      ((hasSum_CT_JB (K := K) k ℓ (d + 1)).unique (hasSum_gJB k ℓ hℓ1 hℓ d)), neg_neg]
  refine ⟨h1, J_mul_E, fun r ↦ ?_⟩
  have e : ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * G k r ρ = ι (Qinf⁻¹) * (z (-r) - z r) *
      ∑ ρ ∈ Icc 1 k, ι (Cco k ℓ ρ) * (ϑ k ρ - ϑ (K := K) k (-ρ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by rw [Cm, G, map_mul]; ring
  have hq : ι (Qinf⁻¹) * ι Qinf = (1 : ZR K) := by rw [← map_mul, mul_comm, Qinf_mul_inv, map_one]
  have hz1 : (z (-r) * z (-1) : ZR K) = z (-r - 1) := by rw [← z_add]; ring_nf
  have hz2 : (z r * z (-1) : ZR K) = z (r - 1) := by rw [← z_add]; ring_nf
  have hJ : (J : ZR K) * E = ι Qinf := J_mul_E
  rw [e, h1]
  linear_combination (-(ι (Qinf⁻¹)) * (z (-r) - z r) * z (-1) * Bβ (K := K) k ℓ) * hJ +
    (-(z (-r) - z r) * z (-1) * Bβ (K := K) k ℓ) * hq - Bβ (K := K) k ℓ * hz1 +
    Bβ (K := K) k ℓ * hz2

end MockTheta.RS
