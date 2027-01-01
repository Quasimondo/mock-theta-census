module

public import MockTheta.K145T142b
public import MockTheta.Bailey135T130
public import MockTheta.M29
import Mathlib.Tactic

/-!
# v145 Theorem 142 (c): `𝔘 = 𝔐₁ + r·𝔐₃`, `𝔘° = r·𝔐₂`, `𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃`, `𝔙° = Q·𝔐³₂`

The four identities with which Theorem 142 (c) opens, for every sequence `x` in place of the
lattice values (of at most exponential growth, so that all sums converge), and the whole
Theorem 142. The proof is the text's: Theorem 142 (a) at `1/Q` identifies the weights term by
term; the sums `𝔐_ρ`, `𝔐³_ρ` vanish at one parity of `κ`.
-/

open Finset Filter Function WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N2

open MockTheta.V152 MockTheta.Bailey13 MockTheta.Paths MockTheta.RS MockTheta.ZS
  MockTheta.Theorem31

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The term `κ` of `𝔑_{r,ρ}[x]`: the term of `𝔑_{r,ρ}` (`frakT`) with `x_κ` in place of `u_{−κ}`,
`Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·x_κ/(Q)_κ`. -/
noncomputable def n2_Nt (k : ℕ) (r ρ : ℤ) (x : ℕ → K⸨X⸩) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ * x κ * 𝓛 (Pinv κ)

/-- `𝔐_ρ[x] = Σ_κ Q^{(κ²−2κ−(ρ−1)²)/4}·X̃_κ(1, ρ)·x_κ/(Q)_κ` (v143 with `x_κ` for `u_{−κ}`). -/
noncomputable def n2_M (k : ℕ) (ρ : ℤ) (x : ℕ → K⸨X⸩) : K⸨X⸩ := ∑' κ : ℕ, n2_Nt k 1 ρ x κ

/-- The term `λ = κ − 1` of `𝔐³_ρ[x]`:
`Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, k + 1 − ρ)·x_κ/(Q)_{κ−1}`. -/
noncomputable def n2_M3t (k : ℕ) (ρ : ℤ) (x : ℕ → K⸨X⸩) (l : ℕ) : K⸨X⸩ :=
  sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
    Xt k l 1 ((k : ℤ) + 1 - ρ) * x (l + 1) * 𝓛 (Pinv l)

/-- `𝔐³_ρ[x] = Σ_{κ≥1} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, k + 1 − ρ)·x_κ/(Q)_{κ−1}` (v143
with `x_κ` for `u_{−κ}`). -/
noncomputable def n2_M3 (k : ℕ) (ρ : ℤ) (x : ℕ → K⸨X⸩) : K⸨X⸩ := ∑' l : ℕ, n2_M3t k ρ x l

/-- The lattice values `κ ↦ u_{−κ}` in `K((s))`. -/
noncomputable def n2_u (κ : ℕ) : K⸨X⸩ := 𝓛 (uK κ)

lemma n2_frakN (k : ℕ) (ρ : ℤ) : frakN (K := K) k 1 ρ = n2_M k ρ n2_u := rfl

lemma n2_frakM3 (k : ℕ) (ρ : ℤ) : frakM3 (K := K) k 0 ρ = n2_M3 k ρ n2_u := by
  rw [frakM3, n2_M3]
  congr 1
  funext l
  rw [frakM3t, n2_M3t, Lam_phiV_zero, n2_u]

lemma n2_sL : (sL : K⸨X⸩) = pp := by
  rw [sL, HahnSeries.ofPowerSeries_X]; rfl

lemma n2_Pinv (n : ℕ) :
    𝓛 (Pinv n) = (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n)⁻¹ := by
  rw [map_Pinv, Qt_eq2, n2_sL]

lemma n2_v_inv_pow (n : ℕ) : Valued.v ((pp : K⸨X⸩)⁻¹ ^ n) = exp (n : ℤ) := by
  rw [map_pow, map_inv₀, v_pp, ← exp_neg, neg_neg, ← exp_nsmul, nsmul_eq_mul, mul_one]

/-! ## The finitized characters of `M(3, 4)` at `1/Q` -/

/-- `t = r⁻¹`, `X̃_{2i}(1, 1)`. -/
noncomputable def n2_A (i : ℕ) : K⸨X⸩ := XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * i) 1 1

/-- `X̃_{2i}(1, 3)`. -/
noncomputable def n2_B (i : ℕ) : K⸨X⸩ := XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * i) 1 3

lemma n2_rec (t : K⸨X⸩) (ht : t ≠ 0) (i : ℕ) :
    XX (t ^ 2) 3 (2 * (i + 1)) 1 1 =
      XX (t ^ 2) 3 (2 * i) 1 1 + t ^ (2 * i + 2) * XX (t ^ 2) 3 (2 * i) 1 3 ∧
    XX (t ^ 2) 3 (2 * (i + 1)) 1 3 =
      XX (t ^ 2) 3 (2 * i) 1 3 + t ^ (2 * i) * XX (t ^ 2) 3 (2 * i) 1 1 := by
  constructor
  · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, kf_X3_1 t ht, show (3 : ℤ) + 1 - 1 = 3 by
      norm_num, kf_X3_23 t ht]
  · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, kf_X3_1 t ht, show (3 : ℤ) + 1 - 3 = 1 by
      norm_num, kf_X3_21 t ht]

/-- `ord X̃_{2i}(1, 1) ≥ −i²`, `ord X̃_{2i}(1, 3) ≥ 1 − i²` in `r`. -/
lemma n2_vAB (i : ℕ) :
    Valued.v (n2_A (K := K) i) ≤ exp ((i : ℤ) ^ 2) ∧
      Valued.v (n2_B (K := K) i) ≤ exp ((i : ℤ) ^ 2 - 1) := by
  have ht : (pp : K⸨X⸩)⁻¹ ≠ 0 := inv_ne_zero pp_ne_zero
  induction i with
  | zero =>
    rw [n2_A, n2_B, XX_zero_L _ 3 _ _ (by norm_num) (by norm_num),
      XX_zero_L _ 3 _ _ (by norm_num) (by norm_num)]
    simp
  | succ i ih =>
    obtain ⟨e1, e3⟩ := n2_rec _ ht i
    rw [n2_A, n2_B, e1, e3]
    rw [n2_A, n2_B] at ih
    have hi : (0 : ℤ) ≤ i := i.cast_nonneg
    constructor
    · refine Valuation.map_add_le _ (ih.1.trans (exp_le_exp.2 (by push_cast; nlinarith))) ?_
      rw [map_mul, n2_v_inv_pow]
      refine (mul_le_mul' le_rfl ih.2).trans ?_
      rw [← exp_add, exp_le_exp]; push_cast; nlinarith
    · refine Valuation.map_add_le _ (ih.2.trans (exp_le_exp.2 (by push_cast; nlinarith))) ?_
      rw [map_mul, n2_v_inv_pow]
      refine (mul_le_mul' le_rfl ih.1).trans ?_
      rw [← exp_add, exp_le_exp]; push_cast; nlinarith

/-- `r^{i²}·(−r⁻¹; Q⁻¹)_i = (−r; Q)_i`. -/
lemma n2_P1 (i : ℕ) :
    (pp : K⸨X⸩) ^ i ^ 2 * (-(pp : K⸨X⸩)⁻¹; (pp : K⸨X⸩)⁻¹ ^ 2)_i = (-pp; (pp : K⸨X⸩) ^ 2)_i := by
  have h0 := pp_ne_zero (K := K)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ← ih, show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring,
      pow_add]
    have : (pp : K⸨X⸩) ^ (2 * i + 1) * (1 - -(pp : K⸨X⸩)⁻¹ * ((pp : K⸨X⸩)⁻¹ ^ 2) ^ i) =
        1 - -pp * (pp ^ 2) ^ i := by
      rw [← pow_mul, ← pow_mul, inv_pow]
      field_simp
      ring
    rw [← this]; ring

/-- `Q^{i(i+1)/2}·(−Q⁻¹; Q⁻¹)_i = (−Q; Q)_i`. -/
lemma n2_P2 (i : ℕ) :
    (pp : K⸨X⸩) ^ (i ^ 2 + i) * (-(pp : K⸨X⸩)⁻¹ ^ 2; (pp : K⸨X⸩)⁻¹ ^ 2)_i =
      (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i := by
  have h0 := pp_ne_zero (K := K)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ← ih,
      show (i + 1) ^ 2 + (i + 1) = (i ^ 2 + i) + (2 * i + 2) by ring, pow_add]
    have : (pp : K⸨X⸩) ^ (2 * i + 2) * (1 - -(pp : K⸨X⸩)⁻¹ ^ 2 * ((pp : K⸨X⸩)⁻¹ ^ 2) ^ i) =
        1 - -pp ^ 2 * (pp ^ 2) ^ i := by
      rw [← pow_mul, ← pow_mul, inv_pow, inv_pow]
      field_simp
      ring
    rw [← this]; ring

/-- `X̃_{2i}(1, 1) + r⁻¹X̃_{2i}(1, 3) = r^{−i²}(−r; Q)_i` (Theorem 142 (a) at `1/Q`). -/
lemma n2_AB (i : ℕ) :
    (pp : K⸨X⸩) ^ i ^ 2 * (n2_A i + (pp : K⸨X⸩)⁻¹ * n2_B i) = (-pp; (pp : K⸨X⸩) ^ 2)_i := by
  rw [n2_A, n2_B, (theorem142_a _ (inv_ne_zero pp_ne_zero) i).1, n2_P1]

/-- `X̃_{2i+1}(1, 2) = Q^{−i(i+1)/2}(−Q; Q)_i`. -/
lemma n2_C (i : ℕ) :
    (pp : K⸨X⸩) ^ (i ^ 2 + i) * XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * i + 1) 1 2 =
      (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i := by
  rw [(theorem142_a _ (inv_ne_zero pp_ne_zero) i).2.1, n2_P2]

lemma n2_vC (i : ℕ) :
    Valued.v (XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * i + 1) 1 2) ≤ exp ((i : ℤ) ^ 2 + i) := by
  have h := n2_C (K := K) i
  have hp : (pp : K⸨X⸩) ^ (i ^ 2 + i) ≠ 0 := pow_ne_zero _ pp_ne_zero
  rw [← eq_inv_mul_iff_mul_eq₀ hp] at h
  rw [h, map_mul, map_inv₀, map_pow, v_pp]
  refine (mul_le_mul' le_rfl (bp_v_pochNegQ i)).trans ?_
  rw [mul_one, ← exp_nsmul, ← exp_neg, exp_le_exp]
  ring_nf; exact le_rfl

/-! ## Sums over one parity, summability -/

lemma n2_tsum_even (f : ℕ → K⸨X⸩) (h : ∀ i, f (2 * i + 1) = 0) :
    ∑' κ, f κ = ∑' i, f (2 * i) := by
  refine ((Injective.tsum_eq (g := fun i : ℕ ↦ 2 * i) (fun a b h ↦ by simpa using h)
    (f := f) fun κ hκ ↦ ?_)).symm
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' κ
  · exact ⟨i, rfl⟩
  · exact absurd (h i) hκ

lemma n2_tsum_odd (f : ℕ → K⸨X⸩) (h : ∀ i, f (2 * i) = 0) :
    ∑' κ, f κ = ∑' i, f (2 * i + 1) := by
  refine ((Injective.tsum_eq (g := fun i : ℕ ↦ 2 * i + 1) (fun a b h ↦ by simpa using h)
    (f := f) fun κ hκ ↦ ?_)).symm
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' κ
  · exact absurd (h i) hκ
  · exact ⟨i, rfl⟩

lemma n2_summ (f : ℕ → K⸨X⸩) (a b : ℤ)
    (h : ∀ i : ℕ, Valued.v (f i) ≤ exp (-(i : ℤ) ^ 2 + a * i + b)) : Summable f := by
  refine LaurentSeries.summable_of_valuation_le ((a + 1) ^ 2 + b) fun i ↦ (h i).trans ?_
  rw [exp_le_exp]
  nlinarith [sq_nonneg (2 * (i : ℤ) - (a + 1)), sq_nonneg (a + 1)]

/-- The valuation of `r^e·X·x_κ/(Q)_m`. -/
lemma n2_vterm (e : ℤ) (X0 y : K⸨X⸩) (m : ℕ) (a b : ℤ) (hX : Valued.v X0 ≤ exp a)
    (hy : Valued.v y ≤ exp b) :
    Valued.v ((pp : K⸨X⸩) ^ e * X0 * y * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_m)⁻¹) ≤
      exp (-e + a + b) := by
  rw [map_mul, map_mul, map_mul, bp_v_zpow, map_inv₀, bp_isBase2.v_poch, inv_one, mul_one]
  refine (mul_le_mul' (mul_le_mul' le_rfl hX) hy).trans_eq ?_
  rw [← exp_add, ← exp_add]

lemma n2_div2 (a b : ℤ) (h : a = 2 * b) : a / 2 = b := by
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]

/-! ## The four identities -/

variable (x : ℕ → K⸨X⸩)

/-- `𝔘 = 𝔐₁ + r·𝔐₃`. -/
lemma n2_U (c : ℤ) (hx : ∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) :
    bp_U x = n2_M 3 1 x + pp * n2_M 3 3 x := by
  have h0 := pp_ne_zero (K := K)
  have e1 : ∀ i : ℕ, n2_Nt 3 1 1 x (2 * i) = (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 2 * i) * n2_A i *
      x (2 * i) * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i))⁻¹ := fun i ↦ by
    rw [n2_Nt, n2_div2 _ (2 * (i : ℤ) ^ 2 - 2 * i) (by push_cast; ring), Xt_eq, n2_Pinv, n2_sL,
      n2_A]
  have e3 : ∀ i : ℕ, n2_Nt 3 1 3 x (2 * i) =
      (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 2 * i - 2) * n2_B i *
      x (2 * i) * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i))⁻¹ := fun i ↦ by
    rw [n2_Nt, n2_div2 _ (2 * (i : ℤ) ^ 2 - 2 * i - 2) (by push_cast; ring), Xt_eq, n2_Pinv,
      n2_sL, n2_B]
  have s1 : Summable fun i : ℕ ↦ n2_Nt 3 1 1 x (2 * i) := by
    refine n2_summ _ (2 + 2 * c) c fun i ↦ ?_
    rw [e1]
    refine (n2_vterm _ _ _ _ _ _ (n2_vAB i).1 (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have s3 : Summable fun i : ℕ ↦ n2_Nt 3 1 3 x (2 * i) := by
    refine n2_summ _ (2 + 2 * c) (c + 1) fun i ↦ ?_
    rw [e3]
    refine (n2_vterm _ _ _ _ _ _ (n2_vAB i).2 (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have z : ∀ ρ : ℤ, ρ = 1 ∨ ρ = 3 → ∀ i : ℕ, n2_Nt 3 1 ρ x (2 * i + 1) = 0 := by
    intro ρ hρ i
    rw [n2_Nt, Xt_eq_zero_of_not_dvd 3 _ ρ (by push_cast; rcases hρ with rfl | rfl <;> omega)]
    ring
  rw [n2_M, n2_M, n2_tsum_even _ (z 1 (Or.inl rfl)), n2_tsum_even _ (z 3 (Or.inr rfl)),
    ← s3.tsum_mul_left, ← s1.tsum_add (s3.mul_left _), bp_U]
  congr 1
  funext i
  rw [e1, e3, ← n2_AB]
  have hz : (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 2 * i) =
      pp ^ ((i : ℤ) ^ 2 - 2 * i) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_add₀ h0]; push_cast; ring_nf
  have hz2 : (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 2 * i - 2) =
      pp ^ ((i : ℤ) ^ 2 - 2 * i) * pp ^ (i ^ 2) * pp⁻¹ * pp⁻¹ := by
    rw [← zpow_natCast, ← zpow_add₀ h0, ← zpow_neg_one, mul_assoc, ← zpow_add₀ h0,
      ← zpow_add₀ h0]
    push_cast; ring_nf
  rw [hz, hz2]
  field_simp

/-- `𝔘° = r·𝔐₂`. -/
lemma n2_Uo (c : ℤ) (hx : ∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) :
    bp_Uo x = pp * n2_M 3 2 x := by
  have h0 := pp_ne_zero (K := K)
  have e2 : ∀ i : ℕ, n2_Nt 3 1 2 x (2 * i + 1) = (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 1) *
      XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * i + 1) 1 2 * x (2 * i + 1) *
      (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i + 1))⁻¹ := fun i ↦ by
    rw [n2_Nt, n2_div2 _ (2 * (i : ℤ) ^ 2 - 1) (by push_cast; ring), Xt_eq, n2_Pinv, n2_sL]
  have s2 : Summable fun i : ℕ ↦ n2_Nt 3 1 2 x (2 * i + 1) := by
    refine n2_summ _ (1 + 2 * c) (1 + 2 * c) fun i ↦ ?_
    rw [e2]
    refine (n2_vterm _ _ _ _ _ _ (n2_vC i) (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have z : ∀ i : ℕ, n2_Nt 3 1 2 x (2 * i) = 0 := by
    intro i
    rw [n2_Nt, Xt_eq_zero_of_not_dvd 3 _ 2 (by push_cast; omega)]
    ring
  rw [n2_M, n2_tsum_odd _ z, ← s2.tsum_mul_left, bp_Uo]
  congr 1
  funext i
  rw [e2]
  have hC := n2_C (K := K) i
  have hz : (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 1) =
      pp ^ (i ^ 2 - i) * pp ^ (i ^ 2 + i) * pp⁻¹ := by
    have hi : i ≤ i ^ 2 := by nlinarith
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h0, ← zpow_neg_one, ← zpow_add₀ h0]
    push_cast [hi]; ring_nf
  rw [hz, ← hC]
  field_simp

/-- `𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃`. -/
lemma n2_V (c : ℤ) (hx : ∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) :
    bp_Vs x = pp ^ 4 * n2_M3 3 1 x + pp ^ 5 * n2_M3 3 3 x := by
  have h0 := pp_ne_zero (K := K)
  have e1 : ∀ i : ℕ, n2_M3t 3 1 x (2 * i) =
      (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 4 * i - 5) * n2_B i *
      x (2 * i + 1) * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i))⁻¹ := fun i ↦ by
    rw [n2_M3t, n2_div2 _ (2 * (i : ℤ) ^ 2 - 4 * i - 5) (by push_cast; ring), Xt_eq, n2_Pinv,
      n2_sL, n2_B]
    norm_num
  have e3 : ∀ i : ℕ, n2_M3t 3 3 x (2 * i) =
      (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 4 * i - 5) * n2_A i *
      x (2 * i + 1) * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i))⁻¹ := fun i ↦ by
    rw [n2_M3t, n2_div2 _ (2 * (i : ℤ) ^ 2 - 4 * i - 5) (by push_cast; ring), Xt_eq, n2_Pinv,
      n2_sL, n2_A]
    norm_num
  have s1 : Summable fun i : ℕ ↦ n2_M3t 3 1 x (2 * i) := by
    refine n2_summ _ (4 + 2 * c) (4 + 2 * c) fun i ↦ ?_
    rw [e1]
    refine (n2_vterm _ _ _ _ _ _ (n2_vAB i).2 (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have s3 : Summable fun i : ℕ ↦ n2_M3t 3 3 x (2 * i) := by
    refine n2_summ _ (4 + 2 * c) (5 + 2 * c) fun i ↦ ?_
    rw [e3]
    refine (n2_vterm _ _ _ _ _ _ (n2_vAB i).1 (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have z : ∀ ρ : ℤ, ρ = 1 ∨ ρ = 3 → ∀ i : ℕ, n2_M3t 3 ρ x (2 * i + 1) = 0 := by
    intro ρ hρ i
    rw [n2_M3t, Xt_eq_zero_of_not_dvd 3 _ _ (by push_cast; rcases hρ with rfl | rfl <;> omega)]
    ring
  rw [n2_M3, n2_M3, n2_tsum_even _ (z 1 (Or.inl rfl)), n2_tsum_even _ (z 3 (Or.inr rfl)),
    ← s1.tsum_mul_left, ← s3.tsum_mul_left, ← (s1.mul_left _).tsum_add (s3.mul_left _), bp_Vs]
  congr 1
  funext i
  rw [e1, e3, ← n2_AB]
  have hz : (pp : K⸨X⸩) ^ (2 * (i : ℤ) ^ 2 - 4 * i - 5) =
      pp ^ ((i : ℤ) ^ 2 - 4 * i) * pp ^ (((i ^ 2 : ℕ)) : ℤ) * pp ^ (-5 : ℤ) := by
    rw [← zpow_add₀ h0, ← zpow_add₀ h0]; push_cast; ring_nf
  rw [hz, zpow_natCast, zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
  field_simp
  ring

/-- `𝔙° = Q·𝔐³₂`. -/
lemma n2_Vo (c : ℤ) (hx : ∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) :
    bp_Vo x = pp ^ 2 * n2_M3 3 2 x := by
  have h0 := pp_ne_zero (K := K)
  have e2 : ∀ m : ℕ, n2_M3t 3 2 x (2 * m + 1) =
      (pp : K⸨X⸩) ^ (2 * (m : ℤ) ^ 2 - 2 * m - 6) *
      XX ((pp : K⸨X⸩)⁻¹ ^ 2) 3 (2 * m + 1) 1 2 * x (2 * (m + 1)) *
      (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * m + 1))⁻¹ := fun m ↦ by
    rw [n2_M3t, n2_div2 _ (2 * (m : ℤ) ^ 2 - 2 * m - 6) (by push_cast; ring), Xt_eq, n2_Pinv,
      n2_sL, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    norm_num
  have s2 : Summable fun m : ℕ ↦ n2_M3t 3 2 x (2 * m + 1) := by
    refine n2_summ _ (3 + 2 * c) (6 + 3 * c) fun m ↦ ?_
    rw [e2]
    refine (n2_vterm _ _ _ _ _ _ (n2_vC m) (hx _)).trans (exp_le_exp.2 ?_)
    push_cast; nlinarith
  have z : ∀ i : ℕ, n2_M3t 3 2 x (2 * i) = 0 := by
    intro i
    rw [n2_M3t, Xt_eq_zero_of_not_dvd 3 _ _ (by push_cast; omega)]
    ring
  rw [n2_M3, n2_tsum_odd _ z, ← s2.tsum_mul_left, bp_Vo]
  refine tsum_congr fun m ↦ ?_
  rw [e2]
  have hC := n2_C (K := K) m
  have hz : (pp : K⸨X⸩) ^ 2 * (pp : K⸨X⸩) ^ (2 * (m : ℤ) ^ 2 - 2 * m - 6) =
      pp ^ (((m + 1 : ℕ) : ℤ) ^ 2 - 5 * ((m + 1 : ℕ) : ℤ)) * pp ^ (m ^ 2 + m) := by
    rw [← zpow_natCast _ 2, ← zpow_natCast _ (m ^ 2 + m), ← zpow_add₀ h0, ← zpow_add₀ h0]
    push_cast; ring_nf
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hz, ← hC]
  field_simp

lemma n2_v_u (κ : ℕ) : Valued.v (n2_u (K := K) κ) ≤ exp ((0 : ℤ) * (κ + 1)) := by
  rw [zero_mul, exp_zero]; exact v_coe_le_one _

/-- **Theorem 142 (c)** (v145): `𝔘 = 𝔐₁ + r·𝔐₃`, `𝔘° = r·𝔐₂`, `𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃`,
`𝔙° = Q·𝔐³₂`, for every sequence `x` in place of the lattice values (`𝔘 = 𝔘[x]` etc. of v135,
`bp_U`, `bp_Uo`, `bp_Vs`, `bp_Vo`; `𝔐_ρ = 𝔐_ρ[x]`, `𝔐³_ρ = 𝔐³_ρ[x]` of v143 with `x_κ` for
`u_{−κ}`, `n2_M`, `n2_M3`); and for `ℓ = 1, 2, 3` the collapse `R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ`,
`R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ` at the lattice values `x_κ = u_{−κ}` (`n2_u`).

Scope: in `K((s))`, `r = Q^{1/2} = s` (`pp = sL`), `Q = s²`, `K` a field (`2 ≠ 0` for the
collapse). The four identities are stated for every `x` with `ord_r x_κ ≥ −c(κ + 1)` for some
`c` (at most exponential growth; the lattice values have `c = 0`, `n2_v_u`), which makes every
sum converge; the text says "for every sequence x" without a convergence condition. Proof of the
four identities as in the text (Theorem 142 (a) at `1/Q`, term by term); the collapse is
`MockTheta.V152.theorem142_c` (through Theorem 143 of v146), with `frakN 3 1 ρ = 𝔐_ρ[u]` and
`frakM3 3 0 ρ = 𝔐³_ρ[u]` (`n2_frakN`, `n2_frakM3`).

[formalises: v145 Theorem 142 (c)] -/
theorem theorem142_c (h2 : (2 : K) ≠ 0) :
    (∀ (x : ℕ → K⸨X⸩) (c : ℤ), (∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) →
      bp_U x = n2_M 3 1 x + pp * n2_M 3 3 x ∧ bp_Uo x = pp * n2_M 3 2 x ∧
      bp_Vs x = pp ^ 4 * n2_M3 3 1 x + pp ^ 5 * n2_M3 3 3 x ∧
      bp_Vo x = pp ^ 2 * n2_M3 3 2 x) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 3 →
      ruleB 1 ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * n2_M 3 ρ n2_u ∧
      R3 1 ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * n2_M3 3 ρ n2_u := by
  refine ⟨fun x c hx ↦ ⟨n2_U x c hx, n2_Uo x c hx, n2_V x c hx, n2_Vo x c hx⟩,
    fun ℓ h1 h3 ↦ ?_⟩
  simp only [← n2_frakN, ← n2_frakM3]
  exact V152.theorem142_c h2 ℓ h1 h3

/-- **Theorem 142** (v145), whole: (a) the finitized characters of `M(3, 4)` are finite products
(`MockTheta.Paths.theorem142_a`); (b) `(Q)∞Z_ℓ` and `(Q)∞ζ_ℓ` are characters of `M(4, 7)`
(`MockTheta.Bailey13.theorem142_b`); (c) `𝔘 = 𝔐₁ + r·𝔐₃`, `𝔘° = r·𝔐₂`,
`𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃`, `𝔙° = Q·𝔐³₂` and the collapse `R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ`,
`R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ` (`theorem142_c`).

Scope: as the parts: (a) over any field with `Q = t²`, `t ≠ 0`; (b) in `K⸨X⸩` over any field,
`r = X`, `Q = X²` for `Z_ℓ` and `Q = X` for `ζ_ℓ`; (c) in `K((s))`, `r = s`, `Q = s²`, `2 ≠ 0`
in `K`, the four identities for every sequence `x` of at most exponential growth, the collapse
through Theorem 143 of v146 rather than Theorem 125.

[formalises: v145 Theorem 142] -/
theorem theorem142 (h2 : (2 : K) ≠ 0) :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → ∀ i : ℕ,
      XX (t ^ 2) 3 (2 * i) 1 1 + t * XX (t ^ 2) 3 (2 * i) 1 3 = (-t; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 1 2 = (-t ^ 2; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i) 2 2 = (-t ^ 2; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 2 3 + t * XX (t ^ 2) 3 (2 * i + 1) 2 1 = (-t; t ^ 2)_(i + 1) ∧
      (t ^ 2) ^ (-(i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 3 +
        t * (t ^ 2) ^ (1 - (i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 1 = (-t; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 3 2 = (t ^ 2) ^ i * (-t ^ 2; t ^ 2)_i) ∧
    (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₁ =
      Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 2 + pp * pp ^ 2 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 2 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₂ =
      pp * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 4 + pp ^ 2 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 4 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₃ =
      pp * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 6 +
        (pp ^ 2) ^ 3 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 6 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₁ = Bailey13.kf_N (pp : K⸨X⸩) 2 2 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₂ = Bailey13.kf_N (pp : K⸨X⸩) 2 4 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₃ = pp * Bailey13.kf_N (pp : K⸨X⸩) 2 6) ∧
    (∀ (x : ℕ → K⸨X⸩) (c : ℤ), (∀ κ : ℕ, Valued.v (x κ) ≤ exp (c * (κ + 1))) →
      bp_U x = n2_M 3 1 x + pp * n2_M 3 3 x ∧ bp_Uo x = pp * n2_M 3 2 x ∧
      bp_Vs x = pp ^ 4 * n2_M3 3 1 x + pp ^ 5 * n2_M3 3 3 x ∧
      bp_Vo x = pp ^ 2 * n2_M3 3 2 x) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 3 →
      ruleB 1 ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * n2_M 3 ρ n2_u ∧
      R3 1 ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * n2_M3 3 ρ n2_u :=
  ⟨fun t ht i ↦ theorem142_a t ht i, Bailey13.theorem142_b, (theorem142_c h2).1,
    (theorem142_c h2).2⟩

end MockTheta.N2
