module

public import MockTheta.Theorem147
public import MockTheta.LemmaP140
public import MockTheta.LemmaP142
public import MockTheta.LemmaP144
import Mathlib.Tactic

/-!
# Theorem 148 (v153): the rule for the series `A_α`

For `k ≥ 1`, `1 ≤ ℓ ≤ k` and odd `1 ≤ α ≤ 2k + 1` (`d = (α − β)/2`, `β = 2k + 1 − 2ℓ`):
`−s·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}`.

The proof of the text: the term `λ` of `𝔐³_ρ[φ_α]` is `s^{−ρ}Y_λ(1, ρ′)·Λ[m_j·τ″H_λ]/(Q)_λ`;
Lemma P140 (ii) splits it into `M″[(U_{j+1} − U_j)H_λ]` and the constants
`Σ_i m_i(1/Q)·Σ(U_{j−1−i}H_λ)`; Lemma P142 sums both over `λ` and `ρ`; Lemma P143 folds the
sums of `𝒲` onto `𝒩⁻` (the pairs `a`, `P − a` cancel up to constants), and Lemma P144 gives the
values `m_i(1/Q)`.
-/

@[expose] public section

open Finset PowerSeries Filter
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## `Λ[τ″f]`, `U_c` and `Σ` in terms of `pairL` -/

lemma 𝓛_C_half : 𝓛 (C (2⁻¹ : K)) = (2 : K⸨X⸩)⁻¹ := by
  rw [HahnSeries.ofPowerSeries_C, map_inv₀, map_ofNat]

lemma qv_eq : ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) = (sL ^ 2)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, sU_val]

/-- `u_{−κ} = s^κ·(−½)CT[Θ·E·H_κ·L(sz)]` (Theorem 144 of v149). -/
lemma uZ_neg_CT (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    uZ (-(κ : ℤ)) = sL ^ κ * (-2⁻¹ * 𝓛 (CT (Θ * (E * Lsz * H κ)))) := by
  have h := Lam_tau_map h2 (Polynomial.X ^ κ : Polynomial K⟦X⟧)
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.X_pow_eq_monomial, tau_monomial, Lam_CT,
    Hsum_X_pow, map_mul, map_neg, 𝓛_C_half, one_mul, Units.val_inv_eq_inv_val, sU_val,
    show (Θ * (E * (H κ * Lsz)) : ZR K) = Θ * (E * Lsz * H κ) by ring] at h
  have hs : (sL : K⸨X⸩) ^ κ * (sL⁻¹) ^ κ = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ sL_ne_zero, one_pow]
  rw [← h, ← mul_assoc, hs, one_mul]

/-- `M″[f] = Λ[τ″f] = −½CT[Θ·E·L(sz)·𝐓f]`. -/
lemma Lam_tau2 (h2 : (2 : K) ≠ 0) (p : Polynomial K⸨X⸩) :
    Lam uZ (tau2 sU p) = -2⁻¹ * pairL (E * Lsz) (Traise p) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [tau2_add, map_add, hp, hp', Traise_add, pairL_add]; ring
  | monomial l c =>
    have ht : tau2 sU (Polynomial.monomial l c) =
        LaurentPolynomial.C (c * (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) ^ (l + 1)) *
          LaurentPolynomial.T ((l + 1 : ℕ) : ℤ) := by
      rw [tau2, tauP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow,
        ← map_pow, LaurentPolynomial.T_pow, pow_succ]
      simp only [map_mul]
      rw [show ((l + 1 : ℕ) : ℤ) = 1 + (l : ℤ) * 1 by push_cast; ring, LaurentPolynomial.T_add]
      simp only [map_pow]
      ring
    rw [ht, Lam_CT, Traise_monomial, pairL_monomial, uZ_neg_CT h2, qv_eq]
    have hs : (sL : K⸨X⸩) ^ (-(l : ℤ) - 1) = (sL ^ (l + 1))⁻¹ := by
      rw [show -(l : ℤ) - 1 = -((l + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have e : (((sL : K⸨X⸩) ^ 2)⁻¹) ^ (l + 1) = ((sL ^ (l + 1)) ^ 2)⁻¹ := by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [hs, e]
    have ht0 : (sL : K⸨X⸩) ^ (l + 1) ≠ 0 := pow_ne_zero _ sL_ne_zero
    generalize (sL : K⸨X⸩) ^ (l + 1) = t at ht0 ⊢
    field_simp

lemma bU_eq (c l : ℕ) :
    (bU c l : Polynomial K⸨X⸩) =
      UopA (((sU : (K⸨X⸩)ˣ) : K⸨X⸩) ^ 2) c (Polynomial.X ^ l) := by
  rw [bU, map_UopA, Polynomial.map_pow, Polynomial.map_X, sU_val, sq_sL]

lemma Traise_sub (b b' : Polynomial K⸨X⸩) : Traise (b - b') = Traise b - Traise b' := by
  rw [eq_sub_iff_add_eq, ← Traise_add, sub_add_cancel]

lemma pairL_sub (g : ZR K) (b b' : Polynomial K⸨X⸩) :
    pairL g (b - b') = pairL g b - pairL g b' := by
  rw [eq_sub_iff_add_eq, ← pairL_add, sub_add_cancel]

/-- `Σ(f) = ½CT[Θ·E·𝐓f]` (Lemma P141 (iii)). -/
lemma eval_one_pairL (h2 : (2 : K) ≠ 0) (b : Polynomial K⸨X⸩) :
    b.eval 1 = 2⁻¹ * pairL E (Traise b) :=
  ((lemmaP141.{_, 0} (K := K) h2).2.2.2.2 b).symm

/-! ## `𝔐³_ρ[φ_α]` -/

/-- The term `κ = λ + 1` of `𝔐³_ρ[φ_α]` (v144), `α = 2n + 1`:
`Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, ρ′)·(Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i})/(Q)_{κ−1}`, with
`Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i} = Λ_u[Q·x^λ·φ̃_α(x/Q)]`, `φ̃_α = φ_α` at `q = 1/Q` (`phiV`), and
`F(x) ↦ F(x/Q)` as `sb Q⁻¹`. -/
noncomputable def frakM3t (k n : ℕ) (ρ : ℤ) (l : ℕ) : K⸨X⸩ :=
  sL ^ ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2) *
    Xt k l 1 ((k : ℤ) + 1 - ρ) *
    Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T l *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n)) *
    𝓛 (Pinv l)

/-- `𝔐³_ρ[φ_α]` (v144), `α = 2n + 1`, in `K((s))`. -/
noncomputable def frakM3 (k n : ℕ) (ρ : ℤ) : K⸨X⸩ := ∑' l : ℕ, frakM3t k n ρ l

/-- `Λ[Q·x^λ·φ̃_α(x/Q)] = Q^{λ+1}·Λ[m_j(x/Q)·τ″Y^λ]`, `m_j = x′⁻¹φ̃_α(x′)`, `n = j + 1`. -/
lemma C_T_phi (n l : ℕ) :
    LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T l *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
    LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (sL ^ 2) ^ l) *
      (mX sU (n + 1) * tau2 sU (Polynomial.X ^ l)) := by
  have hT : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : LaurentPolynomial K⸨X⸩) = 1 :=
    T_neg_one_mul_T_one
  have hq : (((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ ^ (-1 : ℤ) : (K⸨X⸩)ˣ) : K⸨X⸩)) = sL ^ 2 := by
    rw [Units.val_zpow_eq_zpow_val, qv_eq, zpow_neg_one, inv_inv]
  rw [mX, mV_phiV, map_mul (sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹), sb_T, tau2, map_pow (tauP sU), tauP_X,
    mul_pow, ← map_pow,
    LaurentPolynomial.T_pow, mul_one, hq, qv_eq]
  have hc : (sL : K⸨X⸩) ^ 2 * (sL ^ 2) ^ l * sL ^ 2 * (sL ^ 2)⁻¹ * ((sL ^ 2)⁻¹) ^ l = sL ^ 2 := by
    have ha : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero _ sL_ne_zero
    have hb : ((sL : K⸨X⸩) ^ 2) ^ l ≠ 0 := pow_ne_zero _ ha
    rw [inv_pow]
    field_simp
  generalize sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (phiV (((sL : K⸨X⸩) ^ 2)⁻¹) n) = P
  rw [show LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (sL ^ 2) ^ l) *
      (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (-1) * P *
      (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2)⁻¹ * LaurentPolynomial.T 1 *
        (LaurentPolynomial.C (((sL : K⸨X⸩) ^ 2)⁻¹ ^ l) * LaurentPolynomial.T l))) =
      LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (sL ^ 2) ^ l * sL ^ 2 * (sL ^ 2)⁻¹ *
        ((sL ^ 2)⁻¹) ^ l) * (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) *
        LaurentPolynomial.T l * P by
    simp only [map_mul]; ring, hc, hT, mul_one]

/-- The term `λ` of `𝔐³_ρ[φ_α]` is `s^{−ρ}·Y_λ(1, ρ′)/(Q)_λ·Λ[m_j·τ″H_λ]` (Lemma P135 (i)). -/
lemma frakM3t_eq (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (l : ℕ) :
    frakM3t k n ρ l = sL ^ (-ρ) * 𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) *
      Lam uZ (mX sU (n + 1) * tau2 sU (Polynomial.X ^ l)) := by
  have hX := sL_Xt (K := K) k l 1 ((k : ℤ) + 1 - ρ) (by omega) (by omega)
  have he : (((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2) / 2 =
      ((l : ℤ) ^ 2 - 2 * l - ((k : ℤ) + 1 - ρ - 1) ^ 2) / 2 + (-(l : ℤ) - 2 - ρ) := by
    rw [show ((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2 =
      ((l : ℤ) ^ 2 - 2 * l - ((k : ℤ) + 1 - ρ - 1) ^ 2) + (-(l : ℤ) - 2 - ρ) * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  have hs := sL_ne_zero (K := K)
  rw [frakM3t, he, zpow_add₀ hs, C_T_phi, Lam_C_mul,
    show (sL : K⸨X⸩) ^ (((l : ℤ) ^ 2 - 2 * l - ((k : ℤ) + 1 - ρ - 1) ^ 2) / 2) *
      sL ^ (-(l : ℤ) - 2 - ρ) * Xt k l 1 ((k : ℤ) + 1 - ρ) =
      sL ^ (-(l : ℤ) - 2 - ρ) * (sL ^ (((l : ℤ) ^ 2 - 2 * l - ((k : ℤ) + 1 - ρ - 1) ^ 2) / 2) *
        Xt k l 1 ((k : ℤ) + 1 - ρ)) by ring, hX, map_mul (HahnSeries.ofPowerSeries ℤ K)]
  have e : (sL : K⸨X⸩) ^ (-(l : ℤ) - 2 - ρ) * sL ^ (-(l : ℤ)) * (sL ^ 2 * (sL ^ 2) ^ l) =
      sL ^ (-ρ) := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 1; push_cast; ring
  rw [← e]
  ring

/-! ## The split by Lemma P140 (ii) and the sums over `λ` and `ρ` -/

/-- The term `λ` of `R_c(ρ′)`: `Y_λ(1, ρ′)/(Q)_λ·M″[U_cH_λ]`. -/
noncomputable def Rt (k c : ℕ) (ρ : ℤ) (l : ℕ) : K⸨X⸩ :=
  𝓛 (Y k l 1 ρ * Pinv l) * (-2⁻¹ * pairL (E * Lsz) (Traise (bU c l)))

/-- The term `λ` of `S_c(ρ′)`: `Y_λ(1, ρ′)/(Q)_λ·Σ(U_cH_λ)`. -/
noncomputable def St (k c : ℕ) (ρ : ℤ) (l : ℕ) : K⸨X⸩ :=
  𝓛 (Y k l 1 ρ * Pinv l) * (2⁻¹ * pairL E (Traise (bU c l)))

/-- `m_{i−1}(x′ = 1/Q)`. -/
noncomputable def mv (i : ℕ) : K⸨X⸩ :=
  evU ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (mV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (i + 1))

lemma frakM3t_zero (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (l : ℕ) :
    frakM3t (K := K) k 0 ρ l = sL ^ (-ρ) * Rt k 0 ((k : ℤ) + 1 - ρ) l := by
  rw [frakM3t_eq k 0 ρ hρ1 hρ, lemmaP140_ii sU isSol_uZ 0, Ud, Lam_tau2 h2, Kc, sum_range_zero,
    add_zero, Rt, bU_eq]
  simp only [UopA]
  ring

lemma frakM3t_succ (h2 : (2 : K) ≠ 0) (k m : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (l : ℕ) :
    frakM3t (K := K) k (m + 1) ρ l = sL ^ (-ρ) * (Rt k (m + 1) ((k : ℤ) + 1 - ρ) l -
      Rt k m ((k : ℤ) + 1 - ρ) l +
      ∑ i ∈ range (m + 1), mv i * St k (m - i) ((k : ℤ) + 1 - ρ) l) := by
  rw [frakM3t_eq k (m + 1) ρ hρ1 hρ, lemmaP140_ii sU isSol_uZ (m + 1), Ud, Lam_tau2 h2, Kc,
    ← bU_eq, ← bU_eq, Traise_sub, pairL_sub]
  have hK : ∀ i ∈ range (m + 1), evU ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹
      (mV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (i + 1)) *
      (UopA (((sU : (K⸨X⸩)ˣ) : K⸨X⸩) ^ 2) (m + 1 - 1 - i) (Polynomial.X ^ l)).eval 1 =
      mv i * (2⁻¹ * pairL E (Traise (bU (m - i) l))) := fun i _ ↦ by
    rw [Nat.add_sub_cancel, ← bU_eq, eval_one_pairL h2, mv]
  rw [sum_congr rfl hK]
  have hS : ∑ i ∈ range (m + 1), mv i * St k (m - i) ((k : ℤ) + 1 - ρ) l =
      𝓛 (Y k l 1 ((k : ℤ) + 1 - ρ) * Pinv l) *
        ∑ i ∈ range (m + 1), mv i * (2⁻¹ * pairL E (Traise (bU (m - i) l))) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [St]; ring
  rw [hS, Rt, Rt]
  ring

lemma summable_frakM3t (h2 : (2 : K) ≠ 0) (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Summable (frakM3t (K := K) k n ρ) := by
  have hR : ∀ c, Summable (Rt (K := K) k c ((k : ℤ) + 1 - ρ)) := fun c ↦
    (lemmaP142_i h2 k c _ (by omega) (by omega)).2.2.1.summable
  have hS : ∀ c, Summable (St (K := K) k c ((k : ℤ) + 1 - ρ)) := fun c ↦
    (lemmaP142_i h2 k c _ (by omega) (by omega)).2.2.2.2.summable
  rcases n with _ | m
  · rw [show frakM3t (K := K) k 0 ρ = _ from funext (frakM3t_zero h2 k ρ hρ1 hρ)]
    exact (hR 0).mul_left _
  · rw [show frakM3t (K := K) k (m + 1) ρ = _ from funext (frakM3t_succ h2 k m ρ hρ1 hρ)]
    refine (((hR (m + 1)).sub (hR m)).add (summable_sum fun i _ ↦ (hS (m - i)).mul_left
      (mv i))).mul_left _

/-- `Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]` as the sum over `λ` of the sums over `ρ`. -/
lemma hasSum_frakM3 (h2 : (2 : K) ≠ 0) (k ℓ n : ℕ) :
    HasSum (fun l : ℕ ↦ ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3t k n ρ l)
      (∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3 k n ρ) :=
  hasSum_sum fun ρ hρ ↦ ((summable_frakM3t h2 k n ρ (by exact_mod_cast (mem_Icc.1 hρ).1)
    (by exact_mod_cast (mem_Icc.1 hρ).2)).hasSum).mul_left _

/-- `W_c = Σ_{n≥1} γ_n sⁿ·w_c(n)`. -/
noncomputable def Wc (k ℓ c : ℕ) : K⸨X⸩ := ∑' n : ℕ, 𝓛 (γ n) * sL ^ n * wβ k ℓ c n

/-- By Lemma P142: `Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α] = −½(W_{j+1} − W_j) + ½Σ_i m_{i−1}(1/Q)·w_{j−1−i}(0)`. -/
lemma sum_frakM3_succ (h2 : (2 : K) ≠ 0) (k ℓ m : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3 k (m + 1) ρ =
      -2⁻¹ * Wc k ℓ (m + 1) - -2⁻¹ * Wc k ℓ m +
        ∑ i ∈ range (m + 1), mv i * (2⁻¹ * wβ k ℓ (m - i) 0) := by
  have hA := fun c ↦ (lemmaP142_sums (K := K) h2 k ℓ hℓ1 hℓ c).2.1
  have hB := fun c ↦ (lemmaP142_sums (K := K) h2 k ℓ hℓ1 hℓ c).2.2
  have h := ((hA (m + 1)).sub (hA m)).add (hasSum_sum fun i (_ : i ∈ range (m + 1)) ↦
    (hB (m - i)).mul_left (mv i))
  refine (hasSum_frakM3 h2 k ℓ (m + 1)).unique (h.congr_fun fun l ↦ ?_)
  have e : ∀ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3t k (m + 1) (ρ : ℤ) l =
      𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) * Rt k (m + 1) ((k : ℤ) + 1 - ρ) l) -
      𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) * Rt k m ((k : ℤ) + 1 - ρ) l) +
      ∑ i ∈ range (m + 1), mv i *
        (𝓛 (Cm k ℓ ρ) * (sL ^ (-(ρ : ℤ)) * St k (m - i) ((k : ℤ) + 1 - ρ) l)) := by
    intro ρ hρ
    rw [frakM3t_succ h2 k m ρ (by exact_mod_cast (mem_Icc.1 hρ).1)
      (by exact_mod_cast (mem_Icc.1 hρ).2)]
    rw [show ∑ i ∈ range (m + 1), mv i *
        (𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(ρ : ℤ)) * St k (m - i) ((k : ℤ) + 1 - ρ) l)) =
        𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(ρ : ℤ)) *
          ∑ i ∈ range (m + 1), mv i * St k (m - i) ((k : ℤ) + 1 - ρ) l) by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring]
    ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_comm]
  simp only [← mul_sum, Rt, St]

lemma sum_frakM3_zero (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3 k 0 ρ = -2⁻¹ * Wc k ℓ 0 := by
  refine (hasSum_frakM3 h2 k ℓ 0).unique
    (((lemmaP142_sums (K := K) h2 k ℓ hℓ1 hℓ 0).2.1).congr_fun fun l ↦ ?_)
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [frakM3t_zero h2 k ρ (by exact_mod_cast (mem_Icc.1 hρ).1)
    (by exact_mod_cast (mem_Icc.1 hρ).2), Rt]

/-! ## The arithmetic -/

lemma Wc_eq (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (c : ℕ) :
    Wc k ℓ c = (sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (c + 1), Wβ k ℓ ((k : ℤ) - c + 2 * i) :=
  ((lemmaP143_iv (K := K) k ℓ hℓ1 hℓ).1 c).tsum_eq

/-- `Σ_{a ≡ k−m−1} 𝒲(a) − Σ_{a ≡ k−m} 𝒲(a)` over the windows of Lemma P143 (iv). -/
noncomputable def Salt (k ℓ m : ℕ) : K⸨X⸩ :=
  ∑ i ∈ range (m + 2), Wβ k ℓ ((k : ℤ) - m - 1 + 2 * i) -
    ∑ i ∈ range (m + 1), Wβ k ℓ ((k : ℤ) - m + 2 * i)

lemma sum_shift3 (F : ℤ → K⸨X⸩) (k : ℤ) (m : ℕ) :
    ∑ i ∈ range (m + 3), F (k - (m + 1 : ℕ) - 1 + 2 * i) =
      F (k - m - 2) + ∑ i ∈ range (m + 1), F (k - m + 2 * i) + F (k + m + 2) := by
  rw [sum_range_succ', sum_range_succ]
  have h1 : ∀ i ∈ range (m + 1), F (k - ((m + 1 : ℕ) : ℤ) - 1 + 2 * ((i + 1 : ℕ) : ℤ)) =
      F (k - m + 2 * i) := fun i _ ↦ congrArg F (by push_cast; ring)
  rw [sum_congr rfl h1, congrArg F (show k - ((m + 1 : ℕ) : ℤ) - 1 + 2 * ((m + 1 + 1 : ℕ) : ℤ) =
      k + m + 2 by push_cast; ring),
    congrArg F (show k - ((m + 1 : ℕ) : ℤ) - 1 + 2 * ((0 : ℕ) : ℤ) = k - m - 2 by push_cast; ring)]
  ring

/-- In `U_{j+1} − U_j` the pairs `a`, `P − a` cancel up to constants (Lemma P143 (iii)):
`Salt m = 𝒲(k − m − 1) + 2·[ℓ ≥ k − m]`. -/
lemma Salt_eq (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    ∀ m : ℕ, m + 1 ≤ k → (Salt k ℓ m : K⸨X⸩) =
      Wβ k ℓ ((k : ℤ) - m - 1) + 2 * (if k ≤ ℓ + m then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro hk
    have P := lemmaP143_iii (K := K) k ℓ hℓ1 hℓ k (by omega) le_rfl
    have c1 : ¬ (k + 1 ≤ ℓ) := by omega
    simp only [c1, ↓reduceIte, zero_add] at P
    rw [Salt]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, add_zero]
    rw [show (2 * (k : ℤ) + 1 - k) = k - 0 - 1 + 2 * 1 by ring] at P
    rw [P, show (k : ℤ) - 0 - 1 + 2 * 0 = k - 0 - 1 by ring,
      show (k : ℤ) - 0 + 2 * 0 = k by ring]
    ring
  | succ m ih =>
    intro hk
    have IH := ih (by omega)
    have P := lemmaP143_iii (K := K) k ℓ hℓ1 hℓ (k - m - 1) (by omega) (by omega)
    have hc : (((k - m - 1 : ℕ) : ℤ)) = k - m - 1 := by omega
    rw [hc, show (2 * (k : ℤ) + 1 - (k - m - 1)) = k + m + 2 by ring,
      show k - m - 1 + 1 = k - m by omega] at P
    have e : (Salt k ℓ (m + 1) : K⸨X⸩) + Salt k ℓ m =
        Wβ k ℓ ((k : ℤ) - m - 2) + Wβ k ℓ ((k : ℤ) + m + 2) := by
      rw [Salt, Salt, show m + 1 + 2 = m + 3 by ring, sum_shift3 (Wβ k ℓ) k m,
        show m + 1 + 1 = m + 2 by ring]
      have : ∑ i ∈ range (m + 2), Wβ k ℓ ((k : ℤ) - ((m + 1 : ℕ) : ℤ) + 2 * i) =
          ∑ i ∈ range (m + 2), (Wβ k ℓ ((k : ℤ) - m - 1 + 2 * i) : K⸨X⸩) :=
        sum_congr rfl fun i _ ↦ by congr 1; push_cast; ring
      rw [this]
      ring
    have c1 : (k - m ≤ ℓ) ↔ (k ≤ ℓ + m) := by omega
    have c2 : (k - m - 1 ≤ ℓ) ↔ (k ≤ ℓ + (m + 1)) := by omega
    simp only [c1, c2] at P
    rw [show (k : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = k - m - 2 by push_cast; ring]
    linear_combination e - IH + P

lemma two_ne_zero_L (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat HahnSeries.C 2).symm]
  exact (map_ne_zero _).2 h2

/-- The constants: `½Σ_{i=−1}^{j−1} m_i(1/Q)·w_{j−1−i}(0) = s⁻¹Σ_{i=−1}^{d−2} m_i(1/Q)`
(Lemma P143 (iv)), with `n = j + 1 = m + 1` and `d = ℓ − k + n`. -/
lemma mv_window (h2 : (2 : K) ≠ 0) (k ℓ m : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hm : m + 1 ≤ k) :
    ∑ i ∈ range (m + 1), mv i * (2⁻¹ * wβ k ℓ (m - i) 0) =
      (sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (ℓ + m + 1 - k), mv i := by
  have h2' := two_ne_zero_L h2
  have hw : ∀ i ∈ range (m + 1), mv i * (2⁻¹ * wβ k ℓ (m - i) 0) =
      if i < ℓ + m + 1 - k then (sL : K⸨X⸩)⁻¹ * mv i else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [(lemmaP143_iv (K := K) k ℓ hℓ1 hℓ).2 (m - i) (by omega)]
    have hiff : (k - ℓ ≤ m - i) ↔ (i < ℓ + m + 1 - k) := by omega
    simp only [hiff]
    split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl hw, ← sum_range_add_sum_Ico _ (show ℓ + m + 1 - k ≤ m + 1 by omega), mul_sum]
  rw [sum_congr rfl fun i hi ↦ ite_eq_left_iff.2 fun h ↦ absurd (mem_range.1 hi) h,
    sum_eq_zero fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h (by have := (mem_Ico.1 hi).1; omega),
    add_zero]

/-- `Σ_{i=−1}^{e−1} m_i(1/Q) = 1 + Q^e·γ_e` (Lemma P144). -/
lemma mv_partial (e : ℕ) :
    ∑ i ∈ range (e + 1), (mv i : K⸨X⸩) = 1 + ((sL : K⸨X⸩) ^ 2) ^ e * γR ((sL : K⸨X⸩) ^ 2) e := by
  rcases e with _ | e
  · simp [mv, mV_one, γR]
  · have h := (lemmaP144 (((sU : (K⸨X⸩)ˣ)) ^ 2) e).2
    rw [Units.val_pow_eq_pow_val, sU_val] at h
    exact h

/-- `Q^e·γ_e = Σ_{i=1}^{e} Q^{i(e+1−i)}`. -/
lemma γ_poly (e : ℕ) : ((sL : K⸨X⸩) ^ 2) ^ e * γR ((sL : K⸨X⸩) ^ 2) e =
    ∑ i ∈ Ico 1 (e + 1), (sL : K⸨X⸩) ^ (2 * (i * (e + 1 - i))) := by
  rw [γR, mul_sum, sum_Ico_eq_sum_range, show e + 1 - 1 = e by omega]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨t, rfl⟩ : ∃ t, e = i + 1 + t := ⟨e - i - 1, by have := mem_range.1 hi; omega⟩
  rw [← pow_mul, ← pow_mul, ← pow_add, show i + 1 + t - 1 - i = t by omega,
    show i + 1 + t + 1 - (1 + i) = t + 1 by omega]
  congr 1
  ring

/-- **Theorem 148** (v153). For `k ≥ 1`, `1 ≤ ℓ ≤ k` and `0 ≤ n ≤ k` (`α = 2n + 1`,
`β = 2k + 1 − 2ℓ`, `d = (α − β)/2 = ℓ − k + n`):
`−s·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}`.

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`. `𝔐³_ρ[φ_α]` is `frakM3`: the sum of
v144 over `κ = λ + 1` with `Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i}` written as `Λ_u[Q·x^λ·φ̃_α(x/Q)]`, where
`φ̃_α` is `φ_α` of Lemma P104 (v128) at `q = 1/Q` (`phiV`) and the lattice values `u_j` of
positive index come from the three-term relation (`uZ`); each sum over `λ` converges
(`summable_frakM3t`). `𝒩⁻` is `NminusG` (v151); `d` is the natural number `ℓ + n − k` (the sum is
empty for `d ≤ 1`, as in the text). The identification
`rule(A_α) = −s·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]` (Corollary 21 (a) of v144) is not formalised, so the
statement about `rule(A_α)` follows only given it. The theorem is stated for `k ≥ 1`; the text
has `k ≥ 2`. Proof as in the text: the term `λ` is `s^{−ρ}Y_λ(1, ρ′)/(Q)_λ·Λ[m_j·τ″H_λ]`
(Lemma P135 (i)), Lemma P140 (ii) splits it, Lemma P142 sums over `λ` and `ρ`, Lemma P143 (ii) to
(iv) fold the double sums (`Salt_eq`: the pairs `a`, `P − a`), Lemma P144 gives the constants.

[formalises: v153 Theorem 148] -/
theorem theorem148 (h2 : (2 : K) ≠ 0) (k ℓ n : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hn : n ≤ k) :
    -sL * ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM3 k n ρ =
      𝓛 (NminusG k (2 * n + 1) (2 * k + 1 - 2 * ℓ)) -
        ∑ i ∈ Ico 1 (ℓ + n - k), (sL : K⸨X⸩) ^ (2 * (i * (ℓ + n - k - i))) := by
  have hs := sL_ne_zero (K := K)
  have h2' := two_ne_zero_L h2
  have hN : Wβ k ℓ ((k : ℤ) - n) = 2 * 𝓛 (NminusG k (2 * n + 1) (2 * k + 1 - 2 * ℓ)) := by
    have h := lemmaP143_ii (K := K) h2 k ℓ hℓ1 hℓ (k - n) (by omega)
    have hc : (((k - n : ℕ) : ℤ)) = k - n := by omega
    rw [hc, show (2 * (k : ℤ) + 1 - 2 * (k - n)) = 2 * n + 1 by ring] at h
    exact h
  rcases n with _ | m
  · rw [sum_frakM3_zero h2 k ℓ hℓ1 hℓ, Wc_eq k ℓ hℓ1 hℓ, sum_range_one,
      show ℓ + 0 - k = 0 by omega, Ico_eq_empty_of_le (show 0 ≤ 1 by omega), sum_empty]
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero] at hN ⊢
    rw [hN]
    field_simp
  · rw [sum_frakM3_succ h2 k ℓ m hℓ1 hℓ, Wc_eq k ℓ hℓ1 hℓ, Wc_eq k ℓ hℓ1 hℓ,
      mv_window h2 k ℓ m hℓ1 hℓ (by omega)]
    have hS : ∑ i ∈ range (m + 1 + 1), Wβ k ℓ ((k : ℤ) - ((m + 1 : ℕ) : ℤ) + 2 * i) -
        ∑ i ∈ range (m + 1), (Wβ k ℓ ((k : ℤ) - m + 2 * i) : K⸨X⸩) = Salt k ℓ m := by
      rw [Salt]
      congr 1
      exact sum_congr rfl fun i _ ↦ by congr 1; push_cast; ring
    have hSe := Salt_eq (K := K) k ℓ hℓ1 hℓ m (by omega)
    rw [show ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) = k - m - 1 by push_cast; ring] at hN
    have key : -2⁻¹ * ((sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (m + 1 + 1),
        Wβ k ℓ ((k : ℤ) - ((m + 1 : ℕ) : ℤ) + 2 * i)) -
        -2⁻¹ * ((sL : K⸨X⸩)⁻¹ * ∑ i ∈ range (m + 1), Wβ k ℓ ((k : ℤ) - m + 2 * i)) =
        -2⁻¹ * (sL : K⸨X⸩)⁻¹ * Salt k ℓ m := by
      rw [← hS]; ring
    rw [key, hSe, hN]
    by_cases hd : k ≤ ℓ + m
    · obtain ⟨e, he⟩ : ∃ e, ℓ + m + 1 - k = e + 1 := ⟨ℓ + m - k, by omega⟩
      simp only [hd, ↓reduceIte]
      rw [he, mv_partial, show ℓ + (m + 1) - k = e + 1 by omega, ← γ_poly]
      field_simp
      ring
    · simp only [hd, ↓reduceIte]
      rw [show ℓ + m + 1 - k = 0 by omega, show ℓ + (m + 1) - k = 0 by omega,
        sum_range_zero, Ico_eq_empty_of_le (show 0 ≤ 1 by omega), sum_empty]
      field_simp
      ring

end MockTheta.V152
