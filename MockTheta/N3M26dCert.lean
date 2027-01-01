module

public import MockTheta.N3M26d
public import QSeries.LinearAlgebra.GramCert
import Mathlib.Tactic

/-!
# v125 Observation M26 (d): the bound `0.8` for the last nonzero singular value

The normalised matrices `n3_A` of `N3M26d` (rows `κ`, columns `ℓ`, each row divided by its
largest entry) have, at `Q = 1/7` and `Q = −3/11`, the singular value number `rank − 1` (counted
from `0`) above `0.8`.

Method. The row `κ` of `n3_A` is a unimodular multiple of the row `S_κ(ℓ)/max_ℓ|S_κ(ℓ)|` with
`S_κ(ℓ) = h_κ(ℓ)·(Q;Q)_∞(Q;Q)_κ = Σ_ρ ±Q^{e/2}·N_{ρ,ℓ}(Q)·X̃_κ(1,ρ)(Q)`, where `X̃` is a finite
Laurent polynomial with rational coefficients and `N_{ρ,ℓ}(Q)` a theta-type series. Truncating
`N` at `|n| ≤ 1` gives a rational `Ŝ_κ(ℓ)` with an explicit error bound (`n3_Sc_bound`); the
normalised rows are then within `β` of a table of dyadic rationals `b`, and a Gram matrix
certificate (`QSeries.LinearAlgebra.le_singularValues_of_gram_approx`) with the
top right singular vectors (rounded) of `b` gives the bound. All finite checks are on rationals,
evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

open Finset PowerSeries Module Filter
open QSeries.Analytic QSeries.Identities QSeries.LinearAlgebra
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.N3

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.K2C23 MockTheta.M6

/-! ## Rational data -/

/-- `q^z` by natural powers (fast in the kernel). -/
def n3_zp (q : ℚ) (z : ℤ) : ℚ := if 0 ≤ z then q ^ z.toNat else (q ^ (-z).toNat)⁻¹

lemma n3_zp_eq (q : ℚ) (z : ℤ) : n3_zp q z = q ^ z := by
  unfold n3_zp
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_neg]

/-- `X̃_κ(r, ρ)` as a function of `q = Q⁻¹`, over any field (`n3_XtV s = n3_XtF (s²)⁻¹`). -/
def n3_XtF {F : Type*} [Field F] (q : F) (k κ : ℕ) (r ρ : ℤ) : F :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs),
    (q ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq q κ (ρ - r - 2 * (k + 1) * j)
      - q ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq q κ (-ρ - r - 2 * (k + 1) * j))

lemma n3_XtV_eq (s : ℂ) (k κ : ℕ) (r ρ : ℤ) :
    n3_XtV s k κ r ρ = n3_XtF ((s ^ 2)⁻¹) k κ r ρ := rfl

lemma n3_XtF_map (q : ℚ) (k κ : ℕ) (r ρ : ℤ) :
    ((n3_XtF q k κ r ρ : ℚ) : ℂ) = n3_XtF (q : ℂ) k κ r ρ := by
  have h : ∀ (κ : ℕ) (t : ℤ), ((gbq q κ t : ℚ) : ℂ) = gbq (q : ℂ) κ t := fun κ t ↦ by
    unfold gbq
    split_ifs
    · exact map_qChoose (Rat.castHom ℂ)
    · simp
  simp only [n3_XtF, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_zpow, h]

/-- `[n]_q! ≠ 0` for `|q| > 1`. -/
lemma n3_qFactorial_ne {q : ℚ} (hq : 1 < |q|) (n : ℕ) : qFactorial q n ≠ 0 := by
  unfold qFactorial
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  have hq1 : q ≠ 1 := fun h ↦ by rw [h] at hq; norm_num at hq
  unfold qInt
  rw [geom_sum_eq hq1]
  refine div_ne_zero (sub_ne_zero.2 fun h ↦ ?_) (sub_ne_zero.2 hq1)
  have : 1 < |q ^ (i + 1)| := by rw [abs_pow]; exact one_lt_pow₀ hq (by omega)
  rw [h] at this; norm_num at this

/-- The Gaussian binomial by `q`-factorials. -/
def n3_gbR (q : ℚ) (κ : ℕ) (t : ℤ) : ℚ :=
  qFactorial q κ / (qFactorial q (((κ : ℤ) + t) / 2).toNat *
    qFactorial q (κ - (((κ : ℤ) + t) / 2).toNat))

/-- One term of `X̃`, computed only when the binomial is nonzero. -/
def n3_tm (q : ℚ) (κ : ℕ) (e t : ℤ) : ℚ :=
  if ((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ then n3_zp q e * n3_gbR q κ t else 0

lemma n3_tm_eq {q : ℚ} (hq : 1 < |q|) (κ : ℕ) (e t : ℤ) : n3_tm q κ e t = q ^ e * gbq q κ t := by
  unfold n3_tm gbq
  split_ifs with h
  · rw [n3_zp_eq, n3_gbR]
    congr 1
    set j := (((κ : ℤ) + t) / 2).toNat
    have hj : j ≤ κ := by
      have := abs_le.1 h.2; omega
    rw [div_eq_iff (mul_ne_zero (n3_qFactorial_ne hq _) (n3_qFactorial_ne hq _)), ← mul_assoc]
    exact (qChoose_mul_qFactorial_mul_qFactorial hj).symm
  · rw [mul_zero]

/-- `X̃_κ(r, ρ)` at `q`, fast. -/
def n3_XtR (q : ℚ) (k κ : ℕ) (r ρ : ℤ) : ℚ :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs),
    (n3_tm q κ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) (ρ - r - 2 * (k + 1) * j)
      - n3_tm q κ ((k * j + r) * ((k + 1) * j + ρ)) (-ρ - r - 2 * (k + 1) * j))

lemma n3_XtR_eq {q : ℚ} (hq : 1 < |q|) (k κ : ℕ) (r ρ : ℤ) :
    n3_XtR q k κ r ρ = n3_XtF q k κ r ρ := by
  unfold n3_XtR n3_XtF
  simp only [n3_tm_eq hq]

/-- The truncation `Σ_{|n| ≤ 1}` of `N_{ρ,ℓ}(Q)`. -/
def n3_vh (Q : ℚ) (k ρ ℓ : ℕ) : ℚ :=
  ∑ n ∈ win 1, (Q ^ (e1 k ρ (2 * ℓ) n).toNat - Q ^ (e2 k ρ (2 * ℓ) n).toNat)

/-- The exponent of `s` in the term `ρ` of `S_κ(ℓ)`. -/
def n3_ex (ℓ ρ κ : ℕ) : ℤ :=
  ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat : ℤ) + ((κ : ℤ) ^ 2 - 2 * κ - ((ρ : ℤ) - 1) ^ 2) / 2

/-- The sign `(−1)^{ℓ−ρ}`. -/
def n3_sg (ℓ ρ : ℕ) : ℚ := if ((ℓ : ℤ) - ρ) % 2 = 0 then 1 else -1

/-- The admissible `ρ` for `κ`: `κ + ρ − 1` even. -/
def n3_pr (ρ κ : ℕ) : Prop := ((κ : ℤ) + ρ - 1) % 2 = 0

instance (ρ κ : ℕ) : Decidable (n3_pr ρ κ) := by unfold n3_pr; infer_instance

/-- The rational approximation `Ŝ_κ(ℓ)` (`ρ = j + 1`). -/
def n3_Sh (Q : ℚ) (k ℓ κ : ℕ) : ℚ :=
  ∑ j ∈ range k, if n3_pr (j + 1) κ then
    n3_sg ℓ (j + 1) * n3_zp Q (n3_ex ℓ (j + 1) κ / 2) * n3_vh Q k (j + 1) ℓ *
      n3_XtR Q⁻¹ k κ 1 (j + 1) else 0

/-- The tail bound `|Q|^{16}(1 + |Q|)/(1 − |Q|)` of `Σ_{|n| ≥ 2}`. -/
def n3_tau (Q : ℚ) : ℚ := |Q| ^ 16 * (1 + |Q|) / (1 - |Q|)

/-- The error bound for `Ŝ_κ(ℓ)`. -/
def n3_Dh (Q : ℚ) (k ℓ κ : ℕ) : ℚ :=
  ∑ j ∈ range k, if n3_pr (j + 1) κ then
    |n3_zp Q (n3_ex ℓ (j + 1) κ / 2) * n3_XtR Q⁻¹ k κ 1 (j + 1)| * (2 * n3_tau Q) else 0

lemma n3_tau_nonneg {Q : ℚ} (hQ : |Q| < 1) : 0 ≤ n3_tau Q := by
  unfold n3_tau
  have := abs_nonneg Q
  exact div_nonneg (by positivity) (by linarith)

lemma n3_Dh_nonneg {Q : ℚ} (hQ : |Q| < 1) (k ℓ κ : ℕ) : 0 ≤ n3_Dh Q k ℓ κ := by
  unfold n3_Dh
  refine sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (abs_nonneg _) (by linarith [n3_tau_nonneg hQ])
  · exact le_rfl

/-! ## The tail of the theta series -/

/-- The exponents of `N_{ρ,ℓ}` grow: `|n| + 16 ≤ e(n)` for `|n| ≥ 2`. -/
lemma n3_e_bd (k : ℕ) (ρ ℓ n : ℤ) (hk : 2 ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ k) (hn : 2 ≤ |n|) :
    |n| + 16 ≤ e1 k ρ (2 * ℓ) n ∧ |n| + 16 ≤ e2 k ρ (2 * ℓ) n := by
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  set A : ℤ := (k + 1) * (2 * k + 1) with hA
  have hA15 : 15 ≤ A := by nlinarith
  have c1 : (2 * k + 1) * ρ - (k + 1) * (2 * ℓ) ≥ 1 - A := by nlinarith
  have c2 : (2 * k + 1) * ρ - (k + 1) * (2 * ℓ) ≤ A - 1 := by nlinarith
  rw [e1, e2]
  rcases le_or_gt 0 n with h0 | h0
  · rw [abs_of_nonneg h0] at hn ⊢
    refine ⟨?_, ?_⟩
    · have : A * n + ((2 * k + 1) * ρ - (k + 1) * (2 * ℓ)) ≥ A + 1 := by nlinarith
      nlinarith
    · have h1 : (k + 1) * n + ρ ≥ 3 * n + 1 := by nlinarith
      have h2 : (2 * k + 1) * n + 2 * ℓ ≥ 5 * n + 2 := by nlinarith
      nlinarith
  · rw [abs_of_neg h0] at hn ⊢
    refine ⟨?_, ?_⟩
    · have : A * n + ((2 * k + 1) * ρ - (k + 1) * (2 * ℓ)) ≤ -(A + 1) := by nlinarith
      nlinarith
    · have h1 : (k + 1) * n + ρ ≤ 3 * n + 2 := by nlinarith
      have h2 : (2 * k + 1) * n + 2 * ℓ ≤ 5 * n + 4 := by nlinarith
      have h1' : 3 * n + 2 < 0 := by linarith
      have h2' : 5 * n + 4 < 0 := by linarith
      nlinarith

lemma n3_hasSum_abs {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    HasSum (fun n : ℤ ↦ x ^ n.natAbs) ((1 + x) / (1 - x)) := by
  have h1 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx
  have h2 : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x * (1 - x)⁻¹) := by
    simpa [pow_succ, mul_comm] using h1.mul_left x
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ x ^ n.natAbs)
    (by simpa using h1) (by
      convert h2 using 2 with n
      simp only [Int.natAbs_neg]
      congr 1)
  convert h3 using 1
  have : 1 - x ≠ 0 := by linarith
  field_simp

/-- **The tail**: `‖Σ_n Q^{f(n)} − Σ_{|n| ≤ 1} Q^{f(n)}‖ ≤ |Q|^{16}(1 + |Q|)/(1 − |Q|)` when
`f(n) ≥ |n| + 16` for `|n| ≥ 2`. -/
lemma n3_tail {Q : ℂ} (hQ : ‖Q‖ < 1) (f : ℤ → ℕ) (hf : ∀ n, 2 ≤ |n| → |n| + 16 ≤ (f n : ℤ)) :
    ‖∑' n, Q ^ f n - ∑ n ∈ win 1, Q ^ f n‖ ≤ ‖Q‖ ^ 16 * ((1 + ‖Q‖) / (1 - ‖Q‖)) := by
  set x := ‖Q‖
  have hG := (n3_hasSum_abs (norm_nonneg Q) hQ).mul_left (x ^ 16)
  set g : ℤ → ℂ := fun n ↦ if n ∈ win 1 then 0 else Q ^ f n
  have hg : ∀ n, ‖g n‖ ≤ x ^ 16 * x ^ n.natAbs := by
    intro n
    simp only [g]
    split_ifs with h
    · rw [norm_zero]; positivity
    · have h2 : 2 ≤ |n| := by
        simp only [win, Finset.mem_Icc, not_and_or, not_le] at h
        rcases h with h | h <;> rw [le_abs] <;> omega
      have h3 := hf n h2
      have h4 : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
      rw [norm_pow, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg _) hQ.le (by omega)
  have hgs : Summable g := hG.summable.of_norm_bounded hg
  have hh : HasSum (fun n ↦ if n ∈ win 1 then Q ^ f n else 0) (∑ n ∈ win 1, Q ^ f n) := by
    have h0 : HasSum (fun n ↦ if n ∈ win 1 then Q ^ f n else 0)
        (∑ n ∈ win 1, if n ∈ win 1 then Q ^ f n else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
    rwa [sum_congr rfl fun n (hn : n ∈ win 1) ↦ (by simp only [hn, ↓reduceIte] :
      (if n ∈ win 1 then Q ^ f n else 0) = Q ^ f n)] at h0
  have hsum : HasSum (fun n ↦ Q ^ f n) (∑ n ∈ win 1, Q ^ f n + ∑' n, g n) := by
    convert hh.add hgs.hasSum using 1
    funext n
    simp only [g]
    split_ifs <;> simp
  rw [hsum.tsum_eq, add_sub_cancel_left]
  exact tsum_of_norm_bounded hG hg

/-! ## The values -/

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ ℂ

variable {s : ℂ}

/-- The value `Σ_n s^{2e(n)}` of `Σ_n X^{2e(n)}`. -/
noncomputable def n3_Tv (s : ℂ) (e : ℤ → ℤ) : ℂ := ∑' n : ℤ, s ^ (2 * (e n).toNat)

lemma n3_lev_sumXv (hs : ‖s‖ < 1) {e : ℤ → ℤ} (he : ∀ n, |n| ≤ e n) :
    LEvZ (𝓛 (∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e n).toNat))) s (n3_Tv s e) := by
  have hH := (hasSum_X_pow (K := ℂ) he).map (HahnSeries.ofPowerSeries ℤ ℂ) continuous_coe
  have hg : ∀ n, LEv ((𝓛 ∘ fun n ↦ (X : ℂ⟦X⟧) ^ (2 * (e n).toNat)) n) s
      (s ^ (2 * (e n).toNat)) (‖s‖ ^ (2 * (e n).toNat)) := fun n ↦ by
    simp only [Function.comp_apply, map_pow, HahnSeries.ofPowerSeries_X]
    exact LEv.X_pow s _
  exact LEvZ.of_LEv (LEv.hasSum hH hg (n3_summable_pow (norm_nonneg _) hs he)).1

lemma n3_lev_NkV (hs : ‖s‖ < 1) (k : ℕ) (ρ ℓ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ k) : LEvZ (𝓛 (Nk (K := ℂ) k ρ (2 * ℓ))) s
      (n3_Tv s (e1 k ρ (2 * ℓ)) - n3_Tv s (e2 k ρ (2 * ℓ))) := by
  have h1 := hasSum_X_pow (K := ℂ) (e1_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  have h2 := hasSum_X_pow (K := ℂ) (e2_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  have hN : Nk (K := ℂ) k ρ (2 * ℓ) = (∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e1 k ρ (2 * ℓ) n).toNat)) -
      ∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e2 k ρ (2 * ℓ) n).toNat) := (h1.sub h2).tsum_eq
  rw [hN, map_sub]
  exact (n3_lev_sumXv hs (e1_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)).sub
    (n3_lev_sumXv hs (e2_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ))

/-- The value of `C_{ℓ,ρ}` at `s`. -/
lemma n3_CV_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (i j : Fin k) :
    n3_CV s k i j = ((((((i : ℕ) + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)).negOnePow : ℤ) : ℂ) *
      s ^ ((((((i : ℕ) + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) ^ 2 + (((i : ℕ) + 1 : ℕ) : ℤ) - 1).toNat) *
      (n3_Tv s (e1 k ((j : ℤ) + 1) (2 * (((i : ℕ) + 1 : ℕ) : ℤ))) -
        n3_Tv s (e2 k ((j : ℤ) + 1) (2 * (((i : ℕ) + 1 : ℕ) : ℤ)))) *
      (qPochhammerInf (s ^ 2) (s ^ 2))⁻¹ := by
  have hv := n3_lev_NkV hs k ((j : ℤ) + 1) (((i : ℕ) + 1 : ℕ) : ℤ) (by omega)
    (by have := j.2; omega) (by omega) (by have := i.2; omega)
  refine LEvZ.lev_eq ?_ hs0
  rw [Cm, Cco, map_mul, map_mul, map_mul, map_pow, ← sL]
  have hu : ∀ u : ℤˣ, 𝓛 (u : ℂ⟦X⟧) = ((u : ℤ) : ℂ⸨X⸩) := fun u ↦ by
    rw [show (u : ℂ⟦X⟧) = ((u : ℤ) : ℂ⟦X⟧) from rfl, map_intCast]
  rw [hu]
  have := n3_lev_sL_zpow hs0 (((((i : ℕ) + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) ^ 2 +
    (((i : ℕ) + 1 : ℕ) : ℤ) - 1).toNat
  rw [zpow_natCast, zpow_natCast] at this
  convert (((LEvZ.intCast _ s).mul this).mul hv).mul (n3_lev_Qinf_inv hs) using 1

/-- The value of `w_ρ(κ)` at `s`. -/
lemma n3_wV_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (ρ : ℤ) (κ : ℕ) :
    n3_wV s k ρ κ = s ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2)) * n3_XtV s k κ 1 ρ *
        (((s ^ 2); s ^ 2)_κ)⁻¹ :=
  (n3_lev_w hs0 hs k ρ κ).lev_eq hs0

/-! ## `S_κ(ℓ)` and its rational approximation -/

/-- `S_κ(ℓ) = h_κ(ℓ)·(Q;Q)_∞·(Q;Q)_κ` (`n3_hV_Sc`), with `ρ = j + 1`. -/
noncomputable def n3_Sc (s : ℂ) (k ℓ κ : ℕ) : ℂ :=
  ∑ j : Fin k, (((((ℓ : ℤ) - ((j : ℤ) + 1)).negOnePow : ℤ) : ℂ) *
    s ^ ((((ℓ : ℤ) - ((j : ℤ) + 1)) ^ 2 + (ℓ : ℤ) - 1).toNat) *
    (n3_Tv s (e1 k ((j : ℤ) + 1) (2 * (ℓ : ℤ))) - n3_Tv s (e2 k ((j : ℤ) + 1) (2 * (ℓ : ℤ)))) *
    (s ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((j : ℤ) + 1 - 1) ^ 2) / 2)) * n3_XtV s k κ 1 ((j : ℤ) + 1)))

lemma n3_hV_Sc (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (i : Fin k) (κ : ℕ) :
    n3_hV s k ((i : ℕ) + 1) κ = ((qPochhammerInf (s ^ 2) (s ^ 2))⁻¹ * (((s ^ 2); s ^ 2)_κ)⁻¹) *
      n3_Sc s k ((i : ℕ) + 1) κ := by
  rw [(n3_hV_eq hs0 hs k i κ).2, n3_Sc, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [n3_CV_eq hs0 hs, n3_wV_eq hs0 hs]
  ring

lemma n3_sg_eq (ℓ ρ : ℕ) : (((((ℓ : ℤ) - ρ).negOnePow : ℤ) : ℂ)) = ((n3_sg ℓ ρ : ℚ) : ℂ) := by
  unfold n3_sg
  split_ifs with h
  · rw [Int.negOnePow_even _ (Int.even_iff.2 h)]; simp
  · rw [Int.negOnePow_odd _ (Int.odd_iff.2 (by omega))]; simp

lemma n3_Tv_eq {Q : ℚ} (hs : s ^ 2 = (Q : ℂ)) (e : ℤ → ℤ) :
    n3_Tv s e = ∑' n : ℤ, (Q : ℂ) ^ (e n).toNat := by
  unfold n3_Tv
  simp only [pow_mul, hs]

/-- **The error of `Ŝ`**: `|S_κ(ℓ) − Ŝ_κ(ℓ)| ≤ D_κ(ℓ)`. -/
theorem n3_Sc_bound {Q : ℚ} (hQ0 : Q ≠ 0) (hQ : |Q| < 1) (hs : s ^ 2 = (Q : ℂ)) {k : ℕ}
    (hk : 2 ≤ k) (ℓ κ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
    (hpar : ∀ j : Fin k, n3_pr ((j : ℕ) + 1) κ → n3_ex ℓ ((j : ℕ) + 1) κ % 2 = 0) :
    ‖n3_Sc s k ℓ κ - (n3_Sh Q k ℓ κ : ℂ)‖ ≤ (n3_Dh Q k ℓ κ : ℝ) := by
  have hQn : ‖(Q : ℂ)‖ = |(Q : ℝ)| := Complex.norm_ratCast Q
  have hQr : |(Q : ℝ)| < 1 := by rw [← Rat.cast_abs]; exact_mod_cast hQ
  obtain ⟨hs0, hs1⟩ := n3_s_of_sq hs (by exact_mod_cast hQ0) (by rw [hQn]; exact hQr)
  have hQi : 1 < |Q⁻¹| := by
    rw [abs_inv]; exact one_lt_inv₀ (abs_pos.2 hQ0) |>.2 hQ
  have hPk : (((s ^ 2); s ^ 2)_κ) ≠ 0 :=
    qPochhammer_self_ne_zero (by rw [norm_pow]; nlinarith [norm_nonneg s]) κ
  rw [n3_Sh, n3_Dh, Rat.cast_sum, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range, n3_Sc, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  by_cases hp : n3_pr ((j : ℕ) + 1) κ
  · simp only [hp, ↓reduceIte]
    have hpe := hpar j hp
    set ρ : ℕ := (j : ℕ) + 1 with hρ
    have hρk : ρ ≤ k := by have := j.2; omega
    have e_sg : (((((ℓ : ℤ) - ((j : ℤ) + 1)).negOnePow : ℤ) : ℂ)) = ((n3_sg ℓ ρ : ℚ) : ℂ) := by
      rw [← n3_sg_eq]; push_cast [hρ]; rfl
    have e_pw : s ^ ((((ℓ : ℤ) - ((j : ℤ) + 1)) ^ 2 + (ℓ : ℤ) - 1).toNat) *
        s ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((j : ℤ) + 1 - 1) ^ 2) / 2)) =
        ((n3_zp Q (n3_ex ℓ ρ κ / 2) : ℚ) : ℂ) := by
      rw [n3_zp_eq, Rat.cast_zpow, ← hs,
        show ((s ^ 2) ^ (n3_ex ℓ ρ κ / 2) : ℂ) = s ^ (2 * (n3_ex ℓ ρ κ / 2)) by
          rw [zpow_mul]; simp,
        ← zpow_natCast, ← zpow_add₀ hs0]
      congr 1
      unfold n3_ex at hpe ⊢
      push_cast [hρ] at hpe ⊢
      omega
    have e_xt : n3_XtV s k κ 1 ((j : ℤ) + 1) = ((n3_XtR Q⁻¹ k κ 1 ((j : ℤ) + 1) : ℚ) : ℂ) := by
      rw [n3_XtR_eq hQi, n3_XtF_map, n3_XtV_eq, hs,
        Rat.cast_inv]
    have hQc : ‖(Q : ℂ)‖ < 1 := by rw [hQn]; exact hQr
    have t1 := n3_tail hQc (fun n ↦ (e1 k ρ (2 * ℓ) n).toNat) fun n hn ↦ by
      have := (n3_e_bd k ρ ℓ n hk (by omega) (by omega) (by omega) (by omega) hn).1
      rw [Int.toNat_of_nonneg (by have := abs_nonneg n; omega)]; exact this
    have t2 := n3_tail hQc (fun n ↦ (e2 k ρ (2 * ℓ) n).toNat) fun n hn ↦ by
      have := (n3_e_bd k ρ ℓ n hk (by omega) (by omega) (by omega) (by omega) hn).2
      rw [Int.toNat_of_nonneg (by have := abs_nonneg n; omega)]; exact this
    have e_v : ((n3_vh Q k ρ ℓ : ℚ) : ℂ) = ∑ n ∈ win 1, (Q : ℂ) ^ (e1 k ρ (2 * ℓ) n).toNat -
        ∑ n ∈ win 1, (Q : ℂ) ^ (e2 k ρ (2 * ℓ) n).toNat := by
      unfold n3_vh; push_cast; rw [sum_sub_distrib]
    have e_T1 : n3_Tv s (e1 k ((j : ℤ) + 1) (2 * (ℓ : ℤ))) =
        ∑' n : ℤ, (Q : ℂ) ^ (e1 k ρ (2 * ℓ) n).toNat := by
      rw [n3_Tv_eq hs]; push_cast [hρ]; rfl
    have e_T2 : n3_Tv s (e2 k ((j : ℤ) + 1) (2 * (ℓ : ℤ))) =
        ∑' n : ℤ, (Q : ℂ) ^ (e2 k ρ (2 * ℓ) n).toNat := by
      rw [n3_Tv_eq hs]; push_cast [hρ]; rfl
    have hsg : ‖((n3_sg ℓ ρ : ℚ) : ℂ)‖ = 1 := by unfold n3_sg; split_ifs <;> simp
    set z := ((n3_zp Q (n3_ex ℓ ρ κ / 2) : ℚ) : ℂ) * ((n3_XtR Q⁻¹ k κ 1 ((j : ℤ) + 1) : ℚ) : ℂ)
    have key : ((((ℓ : ℤ) - ((j : ℤ) + 1)).negOnePow : ℤ) : ℂ) *
        s ^ ((((ℓ : ℤ) - ((j : ℤ) + 1)) ^ 2 + (ℓ : ℤ) - 1).toNat) *
        (n3_Tv s (e1 k ((j : ℤ) + 1) (2 * (ℓ : ℤ))) - n3_Tv s (e2 k ((j : ℤ) + 1) (2 * (ℓ : ℤ)))) *
        (s ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((j : ℤ) + 1 - 1) ^ 2) / 2)) *
          n3_XtV s k κ 1 ((j : ℤ) + 1)) -
        ((n3_sg ℓ ρ * n3_zp Q (n3_ex ℓ ρ κ / 2) * n3_vh Q k ρ ℓ *
          n3_XtR Q⁻¹ k κ 1 ((j : ℤ) + 1) : ℚ) : ℂ)
        = ((n3_sg ℓ ρ : ℚ) : ℂ) * (s ^ ((((ℓ : ℤ) - ((j : ℤ) + 1)) ^ 2 + (ℓ : ℤ) - 1).toNat) *
          s ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((j : ℤ) + 1 - 1) ^ 2) / 2)) *
          ((n3_XtR Q⁻¹ k κ 1 ((j : ℤ) + 1) : ℚ) : ℂ)) *
          ((∑' n : ℤ, (Q : ℂ) ^ (e1 k ρ (2 * ℓ) n).toNat -
              ∑ n ∈ win 1, (Q : ℂ) ^ (e1 k ρ (2 * ℓ) n).toNat) -
            (∑' n : ℤ, (Q : ℂ) ^ (e2 k ρ (2 * ℓ) n).toNat -
              ∑ n ∈ win 1, (Q : ℂ) ^ (e2 k ρ (2 * ℓ) n).toNat)) := by
      rw [e_sg, e_xt, e_T1, e_T2, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, e_v, ← e_pw]
      ring
    rw [e_pw] at key
    have hz : ‖z‖ = ((|n3_zp Q (n3_ex ℓ ρ κ / 2) * n3_XtR Q⁻¹ k κ 1 ((j : ℤ) + 1)| : ℚ) : ℝ) := by
      simp only [z, ← Rat.cast_mul, Complex.norm_ratCast, Rat.cast_abs]
    have hτ : ((n3_tau Q : ℚ) : ℝ) = ‖(Q : ℂ)‖ ^ 16 * ((1 + ‖(Q : ℂ)‖) / (1 - ‖(Q : ℂ)‖)) := by
      rw [hQn, n3_tau]; push_cast; ring
    rw [key, norm_mul, norm_mul, hsg, one_mul, hz]
    push_cast
    rw [hτ]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    linarith
  · simp only [hp, ↓reduceIte, Rat.cast_zero, sub_zero]
    have hw := n3_wV_eq hs0 hs1 k ((j : ℤ) + 1) κ
    rw [n3_wV_parity hs0 k κ _ (by unfold n3_pr at hp; push_cast at hp; omega)] at hw
    have : s ^ ((((κ : ℤ) ^ 2 - 2 * κ - ((j : ℤ) + 1 - 1) ^ 2) / 2)) *
        n3_XtV s k κ 1 ((j : ℤ) + 1) = 0 := by
      rcases mul_eq_zero.1 hw.symm with h | h
      · exact h
      · exact absurd h (inv_ne_zero hPk)
    rw [this, mul_zero, norm_zero]

/-! ## The normalised rows -/

/-- Normalising approximate rows: if `|S_ℓ − Ŝ_ℓ| ≤ D < max|Ŝ| = |Ŝ_{ℓ₀}|`, then
`|S_ℓ/max|S| − Ŝ_ℓ/|Ŝ_{ℓ₀}|| ≤ 2D/(|Ŝ_{ℓ₀}| − D)`. -/
lemma n3_norm_approx {k : ℕ} (S : Fin k → ℂ) (Sh : Fin k → ℝ) {D : ℝ} (ℓ0 : Fin k)
    (hD : ∀ ℓ, ‖S ℓ - Sh ℓ‖ ≤ D) (hM : ∀ ℓ, |Sh ℓ| ≤ |Sh ℓ0|) (hDM : D < |Sh ℓ0|) (ℓ : Fin k) :
    ‖S ℓ / ((⨆ j, ‖S j‖ : ℝ) : ℂ) - ((Sh ℓ / |Sh ℓ0| : ℝ) : ℂ)‖ ≤ 2 * D / (|Sh ℓ0| - D) := by
  set m := ⨆ j, ‖S j‖
  set M := |Sh ℓ0|
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD ℓ0)
  have hbdd : BddAbove (Set.range fun j ↦ ‖S j‖) := (Set.finite_range _).bddAbove
  have hm1 : M - D ≤ m := by
    have h1 : ‖S ℓ0‖ ≤ m := le_ciSup hbdd ℓ0
    have h2 := norm_sub_norm_le ((Sh ℓ0 : ℂ)) (S ℓ0)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h2
    linarith [hD ℓ0]
  have hm2 : m ≤ M + D := by
    have : Nonempty (Fin k) := ⟨ℓ0⟩
    refine ciSup_le fun j ↦ ?_
    have := norm_sub_norm_le (S j) ((Sh j : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [hD j, hM j]
  have hm0 : 0 < m := by linarith
  have hM0 : 0 < M := by linarith
  have e : S ℓ / (m : ℂ) - ((Sh ℓ / M : ℝ) : ℂ) =
      (S ℓ - Sh ℓ) / m + ((Sh ℓ * (M - m) / (m * M) : ℝ) : ℂ) := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    push_cast; field_simp; ring
  rw [e]
  have h1 : ‖(S ℓ - Sh ℓ) / (m : ℂ)‖ ≤ D / m := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    exact div_le_div_of_nonneg_right (hD ℓ) hm0.le
  have h2 : ‖((Sh ℓ * (M - m) / (m * M) : ℝ) : ℂ)‖ ≤ D / m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (mul_pos hm0 hM0),
      div_le_div_iff₀ (mul_pos hm0 hM0) hm0]
    have h3 : |M - m| ≤ D := abs_le.2 ⟨by linarith, by linarith⟩
    calc |Sh ℓ| * |M - m| * m ≤ M * D * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hM ℓ) h3 (abs_nonneg _) hM0.le) hm0.le
      _ = D * (m * M) := by ring
  calc _ ≤ D / m + D / m := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * D / m := by ring
    _ ≤ 2 * D / (M - D) := div_le_div_of_nonneg_left (by positivity) (by linarith) hm1

/-- The rows of `n3_A` are unimodular multiples of the normalised rows of `S`. -/
lemma n3_A_rows (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k N : ℕ) (c : Fin N → ℕ) (m : Fin N) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ∀ i : Fin k, n3_A s k N c m i =
      z * (n3_Sc s k ((i : ℕ) + 1) (c m) /
        ((⨆ j : Fin k, ‖n3_Sc s k ((j : ℕ) + 1) (c m)‖ : ℝ) : ℂ)) := by
  have hq : ‖s ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg s]
  have hP : qPochhammerInf (s ^ 2) (s ^ 2) ≠ 0 := qPochhammerInf_ne_zero _ hq fun i h ↦
    qPochhammer_self_ne_zero hq (i + 1) (by
      rw [qPochhammer, prod_range_succ, h, sub_self, mul_zero])
  set p := (qPochhammerInf (s ^ 2) (s ^ 2))⁻¹ * (((s ^ 2); s ^ 2)_(c m))⁻¹
  have hp : p ≠ 0 := mul_ne_zero (inv_ne_zero hP) (inv_ne_zero (qPochhammer_self_ne_zero hq _))
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
  refine ⟨p / (‖p‖ : ℂ), ?_, fun i ↦ ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self hpn.ne']
  · have hn : n3_nrm s k N c m = ‖p‖ * ⨆ j : Fin k, ‖n3_Sc s k ((j : ℕ) + 1) (c m)‖ := by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg p), n3_nrm]
      congr 1; funext j
      rw [n3_hV_Sc hs0 hs, norm_mul]
    rw [n3_A, Matrix.of_apply, hn, n3_hV_Sc hs0 hs]
    push_cast
    rw [mul_div_mul_comm]

/-! ## The certificate -/

/-- The Gram matrix of the certificate over `ℚ`. -/
def n3_gram {N k r : ℕ} (b : Fin N → Fin k → ℚ) (V : Fin r → Fin k → ℚ) (c2 : ℚ)
    (i j : Fin r) : ℚ :=
  ∑ κ, (∑ ℓ, b κ ℓ * V i ℓ) * (∑ ℓ, b κ ℓ * V j ℓ) - c2 * ∑ ℓ, V i ℓ * V j ℓ

/-- The finite conditions: the parity of the exponents, the rows (approximation `b` within `β`,
the largest entry at `L0`), `k·N·β² ≤ ε²` and the diagonal dominance of the Gram matrix with
`(c₀ + ε)²`. -/
def n3_ok (Q : ℚ) (k N r : ℕ) (c : Fin N → ℕ) (L0 : Fin N → ℕ) (b : Fin N → Fin k → ℚ)
    (V : Fin r → Fin k → ℚ) (β ε c0 : ℚ) : Prop :=
  0 ≤ c0 ∧ 0 ≤ ε ∧ (k : ℚ) * (N * β ^ 2) ≤ ε ^ 2 ∧
  (∀ m : Fin N, 1 ≤ L0 m ∧ L0 m ≤ k ∧
    (∀ j : Fin k, n3_pr ((j : ℕ) + 1) (c m) →
      ∀ ℓ : Fin k, n3_ex ((ℓ : ℕ) + 1) ((j : ℕ) + 1) (c m) % 2 = 0) ∧
    (∑ ℓ ∈ range k, n3_Dh Q k (ℓ + 1) (c m)) < |n3_Sh Q k (L0 m) (c m)| ∧
    ∀ ℓ : Fin k, |n3_Sh Q k ((ℓ : ℕ) + 1) (c m)| ≤ |n3_Sh Q k (L0 m) (c m)| ∧
      2 * (∑ ℓ ∈ range k, n3_Dh Q k (ℓ + 1) (c m)) /
        (|n3_Sh Q k (L0 m) (c m)| - ∑ ℓ ∈ range k, n3_Dh Q k (ℓ + 1) (c m)) +
        |n3_Sh Q k ((ℓ : ℕ) + 1) (c m) / |n3_Sh Q k (L0 m) (c m)| - b m ℓ| ≤ β) ∧
  ∀ i : Fin r, ∑ j, (if j = i then 0 else |n3_gram b V ((c0 + ε) ^ 2) i j|) <
    n3_gram b V ((c0 + ε) ^ 2) i i

instance (Q : ℚ) (k N r : ℕ) (c L0 : Fin N → ℕ) (b : Fin N → Fin k → ℚ) (V : Fin r → Fin k → ℚ)
    (β ε c0 : ℚ) : Decidable (n3_ok Q k N r c L0 b V β ε c0) := by
  unfold n3_ok; infer_instance

/-- **The certificate theorem**: the finite conditions `n3_ok` give `c₀ ≤ σ_{r−1}` for the
normalised matrix of the columns `κ = c(m)`. -/
theorem n3_sv_cert {Q : ℚ} (hQ0 : Q ≠ 0) (hQ : |Q| < 1) (hs : s ^ 2 = (Q : ℂ)) {k N r : ℕ}
    (hk : 2 ≤ k) (hr : 0 < r) (c L0 : Fin N → ℕ) (b : Fin N → Fin k → ℚ)
    (V : Fin r → Fin k → ℚ) (β ε c0 : ℚ) (h : n3_ok Q k N r c L0 b V β ε c0) :
    (c0 : ℝ) ≤ (n3_T s k N c).singularValues (r - 1) := by
  obtain ⟨hc0, hε, hβ, hrow, hdom⟩ := h
  have hQn : ‖(Q : ℂ)‖ = |(Q : ℝ)| := Complex.norm_ratCast Q
  have hQr : |(Q : ℝ)| < 1 := by rw [← Rat.cast_abs]; exact_mod_cast hQ
  obtain ⟨hs0, hs1⟩ := n3_s_of_sq hs (by exact_mod_cast hQ0) (by rw [hQn]; exact hQr)
  set B : Matrix (Fin N) (Fin k) ℂ := fun m i ↦ n3_Sc s k ((i : ℕ) + 1) (c m) /
    ((⨆ j : Fin k, ‖n3_Sc s k ((j : ℕ) + 1) (c m)‖ : ℝ) : ℂ)
  have hB : ∀ m ℓ, ‖B m ℓ - ((b m ℓ : ℝ) : ℂ)‖ ≤ (β : ℝ) := by
    intro m ℓ
    obtain ⟨h1, h2, hpar, hDM, hrows⟩ := hrow m
    set D := ∑ ℓ ∈ range k, n3_Dh Q k (ℓ + 1) (c m)
    set ℓ0 : Fin k := ⟨L0 m - 1, by omega⟩
    have hℓ0 : ((ℓ0 : ℕ) + 1) = L0 m := by simp only [ℓ0]; omega
    set Sh : Fin k → ℝ := fun i ↦ (n3_Sh Q k ((i : ℕ) + 1) (c m) : ℝ)
    have hSh0 : Sh ℓ0 = (n3_Sh Q k (L0 m) (c m) : ℝ) := by simp only [Sh, hℓ0]
    have hD : ∀ i : Fin k, ‖n3_Sc s k ((i : ℕ) + 1) (c m) - Sh i‖ ≤ (D : ℝ) := by
      intro i
      have h3 := n3_Sc_bound hQ0 hQ hs hk ((i : ℕ) + 1) (c m) (by omega) (by omega)
        (fun j hj ↦ hpar j hj i)
      rw [← Complex.ofReal_ratCast] at h3
      refine h3.trans ?_
      have : n3_Dh Q k ((i : ℕ) + 1) (c m) ≤ D :=
        single_le_sum (f := fun ℓ ↦ n3_Dh Q k (ℓ + 1) (c m))
          (fun ℓ _ ↦ n3_Dh_nonneg hQ _ _ _) (mem_range.2 i.2)
      exact_mod_cast this
    have hM : ∀ i, |Sh i| ≤ |Sh ℓ0| := fun i ↦ by
      rw [hSh0]; simp only [Sh, ← Rat.cast_abs]; exact_mod_cast (hrows i).1
    have hDM' : (D : ℝ) < |Sh ℓ0| := by
      rw [hSh0, ← Rat.cast_abs]; exact_mod_cast hDM
    have hn := n3_norm_approx (fun i ↦ n3_Sc s k ((i : ℕ) + 1) (c m)) Sh ℓ0 hD hM hDM' ℓ
    have hr2 := (hrows ℓ).2
    have hr2' : 2 * (D : ℝ) / (|Sh ℓ0| - D) + |Sh ℓ / |Sh ℓ0| - (b m ℓ : ℝ)| ≤ β := by
      rw [hSh0]; simp only [Sh]; exact_mod_cast hr2
    calc ‖B m ℓ - ((b m ℓ : ℝ) : ℂ)‖
        ≤ ‖B m ℓ - ((Sh ℓ / |Sh ℓ0| : ℝ) : ℂ)‖ +
          ‖((Sh ℓ / |Sh ℓ0| : ℝ) : ℂ) - ((b m ℓ : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (D : ℝ) / (|Sh ℓ0| - D) + |Sh ℓ / |Sh ℓ0| - (b m ℓ : ℝ)| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add hn le_rfl
      _ ≤ β := hr2'
  refine le_singularValues_of_gram_approx hr (n3_A s k N c) B
    (fun m ↦ n3_A_rows hs0 hs1 k N c m) (fun m ℓ ↦ (b m ℓ : ℝ)) (fun _ ↦ (β : ℝ)) hB
    (ε := ε) (by exact_mod_cast hε) ?_ (fun i ℓ ↦ (V i ℓ : ℝ)) (by exact_mod_cast hc0) ?_
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast hβ
  · intro i
    have hg : ∀ i j, gramG (fun m ℓ ↦ (b m ℓ : ℝ)) (fun i ℓ ↦ (V i ℓ : ℝ)) (((c0 : ℝ) + ε) ^ 2) i j
        = (n3_gram b V ((c0 + ε) ^ 2) i j : ℝ) := fun i j ↦ by
      simp only [gramG, n3_gram]; push_cast; rfl
    simp only [hg]
    have h' : ((∑ j, (if j = i then 0 else |n3_gram b V ((c0 + ε) ^ 2) i j|) : ℚ) : ℝ) <
        (n3_gram b V ((c0 + ε) ^ 2) i i : ℝ) := by exact_mod_cast hdom i
    rw [Rat.cast_sum] at h'
    convert h' using 2 with j
    split_ifs <;> simp

end MockTheta.N3
