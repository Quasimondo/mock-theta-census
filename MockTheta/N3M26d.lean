module

public import MockTheta.K2C23
public import MockTheta.M6Eval
public import QSeries.Analytic.LaurentEvalZ
public import QSeries.Analytic.LaurentEvalExpand
public import QSeries.LinearAlgebra.TriangularRank
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Tactic

/-!
# v125 Observation M26 (d): the numerical ranks at `Q = 1/7` and `Q = −3/11`

Observation M26 (d) of v125: for `k = 4, 5` (and `k = 2, 3`), at `Q = 1/7` and `Q = −3/11`, the
matrix `(h_κ(ℓ))`, `1 ≤ ℓ ≤ k`, of the coefficients of `u_{−κ}` in `R_{k,ℓ}` has rank `⌈k/2⌉` on
the even `κ ≤ 22` and `⌊k/2⌋` on the odd `κ ≤ 21` (the next singular value is below `10⁻⁴⁰`, the
last nonzero one above `0.8`), and rank `k` on all `κ ≤ 22`.

Here the coefficient `h_κ(ℓ)` is `k2_h k ℓ κ = Σ_ρ C_{ℓ,ρ}·w_ρ(κ)` of Corollary 23 (b) of v146
(`MockTheta.K2C23`), a Laurent series in `s = Q^{1/2}`; its value at `s` is the absolutely
convergent sum `Σ_{n∈ℤ} [sⁿ]h·sⁿ` (`QSeries.Analytic.lev`). We show, for every `0 < |s| < 1`:

* the entries of `C`, the `w_ρ(κ)` and the `h_κ(ℓ)` converge absolutely at `s`, and the values
  satisfy `h_κ(ℓ)(s) = Σ_ρ C_{ℓ,ρ}(s)·w_ρ(κ)(s)` (`n3_hV_eq`);
* `det C(s) = s^{k(k−1)/2} ≠ 0` (the formal identity `det C = Q^{k(k−1)/4}` evaluated);
* `w_ρ(κ)(s) = 0` for `ρ ≢ κ + 1` and for `κ < ρ − 1`, `w_ρ(ρ − 1)(s) ≠ 0`;

so the matrix of values is `C(s)·W(s)` with `W(s)` triangular, and its rank is exactly the
number of admissible `ρ`. The ranks are exact (not numerical), for every `k` with `2 ≤ k ≤ 23`
and every such `s`; `Q = 1/7`, `Q = −3/11` are the cases `s² = Q`.
-/

@[expose] public section

open Finset PowerSeries Module Filter
open QSeries.Analytic QSeries.Identities QSeries.LinearAlgebra
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N3

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.K2C23 MockTheta.M6

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ ℂ

/-- The variable `s` of `ℂ⸨X⸩`. -/
abbrev n3_x : ℂ⸨X⸩ := HahnSeries.single 1 1

lemma n3_sL : (sL : ℂ⸨X⸩) = n3_x := by
  rw [sL, HahnSeries.ofPowerSeries_X]

lemma n3_lev_of (h : ∃ v, LEvZ (f : ℂ⸨X⸩) s v) (hs : s ≠ 0) : LEvZ f s (lev s f) := by
  obtain ⟨v, hv⟩ := h
  rw [hv.lev_eq hs]; exact hv

variable {s : ℂ}

/-! ## Values of the building blocks -/

lemma n3_lev_sL_zpow (hs : s ≠ 0) (n : ℤ) : LEvZ ((sL : ℂ⸨X⸩) ^ n) s (s ^ n) := by
  rw [n3_sL]; exact LEvZ.zpow_X hs n

lemma n3_Qt_inv_zpow (z : ℤ) : ((Qt : ℂ⸨X⸩)⁻¹) ^ z = (sL : ℂ⸨X⸩) ^ (-(2 * z)) := by
  rw [Qt_eq, ← zpow_neg_one, ← zpow_mul, ← zpow_mul]; ring_nf

lemma n3_lev_Qt_inv_zpow (hs : s ≠ 0) (z : ℤ) :
    LEvZ (((Qt : ℂ⸨X⸩)⁻¹) ^ z) s (((s ^ 2)⁻¹) ^ z) := by
  rw [n3_Qt_inv_zpow]
  refine (n3_lev_sL_zpow hs _).congr ?_
  rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul, ← zpow_mul]; ring_nf

lemma n3_lev_Qt_inv (hs : s ≠ 0) : LEvZ ((Qt : ℂ⸨X⸩)⁻¹) s ((s ^ 2)⁻¹) := by
  simpa using n3_lev_Qt_inv_zpow hs 1

lemma n3_lev_gbq {q : ℂ⸨X⸩} {w : ℂ} (hq : LEvZ q s w) (κ : ℕ) (t : ℤ) :
    LEvZ (gbq q κ t) s (gbq w κ t) := by
  unfold gbq
  split_ifs
  · exact hq.qChoose _ _
  · exact LEvZ.zero s

/-- The value of `X̃_κ(r, ρ)` at `s`: the same finite sum with `Q⁻¹ = s⁻²`. -/
def n3_XtV (s : ℂ) (k κ : ℕ) (r ρ : ℤ) : ℂ :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs),
    (((s ^ 2)⁻¹) ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) *
        gbq ((s ^ 2)⁻¹) κ (ρ - r - 2 * (k + 1) * j)
      - ((s ^ 2)⁻¹) ^ ((k * j + r) * ((k + 1) * j + ρ)) *
        gbq ((s ^ 2)⁻¹) κ (-ρ - r - 2 * (k + 1) * j))

lemma n3_lev_Xt (hs : s ≠ 0) (k κ : ℕ) (r ρ : ℤ) :
    LEvZ (Xt (K := ℂ) k κ r ρ) s (n3_XtV s k κ r ρ) := by
  unfold Xt n3_XtV
  refine LEvZ.sum _ fun j _ ↦ ?_
  exact ((n3_lev_Qt_inv_zpow hs _).mul (n3_lev_gbq (n3_lev_Qt_inv hs) _ _)).sub
    ((n3_lev_Qt_inv_zpow hs _).mul (n3_lev_gbq (n3_lev_Qt_inv hs) _ _))

lemma n3_Qt_x : (Qt : ℂ⸨X⸩) = expandL 2 n3_x := by
  rw [expandL_X, Qt_eq2, n3_sL]

lemma n3_lev_Pinv (hs : ‖s‖ < 1) (n : ℕ) :
    LEvZ (𝓛 (Pinv n)) s (((s ^ 2); s ^ 2)_n)⁻¹ := by
  have h := LEv.inv_qPochhammer (𝕜 := ℂ) (Q := s ^ 2) (by rw [norm_pow]; nlinarith [norm_nonneg s])
    n
  rw [← LEv.expandL_iff (N := 2), map_inv₀, map_qPochhammer, ← n3_Qt_x, ← map_Pinv] at h
  exact LEvZ.of_LEv h

lemma n3_topNil : IsTopologicallyNilpotent n3_x :=
  isTopologicallyNilpotent_of_valuation_le v_single_one_le

lemma n3_lev_Qinf_inv (hs : ‖s‖ < 1) :
    LEvZ (𝓛 ((Qinf : ℂ⟦X⟧)⁻¹)) s (qPochhammerInf (s ^ 2) (s ^ 2))⁻¹ := by
  obtain ⟨B, h⟩ := LEv.inv_qPochhammerInf (𝕜 := ℂ) (Q := s ^ 2)
    (by rw [norm_pow]; nlinarith [norm_nonneg s])
  rw [← LEv.expandL_iff (N := 2), map_inv₀, expandL_qPochhammerInf _ n3_topNil, ← n3_Qt_x,
    ← map_Qinf_inv] at h
  exact LEvZ.of_LEv h

/-! ## The matrix `C` -/

lemma n3_summable_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {e : ℤ → ℤ} (he : ∀ n, |n| ≤ e n) :
    Summable fun n : ℤ ↦ r ^ (2 * (e n).toNat) := by
  have hg : Summable (fun n : ℤ ↦ r ^ n.natAbs) :=
    Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr0 hr)
      (by simpa using summable_geometric_of_lt_one hr0 hr)
  refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  refine pow_le_pow_of_le_one hr0 hr.le ?_
  have := he n
  have : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
  omega

lemma n3_lev_sumX (hs : ‖s‖ < 1) {e : ℤ → ℤ} (he : ∀ n, |n| ≤ e n) :
    ∃ v B, LEv (𝓛 (∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e n).toNat))) s v B :=
  ⟨_, _, m6_lev_tsum (fun n ↦ 2 * (e n).toNat) (tendsto_toNat he)
    (fun n ↦ Or.inr ⟨1, _, by simp, le_rfl, by simp⟩) hs.le
    (n3_summable_pow (norm_nonneg _) hs he)⟩

lemma n3_lev_Nk (hs : ‖s‖ < 1) (k : ℕ) (ρ ℓ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ k) : ∃ v, LEvZ (𝓛 (Nk (K := ℂ) k ρ (2 * ℓ))) s v := by
  have h1 := hasSum_X_pow (K := ℂ) (e1_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  have h2 := hasSum_X_pow (K := ℂ) (e2_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  have hN : Nk (K := ℂ) k ρ (2 * ℓ) = (∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e1 k ρ (2 * ℓ) n).toNat)) -
      ∑' n : ℤ, (X : ℂ⟦X⟧) ^ (2 * (e2 k ρ (2 * ℓ) n).toNat) := (h1.sub h2).tsum_eq
  obtain ⟨v1, B1, l1⟩ := n3_lev_sumX hs (e1_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  obtain ⟨v2, B2, l2⟩ := n3_lev_sumX hs (e2_ge k ρ ℓ · hρ1 hρ hℓ1 hℓ)
  exact ⟨_, by rw [hN, map_sub]; exact (LEvZ.of_LEv l1).sub (LEvZ.of_LEv l2)⟩

lemma n3_lev_Cm (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k ℓ : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) : ∃ v, LEvZ (𝓛 (Cm (K := ℂ) k ℓ ρ)) s v := by
  obtain ⟨v, hv⟩ := n3_lev_Nk hs k ρ ℓ hρ1 hρ (by exact_mod_cast hℓ1) (by exact_mod_cast hℓ)
  refine ⟨((((ℓ : ℤ) - ρ).negOnePow : ℤ) : ℂ) * s ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat) * v *
    (qPochhammerInf (s ^ 2) (s ^ 2))⁻¹, ?_⟩
  rw [Cm, Cco, map_mul, map_mul, map_mul, map_pow, ← sL]
  have hu : ∀ u : ℤˣ, 𝓛 (u : ℂ⟦X⟧) = ((u : ℤ) : ℂ⸨X⸩) := fun u ↦ by
    rw [show (u : ℂ⟦X⟧) = ((u : ℤ) : ℂ⟦X⟧) from rfl, map_intCast]
  rw [hu]
  refine (((LEvZ.intCast _ s).mul ?_).mul hv).mul (n3_lev_Qinf_inv hs)
  have := n3_lev_sL_zpow hs0 ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat)
  rwa [zpow_natCast, zpow_natCast] at this

/-- The values `C_{ℓ,ρ}(s)`, `ℓ = i + 1`, `ρ = j + 1`. -/
def n3_CV (s : ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k ↦ lev s (𝓛 (Cm (K := ℂ) k ((i : ℕ) + 1) ((j : ℤ) + 1)))

lemma n3_lev_C (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (i j : Fin k) :
    LEvZ (k2_C (K := ℂ) k i j) s (n3_CV s k i j) :=
  n3_lev_of (n3_lev_Cm hs0 hs k _ _ (by omega) (by have := j.2; omega) (by omega)
    (by have := i.2; omega)) hs0

/-- `det C(s) = s^{k(k−1)/2}`: the identity `det C = Q^{k(k−1)/4}` evaluated. -/
theorem n3_det_CV (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) :
    (n3_CV s k).det = s ^ (k * (k - 1) / 2) := by
  have h1 := LEvZ.det (fun i j ↦ n3_lev_C hs0 hs k i j)
  rw [k2_C_det, map_pow, ← sL] at h1
  have h2 := n3_lev_sL_zpow hs0 ((k * (k - 1) / 2 : ℕ) : ℤ)
  rw [zpow_natCast, zpow_natCast] at h2
  exact h1.unique h2 hs0

lemma n3_det_CV_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) : (n3_CV s k).det ≠ 0 := by
  rw [n3_det_CV hs0 hs]; exact pow_ne_zero _ hs0

/-! ## The sequences `w_ρ(κ)` and the coefficients `h_κ(ℓ)` -/

lemma n3_lev_w (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (ρ : ℤ) (κ : ℕ) :
    LEvZ (k2_w (K := ℂ) k ρ κ) s
      (s ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2)) * n3_XtV s k κ 1 ρ *
        (((s ^ 2); s ^ 2)_κ)⁻¹) :=
  ((n3_lev_sL_zpow hs0 _).mul (n3_lev_Xt hs0 k κ 1 ρ)).mul (n3_lev_Pinv hs κ)

/-- The value `w_ρ(κ)(s)`. -/
def n3_wV (s : ℂ) (k : ℕ) (ρ : ℤ) (κ : ℕ) : ℂ := lev s (k2_w (K := ℂ) k ρ κ)

/-- The value `h_κ(ℓ)(s)` of the coefficient of `u_{−κ}` in `R_{k,ℓ}`. -/
def n3_hV (s : ℂ) (k ℓ κ : ℕ) : ℂ := lev s (k2_h (K := ℂ) k ℓ κ)

lemma n3_lev_wV (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (ρ : ℤ) (κ : ℕ) :
    LEvZ (k2_w (K := ℂ) k ρ κ) s (n3_wV s k ρ κ) :=
  n3_lev_of ⟨_, n3_lev_w hs0 hs k ρ κ⟩ hs0

/-- **`h_κ(ℓ)(s) = Σ_ρ C_{ℓ,ρ}(s)·w_ρ(κ)(s)`**, all sums absolutely convergent. -/
theorem n3_hV_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (i : Fin k) (κ : ℕ) :
    LEvZ (k2_h (K := ℂ) k ((i : ℕ) + 1) κ) s (n3_hV s k ((i : ℕ) + 1) κ) ∧
    n3_hV s k ((i : ℕ) + 1) κ = ∑ j : Fin k, n3_CV s k i j * n3_wV s k ((j : ℤ) + 1) κ := by
  have h : LEvZ (k2_h (K := ℂ) k ((i : ℕ) + 1) κ) s
      (∑ j : Fin k, n3_CV s k i j * n3_wV s k ((j : ℤ) + 1) κ) := by
    rw [k2_h, k2_sum_fin]
    exact LEvZ.sum _ fun j _ ↦ (n3_lev_C hs0 hs k i j).mul (n3_lev_wV hs0 hs k _ κ)
  exact ⟨n3_lev_of ⟨_, h⟩ hs0, h.lev_eq hs0⟩

lemma n3_wV_zero (hs0 : s ≠ 0) {k : ℕ} {ρ : ℤ} {κ : ℕ} (h : k2_w (K := ℂ) k ρ κ = 0) :
    n3_wV s k ρ κ = 0 := by
  rw [n3_wV, h]; exact (LEvZ.zero s).lev_eq hs0

lemma n3_wV_parity (hs0 : s ≠ 0) (k κ : ℕ) (ρ : ℤ) (h : ¬ (2 : ℤ) ∣ κ + ρ - 1) :
    n3_wV s k ρ κ = 0 :=
  n3_wV_zero hs0 (k2_w_parity k κ ρ h)

lemma n3_wV_below (hs0 : s ≠ 0) (k κ : ℕ) (ρ : ℤ) (hρ : ρ ≤ k) (hκ : (κ : ℤ) + 1 < ρ) :
    n3_wV s k ρ κ = 0 :=
  n3_wV_zero hs0 (by rw [k2_w, k2_Xt_below k κ ρ hρ hκ]; ring)

lemma n3_wV_diag (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k κ : ℕ) (ρ : ℤ) (hρ : ρ ≤ k)
    (hκ : (κ : ℤ) + 1 = ρ) : n3_wV s k ρ κ ≠ 0 := by
  have h := (n3_lev_sL_zpow hs0 ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2))).mul
    ((LEvZ.one s).mul (n3_lev_Pinv hs κ))
  rw [← mul_assoc, ← k2_Xt_diag (K := ℂ) k κ ρ hρ hκ, ← k2_w] at h
  rw [n3_wV, h.lev_eq hs0, one_mul]
  refine mul_ne_zero (zpow_ne_zero _ hs0) (inv_ne_zero ?_)
  exact qPochhammer_self_ne_zero (by rw [norm_pow]; nlinarith [norm_nonneg s]) κ

/-! ## The ranks -/

/-- The matrix `(h_κ(ℓ)(s))`, rows `ℓ = i + 1`, columns `κ = c(m)`. -/
def n3_H (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) : Matrix (Fin k) (Fin N) ℂ :=
  Matrix.of fun i m ↦ n3_hV s k ((i : ℕ) + 1) (c m)

/-- The matrix `(w_ρ(κ)(s))`, rows `ρ = i + 1`, columns `κ = c(m)`. -/
def n3_G (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) : Matrix (Fin k) (Fin N) ℂ :=
  Matrix.of fun i m ↦ n3_wV s k ((i : ℤ) + 1) (c m)

lemma n3_H_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k N : ℕ) (c : Fin N → ℕ) :
    n3_H s k N c = n3_CV s k * n3_G s k N c := by
  ext i m
  rw [Matrix.mul_apply, n3_H, Matrix.of_apply, (n3_hV_eq hs0 hs k i (c m)).2]
  rfl

/-- All `κ ≤ 22`: rank `k` (for `k ≤ 23`). -/
theorem n3_rank_all (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (hk : k ≤ 23) :
    (n3_H s k 23 fun m ↦ (m : ℕ)).rank = k := by
  rw [n3_H_eq hs0 hs]
  have := rank_mul_of_first_ne_zero (n3_CV s k) (n3_det_CV_ne hs0 hs k) (n3_G s k 23 fun m ↦ m)
    Finset.univ (fun ρ h ↦ absurd (Finset.mem_univ ρ) h) (fun i ↦ ⟨i, by omega⟩)
    (fun i _ j _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ n3_wV_diag hs0 hs k _ _ (by have := i.2; omega) (by simp))
    (fun i _ m hm ↦ n3_wV_below hs0 k _ _ (by have := i.2; omega)
      (by have : (m : ℕ) < i := hm; simp only; omega))
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Even `κ ≤ 22`: rank `⌈k/2⌉` (for `k ≤ 24`). -/
theorem n3_rank_even (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (hk : k ≤ 24) :
    (n3_H s k 12 fun m ↦ 2 * (m : ℕ)).rank = (k + 1) / 2 := by
  rw [n3_H_eq hs0 hs]
  set P := (Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i.val % 2 = 0 % 2
  have hP : ∀ i : Fin k, i ∈ P ↔ (i : ℕ) % 2 = 0 := fun i ↦ by simp [P]
  have := rank_mul_of_first_ne_zero (n3_CV s k) (n3_det_CV_ne hs0 hs k)
    (n3_G s k 12 fun m ↦ 2 * m) P
    (fun i hi ↦ by
      funext m
      exact n3_wV_parity hs0 k _ _ (by rw [hP] at hi; push_cast; omega))
    (fun i ↦ ⟨(i : ℕ) / 2, by have := i.2; omega⟩)
    (fun i hi j hj h ↦ by
      rw [Finset.mem_coe, hP] at hi hj
      exact Fin.ext (by have := congrArg Fin.val h; simp only at this; omega))
    (fun i hi ↦ n3_wV_diag hs0 hs k _ _ (by have := i.2; omega)
      (by rw [hP] at hi; simp only; push_cast; omega))
    (fun i hi m hm ↦ n3_wV_below hs0 k _ _ (by have := i.2; omega)
      (by have : (m : ℕ) < i / 2 := hm; simp only; push_cast; omega))
  rw [this, k2_card_parity k 0]
  simp

/-- Odd `κ ≤ 21`: rank `⌊k/2⌋` (for `k ≤ 23`). -/
theorem n3_rank_odd (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (hk : k ≤ 23) :
    (n3_H s k 11 fun m ↦ 2 * (m : ℕ) + 1).rank = k / 2 := by
  rw [n3_H_eq hs0 hs]
  set P := (Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i.val % 2 = 1 % 2
  have hP : ∀ i : Fin k, i ∈ P ↔ (i : ℕ) % 2 = 1 := fun i ↦ by simp [P]
  have := rank_mul_of_first_ne_zero (n3_CV s k) (n3_det_CV_ne hs0 hs k)
    (n3_G s k 11 fun m ↦ 2 * m + 1) P
    (fun i hi ↦ by
      funext m
      exact n3_wV_parity hs0 k _ _ (by rw [hP] at hi; push_cast; omega))
    (fun i ↦ ⟨((i : ℕ) - 1) / 2, by have := i.2; omega⟩)
    (fun i hi j hj h ↦ by
      rw [Finset.mem_coe, hP] at hi hj
      exact Fin.ext (by have := congrArg Fin.val h; simp only at this; omega))
    (fun i hi ↦ n3_wV_diag hs0 hs k _ _ (by have := i.2; omega)
      (by rw [hP] at hi; simp only; push_cast; omega))
    (fun i hi m hm ↦ n3_wV_below hs0 k _ _ (by have := i.2; omega)
      (by have : (m : ℕ) < (i - 1) / 2 := hm; simp only; push_cast; omega))
  rw [this, k2_card_parity k 1]
  simp

/-! ## The normalised matrix of the numerics and its singular values -/

/-- `max_ℓ |h_κ(ℓ)(s)|` for the column `κ = c(m)`. -/
def n3_nrm (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) (m : Fin N) : ℝ :=
  ⨆ j : Fin k, ‖n3_hV s k ((j : ℕ) + 1) (c m)‖

/-- The matrix of `psi_star/v125/rank.py`: rows `κ = c(m)`, columns `ℓ`, each row divided by its
largest absolute value. -/
def n3_A (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) : Matrix (Fin N) (Fin k) ℂ :=
  Matrix.of fun m i ↦ n3_hV s k ((i : ℕ) + 1) (c m) / (n3_nrm s k N c m : ℂ)

lemma n3_rank_A (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) : (n3_A s k N c).rank = (n3_H s k N c).rank := by
  classical
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun m ↦
    if n3_nrm s k N c m = 0 then 1 else ((n3_nrm s k N c m : ℂ))⁻¹
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro m _
    split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (by exact_mod_cast h)
  have hA : n3_A s k N c = D * (n3_H s k N c).transpose := by
    ext m i
    rw [Matrix.diagonal_mul, n3_A, Matrix.of_apply, Matrix.transpose_apply, n3_H,
      Matrix.of_apply]
    split_ifs with h
    · have hle : ‖n3_hV s k ((i : ℕ) + 1) (c m)‖ ≤ n3_nrm s k N c m :=
        le_ciSup (f := fun j : Fin k ↦ ‖n3_hV s k ((j : ℕ) + 1) (c m)‖)
          (Set.finite_range _).bddAbove i
      have h0 : n3_hV s k ((i : ℕ) + 1) (c m) = 0 := norm_le_zero_iff.1 (h ▸ hle)
      rw [h0]; simp
    · rw [div_eq_inv_mul]
  rw [hA, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hD, Matrix.rank_transpose]

/-- The linear map `ℂ^k → ℂ^N` of the normalised matrix, whose singular values `rank.py` prints. -/
def n3_T (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) :
    EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanLin (n3_A s k N c)

lemma n3_finrank_T (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) :
    finrank ℂ (LinearMap.range (n3_T s k N c)) = (n3_H s k N c).rank := by
  rw [← n3_rank_A, Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℂ).toBasis, n3_T, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- With rank `r`: the singular value number `r` (counted from `0`) is `0`, the one before is
positive. -/
lemma n3_sv (s : ℂ) (k N : ℕ) (c : Fin N → ℕ) {r : ℕ} (hr : (n3_H s k N c).rank = r)
    (hr0 : 0 < r) :
    (n3_T s k N c).singularValues r = 0 ∧ 0 < (n3_T s k N c).singularValues (r - 1) := by
  have h := n3_finrank_T s k N c
  rw [hr] at h
  refine ⟨h ▸ LinearMap.singularValues_finrank_range_self _, ?_⟩
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range, h]
  omega

/-! ## Observation M26 (d) -/

/-- M26 (d) at every `0 < |s| < 1`, `Q = s²`, for `2 ≤ k ≤ 23`: the coefficients converge
absolutely; rank `⌈k/2⌉` on the even `κ ≤ 22`, `⌊k/2⌋` on the odd `κ ≤ 21`, `k` on all `κ ≤ 22`;
for the normalised matrices of `rank.py` the singular value after the last nonzero one is `0`. -/
theorem n3_m26d_gen (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ 23) :
    (∀ ℓ κ : ℕ, 1 ≤ ℓ → ℓ ≤ k → LEvZ (k2_h (K := ℂ) k ℓ κ) s (n3_hV s k ℓ κ)) ∧
    (n3_H s k 12 fun m ↦ 2 * (m : ℕ)).rank = (k + 1) / 2 ∧
    (n3_H s k 11 fun m ↦ 2 * (m : ℕ) + 1).rank = k / 2 ∧
    (n3_H s k 23 fun m ↦ (m : ℕ)).rank = k ∧
    (n3_T s k 12 fun m ↦ 2 * (m : ℕ)).singularValues ((k + 1) / 2) = 0 ∧
    0 < (n3_T s k 12 fun m ↦ 2 * (m : ℕ)).singularValues ((k + 1) / 2 - 1) ∧
    (n3_T s k 11 fun m ↦ 2 * (m : ℕ) + 1).singularValues (k / 2) = 0 ∧
    0 < (n3_T s k 11 fun m ↦ 2 * (m : ℕ) + 1).singularValues (k / 2 - 1) := by
  have he := n3_rank_even hs0 hs k (by omega)
  have ho := n3_rank_odd hs0 hs k hk
  obtain ⟨e1, e2⟩ := n3_sv s k 12 _ he (by omega)
  obtain ⟨o1, o2⟩ := n3_sv s k 11 _ ho (by omega)
  refine ⟨fun ℓ κ h1 h2 ↦ ?_, he, ho, n3_rank_all hs0 hs k hk, e1, e2, o1, o2⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin k, (i : ℕ) + 1 = ℓ := ⟨⟨ℓ - 1, by omega⟩, by simp; omega⟩
  exact (n3_hV_eq hs0 hs k i κ).1

lemma n3_s_of_sq {s Q : ℂ} (h : s ^ 2 = Q) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : s ≠ 0 ∧ ‖s‖ < 1 := by
  refine ⟨fun h0 ↦ hQ0 (by rw [← h, h0]; ring), ?_⟩
  have : ‖s‖ ^ 2 < 1 := by rw [← norm_pow, h]; exact hQ
  nlinarith [norm_nonneg s]

/-- Observation M26 (d) of v125 without the bound `0.8` (for that see `n3_m26d` in
`MockTheta.N3M26dFinal`): for `k = 2, …, 5` and `Q = 1/7`, `Q = −3/11` (any `s` with `s² = Q`),
absolute convergence, the ranks `⌈k/2⌉`, `⌊k/2⌋`, `k`, and for the matrices normalised as in
`rank.py` the next singular value is `0` (below `10⁻⁴⁰`) and the last one counted by the rank is
positive. -/
theorem n3_m26d_ranks (Q : ℂ) (hQ : Q = 1 / 7 ∨ Q = -3 / 11) (s : ℂ) (hs : s ^ 2 = Q) (k : ℕ)
    (hk2 : 2 ≤ k) (hk : k ≤ 5) :
    (∀ ℓ κ : ℕ, 1 ≤ ℓ → ℓ ≤ k → LEvZ (k2_h (K := ℂ) k ℓ κ) s (n3_hV s k ℓ κ)) ∧
    (n3_H s k 12 fun m ↦ 2 * (m : ℕ)).rank = (k + 1) / 2 ∧
    (n3_H s k 11 fun m ↦ 2 * (m : ℕ) + 1).rank = k / 2 ∧
    (n3_H s k 23 fun m ↦ (m : ℕ)).rank = k ∧
    (n3_T s k 12 fun m ↦ 2 * (m : ℕ)).singularValues ((k + 1) / 2) < 10 ^ (-40 : ℤ) ∧
    0 < (n3_T s k 12 fun m ↦ 2 * (m : ℕ)).singularValues ((k + 1) / 2 - 1) ∧
    (n3_T s k 11 fun m ↦ 2 * (m : ℕ) + 1).singularValues (k / 2) < 10 ^ (-40 : ℤ) ∧
    0 < (n3_T s k 11 fun m ↦ 2 * (m : ℕ) + 1).singularValues (k / 2 - 1) := by
  have hQ0 : Q ≠ 0 ∧ ‖Q‖ < 1 := by
    rcases hQ with rfl | rfl <;> norm_num [norm_div]
  obtain ⟨hs0, hs1⟩ := n3_s_of_sq hs hQ0.1 hQ0.2
  obtain ⟨a, b, c, d, e1, e2, o1, o2⟩ := n3_m26d_gen hs0 hs1 k hk2 (by omega)
  exact ⟨a, b, c, d, by rw [e1]; positivity, e2, by rw [o1]; positivity, o2⟩

end MockTheta.N3
