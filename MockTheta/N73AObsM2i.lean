module

public import MockTheta.N73FLat103
public import MockTheta.N73AObsM2
import Mathlib.Tactic

/-!
# v85 Observation M2 (i): the convergent part is the open cone

Setting of `MockTheta/V85T86.lean`: `K⸨X⸩`, `Q = X⁴` (`ve_Q`), `Hi`, `Tt` (`ve_HiE`, `ve_TtE`).
With the rule `Θr(±1) = ∓½Q^{1/4}` (`n73f_Θr`) Theorem 86 (c) and Theorem 94 (b) give
`Ĝ(−1) = −½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] − ½(Q)∞·Σ_{k≥1} Q^{k²}/(Q)_{2k−1}` formally
(`n73a_m2i_formal`). Evaluated at `t = e(w/4)` (`Im w > 0`) the double sum is `−P₁` (Theorem 103
of v96, `n73f_theorem103_an`), the boundary series is the theta series of Observation M2 (ii)
(`n73a_obsM2_ii`, evaluated at `Q`), and `P₁` minus half of its boundary is the open cone.
-/

@[expose] public section

open Complex Finset Filter WithZero QSeries.Analytic QSeries.Identities
open scoped Real QTheory LaurentSeries

noncomputable section

namespace MockTheta.N73

open MockTheta.Theorem31 MockTheta.V85 MockTheta.V92 MockTheta.N60

/-! ### The formal identity -/

section Formal

variable {K : Type*} [Field K]

/-- `½[Hi(−1)·Tt(1) + Hi(1)·Tt(−1)]`, formal. -/
def n73a_m2i_L : K⸨X⸩ := (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1)) / 2

/-- The terms `Q^{(k+1)²}/(Q)_{2k+1}` (`Q = X⁴`). -/
def n73a_m2i_bt (k : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ (4 * (k + 1) ^ 2) * ((ve_Q; ve_Q)_(2 * k + 1))⁻¹

lemma n73a_m2i_hasSum_diff :
    HasSum (fun k : ℕ ↦ (2 : K⸨X⸩) * n73a_m2i_bt k)
      ((pp : K⸨X⸩) * (ve_HiE (-1) - ve_HiE 1)) := by
  have h := ((ve_hasSum_Hi (K := K) (-1)).sub (ve_hasSum_Hi 1)).mul_left (pp : K⸨X⸩)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b e ↦ by simp at e; omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ve_Hi, PowerSeries.coeff_mk, n73a_m2i_bt]
    have ho : (-1 : K⸨X⸩) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [ho, one_pow, div_eq_mul_inv]
    have hp : (pp : K⸨X⸩) ^ (4 * (k + 1) ^ 2) =
        pp * pp ^ ((2 * k + 1) ^ 2 + 2 * (2 * k + 1)) := by
      rw [← pow_succ']; congr 1; ring
    rw [hp]; ring
  · intro n hn
    obtain ⟨j, rfl⟩ : Even n := by
      rcases Nat.even_or_odd n with he | ⟨j, rfl⟩
      · exact he
      · exact absurd ⟨j, rfl⟩ hn
    simp only [ve_Hi, PowerSeries.coeff_mk, ← two_mul, pow_mul]
    simp

lemma n73a_m2i_summable (hK : (2 : K) ≠ 0) : Summable (n73a_m2i_bt (K := K)) := by
  have h := (n73a_m2i_hasSum_diff.summable.mul_left ((2 : K⸨X⸩)⁻¹))
  have h2 : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (R := K) (Γ := ℤ)) 2]
    exact (map_ne_zero _).2 hK
  simpa [← mul_assoc, inv_mul_cancel₀ h2] using h

/-- `Q^{1/4}·(Hi(−1) − Hi(1)) = 2·Σ_{k≥0} Q^{(k+1)²}/(Q)_{2k+1}`. -/
lemma n73a_m2i_diff (hK : (2 : K) ≠ 0) :
    (pp : K⸨X⸩) * (ve_HiE (-1) - ve_HiE 1) = 2 * ∑' k, n73a_m2i_bt k :=
  (n73a_m2i_hasSum_diff.unique ((n73a_m2i_summable hK).hasSum.mul_left 2))

/-- **The formal identity**: `½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] = −Ĝ(−1) − ½(Q)∞·Σ Q^{(k+1)²}/(Q)_{2k+1}`
with `Ĝ(−1)` the double sum of Theorem 94 (b). -/
lemma n73a_m2i_formal (hK : (2 : K) ≠ 0) :
    (n73a_m2i_L : K⸨X⸩) = -n73f_Df 0 - ve_E * (∑' k, n73a_m2i_bt k) / 2 := by
  have hG := n73f_Ghat_eq hK 0
  have hd := n73a_m2i_diff hK
  rw [mul_zero, zpow_zero] at hG
  rw [← hG, ve_Ghat, ve_That, ve_That, n73f_Θr_one, n73f_Θr_neg_one, n73a_m2i_L]
  have h2 : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (R := K) (Γ := ℤ)) 2]
    exact (map_ne_zero _).2 hK
  have : (∑' k, n73a_m2i_bt k : K⸨X⸩) = pp * (ve_HiE (-1) - ve_HiE 1) / 2 := by
    rw [hd]; field_simp
  rw [this]
  field_simp
  ring

end Formal

/-! ### Evaluation at `t`, `t⁴ = Q` -/

/-- `Σ_{k≥0} Q^{(k+1)²}/(Q)_{2k+1}`. -/
def n73a_m2i_Sa (Q : ℂ) : ℂ := ∑' k : ℕ, Q ^ ((k + 1) ^ 2) * ((Q; Q)_(2 * k + 1))⁻¹

/-- The boundary series `Q·Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2})`. -/
def n73a_m2i_Bd (Q : ℂ) : ℂ :=
  Q * ∑' m : ℤ, (Q ^ (15 * m ^ 2 + 7 * m).toNat - Q ^ (15 * m ^ 2 + 13 * m + 2).toNat)

/-- The bound of one term. -/
def n73a_m2i_bB (r : ℝ) (k : ℕ) : ℝ :=
  r ^ ((k + 1) ^ 2) * ∏ i ∈ range (2 * k + 1), (1 - r ^ (i + 1))⁻¹

lemma n73a_m2i_bB_summable {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : Summable (n73a_m2i_bB r) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr).mul_left (Real.exp (1 / (1 - r) ^ 2)))
  · refine mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ inv_nonneg.2 ?_)
    have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr (by omega)
    linarith
  · rw [n73a_m2i_bB, mul_comm]
    exact mul_le_mul (n73f_prod_inv_le hr0 hr _) (pow_le_pow_of_le_one hr0 hr.le (by nlinarith))
      (by positivity) (by positivity)

lemma n73a_m2i_lev_bt {t : ℂ} (hQ : ‖t ^ 4‖ < 1) (k : ℕ) :
    LEv (n73f_x ^ 0 * (n73a_m2i_bt k : ℂ⸨X⸩)) t
      (t ^ 0 * ((t ^ 4) ^ ((k + 1) ^ 2) * ((t ^ 4; t ^ 4)_(2 * k + 1))⁻¹))
      (n73a_m2i_bB ‖t ^ 4‖ k) := by
  rw [pow_zero, pow_zero, one_mul, one_mul, n73a_m2i_bt, n73f_ve_ip_expand, n73f_pp_eq]
  have h := (LEv.X_pow t (4 * (k + 1) ^ 2)).mul
    (LEv.expandL_iff.mpr (LEv.inv_qPochhammer hQ (2 * k + 1)))
  have e1 : t ^ (4 * (k + 1) ^ 2) = (t ^ 4) ^ ((k + 1) ^ 2) := pow_mul _ _ _
  have e2 : ‖t‖ ^ (4 * (k + 1) ^ 2) = ‖t ^ 4‖ ^ ((k + 1) ^ 2) := by rw [norm_pow, pow_mul]
  rw [e1, e2] at h
  exact h

lemma n73a_m2i_lev_S {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) :
    LEvZ (∑' k, (n73a_m2i_bt k : ℂ⸨X⸩)) t (n73a_m2i_Sa (t ^ 4)) :=
  (n73f_levZ_tsum 0 (n73a_m2i_summable (by norm_num)) (n73a_m2i_lev_bt hQ)
    (n73a_m2i_bB_summable (norm_nonneg _) hQ) ht).1

/-- **The value of `½[Hi(−1)Tt(1) + Hi(1)Tt(−1)]`** at `t` (`0 < |t| < 1`): `−u₀ − ½(Q)∞·S(Q)`. -/
lemma n73a_m2i_lev_L {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) :
    LEvZ (n73a_m2i_L : ℂ⸨X⸩) t
      (-n73f_uA (t ^ 4) 0 - qPochhammerInf (t ^ 4) (t ^ 4) * n73a_m2i_Sa (t ^ 4) / 2) := by
  obtain ⟨B, hE⟩ := n73f_lev_E hQ
  rw [n73a_m2i_formal (by norm_num), mul_div_assoc, mul_div_assoc]
  exact (n73f_lev_Df ht hQ 0).neg.sub ((LEvZ.of_LEv hE).mul (n73f_levZ_half (n73a_m2i_lev_S ht hQ)))

/-! ### Observation M2 (ii) at `Q` -/

lemma n73a_m2i_summable_g :
    Summable (fun k : ℕ ↦ (pp : ℂ⸨X⸩) ^ ((k + 1) ^ 2) / ((pp : ℂ⸨X⸩); pp)_(2 * k + 1)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop D.toNat] with k hk
  rw [map_div₀, V104.v_poch_pp, div_one, V104.v_pp_pow, exp_le_exp]
  have : (D.toNat : ℤ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith [Int.self_le_toNat D]

lemma n73a_m2i_lev_g {s : ℂ} (hs : ‖s‖ < 1) (k : ℕ) :
    LEv (n73f_x ^ 0 * ((pp : ℂ⸨X⸩) ^ ((k + 1) ^ 2) / ((pp : ℂ⸨X⸩); pp)_(2 * k + 1))) s
      (s ^ 0 * (s ^ ((k + 1) ^ 2) * ((s; s)_(2 * k + 1))⁻¹)) (n73a_m2i_bB ‖s‖ k) := by
  rw [pow_zero, pow_zero, one_mul, one_mul, div_eq_mul_inv]
  have h := (LEv.X_pow s ((k + 1) ^ 2)).mul (LEv.inv_qPochhammer hs (2 * k + 1))
  exact h

lemma n73a_m2i_pow_toNat {e : ℤ} (he : 0 ≤ e) :
    (pp : ℂ⸨X⸩) ^ e = (pp : ℂ⸨X⸩) ^ e.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg he]

lemma n73a_m2i_e1 (m : ℤ) : 0 ≤ 15 * m ^ 2 + 7 * m := by nlinarith [sq_nonneg (2 * m + 1)]

lemma n73a_m2i_e2 (m : ℤ) : 0 ≤ 15 * m ^ 2 + 13 * m + 2 := by nlinarith [sq_nonneg (2 * m + 1)]

lemma n73a_m2i_natAbs_le {e : ℤ} (m : ℤ) (h : |m| ≤ e) : m.natAbs ≤ e.toNat := by
  have : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
  omega

lemma n73a_m2i_summable_abs {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun m : ℤ ↦ r ^ m.natAbs) := by
  have hg := summable_geometric_of_lt_one hr0 hr
  exact Summable.of_nat_of_neg (by simpa using hg) (by simpa using hg)

lemma n73a_m2i_lev_th (s : ℂ) (m : ℤ) :
    LEv (n73f_x ^ 0 * ((pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
        (pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2))) s
      (s ^ 0 * (s ^ (15 * m ^ 2 + 7 * m).toNat - s ^ (15 * m ^ 2 + 13 * m + 2).toNat))
      (‖s‖ ^ (15 * m ^ 2 + 7 * m).toNat + ‖s‖ ^ (15 * m ^ 2 + 13 * m + 2).toNat) := by
  rw [pow_zero, pow_zero, one_mul, one_mul, n73a_m2i_pow_toNat (n73a_m2i_e1 m),
    n73a_m2i_pow_toNat (n73a_m2i_e2 m)]
  exact (LEv.X_pow s _).sub (LEv.X_pow s _)

lemma n73a_m2i_summable_th : Summable (fun m : ℤ ↦ (pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
    (pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2)) := by
  have s3 := n73a_summable_pp (K := ℂ) (fun m ↦ 15 * m ^ 2 + 7 * m) 15
    (fun n ↦ by linarith [n73a_abs_le 7 0 (by norm_num) le_rfl n])
  have s4 := n73a_summable_pp (K := ℂ) (fun m ↦ 15 * m ^ 2 + 13 * m + 2) 15
    (fun n ↦ by linarith [n73a_abs_le 13 2 (by norm_num) (by norm_num) n])
  exact s3.sub s4

lemma n73a_m2i_summable_thB {s : ℂ} (hs : ‖s‖ < 1) : Summable (fun m : ℤ ↦
    ‖s‖ ^ (15 * m ^ 2 + 7 * m).toNat + ‖s‖ ^ (15 * m ^ 2 + 13 * m + 2).toNat) := by
  have hg := n73a_m2i_summable_abs (norm_nonneg s) hs
  refine Summable.add ?_ ?_ <;>
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ pow_le_pow_of_le_one (norm_nonneg _) hs.le (n73a_m2i_natAbs_le m ?_)) hg <;>
    · rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · have h1 : m ≤ -1 := by omega
        rw [abs_of_neg h]; nlinarith

/-- **Observation M2 (ii) at `Q`** (`0 < |Q| < 1`): `(Q)∞·Σ_{k≥0} Q^{(k+1)²}/(Q)_{2k+1}` is the
boundary series `Q·Σ_m (Q^{15m²+7m} − Q^{15m²+13m+2})`. -/
lemma n73a_m2i_ii_an {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    qPochhammerInf s s * n73a_m2i_Sa s = n73a_m2i_Bd s := by
  have hM := (n73a_obsM2_ii (K := ℂ)).1.trans (n73a_obsM2_ii (K := ℂ)).2.1
  obtain ⟨B, hE⟩ := LEv.qPochhammerInf_C (c := (1 : ℂ)) (norm_one.le) hs
  rw [map_one, one_mul, one_mul] at hE
  have hS := (n73f_levZ_tsum 0 n73a_m2i_summable_g (n73a_m2i_lev_g hs)
    (n73a_m2i_bB_summable (norm_nonneg _) hs) hs0).1
  have hT := (n73f_levZ_tsum 0 n73a_m2i_summable_th (n73a_m2i_lev_th s)
    (n73a_m2i_summable_thB hs) hs0).1
  have hX : LEvZ (pp : ℂ⸨X⸩) s s := by
    have h1 := LEv.X_pow s 1
    rw [pow_one, pow_one] at h1
    exact LEvZ.of_LEv h1
  have hl := (LEvZ.of_LEv hE).mul hS
  have hr := hX.mul hT
  have hl' : LEvZ (pp * ∑' m : ℤ, ((pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
      (pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2))) s (qPochhammerInf s s * n73a_m2i_Sa s) :=
    hl.of_eq hM
  exact hl'.unique hr hs0

/-! ### The cone -/

/-- The term `(−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}` at `(n, ν)`, `Q = e(w)`. -/
def n73a_m2i_T (w : ℂ) (n : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ (n.1 + n.2) *
    cexp (2 * π * I * w * (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + 3 * n.1) : ℝ) / 2))

/-- **The open cone** `Σ_{|10n+3| < |6ν+1|} (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}`, `Q = e(w)`. -/
def n73a_m2i_open (w : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, if |10 * n.1 + 3| < |6 * n.2 + 1| then n73a_m2i_T w n else 0

/-- The boundary terms. -/
def n73a_m2i_bdT (w : ℂ) (n : ℤ × ℤ) : ℂ :=
  if |10 * n.1 + 3| = |6 * n.2 + 1| then n73a_m2i_T w n else 0

/-- The summand of `P₁`. -/
def n73a_m2i_f1 (w : ℂ) (n : ℤ × ℤ) : ℂ :=
  (V209.half3 |(10 * n.1 + 3 : ℝ)| |(6 * n.2 + 1 : ℝ)| : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
    cexp (2 * π * I * w * (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + 3 * n.1) : ℝ) / 2))

lemma n73a_m2i_P1_eq (w : ℂ) : n60f_P1 w = ∑' n, n73a_m2i_f1 w n := rfl

lemma n73a_m2i_summable_f1 {w : ℂ} (hw : 0 < w.im) :
    Summable fun n ↦ ‖n73a_m2i_f1 w n‖ := by
  have h := n73f_summable_cone_norm (Or.inr rfl) hw
  rw [← (Equiv.prodComm ℤ ℤ).summable_iff]
  refine h.congr fun q ↦ ?_
  have e := n73f_cone_term (Or.inr rfl) w q
  rw [← norm_pow, ← norm_mul, e]
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    n73a_m2i_f1]
  push_cast; ring_nf

lemma n73a_m2i_half3 (n : ℤ × ℤ) :
    (V209.half3 |(10 * n.1 + 3 : ℝ)| |(6 * n.2 + 1 : ℝ)| : ℂ) =
      (if |10 * n.1 + 3| < |6 * n.2 + 1| then 1 else 0) +
        (if |10 * n.1 + 3| = |6 * n.2 + 1| then 1 / 2 else 0) := by
  have cX : |(10 * n.1 + 3 : ℝ)| = ((|10 * n.1 + 3| : ℤ) : ℝ) := by push_cast; rfl
  have cY : |(6 * n.2 + 1 : ℝ)| = ((|6 * n.2 + 1| : ℤ) : ℝ) := by push_cast; rfl
  unfold V209.half3
  rw [cX, cY]
  simp only [Int.cast_lt, Int.cast_inj]
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | (push_cast; ring)

lemma n73a_m2i_f1_eq (w : ℂ) (n : ℤ × ℤ) :
    n73a_m2i_f1 w n = (if |10 * n.1 + 3| < |6 * n.2 + 1| then n73a_m2i_T w n else 0) +
      1 / 2 * n73a_m2i_bdT w n := by
  rw [n73a_m2i_f1, n73a_m2i_half3, n73a_m2i_bdT, mul_assoc, ← n73a_m2i_T]
  split_ifs <;> ring

/-- `P₁ = (open cone) + ½·(boundary)`. -/
lemma n73a_m2i_P1_split {w : ℂ} (hw : 0 < w.im) :
    n60f_P1 w = n73a_m2i_open w + 1 / 2 * ∑' n, n73a_m2i_bdT w n := by
  have hs := n73a_m2i_summable_f1 hw
  have ho : Summable fun n : ℤ × ℤ ↦
      if |10 * n.1 + 3| < |6 * n.2 + 1| then n73a_m2i_T w n else 0 := by
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    rw [n73a_m2i_f1_eq, n73a_m2i_bdT]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  have hb : Summable (n73a_m2i_bdT w) := by
    refine Summable.of_norm_bounded (hs.mul_left 2) fun n ↦ ?_
    rw [n73a_m2i_f1_eq, n73a_m2i_bdT]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  rw [n73a_m2i_P1_eq, n73a_m2i_open, ← tsum_mul_left, ← ho.tsum_add (hb.mul_left _)]
  exact tsum_congr (n73a_m2i_f1_eq w)

/-! ### The boundary -/

lemma n73a_m2i_cexp (w : ℂ) (x : ℝ) {N : ℤ} (hN : 0 ≤ N) (hx : x = 2 * N) :
    cexp (2 * π * I * w * (x / 2)) = cexp (2 * π * I * w) ^ N.toNat := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have : ((N.toNat : ℕ) : ℂ) = ((N : ℤ) : ℂ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hN]
  rw [this, hx]; push_cast; ring

lemma n73a_m2i_summable_pow {Q : ℂ} (hQ : ‖Q‖ < 1) (e : ℤ → ℤ) (he : ∀ m, |m| ≤ e m) :
    Summable fun m : ℤ ↦ Q ^ (e m).toNat := by
  refine Summable.of_norm_bounded (n73a_m2i_summable_abs (norm_nonneg Q) hQ) fun m ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hQ.le (n73a_m2i_natAbs_le m (he m))

lemma n73a_m2i_abs_le1 (m : ℤ) : |m| ≤ 15 * m ^ 2 + 7 * m := by
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · have h1 : m ≤ -1 := by omega
    rw [abs_of_neg h]; nlinarith

lemma n73a_m2i_abs_le2 (m : ℤ) : |m| ≤ 15 * m ^ 2 + 13 * m + 2 := by
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · have h1 : m ≤ -1 := by omega
    rw [abs_of_neg h]; nlinarith

/-- The parametrisation of the boundary `|10n + 3| = |6ν + 1|`. -/
def n73a_m2i_g : ℤ ⊕ ℤ → ℤ × ℤ :=
  Sum.elim (fun m ↦ (3 * m + 1, 5 * m + 2)) (fun m ↦ (3 * m + 2, -5 * m - 4))

lemma n73a_m2i_g_inj : Function.Injective n73a_m2i_g := by
  rintro (a | a) (b | b) h <;> simp only [n73a_m2i_g, Sum.elim_inl, Sum.elim_inr,
    Prod.mk.injEq] at h <;> first | (congr 1; omega) | omega

lemma n73a_m2i_g_supp (w : ℂ) : Function.support (n73a_m2i_bdT w) ⊆ Set.range n73a_m2i_g := by
  intro n hn
  rw [Function.mem_support, n73a_m2i_bdT] at hn
  split_ifs at hn with h
  · rcases abs_eq_abs.1 h with h1 | h1
    · exact ⟨Sum.inl ((n.1 - 1) / 3), by
        simp only [n73a_m2i_g, Sum.elim_inl]; ext <;> simp <;> omega⟩
    · exact ⟨Sum.inr ((n.1 - 2) / 3), by
        simp only [n73a_m2i_g, Sum.elim_inr]; ext <;> simp <;> omega⟩
  · exact absurd rfl hn

lemma n73a_m2i_bd_inl (w : ℂ) (m : ℤ) :
    n73a_m2i_bdT w (3 * m + 1, 5 * m + 2) =
      -(cexp (2 * π * I * w) * cexp (2 * π * I * w) ^ (15 * m ^ 2 + 13 * m + 2).toNat) := by
  have h1 := n73a_m2i_abs_le2 m
  have h2 := abs_nonneg m
  have hc : |10 * (3 * m + 1, 5 * m + 2).1 + 3| = |6 * (3 * m + 1, 5 * m + 2).2 + 1| := by
    simp only; rw [show 10 * (3 * m + 1) + 3 = 6 * (5 * m + 2) + 1 by ring]
  have ht : (15 * m ^ 2 + 13 * m + 2 + 1).toNat = (15 * m ^ 2 + 13 * m + 2).toNat + 1 := by
    omega
  rw [n73a_m2i_bdT, ite_eq_left hc, n73a_m2i_T]
  simp only
  rw [Odd.neg_one_zpow ⟨4 * m + 1, by ring⟩, ← pow_succ',
    n73a_m2i_cexp w _ (N := 15 * m ^ 2 + 13 * m + 2 + 1) (by linarith) (by push_cast; ring), ht]
  ring

lemma n73a_m2i_bd_inr (w : ℂ) (m : ℤ) :
    n73a_m2i_bdT w (3 * m + 2, -5 * m - 4) =
      cexp (2 * π * I * w) * cexp (2 * π * I * w) ^ (15 * (-m - 1) ^ 2 + 7 * (-m - 1)).toNat := by
  have h1 := n73a_m2i_abs_le1 (-m - 1)
  have h2 := abs_nonneg (-m - 1)
  have hc : |10 * (3 * m + 2, -5 * m - 4).1 + 3| = |6 * (3 * m + 2, -5 * m - 4).2 + 1| := by
    simp only; rw [show 10 * (3 * m + 2) + 3 = -(6 * (-5 * m - 4) + 1) by ring, abs_neg]
  have ht : (15 * (-m - 1) ^ 2 + 7 * (-m - 1) + 1).toNat =
      (15 * (-m - 1) ^ 2 + 7 * (-m - 1)).toNat + 1 := by omega
  rw [n73a_m2i_bdT, ite_eq_left hc, n73a_m2i_T]
  simp only
  rw [Even.neg_one_zpow ⟨-m - 1, by ring⟩, one_mul, ← pow_succ',
    n73a_m2i_cexp w _ (N := 15 * (-m - 1) ^ 2 + 7 * (-m - 1) + 1) (by linarith)
      (by push_cast; ring), ht]

/-- **The boundary of the cone is the theta series**: `Σ_{|10n+3| = |6ν+1|} (−1)^{n+ν}Q^{…} =
Q·Σ_m (Q^{15m²+7m} − Q^{15m²+13m+2})`. -/
lemma n73a_m2i_bd_sum {w : ℂ} (hw : 0 < w.im) :
    HasSum (n73a_m2i_bdT w) (n73a_m2i_Bd (cexp (2 * π * I * w))) := by
  set Q := cexp (2 * π * I * w) with hQdef
  have hQ : ‖Q‖ < 1 := by
    rw [hQdef, Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, zero_sub, Left.neg_neg_iff]
    positivity
  have s1 := n73a_m2i_summable_pow hQ _ n73a_m2i_abs_le1
  have s2 := n73a_m2i_summable_pow hQ _ n73a_m2i_abs_le2
  rw [← n73a_m2i_g_inj.hasSum_iff fun x hx ↦
    Function.notMem_support.1 fun h ↦ hx (n73a_m2i_g_supp w h)]
  have hl : HasSum (n73a_m2i_bdT w ∘ n73a_m2i_g ∘ Sum.inl)
      (-(Q * ∑' m : ℤ, Q ^ (15 * m ^ 2 + 13 * m + 2).toNat)) := by
    refine ((s2.hasSum.mul_left Q).neg).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, n73a_m2i_g, Sum.elim_inl]
    rw [n73a_m2i_bd_inl]
  have hr : HasSum (n73a_m2i_bdT w ∘ n73a_m2i_g ∘ Sum.inr)
      (Q * ∑' m : ℤ, Q ^ (15 * m ^ 2 + 7 * m).toNat) := by
    let e : ℤ ≃ ℤ := ⟨fun m ↦ -m - 1, fun n ↦ -n - 1, fun m ↦ by simp, fun m ↦ by simp⟩
    have := (e.hasSum_iff.2 s1.hasSum).mul_left Q
    refine this.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, n73a_m2i_g, Sum.elim_inr]
    rw [n73a_m2i_bd_inr]
    rfl
  have h := HasSum.sum (f := n73a_m2i_bdT w ∘ n73a_m2i_g) hl hr
  have e : n73a_m2i_Bd Q = -(Q * ∑' m : ℤ, Q ^ (15 * m ^ 2 + 13 * m + 2).toNat) +
      Q * ∑' m : ℤ, Q ^ (15 * m ^ 2 + 7 * m).toNat := by
    rw [n73a_m2i_Bd, s1.tsum_sub s2]; ring
  rw [e]
  exact h

/-! ### Observation M2 -/

lemma n73a_m2i_t4 (w : ℂ) : cexp (2 * π * I * w / 4) ^ 4 = cexp (2 * π * I * w) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **Observation M2 (i)** of v85: `½[Hi(−1)·Tt(1) + Hi(1)·Tt(−1)]` is the sum over the open cone,
`Σ_{|10n+3| < |6ν+1|} (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}`.

Scope: `Hi`, `Tt` are the formal series of Theorem 86 (`ve_HiE`, `ve_TtE` in `ℂ⸨X⸩`, `X = Q^{1/4}`)
and `½[Hi(−1)Tt(1) + Hi(1)Tt(−1)]` is `n73a_m2i_L`. The statement is analytic: for `Im w > 0`,
this Laurent series in `X` converges absolutely at `X = t = e(w/4)` (`t⁴ = Q = e(w)`), and its
value is the open cone sum `n73a_m2i_open w` (`LEvZ`). The proof is the one of the text:
`Ĝ(−1) = −P₁` (Theorem 103 of v96, `n73f_theorem103_an`; Theorem 94 (b) of v92 and Theorem 86
of v85 with the rule, `n73f_Ghat_eq`), the odd terms of `Hi(−1) − Hi(1)` give
`(Q)∞Σ Q^{k²}/(Q)_{2k−1}`, which is the boundary series by (ii) (`n73a_obsM2_ii` at `Q`), and the
weight `½` of `P₁` on the boundary `|10n+3| = |6ν+1|`. The identity of formal series (the
coefficients) is not derived from it.
[formalises: v85 Observation M2 (i)] -/
theorem n73a_obsM2_i {w : ℂ} (hw : 0 < w.im) :
    LEvZ (n73a_m2i_L : ℂ⸨X⸩) (cexp (2 * π * I * w / 4)) (n73a_m2i_open w) := by
  set t := cexp (2 * π * I * w / 4)
  have ht : t ≠ 0 := Complex.exp_ne_zero _
  have ht4 := n73a_m2i_t4 w
  have hQ : ‖cexp (2 * π * I * w)‖ < 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, zero_sub, Left.neg_neg_iff]
    positivity
  have h := n73a_m2i_lev_L ht (by rw [ht4]; exact hQ)
  rw [ht4, mul_div_assoc, ← mul_div_assoc,
    n73a_m2i_ii_an (Complex.exp_ne_zero _) hQ, (n73f_theorem103_an hw).1, neg_neg] at h
  refine h.congr ?_
  rw [n73a_m2i_P1_split hw, (n73a_m2i_bd_sum hw).tsum_eq]
  ring

/-- **Observation M2** of v85: (i) `½[Hi(−1)Tt(1) + Hi(1)Tt(−1)]` is the open cone sum, and
(ii) `(Q)∞·Σ_{k≥1} Q^{k²}/(Q)_{2k−1} = Q(Q²;Q²)∞/(Q⁸,Q¹²;Q²⁰)∞ = Q·Σ_m (Q^{15m²+7m} −
Q^{15m²+13m+2})`, with Rogers' identity `Σ q^{n²+2n}/(q)_{2n+1} = 1/((q;q²)∞(q⁸,q¹²;q²⁰)∞)`.

Scope: (i) as in `n73a_obsM2_i` (analytic, the value of the formal Laurent series at
`t = e(w/4)`, `Im w > 0`); (ii) as in `n73a_obsM2_ii` (identities in `ℂ⸨X⸩`, `X = Q`).
[formalises: v85 Observation M2] -/
theorem n73a_obsM2 :
    (∀ w : ℂ, 0 < w.im →
      LEvZ (n73a_m2i_L : ℂ⸨X⸩) (cexp (2 * π * I * w / 4)) (n73a_m2i_open w)) ∧
    (((pp : ℂ⸨X⸩); pp)_∞ * ∑' k : ℕ, (pp : ℂ⸨X⸩) ^ ((k + 1) ^ 2) / ((pp : ℂ⸨X⸩); pp)_(2 * k + 1) =
      pp * (((pp : ℂ⸨X⸩) ^ 2; (pp : ℂ⸨X⸩) ^ 2)_∞ /
        (((pp : ℂ⸨X⸩) ^ 8; (pp : ℂ⸨X⸩) ^ 20)_∞ * ((pp : ℂ⸨X⸩) ^ 12; (pp : ℂ⸨X⸩) ^ 20)_∞)) ∧
    pp * (((pp : ℂ⸨X⸩) ^ 2; (pp : ℂ⸨X⸩) ^ 2)_∞ /
        (((pp : ℂ⸨X⸩) ^ 8; (pp : ℂ⸨X⸩) ^ 20)_∞ * ((pp : ℂ⸨X⸩) ^ 12; (pp : ℂ⸨X⸩) ^ 20)_∞)) =
      pp * ∑' m : ℤ, ((pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
        (pp : ℂ⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2)) ∧
    ∑' n : ℕ, (pp : ℂ⸨X⸩) ^ (n ^ 2 + 2 * n) / ((pp : ℂ⸨X⸩); pp)_(2 * n + 1) =
      1 / (((pp : ℂ⸨X⸩); (pp : ℂ⸨X⸩) ^ 2)_∞ * ((pp : ℂ⸨X⸩) ^ 8; (pp : ℂ⸨X⸩) ^ 20)_∞ *
        ((pp : ℂ⸨X⸩) ^ 12; (pp : ℂ⸨X⸩) ^ 20)_∞)) :=
  ⟨fun _ hw ↦ n73a_obsM2_i hw, n73a_obsM2_ii⟩

end MockTheta.N73
