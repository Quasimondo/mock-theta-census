module

public import MockTheta.IrrCriterion
public import MockTheta.IrrReal
public import MockTheta.IrrTotient
public import MockTheta.IrrCyclo
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v239, Theorem 253 (Hexagon paper, Theorem 1 for `b ≥ 2`): `μ((1/b; 1/b)_∞) ≤ 41π²/(21π² − 30)`

Assembly of the proof of v239: `x = 1/b`, `ξ = G(x) = Σ (x; x)_n xⁿ`, so that
`(x; x)_∞ = 1 − x ξ`; `k = ⌊3M/2⌋`; `g_{M,k} = ∏_{d ≤ M} Φ_d^{⌊k/d⌋}` divides `A_{M,k}` and
`B_{M,k}`, and `q_M = b^{D−deg g} B_{M,k}(1/b)/g(1/b)`, `p_M = b^{D−deg g} A_{M,k}(1/b)/g(1/b)` are
integers. With `𝓛_M = q_M ξ − p_M = b^{D − deg g} W_k R_M(z_k)/g(1/b)`:
`|q_M| ≤ 16(M+1) b^{D − deg g} e^{c_M}`, `b^{D − deg g − E}e^{−c_M}/16 ≤ |𝓛_M| ≤
2 b^{D − deg g − E} e^{c_M}` with `c_M = 2k(1 + log M) = o(M²)`; `D/M² → 29/8`,
`E − D = (k+1)(M+1)`,
`deg g = k(k+1)/2 − Σ_{M < d ≤ k} φ(d)`, so `deg g/M² → 9/8 − 15/(4π²)`; Lemma P321 (c) with
`a_M = M² log b`, `α = 29/8 − C`, `β = 3/2 + C`, `C = 9/8 − 15/(4π²)`.

Here the divisor is `∏_{d ≤ M} Φ_d^{⌊k/d⌋}` rather than v239's `∏_{d ≤ 2M+1} Φ_d^{N_d}`; the two
differ by `Φ_{M+1}` (when `M + 1 ≤ k`), which does not change the exponent. The value at
`q = 1/b` of `g` is bounded through `|log |Φ_d(1/b)|| ≤ 2` (the form of Lemma P321 (b) at `1/b`).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- `E_1(M,k)` of v239 (3.2). -/
def Ee (M k : ℕ) : ℕ := M * (M + 1) + (k + 1) * (2 * M + 1) + (k + 1).choose 2 + k

/-- `k = ⌊3M/2⌋`. -/
def kM (M : ℕ) : ℕ := 3 * M / 2

/-- `D − deg g_{M,k}`. -/
noncomputable def Dp (M : ℕ) : ℕ := Dd M (kM M) - (gM M (kM M)).natDegree

/-- `c_M = 2k(1 + log M)`. -/
noncomputable def cM (M : ℕ) : ℝ := 2 * (kM M : ℝ) * (1 + log M)

lemma Ee_eq (M k : ℕ) : Ee M k = Dd M k + (k + 1) * (M + 1) := by
  unfold Ee Dd; ring

lemma kM_bounds (M : ℕ) : 2 * kM M ≤ 3 * M ∧ 3 * M ≤ 2 * kM M + 1 := by
  unfold kM; omega

/-- `2 deg g_{M,k} + 2 Σ_{M < d ≤ k} φ(d) = k(k+1)` for `M ≤ k ≤ 3M/2`. -/
lemma natDegree_gM_eq {M k : ℕ} (hMk : M ≤ k) (h2k : 2 * k ≤ 3 * M) :
    2 * (gM M k).natDegree + 2 * ∑ d ∈ Ico (M + 1) (k + 1), d.totient = k * (k + 1) := by
  rw [natDegree_gM, ← sum_div_totient k, ← Ico_add_one_right_eq_Icc,
    ← Ico_add_one_right_eq_Icc, ← sum_Ico_consecutive _ (by omega : 1 ≤ M + 1)
      (by omega : M + 1 ≤ k + 1), mul_add]
  congr 2
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨h1, h2⟩ := mem_Ico.1 hd
  rw [Nat.div_eq_of_lt_le (show 1 * d ≤ k by omega) (show k < (1 + 1) * d by omega), one_mul]

lemma natDegree_gM_le {M k : ℕ} (hMk : M ≤ k) (h2k : 2 * k ≤ 3 * M) :
    (gM M k).natDegree ≤ Dd M k := by
  have h := natDegree_gM_eq hMk h2k
  have e : 2 * (k + 1).choose 2 = k * (k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  calc (gM M k).natDegree ≤ (k + 1).choose 2 := by
        generalize k * (k + 1) = P at h e; omega
    _ ≤ Dd M k := by
      unfold Dd
      exact Nat.le_add_right_of_le (Nat.le_add_left _ _)

section perM

variable {b : ℕ} (hb : 2 ≤ b)
include hb

lemma xb_pos : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < b by omega))

lemma xb_le : (b : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hb)

lemma pow_b_eq (n : ℕ) : (b : ℝ) ^ n = exp (n * log b) := by
  rw [← Real.exp_log (show (0 : ℝ) < b by exact_mod_cast (show 0 < b by omega)), ← Real.exp_nat_mul,
    Real.exp_log (show (0 : ℝ) < b by exact_mod_cast (show 0 < b by omega))]

lemma pow_x_eq (n : ℕ) : (b : ℝ)⁻¹ ^ n = exp (-(n * log b)) := by
  rw [inv_pow, pow_b_eq hb, Real.exp_neg]

/-- The per-`M` construction and bounds. -/
theorem perM {M : ℕ} (hM : 1 ≤ M) : ∃ q p : ℤ,
    (q : ℝ) * Gs (b : ℝ)⁻¹ (b : ℝ)⁻¹ - p ≠ 0 ∧
    |(q : ℝ)| ≤ 16 * (M + 1) * exp (Dp M * log b + cM M) ∧
    |(q : ℝ) * Gs (b : ℝ)⁻¹ (b : ℝ)⁻¹ - p| ≤
      2 * exp (((Dp M : ℝ) - Ee M (kM M)) * log b + cM M) ∧
    exp (((Dp M : ℝ) - Ee M (kM M)) * log b - cM M) / 16 ≤
      |(q : ℝ) * Gs (b : ℝ)⁻¹ (b : ℝ)⁻¹ - p| := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hx0 : 0 < x := xb_pos hb
  have hx : x ≤ 1 / 2 := xb_le hb
  set k := kM M with hkdef
  obtain ⟨h2k, h3k⟩ := kM_bounds M
  have hMk : M ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨⟨cA, hcA⟩, ⟨cB, hcB⟩⟩ := gM_dvd h2k
  set G := (gM M k).natDegree
  have hdeg : ∀ c P : ℤ[X], P = gM M k * c → P.natDegree ≤ Dd M k → c.natDegree ≤ Dp M := by
    intro c P hP hPD
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [hP, (gM_monic M k).natDegree_mul' hc] at hPD
      unfold Dp; rw [← hkdef]; omega
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  set ev : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
  have hevX : ev X = x := by simp [ev]
  obtain ⟨hgv0, hgvlog⟩ := abs_log_gM_le hx0 hx M k
  set gv := (gM M k).eval₂ (Int.castRingHom ℝ) x
  have hgv : ev (gM M k) = gv := rfl
  have hB : ev cB = Bp x M k / gv := by
    have := congrArg ev hcB
    rw [map_Bp, hevX, map_mul, hgv] at this
    rw [this]; field_simp
  have hA : ev cA = Ap x M k / gv := by
    have := congrArg ev hcA
    rw [map_Ap, hevX, map_mul, hgv] at this
    rw [this]; field_simp
  refine ⟨revInt cB (Dp M) b, revInt cA (Dp M) b, ?_⟩
  have hq : (revInt cB (Dp M) b : ℝ) = (b : ℝ) ^ Dp M * (Bp x M k / gv) := by
    rw [revInt_cast (hdeg cB _ hcB (natDegree_Bp_le M k)) hb0, Int.cast_natCast]
    rw [← hB]; rfl
  have hp : (revInt cA (Dp M) b : ℝ) = (b : ℝ) ^ Dp M * (Ap x M k / gv) := by
    rw [revInt_cast (hdeg cA _ hcA (natDegree_Ap_le M k)) hb0, Int.cast_natCast]
    rw [← hA]; rfl
  -- the remainder
  set z := x ^ (k + 1)
  have hz0 : 0 < z := pow_pos hx0 _
  have hz : z ≤ 1 / 4 := by
    calc z ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le (by linarith) (by omega)
      _ ≤ (1 / 2) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  set R := QM x M z * Gs x z - PM x M z
  obtain ⟨hR1, hR2⟩ := R_bounds hx0 hx M hz0 hz
  obtain ⟨hT1, hT2⟩ := Tr_zero_bounds hx0 hx M (z := z) hz0
  have hWx : Wk x k * (x ^ (M * (M + 1)) * z ^ (2 * M + 1)) = x ^ Ee M k := by
    rw [Wk_eq, ← pow_mul, ← pow_add, ← pow_add, Ee]; congr 1; ring
  have hW0 : 0 < Wk x k := by rw [Wk_eq]; positivity
  have hWR1 : x ^ Ee M k / 16 ≤ Wk x k * R := by
    rw [← hWx]; nlinarith
  have hWR2 : Wk x k * R ≤ 2 * x ^ Ee M k := by
    rw [← hWx]; nlinarith
  have hL : (revInt cB (Dp M) b : ℝ) * Gs x x - revInt cA (Dp M) b =
      (b : ℝ) ^ Dp M * (Wk x k * R) / gv := by
    rw [hq, hp, ← Bp_xi_sub_Ap hx0 hx M k]; field_simp
  -- `|g(1/b)|` between `e^{−c}` and `e^{c}`
  have hgabs : 0 < |gv| := abs_pos.2 hgv0
  have hc : cM M = 2 * k * (1 + log M) := rfl
  have hgu : |gv| ≤ exp (cM M) := by
    rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; exact (le_abs_self _).trans hgvlog
  have hgl : exp (-cM M) ≤ |gv| := by
    rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; linarith [neg_abs_le (log |gv|)]
  have hgi : 1 / |gv| ≤ exp (cM M) := by
    have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
    rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
  have hbD := pow_b_eq hb (Dp M)
  have hxE := pow_x_eq hb (Ee M k)
  have hEpos : 0 < (b : ℝ) ^ Dp M := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL]
    have : 0 < Wk x k * R := lt_of_lt_of_le (by positivity) hWR1
    positivity
  · rw [hq, abs_mul, abs_div, abs_of_pos hEpos]
    have h1 := abs_Bp_le hx0 hx M k
    calc (b : ℝ) ^ Dp M * (|Bp x M k| / |gv|) = (b : ℝ) ^ Dp M * |Bp x M k| * (1 / |gv|) := by
          ring
      _ ≤ (b : ℝ) ^ Dp M * (16 * (M + 1)) * exp (cM M) := by gcongr
      _ = 16 * (M + 1) * exp (Dp M * log b + cM M) := by rw [hbD, Real.exp_add]; ring
  · rw [hL, abs_div, abs_mul, abs_of_pos hEpos, abs_of_pos (lt_of_lt_of_le (by positivity) hWR1)]
    calc (b : ℝ) ^ Dp M * (Wk x k * R) / |gv| = (b : ℝ) ^ Dp M * (Wk x k * R) * (1 / |gv|) := by
          ring
      _ ≤ (b : ℝ) ^ Dp M * (2 * x ^ Ee M k) * exp (cM M) := by gcongr
      _ = 2 * exp (((Dp M : ℝ) - Ee M k) * log b + cM M) := by
          rw [hbD, hxE]
          have : ((Dp M : ℝ) - Ee M k) * log b + cM M =
              Dp M * log b + -(Ee M k * log b) + cM M := by ring
          rw [this, Real.exp_add, Real.exp_add]; ring
  · rw [hL, abs_div, abs_mul, abs_of_pos hEpos, abs_of_pos (lt_of_lt_of_le (by positivity) hWR1),
      le_div_iff₀ hgabs]
    calc exp (((Dp M : ℝ) - Ee M k) * log b - cM M) / 16 * |gv|
        ≤ exp (((Dp M : ℝ) - Ee M k) * log b - cM M) / 16 * exp (cM M) := by gcongr
      _ = (b : ℝ) ^ Dp M * (x ^ Ee M k / 16) := by
          rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
          rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
      _ ≤ (b : ℝ) ^ Dp M * (Wk x k * R) := by gcongr

end perM

/-! ### Asymptotics -/

/-- `Φ(n) = Σ_{d ≤ n} φ(d)`. -/
noncomputable def Phi (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, (d.totient : ℝ)

lemma tendsto_kM_div : Tendsto (fun M : ℕ ↦ (kM M : ℝ) / M) atTop (𝓝 (3 / 2)) := by
  have hl : Tendsto (fun M : ℕ ↦ 3 / 2 - 1 / 2 * (1 / (M : ℝ))) atTop (𝓝 (3 / 2)) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)).const_sub
      (3 / 2 : ℝ)
    rwa [mul_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (3 * M : ℝ) ≤ 2 * kM M + 1 := by exact_mod_cast (kM_bounds M).2
    rw [le_div_iff₀ hM']
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (2 * kM M : ℝ) ≤ 3 * M := by exact_mod_cast (kM_bounds M).1
    rw [div_le_iff₀ hM']
    linarith

lemma tendsto_kM_atTop : Tendsto kM atTop atTop :=
  tendsto_atTop_mono (fun M ↦ by simp only [id, kM]; omega) tendsto_id

lemma tendsto_inv_M : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

lemma choose_two_succ_real (k : ℕ) : ((k + 1).choose 2 : ℝ) = k * (k + 1) / 2 := by
  have e : 2 * (k + 1).choose 2 = k * (k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have : (2 * (k + 1).choose 2 : ℝ) = k * (k + 1) := by exact_mod_cast e
  linarith

lemma gM_real (M : ℕ) : ((gM M (kM M)).natDegree : ℝ) =
    (kM M : ℝ) * (kM M + 1) / 2 - (Phi (kM M) - Phi M) := by
  obtain ⟨h2k, -⟩ := kM_bounds M
  have hMk : M ≤ kM M := by unfold kM; omega
  have h := natDegree_gM_eq hMk h2k
  have hsplit : Phi (kM M) = Phi M + ∑ d ∈ Ico (M + 1) (kM M + 1), (d.totient : ℝ) := by
    rw [Phi, Phi, ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
      ← sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ kM M + 1)]
  have hr : (2 * (gM M (kM M)).natDegree + 2 * ∑ d ∈ Ico (M + 1) (kM M + 1), d.totient : ℝ) =
      kM M * (kM M + 1) := by exact_mod_cast h
  push_cast at hr
  linarith

lemma tendsto_G : Tendsto (fun M : ℕ ↦ ((gM M (kM M)).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
    (𝓝 (9 / 8 - 15 / (4 * π ^ 2))) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hPk : Tendsto (fun M ↦ Phi (kM M) / (kM M : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) :=
    tendsto_sum_totient.comp tendsto_kM_atTop
  have hPM : Tendsto (fun M ↦ Phi M / (M : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) := tendsto_sum_totient
  have hlim := ((((hr.mul hr).add (hr.mul hs)).div_const 2).sub ((hPk.mul (hr.mul hr)))).add hPM
  have e : (3 / 2 * (3 / 2) + 3 / 2 * 0) / 2 - 3 / π ^ 2 * (3 / 2 * (3 / 2)) + 3 / π ^ 2 =
      9 / 8 - 15 / (4 * π ^ 2) := by
    have : π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk' : (kM M : ℝ) ≠ 0 := by
    have : 0 < kM M := by unfold kM; omega
    exact_mod_cast this.ne'
  rw [gM_real]
  field_simp
  ring

lemma tendsto_D : Tendsto (fun M : ℕ ↦ (Dd M (kM M) : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (29 / 8)) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hlim := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hs.const_mul 2)).add hr).add
    (((hr.mul hr).add (hr.mul hs)).div_const 2)).add (hr.mul hs)
  have e : 1 + 2 * 0 + 3 / 2 + (3 / 2 * (3 / 2) + 3 / 2 * 0) / 2 + 3 / 2 * 0 = (29 / 8 : ℝ) := by
    norm_num
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Dd]; push_cast; rw [choose_two_succ_real]
  field_simp
  ring

lemma tendsto_EmD : Tendsto (fun M : ℕ ↦ ((Ee M (kM M) : ℝ) - Dd M (kM M)) / (M : ℝ) ^ 2) atTop
    (𝓝 (3 / 2)) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hlim := ((hr.add (hr.mul hs)).add hs).add (hs.mul hs)
  have e : 3 / 2 + 3 / 2 * 0 + 0 + 0 * 0 = (3 / 2 : ℝ) := by norm_num
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Ee_eq]; push_cast
  field_simp
  ring

lemma Dp_real (M : ℕ) : (Dp M : ℝ) = Dd M (kM M) - (gM M (kM M)).natDegree := by
  obtain ⟨h2k, -⟩ := kM_bounds M
  have hMk : M ≤ kM M := by unfold kM; omega
  rw [Dp, Nat.cast_sub (natDegree_gM_le hMk h2k)]

/-- `C = 9/8 − 15/(4π²)`, the constant of `deg g_M / M²`. -/
noncomputable def Ceul : ℝ := 9 / 8 - 15 / (4 * π ^ 2)

lemma tendsto_Dp : Tendsto (fun M : ℕ ↦ (Dp M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (29 / 8 - Ceul)) := by
  refine (tendsto_D.sub tendsto_G).congr fun M ↦ ?_
  rw [Dp_real]; ring

lemma tendsto_DpE : Tendsto (fun M : ℕ ↦ ((Dp M : ℝ) - Ee M (kM M)) / (M : ℝ) ^ 2) atTop
    (𝓝 (-(3 / 2 + Ceul))) := by
  refine (tendsto_EmD.add tendsto_G).neg.congr fun M ↦ ?_
  rw [Dp_real]; ring

/-- The error term `(c_M + log (16(M+1)) + log b + log 16)/M² → 0`. -/
noncomputable def errM (b M : ℕ) : ℝ :=
  (cM M + log (16 * (M + 1)) + log b + log 16) / (M : ℝ) ^ 2

lemma tendsto_errM (b : ℕ) : Tendsto (fun M ↦ errM b M) atTop (𝓝 0) := by
  have hr := tendsto_kM_div
  have hs := tendsto_inv_M
  have hlog : Tendsto (fun M : ℕ ↦ log M / M) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun M : ℕ ↦ cM M / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (hr.mul (hs.add hlog)).const_mul 2
    rw [add_zero, mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [cM]; field_simp
  have h2 : Tendsto (fun M : ℕ ↦ log (16 * (M + 1)) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have hu := ((hs.add (hs.mul hs)).const_mul 16)
    rw [mul_zero, add_zero, mul_zero] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards with M
      exact div_nonneg (log_nonneg (by have : (0 : ℝ) ≤ M := M.cast_nonneg; linarith))
        (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with M hM
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hl : log (16 * (M + 1)) ≤ 16 * (M + 1) := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 16 * (M + 1) by positivity)
        linarith
      calc log (16 * ((M : ℝ) + 1)) / (M : ℝ) ^ 2 ≤ 16 * ((M : ℝ) + 1) / (M : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hl (by positivity)
        _ = 16 * (1 / (M : ℝ) + 1 / (M : ℝ) * (1 / (M : ℝ))) := by field_simp
  have h3 : Tendsto (fun M : ℕ ↦ (log b + log 16) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (hs.mul hs).const_mul (log b + log 16)
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have := (h1.add h2).add h3
  rw [add_zero, add_zero] at this
  refine this.congr fun M ↦ ?_
  rw [errM]; ring

lemma errM_nonneg (b M : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) : 0 ≤ errM b M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have : 0 ≤ cM M := by
    rw [cM]; have := log_nonneg hM'; positivity
  have : 0 ≤ log (16 * ((M : ℝ) + 1)) := log_nonneg (by linarith)
  have : 0 ≤ log (b : ℝ) := log_nonneg hb'
  have : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
  rw [errM]; positivity

/-- **Theorem 253** of v239 (Theorem 1 of the Hexagon paper, for `b ≥ 2`): Euler's product
`(1/b; 1/b)_∞ = ∏_{n ≥ 1} (1 − b^{−n})` is irrational and its irrationality exponent is at most
`41π²/(21π² − 30) = 2.2828…`.

[formalises: v239 Theorem 253]

Scope: `b ≥ 2` (the paper also has `b ≤ −2`, from v243). The value is given as the limit of the
partial products; `IrrExpLe ξ m` is `μ(ξ) ≤ m` in the form `|ξ − p/q| ≥ q^{−(m+ε)}` for all large
`q`. -/
theorem theorem253 (b : ℕ) (hb : 2 ≤ b) : ∃ ξE : ℝ,
    Tendsto (fun N ↦ ∏ n ∈ range N, (1 - ((b : ℝ)⁻¹) ^ (n + 1))) atTop (𝓝 ξE) ∧
    Irrational ξE ∧ IrrExpLe ξE (41 * π ^ 2 / (21 * π ^ 2 - 30)) := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hx0 : 0 < x := xb_pos hb
  have hx : x ≤ 1 / 2 := xb_le hb
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbx : (b : ℝ) * x = 1 := mul_inv_cancel₀ hbpos.ne'
  have hlogb : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  set ξ := Gs x x
  refine ⟨1 - x * ξ, ?_, ?_⟩
  · refine (tendsto_qc hx0 hx).congr fun N ↦ ?_
    simp only [qc, poch, add_comm 1]
  -- the sequences
  classical
  set qS : ℕ → ℤ := fun M ↦ if h : 1 ≤ M then (perM hb h).choose else 0
  set pS : ℕ → ℤ := fun M ↦ if h : 1 ≤ M then (perM hb h).choose_spec.choose else 0
  have hspec : ∀ M (h : 1 ≤ M), (qS M : ℝ) * ξ - pS M ≠ 0 ∧
      |(qS M : ℝ)| ≤ 16 * (M + 1) * exp (Dp M * log b + cM M) ∧
      |(qS M : ℝ) * ξ - pS M| ≤ 2 * exp (((Dp M : ℝ) - Ee M (kM M)) * log b + cM M) ∧
      exp (((Dp M : ℝ) - Ee M (kM M)) * log b - cM M) / 16 ≤ |(qS M : ℝ) * ξ - pS M| := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perM hb h).choose_spec.choose_spec
  set Q' : ℕ → ℤ := fun M ↦ -(b * qS M)
  set P' : ℕ → ℤ := fun M ↦ pS M - b * qS M
  have hLeq : ∀ M, (Q' M : ℝ) * (1 - x * ξ) - P' M = (qS M : ℝ) * ξ - pS M := by
    intro M; simp only [Q', P']; push_cast
    linear_combination ((qS M : ℝ) * ξ) * hbx
  set α : ℝ := 29 / 8 - Ceul
  set β : ℝ := 3 / 2 + Ceul
  have hπ : 9 < π ^ 2 := by nlinarith [pi_gt_three]
  have hπ0 : 0 < π ^ 2 := by positivity
  have hC : 15 / (4 * π ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hα : 0 ≤ α := by
    simp only [α, Ceul]; have : 0 < 15 / (4 * π ^ 2) := by positivity
    linarith
  have hβ : 0 < β := by simp only [β, Ceul]; linarith
  have hμ : 1 + α / β = 41 * π ^ 2 / (21 * π ^ 2 - 30) := by
    have h1 : 21 * π ^ 2 - 30 ≠ 0 := by nlinarith
    have hβ' : β = (21 * π ^ 2 - 30) / (8 * π ^ 2) := by
      simp only [β, Ceul]; field_simp; ring
    have hαβ : α + β = 41 / 8 := by simp only [α, β]; ring
    rw [show 1 + α / β = (α + β) / β by field_simp [hβ.ne']; ring, hαβ, hβ']
    field_simp
  rw [← hμ]
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log b
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hlogb
  have hapos : ∀ M, 1 ≤ M → 0 < a M := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simp only [a]; positivity
  -- the key identity `M² log b · (u/M² + e/log b) = u log b + e M²`
  have hmul : ∀ M, 1 ≤ M → ∀ u e : ℝ,
      a M * (u / (M : ℝ) ^ 2 + e / log b) = u * log b + e * (M : ℝ) ^ 2 := by
    intro M hM u e
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [a]; field_simp
  have herr := tendsto_errM b
  refine criterion (P := P') (Q := Q') ha hα hβ ?_ ?_ ?_ ?_ ?_
  · -- `a_{M+1} ≤ (1 + ε) a_M`
    intro ε hε
    have h1 : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add tendsto_inv_M).pow 2
    rw [add_zero, one_pow] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [a]; push_cast
    have e : ((M : ℝ) + 1) ^ 2 = (1 + 1 / (M : ℝ)) ^ 2 * (M : ℝ) ^ 2 := by field_simp
    rw [e]
    have : 0 < (M : ℝ) ^ 2 * log b := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [hLeq]; exact (hspec M hM).1
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (Dp M : ℝ) / (M : ℝ) ^ 2 + errM b M / log b) atTop
        (𝓝 (α + 0 / log b)) := tendsto_Dp.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, hq, -, -⟩ := hspec M hM
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hkey := hmul M hM (Dp M) (errM b M)
    have hle : (Dp M : ℝ) * log b + errM b M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    have hlog16 : log (16 * ((M : ℝ) + 1)) = log 16 + log ((M : ℝ) + 1) := by
      rw [log_mul (by norm_num) (by positivity)]
    calc |(Q' M : ℝ)| = b * |(qS M : ℝ)| := by
          simp only [Q']; push_cast; rw [abs_neg, abs_mul, abs_of_pos hbpos]
      _ ≤ b * (16 * (M + 1) * exp (Dp M * log b + cM M)) := by gcongr
      _ = exp (log b + log (16 * (M + 1)) + (Dp M * log b + cM M)) := by
          rw [show log (b : ℝ) + log (16 * ((M : ℝ) + 1)) + (Dp M * log b + cM M) =
              (Dp M * log b + cM M) + log (b * (16 * ((M : ℝ) + 1))) by
                rw [log_mul hbpos.ne' (by positivity)]; ring,
            Real.exp_add (Dp M * log b + cM M), Real.exp_log (by positivity)]
          ring
      _ ≤ exp ((Dp M : ℝ) * log b + errM b M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp, errM]
          have : (M : ℝ) ^ 2 ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ this]
          have : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
          linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - Ee M (kM M)) / (M : ℝ) ^ 2 + errM b M / log b)
        atTop (𝓝 (-β + 0 / log b)) := tendsto_DpE.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - Ee M (kM M)) (errM b M)
    have hle : ((Dp M : ℝ) - Ee M (kM M)) * log b + errM b M * (M : ℝ) ^ 2 ≤
        -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    rw [hLeq]
    calc |(qS M : ℝ) * ξ - pS M| ≤ 2 * exp (((Dp M : ℝ) - Ee M (kM M)) * log b + cM M) := hLu
      _ = exp (log 2 + (((Dp M : ℝ) - Ee M (kM M)) * log b + cM M)) := by
          rw [Real.exp_add (log 2), Real.exp_log (by norm_num)]
      _ ≤ exp (((Dp M : ℝ) - Ee M (kM M)) * log b + errM b M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp, errM]
          have : (M : ℝ) ^ 2 ≠ 0 := by
            have : (1 : ℝ) ≤ M := by exact_mod_cast hM
            positivity
          rw [div_mul_cancel₀ _ this]
          have : log (2 : ℝ) ≤ log 16 := log_le_log (by norm_num) (by norm_num)
          have : 0 ≤ log (16 * ((M : ℝ) + 1)) := log_nonneg (by
            have : (0 : ℝ) ≤ M := M.cast_nonneg
            linarith)
          have : 0 ≤ log (b : ℝ) := hlogb.le
          linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - Ee M (kM M)) / (M : ℝ) ^ 2 + -errM b M / log b)
        atTop (𝓝 (-β + -0 / log b)) := tendsto_DpE.add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - Ee M (kM M)) (-errM b M)
    have hle : -((β + ε) * a M) ≤
        ((Dp M : ℝ) - Ee M (kM M)) * log b + -errM b M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    rw [hLeq]
    refine le_trans ?_ hLl
    calc exp (-((β + ε) * a M))
        ≤ exp (((Dp M : ℝ) - Ee M (kM M)) * log b + -errM b M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log 16 + (((Dp M : ℝ) - Ee M (kM M)) * log b - cM M)) := by
          rw [Real.exp_le_exp, errM]
          have : (M : ℝ) ^ 2 ≠ 0 := by
            have : (1 : ℝ) ≤ M := by exact_mod_cast hM
            positivity
          rw [neg_mul, div_mul_cancel₀ _ this]
          have : 0 ≤ log (16 * ((M : ℝ) + 1)) := log_nonneg (by
            have : (0 : ℝ) ≤ M := M.cast_nonneg
            linarith)
          have : 0 ≤ log (b : ℝ) := hlogb.le
          linarith
      _ = exp (((Dp M : ℝ) - Ee M (kM M)) * log b - cM M) / 16 := by
          rw [Real.exp_add (-log 16), Real.exp_neg, Real.exp_log (by norm_num)]; ring

end MockTheta.V239
