module

public import MockTheta.IrrV243MaassDiv
public import MockTheta.IrrV243MaassReal
public import MockTheta.IrrV243Kappa
public import MockTheta.IrrAbstract
public import MockTheta.IrrSigma
public import MockTheta.IrrMaassSeries
import Mathlib.Tactic

/-!
# v243 Theorem 261 (e): `μ(W₂(1/b)), μ(L(1/b)) ≤ 4π²/(5π² + 8 − √((π²+8)(35π²+96)/3))`

The construction of v239 Theorem 254 / v240 Theorem 257 for `ξ_s = G_{−qˢ}(q; q²)`
(`s = 3` for `W₂`, `s = 4` for `L`) at the depth `k = k(M) = max(1, ⌊κ* M⌋)`,
`κ* = (−1 + √((35π² + 96)/(3(π² + 8))))/2 = 0.9347…`, with the divisor
`g_{M,k} = g_M^{(0,♯)} g_{M,k}^{(1)}` (`mk243_g`):

* `D_s(M, k)/M² → 4 + 2κ*²`, `E_s(M, k)/M² → 2 + 4κ*`;
* `deg g_{M,k}^{(1)} = k² − (Φ_odd(2k) − Φ_odd(M))` for `M ≤ 2k`, `k ≤ M`, so
  `deg g_{M,k}/M² → C₀ + C₂(κ*)`, `C₀ = 4/3 − 8/π²`, `C₂(κ) = κ² + (2 − 8κ²)/π²`;
* the abstract criterion `irr_of_pade` gives `μ ≤ E(κ*)/β(κ*) = μ_E(κ*)`, which is the closed form
  by the `κ`-optimisation `kap243_thm261e`.

Scope: `b ≥ 2` (the real bounds of `IrrV243MaassReal` use `0 < 1/b`); v243's extension to
`b ≤ −2` is not formalised here.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

/-! ### The depth `k(M)` -/

lemma mk243_kstar_bounds : 1 / 2 < kap243_kstarE ∧ kap243_kstarE < 1 := by
  obtain ⟨h1, h2⟩ := kap243_pi_sq_bounds
  have hd : 0 < 3 * (π ^ 2 + 8) := by positivity
  have hs1 : 2 < √((35 * π ^ 2 + 96) / (3 * (π ^ 2 + 8))) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hd]; nlinarith
  have hs2 : √((35 * π ^ 2 + 96) / (3 * (π ^ 2 + 8))) < 3 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hd]; nlinarith
  unfold kap243_kstarE
  constructor <;> linarith

/-- `k(M) = max(1, ⌊κ* M⌋)`. -/
noncomputable def mk243_k (M : ℕ) : ℕ := max 1 ⌊kap243_kstarE * M⌋₊

lemma mk243_one_le_k (M : ℕ) : 1 ≤ mk243_k M := le_max_left _ _

lemma mk243_k_le {M : ℕ} (hM : 1 ≤ M) : mk243_k M ≤ M := by
  obtain ⟨_, h2⟩ := mk243_kstar_bounds
  refine max_le hM (Nat.floor_le_of_le ?_)
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  nlinarith

lemma mk243_k_abs (M : ℕ) : |(mk243_k M : ℝ) - kap243_kstarE * M| ≤ 1 := by
  obtain ⟨h1, _⟩ := mk243_kstar_bounds
  have h0 : 0 ≤ kap243_kstarE * M := by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hf1 := Nat.floor_le h0
  have hf2 := Nat.lt_floor_add_one (kap243_kstarE * M)
  unfold mk243_k
  rcases le_total 1 ⌊kap243_kstarE * M⌋₊ with h | h
  · rw [max_eq_right h, abs_le]; constructor <;> linarith
  · rw [max_eq_left h, abs_le]
    have : (⌊kap243_kstarE * M⌋₊ : ℝ) ≤ 1 := by exact_mod_cast h
    push_cast
    constructor <;> linarith

lemma mk243_two_k_abs (M : ℕ) :
    |((2 * mk243_k M : ℕ) : ℝ) - 2 * kap243_kstarE * M| ≤ 2 := by
  have := mk243_k_abs M
  rw [abs_le] at this ⊢
  push_cast
  constructor <;> linarith

lemma mk243_eventually_le_two_k : ∀ᶠ M : ℕ in atTop, M ≤ 2 * mk243_k M := by
  obtain ⟨h1, _⟩ := mk243_kstar_bounds
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 * kap243_kstarE - 1))
  filter_upwards [eventually_ge_atTop N] with M hM
  have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
  have hk := (abs_le.1 (mk243_k_abs M)).1
  have hpos : 0 < 2 * kap243_kstarE - 1 := by linarith
  rw [div_lt_iff₀ hpos] at hN
  have : (M : ℝ) ≤ 2 * (mk243_k M : ℝ) := by nlinarith
  exact_mod_cast this

/-! ### The degree of `g_{M,k}^{(1)}` for `M/2 ≤ k ≤ M` -/

lemma mk243_nd2 {M k d : ℕ} (hk : k ≤ M) (h1 : 1 ≤ d) (h2 : d ≤ M) : nd2 M k d = nuO d k := by
  have h := nd2_MM h1 h2
  unfold nd2 nuO at *
  refine min_eq_left (le_trans (Nat.div_le_div_right (c := 2 * d)
    (show 2 * k + d - 1 ≤ 2 * M + d - 1 by omega)) ?_)
  rw [← h]
  exact min_le_right _ _

/-- `deg g_{M,k}^{(1)} = k² − (Φ_odd(2k) − Φ_odd(M))` for `k ≤ M ≤ 2k`. -/
lemma mk243_natDegree_gM2 {M k : ℕ} (hk : k ≤ M) (hM : M ≤ 2 * k) :
    ((gM2 M k).natDegree : ℝ) = (k : ℝ) ^ 2 - (PhiO (2 * k) - PhiO M) := by
  have hall : ∑ d ∈ (Icc 1 (2 * k)).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      (k : ℝ) ^ 2 := by exact_mod_cast sum_nuO_totient k
  rw [sum_odd_split _ hM] at hall
  have hhigh : ∑ d ∈ (Icc (M + 1) (2 * k)).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      PhiO (2 * k) - PhiO M := by
    rw [PhiO, PhiO, sum_odd_split _ hM, add_sub_cancel_left]
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdI, hodd⟩ := mem_filter.1 hd
    obtain ⟨a1, a2⟩ := mem_Icc.1 hdI
    rw [nuO_eq_one (M := M) hodd (by omega) a2 (by omega)]; simp
  have hlow : ∑ d ∈ (Icc 1 M).filter Odd, ((nuO d k * d.totient : ℕ) : ℝ) =
      ∑ d ∈ (Icc 1 M).filter Odd, ((nd2 M k d * d.totient : ℕ) : ℝ) := by
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨a1, a2⟩ := mem_Icc.1 (mem_filter.1 hd).1
    rw [mk243_nd2 hk a1 a2]
  rw [natDegree_gM2, Nat.cast_sum]
  linarith

/-! ### Asymptotics -/

lemma mk243_tendsto_k : Tendsto (fun M : ℕ ↦ (mk243_k M : ℝ) / M) atTop (𝓝 kap243_kstarE) :=
  tendsto_div_of_abs_le _ _ _ mk243_k_abs

lemma mk243_tendsto_gM2 :
    Tendsto (fun M : ℕ ↦ ((gM2 M (mk243_k M)).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (kap243_kstarE ^ 2 + (2 - 8 * kap243_kstarE ^ 2) / π ^ 2)) := by
  obtain ⟨h1, _⟩ := mk243_kstar_bounds
  have hid : ∀ M : ℕ, |((M : ℕ) : ℝ) - 1 * M| ≤ 0 := fun M ↦ by simp
  have t2k := tendsto_PhiO_comp _ (2 * kap243_kstarE)
    (tendsto_of_abs_le _ (by linarith) mk243_two_k_abs)
    (tendsto_div_of_abs_le _ _ _ mk243_two_k_abs)
  have tM := tendsto_PhiO_comp (fun M ↦ M) 1 (tendsto_of_abs_le _ (by norm_num) hid)
    (tendsto_div_of_abs_le _ _ _ hid)
  have hlim := (mk243_tendsto_k.pow 2).sub (t2k.sub tM)
  have e : kap243_kstarE ^ 2 - (2 / π ^ 2 * (2 * kap243_kstarE) ^ 2 - 2 / π ^ 2 * 1 ^ 2) =
      kap243_kstarE ^ 2 + (2 - 8 * kap243_kstarE ^ 2) / π ^ 2 := by
    have : π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, mk243_eventually_le_two_k] with M hM h2
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [mk243_natDegree_gM2 (mk243_k_le hM) h2]
  field_simp

lemma mk243_tendsto_D (s : ℕ) :
    Tendsto (fun M : ℕ ↦ (mk243_D s M (mk243_k M) : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (4 + 2 * kap243_kstarE ^ 2)) := by
  have hs := tendsto_inv_M
  have hr := mk243_tendsto_k
  have hlim := ((((tendsto_const_nhds (x := (4 : ℝ))).add ((hr.pow 2).const_mul 2)).add
    (hs.const_mul (2 * ((s - 1 : ℕ) : ℝ)))).add ((hr.mul hs).const_mul ((4 - s : ℕ) : ℝ))).add
    ((hs.pow 2).const_mul ((s - 3 : ℕ) : ℝ))
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [mk243_D]; push_cast
  field_simp

lemma mk243_tendsto_E (s : ℕ) :
    Tendsto (fun M : ℕ ↦ (mk243_E s M (mk243_k M) : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (2 + 4 * kap243_kstarE)) := by
  have hs := tendsto_inv_M
  have hr := mk243_tendsto_k
  have hlim := ((((tendsto_const_nhds (x := (2 : ℝ))).add (hr.const_mul 4)).add
    (hs.const_mul 4)).add ((hr.mul hs).const_mul (s : ℝ))).add (hs.pow 2)
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [mk243_E]; push_cast
  field_simp

lemma mk243_tendsto_g {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ ((mk243_g s M (mk243_k M)).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (kap243_C0 + (kap243_kstarE ^ 2 + (2 - 8 * kap243_kstarE ^ 2) / π ^ 2))) := by
  refine ((tendsto_g0s hs).add mk243_tendsto_gM2).congr fun M ↦ ?_
  rw [mk243_natDegree_g]; push_cast; ring

/-- `C₂(κ*) = κ*² + (2 − 8κ*²)/π²`. -/
lemma mk243_C2_kstar :
    kap243_C2 kap243_kstarE = kap243_kstarE ^ 2 + (2 - 8 * kap243_kstarE ^ 2) / π ^ 2 := by
  obtain ⟨h1, h2⟩ := mk243_kstar_bounds
  have h := kap243_C2_eq_S0 h1.le h2.le
  have hπ : π ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hπ
  rw [h]
  field_simp
  ring

/-! ### The theorem -/

lemma mk243_eval_BA (x : ℝ) (s M k : ℕ) :
    (BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k).eval₂ (Int.castRingHom ℝ) x =
      BA (x ^ 2) x (-(x ^ (s - 2))) M k := by
  have := map_BA (eval₂RingHom (Int.castRingHom ℝ) x) ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k
  simpa using this

lemma mk243_eval_AA (x : ℝ) (s M k : ℕ) :
    (AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k).eval₂ (Int.castRingHom ℝ) x =
      AA (x ^ 2) x (-(x ^ (s - 2))) M k := by
  have := map_AA (eval₂RingHom (Int.castRingHom ℝ) x) ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k
  simpa using this

/-- The value `μ* = 4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3))`. -/
noncomputable def mk243_mu : ℝ :=
  4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3))

/-- For `ξ_s = G_{−xˢ}(x; x²)`, `x = 1/b`, `b ≥ 2`, `s ∈ {3, 4}`: every `ξ'` with `u ξ' = v ξ_s`
(`u, v ≠ 0`) is irrational with `μ(ξ') ≤ μ*`.
[formalises: v243 Theorem 261 (e, the construction at κ*)] -/
theorem mk243_irr_of_GA {b : ℤ} (hb : 2 ≤ b) {s : ℕ} (hs : s = 3 ∨ s = 4) {ξ' : ℝ} (u v : ℤ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (u : ℝ) * ξ' = v * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹) :
    Irrational ξ' ∧ IrrExpLe ξ' mk243_mu := by
  set κ := kap243_kstarE with hκ
  obtain ⟨hk1, hk2⟩ := mk243_kstar_bounds
  rw [← hκ] at hk1 hk2
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < x := inv_pos.2 (by linarith)
  have hx : x ≤ 1 / 2 := by rw [hxdef, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hxa : |x| ≤ 1 / 2 := by rw [abs_of_pos hx0]; exact hx
  obtain ⟨hβ, hmu, -⟩ := kap243_thm261e
  rw [← hκ] at hβ hmu
  set d0 := 4 + 2 * κ ^ 2
  set e0 := 2 + 4 * κ
  set c0 := kap243_C0 + (κ ^ 2 + (2 - 8 * κ ^ 2) / π ^ 2)
  have hbeq : e0 - d0 + c0 = kap243_betaE κ := by
    unfold kap243_betaE kap243_Ee kap243_De
    rw [ite_eq_left hk2.le, hκ, mk243_C2_kstar]
    simp only [d0, e0, c0, ← hκ]
    ring
  have hc0 : c0 < d0 := by
    have h8 : 0 < 8 / π ^ 2 := by positivity
    have h2 : 2 / π ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [pi_gt_three]
    have : (2 - 8 * κ ^ 2) / π ^ 2 ≤ 2 / π ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    simp only [c0, d0, kap243_C0]
    nlinarith
  have hβ' : 0 < e0 - d0 + c0 := by rw [hbeq]; exact hβ
  have hμ : 1 + (d0 - c0) / (e0 - d0 + c0) = mk243_mu := by
    rw [mk243_mu, ← hmu, kap243_muE, ← hbeq]
    field_simp
    simp only [kap243_Ee, e0]
    ring
  have h := irr_of_pade hb (ξ := GA (x ^ 2) (-(x ^ s)) x)
    (fun M ↦ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M (mk243_k M))
    (fun M ↦ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M (mk243_k M))
    (fun M ↦ mk243_g s M (mk243_k M)) (fun M ↦ mk243_D s M (mk243_k M))
    (fun M ↦ mk243_E s M (mk243_k M)) (K := 4096) (d0 := d0) (e0 := e0) (c0 := c0)
    (by norm_num) (fun M ↦ mk243_g_monic s M _) (fun M ↦ (mk243_g_dvd hs _).1)
    (fun M ↦ (mk243_g_dvd hs _).2) (fun M ↦ mk243_natDegree_AA_le hs M _)
    (fun M ↦ mk243_natDegree_BA_le hs M _) ?_ ?_ ?_ ?_ (mk243_tendsto_D s) (mk243_tendsto_E s)
    (mk243_tendsto_g hs) hc0 hβ' u v 0 hu hv (by rw [huv]; push_cast; ring)
  · rwa [hμ] at h
  · intro M _
    rw [mk243_eval_BA]
    have := mk243_abs_BA_le hx0 hx (s := s) M (mk243_k M)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith
  · intro M _
    rw [mk243_eval_BA, mk243_eval_AA, BA_xi_sub_AA hx0 hx (by omega)]
    have := (mk243_WA_RA_bounds hx0 hx hs (M := M) (mk243_one_le_k M)).1
    have : 0 ≤ x ^ mk243_E s M (mk243_k M) := by positivity
    linarith
  · intro M _
    rw [mk243_eval_BA, mk243_eval_AA, BA_xi_sub_AA hx0 hx (by omega)]
    have := (mk243_WA_RA_bounds hx0 hx hs (M := M) (mk243_one_le_k M)).2
    have : 0 ≤ x ^ mk243_E s M (mk243_k M) := by positivity
    linarith
  · intro M
    obtain ⟨h0, hl⟩ := mk243_abs_log_g_le hxa s M (mk243_k M)
    refine ⟨h0, hl.trans ?_⟩
    have : 0 ≤ (M : ℝ) * (1 + log M) := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · have : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
        positivity
    nlinarith

/-- **v243 Theorem 261 (e)**: for every integer `b ≥ 2`, the `ℚ(√2)` Maass companions
`W₂(1/b)` and `L(1/b)` (as in v239 Theorem 254) are irrational, with irrationality exponent at
most `4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3)) = 6.5037…`.

[formalises: v243 Theorem 261 (e, b ≥ 2)]

The construction of v239 Theorem 254 / v240 Theorem 257 at depth `k = max(1, ⌊κ* M⌋)`,
`κ* = (−1 + √((35π² + 96)/(3(π² + 8))))/2`, with the divisor `g_M^{(0,♯)} g_{M,k}^{(1)}`
(`mk243_irr_of_GA`). Scope: `b ≥ 2`; the paper's statement for `|b| ≥ 2` also covers `b ≤ −2`,
which is not formalised here. -/
theorem theorem261e {b : ℤ} (hb : 2 ≤ b) :
    (Irrational (W2s (b : ℝ)⁻¹) ∧ IrrExpLe (W2s (b : ℝ)⁻¹)
      (4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3)))) ∧
    (Irrational (Ls (b : ℝ)⁻¹) ∧ IrrExpLe (Ls (b : ℝ)⁻¹)
      (4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3)))) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  constructor
  · refine mk243_irr_of_GA hb (Or.inl rfl) (b + 1) (-2) (by omega) (by norm_num) ?_
    rw [W2s_eq hx0 hx]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ≠ 0 := by positivity
    push_cast
    field_simp
  · refine mk243_irr_of_GA hb (Or.inr rfl) (b ^ 2 + 1) b (by positivity) (by omega) ?_
    rw [Ls_eq hx0 hx]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp

end MockTheta.V243
