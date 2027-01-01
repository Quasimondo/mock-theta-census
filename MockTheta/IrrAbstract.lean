module

public import MockTheta.IrrMaass
import Mathlib.Tactic

/-!
# An abstract form of the Padé-to-irrationality assembly

`irr_of_pade_abs`: for an integer `b` with `|b| ≥ 2` and `x = 1/b`, polynomials
`A_M, B_M ∈ ℤ[X]` of degree at most `D(M)` with a monic common divisor `G_M`, such that
`|B_M(x)| ≤ K(M+1)`, `|x|^{E(M)}/K ≤ |B_M(x) ξ − A_M(x)| ≤ K |x|^{E(M)}` and
`|log |G_M(x)|| ≤ K M (1 + log M)`, with
`D/M² → d₀`, `E/M² → e₀`, `deg G/M² → c₀`, `c₀ < d₀` and `β = e₀ − d₀ + c₀ > 0`: every `ξ'` with
`u ξ' = v ξ + w` (`u, v ≠ 0`) is irrational with `μ(ξ') ≤ 1 + (d₀ − c₀)/β`. This is the proof of
v239 Theorems 252–254 (Lemma P321 (c)) with the construction left abstract; v240 Theorems 255,
256 are instances (through `irr_of_pade`, the case `b ≥ 2`).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- `M (1 + log M)/M² → 0` and `log (M + 1)/M² → 0`. -/
lemma ab_tendsto_err {K : ℝ} (hK : 0 < K) (c : ℝ) :
    Tendsto (fun M : ℕ ↦ (2 * K * M * (1 + log M) + 2 * log (K * (M + 1)) + c) / (M : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hs := tendsto_inv_M
  have hlog : Tendsto (fun M : ℕ ↦ log M / M) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun M : ℕ ↦ log ((M : ℝ) + 1) / M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ log ((M : ℝ) + 1) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / M) atTop (𝓝 (1 + 0)) := by
      refine (tendsto_const_nhds.add hs).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
    have := h1.mul h2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have h := ((((hs.add hlog).const_mul (2 * K)).add (hlog1.mul hs |>.const_mul 2)).add
    ((hs.mul hs).const_mul (2 * log K))).add ((hs.pow 2).const_mul c)
  simp only [add_zero, mul_zero, zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hK : log (K * ((M : ℝ) + 1)) = log K + log ((M : ℝ) + 1) := by
    exact log_mul hK.ne' (by positivity)
  rw [hK]
  field_simp
  ring

/-- The abstract assembly (see the module docstring), for every integer `b` with `|b| ≥ 2`. -/
theorem irr_of_pade_abs {b : ℤ} (hb : 2 ≤ |b|) {ξ : ℝ} (Ap Bp G : ℕ → ℤ[X]) (D E : ℕ → ℕ)
    {K d0 e0 c0 : ℝ} (hK : 1 ≤ K)
    (hGm : ∀ M, (G M).Monic) (hGA : ∀ M, G M ∣ Ap M) (hGB : ∀ M, G M ∣ Bp M)
    (hdA : ∀ M, (Ap M).natDegree ≤ D M) (hdB : ∀ M, (Bp M).natDegree ≤ D M)
    (hBv : ∀ M, 1 ≤ M → |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹| ≤ K * (M + 1))
    (hL1 : ∀ M, 1 ≤ M → |(b : ℝ)⁻¹| ^ E M / K ≤
      |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ - (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|)
    (hL2 : ∀ M, 1 ≤ M →
      (|(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ -
        (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|) ≤ K * |(b : ℝ)⁻¹| ^ E M)
    (hGv : ∀ M, (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹))| ≤ K * M * (1 + log M))
    (hD : Tendsto (fun M : ℕ ↦ (D M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 d0))
    (hE : Tendsto (fun M : ℕ ↦ (E M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 e0))
    (hGd : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : c0 < d0) (hβ : 0 < e0 - d0 + c0)
    {ξ' : ℝ} (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : (u : ℝ) * ξ' = v * ξ + w) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + (d0 - c0) / (e0 - d0 + c0)) := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  set B : ℝ := |(b : ℝ)| with hBdef
  have hb' : 2 ≤ |b| := hb
  have hBpos : 0 < B := absb_pos hb'
  have hB2 : 2 ≤ B := by rw [hBdef, ← Int.cast_abs]; exact_mod_cast hb'
  have hlogb : 0 < log B := log_pos (by linarith)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hK0 : 0 < K := by linarith
  -- the reduced degree `D' = D − deg G`
  set Dp : ℕ → ℕ := fun M ↦ D M - (G M).natDegree with hDp
  set cK : ℕ → ℝ := fun M ↦ K * M * (1 + log M) with hcK
  -- the per-`M` construction
  have perM : ∀ M, 1 ≤ M → ∃ q p : ℤ, (q : ℝ) * ξ - p ≠ 0 ∧
      |(q : ℝ)| ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      |(q : ℝ) * ξ - p| ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ |(q : ℝ) * ξ - p| := by
    intro M hM
    obtain ⟨cA, hcA⟩ := hGA M
    obtain ⟨cB, hcB⟩ := hGB M
    have hdeg : ∀ c P : ℤ[X], P = G M * c → P.natDegree ≤ D M → c.natDegree ≤ Dp M := by
      intro c P hP hPD
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [hP, (hGm M).natDegree_mul' hc] at hPD
        simp only [hDp]; omega
    set ev : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
    obtain ⟨hgv0, hgvlog⟩ := hGv M
    set gv := (G M).eval₂ (Int.castRingHom ℝ) x
    set Bv := (Bp M).eval₂ (Int.castRingHom ℝ) x
    set Av := (Ap M).eval₂ (Int.castRingHom ℝ) x
    have hB : ev cB = Bv / gv := by
      have : ev (Bp M) = ev (G M) * ev cB := by rw [hcB, map_mul]
      change Bv = gv * ev cB at this
      rw [this]; field_simp
    have hA : ev cA = Av / gv := by
      have : ev (Ap M) = ev (G M) * ev cA := by rw [hcA, map_mul]
      change Av = gv * ev cA at this
      rw [this]; field_simp
    refine ⟨revInt cB (Dp M) b, revInt cA (Dp M) b, ?_⟩
    have hq : (revInt cB (Dp M) b : ℝ) = (b : ℝ) ^ Dp M * (Bv / gv) := by
      rw [revInt_cast (hdeg cB _ hcB (hdB M)) hb0, ← hB]; rfl
    have hp : (revInt cA (Dp M) b : ℝ) = (b : ℝ) ^ Dp M * (Av / gv) := by
      rw [revInt_cast (hdeg cA _ hcA (hdA M)) hb0, ← hA]; rfl
    set Lv := Bv * ξ - Av
    have hL : (revInt cB (Dp M) b : ℝ) * ξ - revInt cA (Dp M) b = (b : ℝ) ^ Dp M * Lv / gv := by
      rw [hq, hp]; ring
    have hgabs : 0 < |gv| := abs_pos.2 hgv0
    have hgl : exp (-cK M) ≤ |gv| := by
      rw [← Real.exp_log hgabs, Real.exp_le_exp]; linarith [neg_abs_le (log |gv|)]
    have hgi : 1 / |gv| ≤ exp (cK M) := by
      have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
      rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
    have hbD := pow_b_eq hb' (Dp M)
    have hxE := pow_x_eq hb' (E M)
    rw [← hxdef] at hxE
    have hL1' := hL1 M hM
    have hL2' := hL2 M hM
    have hLpos : 0 < |Lv| := lt_of_lt_of_le (by positivity) hL1'
    have hLabs : |(revInt cB (Dp M) b : ℝ) * ξ - revInt cA (Dp M) b| =
        |(b : ℝ)| ^ Dp M * |Lv| / |gv| := by
      rw [hL, abs_div, abs_mul, abs_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have := congrArg abs h0
      rw [hLabs, abs_zero] at this
      have : 0 < |(b : ℝ)| ^ Dp M * |Lv| / |gv| := by
        have := absb_pos hb'; positivity
      linarith
    · rw [hq, abs_mul, abs_div, abs_pow]
      calc |(b : ℝ)| ^ Dp M * (|Bv| / |gv|) = |(b : ℝ)| ^ Dp M * |Bv| * (1 / |gv|) := by ring
        _ ≤ |(b : ℝ)| ^ Dp M * (K * (M + 1)) * exp (cK M) := by gcongr; exact hBv M hM
        _ = K * (M + 1) * exp (Dp M * log B + cK M) := by
            rw [hbD, Real.exp_add]; ring
    · rw [hLabs]
      calc |(b : ℝ)| ^ Dp M * |Lv| / |gv| = |(b : ℝ)| ^ Dp M * |Lv| * (1 / |gv|) := by ring
        _ ≤ |(b : ℝ)| ^ Dp M * (K * |x| ^ E M) * exp (cK M) := by gcongr
        _ = K * exp (((Dp M : ℝ) - E M) * log B + cK M) := by
            rw [hbD, hxE]
            have : ((Dp M : ℝ) - E M) * log B + cK M =
                Dp M * log B + -(E M * log B) + cK M := by ring
            rw [this, Real.exp_add, Real.exp_add]; ring
    · rw [hLabs, le_div_iff₀ hgabs]
      calc exp (((Dp M : ℝ) - E M) * log B - cK M) / K * |gv|
          ≤ exp (((Dp M : ℝ) - E M) * log B - cK M) / K * exp (cK M) := by
            gcongr
            rw [← Real.exp_log hgabs, Real.exp_le_exp]; exact (le_abs_self _).trans hgvlog
        _ = |(b : ℝ)| ^ Dp M * (|x| ^ E M / K) := by
            rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
            rw [div_mul_eq_mul_div, ← Real.exp_add, hBdef]; ring_nf
        _ ≤ |(b : ℝ)| ^ Dp M * |Lv| := by gcongr
  -- asymptotics of `D'`
  have hDpr : ∀ᶠ M : ℕ in atTop, (Dp M : ℝ) = D M - (G M).natDegree := by
    have hlim := hD.sub hGd
    filter_upwards [hlim.eventually (lt_mem_nhds (show 0 < d0 - c0 by linarith)),
      eventually_gt_atTop 0] with M h hM
    have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have h1 : ((G M).natDegree : ℝ) ≤ D M := by
      rw [← sub_div, lt_div_iff₀ hM', zero_mul] at h; linarith
    have h1' : (G M).natDegree ≤ D M := by exact_mod_cast h1
    simp only [hDp]; rw [Nat.cast_sub h1']
  have hDpl : Tendsto (fun M : ℕ ↦ (Dp M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (d0 - c0)) := by
    refine (hD.sub hGd).congr' ?_
    filter_upwards [hDpr] with M hM
    rw [hM]; ring
  have hDpE : Tendsto (fun M : ℕ ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2) atTop
      (𝓝 (-(e0 - d0 + c0))) := by
    have h := (hD.sub hGd).sub hE
    rw [show d0 - c0 - e0 = -(e0 - d0 + c0) by ring] at h
    refine h.congr' ?_
    filter_upwards [hDpr] with M hM
    rw [hM]; ring
  -- the integers for `ξ'`
  have hU : (1 : ℝ) ≤ |(u : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hu
  have hV : (1 : ℝ) ≤ |(v : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hv
  set c : ℝ := log |(u : ℝ)| + log |(v : ℝ)| + 2 * log K + log B
  have hlu : 0 ≤ log |(u : ℝ)| := log_nonneg hU
  have hlv : 0 ≤ log |(v : ℝ)| := log_nonneg hV
  have hlK : 0 ≤ log K := log_nonneg hK
  classical
  set qS : ℕ → ℤ := fun M ↦ if h : 1 ≤ M then (perM M h).choose else 0
  set pS : ℕ → ℤ := fun M ↦ if h : 1 ≤ M then (perM M h).choose_spec.choose else 0
  have hspec : ∀ M (h : 1 ≤ M), (qS M : ℝ) * ξ - pS M ≠ 0 ∧
      |(qS M : ℝ)| ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      |(qS M : ℝ) * ξ - pS M| ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ |(qS M : ℝ) * ξ - pS M| := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perM M h).choose_spec.choose_spec
  set Q' : ℕ → ℤ := fun M ↦ u * qS M
  set P' : ℕ → ℤ := fun M ↦ v * pS M + w * qS M
  have hLeq : ∀ M, (Q' M : ℝ) * ξ' - P' M = v * ((qS M : ℝ) * ξ - pS M) := by
    intro M; simp only [Q', P']; push_cast
    linear_combination (qS M : ℝ) * huv
  set α : ℝ := d0 - c0
  set β : ℝ := e0 - d0 + c0
  have hα : 0 ≤ α := by simp only [α]; linarith
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log B
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hlogb
  have hapos : ∀ M, 1 ≤ M → 0 < a M := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simp only [a]; positivity
  have hmul : ∀ M, 1 ≤ M → ∀ w e : ℝ,
      a M * (w / (M : ℝ) ^ 2 + e / log B) = w * log B + e * (M : ℝ) ^ 2 := by
    intro M hM w e
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [a]; field_simp
  set err : ℕ → ℝ := fun M ↦
    (2 * K * M * (1 + log M) + 2 * log (K * (M + 1)) + c) / (M : ℝ) ^ 2
  have herr : Tendsto err atTop (𝓝 0) := ab_tendsto_err hK0 c
  have hM2 : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≠ 0 := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    positivity
  have hdom : ∀ M : ℕ, 1 ≤ M → cK M + log (K * ((M : ℝ) + 1)) + log K + log |(u : ℝ)| +
      log |(v : ℝ)| ≤ err M * (M : ℝ) ^ 2 := by
    intro M hM
    simp only [err]
    rw [div_mul_cancel₀ _ (hM2 M hM)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by nlinarith)
    have h2 : 0 ≤ cK M := by
      simp only [hcK]; have := log_nonneg hM1; positivity
    have h3 : 0 ≤ log B := hlogb.le
    simp only [hcK, c] at h2 ⊢
    nlinarith
  refine criterion (P := P') (Q := Q') ha hα hβ ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    have h1 : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add tendsto_inv_M).pow 2
    rw [add_zero, one_pow] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [a]; push_cast
    have e : ((M : ℝ) + 1) ^ 2 = (1 + 1 / (M : ℝ)) ^ 2 * (M : ℝ) ^ 2 := by field_simp
    rw [e]
    have : 0 < (M : ℝ) ^ 2 * log B := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [hLeq]
    exact mul_ne_zero (by exact_mod_cast hv) (hspec M hM).1
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (Dp M : ℝ) / (M : ℝ) ^ 2 + err M / log B) atTop
        (𝓝 (α + 0 / log B)) := hDpl.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, hq, -, -⟩ := hspec M hM
    have hkey := hmul M hM (Dp M) (err M)
    have hle : (Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    have hd := hdom M hM
    calc |(Q' M : ℝ)| = |(u : ℝ)| * |(qS M : ℝ)| := by simp only [Q']; push_cast; rw [abs_mul]
      _ ≤ |(u : ℝ)| * (K * (M + 1) * exp (Dp M * log B + cK M)) := by gcongr
      _ = exp (log |(u : ℝ)| + log (K * (M + 1)) + (Dp M * log B + cK M)) := by
          simp only [Real.exp_add]
          rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
          ring
      _ ≤ exp ((Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + err M / log B)
        atTop (𝓝 (-β + 0 / log B)) := hDpE.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (err M)
    have hle : ((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2 ≤ -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hLeq, abs_mul]
    calc |(v : ℝ)| * |(qS M : ℝ) * ξ - pS M|
        ≤ |(v : ℝ)| * (K * exp (((Dp M : ℝ) - E M) * log B + cK M)) := by gcongr
      _ = exp (log |(v : ℝ)| + log K + (((Dp M : ℝ) - E M) * log B + cK M)) := by
          simp only [Real.exp_add]
          rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
          ring
      _ ≤ exp (((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + -err M / log B)
        atTop (𝓝 (-β + -0 / log B)) := hDpE.add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (-err M)
    have hle : -((β + ε) * a M) ≤ ((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hLeq, abs_mul]
    refine le_trans ?_ (le_trans hLl (le_mul_of_one_le_left (abs_nonneg _) hV))
    calc exp (-((β + ε) * a M))
        ≤ exp (((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log K + (((Dp M : ℝ) - E M) * log B - cK M)) := by
          rw [Real.exp_le_exp]; linarith
      _ = exp (((Dp M : ℝ) - E M) * log B - cK M) / K := by
          rw [Real.exp_add (-log K), Real.exp_neg, Real.exp_log hK0]; ring

/-- `irr_of_pade_abs` for `b ≥ 2`, where `|x| = x`. -/
theorem irr_of_pade {b : ℤ} (hb : 2 ≤ b) {ξ : ℝ} (Ap Bp G : ℕ → ℤ[X]) (D E : ℕ → ℕ)
    {K d0 e0 c0 : ℝ} (hK : 1 ≤ K)
    (hGm : ∀ M, (G M).Monic) (hGA : ∀ M, G M ∣ Ap M) (hGB : ∀ M, G M ∣ Bp M)
    (hdA : ∀ M, (Ap M).natDegree ≤ D M) (hdB : ∀ M, (Bp M).natDegree ≤ D M)
    (hBv : ∀ M, 1 ≤ M → |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹| ≤ K * (M + 1))
    (hL1 : ∀ M, 1 ≤ M → (b : ℝ)⁻¹ ^ E M / K ≤
      |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ - (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|)
    (hL2 : ∀ M, 1 ≤ M →
      (|(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ -
        (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|) ≤ K * (b : ℝ)⁻¹ ^ E M)
    (hGv : ∀ M, (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹))| ≤ K * M * (1 + log M))
    (hD : Tendsto (fun M : ℕ ↦ (D M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 d0))
    (hE : Tendsto (fun M : ℕ ↦ (E M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 e0))
    (hGd : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : c0 < d0) (hβ : 0 < e0 - d0 + c0)
    {ξ' : ℝ} (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : (u : ℝ) * ξ' = v * ξ + w) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + (d0 - c0) / (e0 - d0 + c0)) := by
  have hx : |(b : ℝ)⁻¹| = (b : ℝ)⁻¹ :=
    abs_of_pos (inv_pos.2 (by exact_mod_cast (by omega : (0 : ℤ) < b)))
  refine irr_of_pade_abs (hb.trans (le_abs_self b)) Ap Bp G D E hK hGm hGA hGB hdA hdB hBv
    (fun M hM ↦ ?_) (fun M hM ↦ ?_) hGv hD hE hGd hc0 hβ u v w hu hv huv
  · rw [hx]; exact hL1 M hM
  · rw [hx]; exact hL2 M hM

end MockTheta.V239
