module

public import MockTheta.IrrV243Crit
public import MockTheta.IrrAbstract
import Mathlib.Tactic

/-!
# The Padé-to-irrationality assembly over the Eisenstein integers

`irr_of_pade_eis` is `irr_of_pade_abs` (`IrrAbstract.lean`) with polynomials `A_M, B_M` over
`𝒪 = ℤ[ω₃]` (`crit243_Zω`): for an integer `b` with `|b| ≥ 2` and `x = 1/b`, `A_M, B_M ∈ 𝒪[X]` of
degree at most `D(M)` with a monic common divisor `G_M ∈ ℤ[X]`, such that `‖B_M(x)‖ ≤ K(M+1)`,
`‖x‖^{E(M)}/K ≤ ‖B_M(x) ξ − A_M(x)‖ ≤ K ‖x‖^{E(M)}` (`ξ ∈ ℂ`) and
`|log |G_M(x)|| ≤ K M (1 + log M)`, with `D/M² → d₀`, `E/M² → e₀`, `deg G/M² → c₀`, `c₀ < d₀`
and `β = e₀ − d₀ + c₀ > 0`: every real `ξ' = a₁/d₀ + (a₂/d₀) ξ` (`a₁, a₂, d₀ ∈ 𝒪`, `a₂, d₀ ≠ 0`)
is irrational with `μ(ξ') ≤ 1 + (d₀ − c₀)/β`. The approximations `b^{D'} (B_M/G_M)(1/b)`,
`b^{D'} (A_M/G_M)(1/b)` lie in `𝒪`, and v243 Lemma P328 (a1) (`crit243_P328a1`) concludes.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- The evaluation of a polynomial over `ℤ[ω₃]` at `x ∈ ℂ`. -/
noncomputable def ea243_ev (x : ℂ) (h : Polynomial crit243_Zω) : ℂ :=
  h.eval₂ crit243_Zω.subtype x

/-- `Σ_{i ≤ D'} h_i b^{D'−i} ∈ ℤ[ω₃]`, the reversed polynomial at `b`. -/
noncomputable def ea243_rev (h : Polynomial crit243_Zω) (D' : ℕ) (b : ℤ) : crit243_Zω :=
  ∑ i ∈ range (D' + 1), h.coeff i * (b : crit243_Zω) ^ (D' - i)

lemma ea243_rev_cast {h : Polynomial crit243_Zω} {D' : ℕ} (hh : h.natDegree ≤ D') {b : ℤ}
    (hb : b ≠ 0) : ((ea243_rev h D' b : crit243_Zω) : ℂ) = (b : ℂ) ^ D' * ea243_ev (b : ℂ)⁻¹ h := by
  rw [ea243_rev, ea243_ev, eval₂_eq_sum_range' _ (show h.natDegree < D' + 1 by omega), mul_sum]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [Subring.coe_subtype, inv_pow,
    show (b : ℂ) ^ D' = b ^ (D' - i) * b ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

lemma ea243_ev_map (x : ℝ) (G : ℤ[X]) :
    ea243_ev (x : ℂ) (G.map (Int.castRingHom crit243_Zω)) =
      ((G.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) := by
  rw [ea243_ev, eval₂_map]
  have h := hom_eval₂ G (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
    crit243_Zω.subtype.comp (Int.castRingHom _) from RingHom.ext_int _ _] at h
  exact h.symm

lemma ea243_ev_mul (x : ℂ) (p q : Polynomial crit243_Zω) :
    ea243_ev x (p * q) = ea243_ev x p * ea243_ev x q := eval₂_mul _ _

/-- The abstract assembly over `ℤ[ω₃]` (see the module docstring). -/
theorem irr_of_pade_eis {b : ℤ} (hb : 2 ≤ |b|) {ξ : ℂ} (Ap Bp : ℕ → Polynomial crit243_Zω)
    (G : ℕ → ℤ[X]) (D E : ℕ → ℕ) {K d0 e0 c0 : ℝ} (hK : 1 ≤ K)
    (hGm : ∀ M, (G M).Monic)
    (hGA : ∀ M, (G M).map (Int.castRingHom crit243_Zω) ∣ Ap M)
    (hGB : ∀ M, (G M).map (Int.castRingHom crit243_Zω) ∣ Bp M)
    (hdA : ∀ M, (Ap M).natDegree ≤ D M) (hdB : ∀ M, (Bp M).natDegree ≤ D M)
    (hBv : ∀ M, 1 ≤ M → ‖ea243_ev (b : ℂ)⁻¹ (Bp M)‖ ≤ K * (M + 1))
    (hL1 : ∀ M, 1 ≤ M → ‖(b : ℂ)⁻¹‖ ^ E M / K ≤
      ‖ea243_ev (b : ℂ)⁻¹ (Bp M) * ξ - ea243_ev (b : ℂ)⁻¹ (Ap M)‖)
    (hL2 : ∀ M, 1 ≤ M → ‖ea243_ev (b : ℂ)⁻¹ (Bp M) * ξ - ea243_ev (b : ℂ)⁻¹ (Ap M)‖ ≤
      K * ‖(b : ℂ)⁻¹‖ ^ E M)
    (hGv : ∀ M, (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹))| ≤ K * M * (1 + log M))
    (hD : Tendsto (fun M : ℕ ↦ (D M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 d0))
    (hE : Tendsto (fun M : ℕ ↦ (E M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 e0))
    (hGd : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : c0 < d0) (hβ : 0 < e0 - d0 + c0)
    {a₁ a₂ d₀ : ℂ} (ha₁ : a₁ ∈ crit243_Zω) (ha₂ : a₂ ∈ crit243_Zω) (hd₀ : d₀ ∈ crit243_Zω)
    (ha₂0 : a₂ ≠ 0) (hd₀0 : d₀ ≠ 0) {ξ' : ℝ} (hξ' : (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + (d0 - c0) / (e0 - d0 + c0)) := by
  set x : ℂ := (b : ℂ)⁻¹ with hxdef
  set B : ℝ := |(b : ℝ)| with hBdef
  have hb' : 2 ≤ |b| := hb
  have hB2 : 2 ≤ B := by rw [hBdef, ← Int.cast_abs]; exact_mod_cast hb'
  have hlogb : 0 < log B := log_pos (by linarith)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hK0 : 0 < K := by linarith
  have hxn : ‖x‖ = |(b : ℝ)⁻¹| := by rw [hxdef, norm_inv, Complex.norm_intCast, abs_inv]
  have hbn : ‖(b : ℂ)‖ = B := Complex.norm_intCast b
  have hxr : x = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hxdef]; push_cast; rfl
  -- the reduced degree `D' = D − deg G`
  set Dp : ℕ → ℕ := fun M ↦ D M - (G M).natDegree with hDp
  set cK : ℕ → ℝ := fun M ↦ K * M * (1 + log M) with hcK
  -- the per-`M` construction
  have perM : ∀ M, 1 ≤ M → ∃ q p : ℂ, q ∈ crit243_Zω ∧ p ∈ crit243_Zω ∧
      ‖q‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      ‖q * ξ - p‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ ‖q * ξ - p‖ := by
    intro M hM
    obtain ⟨cA, hcA⟩ := hGA M
    obtain ⟨cB, hcB⟩ := hGB M
    have hdeg : ∀ c P : Polynomial crit243_Zω,
        P = (G M).map (Int.castRingHom crit243_Zω) * c → P.natDegree ≤ D M →
        c.natDegree ≤ Dp M := by
      intro c P hP hPD
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [hP, ((hGm M).map _).natDegree_mul' hc, (hGm M).natDegree_map] at hPD
        simp only [hDp]; omega
    obtain ⟨hgv0, hgvlog⟩ := hGv M
    set gr := (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ with hgr
    have hgx : ea243_ev x ((G M).map (Int.castRingHom crit243_Zω)) = (gr : ℂ) := by
      rw [hxr]; exact ea243_ev_map _ _
    set gv : ℂ := (gr : ℂ) with hgv
    set Bv := ea243_ev x (Bp M)
    set Av := ea243_ev x (Ap M)
    have hgv0' : gv ≠ 0 := by simp only [hgv]; exact_mod_cast hgv0
    have hB : ea243_ev x cB = Bv / gv := by
      have : Bv = gv * ea243_ev x cB := by
        simp only [Bv, hcB, ea243_ev_mul, hgx, hgv]
      rw [this]; field_simp
    have hA : ea243_ev x cA = Av / gv := by
      have : Av = gv * ea243_ev x cA := by
        simp only [Av, hcA, ea243_ev_mul, hgx, hgv]
      rw [this]; field_simp
    refine ⟨(ea243_rev cB (Dp M) b : ℂ), (ea243_rev cA (Dp M) b : ℂ), (ea243_rev cB _ b).2,
      (ea243_rev cA _ b).2, ?_⟩
    have hq : (ea243_rev cB (Dp M) b : ℂ) = (b : ℂ) ^ Dp M * (Bv / gv) := by
      rw [ea243_rev_cast (hdeg cB _ hcB (hdB M)) hb0, ← hB]
    have hp : (ea243_rev cA (Dp M) b : ℂ) = (b : ℂ) ^ Dp M * (Av / gv) := by
      rw [ea243_rev_cast (hdeg cA _ hcA (hdA M)) hb0, ← hA]
    set Lv := Bv * ξ - Av
    have hL : (ea243_rev cB (Dp M) b : ℂ) * ξ - ea243_rev cA (Dp M) b =
        (b : ℂ) ^ Dp M * Lv / gv := by
      rw [hq, hp]; ring
    have hgn : ‖gv‖ = |gr| := by simp only [hgv]; exact Complex.norm_real _
    have hgabs : 0 < ‖gv‖ := norm_pos_iff.2 hgv0'
    have hgl : exp (-cK M) ≤ ‖gv‖ := by
      rw [hgn, ← Real.exp_log (abs_pos.2 hgv0), Real.exp_le_exp]
      linarith [neg_abs_le (log |gr|)]
    have hgi : 1 / ‖gv‖ ≤ exp (cK M) := by
      have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
      rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
    have hbD := pow_b_eq hb' (Dp M)
    have hxE := pow_x_eq hb' (E M)
    rw [← hxn] at hxE
    simp only [← hBdef] at hbD hxE
    have hL1' := hL1 M hM
    have hL2' := hL2 M hM
    have hLabs : ‖(ea243_rev cB (Dp M) b : ℂ) * ξ - ea243_rev cA (Dp M) b‖ =
        B ^ Dp M * ‖Lv‖ / ‖gv‖ := by
      rw [hL, norm_div, norm_mul, norm_pow, hbn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq, norm_mul, norm_div, norm_pow, hbn]
      calc B ^ Dp M * (‖Bv‖ / ‖gv‖) = B ^ Dp M * ‖Bv‖ * (1 / ‖gv‖) := by ring
        _ ≤ B ^ Dp M * (K * (M + 1)) * exp (cK M) := by gcongr; exact hBv M hM
        _ = K * (M + 1) * exp (Dp M * log B + cK M) := by
            rw [hbD, Real.exp_add]; ring
    · rw [hLabs]
      calc B ^ Dp M * ‖Lv‖ / ‖gv‖ = B ^ Dp M * ‖Lv‖ * (1 / ‖gv‖) := by ring
        _ ≤ B ^ Dp M * (K * ‖x‖ ^ E M) * exp (cK M) := by gcongr
        _ = K * exp (((Dp M : ℝ) - E M) * log B + cK M) := by
            rw [hbD, hxE]
            have : ((Dp M : ℝ) - E M) * log B + cK M =
                Dp M * log B + -(E M * log B) + cK M := by ring
            rw [this, Real.exp_add, Real.exp_add]; ring
    · rw [hLabs, le_div_iff₀ hgabs]
      calc exp (((Dp M : ℝ) - E M) * log B - cK M) / K * ‖gv‖
          ≤ exp (((Dp M : ℝ) - E M) * log B - cK M) / K * exp (cK M) := by
            gcongr
            rw [hgn, ← Real.exp_log (abs_pos.2 hgv0), Real.exp_le_exp]
            exact (le_abs_self _).trans hgvlog
        _ = B ^ Dp M * (‖x‖ ^ E M / K) := by
            rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
            rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
        _ ≤ B ^ Dp M * ‖Lv‖ := by gcongr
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
  have hlK : 0 ≤ log K := log_nonneg hK
  set c : ℝ := 2 * log K + log B
  classical
  set qS : ℕ → ℂ := fun M ↦ if h : 1 ≤ M then (perM M h).choose else 0
  set pS : ℕ → ℂ := fun M ↦ if h : 1 ≤ M then (perM M h).choose_spec.choose else 0
  have hspec : ∀ M (h : 1 ≤ M), qS M ∈ crit243_Zω ∧ pS M ∈ crit243_Zω ∧
      ‖qS M‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      ‖qS M * ξ - pS M‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ ‖qS M * ξ - pS M‖ := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perM M h).choose_spec.choose_spec
  have hQO : ∀ M, qS M ∈ crit243_Zω := fun M ↦ by
    by_cases h : 1 ≤ M
    · exact (hspec M h).1
    · simp only [qS, h, ↓reduceDIte]; exact crit243_Zω.zero_mem
  have hPO : ∀ M, pS M ∈ crit243_Zω := fun M ↦ by
    by_cases h : 1 ≤ M
    · exact (hspec M h).2.1
    · simp only [pS, h, ↓reduceDIte]; exact crit243_Zω.zero_mem
  set α : ℝ := d0 - c0
  set β : ℝ := e0 - d0 + c0
  have hα : 0 < α := by simp only [α]; linarith
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log B
  have hpow : ∀ (e : ℝ) (M : ℕ), B ^ (e * (M : ℝ) ^ 2) = exp (e * a M) := by
    intro e M
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; simp only [a]; ring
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
  have hdom : ∀ M : ℕ, 1 ≤ M → cK M + log (K * ((M : ℝ) + 1)) + log K ≤ err M * (M : ℝ) ^ 2 := by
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
  have hB1 : 1 < B := by linarith
  refine crit243_P328a1 crit243_Zω crit243_Zω_norm hB1 hα hβ hPO hQO ?_ ?_ ?_ ha₁ ha₂ hd₀
    ha₂0 hd₀0 hξ'
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (Dp M : ℝ) / (M : ℝ) ^ 2 + err M / log B) atTop
        (𝓝 (α + 0 / log B)) := hDpl.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, hq, -, -⟩ := hspec M hM
    have hkey := hmul M hM (Dp M) (err M)
    have hle : (Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    have hd := hdom M hM
    rw [hpow]
    calc ‖qS M‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) := hq
      _ = exp (log (K * (M + 1)) + (Dp M * log B + cK M)) := by
          rw [Real.exp_add (log _), Real.exp_log (by positivity)]
      _ ≤ exp ((Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + err M / log B)
        atTop (𝓝 (-β + 0 / log B)) := hDpE.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (err M)
    have hle : ((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2 ≤ -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hpow, neg_mul]
    calc ‖qS M * ξ - pS M‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) := hLu
      _ = exp (log K + (((Dp M : ℝ) - E M) * log B + cK M)) := by
          rw [Real.exp_add (log K), Real.exp_log hK0]
      _ ≤ exp (((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + -err M / log B)
        atTop (𝓝 (-β + -0 / log B)) := hDpE.add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (-err M)
    have hle : -((β + ε) * a M) ≤ ((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hpow, neg_mul]
    refine le_trans ?_ hLl
    calc exp (-((β + ε) * a M))
        ≤ exp (((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log K + (((Dp M : ℝ) - E M) * log B - cK M)) := by
          rw [Real.exp_le_exp]; linarith
      _ = exp (((Dp M : ℝ) - E M) * log B - cK M) / K := by
          rw [Real.exp_add (-log K), Real.exp_neg, Real.exp_log hK0]; ring

end MockTheta.V239
