module

public import MockTheta.N75HT188b
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 3: the window argument (case `b ≥ 0`)

As in `N75.n75_d_main180`: in the window `|kN²t − v_c| ≤ ε` the phases of the `β_{Nk}` stay
within `1/2` of each other and `W_k → Ω⁺(ζ)`; outside, the terms are smaller by
`e^{−cε²/(4N²t)}`. Hence `|f − Ω⁺E_β| ≤ 4η|E_β|` and `|E_β| ≥ (c₂/4)e^{k_c(v_c)/(N²t)}` for small
`t` (`n75_h_main188`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

section Main

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e)) (hc : 0 < c)
  (hs : s = 1 ∨ s = -1) (hb : 0 ≤ b) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
include hN hζ ha had hce hc hs hb hvc0 hvc

set_option maxHeartbeats 4000000 in
-- the window argument is one long chain of estimates
/-- The window argument: for `0 < η ≤ 1` and small `t`, `|f − Ω⁺E_β| ≤ 4η|E_β|` and
`|E_β| ≥ (c₂/4)e^{k_c(v_c)/τ}`. -/
lemma n75_h_main188 : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c₂ / 4 * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
    ‖n75_h_f188 ζ s a b c d e t - n75_h_Omega188 N ζ s a b c d e vc * n75_d_Eb N ζ c e t‖ ≤
      4 * η * ‖n75_d_Eb N ζ c e t‖ := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  have hk0 : 0 ≤ n75_d_k c vc := n75_d_k_vc_nonneg hc' hvc0 hvc
  obtain ⟨c₂, hc₂, hcen⟩ := n75_d_beta180_central hN hζ hc hce hvc0
  refine ⟨c₂, hc₂, fun η hη hη1 ↦ ?_⟩
  obtain ⟨A, CI, hA, hCI, hblk⟩ := n75_h_f188_blocks hN hζ ha had hce hc hs hb hvc0 hvc
  obtain ⟨ε₀, t₀, hε₀, hε₀1, ht₀, hW⟩ := n75_h_W_approx hN hζ ha had hc hs hb hvc0 hη
    (e := e)
  set ε := min ε₀ (1 / 2 ^ (N + 3)) with hεdef
  have hε : 0 < ε := by positivity
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε2 : 2 ^ (N + 2) * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / 2 ^ (N + 3) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [pow_succ] at h1
    linarith
  obtain ⟨Ao, hAo, hout⟩ := n75_d_beta180_out hN hζ hc hce hvc0 hvc hε 0
  set Ω := n75_h_Omega188 N ζ s a b c d e vc with hΩ
  set Rs := n75_d_Rs N c e with hRs
  have hRs0 : 0 ≤ Rs := n75_d_Rs_nonneg N c e
  set MW := Rs * CI + ‖Ω‖ + 1 with hMW
  have hMW1 : 1 ≤ MW := by have : 0 ≤ Rs * CI := by positivity
                           linarith [norm_nonneg Ω]
  set δ' := c * ε ^ 2 / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hev1 := (n75_d_tendsto_exp_div (2 * MW * Ao) (δ := δ' / N ^ 2) (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < η * c₂ / 8 by positivity))
  filter_upwards [hev1, Ioo_mem_nhdsGT (show (0 : ℝ) < min t₀ (ε / N ^ 2) by positivity)]
    with t h1 ht
  have ht0 : 0 < t := ht.1
  have htt₀ : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
  have hτε : (N : ℝ) ^ 2 * t ≤ ε := by
    have := ht.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτ1 : (N : ℝ) ^ 2 * t ≤ 1 := by
    have : ε ≤ 1 / 2 := hεε₀.trans hε₀1
    linarith
  have htt : t ≤ 1 := by nlinarith
  set τ : ℝ := N ^ 2 * t with hτ
  have hτ0 : 0 < τ := by positivity
  set Ek := Real.exp (n75_d_k c vc / τ) with hEk
  have hEk1 : 1 ≤ Ek := Real.one_le_exp (div_nonneg hk0 hτ0.le)
  obtain ⟨-, hWb0, -, -, hsB, hsW, hf⟩ := hblk t ht0 hτ1
  obtain ⟨hg, hg2⟩ := n75_d_geom ht0 htt
  set B : ℕ → ℂ := fun k ↦ n75_d_beta180 ζ c e t (N * k) with hB
  set W : ℕ → ℂ := fun k ↦ n75_h_W188 N ζ s a b c d e t k with hWdef
  -- the window
  set K := ⌊(vc + 1) / τ⌋₊ + 1 with hK
  set S := (Finset.range K).filter (fun k : ℕ ↦ |((k : ℕ) : ℝ) * τ - vc| ≤ ε) with hS
  have hnotS : ∀ k : ℕ, k ∉ S → ε < |(k : ℝ) * τ - vc| := by
    intro k hk
    by_contra h
    push Not at h
    refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h⟩)
    have h1 : (k : ℝ) * τ ≤ vc + 1 := by
      have := (le_abs_self _).trans h
      have : ε ≤ 1 := by linarith [hεε₀.trans hε₀1]
      linarith
    have h2 : (k : ℝ) ≤ (vc + 1) / τ := by rw [le_div_iff₀ hτ0]; exact h1
    have h3 := Nat.floor_le_floor (R := ℝ) h2
    rw [Nat.floor_natCast] at h3
    omega
  -- the bound outside the window
  have hNk : ∀ k : ℕ, (N : ℝ) * (((N * k : ℕ) : ℝ) * t) = k * τ := fun k ↦ by
    rw [hτ]; push_cast; ring
  have hgeo_le : ∀ k : ℕ, Real.exp (-t) ^ (N * k) ≤ Real.exp (-t) ^ k := fun k ↦
    pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
      (Nat.le_mul_of_pos_left k hN.pos)
  have hBout : ∀ k : ℕ, k ∉ S → ‖B k‖ ≤
      Ao * Real.exp ((n75_d_k c vc - δ') / τ) * Real.exp (-t) ^ k := by
    intro k hk
    have h := hout t ht0 htt (N * k) (by rw [hNk]; exact (hnotS k hk).le)
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hgeo_le k) (by positivity))
  set Eo := Ao * Real.exp ((n75_d_k c vc - δ') / τ) with hEo
  have hEo0 : 0 ≤ Eo := by positivity
  have hWb : ∀ k : ℕ, ‖W k‖ + ‖Ω‖ ≤ MW := by
    intro k
    have := hWb0 k
    rw [hMW]; simp only [hWdef]; linarith
  -- the splits
  have hsplitE := n75_d_tsum_split hsB S
  set gB : ℕ → ℂ := fun k ↦ if k ∈ S then 0 else B k with hgB
  have hgBb : ∀ k, ‖gB k‖ ≤ Eo * Real.exp (-t) ^ k := by
    intro k
    simp only [hgB]
    split_ifs with hk
    · rw [norm_zero]; positivity
    · exact hBout k hk
  have hO1 : ‖∑' k, gB k‖ ≤ Eo * (2 / t) := by
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (hg.mul_left Eo) hgBb).norm).trans ?_
    refine ((Summable.of_norm_bounded (hg.mul_left Eo) hgBb).norm.tsum_le_tsum hgBb
      (hg.mul_left Eo)).trans ?_
    rw [tsum_mul_left]; gcongr
  set F : ℕ → ℂ := fun k ↦ B k * (W k - Ω) with hF
  have hsF : Summable F := (hsW.sub (hsB.mul_right Ω)).congr fun k ↦ by rw [hF]; ring
  have hsplitF := n75_d_tsum_split hsF S
  set gF : ℕ → ℂ := fun k ↦ if k ∈ S then 0 else F k with hgF
  have hgFb : ∀ k, ‖gF k‖ ≤ MW * Eo * Real.exp (-t) ^ k := by
    intro k
    simp only [hgF]
    split_ifs with hk
    · rw [norm_zero]; positivity
    · rw [hF, norm_mul]
      have h1 : ‖W k - Ω‖ ≤ MW := (norm_sub_le _ _).trans (hWb k)
      calc ‖B k‖ * ‖W k - Ω‖ ≤ ‖B k‖ * MW := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = MW * ‖B k‖ := by ring
        _ ≤ MW * (Eo * Real.exp (-t) ^ k) := mul_le_mul_of_nonneg_left (hBout k hk) (by linarith)
        _ = _ := by ring
  have hO2 : ‖∑' k, gF k‖ ≤ MW * Eo * (2 / t) := by
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (hg.mul_left _) hgFb).norm).trans ?_
    refine ((Summable.of_norm_bounded (hg.mul_left _) hgFb).norm.tsum_le_tsum hgFb
      (hg.mul_left _)).trans ?_
    rw [tsum_mul_left]; gcongr
  -- the smallness in terms of `Ek`
  have hEoEk : Eo * (2 / t) ≤ η * c₂ / 8 * Ek ∧ MW * Eo * (2 / t) ≤ η * c₂ / 8 * Ek := by
    have e1 : Eo = Ao * Ek * Real.exp (-(δ' / N ^ 2 / t)) := by
      rw [hEo, hEk, mul_assoc, ← Real.exp_add]
      congr 2
      rw [hτ]; field_simp; ring
    have h1' : 2 * MW * Ao / t ^ 2 * Real.exp (-(δ' / N ^ 2 / t)) < η * c₂ / 8 := h1
    have h3 : MW * Eo * (2 / t) ≤ η * c₂ / 8 * Ek := by
      rw [e1]
      have : MW * (Ao * Ek * Real.exp (-(δ' / N ^ 2 / t))) * (2 / t) ≤
          2 * MW * Ao / t ^ 2 * Real.exp (-(δ' / N ^ 2 / t)) * Ek := by
        have hx : 0 ≤ MW * Ao * Ek * Real.exp (-(δ' / N ^ 2 / t)) := by positivity
        have : 2 / t ≤ 2 / t ^ 2 := by
          rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
        calc MW * (Ao * Ek * Real.exp (-(δ' / N ^ 2 / t))) * (2 / t) =
            (MW * Ao * Ek * Real.exp (-(δ' / N ^ 2 / t))) * (2 / t) := by ring
          _ ≤ (MW * Ao * Ek * Real.exp (-(δ' / N ^ 2 / t))) * (2 / t ^ 2) := by gcongr
          _ = _ := by ring
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right h1'.le (by positivity)
    refine ⟨le_trans ?_ h3, h3⟩
    have : 0 ≤ Eo * (2 / t) := by positivity
    nlinarith
  -- the window: phases
  set k₀ := ⌈(vc - ε) / τ⌉₊ with hk₀
  have hB0 : ∀ k, B k ≠ 0 := fun k ↦ n75_d_beta180_ne hN hζ c e ht0 (N * k)
  set u₀ := n75_d_unit (B k₀) with hu₀
  have hu₀1 : ‖u₀‖ = 1 := n75_d_norm_unit (hB0 k₀)
  have hphase : ∀ k ∈ S, ‖B k - ‖B k‖ * u₀‖ ≤ ‖B k‖ / 2 := by
    intro k hk
    obtain ⟨-, hkε⟩ := Finset.mem_filter.1 hk
    have hk1 : (vc - ε) / τ ≤ k := by
      rw [div_le_iff₀ hτ0]; linarith [neg_abs_le ((k : ℝ) * τ - vc)]
    have hkk₀ : k₀ ≤ k := Nat.ceil_le.2 hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk₀
    have hk₀1 : (vc - ε) / τ ≤ k₀ := Nat.le_ceil _
    have hmτ : (m : ℝ) * τ ≤ 2 * ε := by
      rw [div_le_iff₀ hτ0] at hk₀1
      have := (le_abs_self _).trans hkε
      push_cast at this
      nlinarith
    have hd := n75_d_phase_drift hN hζ hce ht0 k₀ m
    rw [n75_d_sub_unit]
    have hdr : ‖n75_d_unit (B (k₀ + m)) - u₀‖ ≤ 1 / 2 := by
      refine hd.trans ?_
      have : (m : ℝ) * (2 ^ (N + 1) * N ^ 2 * t) = 2 ^ (N + 1) * (m * τ) := by rw [hτ]; ring
      rw [this]
      calc (2 : ℝ) ^ (N + 1) * (m * τ) ≤ 2 ^ (N + 1) * (2 * ε) := by gcongr
        _ = 2 ^ (N + 2) * ε := by rw [pow_succ 2 (N + 1)]; ring
        _ ≤ 1 / 2 := hε2
    calc ‖B (k₀ + m)‖ * ‖n75_d_unit (B (k₀ + m)) - u₀‖ ≤ ‖B (k₀ + m)‖ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdr (norm_nonneg _)
      _ = _ := by ring
  have hwin := n75_d_window_core hu₀1 hphase
  set Swin := ∑ k ∈ S, ‖B k‖ with hSwin
  -- the central block is in the window
  set kc := ⌊vc / τ⌋₊ with hkc
  have hkcS : kc ∈ S := by
    have hk1 : (kc : ℝ) * τ ≤ vc := by
      have := Nat.floor_le (div_nonneg hvc0.le hτ0.le)
      rw [← hkc, le_div_iff₀ hτ0] at this; exact this
    have hk2 : vc < (kc + 1) * τ := by
      have := Nat.lt_floor_add_one (vc / τ)
      rw [← hkc, div_lt_iff₀ hτ0] at this; exact this
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · have h2 : (kc : ℝ) ≤ (vc + 1) / τ := by rw [le_div_iff₀ hτ0]; linarith
      have h3 := Nat.floor_le_floor (R := ℝ) h2
      rw [Nat.floor_natCast] at h3
      omega
    · rw [abs_le]; constructor <;> nlinarith
  have hSwin_ge : c₂ * Ek ≤ Swin :=
    (hcen t ht0).trans (Finset.single_le_sum (f := fun k ↦ ‖B k‖)
      (fun _ _ ↦ norm_nonneg _) hkcS)
  -- `E_β`
  have hE : n75_d_Eb N ζ c e t = ∑ k ∈ S, B k + ∑' k, gB k := hsplitE
  have hSB : ‖∑ k ∈ S, B k‖ ≤ ‖n75_d_Eb N ζ c e t‖ + ‖∑' k, gB k‖ := by
    rw [hE]
    have := norm_sub_le (∑ k ∈ S, B k + ∑' k, gB k) (∑' k, gB k)
    rwa [add_sub_cancel_right] at this
  have hEge : Swin / 2 - Eo * (2 / t) ≤ ‖n75_d_Eb N ζ c e t‖ := by
    linarith
  have hElow : c₂ / 4 * Ek ≤ ‖n75_d_Eb N ζ c e t‖ := by
    have h1 := hEoEk.1
    have h2 : η * c₂ / 8 * Ek ≤ c₂ / 8 * Ek := by
      have := mul_le_mul_of_nonneg_right hη1 (by positivity : (0 : ℝ) ≤ c₂ / 8 * Ek)
      linarith
    have h0 : 0 ≤ c₂ * Ek := by positivity
    have h3 : c₂ / 4 * Ek ≤ c₂ * Ek / 2 - c₂ / 8 * Ek := by linarith
    have h4 : c₂ * Ek / 2 ≤ Swin / 2 := by linarith [hSwin_ge]
    linarith [hEge, h1, h2, h3, h4]
  refine ⟨hElow, ?_⟩
  -- `f − Ω E_β`
  have h1F : ∑' k, F k = ∑' k, n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k -
      Ω * ∑' k, n75_d_beta180 ζ c e t (N * k) := by
    have := (hsW.hasSum.sub (hsB.hasSum.mul_left Ω)).tsum_eq
    refine (tsum_congr fun k ↦ ?_).trans this
    simp only [hF, hB, hWdef]
    ring
  have hfE : n75_h_f188 ζ s a b c d e t - Ω * n75_d_Eb N ζ c e t = ∑' k, F k := by
    rw [hf, h1F, n75_d_Eb]
  have hFS : ‖∑ k ∈ S, F k‖ ≤ η * Swin := by
    refine (norm_sum_le _ _).trans ?_
    rw [hSwin, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hF, norm_mul]
    obtain ⟨-, hkε⟩ := Finset.mem_filter.1 hk
    have := hW t ht0 htt₀ k (hkε.trans hεε₀)
    calc ‖B k‖ * ‖W k - Ω‖ ≤ ‖B k‖ * η := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  rw [hfE, hsplitF]
  have hSwin_le : Swin ≤ 2 * (‖n75_d_Eb N ζ c e t‖ + Eo * (2 / t)) := by
    linarith
  calc ‖∑ k ∈ S, F k + ∑' k, gF k‖ ≤ ‖∑ k ∈ S, F k‖ + ‖∑' k, gF k‖ := norm_add_le _ _
    _ ≤ η * Swin + MW * Eo * (2 / t) := by gcongr
    _ ≤ η * (2 * (‖n75_d_Eb N ζ c e t‖ + Eo * (2 / t))) + η * c₂ / 8 * Ek := by
        have := hEoEk.2
        have := mul_le_mul_of_nonneg_left hSwin_le hη.le
        linarith
    _ ≤ 4 * η * ‖n75_d_Eb N ζ c e t‖ := by
        have h1 := hEoEk.1
        set X := c₂ * Ek with hX
        have hX0 : 0 ≤ X := by positivity
        have hA1 : η * (2 * (Eo * (2 / t))) ≤ η * X / 4 := by
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * η)
          have h3 : 2 * η * (η * c₂ / 8 * Ek) ≤ η * X / 4 := by
            have := mul_le_mul_of_nonneg_right hη1 (by positivity : (0 : ℝ) ≤ η * X / 4)
            rw [hX]; nlinarith
          linarith
        have hA2 : η * X / 2 ≤ 2 * η * ‖n75_d_Eb N ζ c e t‖ := by
          have := mul_le_mul_of_nonneg_left hElow (by positivity : (0 : ℝ) ≤ 2 * η)
          rw [hX]; linarith
        have e1 : η * c₂ / 8 * Ek = η * X / 8 := by rw [hX]; ring
        rw [e1, show η * (2 * (‖n75_d_Eb N ζ c e t‖ + Eo * (2 / t))) =
          2 * η * ‖n75_d_Eb N ζ c e t‖ + η * (2 * (Eo * (2 / t))) by ring]
        have := mul_nonneg hη.le hX0
        linarith

end Main

end MockTheta.N75
