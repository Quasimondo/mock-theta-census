module

public import MockTheta.N75HT188f
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 7: the window argument for `b < 0`

As `n75_h_main188`, with the blocks outside the window bounded by Lemma P167 of v174 on the region
`|V − v_c| ≥ ε/2`, where `H_odd ≤ k_c(v_c) − γ` (`n75_h_gap`, from the proof of Theorem 169 of
v174, under `(a − ½)c ≥ b²` and `|b|v_c < log 2`) (`n75_h_main188_neg`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.N55 MockTheta.K159

section Main

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e)) (hc : 0 < c)
  (hD : b ^ 2 < a * c) (hs : s = 1 ∨ s = -1) (hb : b < 0)
  (hab : (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c) {vc : ℝ} (hvc0 : 0 < vc)
  (hvc : c * vc = n60c_h vc) (hlog : |(b : ℝ)| * vc < Real.log 2)
include hN hζ ha had hce hc hD hs hb hab hvc0 hvc hlog

set_option maxHeartbeats 4000000 in
-- the window argument is one long chain of estimates
/-- The window argument for `b < 0`: for `0 < η ≤ 1` and small `t`, `|f − Ω⁺E_β| ≤ 4η|E_β|`
and `|E_β| ≥ (c₂/4)e^{k_c(v_c)/τ}`. -/
lemma n75_h_main188_neg : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c₂ / 4 * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
    ‖n75_h_f188 ζ s a b c d e t - n75_h_Omega188 N ζ s a b c d e vc * n75_d_Eb N ζ c e t‖ ≤
      4 * η * ‖n75_d_Eb N ζ c e t‖ := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  have hk0 : 0 ≤ n75_d_k c vc := n75_d_k_vc_nonneg hc' hvc0 hvc
  have hh : n74_b_hyp169 a b c := by
    refine Or.inr ⟨hb, hab, ?_⟩
    rw [← n75_h_vc_eq hc hvc]; exact hlog
  obtain ⟨c₂, hc₂, hcen⟩ := n75_d_beta180_central hN hζ hc hce hvc0
  refine ⟨c₂, hc₂, fun η hη hη1 ↦ ?_⟩
  obtain ⟨ε₀, t₀, hε₀, hε₀1, ht₀, hW⟩ := n75_h_W_approx_neg hN hζ ha had hc hs hb hvc0 hlog hη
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
  obtain ⟨γ, hγ, hgap⟩ := n75_h_gap hN ha hc hh hvc0 hvc (ε := ε / 2) (by positivity)
  set γ₁ := min γ 1 with hγ₁
  have hγ₁0 : 0 < γ₁ := lt_min hγ one_pos
  obtain ⟨CP, hCP, hP⟩ := n74_b_lemmaP167 (N := N) hN.pos hζ hs (Or.inl rfl) (b := b) d e ha hc
    hD (Or.inl rfl) (Or.inr rfl) one_pos
  set Ω := n75_h_Omega188 N ζ s a b c d e vc with hΩ
  set MW := ‖Ω‖ + 1 with hMW
  have hMW1 : 1 ≤ MW := by linarith [norm_nonneg Ω]
  set δ' := c * ε ^ 2 / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hev1 := (n75_d_tendsto_exp_div (2 * MW * Ao) (δ := δ' / N ^ 2) (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < η * c₂ / 8 by positivity))
  have hev2 := (n75_h_tendsto_exp_div4 CP (δ := γ₁ / N ^ 2) (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < η * c₂ / 8 by positivity))
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT (show (0 : ℝ) < min t₀ (ε / (2 * N ^ 2)) by
    positivity)] with t h1 h2 ht
  have ht0 : 0 < t := ht.1
  have htt₀ : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
  have hτε : (N : ℝ) ^ 2 * t ≤ ε / 2 := by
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
  obtain ⟨hsTn, -, hdec⟩ := n75_h_decomp_neg hN hζ ha had hce hc hD hs ht0 htt
  obtain ⟨Cu, -, hup⟩ := n75_h_Eb_upper hN hζ hc hce hvc0 hvc
  have hsB : Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k)) := (hup t ht0 htt).1.of_norm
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
  -- the blocks outside the window: `β`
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
  -- the blocks outside the window: Lemma P167
  set S' : Set (ℝ × ℝ) := {x | ε / 2 ≤ |x.2 - vc|} with hS'
  obtain ⟨-, hPb⟩ := hP S' (n75_d_k c vc - γ) (fun U V hU hV hUV ↦ hgap U V hU hV hUV) t ht0 htt
  have hsub : {p : ℕ × ℕ | p.2 / N ∉ S} ⊆
      {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S'} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    simp only [hS', Set.mem_setOf_eq]
    have h1 := hnotS _ hp
    have hn : p.2 = N * (p.2 / N) + p.2 % N := (Nat.div_add_mod _ _).symm
    have hj : ((p.2 % N : ℕ) : ℝ) < N := by exact_mod_cast Nat.mod_lt _ hN.pos
    have e1 : (N : ℝ) * ((p.2 : ℝ) * t) =
        ((p.2 / N : ℕ) : ℝ) * τ + N * ((p.2 % N : ℕ) : ℝ) * t := by
      conv_lhs => rw [hn]
      rw [hτ]; push_cast; ring
    have h2 : (N : ℝ) * ((p.2 % N : ℕ) : ℝ) * t ≤ ε / 2 := by
      have h3 : (N : ℝ) * ((p.2 % N : ℕ) : ℝ) ≤ N ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hj.le hNr.le
      have := mul_le_mul_of_nonneg_right h3 ht0.le
      linarith
    have h4 : 0 ≤ (N : ℝ) * ((p.2 % N : ℕ) : ℝ) * t := by positivity
    rw [e1]
    rcases le_or_gt 0 (((p.2 / N : ℕ) : ℝ) * τ - vc) with h5 | h5
    · rw [abs_of_nonneg h5] at h1
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h5] at h1
      rw [abs_of_neg (by linarith)]; linarith
  have hrest : ‖n75_h_f188 ζ s a b c d e t - ∑ k ∈ S, B k * W k‖ ≤ η * c₂ / 8 * Ek := by
    refine (hdec S).trans ?_
    have hle : ∑' p : ℕ × ℕ, {p : ℕ × ℕ | p.2 / N ∉ S}.indicator
        (fun p ↦ ‖n74_b_term ζ t s 1 a b c d e 1 (-1) p‖) p ≤
        ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S'}.indicator
          (fun p ↦ ‖n74_b_term ζ t s 1 a b c d e 1 (-1) p‖) p :=
      (hsTn.indicator _).tsum_le_tsum
        (fun p ↦ Set.indicator_le_indicator_apply_of_subset hsub (norm_nonneg _))
        (hsTn.indicator _)
    refine hle.trans (hPb.trans ?_)
    have hmax : max (n75_d_k c vc - γ) (-1) ≤ n75_d_k c vc - γ₁ := by
      refine max_le ?_ ?_
      · linarith [min_le_left γ 1]
      · linarith [min_le_right γ 1]
    have e1 : Real.exp ((n75_d_k c vc - γ₁) / (N ^ 2 * t)) =
        Real.exp (-(γ₁ / N ^ 2 / t)) * Ek := by
      rw [hEk, ← Real.exp_add]; congr 1; rw [hτ]; field_simp; ring
    calc CP / t ^ 4 * Real.exp (max (n75_d_k c vc - γ) (-1) / (N ^ 2 * t)) ≤
        CP / t ^ 4 * Real.exp ((n75_d_k c vc - γ₁) / (N ^ 2 * t)) := by
          gcongr
      _ = CP / t ^ 4 * Real.exp (-(γ₁ / N ^ 2 / t)) * Ek := by rw [e1]; ring
      _ ≤ η * c₂ / 8 * Ek := mul_le_mul_of_nonneg_right h2.le (by positivity)
  -- the smallness of `Eo` in terms of `Ek`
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
  have hfE : n75_h_f188 ζ s a b c d e t - Ω * n75_d_Eb N ζ c e t =
      (n75_h_f188 ζ s a b c d e t - ∑ k ∈ S, B k * W k) + ∑ k ∈ S, B k * (W k - Ω) -
        Ω * ∑' k, gB k := by
    rw [hE, Finset.sum_congr rfl fun k _ ↦ mul_sub (B k) (W k) Ω, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  have hFS : ‖∑ k ∈ S, B k * (W k - Ω)‖ ≤ η * Swin := by
    refine (norm_sum_le _ _).trans ?_
    rw [hSwin, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_mul]
    obtain ⟨-, hkε⟩ := Finset.mem_filter.1 hk
    have := hW t ht0 htt₀ k (hkε.trans hεε₀)
    calc ‖B k‖ * ‖W k - Ω‖ ≤ ‖B k‖ * η := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  have hΩg : ‖Ω * ∑' k, gB k‖ ≤ η * c₂ / 8 * Ek := by
    rw [norm_mul]
    have h1 := hEoEk.2
    have : ‖Ω‖ * ‖∑' k, gB k‖ ≤ MW * (Eo * (2 / t)) :=
      mul_le_mul (by linarith) hO1 (norm_nonneg _) (by linarith)
    linarith
  rw [hfE]
  have hSwin_le : Swin ≤ 2 * (‖n75_d_Eb N ζ c e t‖ + Eo * (2 / t)) := by
    linarith
  calc ‖(n75_h_f188 ζ s a b c d e t - ∑ k ∈ S, B k * W k) + ∑ k ∈ S, B k * (W k - Ω) -
        Ω * ∑' k, gB k‖ ≤ ‖n75_h_f188 ζ s a b c d e t - ∑ k ∈ S, B k * W k‖ +
        ‖∑ k ∈ S, B k * (W k - Ω)‖ + ‖Ω * ∑' k, gB k‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ η * c₂ / 8 * Ek + η * Swin + η * c₂ / 8 * Ek := by gcongr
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
        have h5 := mul_le_mul_of_nonneg_left hSwin_le hη.le
        rw [e1]
        have := mul_nonneg hη.le hX0
        nlinarith

end Main

end MockTheta.N75
