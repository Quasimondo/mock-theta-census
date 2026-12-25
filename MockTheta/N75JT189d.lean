module

public import MockTheta.N75JT189c
import Mathlib.Tactic

/-!
# v181 Theorem 189, part 4: the window argument

For an interior maximiser `(U*, V*)` and every `η ∈ (0, 1]` there are `t₀, c₀ > 0` with
`|f − Ξ⁺(ζ)E_τ| ≤ η|E_τ|` and `|E_τ| ≥ c₀e^{μ/(N²t)}` for `0 < t < t₀` (`n75_j_window`): in the
window `|N²kt − U*| ≤ ε`, `|N²lt − V*| ≤ ε` the block sums are `τ_{Nk,Nl}·W(y₁, y₂, t)` with
`W` within `η/8` of `Ξ⁺`, and the phases of the `τ_{Nk,Nl}` are aligned; the blocks outside the
window consist of terms with `|U − U*| ≥ ε/2` or `|V − V*| ≥ ε/2`, whose sum is at most
`(C/t)e^{(μ − λε²/4)/(N²t)}` (`n75_j_term_gauss`), small against the largest term
`c₁e^{μ/(N²t)}` (`n75_j_central`).
-/

@[expose] public section

open Finset Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.K159

/-- On the region outside, `|(U, V) − (U*, V*)|² ≥ ε²/4`. -/
lemma n75_j_Sout_sq {U₀ V₀ ε U V : ℝ} (hε : 0 < ε) (hS : (U, V) ∈ n74_b_Sout U₀ V₀ ε) :
    ε ^ 2 / 4 ≤ (U - U₀) ^ 2 + (V - V₀) ^ 2 := by
  rcases hS with h' | h'
  · have : (ε / 2) ^ 2 ≤ |U - U₀| ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (V - V₀)]
  · have : (ε / 2) ^ 2 ≤ |V - V₀| ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (U - U₀)]

set_option maxHeartbeats 1600000 in
/-- **The window argument.** -/
theorem n75_j_window {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e))
    (hU : 0 < (n75_j_pstar a b c).1) (hV : 0 < (n75_j_pstar a b c).2) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ t₀ c₀ : ℝ, 0 < t₀ ∧ 0 < c₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n75_j_f ζ t a b c d e - n75_j_Xi N ζ a b c d e * n75_j_Et N ζ t a b c d e‖ ≤
          η * ‖n75_j_Et N ζ t a b c d e‖ ∧
        c₀ * Real.exp (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 /
          ((N : ℝ) ^ 2 * t)) ≤ ‖n75_j_Et N ζ t a b c d e‖ := by
  classical
  have hN0 : 0 < N := hN.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN0.ne'
  set Nr : ℝ := (N : ℝ) with hNr
  have hNr0 : 0 < Nr := by rw [hNr]; exact_mod_cast hN0
  have hN1 : 1 ≤ Nr := by rw [hNr]; exact_mod_cast hN0
  set U₀ := (n75_j_pstar a b c).1 with hU₀def
  set V₀ := (n75_j_pstar a b c).2 with hV₀def
  set μ := n75_j_H a b c U₀ V₀ with hμ
  set Ξ := n75_j_Xi N ζ a b c d e with hΞ
  set lam := n74_b_lam a b c with hlam
  have hl : 0 < lam := n74_b_lam_pos ha hc hb
  -- continuity
  have hcont := n75_j_W_cont hζ0 N a b c d e (x₁ := n75_j_x1 N a b c) (x₂ := n75_j_x2 N a b c)
    (Real.exp_pos _) (Real.exp_pos _)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδc⟩ := hcont (η / 8) (by positivity)
  have hBL : n75_j_W N ζ a b c d e (n75_j_x1 N a b c, n75_j_x2 N a b c, 0) = Ξ :=
    n75_j_W_zero N ζ a b c d e
  -- the window size
  set ε := min (min (U₀ / 2) (V₀ / 2)) (min (δ / 2) (1 / 2 ^ (N + 4))) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεN : 2 ^ (N + 4) * ε ≤ 1 := by
    have : ε ≤ 1 / 2 ^ (N + 4) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the constants
  set Lc := ‖Ξ‖ + 1 with hLc
  have hLc1 : 1 ≤ Lc := by rw [hLc]; linarith [norm_nonneg Ξ]
  obtain ⟨Cg, hCg, hgauss⟩ := n75_j_term_gauss hN hζ ha hc hb had hce
  obtain ⟨c₁, hc₁, hcen⟩ := n75_j_central hN hζ ha hc hb had hce hU hV
  set κ := lam * (ε ^ 2 / 4) with hκ
  have hκ0 : 0 < κ := by positivity
  set C := Lc * Cg with hC
  have hC0 : 0 < C := by positivity
  -- the range of t
  set m₀ := min 1 (min (U₀ / 2) (V₀ / 2)) with hm₀
  have hm₀0 : 0 < m₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  set t₃ := η * c₁ * κ ^ 7 / (8 * 5040 * C * Nr ^ 14) with ht₃
  have ht₃0 : 0 < t₃ := by positivity
  set t₀ := min (min 1 (ε / (2 * Nr ^ 2))) (min (δ / 2) (min (m₀ / Nr ^ 2) t₃)) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (lt_min one_pos (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) ht₃0))
  refine ⟨t₀, 3 / 8 * c₁, ht₀0, by positivity, fun t ht htt₀ ↦ ?_⟩
  have ht1 : t ≤ 1 := (htt₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have htε : t ≤ ε / (2 * Nr ^ 2) := (htt₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htδ : t < δ / 2 := htt₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htm : t ≤ m₀ / Nr ^ 2 := (htt₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))).le
  have ht3 : t ≤ t₃ := (htt₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))).le
  have hNt : Nr * Nr * t ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at htε; nlinarith
  have hNtm : Nr ^ 2 * t ≤ m₀ := by rw [le_div_iff₀ (by positivity)] at htm; linarith
  -- the sums
  set term := fun p : ℕ × ℕ ↦ n75_j_term ζ t a b c d e p with hterm
  set τ := fun p : ℕ × ℕ ↦ n75_j_term ζ t a b c d e (N * p.1, N * p.2) with hτ
  obtain ⟨hsall, -⟩ := hgauss t ht ht1 univ 0 (fun U V _ _ _ ↦ by positivity)
  have hsn : Summable (fun p ↦ ‖term p‖) := by
    exact hsall.congr fun p ↦ Set.indicator_of_mem (by simp) _
  have hs1 : Summable term := hsn.of_norm
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (N * p.1, N * p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hN0 hpq.1) (Nat.eq_of_mul_eq_mul_left hN0 hpq.2)
  have hsτ : Summable τ := hs1.comp_injective hinj
  set G := fun p : ℕ × ℕ ↦ ∑ r ∈ range N, ∑ ν ∈ range N,
    term (N * p.1 + r, N * p.2 + ν) with hG
  have hGs : HasSum G (n75_j_f ζ t a b c d e) := n74_b_hasSum_blocks2 hs1 hN0
  have hGτ : ∀ p, G p = τ p * n75_j_W N ζ a b c d e (n75_j_y N t p.1, n75_j_y N t p.2, t) := by
    intro p
    simp only [hG, hτ, hterm, n75_j_W, mul_sum]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun ν _ ↦ ?_
    exact n75_j_term_block hN0 hζ had hce t p.1 p.2 r ν
  set g := fun p ↦ G p - Ξ * τ p with hg
  have hgs : HasSum g (n75_j_f ζ t a b c d e - Ξ * n75_j_Et N ζ t a b c d e) :=
    hGs.sub (hsτ.hasSum.mul_left Ξ)
  -- the window as a finset
  set B := ⌊(U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t)⌋₊ + 1 with hB
  set W := ((range B) ×ˢ (range B)).filter (n75_j_inW N U₀ V₀ ε t) with hW
  have hmemW : ∀ p, p ∈ W ↔ n75_j_inW N U₀ V₀ ε t p := by
    intro p
    simp only [hW, mem_filter, mem_product, Finset.mem_range, and_iff_right_iff_imp]
    intro hp
    have hpos : 0 < Nr ^ 2 * t := by positivity
    have hlt : ∀ X : ℝ, ∀ n : ℕ, 0 ≤ X → X ≤ U₀ + V₀ → |Nr ^ 2 * n * t - X| ≤ ε → n < B := by
      intro X n hX0 hX hn
      have h1 : Nr ^ 2 * n * t ≤ U₀ + V₀ + 2 * ε := by
        have := (abs_le.1 hn).2; linarith
      have h2 : (n : ℝ) ≤ (U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t) := by
        rw [le_div_iff₀ hpos]; linarith
      have h3 := Nat.lt_floor_add_one ((U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t))
      rw [hB]; exact_mod_cast h2.trans_lt h3
    exact ⟨hlt U₀ p.1 hU.le (by linarith) hp.1, hlt V₀ p.2 hV.le (by linarith) hp.2⟩
  -- the remainders
  set Sout := n74_b_Sout U₀ V₀ ε with hSout
  obtain ⟨hsO, hleO⟩ := hgauss t ht ht1 Sout (ε ^ 2 / 4) fun U V _ _ hS ↦ n75_j_Sout_sq hε hS
  set h₁ : ℕ × ℕ → ℝ := fun p ↦ {p : ℕ × ℕ | (Nr * (p.1 * t), Nr * (p.2 * t)) ∈ Sout}.indicator
    (fun p ↦ ‖term p‖) p with hh₁
  have hh₁0 : ∀ p, 0 ≤ h₁ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
  set R₁ : ℕ × ℕ → ℝ := fun p ↦ ∑ r ∈ range N, ∑ ν ∈ range N, h₁ (N * p.1 + r, N * p.2 + ν)
  have hR₁ : HasSum R₁ (∑' p, h₁ p) := n74_b_hasSum_blocks2 hsO hN0
  set R : ℕ × ℕ → ℝ := {p | ¬ n75_j_inW N U₀ V₀ ε t p}.indicator
    (fun p ↦ Lc * ∑ r ∈ range N, ∑ ν ∈ range N, ‖term (N * p.1 + r, N * p.2 + ν)‖) with hRdef
  have hR0 : ∀ p, 0 ≤ R p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hRle : ∀ p, R p ≤ Lc * R₁ p := by
    intro p
    have hR10 : 0 ≤ R₁ p := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hh₁0 _
    by_cases hWp : n75_j_inW N U₀ V₀ ε t p
    · simp only [hRdef]
      rw [Set.indicator_of_notMem (by simpa using hWp)]
      positivity
    · simp only [hRdef]
      rw [Set.indicator_of_mem (by simpa using hWp)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦ sum_le_sum fun ν hν ↦ ?_)
        (by linarith)
      have hr' : (r : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast (Finset.mem_range.1 hr).le
      have hν' : (ν : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast (Finset.mem_range.1 hν).le
      have hout : (Nr * (((N * p.1 + r : ℕ) : ℝ) * t), Nr * (((N * p.2 + ν : ℕ) : ℝ) * t)) ∈
          Sout := by
        simp only [n75_j_inW, not_and_or, not_le] at hWp
        push_cast
        rcases hWp with hWp | hWp
        · exact Or.inl (n74_b_mem_Sout hNr0.le ht.le hNt hr' hWp)
        · exact Or.inr (n74_b_mem_Sout hNr0.le ht.le hNt hν' hWp)
      simp only [h₁]
      rw [Set.indicator_of_mem (by exact hout)]
  have hRs : Summable R :=
    Summable.of_nonneg_of_le hR0 hRle (hR₁.summable.mul_left Lc)
  have hTle : ∑' p, R p ≤ Lc * (Cg / t * Real.exp ((μ - lam * (ε ^ 2 / 4)) / (Nr ^ 2 * t))) := by
    calc ∑' p, R p ≤ ∑' p, Lc * R₁ p := hRs.tsum_le_tsum hRle (hR₁.summable.mul_left Lc)
      _ = Lc * ∑' p, h₁ p := by rw [tsum_mul_left, hR₁.tsum_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hleO (by linarith)
  have hτle : ∀ p, ‖τ p‖ ≤ ∑ r ∈ range N, ∑ ν ∈ range N, ‖term (N * p.1 + r, N * p.2 + ν)‖ := by
    intro p
    have h0 : (0 : ℕ) ∈ range N := Finset.mem_range.2 hN0
    have := single_le_sum (f := fun ν ↦ ‖term (N * p.1 + 0, N * p.2 + ν)‖)
      (fun _ _ ↦ norm_nonneg _) h0
    have := this.trans (single_le_sum (f := fun r ↦ ∑ ν ∈ range N,
      ‖term (N * p.1 + r, N * p.2 + ν)‖) (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) h0)
    simpa [hτ, hterm] using this
  have hRout : ∀ p ∉ W, R p =
      Lc * ∑ r ∈ range N, ∑ ν ∈ range N, ‖term (N * p.1 + r, N * p.2 + ν)‖ := by
    intro p hp
    rw [hmemW] at hp
    simp only [hRdef]
    rw [Set.indicator_of_mem (by simpa using hp)]
  have hGle : ∀ p, ‖G p‖ ≤
      ∑ r ∈ range N, ∑ ν ∈ range N, ‖term (N * p.1 + r, N * p.2 + ν)‖ :=
    fun p ↦ (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  have hsplit1 := n74_b_split hgs W hRs hR0 fun p hp ↦ by
    rw [hRout p hp]
    calc ‖g p‖ ≤ ‖G p‖ + ‖Ξ‖ * ‖τ p‖ := by
          simp only [hg]; exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ _ := by
          have := hGle p
          have := mul_le_mul_of_nonneg_left (hτle p) (norm_nonneg Ξ)
          rw [hLc]; linarith
  have hsplit2 := n74_b_split hsτ.hasSum W hRs hR0 fun p hp ↦ by
    rw [hRout p hp]
    have h3 : 0 ≤ ∑ r ∈ range N, ∑ ν ∈ range N, ‖term (N * p.1 + r, N * p.2 + ν)‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    exact (hτle p).trans (le_mul_of_one_le_left h3 hLc1)
  set T := ∑' p, R p with hT
  set S := ∑ p ∈ W, ‖τ p‖ with hS
  -- inside the window
  have hin : ∀ p ∈ W, ‖g p‖ ≤ η / 8 * ‖τ p‖ := by
    intro p hp
    rw [hmemW] at hp
    have hy : ∀ (n : ℕ) (X : ℝ), 0 ≤ X → |Nr ^ 2 * n * t - X| ≤ ε →
        dist (n75_j_y N t n) (Real.exp (-(X / Nr))) < δ := by
      intro n X hX hn
      rw [Real.dist_eq, n75_j_y]
      refine (n74_b_abs_exp_sub (by positivity) (by positivity)).trans_lt ?_
      have e : ((N * n : ℕ) : ℝ) * t - X / Nr = (Nr ^ 2 * n * t - X) / Nr := by
        rw [hNr]; push_cast; field_simp
      rw [e, abs_div, abs_of_pos hNr0, div_lt_iff₀ hNr0]
      nlinarith
    have hd : dist (n75_j_y N t p.1, n75_j_y N t p.2, t)
        (n75_j_x1 N a b c, n75_j_x2 N a b c, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt (hy p.1 U₀ hU.le hp.1) (max_lt (hy p.2 V₀ hV.le hp.2) ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith
    have := hδc hd
    rw [hBL, dist_eq_norm] at this
    simp only [hg]
    rw [hGτ p, show ∀ x y z : ℂ, x * y - z * x = x * (y - z) from fun x y z ↦ by ring,
      norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
  have hgW : ‖∑ p ∈ W, g p‖ ≤ η / 8 * S := by
    rw [hS, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hin)
  -- the phases
  obtain ⟨v, hv, hvp⟩ := n75_j_phase2 hN hζ (b := b) had hce (U₀ := U₀) (V₀ := V₀) ht hεN
  have hal : S / 2 ≤ ‖∑ p ∈ W, τ p‖ :=
    n74_b_a_aligned_sum W τ hv fun p hp hne ↦ hvp p ((hmemW p).1 hp) hne
  -- the largest block
  set bs : ℕ × ℕ := (⌊U₀ / (Nr ^ 2 * t)⌋₊, ⌊V₀ / (Nr ^ 2 * t)⌋₊) with hbs
  have hcen' := hcen t ht hNtm
  have hbsW : bs ∈ W := by
    rw [hmemW]
    have hpos : 0 < Nr ^ 2 * t := by positivity
    have hfl : ∀ X : ℝ, 0 ≤ X → |Nr ^ 2 * (⌊X / (Nr ^ 2 * t)⌋₊ : ℝ) * t - X| ≤ ε := by
      intro X hX
      have h1 := Nat.floor_le (show 0 ≤ X / (Nr ^ 2 * t) by positivity)
      have h2 := Nat.lt_floor_add_one (X / (Nr ^ 2 * t))
      rw [le_div_iff₀ hpos] at h1
      rw [div_lt_iff₀ hpos] at h2
      rw [abs_le]; constructor <;> nlinarith
    exact ⟨hfl U₀ hU.le, hfl V₀ hV.le⟩
  have hSlow : c₁ * Real.exp (μ / (Nr ^ 2 * t)) ≤ S :=
    hcen'.trans (single_le_sum (f := fun p ↦ ‖τ p‖) (fun _ _ ↦ norm_nonneg _) hbsW)
  -- the tail is small
  have hTsmall : T ≤ η / 8 * (c₁ * Real.exp (μ / (Nr ^ 2 * t))) := by
    refine hTle.trans ?_
    have hx : 0 < κ / (Nr ^ 2 * t) := by positivity
    have he := n74_b_exp_neg_le hx
    have e1 : Real.exp ((μ - lam * (ε ^ 2 / 4)) / (Nr ^ 2 * t)) =
        Real.exp (μ / (Nr ^ 2 * t)) * Real.exp (-(κ / (Nr ^ 2 * t))) := by
      rw [← Real.exp_add]; congr 1; rw [hκ]; ring
    rw [e1]
    have e2 : 5040 / (κ / (Nr ^ 2 * t)) ^ 7 = 5040 * Nr ^ 14 * t ^ 7 / κ ^ 7 := by
      field_simp
    rw [e2] at he
    have hEμ := Real.exp_pos (μ / (Nr ^ 2 * t))
    have ht6 : t ^ 6 ≤ t := by
      calc t ^ 6 = t * t ^ 5 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht1) ht.le
        _ = t := mul_one t
    calc Lc * (Cg / t * (Real.exp (μ / (Nr ^ 2 * t)) * Real.exp (-(κ / (Nr ^ 2 * t))))) ≤
          Lc * (Cg / t * (Real.exp (μ / (Nr ^ 2 * t)) * (5040 * Nr ^ 14 * t ^ 7 / κ ^ 7))) := by
          gcongr
      _ = (5040 * C * Nr ^ 14 / κ ^ 7 * t ^ 6) * Real.exp (μ / (Nr ^ 2 * t)) := by
          rw [hC]; field_simp
      _ ≤ (η / 8 * c₁) * Real.exp (μ / (Nr ^ 2 * t)) := by
          have key : 5040 * C * Nr ^ 14 / κ ^ 7 * t ^ 6 ≤ η / 8 * c₁ := by
            have h := ht3
            rw [ht₃, le_div_iff₀ (by positivity)] at h
            have h' : 5040 * C * Nr ^ 14 / κ ^ 7 * t ^ 6 ≤ 5040 * C * Nr ^ 14 / κ ^ 7 * t :=
              mul_le_mul_of_nonneg_left ht6 (by positivity)
            refine h'.trans ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            linarith
          exact mul_le_mul_of_nonneg_right key hEμ.le
      _ = η / 8 * (c₁ * Real.exp (μ / (Nr ^ 2 * t))) := by ring
  have hTS : T ≤ η / 8 * S := hTsmall.trans (mul_le_mul_of_nonneg_left hSlow (by positivity))
  -- conclusion
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE2 : 3 / 8 * S ≤ ‖n75_j_Et N ζ t a b c d e‖ := by
    have h1 : ‖∑ p ∈ W, τ p‖ - ‖n75_j_Et N ζ t a b c d e‖ ≤ T := by
      have := norm_sub_norm_le (∑ p ∈ W, τ p) (n75_j_Et N ζ t a b c d e)
      rw [norm_sub_rev] at this
      exact this.trans hsplit2
    have : η / 8 * S ≤ 1 / 8 * S := mul_le_mul_of_nonneg_right (by linarith) hS0
    linarith
  have hf : ‖n75_j_f ζ t a b c d e - Ξ * n75_j_Et N ζ t a b c d e‖ ≤ η / 4 * S := by
    have := norm_le_insert' (n75_j_f ζ t a b c d e - Ξ * n75_j_Et N ζ t a b c d e)
      (∑ p ∈ W, g p)
    linarith
  refine ⟨?_, ?_⟩
  · have : η / 4 * S ≤ η * (3 / 8 * S) := by nlinarith
    exact hf.trans (this.trans (mul_le_mul_of_nonneg_left hE2 hη.le))
  · have := mul_le_mul_of_nonneg_left hSlow (show (0 : ℝ) ≤ 3 / 8 by norm_num)
    linarith

end MockTheta.N75
