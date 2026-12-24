module

public import MockTheta.N74BT170e
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 6: the window argument

For every `η ∈ (0, 1]` there are `t₀ > 0` and `c₀ > 0` with `|f − L·E₂| ≤ η|E₂|` and
`|E₂| ≥ c₀t²e^{μ/(N²t)}` for `0 < t < t₀`, `L = x₁^{d/2}x₂^{e/2}Ξ_f(ζ)`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- The limit `L = x₁^{d/2}x₂^{e/2}Ξ_f(ζ)`. -/
def n74_b_L (M : ℕ) (ζ s₁ s₂ : ℂ) (a b c k l : ℤ) : ℂ :=
  (n74_b_x1 M a b c : ℂ) ^ k * (n74_b_x2 M a b c : ℂ) ^ l * n74_b_Xif M ζ s₁ s₂ a b c k l

lemma n74_b_Bsum_cont {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s₁ s₂ : ℂ)
    {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (k l : ℤ) :
    ContinuousAt (n74_b_Bsum M ζ s₁ s₂ a b c k l) (n74_b_x1 M a b c, n74_b_x2 M a b c, 0) := by
  obtain ⟨hU₀, hV₀, -⟩ := n74_b_pstar_spec ha hc hb
  have hN0 : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
  have hx : ∀ x : ℝ, 0 < x → x < 1 → ∀ n : ℕ,
      ∏ j ∈ range n, (1 + (x : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^ (j + 1)) ≠ 0 := by
    intro x hx0 hx1 n
    rw [prod_ne_zero_iff]; intro j _
    refine n74_b_a_one_add_ne ?_
    rw [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      norm_pow, hζ.norm'_eq_one (by omega), one_pow, mul_one, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hx1 : n74_b_x1 M a b c < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < (n74_b_pstar a b c).1 / ((2 * M : ℕ) : ℝ) := by positivity
    linarith)
  have hx2 : n74_b_x2 M a b c < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < (n74_b_pstar a b c).2 / ((2 * M : ℕ) : ℝ) := by positivity
    linarith)
  unfold n74_b_Bsum
  refine tendsto_finsetSum _ fun c₁ _ ↦ tendsto_finsetSum _ fun c₂ _ ↦ ?_
  exact n74_b_Bc_cont a b c k l c₁ c₂ (Real.exp_pos _) (Real.exp_pos _)
    (mul_ne_zero (hx _ (Real.exp_pos _) hx1 c₁) (hx _ (Real.exp_pos _) hx2 c₂))

set_option maxHeartbeats 1000000 in
/-- **The window argument.** -/
theorem n74_b_window {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) (hae : Even a) (hce : Even c) (k l : ℤ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ t₀ c₀ : ℝ, 0 < t₀ ∧ 0 < c₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 -
          n74_b_L M ζ s₁ s₂ a b c k l * n74_b_E2 M ζ t a b c‖ ≤ η * ‖n74_b_E2 M ζ t a b c‖ ∧
        c₀ * t ^ 2 * Real.exp (n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 /
          (((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤ ‖n74_b_E2 M ζ t a b c‖ := by
  classical
  have hN : 0 < 2 * M := by omega
  set Nr : ℝ := ((2 * M : ℕ) : ℝ) with hNr
  have hN0 : 0 < Nr := by rw [hNr]; exact_mod_cast hN
  have hN1 : 1 ≤ Nr := by rw [hNr]; exact_mod_cast hN
  obtain ⟨hU₀, hV₀, -⟩ := n74_b_pstar_spec ha hc hb
  set U₀ := (n74_b_pstar a b c).1 with hU₀def
  set V₀ := (n74_b_pstar a b c).2 with hV₀def
  set μ := n74_b_He a b c U₀ V₀ with hμ
  set L := n74_b_L M ζ s₁ s₂ a b c k l with hL
  -- continuity
  have hcont := n74_b_Bsum_cont hζ hM s₁ s₂ ha hc hb k l
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδc⟩ := hcont (η / 8) (by positivity)
  have hBL : n74_b_Bsum M ζ s₁ s₂ a b c k l (n74_b_x1 M a b c, n74_b_x2 M a b c, 0) = L :=
    n74_b_Bsum_zero M ζ s₁ s₂ a b c k l
  -- the window size
  set E' := n69_c_E (2 * M) + 1 with hE'
  have hE'0 : 0 < E' := by have := n69_c_E_nonneg (N := 2 * M) hN; rw [hE']; linarith
  set dU := 1 - Real.exp (-(Nr * (U₀ / Nr / 2))) with hdU
  set dV := 1 - Real.exp (-(Nr * (V₀ / Nr / 2))) with hdV
  have hdU0 : 0 < dU := by
    have : 0 < Nr * (U₀ / Nr / 2) := by positivity
    have := Real.exp_lt_one_iff.2 (show -(Nr * (U₀ / Nr / 2)) < 0 by linarith)
    rw [hdU]; linarith
  have hdV0 : 0 < dV := by
    have : 0 < Nr * (V₀ / Nr / 2) := by positivity
    have := Real.exp_lt_one_iff.2 (show -(Nr * (V₀ / Nr / 2)) < 0 by linarith)
    rw [hdV]; linarith
  set ε := min (min (U₀ / 2) (V₀ / 2))
    (min (δ / 2) (min (Nr * Nr * dU / (32 * E')) (Nr * Nr * dV / (32 * E')))) with hεdef
  have hε : 0 < ε := by
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεU : ε ≤ U₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεV : ε ≤ V₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεdU : ε ≤ Nr * Nr * dU / (32 * E') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεdV : ε ≤ Nr * Nr * dV / (32 * E') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpU : 32 * E' * (ε / Nr) ≤ Nr * dU := by
    rw [le_div_iff₀ (by positivity)] at hεdU
    rw [mul_div_assoc', div_le_iff₀ hN0]; nlinarith
  have hpV : 32 * E' * (ε / Nr) ≤ Nr * dV := by
    rw [le_div_iff₀ (by positivity)] at hεdV
    rw [mul_div_assoc', div_le_iff₀ hN0]; nlinarith
  -- the tail and the largest block
  set Lc := ‖L‖ + 1 with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  obtain ⟨C, κ, hC, hκ, htail⟩ := n74_b_tail hζ hM hs₁ hs₂ ha hc hb k l hε hLc0
  obtain ⟨c₁, hc₁, hcen⟩ := n74_b_central hζ hM ha hc hb hae hce
  obtain ⟨C₁, -, h167⟩ := n74_b_theorem167 hN hζ hs₁ hs₂ (2 * k) (2 * l) ha hc hb
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (Or.inl rfl)
  obtain ⟨C₂, -, h167₀⟩ := n74_b_theorem167 hN hζ (Or.inl rfl) (Or.inl rfl) 0 0 ha hc hb
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (Or.inl rfl)
  -- the range of t
  set m₀ := min 1 (min (U₀ / 2) (V₀ / 2)) with hm₀
  have hm₀0 : 0 < m₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  set t₃ := η * c₁ * κ ^ 7 / (8 * 5040 * C * Nr ^ 14) with ht₃
  have ht₃0 : 0 < t₃ := by positivity
  set t₀ := min (min 1 (ε / (2 * Nr ^ 2))) (min (min (δ / 2) (dU / (2 * E')))
    (min (dV / (2 * E')) (min (m₀ / Nr ^ 2) t₃))) with ht₀
  have ht₀0 : 0 < t₀ := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (lt_min (by positivity)
      (by positivity)) (lt_min (by positivity) (lt_min (by positivity) ht₃0)))
  refine ⟨t₀, 3 / 8 * c₁, ht₀0, by positivity, fun t ht htt₀ ↦ ?_⟩
  have ht1 : t ≤ 1 := (htt₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have htε : t ≤ ε / (2 * Nr ^ 2) := (htt₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htδ : t < δ / 2 := htt₀.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htU : t < dU / (2 * E') := htt₀.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htV : t < dV / (2 * E') := htt₀.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htm : t ≤ m₀ / Nr ^ 2 := (htt₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))).le
  have ht3 : t ≤ t₃ := (htt₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))).le
  have hNt : Nr * Nr * t ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at htε; nlinarith
  have hNtm : Nr ^ 2 * t ≤ m₀ := by rw [le_div_iff₀ (by positivity)] at htm; linarith
  have hEU : 2 * E' * t < dU := by rw [lt_div_iff₀ (by positivity)] at htU; linarith
  have hEV : 2 * E' * t < dV := by rw [lt_div_iff₀ (by positivity)] at htV; linarith
  -- the sums
  set term := fun p : ℕ × ℕ ↦ n74_b_term ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 p with hterm
  set τ := fun p : ℕ × ℕ ↦ n74_b_tau2 M ζ t a b c p with hτ
  have hs1 : Summable term := (h167 t ht ht1).1.of_norm
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (2 * M * p.1, 2 * M * p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hN hpq.1) (Nat.eq_of_mul_eq_mul_left hN hpq.2)
  have hsτ : Summable τ := (h167₀ t ht ht1).1.of_norm.comp_injective hinj
  set G := fun p : ℕ × ℕ ↦ ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M),
    term (2 * M * p.1 + c₁, 2 * M * p.2 + c₂) with hG
  have hGs : HasSum G (n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1) :=
    n74_b_hasSum_blocks2 hs1 hN
  have hGτ : ∀ p, G p = τ p *
      n74_b_Bsum M ζ s₁ s₂ a b c k l (n74_b_a_y M t p.1, n74_b_a_y M t p.2, t) := by
    intro p
    simp only [hG, hτ, hterm, n74_b_Bsum, mul_sum]
    refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
    exact n74_b_term_block hζ hM ht hs₁ hs₂ hae hce k l p.1 p.2 c₁ c₂
  set g := fun p ↦ G p - L * τ p with hg
  have hgs : HasSum g (n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 - L * n74_b_E2 M ζ t a b c) :=
    hGs.sub (hsτ.hasSum.mul_left L)
  -- the window as a finset
  set B := ⌊(U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t)⌋₊ + 1 with hB
  set W := ((range B) ×ˢ (range B)).filter (n74_b_inW M U₀ V₀ ε t) with hW
  have hmemW : ∀ p, p ∈ W ↔ n74_b_inW M U₀ V₀ ε t p := by
    intro p
    simp only [hW, mem_filter, mem_product, Finset.mem_range, and_iff_right_iff_imp]
    intro hp
    have hpos : 0 < Nr ^ 2 * t := by positivity
    have hlt : ∀ x X : ℝ, ∀ n : ℕ, 0 ≤ X → X ≤ U₀ + V₀ → |Nr ^ 2 * n * t - X| ≤ ε → n < B := by
      intro x X n hX0 hX hn
      have h1 : Nr ^ 2 * n * t ≤ U₀ + V₀ + 2 * ε := by
        have := (abs_le.1 hn).2; linarith
      have h2 : (n : ℝ) ≤ (U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t) := by
        rw [le_div_iff₀ hpos]; linarith
      have h3 := Nat.lt_floor_add_one ((U₀ + V₀ + 2 * ε) / (Nr ^ 2 * t))
      rw [hB]; exact_mod_cast h2.trans_lt h3
    exact ⟨hlt 0 U₀ p.1 hU₀.le (by linarith) hp.1, hlt 0 V₀ p.2 hV₀.le (by linarith) hp.2⟩
  -- the remainders
  obtain ⟨hRs, hRle⟩ := htail t ht ht1 hNt
  have hR0 : ∀ p, 0 ≤ n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p := fun p ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hRout : ∀ p ∉ W, n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p =
      ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M), ‖term (2 * M * p.1 + c₁, 2 * M * p.2 + c₂)‖ +
        Lc * ‖τ p‖ := by
    intro p hp
    rw [hmemW] at hp
    simp only [n74_b_R]
    rw [Set.indicator_of_mem (by simpa using hp)]
  have hGle : ∀ p, ‖G p‖ ≤
      ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M), ‖term (2 * M * p.1 + c₁, 2 * M * p.2 + c₂)‖ :=
    fun p ↦ (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  have hsplit1 := n74_b_split hgs W hRs hR0 fun p hp ↦ by
    rw [hRout p hp]
    calc ‖g p‖ ≤ ‖G p‖ + ‖L‖ * ‖τ p‖ := by
          simp only [hg]; exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ _ := add_le_add (hGle p) (mul_le_mul_of_nonneg_right
          (by rw [hLc]; exact le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hsplit2 := n74_b_split hsτ.hasSum W hRs hR0 fun p hp ↦ by
    rw [hRout p hp]
    have h1 : 1 ≤ Lc := by rw [hLc]; exact le_add_of_nonneg_left (norm_nonneg L)
    have h2 : ‖τ p‖ ≤ Lc * ‖τ p‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    have h3 : 0 ≤ ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M),
        ‖term (2 * M * p.1 + c₁, 2 * M * p.2 + c₂)‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    exact le_add_of_nonneg_of_le h3 h2
  set T := ∑' p, n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p with hT
  set S := ∑ p ∈ W, ‖τ p‖ with hS
  -- inside the window
  have hin : ∀ p ∈ W, ‖g p‖ ≤ η / 8 * ‖τ p‖ := by
    intro p hp
    rw [hmemW] at hp
    have hy : ∀ (n : ℕ) (X : ℝ), 0 ≤ X → |Nr ^ 2 * n * t - X| ≤ ε →
        dist (n74_b_a_y M t n) (Real.exp (-(X / Nr))) < δ := by
      intro n X hX hn
      rw [Real.dist_eq, n74_b_a_y]
      refine (n74_b_abs_exp_sub (by positivity) (by positivity)).trans_lt ?_
      have e : ((2 * M * n : ℕ) : ℝ) * t - X / Nr = (Nr ^ 2 * n * t - X) / Nr := by
        rw [hNr]; push_cast; field_simp
      rw [e, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
      nlinarith
    have hd : dist (n74_b_a_y M t p.1, n74_b_a_y M t p.2, t)
        (n74_b_x1 M a b c, n74_b_x2 M a b c, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt (hy p.1 U₀ hU₀.le hp.1) (max_lt (hy p.2 V₀ hV₀.le hp.2) ?_)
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
  obtain ⟨v, hv, hvp⟩ := n74_b_phase2 hζ hM hae hce hU₀ hV₀ hε hεU hεV ht hEU hEV hpU hpV
  have hal : S / 2 ≤ ‖∑ p ∈ W, τ p‖ :=
    n74_b_a_aligned_sum W τ hv fun p hp hne ↦ hvp p ((hmemW p).1 hp) hne
  -- the largest block
  set bs : ℕ × ℕ := (⌊U₀ / (Nr ^ 2 * t)⌋₊, ⌊V₀ / (Nr ^ 2 * t)⌋₊) with hbs
  have hcen' := hcen t ht ht1 hNtm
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
    exact ⟨hfl U₀ hU₀.le, hfl V₀ hV₀.le⟩
  have hSlow : c₁ * t ^ 2 * Real.exp (μ / (Nr ^ 2 * t)) ≤ S :=
    hcen'.trans (single_le_sum (f := fun p ↦ ‖τ p‖) (fun _ _ ↦ norm_nonneg _) hbsW)
  -- the tail is small
  have hTsmall : T ≤ η / 8 * (c₁ * t ^ 2 * Real.exp (μ / (Nr ^ 2 * t))) := by
    refine hRle.trans ?_
    have hx : 0 < κ / (Nr ^ 2 * t) := by positivity
    have he := n74_b_exp_neg_le hx
    have e1 : Real.exp ((μ - κ) / (Nr ^ 2 * t)) =
        Real.exp (μ / (Nr ^ 2 * t)) * Real.exp (-(κ / (Nr ^ 2 * t))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    have e2 : 5040 / (κ / (Nr ^ 2 * t)) ^ 7 = 5040 * Nr ^ 14 * t ^ 7 / κ ^ 7 := by
      field_simp
    rw [e2] at he
    have hEμ := Real.exp_pos (μ / (Nr ^ 2 * t))
    calc C / t ^ 4 * (Real.exp (μ / (Nr ^ 2 * t)) * Real.exp (-(κ / (Nr ^ 2 * t)))) ≤
          C / t ^ 4 * (Real.exp (μ / (Nr ^ 2 * t)) * (5040 * Nr ^ 14 * t ^ 7 / κ ^ 7)) := by
          gcongr
      _ = (5040 * C * Nr ^ 14 / κ ^ 7 * t) * t ^ 2 * Real.exp (μ / (Nr ^ 2 * t)) := by
          field_simp
      _ ≤ (η / 8 * c₁) * t ^ 2 * Real.exp (μ / (Nr ^ 2 * t)) := by
          have key : 5040 * C * Nr ^ 14 / κ ^ 7 * t ≤ η / 8 * c₁ := by
            have h := ht3
            rw [ht₃, le_div_iff₀ (by positivity)] at h
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key (by positivity)) hEμ.le
      _ = η / 8 * (c₁ * t ^ 2 * Real.exp (μ / (Nr ^ 2 * t))) := by ring
  have hTS : T ≤ η / 8 * S := hTsmall.trans (mul_le_mul_of_nonneg_left hSlow (by positivity))
  -- conclusion
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE2 : 3 / 8 * S ≤ ‖n74_b_E2 M ζ t a b c‖ := by
    have h1 : ‖∑ p ∈ W, τ p‖ - ‖n74_b_E2 M ζ t a b c‖ ≤ T := by
      have := norm_sub_norm_le (∑ p ∈ W, τ p) (n74_b_E2 M ζ t a b c)
      rw [norm_sub_rev] at this
      exact this.trans hsplit2
    have : η / 8 * S ≤ 1 / 8 * S := mul_le_mul_of_nonneg_right (by linarith) hS0
    linarith
  have hf : ‖n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 - L * n74_b_E2 M ζ t a b c‖ ≤
      η / 4 * S := by
    have := norm_le_insert' (n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 -
      L * n74_b_E2 M ζ t a b c) (∑ p ∈ W, g p)
    linarith
  refine ⟨?_, ?_⟩
  · have : η / 4 * S ≤ η * (3 / 8 * S) := by nlinarith
    exact hf.trans (this.trans (mul_le_mul_of_nonneg_left hE2 hη.le))
  · have := mul_le_mul_of_nonneg_left hSlow (show (0 : ℝ) ≤ 3 / 8 by norm_num)
    linarith

end MockTheta.N74
