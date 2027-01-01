module

public import MockTheta.N74BT170c
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 4: the terms outside the window

The window: `|N²b₁t − U*| ≤ ε` and `|N²b₂t − V*| ≤ ε`. The blocks outside it consist of terms
with `|Nmt − U*| ≥ ε/2` or `|Nnt − V*| ≥ ε/2` (for `N²t ≤ ε/2`), where
`H_even ≤ μ − λε²/2` (`n74_b_He_max`); Lemma P167 bounds their sum by `(C/t⁴)e^{(μ−κ)/(N²t)}`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- The window `|N²b₁t − U₀| ≤ ε`, `|N²b₂t − V₀| ≤ ε`. -/
def n74_b_inW (M : ℕ) (U₀ V₀ ε t : ℝ) (b : ℕ × ℕ) : Prop :=
  |((2 * M : ℕ) : ℝ) ^ 2 * b.1 * t - U₀| ≤ ε ∧ |((2 * M : ℕ) : ℝ) ^ 2 * b.2 * t - V₀| ≤ ε

/-- The region `|U − U₀| ≥ ε/2` or `|V − V₀| ≥ ε/2`. -/
def n74_b_Sout (U₀ V₀ ε : ℝ) : Set (ℝ × ℝ) := {P | ε / 2 ≤ |P.1 - U₀| ∨ ε / 2 ≤ |P.2 - V₀|}

/-- The remainder outside the window: `Σ_c |term(Nb + c)| + L·|τ_b|` for `b` outside. -/
def n74_b_R (M : ℕ) (ζ : ℂ) (t : ℝ) (s₁ s₂ : ℂ) (a b c k l : ℤ) (ε Lc : ℝ) (p : ℕ × ℕ) : ℝ :=
  {p | ¬ n74_b_inW M (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 ε t p}.indicator
    (fun p ↦ ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M),
      ‖n74_b_term ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 (2 * M * p.1 + c₁, 2 * M * p.2 + c₂)‖ +
      Lc * ‖n74_b_tau2 M ζ t a b c p‖) p

/-- `H_even ≤ μ − λε²/2` on the region outside. -/
lemma n74_b_H_Sout {N : ℕ} (hev : Even N) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) {ε : ℝ} (hε : 0 < ε) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hS : (U, V) ∈ n74_b_Sout (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 ε) :
    n74_b_H N a b c 1 1 U V ≤
      n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 -
        n74_b_lam a b c * ε ^ 2 / 2 := by
  obtain ⟨-, -, h3⟩ := n74_b_pstar_spec ha hc hb
  rw [n74_b_H_even_eq hev]
  have h := h3 U V hU hV
  have hQ := n74_b_Q_ge_lam (b := b) ha hc (U - (n74_b_pstar a b c).1) (V - (n74_b_pstar a b c).2)
  have hl := n74_b_lam_pos ha hc hb
  have hsq : ε ^ 2 / 4 ≤ (U - (n74_b_pstar a b c).1) ^ 2 + (V - (n74_b_pstar a b c).2) ^ 2 := by
    rcases hS with h' | h'
    · have : (ε / 2) ^ 2 ≤ |U - (n74_b_pstar a b c).1| ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (V - (n74_b_pstar a b c).2)]
    · have : (ε / 2) ^ 2 ≤ |V - (n74_b_pstar a b c).2| ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (U - (n74_b_pstar a b c).1)]
  have : n74_b_lam a b c * ε ^ 2 / 2 ≤
      2 * n74_b_lam a b c *
        ((U - (n74_b_pstar a b c).1) ^ 2 + (V - (n74_b_pstar a b c).2) ^ 2) := by
    nlinarith
  linarith

lemma n74_b_mem_Sout {N : ℝ} (hN : 0 ≤ N) {U₀ ε t : ℝ} (ht : 0 ≤ t) (hNt : N * N * t ≤ ε / 2)
    {b c : ℕ} (hc : (c : ℝ) ≤ N) (h : ε < |N ^ 2 * b * t - U₀|) :
    ε / 2 ≤ |N * ((N * b + c) * t) - U₀| := by
  have e : N * ((N * b + c) * t) - U₀ = (N ^ 2 * b * t - U₀) + N * c * t := by ring
  rw [e]
  have h1 : 0 ≤ N * c * t := by positivity
  have h2 : N * c * t ≤ ε / 2 := by
    have : N * c * t ≤ N * N * t := by
      have := mul_le_mul_of_nonneg_left hc hN
      exact mul_le_mul_of_nonneg_right this ht
    linarith
  have := abs_add_le (N ^ 2 * b * t - U₀ + N * c * t) (-(N * c * t))
  rw [show N ^ 2 * b * t - U₀ + N * c * t + -(N * c * t) = N ^ 2 * b * t - U₀ by ring,
    abs_neg, abs_of_nonneg h1] at this
  linarith

/-- **The tail bound.** -/
lemma n74_b_tail {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) (k l : ℤ) {ε : ℝ} (hε : 0 < ε) {Lc : ℝ} (hLc : 0 ≤ Lc) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((2 * M : ℕ) : ℝ) * ((2 * M : ℕ) : ℝ) * t ≤ ε / 2 →
      Summable (n74_b_R M ζ t s₁ s₂ a b c k l ε Lc) ∧
      ∑' p, n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p ≤
        C / t ^ 4 * Real.exp ((n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 - κ) /
          (((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
  have hN : 0 < 2 * M := by omega
  have hev : Even (2 * M) := even_two_mul M
  set N := 2 * M with hNdef
  set Nr : ℝ := (N : ℝ) with hNr
  have hNr0 : 0 < Nr := by rw [hNr]; exact_mod_cast hN
  have h1 : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hζN : IsPrimitiveRoot ζ N := hζ
  obtain ⟨C₁, hC₁, hP₁⟩ := n74_b_P167 hN hζN hs₁ hs₂ (2 * k) (2 * l) ha hc hb h1 h1 one_pos
  obtain ⟨C₂, hC₂, hP₂⟩ := n74_b_P167 hN hζN (Or.inl rfl) (Or.inl rfl) 0 0 ha hc hb h1 h1 one_pos
  set U₀ := (n74_b_pstar a b c).1
  set V₀ := (n74_b_pstar a b c).2
  set μ := n74_b_He a b c U₀ V₀
  set lam := n74_b_lam a b c
  have hl : 0 < lam := n74_b_lam_pos ha hc hb
  set κ := min (lam * ε ^ 2 / 2) 1
  have hκ : 0 < κ := lt_min (by positivity) one_pos
  have hμ : 0 ≤ μ := by
    have := n74_b_Hmax_nonneg (N := N) ha hc hb h1 h1
    rwa [n74_b_Hmax_eq hev ha hc hb] at this
  have hmax : max (μ - lam * ε ^ 2 / 2) (-1) ≤ μ - κ := by
    refine max_le ?_ ?_
    · have := min_le_left (lam * ε ^ 2 / 2) 1; linarith
    · have := min_le_right (lam * ε ^ 2 / 2) 1; linarith
  set S := n74_b_Sout U₀ V₀ ε
  have hSb : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N a b c 1 1 U V ≤
      μ - lam * ε ^ 2 / 2 := fun U V hU hV hS ↦ n74_b_H_Sout hev ha hc hb hε hU hV hS
  refine ⟨C₁ + Lc * C₂ + 1, κ, by positivity, hκ, fun t ht ht1 hNt ↦ ?_⟩
  obtain ⟨hs1, hle1⟩ := hP₁ S _ hSb t ht ht1
  obtain ⟨hs2, hle2⟩ := hP₂ S _ hSb t ht ht1
  set h₁ : ℕ × ℕ → ℝ := fun p ↦ {p : ℕ × ℕ | (Nr * (p.1 * t), Nr * (p.2 * t)) ∈ S}.indicator
    (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 p‖) p with hh₁
  set h₂ : ℕ × ℕ → ℝ := fun p ↦ {p : ℕ × ℕ | (Nr * (p.1 * t), Nr * (p.2 * t)) ∈ S}.indicator
    (fun p ↦ ‖n74_b_term ζ t 1 1 a b c 0 0 1 1 p‖) p with hh₂
  have hh₁s : Summable h₁ := hs1.indicator _
  have hh₂s : Summable h₂ := hs2.indicator _
  have hh₁0 : ∀ p, 0 ≤ h₁ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
  have hh₂0 : ∀ p, 0 ≤ h₂ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
  -- the two comparison functions on blocks
  set R₁ : ℕ × ℕ → ℝ := fun p ↦ ∑ c₁ ∈ range N, ∑ c₂ ∈ range N, h₁ (N * p.1 + c₁, N * p.2 + c₂)
  set R₂ : ℕ × ℕ → ℝ := fun p ↦ h₂ (N * p.1, N * p.2)
  have hR₁ : HasSum R₁ (∑' p, h₁ p) := n74_b_hasSum_blocks2 hh₁s hN
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (N * p.1, N * p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hN hpq.1) (Nat.eq_of_mul_eq_mul_left hN hpq.2)
  have hR₂s : Summable R₂ := hh₂s.comp_injective hinj
  have hR₂le : ∑' p, R₂ p ≤ ∑' p, h₂ p :=
    hR₂s.tsum_le_tsum_of_inj _ hinj (fun p _ ↦ hh₂0 p) (fun p ↦ le_rfl) hh₂s
  have hR0 : ∀ p, 0 ≤ n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p := fun p ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hRle : ∀ p, n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p ≤ R₁ p + Lc * R₂ p := by
    intro p
    have hR10 : 0 ≤ R₁ p := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hh₁0 _
    have hR20 : 0 ≤ Lc * R₂ p := mul_nonneg hLc (hh₂0 _)
    by_cases hW : n74_b_inW M U₀ V₀ ε t p
    · simp only [n74_b_R]
      rw [Set.indicator_of_notMem (by simpa using hW)]
      linarith
    · simp only [n74_b_R]
      rw [Set.indicator_of_mem (by simpa using hW)]
      have hout : ∀ c₁ c₂ : ℕ, c₁ ≤ N → c₂ ≤ N →
          (Nr * (((N * p.1 + c₁ : ℕ) : ℝ) * t), Nr * (((N * p.2 + c₂ : ℕ) : ℝ) * t)) ∈ S := by
        intro c₁ c₂ hc₁ hc₂
        have hc₁' : (c₁ : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast hc₁
        have hc₂' : (c₂ : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast hc₂
        simp only [n74_b_inW, not_and_or, not_le] at hW
        push_cast
        rcases hW with hW | hW
        · exact Or.inl (n74_b_mem_Sout hNr0.le ht.le hNt hc₁' hW)
        · exact Or.inr (n74_b_mem_Sout hNr0.le ht.le hNt hc₂' hW)
      refine add_le_add (sum_le_sum fun c₁ hc₁ ↦ sum_le_sum fun c₂ hc₂ ↦ ?_) ?_
      · simp only [h₁]
        rw [Set.indicator_of_mem]
        exact hout c₁ c₂ (mem_range.1 hc₁).le (mem_range.1 hc₂).le
      · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hLc
        simp only [R₂, h₂, n74_b_tau2]
        rw [Set.indicator_of_mem]
        have := hout 0 0 (Nat.zero_le _) (Nat.zero_le _)
        simpa using this
  have hsum : Summable (fun p ↦ R₁ p + Lc * R₂ p) := hR₁.summable.add (hR₂s.mul_left Lc)
  have hRs : Summable (n74_b_R M ζ t s₁ s₂ a b c k l ε Lc) :=
    Summable.of_nonneg_of_le hR0 hRle hsum
  refine ⟨hRs, ?_⟩
  have hE : Real.exp (max (μ - lam * ε ^ 2 / 2) (-1) / (Nr ^ 2 * t)) ≤
      Real.exp ((μ - κ) / (Nr ^ 2 * t)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hmax (by positivity))
  have hle1' : ∑' p, h₁ p ≤ C₁ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) :=
    hle1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hle2' : ∑' p, h₂ p ≤ C₂ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) :=
    hle2.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  calc ∑' p, n74_b_R M ζ t s₁ s₂ a b c k l ε Lc p ≤ ∑' p, (R₁ p + Lc * R₂ p) :=
        hRs.tsum_le_tsum hRle hsum
    _ = ∑' p, h₁ p + Lc * ∑' p, R₂ p := by
        rw [Summable.tsum_add hR₁.summable (hR₂s.mul_left Lc), hR₁.tsum_eq, tsum_mul_left]
    _ ≤ C₁ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) +
          Lc * (C₂ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t))) :=
        add_le_add hle1' (mul_le_mul_of_nonneg_left (hR₂le.trans hle2') hLc)
    _ ≤ (C₁ + Lc * C₂ + 1) / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) := by
        have : 0 ≤ 1 / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) := by positivity
        have e : (C₁ + Lc * C₂ + 1) / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) =
            C₁ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) +
              Lc * (C₂ / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t))) +
              1 / t ^ 4 * Real.exp ((μ - κ) / (Nr ^ 2 * t)) := by ring
        linarith

end MockTheta.N74
