module

public import MockTheta.N74BT167
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# v174 Lemma P167, v173 Theorems 167 and 168

* `n74_b_lemmaP167`: the termwise bound by regions (Lemma P167 of v174);
* `n74_b_theorem167`: `|f(ζe^{−t})| ≤ (C/t⁴)e^{max H/(N²t)}` (Theorem 167 of v173);
* `n74_b_theorem168`: for `s₁ = s₂ = +1` at `q = e^{−t}`, `f` is a positive real number and
  `t·log f → max H_odd` (Theorem 168 of v173): the upper bound is Theorem 167 with `N = 1`,
  the lower bound one term at a lattice point near a point where `H_odd` is close to its supremum
  (`H_odd` is continuous, and `log|F(n)|` has the lower bound of Lemma P166 (a)).
-/

@[expose] public section

open Finset Complex Real Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159

/-- **Lemma P167** of v174: at `q = ζe^{−t}`, `ζ` a primitive root of unity of order `N`, for
every `K > 0` there is `C` such that for every region `S` of the quadrant and every bound `M` of
`H` on `S`, and `0 < t ≤ 1`: `Σ_{(Nmt, Nnt) ∈ S} |term(m, n)| ≤ (C/t⁴)·e^{max(M, −K)/(N²t)}`.

Scope: `f = Σ s₁^m s₂^n q^{E(m,n)}F₁(m)F₂(n)` is `n74_b_f` with integers `a, b, c, d, e`,
`a, c > 0`, `b² < ac`, `s_i = ±1`, `F_i = (−q)_n^{−ε_i}`, `ε_i = ±1`; `q^{E}` uses the integer
part `kf_E` of `E`, which is `E` under the parity conditions of the census; `H` is `n74_b_H N`
(`H_even` for even `N`, `H_odd` for odd `N`); `sup_S H` is replaced by any upper bound `M` of `H`
on `S`; the text's `t ≤ ½` is relaxed to `t ≤ 1`. The summability of `|term|` is included.
[formalises: v174 Lemma P167] -/
theorem n74_b_lemmaP167 {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (d e : ℤ) (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℝ × ℝ)) (M : ℝ),
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N a b c ε₁ ε₂ U V ≤ M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        Summable (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) ∧
        ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
          (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) p ≤
          C / t ^ 4 * Real.exp (max M (-K) / (N ^ 2 * t)) :=
  n74_b_P167 hN hζ hs₁ hs₂ d e ha hc hb hε₁ hε₂ hK

/-- The norm of `f` is at most the sum of the norms of the terms. -/
lemma n74_b_norm_f_le {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (d e : ℤ) (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) ∧
      ∑' p, ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖ ≤
        C / t ^ 4 * Real.exp (n74_b_Hmax N a b c ε₁ ε₂ / (N ^ 2 * t)) := by
  obtain ⟨C, hC, h⟩ := n74_b_P167 hN hζ hs₁ hs₂ d e ha hc hb hε₁ hε₂ one_pos
  refine ⟨C, hC, fun t ht ht1 ↦ ?_⟩
  obtain ⟨hs, hle⟩ := h Set.univ (n74_b_Hmax N a b c ε₁ ε₂)
    (fun U V hU hV _ ↦ n74_b_H_le_Hmax ha hc hb hε₁ hε₂ hU hV) t ht ht1
  have h0 := n74_b_Hmax_nonneg (N := N) ha hc hb hε₁ hε₂
  rw [max_eq_left (by linarith)] at hle
  refine ⟨hs, le_trans (le_of_eq ?_) hle⟩
  congr 1; ext p; simp

/-- **Theorem 167** of v173: `|f(ζe^{−t})| ≤ (C/t⁴)·e^{4π²κ_term/(N²t)}` with
`4π²κ_term = max H` over the closed quadrant, `H = H_even` or `H_odd` by the parity of `N`; so
`κ(ζ) ≤ κ_term` at every root of unity.

Scope: the setting of `n74_b_lemmaP167` (integer data, `q^E` with the integer part of `E`);
`0 < t ≤ 1`; `max H` is `n74_b_Hmax N` (the supremum, `≥ 0`, attained or not); the double
series converges absolutely. The reformulation `κ(ζ) ≤ κ_term` (a limsup) is not stated
separately: it is immediate from the bound.
[formalises: v173 Theorem 167] -/
theorem n74_b_theorem167 {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (d e : ℤ) (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) ∧
      ‖n74_b_f ζ t s₁ s₂ a b c d e ε₁ ε₂‖ ≤
        C / t ^ 4 * Real.exp (n74_b_Hmax N a b c ε₁ ε₂ / (N ^ 2 * t)) := by
  obtain ⟨C, hC, h⟩ := n74_b_norm_f_le hN hζ hs₁ hs₂ d e ha hc hb hε₁ hε₂
  refine ⟨C, hC, fun t ht ht1 ↦ ⟨(h t ht ht1).1, ?_⟩⟩
  exact (norm_tsum_le_tsum_norm (h t ht ht1).1).trans (h t ht ht1).2

/-! ### Theorem 168 -/

lemma n74_b_two_kfE_le (a b c d e : ℤ) (m n : ℤ) :
    2 * kf_E a b c d e m n ≤ a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n := by
  unfold kf_E; omega

/-- The lower bound of a term. -/
lemma n74_b_term_ge {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (a b c d e : ℤ) {ε₁ ε₂ : ℤ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) -
        (|(d : ℝ)| * (m * t) + |(e : ℝ)| * (n * t)) / 2 - 2 * C - 2 * Real.log (1 / t) ≤
      Real.log ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ (m, n)‖ := by
  obtain ⟨C, hC0, hC⟩ := n74_b_F_log hN hζ
  refine ⟨C, hC0, fun t ht ht1 m n ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hFpos : ∀ ε : ℤ, ∀ k : ℕ, 0 < ‖n74_b_F ζ t ε k‖ := fun ε k ↦ by
    rw [n74_b_F, norm_zpow]
    exact zpow_pos (norm_pos_iff.2 (n74_b_poch_ne_all hN hζ ht k)) _
  have hqpos : 0 < ‖(ζ * cexp (-t)) ^ kf_E a b c d e m n‖ := by
    rw [norm_zpow, n74_b_norm_q hN hζ]; exact zpow_pos (Real.exp_pos _) _
  have hq : -(t * ((a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n : ℤ) : ℝ)) / 2 ≤
      Real.log ‖(ζ * cexp (-t)) ^ kf_E a b c d e m n‖ := by
    rw [norm_zpow, n74_b_norm_q hN hζ, ← Real.rpow_intCast, ← Real.exp_mul, Real.log_exp]
    have := n74_b_two_kfE_le a b c d e m n
    have h : 2 * (kf_E a b c d e m n : ℝ) ≤
        (((a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n : ℤ) : ℝ)) := by
      exact_mod_cast this
    nlinarith
  have hF1 := (abs_le.1 (hC t ht ht1 ε₁ hε₁ m)).1
  have hF2 := (abs_le.1 (hC t ht ht1 ε₂ hε₂ n)).1
  unfold n74_b_term
  simp only [norm_mul, n74_b_norm_s hs₁, n74_b_norm_s hs₂, one_mul]
  rw [Real.log_mul (mul_pos hqpos (hFpos ε₁ m)).ne' (hFpos ε₂ n).ne',
    Real.log_mul hqpos.ne' (hFpos ε₁ m).ne']
  have hd : -(t * d * m) ≥ -(|(d : ℝ)| * (m * t)) := by
    have := le_abs_self (d : ℝ); have : (0 : ℝ) ≤ t * m := by positivity
    nlinarith
  have he : -(t * e * n) ≥ -(|(e : ℝ)| * (n * t)) := by
    have := le_abs_self (e : ℝ); have : (0 : ℝ) ≤ t * n := by positivity
    nlinarith
  have hQ : -n74_b_Q a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) =
      -(t * (a * m ^ 2 + 2 * b * m * n + c * n ^ 2) / 2) := by
    have := ht.ne'
    rw [neg_div]; unfold n74_b_Q; congr 1; field_simp
  unfold n74_b_H
  rw [add_div, add_div, hQ]
  push_cast at hq ⊢
  nlinarith

/-- At `ζ = 1` with `s₁ = s₂ = 1` every term is a positive real number. -/
lemma n74_b_term_real {t : ℝ} (a b c d e ε₁ ε₂ : ℤ) (p : ℕ × ℕ) :
    n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p = (‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p‖ : ℂ) := by
  set r := Real.exp (-t)
  have hq : (1 : ℂ) * cexp (-t) = (r : ℂ) := by simp [r, Complex.ofReal_exp]
  set P : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 + r ^ (i + 1))
  have hP : ∀ n, qPochhammer (-((1 : ℂ) * cexp (-t))) ((1 : ℂ) * cexp (-t)) n = (P n : ℂ) := by
    intro n; rw [hq, n55d_negPoch_eq]; simp [P]
  have hPpos : ∀ n, 0 < P n := fun n ↦ prod_pos fun i _ ↦ by positivity
  have e : n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p =
      ((r ^ kf_E a b c d e p.1 p.2 * P p.1 ^ (-ε₁) * P p.2 ^ (-ε₂) : ℝ) : ℂ) := by
    unfold n74_b_term n74_b_F
    rw [hP, hP, hq]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg]
  have := hPpos p.1; have := hPpos p.2
  positivity

/-- **Theorem 168** of v173: if `s₁ = s₂ = +1`, then at `q = e^{−t}` the sum `f` is a positive
real number, `f ≤ (C/t⁴)e^{max H_odd/t}`, and `t·log f → max H_odd = 4π²κ_term`; so
`κ(1) = κ_term` for a sum with positive terms.

Scope: the setting of `n74_b_lemmaP167` with `ζ = 1`, `N = 1`, `s₁ = s₂ = 1`; positivity is
stated as `f = |f|` (as a complex number) and `0 < |f|`; `max H_odd` is `n74_b_Hmax 1`.
[formalises: v173 Theorem 168] -/
theorem n74_b_theorem168 {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f 1 t 1 1 a b c d e ε₁ ε₂ =
      (‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ : ℂ) ∧ 0 < ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ ≤ C / t ^ 4 * Real.exp (n74_b_Hmax 1 a b c ε₁ ε₂ / t)) ∧
    Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖) (𝓝[>] 0)
      (𝓝 (n74_b_Hmax 1 a b c ε₁ ε₂)) := by
  have hζ : IsPrimitiveRoot (1 : ℂ) 1 := IsPrimitiveRoot.one
  have h1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨C, hC, hup⟩ := n74_b_norm_f_le one_pos hζ h1 h1 d e ha hc hb hε₁ hε₂
  obtain ⟨C₂, hC₂, hlow⟩ := n74_b_term_ge one_pos hζ h1 h1 a b c d e hε₁ hε₂
  set Hm := n74_b_Hmax 1 a b c ε₁ ε₂
  -- `f = Σ |term|`
  have hf : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ =
      ∑' p, ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p‖ ∧ n74_b_f 1 t 1 1 a b c d e ε₁ ε₂ =
      ((∑' p, ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p‖ : ℝ) : ℂ) := by
    intro t ht ht1
    have e : n74_b_f 1 t 1 1 a b c d e ε₁ ε₂ =
        ((∑' p, ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, n74_b_f]
      exact tsum_congr fun p ↦ n74_b_term_real a b c d e ε₁ ε₂ p
    refine ⟨?_, e⟩
    rw [e, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  have hterm_le : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ (m, n)‖ ≤ ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ := by
    intro t ht ht1 m n
    rw [(hf t ht ht1).1]
    exact (hup t ht ht1).1.le_tsum (m, n) fun _ _ ↦ norm_nonneg _
  have hterm_pos : ∀ t : ℝ, 0 < t → ∀ p, 0 < ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ p‖ := by
    intro t ht p
    unfold n74_b_term n74_b_F
    simp only [one_pow, one_mul, norm_mul]
    have hP := fun n ↦ norm_pos_iff.2 (n74_b_poch_ne_all one_pos hζ ht n)
    rw [norm_zpow, norm_zpow, norm_zpow]
    exact mul_pos (mul_pos (zpow_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) _)
      (zpow_pos (by simpa using hP p.1) _)) (zpow_pos (by simpa using hP p.2) _)
  have hfpos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ :=
    fun t ht ht1 ↦ (hterm_pos t ht (0, 0)).trans_le (hterm_le t ht ht1 0 0)
  have hreal : ∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f 1 t 1 1 a b c d e ε₁ ε₂ =
      (‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ : ℂ) := fun t ht ht1 ↦ by
    rw [(hf t ht ht1).1]; exact (hf t ht ht1).2
  refine ⟨fun t ht ht1 ↦ ⟨hreal t ht ht1, hfpos t ht ht1⟩,
    ⟨C, hC, fun t ht ht1 ↦ by
      have := (hup t ht ht1).2; rw [← (hf t ht ht1).1] at this; simpa using this⟩, ?_⟩
  -- the limit
  have hml : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ht ↦ ⟨ht.1, ht.2.le⟩
  rw [tendsto_order]
  constructor
  · intro y hy
    -- a point where `H` exceeds `(y + Hm)/2`
    have hne : (Set.image2 (n74_b_H 1 a b c ε₁ ε₂) (Set.Ici 0) (Set.Ici 0)).Nonempty :=
      ⟨_, 0, Set.mem_Ici.2 le_rfl, 0, Set.mem_Ici.2 le_rfl, rfl⟩
    obtain ⟨_, ⟨U₀, hU₀, V₀, hV₀, rfl⟩, hUV⟩ := exists_lt_of_lt_csSup hne
      (show (y + Hm) / 2 < Hm by linarith)
    have hU₀' : 0 ≤ U₀ := hU₀
    have hV₀' : 0 ≤ V₀ := hV₀
    -- continuity of `H` at `(U₀, V₀)`
    have hcont : Continuous fun p : ℝ × ℝ ↦ n74_b_H 1 a b c ε₁ ε₂ p.1 p.2 := by
      have hB : Continuous n74_b_B := continuous_iff_continuousAt.2 fun u ↦
        (n74_b_hasDerivAt_B u).continuousAt
      unfold n74_b_H n74_b_w n74_b_Q
      simp only [show ¬ Even 1 from by decide, ite_false]
      fun_prop
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuous_iff.1 hcont (U₀, V₀)
      (n74_b_H 1 a b c ε₁ ε₂ U₀ V₀ - (y + Hm) / 2) (by linarith)
    -- the lattice point `(⌈U₀/t⌉, ⌈V₀/t⌉)`
    set K₀ := |(d : ℝ)| * (U₀ + 1) + |(e : ℝ)| * (V₀ + 1)
    have hg : Tendsto (fun t : ℝ ↦ (y + Hm) / 2 - t * K₀ / 2 - 2 * C₂ * t +
        2 * (t * Real.log t)) (𝓝[>] 0) (𝓝 ((y + Hm) / 2)) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)
      convert ((tendsto_const_nhds.sub ((h0.mul_const K₀).div_const 2)).sub
        (h0.const_mul (2 * C₂))).add (hml.const_mul 2) using 2 <;> simp
    have hev2 := (tendsto_order.1 hg).1 y (by linarith)
    have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ ∧ t < 1 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hδ one_pos)) fun t ht ↦
        ⟨ht.2.trans_le (min_le_left _ _), ht.2.trans_le (min_le_right _ _)⟩
    filter_upwards [hev1, hev2, hev3] with t ⟨ht, ht1⟩ h2 hδt'
    have hδt := hδt'.1
    set m := ⌈U₀ / t⌉₊
    set n := ⌈V₀ / t⌉₊
    have hm1 : U₀ ≤ m * t := by
      have := Nat.le_ceil (U₀ / t); rwa [div_le_iff₀ ht] at this
    have hm2 : (m : ℝ) * t < U₀ + t := by
      have := Nat.ceil_lt_add_one (div_nonneg hU₀' ht.le)
      have : (m : ℝ) < U₀ / t + 1 := this
      calc (m : ℝ) * t < (U₀ / t + 1) * t := by gcongr
        _ = U₀ + t := by field_simp
    have hn1 : V₀ ≤ n * t := by
      have := Nat.le_ceil (V₀ / t); rwa [div_le_iff₀ ht] at this
    have hn2 : (n : ℝ) * t < V₀ + t := by
      have := Nat.ceil_lt_add_one (div_nonneg hV₀' ht.le)
      have : (n : ℝ) < V₀ / t + 1 := this
      calc (n : ℝ) * t < (V₀ / t + 1) * t := by gcongr
        _ = V₀ + t := by field_simp
    have hdist : dist ((m : ℝ) * t, (n : ℝ) * t) (U₀, V₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hHt := hδH _ hdist
    rw [Real.dist_eq, abs_lt] at hHt
    have hHmn : (y + Hm) / 2 < n74_b_H 1 a b c ε₁ ε₂ (m * t) (n * t) := by
      simp only at hHt; linarith
    have hl := hlow t ht ht1 m n
    simp only [Nat.cast_one, one_mul, one_pow] at hl
    have hlog_le : Real.log ‖n74_b_term 1 t 1 1 a b c d e ε₁ ε₂ (m, n)‖ ≤
        Real.log ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ :=
      Real.log_le_log (hterm_pos t ht _) (hterm_le t ht ht1 m n)
    have hK : |(d : ℝ)| * (m * t) + |(e : ℝ)| * (n * t) ≤ K₀ := by
      have := abs_nonneg (d : ℝ); have := abs_nonneg (e : ℝ)
      simp only [K₀]
      nlinarith
    have hlt : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    rw [hlt] at hl
    have h3 : n74_b_H 1 a b c ε₁ ε₂ (m * t) (n * t) / t - K₀ / 2 - 2 * C₂ + 2 * Real.log t ≤
        Real.log ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ := by linarith
    have h5 := mul_le_mul_of_nonneg_left h3 ht.le
    have h4 : t * (n74_b_H 1 a b c ε₁ ε₂ (m * t) (n * t) / t - K₀ / 2 - 2 * C₂ +
        2 * Real.log t) = n74_b_H 1 a b c ε₁ ε₂ (m * t) (n * t) - t * K₀ / 2 - 2 * C₂ * t +
        2 * (t * Real.log t) := by field_simp
    rw [h4] at h5
    linarith
  · intro y hy
    have hg : Tendsto (fun t : ℝ ↦ t * Real.log C - 4 * (t * Real.log t) + Hm) (𝓝[>] 0)
        (𝓝 Hm) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)
      convert ((h0.mul_const (Real.log C)).sub (hml.const_mul 4)).add_const Hm using 2 <;> simp
    filter_upwards [hev1, (tendsto_order.1 hg).2 y hy] with t ⟨ht, ht1⟩ h2
    have hb := (hup t ht ht1).2
    rw [← (hf t ht ht1).1] at hb
    have hl := Real.log_le_log (hfpos t ht ht1) hb
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hC.ne' (by positivity), Real.log_pow] at hl
    have : t * Real.log ‖n74_b_f 1 t 1 1 a b c d e ε₁ ε₂‖ ≤
        t * Real.log C - 4 * (t * Real.log t) + Hm := by
      have h7 := mul_le_mul_of_nonneg_left hl ht.le
      have h8 : t * (Hm / ((1 : ℕ) ^ 2 * t)) = Hm := by field_simp; simp
      push_cast at h7 h8 ⊢
      nlinarith
    linarith

end MockTheta.N74
