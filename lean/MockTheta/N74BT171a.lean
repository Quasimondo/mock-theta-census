module

public import MockTheta.N74BT168
public import MockTheta.N74AT161
public import MockTheta.N55CP168
import Mathlib.Tactic

/-!
# v174 Theorem 171, part 1: the decomposition and the tail

For `F₁ = (−q)_m`, `F₂ = 1/(−q)_n`, `c = 2`, `s₂ = +1`, `e = 2l`: the term `(m, n)` is
`s₁^m q^{(am²+dm)/2}(−q)_m·T_n(e + 2bm)`; `H_even` is the function of Lemma P168, so
`max H_even = π²/15`, and the terms with `m ≥ m₀ = 6N` add up to at most `C·t²·e^{π²/(15N²t)}`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `(am² + dm)/2`. -/
def n74_b_Em (a d : ℤ) (m : ℕ) : ℤ := (a * m ^ 2 + d * m) / 2

/-- `A_m = s₁^m q^{(am²+dm)/2}(−q)_m` at `q = ζe^{−t}`. -/
def n74_b_A171 (ζ : ℂ) (t : ℝ) (s₁ : ℂ) (a d : ℤ) (m : ℕ) : ℂ :=
  s₁ ^ m * (ζ * cexp (-t)) ^ n74_b_Em a d m * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m

/-- The limit of `A_m`: `s₁^m ζ^{(am²+dm)/2}(−ζ; ζ)_m`. -/
def n74_b_A171z (ζ : ℂ) (s₁ : ℂ) (a d : ℤ) (m : ℕ) : ℂ :=
  s₁ ^ m * ζ ^ n74_b_Em a d m * qPochhammer (-ζ) ζ m

lemma n74_b_two_Em {a d : ℤ} (had : Even (a - d)) (m : ℕ) :
    2 * n74_b_Em a d m = a * m ^ 2 + d * m := by
  unfold n74_b_Em
  refine Int.mul_ediv_cancel' ?_
  obtain ⟨r, hr⟩ := had
  obtain ⟨s, hs⟩ := Int.even_mul_pred_self m
  refine ⟨a * s + d * m + r * m, ?_⟩
  have : (m : ℤ) * (m - 1) = s + s := hs
  have ha : a = d + r + r := by linarith
  subst ha
  have hm2 : (m : ℤ) ^ 2 = 2 * s + m := by linear_combination this
  rw [hm2]; ring

lemma n74_b_kfE171 {a d : ℤ} (b : ℤ) (had : Even (a - d)) (l m n : ℕ) :
    kf_E a b 2 d (2 * l) m n = n74_b_Em a d m + ((n : ℤ) ^ 2 + (l + b * m) * n) := by
  have h1 := kf_two_E (b := b) (c := 2) (e := 2 * l) had (by simp [Int.even_sub]) m n
  have h2 := n74_b_two_Em had m
  linarith

lemma n74_b_term171 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a d : ℤ}
    (b : ℤ) (had : Even (a - d)) (s₁ : ℂ) (t : ℝ) (l m n : ℕ) :
    n74_b_term ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 (m, n) =
      n74_b_A171 ζ t s₁ a d m * n74_a_T ζ t (l + b * m) n := by
  have hq : ζ * cexp (-t) ≠ 0 := mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)
  unfold n74_b_term n74_b_F n74_b_A171 n74_a_T
  rw [n74_b_kfE171 b had, zpow_add₀ hq, one_pow, mul_one]
  simp only [neg_neg, zpow_one, zpow_neg]
  push_cast
  ring

/-- `H_even` for these factors is the function of Lemma P168. -/
lemma n74_b_H171 {N : ℕ} (hev : Even N) (a b : ℤ) (U V : ℝ) :
    n74_b_H N a b 2 (-1) 1 U V = n55c_H a b U V := by
  simp only [n74_b_H, n74_b_w, hev, if_true, n74_b_Q, n55c_H, n55c_A, n57c_A]
  push_cast; ring

lemma n74_b_Hmax171 {N : ℕ} (hev : Even N) {a b : ℤ} (ha : 1 ≤ a) (hb : -1 ≤ b) :
    n74_b_Hmax N a b 2 (-1) 1 = π ^ 2 / 15 := by
  obtain ⟨hmono, hD0, hDpos, hle, hval, -⟩ := n55c_lemmaP168
  refine IsGreatest.csSup_eq ⟨⟨0, Set.mem_Ici.2 le_rfl, Real.log goldenRatio,
    Set.mem_Ici.2 (Real.log_nonneg one_lt_goldenRatio.le), ?_⟩, ?_⟩
  · rw [n74_b_H171 hev, hval]
  · rintro x ⟨U, hU, V, hV, rfl⟩
    rw [n74_b_H171 hev]
    have h := hle a b U V (by exact_mod_cast ha) (by exact_mod_cast hb) hU hV
    have : 0 ≤ n55c_D U := by
      rcases eq_or_lt_of_le (Set.mem_Ici.1 hU) with h0 | h0
      · rw [← h0, hD0]
      · exact (hDpos U h0).1.le
    linarith

lemma n74_b_xlog_le {x : ℝ} (hx : 0 < x) : x * Real.log (1 / x) ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  have h2 : x * Real.log (1 / x) ≤ x * (1 / x - 1) := mul_le_mul_of_nonneg_left this hx.le
  have : x * (1 / x - 1) = 1 - x := by field_simp
  linarith

/-- The tail `m ≥ m₀ = 6N`: `Σ_{m≥m₀, n} |term| ≤ C·t²·e^{π²/(15N²t)}`. -/
lemma n74_b_tail171 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s₁ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) {a b : ℤ} (d e : ℤ) (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p ↦ ‖n74_b_term ζ t s₁ 1 a b 2 d e (-1) 1 p‖) ∧
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | 6 * (2 * M) ≤ p.1}.indicator
        (fun p ↦ ‖n74_b_term ζ t s₁ 1 a b 2 d e (-1) 1 p‖) p ≤
        C * t ^ 2 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) := by
  set N := 2 * M
  have hN : 0 < N := by omega
  have hev : Even N := ⟨M, by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hmono, hD0, hDpos, hle, -, -⟩ := n55c_lemmaP168
  obtain ⟨C, hC, hP⟩ := n74_b_P167 hN hζ hs₁ (Or.inl rfl) d e (by omega) two_pos hb2
    (Or.inr rfl) (Or.inl rfl) one_pos
  refine ⟨C * (6 * (N : ℝ) ^ 2) ^ 6, by positivity, fun t ht ht1 ↦ ?_⟩
  set x₀ := (N : ℝ) * ((6 * N : ℕ) * t)
  have hx₀ : 0 < x₀ := by positivity
  set S : Set (ℝ × ℝ) := {x | x₀ ≤ x.1}
  set Mt := π ^ 2 / 15 - x₀ * Real.log (1 / x₀)
  have hS : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N a b 2 (-1) 1 U V ≤ Mt := by
    intro U V hU hV hUV
    have hUV' : x₀ ≤ U := hUV
    rw [n74_b_H171 hev]
    have h1 := hle a b U V (by exact_mod_cast ha) (by exact_mod_cast hb) hU hV
    have h2 : n55c_D x₀ ≤ n55c_D U := hmono.monotoneOn (Set.mem_Ici.2 hx₀.le)
      (Set.mem_Ici.2 hU) hUV'
    have h3 := (hDpos x₀ hx₀).2
    simp only [Mt]; linarith
  obtain ⟨hs, hbound⟩ := hP S Mt hS t ht ht1
  refine ⟨hs, le_trans (le_of_eq ?_) (hbound.trans ?_)⟩
  · refine tsum_congr fun p ↦ ?_
    by_cases hp : 6 * N ≤ p.1
    · rw [Set.indicator_of_mem (show p ∈ {p : ℕ × ℕ | 6 * N ≤ p.1} from hp),
        Set.indicator_of_mem]
      show x₀ ≤ (N : ℝ) * (p.1 * t)
      have : ((6 * N : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast hp
      simp only [x₀]; gcongr
    · rw [Set.indicator_of_notMem (show p ∉ {p : ℕ × ℕ | 6 * N ≤ p.1} from hp),
        Set.indicator_of_notMem]
      show ¬ x₀ ≤ (N : ℝ) * (p.1 * t)
      have : (p.1 : ℝ) < ((6 * N : ℕ) : ℝ) := by exact_mod_cast not_le.1 hp
      simp only [x₀, not_le]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right this ht) hNr
  · have hmax : max Mt (-1) = Mt := max_eq_left (by
      have := n74_b_xlog_le hx₀
      have : 0 ≤ π ^ 2 / 15 := by positivity
      simp only [Mt]; linarith)
    rw [hmax]
    have hx₀e : x₀ = 6 * (N : ℝ) ^ 2 * t := by simp only [x₀]; push_cast; ring
    have hexp : Real.exp (Mt / ((N : ℝ) ^ 2 * t)) =
        Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) * x₀ ^ 6 := by
      have e1 : Mt / ((N : ℝ) ^ 2 * t) =
          π ^ 2 / (15 * (N : ℝ) ^ 2) / t + 6 * Real.log x₀ := by
        simp only [Mt]
        rw [one_div, Real.log_inv, hx₀e]
        field_simp
        ring
      rw [e1, Real.exp_add, ← Real.log_rpow hx₀, Real.exp_log (by positivity)]
      norm_cast
    rw [hexp, hx₀e]
    have : C / t ^ 4 * (Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) * (6 * (N : ℝ) ^ 2 * t) ^ 6) =
        C * (6 * (N : ℝ) ^ 2) ^ 6 * t ^ 2 * Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) := by
      field_simp
    rw [this]

end MockTheta.N74
