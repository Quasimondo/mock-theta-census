module

public import MockTheta.N74BP166b
public import MockTheta.N57CP174a
import Mathlib.Tactic

/-!
# v174 Lemma P167 and v173 Theorem 167: the termwise bound for the sign-twist double sums

`f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)} F₁(m)F₂(n)` with `E = (am² + 2bmn + cn² + dm + en)/2`,
`Q(u, v) = (au² + 2buv + cv²)/2` positive definite, `F_i(n) = (−q)_n^{−ε_i}`, `ε_i = ±1`, at
`q = ζe^{−t}`, `ζ` a primitive root of unity of order `N`.

The weight of one factor: `w(U) = εA(U)` for even `N` (Lemma P162 (d) of v168) and `w(U) = −εB(U)`
for odd `N` (Lemma P166 (a)), with `A(u) = π²/6 − Li₂(e^{−u})`, `B(u) = Li₂(−e^{−u}) + π²/12`:
`|log|F(n)| − w(Nnt)/(N²t)| ≤ C + log(1/t)`. So
`|term(m, n)| ≤ (C/t²)·exp(H(Nmt, Nnt)/(N²t))·e^{(|d|mt + |e|nt)/2}` with
`H = −Q + w₁(U) + w₂(V)`, and `H ≤ c₀ − λ(U² + V²)` (`Q ≥ (ac − b²)/(a + c)·(U² + V²)/2`,
`w ≤ π²/6 + U·log 2`). Summing over a region (counting the lattice points in a ball, a Gaussian
outside) gives Lemma P167, and Theorem 167 is its case `S` = the quadrant.
-/

@[expose] public section

open Finset Complex Real Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159

/-! ### Definitions -/

/-- `F_ε(n) = (−q)_n^{−ε}` at `q = ζe^{−t}`. -/
def n74_b_F (ζ : ℂ) (t : ℝ) (ε : ℤ) (n : ℕ) : ℂ :=
  (qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n) ^ (-ε)

/-- The term `s₁^m s₂^n q^{E(m,n)} F₁(m) F₂(n)` (`E = kf_E`, the integer part of the exponent,
which is the exponent when `a ≡ d`, `c ≡ e mod 2`). -/
def n74_b_term (ζ : ℂ) (t : ℝ) (s₁ s₂ : ℂ) (a b c d e ε₁ ε₂ : ℤ) (p : ℕ × ℕ) : ℂ :=
  s₁ ^ p.1 * s₂ ^ p.2 * (ζ * cexp (-t)) ^ kf_E a b c d e p.1 p.2 *
    n74_b_F ζ t ε₁ p.1 * n74_b_F ζ t ε₂ p.2

/-- The double sum `f`. -/
def n74_b_f (ζ : ℂ) (t : ℝ) (s₁ s₂ : ℂ) (a b c d e ε₁ ε₂ : ℤ) : ℂ :=
  ∑' p : ℕ × ℕ, n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p

/-- `Q(U, V) = (aU² + 2bUV + cV²)/2`. -/
def n74_b_Q (a b c : ℤ) (U V : ℝ) : ℝ := (a * U ^ 2 + 2 * b * U * V + c * V ^ 2) / 2

/-- The weight of one factor: `εA(U)` at even order, `−εB(U)` at odd order. -/
def n74_b_w (N : ℕ) (ε : ℤ) (U : ℝ) : ℝ :=
  if Even N then ε * n57c_A U else -(ε * n74_b_B U)

/-- `H = H_even` or `H_odd` by the parity of `N`: `−Q(U, V) + w₁(U) + w₂(V)`. -/
def n74_b_H (N : ℕ) (a b c ε₁ ε₂ : ℤ) (U V : ℝ) : ℝ :=
  -n74_b_Q a b c U V + n74_b_w N ε₁ U + n74_b_w N ε₂ V

/-- `max H` over the closed quadrant (`4π²κ_term`). -/
def n74_b_Hmax (N : ℕ) (a b c ε₁ ε₂ : ℤ) : ℝ :=
  sSup (Set.image2 (n74_b_H N a b c ε₁ ε₂) (Set.Ici 0) (Set.Ici 0))

/-! ### The weight -/

lemma n74_b_Li2R_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Li2R x :=
  tsum_nonneg fun m ↦ by positivity

lemma n74_b_A_nonneg {U : ℝ} (hU : 0 ≤ U) : 0 ≤ n57c_A U := by
  have := n57c_LiM_le hU; unfold n57c_A; linarith

lemma n74_b_A_le (U : ℝ) : n57c_A U ≤ π ^ 2 / 6 := by
  have := n74_b_Li2R_nonneg (Real.exp_pos (-U)).le; unfold n57c_A; linarith

lemma n74_b_B_le {U : ℝ} (hU : 0 ≤ U) : n74_b_B U ≤ U * Real.log 2 := by
  have := n74_b_B_lip le_rfl hU; rw [n74_b_B_zero] at this; linarith

lemma n74_b_w_le {N : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {U : ℝ} (hU : 0 ≤ U) :
    n74_b_w N ε U ≤ π ^ 2 / 6 + U * Real.log 2 := by
  have h2 : 0 ≤ U * Real.log 2 := mul_nonneg hU (Real.log_nonneg (by norm_num))
  have hA := n74_b_A_nonneg hU
  have hA2 := n74_b_A_le U
  have hB := n74_b_B_nonneg hU
  have hB2 := n74_b_B_le hU
  have hπ : 0 ≤ π ^ 2 / 6 := by positivity
  unfold n74_b_w
  split_ifs <;> rcases hε with rfl | rfl <;> push_cast <;> linarith

/-- `Q(U, V) ≥ (ac − b²)/(a + c)·(U² + V²)/2`. -/
lemma n74_b_Q_ge {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (U V : ℝ) :
    ((a * c - b ^ 2 : ℤ) : ℝ) / (a + c) * (U ^ 2 + V ^ 2) / 2 ≤ n74_b_Q a b c U V := by
  have hac : (0 : ℝ) < a + c := by have : (0 : ℝ) < a := by exact_mod_cast ha
                                   have : (0 : ℝ) < c := by exact_mod_cast hc
                                   linarith
  unfold n74_b_Q
  rw [div_le_div_iff_of_pos_right two_pos, div_mul_eq_mul_div, div_le_iff₀ hac]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) * U + b * V), sq_nonneg ((b : ℝ) * U + c * V)]

/-- `λ = (ac − b²)/(4(a + c))`. -/
def n74_b_lam (a b c : ℤ) : ℝ := ((a * c - b ^ 2 : ℤ) : ℝ) / (a + c) / 4

/-- `c₀ = π²/3 + (log 2)²/λ`. -/
def n74_b_c0 (a b c : ℤ) : ℝ := π ^ 2 / 3 + Real.log 2 ^ 2 / n74_b_lam a b c

lemma n74_b_lam_pos {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    0 < n74_b_lam a b c := by
  have : (0 : ℝ) < ((a * c - b ^ 2 : ℤ) : ℝ) := by exact_mod_cast (by linarith)
  have : (0 : ℝ) < a := by exact_mod_cast ha
  have : (0 : ℝ) < c := by exact_mod_cast hc
  unfold n74_b_lam; positivity

/-- `H(U, V) ≤ c₀ − λ(U² + V²)` on the quadrant. -/
lemma n74_b_H_le {N : ℕ} {a b c ε₁ ε₂ : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n74_b_H N a b c ε₁ ε₂ U V ≤ n74_b_c0 a b c - n74_b_lam a b c * (U ^ 2 + V ^ 2) := by
  have hl := n74_b_lam_pos ha hc hb
  have hQ := n74_b_Q_ge (b := b) ha hc U V
  have hw1 := n74_b_w_le (N := N) hε₁ hU
  have hw2 := n74_b_w_le (N := N) hε₂ hV
  have e : ((a * c - b ^ 2 : ℤ) : ℝ) / (a + c) * (U ^ 2 + V ^ 2) / 2 =
      2 * n74_b_lam a b c * (U ^ 2 + V ^ 2) := by unfold n74_b_lam; ring
  rw [e] at hQ
  have k1 : U * Real.log 2 ≤
      n74_b_lam a b c * U ^ 2 / 2 + Real.log 2 ^ 2 / (2 * n74_b_lam a b c) := by
    rw [← sub_nonneg]
    have : n74_b_lam a b c * U ^ 2 / 2 + Real.log 2 ^ 2 / (2 * n74_b_lam a b c) -
        U * Real.log 2 = (n74_b_lam a b c * U - Real.log 2) ^ 2 / (2 * n74_b_lam a b c) := by
      field_simp; ring
    rw [this]; positivity
  have k2 : V * Real.log 2 ≤
      n74_b_lam a b c * V ^ 2 / 2 + Real.log 2 ^ 2 / (2 * n74_b_lam a b c) := by
    rw [← sub_nonneg]
    have : n74_b_lam a b c * V ^ 2 / 2 + Real.log 2 ^ 2 / (2 * n74_b_lam a b c) -
        V * Real.log 2 = (n74_b_lam a b c * V - Real.log 2) ^ 2 / (2 * n74_b_lam a b c) := by
      field_simp; ring
    rw [this]; positivity
  have e2 : Real.log 2 ^ 2 / n74_b_lam a b c = 2 * (Real.log 2 ^ 2 / (2 * n74_b_lam a b c)) := by
    field_simp
  unfold n74_b_H n74_b_c0
  rw [e2]
  nlinarith

lemma n74_b_H_zero (N : ℕ) (a b c ε₁ ε₂ : ℤ) : n74_b_H N a b c ε₁ ε₂ 0 0 = 0 := by
  simp [n74_b_H, n74_b_Q, n74_b_w, n57c_A, n74_b_B_zero, Li2R_one]

lemma n74_b_Hmax_bdd {N : ℕ} {a b c ε₁ ε₂ : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    BddAbove (Set.image2 (n74_b_H N a b c ε₁ ε₂) (Set.Ici 0) (Set.Ici 0)) := by
  refine ⟨n74_b_c0 a b c, ?_⟩
  rintro _ ⟨U, hU, V, hV, rfl⟩
  have := n74_b_H_le (N := N) ha hc hb hε₁ hε₂ (Set.mem_Ici.1 hU) (Set.mem_Ici.1 hV)
  have : 0 ≤ n74_b_lam a b c * (U ^ 2 + V ^ 2) := by
    have := n74_b_lam_pos ha hc hb; positivity
  linarith

lemma n74_b_H_le_Hmax {N : ℕ} {a b c ε₁ ε₂ : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n74_b_H N a b c ε₁ ε₂ U V ≤ n74_b_Hmax N a b c ε₁ ε₂ :=
  le_csSup (n74_b_Hmax_bdd ha hc hb hε₁ hε₂) ⟨U, hU, V, hV, rfl⟩

lemma n74_b_Hmax_nonneg {N : ℕ} {a b c ε₁ ε₂ : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) : 0 ≤ n74_b_Hmax N a b c ε₁ ε₂ := by
  have := n74_b_H_le_Hmax (N := N) ha hc hb hε₁ hε₂ le_rfl le_rfl
  rwa [n74_b_H_zero] at this

/-! ### The factors and the terms -/

lemma n74_b_poch_ne_all {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (n : ℕ) : qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n ≠ 0 := by
  rw [n55d_negPoch_eq]
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  rw [n57c_q_pow]
  intro h
  have h1 := n57c_one_sub_le_norm (n74_b_norm_zeta_pow hN hζ (i + 1))
    (Real.exp_pos (-(((i + 1 : ℕ) : ℝ) * t))).le
  rw [h, norm_zero] at h1
  have : Real.exp (-(((i + 1 : ℕ) : ℝ) * t)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  linarith

/-- The two-sided bound `|log|F_ε(n)| − w(Nnt)/(N²t)| ≤ C + log(1/t)` at every order. -/
lemma n74_b_F_log {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ n : ℕ,
      |Real.log ‖n74_b_F ζ t ε n‖ - n74_b_w N ε (N * (n * t)) / (N ^ 2 * t)| ≤
        C + Real.log (1 / t) := by
  have hlogP : ∀ t : ℝ, 0 < t → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ n : ℕ,
      Real.log ‖n74_b_F ζ t ε n‖ =
        -ε * Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ := by
    intro t ht ε hε n
    rw [n74_b_F, norm_zpow, Real.log_zpow]; push_cast; ring
  rcases Nat.even_or_odd N with hev | hodd
  · obtain ⟨M, hM⟩ := hev
    have hNM : N = 2 * M := by omega
    subst hNM
    have hM0 : 0 < M := by omega
    obtain ⟨C, hC⟩ := (n57c_lemmaP162d hζ hM0).1
    have hC0 : 0 ≤ C := by
      have := (hC 1 one_pos le_rfl 0).1
      simp at this; linarith [abs_nonneg (0 : ℝ)]
    refine ⟨C, hC0, fun t ht ht1 ε hε n ↦ ?_⟩
    have h := (hC t ht ht1 n).1
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    rw [n57c_integral_log (by positivity) (by positivity)] at h
    rw [hlogP t ht ε hε, n74_b_w, if_pos (by simp)]
    have e : 1 / (2 * (M : ℝ) * t) * ((Li2R (Real.exp (-(2 * M * (n * t)))) - π ^ 2 / 6) /
        (2 * M)) = -(n57c_A (((2 * M : ℕ) : ℝ) * (n * t)) / (((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
      unfold n57c_A; push_cast; field_simp; ring
    rw [e] at h
    have : -(ε : ℝ) * Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        ε * n57c_A (((2 * M : ℕ) : ℝ) * (n * t)) / (((2 * M : ℕ) : ℝ) ^ 2 * t) =
        -(ε : ℝ) * (Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
          -(n57c_A (((2 * M : ℕ) : ℝ) * (n * t)) / (((2 * M : ℕ) : ℝ) ^ 2 * t))) := by ring
    rw [this, abs_mul]
    rcases hε with rfl | rfl <;> simpa using h
  · obtain ⟨C, hC0, hC⟩ := n74_b_P166a_B hodd hζ
    refine ⟨C, hC0, fun t ht ht1 ε hε n ↦ ?_⟩
    have h := hC t ht n
    have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    rw [hlogP t ht ε hε, n74_b_w, if_neg (Nat.not_even_iff_odd.2 hodd)]
    have : -(ε : ℝ) * Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        -(ε * n74_b_B (N * (n * t))) / (N ^ 2 * t) =
        -(ε : ℝ) * (Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
          n74_b_B (N * (n * t)) / (N ^ 2 * t)) := by ring
    have hε1 : |-(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [this, abs_mul, hε1, one_mul]
    linarith

lemma n74_b_two_kfE_ge (a b c d e : ℤ) (m n : ℤ) :
    a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n - 1 ≤ 2 * kf_E a b c d e m n := by
  unfold kf_E
  omega

lemma n74_b_norm_s {s : ℂ} (hs : s = 1 ∨ s = -1) (k : ℕ) : ‖s ^ k‖ = 1 := by
  rcases hs with rfl | rfl <;> simp

/-- The pointwise bound of the terms. -/
lemma n74_b_term_le {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (a b c d e : ℤ) {ε₁ ε₂ : ℤ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ (m, n)‖ ≤ C / t ^ 2 *
        Real.exp (n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) +
          (|(d : ℝ)| * (m * t) + |(e : ℝ)| * (n * t)) / 2) := by
  obtain ⟨C, hC0, hC⟩ := n74_b_F_log hN hζ
  refine ⟨Real.exp (1 / 2 + 2 * C), Real.exp_pos _, fun t ht ht1 m n ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hF : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ k : ℕ,
      ‖n74_b_F ζ t ε k‖ ≤ Real.exp (n74_b_w N ε (N * (k * t)) / (N ^ 2 * t) + C +
        Real.log (1 / t)) := by
    intro ε hε k
    have hpos : 0 < ‖n74_b_F ζ t ε k‖ := by
      rw [n74_b_F, norm_zpow]
      exact zpow_pos (norm_pos_iff.2 (n74_b_poch_ne_all hN hζ ht k)) _
    rw [← Real.exp_log hpos]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hC t ht ht1 ε hε k)).2]
  have hq : ‖(ζ * cexp (-t)) ^ kf_E a b c d e m n‖ ≤
      Real.exp (-(t * ((a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n : ℤ) : ℝ)) / 2 +
        t / 2) := by
    rw [norm_zpow, n74_b_norm_q hN hζ, ← Real.rpow_intCast, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := n74_b_two_kfE_ge a b c d e m n
    have h : (((a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n : ℤ) : ℝ)) - 1 ≤
        2 * (kf_E a b c d e m n : ℝ) := by exact_mod_cast this
    nlinarith
  unfold n74_b_term
  simp only [norm_mul, n74_b_norm_s hs₁, n74_b_norm_s hs₂, one_mul]
  refine (mul_le_mul (mul_le_mul hq (hF ε₁ hε₁ m) (norm_nonneg _) (Real.exp_pos _).le)
    (hF ε₂ hε₂ n) (norm_nonneg _) (by positivity)).trans ?_
  simp only [← Real.exp_add]
  have ht2 : C / 1 = C := div_one C
  have hexp : Real.exp (2 * Real.log (1 / t)) = 1 / t ^ 2 := by
    rw [show (2 : ℝ) * Real.log (1 / t) = Real.log ((1 / t) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]; ring
  rw [show Real.exp (1 / 2 + 2 * C) / t ^ 2 = Real.exp (1 / 2 + 2 * C + 2 * Real.log (1 / t)) by
    rw [Real.exp_add _ (2 * Real.log (1 / t)), hexp]; ring, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hd : -(t * d * m) ≤ |(d : ℝ)| * (m * t) := by
    have := neg_abs_le (d : ℝ); have : (0 : ℝ) ≤ t * m := by positivity
    nlinarith
  have he : -(t * e * n) ≤ |(e : ℝ)| * (n * t) := by
    have := neg_abs_le (e : ℝ); have : (0 : ℝ) ≤ t * n := by positivity
    nlinarith
  have hQ : n74_b_Q a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) =
      t * (a * m ^ 2 + 2 * b * m * n + c * n ^ 2) / 2 := by
    unfold n74_b_Q; field_simp
  have hQ' : -n74_b_Q a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) =
      -(t * (a * m ^ 2 + 2 * b * m * n + c * n ^ 2) / 2) := by rw [neg_div, hQ]
  unfold n74_b_H
  rw [add_div, add_div, hQ']
  push_cast
  nlinarith

/-! ### Gaussian sums -/

lemma n74_b_inv_one_sub_exp {x : ℝ} (hx : 0 < x) : 1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 1 / x) * (1 - Real.exp (-x)) = (x + 1) / x * (1 - Real.exp (-x)) := by
    field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hx]
  nlinarith [Real.exp_pos (-x)]

/-- `Σ_m e^{−αm²t + βmt} ≤ e^{β²/(2α)}(1 + 2/α)/t` for `0 < t ≤ 1`. -/
lemma n74_b_gauss {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun m : ℕ ↦ Real.exp (-(α * m ^ 2 * t) + β * m * t)) ∧
      ∑' m : ℕ, Real.exp (-(α * m ^ 2 * t) + β * m * t) ≤
        Real.exp (β ^ 2 / (2 * α)) * (1 + 2 / α) / t := by
  set r := Real.exp (-(α * t / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hpt : ∀ m : ℕ, Real.exp (-(α * m ^ 2 * t) + β * m * t) ≤
      Real.exp (β ^ 2 / (2 * α)) * r ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    have k : β * m ≤ α * m ^ 2 / 2 + β ^ 2 / (2 * α) := by
      rw [← sub_nonneg]
      have : α * m ^ 2 / 2 + β ^ 2 / (2 * α) - β * m = (α * m - β) ^ 2 / (2 * α) := by
        field_simp; ring
      rw [this]; positivity
    have k2 : β ^ 2 / (2 * α) * t ≤ β ^ 2 / (2 * α) := by
      have : 0 ≤ β ^ 2 / (2 * α) := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ α * t by positivity)]
  have hg : Summable fun m : ℕ ↦ Real.exp (β ^ 2 / (2 * α)) * r ^ m :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hs : Summable (fun m : ℕ ↦ Real.exp (-(α * m ^ 2 * t) + β * m * t)) :=
    Summable.of_nonneg_of_le (fun m ↦ (Real.exp_pos _).le) hpt hg
  refine ⟨hs, (hs.tsum_le_tsum hpt hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have h1 := n74_b_inv_one_sub_exp (show 0 < α * t / 2 by positivity)
  have h2 : 1 + 1 / (α * t / 2) ≤ (1 + 2 / α) / t := by
    rw [le_div_iff₀ ht]
    have : (1 + 1 / (α * t / 2)) * t = t + 2 / α := by field_simp
    rw [this]; linarith
  rw [mul_div_assoc]
  gcongr
  rw [← one_div]; linarith

/-- The double Gaussian sum. -/
lemma n74_b_gauss2 {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ Real.exp (-(α * p.1 ^ 2 * t) + β * p.1 * t) *
      Real.exp (-(α * p.2 ^ 2 * t) + γ * p.2 * t)) ∧
    ∑' p : ℕ × ℕ, Real.exp (-(α * p.1 ^ 2 * t) + β * p.1 * t) *
      Real.exp (-(α * p.2 ^ 2 * t) + γ * p.2 * t) ≤
      Real.exp (β ^ 2 / (2 * α)) * (1 + 2 / α) * (Real.exp (γ ^ 2 / (2 * α)) * (1 + 2 / α)) /
        t ^ 2 := by
  obtain ⟨s1, t1⟩ := n74_b_gauss hα hβ ht ht1
  obtain ⟨s2, t2⟩ := n74_b_gauss hα hγ ht ht1
  have n1 : Summable fun m : ℕ ↦ ‖Real.exp (-(α * m ^ 2 * t) + β * m * t)‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using s1
  have n2 : Summable fun m : ℕ ↦ ‖Real.exp (-(α * m ^ 2 * t) + γ * m * t)‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using s2
  refine ⟨summable_mul_of_summable_norm n1 n2, ?_⟩
  rw [← tsum_mul_tsum_of_summable_norm n1 n2]
  calc _ ≤ Real.exp (β ^ 2 / (2 * α)) * (1 + 2 / α) / t *
        (Real.exp (γ ^ 2 / (2 * α)) * (1 + 2 / α) / t) :=
        mul_le_mul t1 t2 (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-! ### Lemma P167 -/

lemma n74_b_exp_neg_inv_le {x : ℝ} (hx : 0 < x) : Real.exp (-(1 / x)) ≤ x := by
  have h := Real.add_one_le_exp (1 / x)
  have h2 : Real.exp (-(1 / x)) * Real.exp (1 / x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 1 / x * x = 1 := by field_simp
  nlinarith [Real.exp_pos (-(1 / x)), Real.exp_pos (1 / x)]

/-- The global bound `|term(m, n)| ≤ (C/t²)e^{c₀/(N²t)}·g₁(m)g₂(n)` with Gaussian `g_i`. -/
lemma n74_b_term_le_gauss {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (d e : ℤ) (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {C₁ : ℝ}
    (hterm : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ (m, n)‖ ≤ C₁ / t ^ 2 *
        Real.exp (n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) +
          (|(d : ℝ)| * (m * t) + |(e : ℝ)| * (n * t)) / 2))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {L : ℝ} (m n : ℕ)
    (hH : n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) ≤
      L - n74_b_lam a b c / 2 * ((N * (m * t)) ^ 2 + (N * (n * t)) ^ 2)) :
    ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ (m, n)‖ ≤ C₁ / t ^ 2 * Real.exp (L / (N ^ 2 * t)) *
      (Real.exp (-(n74_b_lam a b c / 2 * m ^ 2 * t) + |(d : ℝ)| / 2 * m * t) *
        Real.exp (-(n74_b_lam a b c / 2 * n ^ 2 * t) + |(e : ℝ)| / 2 * n * t)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (hterm t ht ht1 m n).trans ?_
  rw [mul_assoc]
  have hC₁ : 0 ≤ C₁ / t ^ 2 := by
    have := (norm_nonneg _).trans (hterm t ht ht1 0 0)
    by_contra h; push_neg at h
    have : C₁ / t ^ 2 * Real.exp (n74_b_H N a b c ε₁ ε₂ (N * (0 * t)) (N * (0 * t)) /
        (N ^ 2 * t) + (|(d : ℝ)| * (0 * t) + |(e : ℝ)| * (0 * t)) / 2) < 0 :=
      mul_neg_of_neg_of_pos h (Real.exp_pos _)
    push_cast at this; linarith
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := hH
  have e1 : (L - n74_b_lam a b c / 2 * ((N * (m * t)) ^ 2 + (N * (n * t)) ^ 2)) / (N ^ 2 * t) =
      L / (N ^ 2 * t) - n74_b_lam a b c / 2 * (m ^ 2 * t) - n74_b_lam a b c / 2 * (n ^ 2 * t) := by
    field_simp; ring
  have h2 : n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) ≤
      L / (N ^ 2 * t) - n74_b_lam a b c / 2 * (m ^ 2 * t) - n74_b_lam a b c / 2 * (n ^ 2 * t) := by
    rw [← e1]; exact div_le_div_of_nonneg_right h (by positivity)
  nlinarith

/-- **Lemma P167** (main estimate). -/
theorem n74_b_P167 {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (d e : ℤ) (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℝ × ℝ)) (M : ℝ),
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N a b c ε₁ ε₂ U V ≤ M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        Summable (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) ∧
        ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
          (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) p ≤
          C / t ^ 4 * Real.exp (max M (-K) / (N ^ 2 * t)) := by
  obtain ⟨C₁, hC₁, hterm⟩ := n74_b_term_le hN hζ hs₁ hs₂ a b c d e hε₁ hε₂
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set lam := n74_b_lam a b c with hlam
  set c₀ := n74_b_c0 a b c with hc₀
  have hl : 0 < lam := n74_b_lam_pos ha hc hb
  have hc0 : 0 < c₀ := by
    rw [hc₀, n74_b_c0]; have := Real.pi_pos; positivity
  set R := Real.sqrt (2 * (c₀ + K + 1) / lam) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 * (c₀ + K + 1) / lam := Real.sq_sqrt (by positivity)
  set D := Real.exp ((|(d : ℝ)| + |(e : ℝ)|) * R / (2 * N))
  set α := lam / 2
  have hα : 0 < α := by positivity
  set Γ := Real.exp ((|(d : ℝ)| / 2) ^ 2 / (2 * α)) * (1 + 2 / α) *
    (Real.exp ((|(e : ℝ)| / 2) ^ 2 / (2 * α)) * (1 + 2 / α))
  have hΓ : 0 < Γ := by positivity
  refine ⟨(R / N + 1) ^ 2 * C₁ * D + C₁ * Γ * N ^ 2, by positivity,
    fun S M hM t ht ht1 ↦ ?_⟩
  -- the Gaussian bound
  have hH : ∀ L, (∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_H N a b c ε₁ ε₂ U V ≤ L - lam / 2 *
      (U ^ 2 + V ^ 2)) → ∀ m n : ℕ, n74_b_H N a b c ε₁ ε₂ (N * (m * t)) (N * (n * t)) ≤
      L - lam / 2 * ((N * (m * t)) ^ 2 + (N * (n * t)) ^ 2) :=
    fun L hL m n ↦ hL _ _ (by positivity) (by positivity)
  obtain ⟨hG, hGs⟩ := n74_b_gauss2 hα (by positivity : (0 : ℝ) ≤ |(d : ℝ)| / 2)
    (by positivity : (0 : ℝ) ≤ |(e : ℝ)| / 2) ht ht1
  set g : ℕ × ℕ → ℝ := fun p ↦ Real.exp (-(α * p.1 ^ 2 * t) + |(d : ℝ)| / 2 * p.1 * t) *
    Real.exp (-(α * p.2 ^ 2 * t) + |(e : ℝ)| / 2 * p.2 * t) with hg
  have hglob : ∀ p : ℕ × ℕ, ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖ ≤
      C₁ / t ^ 2 * Real.exp (c₀ / (N ^ 2 * t)) * g p := by
    rintro ⟨m, n⟩
    refine n74_b_term_le_gauss hN hζ hs₁ hs₂ d e ha hc hb hε₁ hε₂ hterm ht ht1 m n
      (hH c₀ (fun U V hU hV ↦ ?_) m n)
    have := n74_b_H_le (N := N) ha hc hb hε₁ hε₂ hU hV
    have : 0 ≤ lam / 2 * (U ^ 2 + V ^ 2) := by positivity
    linarith
  have hsum : Summable (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hglob (hG.mul_left _)
  refine ⟨hsum, ?_⟩
  -- the dominating function
  set B := ⌊R / (N * t)⌋₊ + 1
  set κ := C₁ / t ^ 2 * D * Real.exp (M / (N ^ 2 * t))
  set Φ₁ : ℕ × ℕ → ℝ := fun p ↦ if p ∈ range B ×ˢ range B then κ else 0
  set Φ₂ : ℕ × ℕ → ℝ := fun p ↦ C₁ / t ^ 2 * Real.exp ((-K - 1) / (N ^ 2 * t)) * g p
  have hΦ₁ : HasSum Φ₁ (∑ p ∈ range B ×ˢ range B, Φ₁ p) :=
    hasSum_sum_of_ne_finset_zero fun p hp ↦ if_neg hp
  have hΦ₁v : ∑ p ∈ range B ×ˢ range B, Φ₁ p = (B : ℝ) * B * κ := by
    rw [sum_congr rfl fun p hp ↦ if_pos hp, sum_const, card_product, card_range]; push_cast
    ring
  have hΦ₂ : Summable Φ₂ := hG.mul_left _
  have hpt : ∀ p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
      (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) p ≤ Φ₁ p + Φ₂ p := by
    rintro ⟨m, n⟩
    have hΦ₁0 : 0 ≤ Φ₁ (m, n) := by
      simp only [Φ₁]; split_ifs
      · have := (norm_nonneg _).trans (hglob (0, 0))
        have hc1 : 0 ≤ C₁ / t ^ 2 := by
          by_contra h; push_neg at h
          have : C₁ / t ^ 2 * Real.exp (c₀ / (N ^ 2 * t)) * g (0, 0) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (Real.exp_pos _)) (by positivity)
          linarith
        positivity
      · exact le_rfl
    have hΦ₂0 : 0 ≤ Φ₂ (m, n) := by simp only [Φ₂, g]; positivity
    by_cases hS : ((N : ℝ) * (m * t), (N : ℝ) * (n * t)) ∈ S
    · rw [Set.indicator_of_mem (show (m, n) ∈ {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t),
        (N : ℝ) * (p.2 * t)) ∈ S} from hS)]
      set U := (N : ℝ) * (m * t)
      set V := (N : ℝ) * (n * t)
      have hU : 0 ≤ U := by positivity
      have hV : 0 ≤ V := by positivity
      by_cases hball : U ^ 2 + V ^ 2 ≤ R ^ 2
      · have hUR : U ≤ R := by nlinarith
        have hVR : V ≤ R := by nlinarith
        have hmB : m < B := by
          have : (m : ℝ) ≤ R / (N * t) := by
            rw [le_div_iff₀ (by positivity)]; simp only [U] at hUR; linarith
          have := Nat.lt_floor_add_one (R / (N * t))
          exact_mod_cast (show (m : ℝ) < B by push_cast [B]; linarith)
        have hnB : n < B := by
          have : (n : ℝ) ≤ R / (N * t) := by
            rw [le_div_iff₀ (by positivity)]; simp only [V] at hVR; linarith
          have := Nat.lt_floor_add_one (R / (N * t))
          exact_mod_cast (show (n : ℝ) < B by push_cast [B]; linarith)
        have h1 : Φ₁ (m, n) = κ := if_pos (mem_product.2 ⟨mem_range.2 hmB, mem_range.2 hnB⟩)
        rw [h1]
        refine le_add_of_le_of_nonneg ((hterm t ht ht1 m n).trans ?_) hΦ₂0
        have hHM := hM U V hU hV hS
        have hc1 : 0 ≤ C₁ / t ^ 2 := by positivity
        rw [show κ = C₁ / t ^ 2 * (D * Real.exp (M / (N ^ 2 * t))) by simp only [κ]; ring]
        refine mul_le_mul_of_nonneg_left ?_ hc1
        simp only [D, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have k1 : n74_b_H N a b c ε₁ ε₂ U V / (N ^ 2 * t) ≤ M / (N ^ 2 * t) :=
          div_le_div_of_nonneg_right hHM (by positivity)
        have k2 : |(d : ℝ)| * (m * t) ≤ |(d : ℝ)| * R / N := by
          rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [le_div_iff₀ hNr]; simp only [U] at hUR; linarith
        have k3 : |(e : ℝ)| * (n * t) ≤ |(e : ℝ)| * R / N := by
          rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [le_div_iff₀ hNr]; simp only [V] at hVR; linarith
        have k4 : (|(d : ℝ)| + |(e : ℝ)|) * R / (2 * N) =
            (|(d : ℝ)| * R / N + |(e : ℝ)| * R / N) / 2 := by
          field_simp
        rw [k4]; linarith
      · push_neg at hball
        refine le_add_of_nonneg_of_le hΦ₁0 ?_
        refine n74_b_term_le_gauss hN hζ hs₁ hs₂ d e ha hc hb hε₁ hε₂ hterm ht ht1
          (L := -K - 1) m n ?_
        have := n74_b_H_le (N := N) ha hc hb hε₁ hε₂ hU hV
        have k : lam / 2 * R ^ 2 = c₀ + K + 1 := by rw [hR2]; field_simp
        have k2 : lam / 2 * R ^ 2 ≤ lam / 2 * (U ^ 2 + V ^ 2) :=
          mul_le_mul_of_nonneg_left hball.le (by positivity)
        linarith
    · rw [Set.indicator_of_notMem (show (m, n) ∉ {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t),
        (N : ℝ) * (p.2 * t)) ∈ S} from hS)]
      positivity
  have hind : Summable fun p : ℕ × ℕ ↦ {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t),
      (N : ℝ) * (p.2 * t)) ∈ S}.indicator
      (fun p ↦ ‖n74_b_term ζ t s₁ s₂ a b c d e ε₁ ε₂ p‖) p := hsum.indicator _
  have hle := hind.tsum_le_tsum hpt (hΦ₁.summable.add hΦ₂)
  rw [hΦ₁.summable.tsum_add hΦ₂, hΦ₁.tsum_eq, hΦ₁v] at hle
  refine hle.trans ?_
  have hΦ₂s : ∑' p, Φ₂ p ≤ C₁ / t ^ 2 * Real.exp ((-K - 1) / (N ^ 2 * t)) * (Γ / t ^ 2) := by
    simp only [Φ₂]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hGs (by positivity)
  have hB : (B : ℝ) ≤ (R / N + 1) / t := by
    have h1 : (B : ℝ) ≤ R / (N * t) + 1 := by
      simp only [B]; push_cast
      linarith [Nat.floor_le (show 0 ≤ R / (N * t) by positivity)]
    have h2 : R / (N * t) + 1 ≤ (R / N + 1) / t := by
      have e : (R / N + 1) / t = R / (N * t) + 1 / t := by field_simp
      rw [e]
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    linarith
  have hBB : (B : ℝ) * B ≤ (R / N + 1) ^ 2 / t ^ 2 := by
    have := mul_le_mul hB hB (Nat.cast_nonneg _) (by positivity)
    rw [← div_pow]; nlinarith
  have hexpK : Real.exp ((-K - 1) / (N ^ 2 * t)) ≤ Real.exp (-K / (N ^ 2 * t)) * (N ^ 2 * t) := by
    rw [show (-K - 1) / (N ^ 2 * t) = -K / (N ^ 2 * t) + -(1 / (N ^ 2 * t)) by ring,
      Real.exp_add]
    exact mul_le_mul_of_nonneg_left (n74_b_exp_neg_inv_le (by positivity)) (Real.exp_pos _).le
  have hm1 : Real.exp (M / (N ^ 2 * t)) ≤ Real.exp (max M (-K) / (N ^ 2 * t)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hm2 : Real.exp (-K / (N ^ 2 * t)) ≤ Real.exp (max M (-K) / (N ^ 2 * t)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  set X := Real.exp (max M (-K) / (N ^ 2 * t))
  have hκ : (B : ℝ) * B * κ ≤ (R / N + 1) ^ 2 * C₁ * D / t ^ 4 * X := by
    simp only [κ]
    have hD : 0 < D := Real.exp_pos _
    calc (B : ℝ) * B * (C₁ / t ^ 2 * D * Real.exp (M / (N ^ 2 * t)))
        ≤ (R / N + 1) ^ 2 / t ^ 2 * (C₁ / t ^ 2 * D * X) :=
          mul_le_mul hBB (by gcongr) (by positivity) (by positivity)
      _ = _ := by field_simp
  have hsec : C₁ / t ^ 2 * Real.exp ((-K - 1) / (N ^ 2 * t)) * (Γ / t ^ 2) ≤
      C₁ * Γ * N ^ 2 / t ^ 4 * X := by
    calc C₁ / t ^ 2 * Real.exp ((-K - 1) / (N ^ 2 * t)) * (Γ / t ^ 2)
        ≤ C₁ / t ^ 2 * (X * (N ^ 2 * t)) * (Γ / t ^ 2) := by
          gcongr; exact hexpK.trans (mul_le_mul_of_nonneg_right hm2 (by positivity))
      _ = C₁ * Γ * N ^ 2 * t / t ^ 4 * X := by ring
      _ ≤ C₁ * Γ * N ^ 2 / t ^ 4 * X := by
          have h0 : 0 ≤ C₁ * Γ * (N : ℝ) ^ 2 := by positivity
          have : C₁ * Γ * N ^ 2 * t ≤ C₁ * Γ * N ^ 2 := by nlinarith
          gcongr
  calc (B : ℝ) * B * κ + ∑' p, Φ₂ p ≤ (R / N + 1) ^ 2 * C₁ * D / t ^ 4 * X +
        C₁ * Γ * N ^ 2 / t ^ 4 * X := add_le_add hκ (hΦ₂s.trans hsec)
    _ = _ := by ring

end MockTheta.N74
