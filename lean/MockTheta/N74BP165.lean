module

public import MockTheta.N74BT168
import Mathlib.Tactic

/-!
# v171 Lemma P165 (a), (b): the terms of d1151 at a root of unity of even order

`τ_{m,n} = q^{m²−mn+n²}/((−q)_m(−q)_n)` at `q = ζe^{−t}`, `ζ` primitive of even order `N`;
`g_N(u) = (π²/6 − Li₂(e^{−Nu}))/N² = A(Nu)/N²`, `H_N(u, v) = −(u² − uv + v²) + g_N(u) + g_N(v)`,
`u° = (log 2)/N`.

(a) is the case `(a, b, c; d, e) = (2, −1, 2; 0, 0)`, `ε₁ = ε₂ = 1` of the two-sided term bounds
`n74_b_term_le`, `n74_b_term_ge` (Lemma P162 (d) twice), since `H(Nu, Nv) = N²H_N(u, v)`.
(b): `H + ½(U − L)² + ½(V − L)² = −½(U − V)² + κ(U) + κ(V)` with `κ(U) = A(U) − UL + L²/2`
concave, `κ′(L) = 0` (`L = log 2`), and `2A(L) − L² = π²/6` from `Li₂(½) = π²/12 − ½log²2`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159

/-- `τ_{m,n} = q^{m²−mn+n²}/((−q)_m(−q)_n)` at `q = ζe^{−t}`. -/
def n74_b_tau (ζ : ℂ) (t : ℝ) (m n : ℕ) : ℂ :=
  (ζ * cexp (-t)) ^ ((m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2) /
    (qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m *
      qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n)

/-- `g_N(u) = (π²/6 − Li₂(e^{−Nu}))/N²`. -/
def n74_b_gN (N : ℕ) (u : ℝ) : ℝ := n57c_A (N * u) / (N : ℝ) ^ 2

/-- `H_N(u, v) = −(u² − uv + v²) + g_N(u) + g_N(v)`. -/
def n74_b_HN (N : ℕ) (u v : ℝ) : ℝ := -(u ^ 2 - u * v + v ^ 2) + n74_b_gN N u + n74_b_gN N v

/-- `u° = (log 2)/N`. -/
def n74_b_uo (N : ℕ) : ℝ := Real.log 2 / N

lemma n74_b_tau_eq (ζ : ℂ) (t : ℝ) (m n : ℕ) :
    n74_b_tau ζ t m n = n74_b_term ζ t 1 1 2 (-1) 2 0 0 1 1 (m, n) := by
  have hE : kf_E 2 (-1) 2 0 0 m n = (m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2 := by
    unfold kf_E
    rw [show 2 * (m : ℤ) ^ 2 + 2 * -1 * m * n + 2 * (n : ℤ) ^ 2 + 0 * m + 0 * n =
      2 * ((m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2) by ring]
    omega
  simp only [n74_b_tau, n74_b_term, n74_b_F, hE, one_pow, one_mul]
  simp [zpow_neg, zpow_one, div_eq_mul_inv, mul_inv]
  ring

lemma n74_b_H_eq_HN {N : ℕ} (hN : 0 < N) (hev : Even N) (u v : ℝ) :
    n74_b_H N 2 (-1) 2 1 1 (N * u) (N * v) = (N : ℝ) ^ 2 * n74_b_HN N u v := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n74_b_H, n74_b_Q, n74_b_w, if_pos hev, n74_b_HN, n74_b_gN]
  push_cast; field_simp; ring

/-- **Lemma P165 (a)**. -/
lemma n74_b_P165a {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hev : Even N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      C⁻¹ * t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t) ≤ ‖n74_b_tau ζ t m n‖ ∧
      ‖n74_b_tau ζ t m n‖ ≤ C / t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t) := by
  have h1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  have h1' : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  obtain ⟨C₁, hC₁, hle⟩ := n74_b_term_le hN hζ h1 h1 2 (-1) 2 0 0 h1' h1'
  obtain ⟨C₂, hC₂, hge⟩ := n74_b_term_ge hN hζ h1 h1 2 (-1) 2 0 0 h1' h1'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨max C₁ (Real.exp (2 * C₂)), lt_max_of_lt_left hC₁, fun t ht ht1 m n ↦ ?_⟩
  have hH : n74_b_H N 2 (-1) 2 1 1 (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) =
      n74_b_HN N (m * t) (n * t) / t := by
    rw [n74_b_H_eq_HN hN hev]; field_simp
  rw [n74_b_tau_eq]
  constructor
  · have h := hge t ht ht1 m n
    simp only [Int.cast_zero, abs_zero, zero_mul, add_zero, zero_div, sub_zero, hH] at h
    have hpos : 0 < ‖n74_b_term ζ t 1 1 2 (-1) 2 0 0 1 1 (m, n)‖ := by
      by_contra hc
      push_neg at hc
      have : ‖n74_b_term ζ t 1 1 2 (-1) 2 0 0 1 1 (m, n)‖ = 0 := le_antisymm hc (norm_nonneg _)
      rw [this, Real.log_zero] at h
      unfold n74_b_term n74_b_F at this
      simp only [one_pow, one_mul, norm_mul, norm_zpow] at this
      rcases mul_eq_zero.1 this with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 (zpow_ne_zero _ (mul_ne_zero
            (norm_ne_zero_iff.2 (hζ.ne_zero hN.ne'))
            (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))))
        · exact absurd h3 (zpow_ne_zero _ (norm_ne_zero_iff.2 (n74_b_poch_ne_all hN hζ ht m)))
      · exact absurd h2 (zpow_ne_zero _ (norm_ne_zero_iff.2 (n74_b_poch_ne_all hN hζ ht n)))
    rw [← Real.exp_log hpos]
    have hlt : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    rw [hlt] at h
    calc (max C₁ (Real.exp (2 * C₂)))⁻¹ * t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t)
        ≤ (Real.exp (2 * C₂))⁻¹ * t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t) := by
          gcongr; exact le_max_right _ _
      _ = Real.exp (n74_b_HN N (m * t) (n * t) / t - 2 * C₂ - 2 * -Real.log t) := by
          rw [show n74_b_HN N (m * t) (n * t) / t - 2 * C₂ - 2 * -Real.log t =
            n74_b_HN N (m * t) (n * t) / t + (-(2 * C₂) + 2 * Real.log t) by ring,
            Real.exp_add, Real.exp_add, Real.exp_neg, show 2 * Real.log t = Real.log (t ^ 2) by
              rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
          ring
      _ ≤ _ := Real.exp_le_exp.2 h
  · have h := hle t ht ht1 m n
    simp only [Int.cast_zero, abs_zero, zero_mul, add_zero, zero_div, hH] at h
    refine h.trans ?_
    gcongr; exact le_max_left _ _

/-! ### (b) -/

lemma n74_b_Li2R_half : Li2R (1 / 2) = π ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have := Li2R_reflection (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv] at this
  rw [one_div]; nlinarith

/-- `κ(U) = A(U) − U·log 2 + log²2/2 ≤ κ(log 2)` for `U ≥ 0`. -/
lemma n74_b_kappa_le {U : ℝ} (hU : 0 ≤ U) :
    n57c_A U - U * Real.log 2 ≤ n57c_A (Real.log 2) - Real.log 2 ^ 2 := by
  set L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  set κ : ℝ → ℝ := fun U ↦ n57c_A U - U * L
  have hd : ∀ V, 0 < V → HasDerivAt κ (-Real.log (1 - Real.exp (-V)) - L) V := fun V hV ↦
    (n55c_hasDerivAt_A hV).sub ((hasDerivAt_id V).mul_const L) |>.congr_deriv (by simp)
  have hc : ContinuousOn κ (Ici 0) :=
    n55c_continuousOn_A.sub (continuousOn_id.mul continuousOn_const)
  have hsign : ∀ V, 0 < V → (V ≤ L → 0 ≤ -Real.log (1 - Real.exp (-V)) - L) ∧
      (L ≤ V → -Real.log (1 - Real.exp (-V)) - L ≤ 0) := by
    intro V hV
    have h1 : Real.exp (-V) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hL2 : Real.exp (-L) = 1 / 2 := by
      simp only [L]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    constructor
    · intro h
      have : 1 / 2 ≤ Real.exp (-V) := by rw [← hL2]; exact Real.exp_le_exp.2 (by linarith)
      have : Real.log (1 - Real.exp (-V)) ≤ Real.log (1 / 2) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [one_div, Real.log_inv] at this; linarith
    · intro h
      have : Real.exp (-V) ≤ 1 / 2 := by rw [← hL2]; exact Real.exp_le_exp.2 (by linarith)
      have : Real.log (1 / 2) ≤ Real.log (1 - Real.exp (-V)) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [one_div, Real.log_inv] at this; linarith
  have key : κ U ≤ κ L := by
    rcases le_total U L with h | h
    · have hm : MonotoneOn κ (Icc 0 L) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) (hc.mono Icc_subset_Ici_self) ?_ ?_
        · intro V hV
          rw [interior_Icc] at hV
          exact (hd V hV.1).differentiableAt.differentiableWithinAt
        · intro V hV
          rw [interior_Icc] at hV
          rw [(hd V hV.1).deriv]; exact (hsign V hV.1).1 hV.2.le
      exact hm ⟨hU, h⟩ ⟨hL.le, le_rfl⟩ h
    · have hm : AntitoneOn κ (Icc L U) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc L U)
          (hc.mono fun x hx ↦ le_trans hL.le hx.1) ?_ ?_
        · intro V hV
          rw [interior_Icc] at hV
          exact (hd V (hL.trans hV.1)).differentiableAt.differentiableWithinAt
        · intro V hV
          rw [interior_Icc] at hV
          rw [(hd V (hL.trans hV.1)).deriv]; exact (hsign V (hL.trans hV.1)).2 hV.1.le
      exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simp only [κ] at key
  nlinarith

lemma n74_b_A_log2 : n57c_A (Real.log 2) = π ^ 2 / 12 + Real.log 2 ^ 2 / 2 := by
  unfold n57c_A
  rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div, n74_b_Li2R_half]; ring

/-- **Lemma P165 (b)**: `H_N(u, v) ≤ π²/(6N²) − ½((u − u°)² + (v − u°)²)` for `u, v ≥ 0`, with
equality at `u = v = u°`. -/
lemma n74_b_P165b {N : ℕ} (hN : 0 < N) :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → n74_b_HN N u v ≤
      π ^ 2 / (6 * (N : ℝ) ^ 2) - ((u - n74_b_uo N) ^ 2 + (v - n74_b_uo N) ^ 2) / 2) ∧
    n74_b_HN N (n74_b_uo N) (n74_b_uo N) = π ^ 2 / (6 * (N : ℝ) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (N : ℝ) ≠ 0 := hNr.ne'
  have hNuo : (N : ℝ) * n74_b_uo N = Real.log 2 := by rw [n74_b_uo]; field_simp
  constructor
  · intro u v hu hv
    have k1 := n74_b_kappa_le (show 0 ≤ (N : ℝ) * u by positivity)
    have k2 := n74_b_kappa_le (show 0 ≤ (N : ℝ) * v by positivity)
    have hA := n74_b_A_log2
    have e : n74_b_HN N u v - (π ^ 2 / (6 * (N : ℝ) ^ 2) -
        ((u - n74_b_uo N) ^ 2 + (v - n74_b_uo N) ^ 2) / 2) =
        (-(N * u - N * v) ^ 2 / 2 + (n57c_A (N * u) - N * u * Real.log 2) +
          (n57c_A (N * v) - N * v * Real.log 2) + Real.log 2 ^ 2 - π ^ 2 / 6) / (N : ℝ) ^ 2 := by
      simp only [n74_b_HN, n74_b_gN]
      rw [show n74_b_uo N = Real.log 2 / N from rfl]
      field_simp; ring
    have : (-(N * u - N * v) ^ 2 / 2 + (n57c_A (N * u) - N * u * Real.log 2) +
        (n57c_A (N * v) - N * v * Real.log 2) + Real.log 2 ^ 2 - π ^ 2 / 6) ≤ 0 := by
      nlinarith [sq_nonneg ((N : ℝ) * u - N * v)]
    have : n74_b_HN N u v - (π ^ 2 / (6 * (N : ℝ) ^ 2) -
        ((u - n74_b_uo N) ^ 2 + (v - n74_b_uo N) ^ 2) / 2) ≤ 0 := by
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith
  · simp only [n74_b_HN, n74_b_gN, hNuo, n74_b_A_log2]
    rw [show n74_b_uo N = Real.log 2 / N from rfl]
    field_simp; ring

/-- Lemma P165 (c) with the weaker factor `C_ε/t⁴` in place of `C/(εt³)`: the terms with
`|mt − u°| > ε` or `|nt − u°| > ε` add up to at most `(C_ε/t⁴)·e^{(π²/(6N²) − ε²/2)/t}`. -/
lemma n74_b_P165c_weak {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hev : Even N) (hζ : IsPrimitiveRoot ζ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨ ε < |p.2 * t - n74_b_uo N|}.indicator
        (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖) p ≤
        C / t ^ 4 * Real.exp ((π ^ 2 / (6 * (N : ℝ) ^ 2) - ε ^ 2 / 2) / t) := by
  have h1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  have h1' : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨C, hC, hP⟩ := n74_b_P167 hN hζ h1 h1 0 0 (by norm_num : (0 : ℤ) < 2)
    (by norm_num : (0 : ℤ) < 2) (by norm_num : (-1 : ℤ) ^ 2 < 2 * 2) h1' h1'
    (show (0 : ℝ) < N ^ 2 by positivity)
  refine ⟨C, hC, fun t ht ht1 ↦ ?_⟩
  set S : Set (ℝ × ℝ) := {x | ε < |x.1 / N - n74_b_uo N| ∨ ε < |x.2 / N - n74_b_uo N|}
  set M := (N : ℝ) ^ 2 * (π ^ 2 / (6 * (N : ℝ) ^ 2) - ε ^ 2 / 2)
  have hM : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N 2 (-1) 2 1 1 U V ≤ M := by
    intro U V hU hV hS
    have e : n74_b_H N 2 (-1) 2 1 1 U V = (N : ℝ) ^ 2 * n74_b_HN N (U / N) (V / N) := by
      rw [← n74_b_H_eq_HN hN hev]; congr 1 <;> field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb := (n74_b_P165b hN).1 (U / N) (V / N) (by positivity) (by positivity)
    have : ε ^ 2 ≤ (U / N - n74_b_uo N) ^ 2 + (V / N - n74_b_uo N) ^ 2 := by
      rcases hS with h | h
      · nlinarith [sq_abs (U / N - n74_b_uo N), sq_nonneg (V / N - n74_b_uo N),
          abs_nonneg (U / N - n74_b_uo N)]
      · nlinarith [sq_abs (V / N - n74_b_uo N), sq_nonneg (U / N - n74_b_uo N),
          abs_nonneg (V / N - n74_b_uo N)]
    linarith
  obtain ⟨-, hle⟩ := hP S M hM t ht ht1
  have hmax : max M (-(N : ℝ) ^ 2) = M := by
    refine max_eq_left ?_
    have : ε ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ π ^ 2 / (6 * (N : ℝ) ^ 2) := by positivity
    simp only [M]; nlinarith [sq_nonneg (N : ℝ)]
  rw [hmax, show M / ((N : ℝ) ^ 2 * t) = (π ^ 2 / (6 * (N : ℝ) ^ 2) - ε ^ 2 / 2) / t by
    simp only [M]; field_simp] at hle
  refine le_trans (le_of_eq ?_) hle
  refine tsum_congr fun p ↦ ?_
  have hset : (p ∈ {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨ ε < |p.2 * t - n74_b_uo N|}) ↔
      (p ∈ {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}) := by
    simp only [Set.mem_setOf_eq, S, mul_div_cancel_left₀ _ hNr.ne']
  by_cases hp : p ∈ {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨ ε < |p.2 * t - n74_b_uo N|}
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hset.1 hp), n74_b_tau_eq]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h ↦ hp (hset.2 h))]

/-- **Lemma P165 (a), (b)** of v171: at `q = ζe^{−t}`, `ζ` primitive of even order `N`:
(a) `C⁻¹t²e^{H_N(mt,nt)/t} ≤ |τ_{m,n}| ≤ (C/t²)e^{H_N(mt,nt)/t}`;
(b) `H_N(u, v) ≤ π²/(6N²) − ½((u − u°)² + (v − u°)²)`, with equality at `u = v = u°`.

Scope: `0 < t ≤ 1`; `u, v ≥ 0` in (b); the constant `C` plays the part of `e^{2C_N}`;
`τ = n74_b_tau`, `H_N = n74_b_HN N`, `u° = n74_b_uo N`. Not formalised: (c) as stated; the
weaker form with `C_ε/t⁴` in place of `C/(εt³)` is `n74_b_P165c_weak`.
[formalises: v171 Lemma P165 (a and b)] -/
theorem n74_b_lemmaP165_ab {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hev : Even N)
    (hζ : IsPrimitiveRoot ζ N) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      C⁻¹ * t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t) ≤ ‖n74_b_tau ζ t m n‖ ∧
      ‖n74_b_tau ζ t m n‖ ≤ C / t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t)) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → n74_b_HN N u v ≤
      π ^ 2 / (6 * (N : ℝ) ^ 2) - ((u - n74_b_uo N) ^ 2 + (v - n74_b_uo N) ^ 2) / 2) ∧
    n74_b_HN N (n74_b_uo N) (n74_b_uo N) = π ^ 2 / (6 * (N : ℝ) ^ 2) :=
  ⟨n74_b_P165a hN hev hζ, (n74_b_P165b hN).1, (n74_b_P165b hN).2⟩

end MockTheta.N74
