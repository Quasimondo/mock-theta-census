module

public import MockTheta.N77AG1C97b
public import MockTheta.N77AB3T329
import Mathlib.Tactic

/-!
# v285 Theorem 329 with the leading form of `F̃₄`, and v285 Corollary 154 (1)

`F̃₄(n) = 2Re{i^{−n}[−ia₊B₀(iV/8, n) + a₋B₀(−iV/8, n)]}` (`n77_ab3_F4`) is
`K₄n^{−3/4}e^w[a₊cos(w − 3π/8 − πn/2) + a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w)`
(`n77_ag1_F4t_lead`, from `n77_ag1_B0_lead` as in v232 Corollary 97 (a)); with AB3's
`n77_ab3_T329` this is the whole of v285 Theorem 329 (`n77_ag1_T329`). The limsup of
Corollary 154 (1) is the argument of v232 Corollary 97 (b) for the bracket
`a₊cos(w − 3π/8 − πn/2) + a₋cos(w + π/8 + πn/2)`, which along `n = 4m` is `a₊sin θ + a₋cos θ`,
`θ = w + π/8`, equal to `A = 2^{1/4}` at `θ = arccos(a₋/A)`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71 MockTheta.V224

/-- The leading term in closed form, for any real `p`, `q`. -/
lemma n77_ag1_lead_gen (p q : ℝ) (n : ℕ) (a w : ℝ) :
    2 * ((-I) ^ n * (I * (p : ℂ) * ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
        cexp ((w : ℂ) * (1 + I))) + (q : ℂ) * starRingEnd ℂ ((a : ℂ) *
          cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))))).re =
      2 * a * Real.exp w * (p * Real.cos (w + 5 * π / 8 - π * n / 2) +
        q * Real.cos (w + π / 8 + π * n / 2)) := by
  have e1 : I * ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))) =
      ((a * Real.exp w : ℝ) : ℂ) * cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I) := by
    have hI : I = cexp (((π / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    rw [show (((w + 5 * π / 8 : ℝ)) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I + ((π / 8 : ℝ) : ℂ) * I +
        (w : ℂ) * I by push_cast; ring, Complex.exp_add, Complex.exp_add, ← hI,
      show (w : ℂ) * (1 + I) = (w : ℂ) + (w : ℂ) * I by ring, Complex.exp_add]
    push_cast; ring
  have e2 : starRingEnd ℂ ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))) =
      ((a * Real.exp w : ℝ) : ℂ) * cexp (((-(w + π / 8)) : ℝ) * I) := by
    rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, Complex.conj_ofReal]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_one]
    rw [show (w : ℂ) * (1 + -I) = (w : ℂ) + (-(w : ℂ)) * I by ring, Complex.exp_add,
      ofReal_mul, ofReal_exp]
    rw [show (a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * -I) * (cexp (w : ℂ) * cexp (-(w : ℂ) * I)) =
        (a : ℂ) * cexp (w : ℂ) * (cexp (((π / 8 : ℝ) : ℂ) * -I) * cexp (-(w : ℂ) * I)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [mul_assoc (I : ℂ), mul_left_comm (I : ℂ), e1, e2]
  rw [show (-I) ^ n * ((p : ℂ) * (((a * Real.exp w : ℝ) : ℂ) *
      cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I)) + (q : ℂ) * (((a * Real.exp w : ℝ) : ℂ) *
      cexp (((-(w + π / 8)) : ℝ) * I))) =
      ((p * (a * Real.exp w) : ℝ) : ℂ) * ((-I) ^ n * cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I))
        + ((q * (a * Real.exp w) : ℝ) : ℂ) *
          ((-I) ^ n * cexp (((-(w + π / 8)) : ℝ) * I)) by push_cast; ring,
    n77_ag1_negI_pow, n77_ag1_negI_pow]
  simp only [add_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [show -(w + π / 8) - π * n / 2 = -(w + π / 8 + π * n / 2) by ring, Real.cos_neg,
    show w + 5 * π / 8 - π * n / 2 = w + 5 * π / 8 - π * n / 2 from rfl]
  ring

/-- The limsup argument for any bracket `b` and any `Y` with
`|Y(n)n^{3/4}e^{−w} − K₄|b(n)|| ≤ C/√n` eventually. -/
lemma n77_ag1_limsup_gen (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ n77_ag1_A) (x0 : ℝ)
    (hnear : ∀ m k : ℕ, n77_ag1_A - (N44.n44_ap + N44.n44_am) *
      |N44.n44_wn (4 * m) - (x0 + k * (2 * π))| ≤ b (4 * m)) (Y : ℕ → ℝ)
    (hY : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) -
      n77_ag1_K4 * |b n|)| ≤ C * (√n)⁻¹) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Y n ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) := by
  obtain ⟨C, N0, hC⟩ := hY
  have hK4 : 0 < n77_ag1_K4 := by
    have := N71.n71_f_Vpos; unfold n77_ag1_K4; positivity
  have hA := n77_ag1_A_pos
  rw [← n77_ag1_K4A]
  -- `C/√n ≤ ε` eventually
  have hsmall : ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |C| * (√n)⁻¹ ≤ ε := by
    intro ε hε
    refine ⟨⌈(|C| / ε) ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩
    have hn' : (|C| / ε) ^ 2 < n := by
      have := Nat.le_ceil ((|C| / ε) ^ 2)
      have : ((⌈(|C| / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this; linarith
    have h0 : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hn'
    have hs : |C| / ε ≤ √n := Real.le_sqrt_of_sq_le hn'.le
    have : 0 < √n := Real.sqrt_pos.2 h0
    rw [div_le_iff₀ hε] at hs
    rw [← div_eq_mul_inv, div_le_iff₀ this]; linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨n77_ag1_K4 * n77_ag1_A + |C|, max N0 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e := hC n (le_of_max_le_left hn)
    have hs : 0 < (n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n) := by positivity
    have hsq : (√n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.one_le_sqrt]; exact_mod_cast hn1)
    have hb' := hb n
    have hup : Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        n77_ag1_K4 * n77_ag1_A + |C| := by
      have := (abs_le.1 e).2
      have : C * (√n)⁻¹ ≤ |C| := by
        calc C * (√n)⁻¹ ≤ |C| * (√n)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * 1 := by gcongr
          _ = |C| := mul_one _
      have : n77_ag1_K4 * |b n| ≤ n77_ag1_K4 * n77_ag1_A := by gcongr
      linarith
    have h1 := n77_ag1_scale0 hn1
    calc Y n = Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) *
          ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
          rw [mul_assoc, mul_comm ((n : ℝ) ^ (3 / 4 : ℝ) * _), h1, mul_one]
      _ ≤ _ := by gcongr
  · intro ε hε
    obtain ⟨N1, hN1⟩ := hsmall ε hε
    refine ⟨max N0 N1, fun n hn ↦ ?_⟩
    have e := (abs_le.1 (hC n (le_of_max_le_left hn))).2
    have := hN1 n (le_of_max_le_right hn)
    have : C * (√n)⁻¹ ≤ |C| * (√n)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have : n77_ag1_K4 * |b n| ≤ n77_ag1_K4 * n77_ag1_A := by
      gcongr; exact hb n
    linarith
  · intro ε hε N
    set S := N44.n44_ap + N44.n44_am
    have hS : 0 < S := add_pos n77_ag1_ap_pos n77_ag1_am_pos
    set δ := ε / (2 * (n77_ag1_K4 * S + 1))
    have hδ : 0 < δ := by positivity
    have hδS : n77_ag1_K4 * (S * δ) ≤ ε / 2 := by
      simp only [δ]
      rw [show n77_ag1_K4 * (S * (ε / (2 * (n77_ag1_K4 * S + 1)))) =
        ε / 2 * (n77_ag1_K4 * S / (n77_ag1_K4 * S + 1)) by field_simp]
      have : n77_ag1_K4 * S / (n77_ag1_K4 * S + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    obtain ⟨N1, hN1⟩ := hsmall (ε / 2) (by positivity)
    set M := N + N0 + N1 + ⌈Vcl / δ ^ 2⌉₊
    have hM : Vcl / δ ^ 2 ≤ 4 * M := by
      have := Nat.le_ceil (Vcl / δ ^ 2)
      have : (⌈Vcl / δ ^ 2⌉₊ : ℝ) ≤ M := by
        have : ⌈Vcl / δ ^ 2⌉₊ ≤ M := by simp only [M]; omega
        exact_mod_cast this
      have : (0 : ℝ) ≤ M := by positivity
      push_cast; linarith
    obtain ⟨m, hm, k, hk⟩ := n77_ag1_hit x0 hδ M hM
    have hle : M ≤ 4 * m := by omega
    refine ⟨4 * m, by simp only [M] at hle; omega, ?_⟩
    have hbr := hnear m k
    have hb2 : n77_ag1_A - S * δ ≤ |b (4 * m)| :=
      le_trans (by nlinarith) (hbr.trans (le_abs_self _))
    have e := (abs_le.1 (hC (4 * m) (by simp only [M] at hle; omega))).1
    have := hN1 (4 * m) (by simp only [M] at hle; omega)
    have : C * (√((4 * m : ℕ) : ℝ))⁻¹ ≤ |C| * (√((4 * m : ℕ) : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h4 : n77_ag1_K4 * (n77_ag1_A - S * δ) ≤ n77_ag1_K4 * |b (4 * m)| := by gcongr
    have h5 : n77_ag1_K4 * (n77_ag1_A - S * δ) = n77_ag1_K4 * n77_ag1_A - n77_ag1_K4 * (S * δ) :=
      by ring
    set Y := Y (4 * m) * (((4 * m : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn (4 * m)))
    set x := C * (√((4 * m : ℕ) : ℝ))⁻¹
    set y := |C| * (√((4 * m : ℕ) : ℝ))⁻¹
    change n77_ag1_K4 * n77_ag1_A - ε ≤ Y
    linarith

/-- The estimate for any real `p`, `q`: the error is at most `2(|p| + |q|)‖B − L‖`. -/
lemma n77_ag1_est_gen (p q : ℝ) (n : ℕ) (a w : ℝ) (B : ℂ) :
    |2 * ((-I) ^ n * (I * (p : ℂ) * B + (q : ℂ) * starRingEnd ℂ B)).re -
      2 * a * Real.exp w * (p * Real.cos (w + 5 * π / 8 - π * n / 2) +
        q * Real.cos (w + π / 8 + π * n / 2))| ≤
      2 * ((|p| + |q|) * ‖B - (a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
        cexp ((w : ℂ) * (1 + I))‖) := by
  set L := (a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))
  rw [← n77_ag1_lead_gen p q n a w, ← mul_sub, ← Complex.sub_re, abs_mul, abs_two]
  have hdiff : (-I) ^ n * (I * (p : ℂ) * B + (q : ℂ) * starRingEnd ℂ B) -
      (-I) ^ n * (I * (p : ℂ) * L + (q : ℂ) * starRingEnd ℂ L) =
      (-I) ^ n * (I * (p : ℂ) * (B - L) + (q : ℂ) * starRingEnd ℂ (B - L)) := by
    simp only [map_sub]; ring
  rw [hdiff]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans ?_
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  ring

/-- The bracket of `F̃₄`: `a₊cos(w − 3π/8 − πn/2) + a₋cos(w + π/8 + πn/2)`. -/
def n77_ag1_br2 (n : ℕ) : ℝ :=
  N44.n44_ap * Real.cos (N44.n44_wn n - 3 * π / 8 - π * n / 2) +
    N44.n44_am * Real.cos (N44.n44_wn n + π / 8 + π * n / 2)

/-- **The leading form of `F̃₄`**: `|F̃₄(n) − K₄n^{−3/4}e^w·br̃(n)| ≤ Kn^{−5/4}e^w`. -/
theorem n77_ag1_F4t_lead : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |n77_ab3_F4 n - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) *
      n77_ag1_br2 n| ≤ K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  obtain ⟨K, N, hK⟩ := n77_ag1_B0_lead
  have hdp : -N48.n48_dp227 0 = I * ((-N44.n44_ap : ℝ) : ℂ) := by
    have h : N48.n48_dp227 0 = I * (N44.n44_ap : ℂ) := N48.n48_C77.2.1
    rw [h]; push_cast; ring
  have hdm : N48.n48_dm227 0 = (N44.n44_am : ℂ) := N48.n48_C77.2.2
  refine ⟨2 * (N44.n44_ap + N44.n44_am) * K, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h := hK n (le_of_max_le_left hn)
  set B := z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0
  have hB' : z7_bess (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0 = starRingEnd ℂ B := by
    rw [← n77_ag1_bess_conj]; congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hap := n77_ag1_ap_pos
  have ham := n77_ag1_am_pos
  have e := n77_ag1_est_gen (-N44.n44_ap) N44.n44_am n (n77_ag1_a n) (N44.n44_wn n) B
  rw [n77_ag1_two_a hn1, abs_neg, abs_of_pos hap, abs_of_pos ham] at e
  have hc : -N44.n44_ap * Real.cos (N44.n44_wn n + 5 * π / 8 - π * n / 2) =
      N44.n44_ap * Real.cos (N44.n44_wn n - 3 * π / 8 - π * n / 2) := by
    rw [show N44.n44_wn n + 5 * π / 8 - π * n / 2 =
      (N44.n44_wn n - 3 * π / 8 - π * n / 2) + π by ring, Real.cos_add_pi]; ring
  rw [hc] at e
  rw [n77_ab3_F4, hdp, hdm, hB', n77_ag1_br2]
  refine e.trans ?_
  calc 2 * ((N44.n44_ap + N44.n44_am) * ‖B - (n77_ag1_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
        cexp ((N44.n44_wn n : ℂ) * (1 + I))‖)
      ≤ 2 * ((N44.n44_ap + N44.n44_am) * (K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) *
          Real.exp (N44.n44_wn n)))) := by gcongr
    _ = _ := by ring

/-- **v285 Theorem 329** (asymptotic of `g(n)`, the coefficients of `G(−1; q) = v₅(q)`), both
displays: with `J = ⌊√n/2⌋`, `g(n) = (−1)ⁿW̃_J(n) + F̃₄(n) + O(n^{−5/4}e^{√(Vn)/2})` and
`F̃₄(n) = K₄n^{−3/4}e^w[a₊cos(w − 3π/8 − πn/2) + a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w)`,
`w = √(Vn)/2`, `K₄ = V^{1/4}/(2^{3/4}√π)`.

Scope: as `n77_ab3_T329` (`B_j` the power series `Z7.z7_bess`, `β_j = V190.bP j`, exponent
`0.1265` at `q = −1`); the leading form is stated with an `O(n^{−5/4}e^w)` error, which is the
text's `(1 + O(n^{−1/2}))` written additively; `w` is `N44.n44_wn n`.
[formalises: v285 Theorem 329] -/
theorem n77_ag1_T329 :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(zf_g n : ℝ) - ((-1) ^ n * n77_ab3_W (n71_f_J n) n + n77_ab3_F4 n)| ≤
        K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (√(Vcl * n) / 2))) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |n77_ab3_F4 n - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) *
        n77_ag1_br2 n| ≤ K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) :=
  ⟨n77_ab3_T329, n77_ag1_F4t_lead⟩

/-- `|br̃(n)| ≤ A`. -/
lemma n77_ag1_br2_le (n : ℕ) : |n77_ag1_br2 n| ≤ n77_ag1_A := by
  set x := Real.cos (N44.n44_wn n - 3 * π / 8 - π * n / 2)
  set y := Real.cos (N44.n44_wn n + π / 8 + π * n / 2)
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have : N44.n44_wn n - 3 * π / 8 - π * n / 2 =
        (N44.n44_wn n + π / 8 + π * n / 2) - π / 2 - n * π := by ring
    simp only [x, y]
    rw [this, Real.cos_sub_nat_mul_pi, Real.cos_sub_pi_div_two, mul_pow, ← pow_mul,
      mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, Real.sin_sq_add_cos_sq]
  have hA := n77_ag1_A_pos
  rw [abs_le]
  have hsq : (n77_ag1_br2 n) ^ 2 ≤ n77_ag1_A ^ 2 := by
    rw [n77_ag1_A_sq, n77_ag1_br2]
    nlinarith [sq_nonneg (N44.n44_ap * y - N44.n44_am * x)]
  constructor <;> nlinarith [sq_nonneg (n77_ag1_br2 n + n77_ag1_A),
    sq_nonneg (n77_ag1_br2 n - n77_ag1_A)]

/-- Near `θ* + 2πk`, `θ* = arccos(a₋/A)`, the bracket `br̃(4m)` is near `A`. -/
lemma n77_ag1_br2_near (m k : ℕ) :
    n77_ag1_A - (N44.n44_ap + N44.n44_am) * |N44.n44_wn (4 * m) -
      (Real.arccos (N44.n44_am / n77_ag1_A) - π / 8 + k * (2 * π))| ≤ n77_ag1_br2 (4 * m) := by
  set θs := Real.arccos (N44.n44_am / n77_ag1_A)
  set θ := N44.n44_wn (4 * m) + π / 8
  have hA := n77_ag1_A_pos
  have hap := n77_ag1_ap_pos
  have ham := n77_ag1_am_pos
  have hcs : Real.cos θs = N44.n44_am / n77_ag1_A := by
    simp only [θs]; rw [Real.cos_arccos]
    · have : 0 ≤ N44.n44_am / n77_ag1_A := by positivity
      linarith
    · rw [div_le_one hA, n77_ag1_A, Real.le_sqrt ham.le (by positivity)]; nlinarith
  have hsn : Real.sin θs = N44.n44_ap / n77_ag1_A := by
    simp only [θs]; rw [Real.sin_arccos]
    rw [show 1 - (N44.n44_am / n77_ag1_A) ^ 2 = (N44.n44_ap / n77_ag1_A) ^ 2 by
      rw [div_pow, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
        div_mul_cancel₀ _ (by positivity), n77_ag1_A_sq]; ring]
    exact Real.sqrt_sq (by positivity)
  have hval : N44.n44_ap * Real.sin θs + N44.n44_am * Real.cos θs = n77_ag1_A := by
    rw [hcs, hsn]; field_simp; rw [n77_ag1_A_sq]
  have hbr : n77_ag1_br2 (4 * m) = N44.n44_ap * Real.sin θ + N44.n44_am * Real.cos θ := by
    rw [n77_ag1_br2]
    have e1 : N44.n44_wn (4 * m) - 3 * π / 8 - π * ((4 * m : ℕ) : ℝ) / 2 =
        θ - π / 2 - m * (2 * π) := by simp only [θ]; push_cast; ring
    have e2 : N44.n44_wn (4 * m) + π / 8 + π * ((4 * m : ℕ) : ℝ) / 2 =
        θ + m * (2 * π) := by simp only [θ]; push_cast; ring
    rw [e1, e2, Real.cos_sub_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_sub_pi_div_two]
  set e := θ - (θs + k * (2 * π))
  have he : N44.n44_wn (4 * m) - (θs - π / 8 + k * (2 * π)) = e := by simp only [e, θ]; ring
  rw [he]
  have hθ : θ = (θs + e) + k * (2 * π) := by simp only [e]; ring
  have hc : Real.cos θ = Real.cos (θs + e) := by rw [hθ, Real.cos_add_nat_mul_two_pi]
  have hs : Real.sin θ = Real.sin (θs + e) := by rw [hθ, Real.sin_add_nat_mul_two_pi]
  have h1 := Real.abs_cos_sub_cos_le (θs + e) θs
  have h2 := Real.abs_sin_sub_sin_le (θs + e) θs
  rw [show θs + e - θs = e by ring] at h1 h2
  rw [hbr, ← hval, hc, hs]
  have := abs_le.1 h1
  have := abs_le.1 h2
  nlinarith

/-- `Ỹ(n) = |g(n) − (−1)ⁿW̃_J(n)|`. -/
def n77_ag1_Yg (n : ℕ) : ℝ := |(zf_g n : ℝ) - (-1) ^ n * n77_ab3_W (n71_f_J n) n|

lemma n77_ag1_Yg_scaled : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(n77_ag1_Yg n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) -
      n77_ag1_K4 * |n77_ag1_br2 n|)| ≤ C * (√n)⁻¹ := by
  obtain ⟨K1, N1, h1⟩ := n77_ab3_T329
  obtain ⟨K2, N2, h2⟩ := n77_ag1_F4t_lead
  refine ⟨K1 + K2, max (max N1 N2) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have e1 := h1 n (le_of_max_le_left (le_of_max_le_left hn))
  have e2 := h2 n (le_of_max_le_right (le_of_max_le_left hn))
  have hw : Real.exp (√(Vcl * n) / 2) = Real.exp (N44.n44_wn n) := rfl
  rw [hw] at e1
  set G := n77_ab3_F4 n
  set T := n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n)
  have hT : 0 ≤ T := by have := N71.n71_f_Vpos; simp only [T]; unfold n77_ag1_K4; positivity
  have e3 : |(n77_ag1_Yg n - |G|)| ≤
      |(zf_g n : ℝ) - ((-1) ^ n * n77_ab3_W (n71_f_J n) n + G)| := by
    rw [n77_ag1_Yg, show (zf_g n : ℝ) - ((-1) ^ n * n77_ab3_W (n71_f_J n) n + G) =
      ((zf_g n : ℝ) - (-1) ^ n * n77_ab3_W (n71_f_J n) n) - G by ring]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have e4 : |((|G|) - T * |n77_ag1_br2 n|)| ≤ |G - T * n77_ag1_br2 n| := by
    rw [← abs_of_nonneg hT, ← abs_mul, abs_of_nonneg hT]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hlead : |(n77_ag1_Yg n - T * |n77_ag1_br2 n|)| ≤
      (K1 + K2) * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
    have := abs_sub_le (n77_ag1_Yg n) (|G|) (T * |n77_ag1_br2 n|)
    linarith
  have hs : 0 < (n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have := mul_le_mul_of_nonneg_right hlead hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul] at this
  rw [mul_assoc (K1 + K2), n77_ag1_scale hn1] at this
  rw [show T * |n77_ag1_br2 n| * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) =
      n77_ag1_K4 * |n77_ag1_br2 n| * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) *
        ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) by simp only [T]; ring,
    n77_ag1_scale0 hn1, mul_one] at this
  exact this

/-- **v285 Corollary 154 (1)**: `g(n) = (−1)ⁿW̃_{J(n)}(n) + O(n^{−3/4}e^{(√V/2)√n})`, and
`limsup |g(n) − (−1)ⁿW̃_{J(n)}(n)|·n^{3/4}e^{−(√V/2)√n} = V^{1/4}/√(2π)`.

Scope: `g = zf_g`, `W̃_J = n77_ab3_W J`, `J = n71_f_J n = ⌊√n/2⌋`; `e^{(√V/2)√n}` is
`exp (N44.n44_wn n)`; the limsup is stated by its two defining properties: eventually
`≤ L + ε`, and `≥ L − ε` for arbitrarily large `n`.
[formalises: v285 Corollary 154 (1)] -/
theorem n77_ag1_C154a :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n77_ag1_Yg n ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n77_ag1_Yg n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        n77_ag1_Yg n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) :=
  n77_ag1_limsup_gen n77_ag1_br2 n77_ag1_br2_le _ n77_ag1_br2_near n77_ag1_Yg n77_ag1_Yg_scaled

end MockTheta.N77
