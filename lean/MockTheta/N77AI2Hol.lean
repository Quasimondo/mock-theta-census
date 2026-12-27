module

public import MockTheta.N77AI2Phi
import Mathlib.Tactic

/-!
# Zagier's double sum as the holomorphic part of `Φ`

Notation of `MockTheta.N77AI2Phi`. For `i = 0, …, 4` let `j_i = 5, 1, 4, 2, 3` (`n77_ai2_jOf`), so
that `V^{(11)}_i = M_{11, j_i}`. Then (`n77_ai2_hol_eq`)

  `Σ_{x∈ℤ²} zTerm_{j_i}(x) = −¼·Σ_{x∈ℤ²} X_i(x)·[holomorphic term of Θ̂_w](r(x))`,

i.e. Zagier's cone sum `Σ_{2|n|<11m, n≡j_i} (−4/m)(12/n)(m sgn n − n/6)q^{m²/8−n²/264}` is
`½Σ_{(m,n)∈ℤ²} ½(sgn n + sgn(11m − 2n))(−4/m)χ_{i+1}^{(11)}(n)(m − n/6)q^{m²/8−n²/264}`. The proof
compares the two coefficient functions after summing over the four sign changes of `(m, n)`,
using `χ_{i+1}^{(11)}(n) = (12/n)([n ≡ j_i] − [n ≡ −j_i])` (mod 11; v287 Lemma P406 (1)).
The double sum converges absolutely (`n77_ai2_summable_zTerm`).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `j_i = 5, 1, 4, 2, 3`: the residue of `V^{(11)}_i = M_{11, j_i}`. -/
def n77_ai2_jOf (i : Fin ((11 - 1) / 2)) : ℤ := ![5, 1, 4, 2, 3] i

lemma n77_ai2_F1_fin : ∀ i : Fin 5, ∀ r : Fin 132,
    n77_ac2_chiP 11 ((i : ℕ) + 1) ((r : ℕ) : ℤ) = n77_ac2_k12 ((r : ℕ) : ℤ) *
      ((if ((r : ℕ) : ℤ) ≡ n77_ai2_jOf i [ZMOD 11] then 1 else 0) -
        (if -((r : ℕ) : ℤ) ≡ n77_ai2_jOf i [ZMOD 11] then 1 else 0)) := by
  decide +kernel

/-- `χ_{i+1}^{(11)}(n) = (12/n)([n ≡ j_i] − [−n ≡ j_i])`. -/
lemma n77_ai2_F1 (i : Fin ((11 - 1) / 2)) (n : ℤ) :
    n77_ac2_chiP 11 (i + 1) n = n77_ac2_k12 n *
      ((if n ≡ n77_ai2_jOf i [ZMOD 11] then 1 else 0) -
        (if -n ≡ n77_ai2_jOf i [ZMOD 11] then 1 else 0)) := by
  have h0 : 0 ≤ n % 132 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 132 < 132 := Int.emod_lt_of_pos n (by norm_num)
  have hr : (((⟨(n % 132).toNat, by omega⟩ : Fin 132) : ℕ) : ℤ) = n % 132 := by
    simp [Int.toNat_of_nonneg h0]
  have h := n77_ai2_F1_fin ⟨i, i.2⟩ ⟨(n % 132).toNat, by omega⟩
  simp only [Fin.val_mk] at h
  rw [hr] at h
  have ec : n77_ac2_chiP 11 (i + 1) n = n77_ac2_chiP 11 (i + 1) (n % 132) := by
    have := n77_ai2_chi_add (i + 1) (n % 132) (n / 132)
    simp only [n77_ac2_chiC] at this
    rw [show n / 132 * 132 + n % 132 = n by omega] at this
    exact_mod_cast this
  have ek : n77_ac2_k12 n = n77_ac2_k12 (n % 132) := by
    unfold n77_ac2_k12
    have : n % 132 % 12 = n % 12 := by omega
    rw [this]
  have e1 : (n ≡ n77_ai2_jOf i [ZMOD 11]) ↔ (n % 132 ≡ n77_ai2_jOf i [ZMOD 11]) := by
    simp only [Int.ModEq]; constructor <;> intro h <;> omega
  have e2 : (-n ≡ n77_ai2_jOf i [ZMOD 11]) ↔ (-(n % 132) ≡ n77_ai2_jOf i [ZMOD 11]) := by
    simp only [Int.ModEq]; constructor <;> intro h <;> omega
  rw [ec, ek, if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  exact h

lemma n77_ai2_jOf_range (i : Fin ((11 - 1) / 2)) :
    1 ≤ n77_ai2_jOf i ∧ n77_ai2_jOf i ≤ 5 := by
  fin_cases i <;> simp [n77_ai2_jOf]

/-! ### The coefficient functions -/

/-- The coefficient of Zagier's double sum. -/
def n77_ai2_cZ (j : ℤ) (x : ℤ × ℤ) : ℝ :=
  if 2 * |x.2| < 11 * x.1 ∧ x.2 ≡ j [ZMOD 11] then
    ((n77_ai1_km4 x.1 * n77_ac2_k12 x.2 : ℤ) : ℝ) * (((x.1 * x.2.sign : ℤ) : ℝ) - (x.2 : ℝ) / 6)
  else 0

/-- `−¼(−4/m)χ(n)(sgn(−n) − sgn(11m − 2n))(m − n/6)`. -/
def n77_ai2_cH (i : Fin ((11 - 1) / 2)) (x : ℤ × ℤ) : ℝ :=
  -1 / 4 * (n77_ai1_km4 x.1 : ℝ) * (n77_ac2_chiP 11 (i + 1) x.2 : ℝ) *
    ((Real.sign (-(x.2 : ℝ)) - Real.sign (11 * (x.1 : ℝ) - 2 * x.2)) * ((x.1 : ℝ) - x.2 / 6))

/-- The sum of a function over the four sign changes. -/
def n77_ai2_flip (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  f x + f (x.1, -x.2) + f (-x.1, x.2) + f (-x.1, -x.2)

lemma n77_ai2_flip_negm (f : ℤ × ℤ → ℝ) (m n : ℤ) :
    n77_ai2_flip f (-m, n) = n77_ai2_flip f (m, n) := by
  simp only [n77_ai2_flip, neg_neg]; ring

lemma n77_ai2_flip_negn (f : ℤ × ℤ → ℝ) (m n : ℤ) :
    n77_ai2_flip f (m, -n) = n77_ai2_flip f (m, n) := by
  simp only [n77_ai2_flip, neg_neg]; ring

lemma n77_ai2_flip_abs (f : ℤ × ℤ → ℝ) (m n : ℤ) :
    n77_ai2_flip f (m, n) = n77_ai2_flip f (|m|, |n|) := by
  rcases abs_choice m with hm | hm <;> rcases abs_choice n with hn | hn <;>
    rw [hm, hn] <;> simp only [n77_ai2_flip_negm, n77_ai2_flip_negn]

lemma n77_ai2_jmod (i : Fin ((11 - 1) / 2)) {n : ℤ} (h : 11 ∣ n) :
    ¬ n ≡ n77_ai2_jOf i [ZMOD 11] ∧ ¬ -n ≡ n77_ai2_jOf i [ZMOD 11] := by
  obtain ⟨h1, h2⟩ := n77_ai2_jOf_range i
  simp only [Int.ModEq]
  omega

/-- **The coefficient identity** after summing over the four sign changes. -/
lemma n77_ai2_coef (i : Fin ((11 - 1) / 2)) (x : ℤ × ℤ) :
    n77_ai2_flip (n77_ai2_cZ (n77_ai2_jOf i)) x = n77_ai2_flip (n77_ai2_cH i) x := by
  obtain ⟨m, n⟩ := x
  rw [n77_ai2_flip_abs, n77_ai2_flip_abs (n77_ai2_cH i)]
  have ha := abs_nonneg m
  have hb := abs_nonneg n
  generalize |m| = a at ha ⊢
  generalize |n| = b at hb ⊢
  have hk0 : n77_ai1_km4 0 = 0 := by decide
  have hc0 : n77_ac2_chiP 11 (i + 1) 0 = 0 := by
    have := n77_ac2_chiC_zero 11 (i + 1); simp only [n77_ac2_chiC] at this; exact_mod_cast this
  have hl0 : n77_ac2_k12 0 = 0 := by decide
  rcases ha.lt_or_eq with ha | rfl
  swap
  · simp [n77_ai2_flip, n77_ai2_cZ, n77_ai2_cH, hk0]
  rcases hb.lt_or_eq with hb | rfl
  swap
  · simp [n77_ai2_flip, n77_ai2_cZ, n77_ai2_cH, hc0, hl0]
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hF := n77_ai2_F1 i b
  have hchi := n77_ac2_chiP_neg 11 (i + 1) b
  have hkn := n77_ai2_km4_neg a
  have hln := n77_ac2_k12_neg b
  -- the four coefficients of `cZ`
  have z2 : n77_ai2_cZ (n77_ai2_jOf i) (-a, b) = 0 := by
    simp only [n77_ai2_cZ]; rw [if_neg]; intro h; have := h.1; rw [abs_of_pos hb] at this; omega
  have z3 : n77_ai2_cZ (n77_ai2_jOf i) (-a, -b) = 0 := by
    simp only [n77_ai2_cZ]; rw [if_neg]; intro h; have := h.1
    rw [abs_neg, abs_of_pos hb] at this; omega
  have hsb : b.sign = 1 := Int.sign_eq_one_of_pos hb
  have hsnb : (-b).sign = -1 := by rw [Int.sign_neg, hsb]
  -- the four coefficients of `cH`
  have s1 : Real.sign (-(b : ℝ)) = -1 := Real.sign_of_neg (by linarith)
  have s2 : Real.sign (-((-b : ℤ) : ℝ)) = 1 := by push_cast; exact Real.sign_of_pos (by linarith)
  have s3 : Real.sign (11 * (a : ℝ) - 2 * ((-b : ℤ) : ℝ)) = 1 := by
    push_cast; exact Real.sign_of_pos (by linarith)
  have s4 : Real.sign (11 * ((-a : ℤ) : ℝ) - 2 * (b : ℝ)) = -1 := by
    push_cast; exact Real.sign_of_neg (by linarith)
  have s5 : Real.sign (11 * ((-a : ℤ) : ℝ) - 2 * ((-b : ℤ) : ℝ)) =
      -Real.sign (11 * (a : ℝ) - 2 * b) := by
    rw [← Real.sign_neg]; congr 1; push_cast; ring
  have h2 : n77_ai2_cH i (a, -b) = 0 := by
    simp only [n77_ai2_cH, s2, s3]; ring
  have h3 : n77_ai2_cH i (-a, b) = 0 := by
    simp only [n77_ai2_cH, s1, s4]; ring
  have h4 : n77_ai2_cH i (-a, -b) = n77_ai2_cH i (a, b) := by
    simp only [n77_ai2_cH, s5, hkn, hchi]; push_cast; rw [s1]
    rw [show Real.sign (-((-(b : ℝ)))) = 1 by rw [neg_neg]; exact Real.sign_of_pos hbr]
    ring
  simp only [n77_ai2_flip, z2, z3, h2, h3, h4]
  rcases lt_trichotomy (2 * b) (11 * a) with hlt | heq | hgt
  · -- inside the cone
    have hr : ((2 * b : ℤ) : ℝ) < ((11 * a : ℤ) : ℝ) := by exact_mod_cast hlt
    push_cast at hr
    have s : Real.sign (11 * (a : ℝ) - 2 * b) = 1 := Real.sign_of_pos (by linarith)
    simp only [n77_ai2_cH, s, s1, hF]
    simp only [n77_ai2_cZ, abs_neg, abs_of_pos hb, hlt, true_and, hsb, hsnb, hln]
    split_ifs <;> push_cast <;> ring
  · -- on the boundary: `11 ∣ b`
    have hd : (11 : ℤ) ∣ b := by omega
    obtain ⟨j1, j2⟩ := n77_ai2_jmod i hd
    have hx : n77_ac2_chiP 11 (i + 1) b = 0 := by
      rw [hF, ite_eq_right_iff.2 (fun h ↦ absurd h j1), ite_eq_right_iff.2 (fun h ↦ absurd h j2)]
      ring
    simp only [n77_ai2_cH, hx, n77_ai2_cZ, abs_neg, abs_of_pos hb, heq, lt_irrefl, false_and,
      if_false]
    push_cast; ring
  · -- outside the cone
    have hr : ((11 * a : ℤ) : ℝ) < ((2 * b : ℤ) : ℝ) := by exact_mod_cast hgt
    push_cast at hr
    have s : Real.sign (11 * (a : ℝ) - 2 * b) = -1 := Real.sign_of_neg (by linarith)
    have hn1 : ¬ 2 * b < 11 * a := by omega
    simp only [n77_ai2_cH, s, s1, n77_ai2_cZ, abs_neg, abs_of_pos hb, hn1, false_and, if_false]
    ring

/-! ### The two series -/

/-- `q^{m²/8 − n²/264}`. -/
def n77_ai2_E (τ : ℂ) (x : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * τ * ((x.1 : ℂ) ^ 2 / 8 - (x.2 : ℂ) ^ 2 / 264))

lemma n77_ai2_zTerm_eq (j : ℤ) (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai1_zTerm j τ x = (n77_ai2_cZ j x : ℂ) * n77_ai2_E τ x := by
  simp only [n77_ai1_zTerm, n77_ai2_cZ, n77_ai2_E]
  split_ifs <;> push_cast <;> ring

lemma n77_ai2_hol_coef (i : Fin ((11 - 1) / 2)) (τ : ℂ) (x : ℤ × ℤ) :
    -1 / 4 * (n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x)) =
      (n77_ai2_cH i x : ℂ) * n77_ai2_E τ x := by
  simp only [n77_ai2_X, n77_ai2_hol, holLinTerm, n77_ai2_Bc1, n77_ai2_Bc2, n77_ai2_Bw,
    n77_ai2_Qr, n77_ai2_cH, n77_ai2_E, n77_ac2_chiC]
  have h0 : Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) (n77_ai2_r x) 0 = 0 := by simp [Bf]
  rw [h0]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

lemma n77_ai2_E_flip (τ : ℂ) (m n : ℤ) :
    n77_ai2_E τ (m, -n) = n77_ai2_E τ (m, n) ∧ n77_ai2_E τ (-m, n) = n77_ai2_E τ (m, n) ∧
      n77_ai2_E τ (-m, -n) = n77_ai2_E τ (m, n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [n77_ai2_E]

/-- `Σ_x f(x) = ¼Σ_x [f(m, n) + f(m, −n) + f(−m, n) + f(−m, −n)]` for summable `f`. -/
lemma n77_ai2_tsum_flip (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    ∑' x, (f x + f (x.1, -x.2) + f (-x.1, x.2) + f (-x.1, -x.2)) = 4 * ∑' x, f x := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)
  let e2 : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)
  let e3 : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.neg ℤ).prodCongr (Equiv.neg ℤ)
  have s1 : Summable fun x : ℤ × ℤ ↦ f (x.1, -x.2) := (e1.summable_iff.2 hf)
  have s2 : Summable fun x : ℤ × ℤ ↦ f (-x.1, x.2) := (e2.summable_iff.2 hf)
  have s3 : Summable fun x : ℤ × ℤ ↦ f (-x.1, -x.2) := (e3.summable_iff.2 hf)
  have t1 : ∑' x : ℤ × ℤ, f (x.1, -x.2) = ∑' x, f x := e1.tsum_eq f
  have t2 : ∑' x : ℤ × ℤ, f (-x.1, x.2) = ∑' x, f x := e2.tsum_eq f
  have t3 : ∑' x : ℤ × ℤ, f (-x.1, -x.2) = ∑' x, f x := e3.tsum_eq f
  rw [((hf.add s1).add s2).tsum_add s3, (hf.add s1).tsum_add s2, hf.tsum_add s1, t1, t2, t3]
  ring

/-- On Zagier's cone `2|n| < 11m`: `m²/8 − n²/264 ≥ (m² + n²)/4000`. -/
lemma n77_ai2_cone_Q {m n : ℤ} (h : 2 * |n| < 11 * m) :
    ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / 4000 ≤ (m : ℝ) ^ 2 / 8 - (n : ℝ) ^ 2 / 264 := by
  have h1 : (2 * |(n : ℝ)|) < 11 * m := by exact_mod_cast h
  have h2 : 0 ≤ 2 * |(n : ℝ)| := by positivity
  have h3 : 4 * (n : ℝ) ^ 2 ≤ 121 * (m : ℝ) ^ 2 := by
    have : (2 * |(n : ℝ)|) ^ 2 ≤ (11 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ h2 h1.le 2
    rw [mul_pow, mul_pow, sq_abs] at this; linarith
  nlinarith

/-- **Absolute convergence of Zagier's double sum.** -/
theorem n77_ai2_summable_zTerm (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (n77_ai1_zTerm j τ) := by
  refine Summable.of_norm ?_
  have hS := summable_explin_gauss (by positivity : 0 < τ.im / 2000) 1 (one_ne_zero (α := ℝ))
    (one_ne_zero (α := ℝ)) 0 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hS
  simp only [one_mul, add_zero]
  rw [n77_ai2_zTerm_eq, n77_ai2_cZ]
  split_ifs with h
  · obtain ⟨hc, -⟩ := h
    have hQ := n77_ai2_cone_Q hc
    have hE : ‖n77_ai2_E τ x‖ =
        rexp (-2 * π * τ.im * ((x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264)) := by
      rw [n77_ai2_E, show ((x.1 : ℂ) ^ 2 / 8 - (x.2 : ℂ) ^ 2 / 264) =
        (((x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264 : ℝ) : ℂ) by push_cast; ring, norm_cexp_tau_real]
    rw [norm_mul, hE, Complex.norm_real, Real.norm_eq_abs]
    have hk : |((n77_ai1_km4 x.1 * n77_ac2_k12 x.2 : ℤ) : ℝ)| ≤ 1 := by
      unfold n77_ai1_km4 n77_ac2_k12; split_ifs <;> norm_num
    have hsg : |((x.1 * x.2.sign : ℤ) : ℝ) - (x.2 : ℝ) / 6| ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
      have : |((x.1 * x.2.sign : ℤ) : ℝ)| ≤ |(x.1 : ℝ)| := by
        push_cast; rw [abs_mul]
        have : |((x.2.sign : ℤ) : ℝ)| ≤ 1 := by
          rcases Int.sign_trichotomy x.2 with h | h | h <;> rw [h] <;> norm_num
        nlinarith [abs_nonneg (x.1 : ℝ)]
      have h6 : |(x.2 : ℝ) / 6| ≤ |(x.2 : ℝ)| := by
        rw [abs_div]; have := abs_nonneg (x.2 : ℝ); norm_num; linarith
      exact (abs_sub _ _).trans (add_le_add this h6)
    have hxe : |(x.1 : ℝ)| + |(x.2 : ℝ)| ≤ rexp (|(x.1 : ℝ)| + |(x.2 : ℝ)|) := by
      have := Real.add_one_le_exp (|(x.1 : ℝ)| + |(x.2 : ℝ)|); linarith
    have hQe : rexp (-2 * π * τ.im * ((x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264)) ≤
        rexp (-π * (τ.im / 2000) * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π * τ.im)
      nlinarith
    calc |((n77_ai1_km4 x.1 * n77_ac2_k12 x.2 : ℤ) : ℝ) *
          (((x.1 * x.2.sign : ℤ) : ℝ) - (x.2 : ℝ) / 6)| *
          rexp (-2 * π * τ.im * ((x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264))
        ≤ 1 * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) *
          rexp (-π * (τ.im / 2000) * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) := by
          rw [abs_mul]; gcongr
      _ ≤ rexp (|(x.1 : ℝ)| + |(x.2 : ℝ)|) *
          rexp (-π * (τ.im / 2000) * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) := by
          rw [one_mul]; gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · simp only [ofReal_zero, zero_mul, norm_zero]; positivity

/-- **Zagier's double sum is the holomorphic part**:
`Σ_x zTerm_{j_i}(x) = −¼·Σ_x X_i(x)·[holomorphic term of Θ̂_w](r(x))`. -/
theorem n77_ai2_hol_eq {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((11 - 1) / 2)) :
    ∑' x, n77_ai1_zTerm (n77_ai2_jOf i) τ x =
      -1 / 4 * ∑' x, n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x) := by
  have sZ := n77_ai2_summable_zTerm (n77_ai2_jOf i) hτ
  have sH : Summable fun x ↦ -1 / 4 * (n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x)) :=
    (n77_ai2_Phi_tsum hτ i).1.mul_left _
  have key : ∀ x : ℤ × ℤ,
      n77_ai1_zTerm (n77_ai2_jOf i) τ x + n77_ai1_zTerm (n77_ai2_jOf i) τ (x.1, -x.2) +
        n77_ai1_zTerm (n77_ai2_jOf i) τ (-x.1, x.2) +
        n77_ai1_zTerm (n77_ai2_jOf i) τ (-x.1, -x.2) =
      -1 / 4 * (n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x)) +
        -1 / 4 * (n77_ai2_X i (x.1, -x.2) * n77_ai2_hol τ (n77_ai2_r (x.1, -x.2))) +
        -1 / 4 * (n77_ai2_X i (-x.1, x.2) * n77_ai2_hol τ (n77_ai2_r (-x.1, x.2))) +
        -1 / 4 * (n77_ai2_X i (-x.1, -x.2) * n77_ai2_hol τ (n77_ai2_r (-x.1, -x.2))) := by
    intro x
    obtain ⟨E1, E2, E3⟩ := n77_ai2_E_flip τ x.1 x.2
    simp only [n77_ai2_zTerm_eq, n77_ai2_hol_coef, E1, E2, E3]
    have h := n77_ai2_coef i x
    simp only [n77_ai2_flip] at h
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
    congr 1
    exact_mod_cast h
  have h1 := n77_ai2_tsum_flip _ sZ
  have h2 := n77_ai2_tsum_flip _ sH
  rw [tsum_congr key, h2, tsum_mul_left] at h1
  linear_combination -h1 / 4

end MockTheta.N77
