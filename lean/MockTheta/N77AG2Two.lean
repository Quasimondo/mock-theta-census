module

public import MockTheta.N77AG2Wtwo
import Mathlib.Tactic

/-!
# v285 Corollary 154 (2): the two-term asymptotic of `g(n)`

With `C₀ = (V/(6π²))^{1/4}`, `A(n) = C₀n^{−3/4}e^{√(Vn)}`, `θ = √(Vn) + 3π/8`, `ε = κ_g/√n`:

* `n77_ag2_g_two`: `g(n) = (−1)ⁿA(n)[(1 + ε)sin θ − ε cos θ] + O(n^{−7/4}e^{√(Vn)})`, from
  `n77_ag2_W_two` and Corollary 154 (1) (`n77_ag1_C154a`, error `O(n^{−3/4}e^{√(Vn)/2})`);
* `n77_ag2_trig`: `(1 + ε)sin(θ − ε) = (1 + ε)sin θ − ε cos θ + O(ε²)`;
* `n77_ag2_u_approx`: the normalised `u(n) = (−1)ⁿg(n)/A(n)` satisfies
  `|u(n) − (1 + ε)sin ψ(√n)| ≤ K/n`, `ψ(z) = √V·z + 3π/8 − κ_g/z`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7 MockTheta.N71 MockTheta.V224

/-- `A(n) = C₀n^{−3/4}e^{√(Vn)}`. -/
def n77_ag2_A (n : ℕ) : ℝ := n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (√(Vcl * n))

/-- The bracket `(1 + ε)sin θ − ε cos θ`, `θ = √(Vn) + 3π/8`, `ε = κ_g/√n`. -/
def n77_ag2_br (n : ℕ) : ℝ :=
  (1 + n77_ab2_kappa / √(n : ℝ)) * Real.sin (√(Vcl * n) + 3 * π / 8) -
    n77_ab2_kappa / √(n : ℝ) * Real.cos (√(Vcl * n) + 3 * π / 8)

/-- The phase `ψ(z) = √V·z + 3π/8 − κ_g/z`. -/
def n77_ag2_psi (z : ℝ) : ℝ := √Vcl * z + 3 * π / 8 - n77_ab2_kappa / z

/-- The normalised coefficient `u(n) = (−1)ⁿg(n)/A(n)`. -/
def n77_ag2_u (n : ℕ) : ℝ := (-1) ^ n * (zf_g n : ℝ) / n77_ag2_A n

lemma n77_ag2_C0_pos : 0 < n77_ag2_C0 := by
  have := n71_f_Vpos; unfold n77_ag2_C0; positivity

lemma n77_ag2_A_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n77_ag2_A n := by
  have := n77_ag2_C0_pos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold n77_ag2_A
  positivity

/-- `n^{−3/4}e^{√(Vn)/2} ≤ n^{−7/4}e^{√(Vn)}` for `n ≥ 400`. -/
lemma n77_ag2_half_le {n : ℕ} (hn : 400 ≤ n) :
    (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) ≤
      (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV := n71_c_V_bounds.1
  set w := N44.n44_wn n
  have hw : √(Vcl * n) = 2 * w := by simp only [w, N44.n44_wn]; ring
  have hw0 : 0 ≤ w := by simp only [w, N44.n44_wn]; positivity
  have hw4 : w ^ 4 = (Vcl * n) ^ 2 / 16 := by
    simp only [w, N44.n44_wn]
    rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]; norm_num
  have hnw : (n : ℝ) ≤ Real.exp w := by
    have h := Real.pow_div_factorial_le_exp w hw0 4
    rw [hw4] at h
    refine le_trans ?_ h
    have hn' : (400 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Nat.factorial]; push_cast
    rw [le_div_iff₀ (by norm_num)]
    have h1 : (n : ℝ) ≤ Vcl * n := by nlinarith
    have h2 : (n : ℝ) * n ≤ (Vcl * n) ^ 2 := by nlinarith
    nlinarith
  have e1 : (n : ℝ) ^ (-(3 / 4 : ℝ)) = (n : ℝ) ^ (-(7 / 4 : ℝ)) * n := by
    rw [show (-(3 / 4 : ℝ)) = -(7 / 4) + 1 by norm_num, Real.rpow_add_one h0.ne']
  rw [e1, hw, show 2 * w = w + w by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnw (Real.exp_pos _).le)
    (by positivity)

/-- **The two-term asymptotic of `g(n)`**: `|g(n) − (−1)ⁿA(n)[(1 + ε)sin θ − ε cos θ]| ≤
K·n^{−7/4}e^{√(Vn)}`. -/
theorem n77_ag2_g_two : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * n77_ag2_br n)| ≤
      K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n))) := by
  obtain ⟨K1, N1, h1⟩ := n77_ag1_C154a.1
  obtain ⟨K2, N2, h2⟩ := n77_ag2_W_two
  refine ⟨|K1| + K2, max (max N1 N2) 400, fun n hn ↦ ?_⟩
  have hn1 := h1 n (le_of_max_le_left (le_of_max_le_left hn))
  have hn2 := h2 n (le_of_max_le_right (le_of_max_le_left hn))
  have hn4 : 400 ≤ n := le_of_max_le_right hn
  have hh := n77_ag2_half_le hn4
  have hY : |(zf_g n : ℝ) - (-1) ^ n * n77_ab3_W (n71_f_J n) n| ≤
      |K1| * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n))) := by
    refine hn1.trans ?_
    calc K1 * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))
        ≤ |K1| * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
          gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have hW : |(-1) ^ n * n77_ab3_W (n71_f_J n) n - (-1) ^ n * (n77_ag2_A n * n77_ag2_br n)| ≤
      K2 * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n))) := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp only [n77_ag2_A, n77_ag2_br]
    exact hn2
  have := abs_sub_le (zf_g n : ℝ) ((-1) ^ n * n77_ab3_W (n71_f_J n) n)
    ((-1) ^ n * (n77_ag2_A n * n77_ag2_br n))
  linarith

/-- `(1 + ε)sin(θ − ε) = (1 + ε)sin θ − ε cos θ + O(ε²)` for `|ε| ≤ 1`. -/
lemma n77_ag2_trig (θ ε : ℝ) (hε : |ε| ≤ 1) :
    |(1 + ε) * Real.sin (θ - ε) - ((1 + ε) * Real.sin θ - ε * Real.cos θ)| ≤ 3 * ε ^ 2 := by
  have hc1 : |Real.cos ε - 1| ≤ ε ^ 2 / 2 := by
    rw [abs_le]
    constructor
    · linarith [Real.one_sub_sq_div_two_le_cos (x := ε)]
    · linarith [Real.cos_le_one ε, sq_nonneg ε]
  have hs1 : |Real.sin ε - ε| ≤ ε ^ 2 / 2 := by
    have h := Real.sin_bound hε
    have h3 : |ε| ^ 3 ≤ ε ^ 2 := by
      rw [show |ε| ^ 3 = |ε| * ε ^ 2 by rw [pow_succ, sq_abs, mul_comm]]
      nlinarith [sq_nonneg ε, abs_nonneg ε]
    have h5 : |ε| ^ 5 ≤ ε ^ 2 := by
      rw [show |ε| ^ 5 = |ε| ^ 3 * |ε| ^ 2 by ring, sq_abs]
      have : |ε| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hε
      nlinarith [sq_nonneg ε]
    have e : Real.sin ε - ε = (Real.sin ε - (ε - ε ^ 3 / 6)) - ε ^ 3 / 6 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have hss : |ε * Real.sin ε| ≤ ε ^ 2 := by
    rw [abs_mul, sq, ← abs_mul_abs_self ε]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  have e : (1 + ε) * Real.sin (θ - ε) - ((1 + ε) * Real.sin θ - ε * Real.cos θ) =
      (1 + ε) * Real.sin θ * (Real.cos ε - 1) - Real.cos θ * ((Real.sin ε - ε) + ε * Real.sin ε) :=
    by rw [Real.sin_sub]; ring
  rw [e]
  have h1e : |1 + ε| ≤ 2 := by rw [abs_le] at hε ⊢; constructor <;> linarith
  have hsin := Real.abs_sin_le_one θ
  have hcos := Real.abs_cos_le_one θ
  calc |(1 + ε) * Real.sin θ * (Real.cos ε - 1) -
        Real.cos θ * ((Real.sin ε - ε) + ε * Real.sin ε)|
      ≤ |1 + ε| * |Real.sin θ| * |Real.cos ε - 1| +
          |Real.cos θ| * (|Real.sin ε - ε| + |ε * Real.sin ε|) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
        exact abs_add_le _ _
    _ ≤ 2 * 1 * (ε ^ 2 / 2) + 1 * (ε ^ 2 / 2 + ε ^ 2) := by gcongr
    _ = 2.5 * ε ^ 2 := by ring
    _ ≤ 3 * ε ^ 2 := by nlinarith [sq_nonneg ε]

/-- `ψ(√n) = θ − ε`. -/
lemma n77_ag2_psi_sqrt (n : ℕ) :
    n77_ag2_psi (√(n : ℝ)) = (√(Vcl * n) + 3 * π / 8) - n77_ab2_kappa / √(n : ℝ) := by
  rw [n77_ag2_psi, Real.sqrt_mul n71_f_Vpos.le]

/-- `|κ_g| ≤ 1/8`. -/
lemma n77_ag2_kappa_abs : |n77_ab2_kappa| ≤ 1 / 8 := by
  have hd := n77_ab2_Delta_bounds
  have he := n77_ab2_Delta_eq
  have hV := n71_c_V_bounds
  have hs : √Vcl ≤ 1.01 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [hV.2]
  have hs0 : 0 < √Vcl := Real.sqrt_pos.2 n71_f_Vpos
  have hk : n77_ab2_kappa = n77_ab2_Delta * √Vcl / 2 := by
    rw [he]; field_simp
  rw [hk, abs_le]
  constructor <;> nlinarith

/-- **The normalised form**: `|u(n) − (1 + ε)sin ψ(√n)| ≤ K/n`. -/
theorem n77_ag2_u_approx : ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    |n77_ag2_u n - (1 + n77_ab2_kappa / √(n : ℝ)) * Real.sin (n77_ag2_psi (√(n : ℝ)))| ≤
      K / n := by
  obtain ⟨K, N, h⟩ := n77_ag2_g_two
  have hC := n77_ag2_C0_pos
  refine ⟨|K| / n77_ag2_C0 + 3 * n77_ab2_kappa ^ 2, max N 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA := n77_ag2_A_pos hn1
  have hg := h n (le_of_max_le_left hn)
  -- `|u − br| ≤ |K|/(C₀n)`
  have h1 : |n77_ag2_u n - n77_ag2_br n| ≤ |K| / n77_ag2_C0 / n := by
    have e : n77_ag2_u n - n77_ag2_br n =
        (-1) ^ n * ((zf_g n : ℝ) - (-1) ^ n * (n77_ag2_A n * n77_ag2_br n)) / n77_ag2_A n := by
      rw [n77_ag2_u]; field_simp
      have hsq : ((-1 : ℝ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; simp
      linear_combination (n77_ag2_A n * n77_ag2_br n) * hsq
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hA,
      div_le_iff₀ hA]
    refine hg.trans ?_
    have hsc : (n : ℝ) ^ (-(7 / 4 : ℝ)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) / n := by
      rw [show (-(3 / 4 : ℝ)) = -(7 / 4) + 1 by norm_num, Real.rpow_add_one h0.ne']; field_simp
    rw [hsc, n77_ag2_A]
    have : K ≤ |K| := le_abs_self K
    have hp : 0 ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) / n * Real.exp (√(Vcl * n)) := by positivity
    calc K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) / n * Real.exp (√(Vcl * n)))
        ≤ |K| * ((n : ℝ) ^ (-(3 / 4 : ℝ)) / n * Real.exp (√(Vcl * n))) := by gcongr
      _ = _ := by field_simp
  -- `|br − (1 + ε)sin ψ| ≤ 3ε² = 3κ²/n`
  set ε := n77_ab2_kappa / √(n : ℝ)
  have hε : |ε| ≤ 1 := by
    simp only [ε]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 h0), div_le_one (Real.sqrt_pos.2 h0)]
    have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
    linarith [n77_ag2_kappa_abs]
  have h2 := n77_ag2_trig (√(Vcl * n) + 3 * π / 8) ε hε
  have hε2 : ε ^ 2 = n77_ab2_kappa ^ 2 / n := by
    simp only [ε]; rw [div_pow, Real.sq_sqrt h0.le]
  rw [← n77_ag2_psi_sqrt] at h2
  have hbr : n77_ag2_br n = (1 + ε) * Real.sin (√(Vcl * n) + 3 * π / 8) -
      ε * Real.cos (√(Vcl * n) + 3 * π / 8) := rfl
  rw [← hbr, hε2] at h2
  have := abs_sub_le (n77_ag2_u n) (n77_ag2_br n) ((1 + ε) * Real.sin (n77_ag2_psi (√(n : ℝ))))
  rw [abs_sub_comm (n77_ag2_br n)] at this
  calc _ ≤ |K| / n77_ag2_C0 / n + 3 * (n77_ab2_kappa ^ 2 / n) := by linarith
    _ = _ := by field_simp

end MockTheta.N77
