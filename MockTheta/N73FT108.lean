module

public import MockTheta.N73FCrit
public import MockTheta.N73FT108W
public import MockTheta.N60FLemmaP79
import Mathlib.Tactic

/-!
# v99 Theorem 108 (a), (b): `Φ̂ = Φ` and the vector `U_k` for the full modular group

Notation of v99 (`MockTheta.N60FLemmaP79`): `p = 2k + 3`, `p′ = 2k + 1`, `A = diag(p, −p′)`,
`b = (1/(2p), 1/(2p′))`, the classes `a = (α/(2p), β/(2p′))` (`n60f_ev`),
`û_a = e(−B(a, b))Φ̂_{a,b}`
(`n60f_Uh`, along any path `n60f_ZPath`) and the `K₀`-series `u_a = e(−B(a, b))Φ_{a,b}` (`n60f_u`).

* `n73f_Uh_S_cos` (in `MockTheta.N73FT108S`): for every path and `α`, `β` odd,
  `û_a(−1/τ) = (4/√(pp′))·Σ_{α′,β′} cos(παα′/(2p))·cos(πββ′/(2p′))·û_{a′}(τ)` over the odd
  `1 ≤ α′ ≤ 2k + 1`, `1 ≤ β′ ≤ 2k − 1`: formula (S) (`MockTheta.ZwegersS.Phihat_S`), the shifts
  `Φ̂_{a′,a} = e(B(a′, a))·û_{a′}`, and the folding of the `pp′` classes into pairs `±α′`, `±β′`
  (the classes `α′ = p`, `β′ = p′` give `0`);
* `n73f_theorem108_a`: `Φ̂_{a,b} = Φ_{a,b}` along the hyperbola `n60f_hyp k` for all odd `α`, `β`
  (the criterion `MockTheta.N73.n73f_Phihat_eq_Phi` with `M = 2k + 2`);
* `n73f_theorem108_b` (in `MockTheta.N73FT98`): `U_k(τ + 1) = D_k·U_k(τ)`,
  `U_k(−1/τ) = W_k·U_k(τ)`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N60

instance n73f_neZero1 (k : ℕ) : NeZero (n60f_N1 k) := ⟨by simp [n60f_N1]⟩
instance n73f_neZero2 (k : ℕ) : NeZero (n60f_N2 k) := ⟨by simp [n60f_N2]⟩

/-! ### The criterion for the classes `(j/(2(M + 1)), l/(2(M − 1)))` -/

/-- The class `(j/(2(M + 1)), l/(2(M − 1)))`, `M = m + 2`. -/
def n73f_od (m : ℕ) (j l : ℤ) : ℝ × ℝ :=
  ((j : ℝ) / (2 * ((m : ℝ) + 3)), (l : ℝ) / (2 * ((m : ℝ) + 1)))

/-- `(M − 1)X² ≠ (M + 1)Y²` for `Y ≠ 0`: `M² − 1` is not a square. -/
lemma n73f_no_zero (m : ℕ) (X Y : ℤ) (hY : Y ≠ 0) :
    ((m : ℝ) + 1) * (X : ℝ) ^ 2 ≠ ((m : ℝ) + 3) * (Y : ℝ) ^ 2 := by
  intro h
  have hns : ¬ IsSquare ((m + 1) * (m + 3) : ℕ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r (m + 1) with h1 | h1
    · have := Nat.mul_self_le_mul_self h1; nlinarith
    · have h1 : m + 2 ≤ r := h1
      have := Nat.mul_self_le_mul_self h1; nlinarith
  have hirr := irrational_sqrt_natCast_iff (n := (m + 1) * (m + 3)) |>.2 hns
  have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast hY
  have hsq : √(((m + 1) * (m + 3) : ℕ) : ℝ) * |(Y : ℝ)| = |((m : ℝ) + 1) * (X : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    congr 1; push_cast; linear_combination ((m : ℝ) + 1) * h.symm
  apply hirr.ne_rat (|((m : ℚ) + 1) * (X : ℚ)| / |(Y : ℚ)|)
  push_cast at hsq ⊢
  rw [eq_div_iff (abs_pos.2 hY0).ne', hsq]

lemma n73f_odd_ne {Y : ℤ} (hY : Odd Y) : Y ≠ 0 := fun h ↦ by subst h; norm_num at hY

lemma n73f_odd_sq_ge {Y : ℤ} (hY : Odd Y) : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by
  have := n73f_odd_ne hY
  have : 1 ≤ Y ^ 2 := by nlinarith [Int.one_le_abs this, sq_abs Y]
  exact_mod_cast this

lemma n73f_od_pt (m : ℕ) (j l : ℤ) (n : ℤ × ℤ) :
    pt (n73f_od m j l) n = (((j + 2 * ((m : ℤ) + 3) * n.1 : ℤ) : ℝ) / (2 * ((m : ℝ) + 3)),
      ((l + 2 * ((m : ℤ) + 1) * n.2 : ℤ) : ℝ) / (2 * ((m : ℝ) + 1))) := by
  simp only [pt, n73f_od]
  ext <;> simp <;> field_simp <;> ring

lemma n73f_odd_shift {l : ℤ} (hl : Odd l) (c n : ℤ) : Odd (l + 2 * c * n) := by
  have := hl.add_even (even_two_mul (c * n)); rwa [← mul_assoc] at this

/-- The hypotheses of the criterion for `(od j l, od j′ l′)`, all four odd. -/
lemma n73f_crit_od (m : ℕ) (j l j' l' : ℤ) (hl : Odd l) (hj : Odd j) (hj' : Odd j')
    (hl' : Odd l') : n73f_Crit m (n73f_od m j l) (n73f_od m j' l') where
  hQ n := by
    intro h
    have hQ0 : n73f_QQ m (pt (n73f_od m j l) n) = 0 := by rw [n73f_QQ_g, h]; ring
    apply n73f_no_zero m (j + 2 * ((m : ℤ) + 3) * n.1) (l + 2 * ((m : ℤ) + 1) * n.2)
      (n73f_odd_ne (n73f_odd_shift hl _ _))
    rw [n73f_od_pt] at hQ0
    simp only [Qf, n73f_P_eq, n73f_P'_eq] at hQ0
    set X : ℝ := ((j + 2 * ((m : ℤ) + 3) * n.1 : ℤ) : ℝ)
    set Y : ℝ := ((l + 2 * ((m : ℤ) + 1) * n.2 : ℤ) : ℝ)
    have h3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have key : 8 * ((m : ℝ) + 3) * ((m : ℝ) + 1) *
        ((((m : ℝ) + 3) * (X / (2 * ((m : ℝ) + 3))) ^ 2 -
          ((m : ℝ) + 1) * (Y / (2 * ((m : ℝ) + 1))) ^ 2) / 2) =
        ((m : ℝ) + 1) * X ^ 2 - ((m : ℝ) + 3) * Y ^ 2 := by
      field_simp; ring
    rw [hQ0, mul_zero] at key
    linarith
  hε := ⟨1 / (2 * ((m : ℝ) + 1)) ^ 2, by positivity, fun n ↦ by
    have hY := n73f_odd_sq_ge (n73f_odd_shift hl ((m : ℤ) + 1) n.2)
    rw [n73f_od_pt]
    simp only [div_pow]
    have : 1 / (2 * ((m : ℝ) + 1)) ^ 2 ≤
        ((l + 2 * ((m : ℤ) + 1) * n.2 : ℤ) : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) ^ 2 :=
      div_le_div_of_nonneg_right hY (by positivity)
    have h0 : 0 ≤ ((j + 2 * ((m : ℤ) + 3) * n.1 : ℤ) : ℝ) ^ 2 / (2 * ((m : ℝ) + 3)) ^ 2 := by
      positivity
    linarith⟩
  hx := by
    obtain ⟨j₀, rfl⟩ := hj; obtain ⟨l₀, rfl⟩ := hl
    refine ⟨(-(j₀ + l₀ + 1), j₀ + l₀ + 1), ?_⟩
    simp only [n73f_sig, n73f_od]; push_cast
    ext <;> simp <;> field_simp <;> ring
  hb := by
    obtain ⟨j₀, hj₀⟩ := hj; obtain ⟨l₀, hl₀⟩ := hl
    obtain ⟨j₁, rfl⟩ := hj'; obtain ⟨l₁, rfl⟩ := hl'
    refine ⟨(-(j₁ + l₁ + 1), j₁ + l₁ + 1), ?_, -(j₀ + l₀ + 1) * (j₁ + l₁ + 1), ?_⟩
    · simp only [n73f_sig, n73f_od]; push_cast
      ext <;> simp <;> field_simp <;> ring
    · simp only [Bf, n73f_od, n73f_P_eq, n73f_P'_eq, hj₀, hl₀]; push_cast
      field_simp; ring

lemma n73f_star_od (m : ℕ) (j l : ℤ) : star' (n73f_od m j l) = n73f_od m (-j) l := by
  simp only [star', n73f_od]; push_cast; ext <;> simp [neg_div]

/-- `Φ̂_{x,b} = Φ_{x,b}` for `x = od j l`, `b = od j′ l′`, all odd. -/
lemma n73f_Ph_od {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ) (j l j' l' : ℤ) (hl : Odd l) (hj : Odd j)
    (hj' : Odd j') (hl' : Odd l') :
    n73f_Ph m (n73f_od m j l) (n73f_od m j' l') τ =
      n73f_Phi m (n73f_od m j l) (n73f_od m j' l') τ :=
  n73f_Phihat_eq_Phi hτ _ _ (n73f_crit_od m j l j' l' hl hj hj' hl') (by
    rw [n73f_star_od, n73f_star_od]
    exact n73f_crit_od m (-j) l (-j') l' hl hj.neg hj'.neg hl')

/-! ### The family of v99: `M = 2k + 2` -/

variable {k : ℕ}

lemma n73f_ev_eq (α β : ℤ) : n60f_ev k α β = n73f_od (2 * k) α β := by
  simp only [n60f_ev, n73f_od, n60f_N1_eq, n60f_N2_eq]; push_cast; ring_nf

lemma n73f_b_eq : n60f_b k = n73f_od (2 * k) 1 1 := by
  simp only [n60f_b, n73f_od, n60f_N1_eq, n60f_N2_eq]; push_cast; ext <;> simp

lemma n73f_T_eq : n60f_T k = n73f_T (2 * k) := by
  simp only [n60f_T, n73f_T, n73f_b, n60f_N2_eq]; push_cast; rfl

lemma n73f_B_hyp (r : ℝ × ℝ) (x : ℝ) :
    Bf (n60f_N1 k) (n60f_N2 k) r (n60f_hypc k x) =
      -Bf (n73f_P (2 * k)) (n73f_P' (2 * k)) r (n73f_hypc (2 * k) (-x)) := by
  simp only [Bf, n60f_hypc, n73f_hypc, n73f_a, n73f_b, Real.sinh_neg, Real.cosh_neg,
    n60f_N1_eq, n60f_N2_eq]
  push_cast
  have h1 : √(2 / (2 * (k : ℝ) + 3)) = 1 / √((2 * (k : ℝ) + 3) / 2) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have h2 : √(2 / (2 * (k : ℝ) + 1)) = 1 / √((2 * (k : ℝ) + 1) / 2) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [h1, h2]; ring

/-- `Φ̂` along `n60f_hyp k` (from `c₁` to `c₂`) is `Φ̂` along `c(x) = (sinh x/a, −cosh x/b)`. -/
lemma n73f_Phihat_hyp (a b : ℝ × ℝ) (τ : ℂ) :
    Phihat (n60f_N1 k) (n60f_N2 k) (n60f_hyp k).c (-(n60f_hyp k).T) (n60f_hyp k).T a b τ =
      n73f_Ph (2 * k) a b τ := by
  simp only [Phihat_def, n73f_Ph]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [phT]
  congr 1
  simp only [n60f_hyp, n73f_T_eq]
  set G := fun x : ℝ ↦ cexp (-(π * τ.im * (Bf (n73f_P (2 * k)) (n73f_P' (2 * k))
    (a + ((n.1 : ℝ), (n.2 : ℝ))) (n73f_hypc (2 * k) x)) ^ 2 : ℝ))
  have hG : ∀ x : ℝ, cexp (-(π * τ.im * (Bf (n60f_N1 k) (n60f_N2 k)
      (a + ((n.1 : ℝ), (n.2 : ℝ))) (n60f_hypc k x)) ^ 2 : ℝ)) = G (-x) := fun x ↦ by
    simp only [G]; rw [n73f_B_hyp, neg_sq]
  rw [intervalIntegral.integral_congr (fun x _ ↦ hG x), intervalIntegral.integral_comp_neg G,
    neg_neg]

lemma n73f_rhoA_eq (r : ℝ × ℝ) : n73f_rhoA (2 * k) r = n60f_rhoA k r := by
  have hab : 0 < 2 * n73f_a (2 * k) * n73f_b (2 * k) := by
    have := n73f_a_pos (2 * k); have := n73f_b_pos (2 * k); positivity
  have e3 : n73f_BB (2 * k) r (n73f_hypc (2 * k) (n73f_T (2 * k))) *
      n73f_BB (2 * k) r (n73f_hypc (2 * k) (-n73f_T (2 * k))) =
      ((2 * n73f_a (2 * k) * n73f_b (2 * k)) * (2 * n73f_a (2 * k) * n73f_b (2 * k))) *
        (r.2 ^ 2 - r.1 ^ 2) := by
    rw [n73f_BB_hypc, n73f_BB_hypc, n73f_gg_T, n73f_gg_mT]; ring
  have e4 := n60f_Bc_prod k r
  rw [n73f_rhoA, n60f_rhoA, e3, e4, sgn_cmul (by positivity),
    sgn_cmul (mul_pos (n60f_N1_pos k) (n60f_N2_pos k))]

lemma n73f_rhoP_eq (r : ℝ × ℝ) : n73f_rhoP (2 * k) r = n60f_rhoP k r := rfl

lemma n73f_Phi_eq (x b : ℝ × ℝ) (τ : ℂ) (hx : ∀ n, pt x n ≠ 0) :
    n73f_Phi (2 * k) x b τ = n60f_Phi k x b τ := by
  simp only [n73f_Phi, n60f_Phi]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [n73f_wt_eq _ (hx n), n73f_rhoA_eq, n73f_rhoP_eq]
  have h := n60f_rho_K0 (k := k) (pt x n) τ.im
  have hQ : n73f_QQ (2 * k) (pt x n) = n60f_Q k (n60f_pt x n) := rfl
  have hB : n73f_BB (2 * k) (pt x n) b = n60f_B k (n60f_pt x n) b := rfl
  rw [hQ, hB]
  change _ = _ * _ * ((n60f_rhoA k (pt x n) * K0 (2 * π * n60f_Q k (pt x n) * τ.im) +
    n60f_rhoP k (pt x n) * K0 (-(2 * π * n60f_Q k (pt x n) * τ.im)) : ℝ) : ℂ)
  rw [h, show (2 * π * I * τ.re * (n60f_Q k (n60f_pt x n) : ℂ)) =
    2 * π * I * (n60f_Q k (n60f_pt x n) : ℂ) * τ.re by ring]
  push_cast; ring

lemma n73f_od_pt_ne (m : ℕ) (j l : ℤ) (hl : Odd l) (n : ℤ × ℤ) : pt (n73f_od m j l) n ≠ 0 := by
  intro h0
  have h2 := congrArg Prod.snd h0
  rw [n73f_od_pt] at h2
  change ((l + 2 * ((m : ℤ) + 1) * n.2 : ℤ) : ℝ) / (2 * ((m : ℝ) + 1)) = 0 at h2
  rcases div_eq_zero_iff.1 h2 with h2 | h2
  · exact n73f_odd_ne (n73f_odd_shift hl _ _) (Int.cast_eq_zero.1 h2)
  · have : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    linarith

/-- **Theorem 108 (a)** of v99: `Φ̂_{a,b} = Φ_{a,b}` for `a = (α/(2p), β/(2p′))`, `α`, `β` odd.

Scope: every `k ≥ 0` and all odd `α`, `β` (the text: `(α, β) ∈ 𝒜_k`); `Φ̂` by (2.7) along
Zwegers' hyperbola `n60f_hyp k` from `c₁` to `c₂` (`MockTheta.ZwegersS.Phihat`), `Φ` the
`K₀`-series with the weights `ρ_A`, `ρ_A^⊥` (`n60f_Phi`); so `û_a = u_a`, the series of Lemma P79
(iii). The proof is the paper's criterion (second alternative), proved for this path
(`n73f_Phihat_eq_Phi`), with its hypotheses checked for the classes.

[formalises: v99 Theorem 108 (a)] -/
theorem n73f_theorem108_a (α β : ℤ) (hα : Odd α) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    Phihat (n60f_N1 k) (n60f_N2 k) (n60f_hyp k).c (-(n60f_hyp k).T) (n60f_hyp k).T
        (n60f_ev k α β) (n60f_b k) τ = n60f_Phi k (n60f_ev k α β) (n60f_b k) τ ∧
      n60f_Uh (n60f_hyp k) (n60f_ev k α β) τ = n60f_u k (n60f_ev k α β) τ := by
  have h : Phihat (n60f_N1 k) (n60f_N2 k) (n60f_hyp k).c (-(n60f_hyp k).T) (n60f_hyp k).T
      (n60f_ev k α β) (n60f_b k) τ = n60f_Phi k (n60f_ev k α β) (n60f_b k) τ := by
    rw [n73f_Phihat_hyp, n73f_ev_eq, n73f_b_eq,
      n73f_Ph_od hτ (2 * k) α β 1 1 hβ hα odd_one odd_one,
      n73f_Phi_eq _ _ _ (n73f_od_pt_ne _ α β hβ)]
  exact ⟨h, by rw [n60f_Uh, h, n60f_u]⟩

end MockTheta.N73

end
