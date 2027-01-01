module

public import MockTheta.N26P8
public import MockTheta.N73AThm35
import Mathlib.Tactic

/-!
# Theorem 36 of v54: the other side of the third-order vector

Notation of v54 §1 and of `MockTheta.N26P8`: `h₃ = (g₁, g₀, −g₂)ᵀ` (`N26.n26_p8_h3`),
`ρ₃` (`N26.n26_p8_rho3`), `k₃ = −2√3·e^{−πi/4}` (`n73a_k3`), `c(τ) = e^{πi/4}τ^{−1/2}`
(`eichlerC`), `F₃(τ) = (q^{−1/24}f(q), 2q^{1/3}ω(q^{1/2}), 2q^{1/3}ω(−q^{1/2}))ᵀ` (`n73a_F3`),
`N₃(τ) = k₃·∫₀^{i∞} h₃(z)(z + τ)^{−1/2} dz` continued to the cut plane (`eichlerP`).

* `n73a_h3F`: `h₃` written as `(F_{c₁}, F_{c₀}, −F_{c₂})` on all of `ℂ` (equal to `h₃` above the
  axis, `n73a_h3F_eq`); `n73a_h3F_hyp`: the hypotheses of Proposition P7 (Lemma P8);
* `n73a_G3_read`: `G = (q^{−1/24}·2ψ(Q), 2q^{1/3}(−P·W(P)), 2q^{1/3}(P·W(−P)))ᵀ`, `P = Q^{1/2}`;
  `n73a_thm36_whole`: the whole theorem;
* `n73a_thm36`: **Theorem 36**: below the axis the law `G = c·ρ₃·G(−1/τ) + N₃` has exactly one
  solution, the explicit vector `n73a_G3`; above the axis, given (W3),
  `F₃ − k₃·∫_{−τ̄}^{i∞} h₃(z)(z + τ)^{−1/2} dz` satisfies the homogeneous law.
-/

@[expose] public section

open Complex Set MeasureTheory Matrix QSeries.Modular ComplexConjugate
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60

/-- The coefficient vector `(c₁, c₀, −c₂)` of `h₃`. -/
def n73a_c3 (n : ℤ) : Fin 3 → ℂ := ![n26_p8_c1 n, n26_p8_c0 n, -n26_p8_c2 n]

/-- `h₃ = (F_{c₁}, F_{c₀}, −F_{c₂})ᵀ`, `F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/12}`. -/
def n73a_h3F (z : ℂ) : Fin 3 → ℂ :=
  fun i ↦ ∑' n : ℕ, (n : ℂ) * n73a_c3 n i * cexp (π * I * (n : ℂ) ^ 2 * z / ((12 : ℕ) : ℂ))

/-- `Θ₃(τ) = Σ_{n≥1} (c₁, c₀, −c₂)ᵀ(n)·e^{−πin²τ/12}`. -/
def n73a_Theta3 (τ : ℂ) : Fin 3 → ℂ :=
  fun i ↦ ∑' n : ℕ, n73a_c3 n i * cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 : ℕ) : ℂ)))

/-- `k₃ = −2√3·e^{−πi/4}`. -/
def n73a_k3 : ℂ := -2 * ((√3 : ℝ) : ℂ) * cexp (-(π * I / 4))

theorem n73a_e_abs (e : ℤ → ℤ) (he : ∀ m, e m = 1 ∨ e m = -1 ∨ e m = 0) (m : ℤ) :
    ‖((e m : ℂ) / 6)‖ ≤ 1 := by
  rw [norm_div]
  rcases he m with h | h | h <;> rw [h] <;> norm_num

theorem n73a_e0_val (m : ℤ) : n26_p8_e0 m = 1 ∨ n26_p8_e0 m = -1 ∨ n26_p8_e0 m = 0 := by
  unfold n26_p8_e0; split_ifs <;> simp

theorem n73a_e1_val (m : ℤ) : n26_p8_e1 m = 1 ∨ n26_p8_e1 m = -1 ∨ n26_p8_e1 m = 0 := by
  unfold n26_p8_e1; split_ifs <;> simp

theorem n73a_e2_val (m : ℤ) : n26_p8_e2 m = 1 ∨ n26_p8_e2 m = -1 ∨ n26_p8_e2 m = 0 := by
  unfold n26_p8_e2; split_ifs <;> simp

theorem n73a_c3_norm (n : ℤ) (i : Fin 3) : ‖n73a_c3 n i‖ ≤ 1 := by
  fin_cases i
  · exact n73a_e_abs _ n73a_e1_val n
  · exact n73a_e_abs _ n73a_e0_val n
  · simp only [n73a_c3, Fin.reduceFinMk, Matrix.cons_val, norm_neg]
    exact n73a_e_abs _ n73a_e2_val n

theorem n73a_c3_zero (i : Fin 3) : n73a_c3 ((0 : ℕ) : ℤ) i = 0 := by
  fin_cases i <;> simp [n73a_c3, n26_p8_c0, n26_p8_c1, n26_p8_c2, n26_p8_e0, n26_p8_e1,
    n26_p8_e2]

theorem n73a_h3F_comp (z : ℂ) :
    n73a_h3F z = ![oddCharTheta 12 n26_p8_c1 z, oddCharTheta 12 n26_p8_c0 z,
      -oddCharTheta 12 n26_p8_c2 z] := by
  ext i
  fin_cases i
  · simp [n73a_h3F, n73a_c3, oddCharTheta]
  · simp [n73a_h3F, n73a_c3, oddCharTheta]
  · simp only [n73a_h3F, n73a_c3, oddCharTheta, Fin.reduceFinMk,
      Matrix.cons_val, Nat.cast_ofNat]
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    ring

/-- `h₃ = (F_{c₁}, F_{c₀}, −F_{c₂})` above the axis. -/
theorem n73a_h3F_eq {z : ℂ} (hz : 0 < z.im) : n73a_h3F z = n26_p8_h3 z := by
  rw [n73a_h3F_comp, n26_p8_h3, n26_p8_g0_eq_F hz, n26_p8_g1_eq_F hz, n26_p8_g2_eq_F hz]

/-- `h₃` satisfies the hypotheses of Proposition P7 with `ρ = ρ₃` (by Lemma P8). -/
theorem n73a_h3F_hyp : EichlerHyp n73a_h3F n26_p8_rho3 where
  holo := by
    rw [differentiableOn_pi]
    intro i
    exact differentiableOn_theta (M := 12) (by norm_num) (a := fun n : ℕ ↦ n73a_c3 n i)
      (fun n ↦ n73a_c3_norm n i)
  law := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw
    have hw' : 0 < (-1 / w).im := by
      rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
      exact div_pos hw (normSq_pos.mpr hw0)
    rw [n73a_h3F_eq hw, n73a_h3F_eq hw', n26_lemmaP8 hw, neg_smul]
  decay := by
    have hb : ∀ i : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 ≤ w.im →
        ‖n73a_h3F w i‖ ≤ C * Real.exp (-(π / 12) * w.im) := fun i ↦ by
      obtain ⟨C, hC, h⟩ := oddCharTheta_norm_le (M := 12) (by norm_num)
        (c := fun n : ℤ ↦ n73a_c3 n i) (fun n ↦ n73a_c3_norm n i) one_pos
      refine ⟨C, hC, fun w hw ↦ ?_⟩
      have := h w hw
      rw [show -π * w.im / ((12 : ℕ) : ℝ) = -(π / 12) * w.im by push_cast; ring] at this
      simpa [oddCharTheta, n73a_h3F] using this
    choose C hC hb using hb
    have := hC 0; have := hC 1; have := hC 2
    refine ⟨C 0 + C 1 + C 2, π / 12, by positivity, fun w hw ↦ ?_⟩
    have hP : 0 ≤ Real.exp (-(π / 12) * w.im) := (Real.exp_pos _).le
    refine (pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun i ↦ ?_
    have h0 := hb 0 w hw
    have h1 := hb 1 w hw
    have h2 := hb 2 w hw
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith
    · simp only [Fin.mk_one]; nlinarith
    · simp only [Fin.reduceFinMk]; nlinarith

/-- `∫_{−τ}^{−τ+i∞} h₃(z)(z + τ)^{−1/2} dz = e^{πi/4}·√12·Θ₃(τ)` for `Im τ < 0`. -/
theorem n73a_G_h3 {τ : ℂ} (hτ : τ.im < 0) :
    eichlerQ n73a_h3F 1 (-τ) τ = (cexp (π * I / 4) * ((√12 : ℝ) : ℂ)) • n73a_Theta3 τ := by
  have hint := integrableOn_vert n73a_h3F_hyp (a := -τ) (u := τ) (by simpa using hτ) (by simp)
  ext i
  unfold eichlerQ
  rw [one_smul, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n73a_h3F]
  rw [integral_theta_vert (M := 12) (by norm_num) (a := fun n : ℕ ↦ n73a_c3 n i)
    (fun n ↦ n73a_c3_norm n i) (n73a_c3_zero i) hτ, n73a_Theta3]
  push_cast
  rfl

theorem n73a_k3_mul : n73a_k3 * (cexp (π * I / 4) * ((√12 : ℝ) : ℂ)) = -12 := by
  have hs : ((√3 : ℝ) : ℂ) * ((√12 : ℝ) : ℂ) = 6 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    rw [show (3 : ℝ) * 12 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  unfold n73a_k3
  linear_combination (-2 * ((√3 : ℝ) : ℂ) * ((√12 : ℝ) : ℂ)) * he - 2 * hs

/-! ## The explicit vector -/

theorem n73a_sign_lin (n : ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Int.sign (a * n + b) = if 0 ≤ n then 1 else -1 := by
  split_ifs with h
  · exact Int.sign_eq_one_of_pos (by nlinarith)
  · exact Int.sign_eq_neg_one_of_neg (by nlinarith)

theorem n73a_e1_at (n : ℤ) :
    n26_p8_e1 ((6 * n + 1).natAbs : ℤ) = -Int.sign (6 * n + 1) := by
  rw [n73a_sign_lin n 6 1 (by norm_num) one_pos (by norm_num)]
  unfold n26_p8_e1
  split_ifs <;> omega

theorem n73a_e0_at (n : ℤ) :
    n26_p8_e0 ((6 * n + 2).natAbs : ℤ) = (if n % 2 = 0 then 1 else -1) * Int.sign (3 * n + 1) := by
  rw [n73a_sign_lin n 3 1 (by norm_num) one_pos (by norm_num)]
  unfold n26_p8_e0
  split_ifs <;> omega

theorem n73a_e2_at (n : ℤ) :
    n26_p8_e2 ((6 * n + 2).natAbs : ℤ) = Int.sign (3 * n + 1) := by
  rw [n73a_sign_lin n 3 1 (by norm_num) one_pos (by norm_num)]
  unfold n26_p8_e2
  split_ifs <;> omega

theorem n73a_neg_one_zpow (n : ℤ) : ((-1 : ℂ) ^ n) = if n % 2 = 0 then 1 else -1 := by
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, ite_eq_left_iff.2 (fun h' ↦ absurd (Int.even_iff.1 h) h')]
  · rw [h.neg_one_zpow]
    rw [Int.odd_iff] at h
    simp [show ¬ n % 2 = 0 by omega]

/-- Reindexing an `ℕ`-sum over one class `±(6n + r)` by `n ∈ ℤ`. -/
theorem n73a_reindex (r : ℤ) (hr : 0 < r ∧ r < 3) (e : ℤ → ℤ) (s : ℤ → ℂ) (X : ℕ → ℂ)
    (hsupp : ∀ m : ℕ, e m ≠ 0 → ∃ n : ℤ, (6 * n + r).natAbs = m)
    (hval : ∀ n : ℤ, (e ((6 * n + r).natAbs : ℤ) : ℂ) = s n) :
    ∑' m : ℕ, (e m : ℂ) * X m = ∑' n : ℤ, s n * X (6 * n + r).natAbs := by
  have hg : Function.Injective fun n : ℤ ↦ (6 * n + r).natAbs := fun a b h ↦ by
    simp only at h; omega
  rw [← hg.tsum_eq (f := fun m : ℕ ↦ (e m : ℂ) * X m)]
  · simp only [hval]
  · intro m hm
    have hm' : e m ≠ 0 := fun h0 ↦ hm (by simp [h0])
    obtain ⟨n, hn⟩ := hsupp m hm'
    exact ⟨n, hn⟩

theorem n73a_X_at (τ : ℂ) (x : ℤ) :
    cexp (-(π * I * ((x.natAbs : ℕ) : ℂ) ^ 2 * τ / ((12 : ℕ) : ℂ))) =
      cexp (-(π * I * (x : ℂ) ^ 2 * τ / 12)) := by
  have h : ((x.natAbs : ℕ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
    have := congrArg (fun y : ℤ ↦ (y : ℂ)) (Int.natAbs_sq x)
    simp only [Int.cast_pow] at this
    rw [← this]; norm_cast
  rw [h]; push_cast; ring_nf

/-- The vector of Theorem 36, `Q = e^{−2πiτ}`:
`( 2Σ_{n∈ℤ} sgn(6n + 1)·Q^{(6n+1)²/24}, −2Σ_{n∈ℤ} (−1)ⁿ sgn(3n + 1)·Q^{(3n+1)²/6},
2Σ_{n∈ℤ} sgn(3n + 1)·Q^{(3n+1)²/6} )ᵀ`. -/
def n73a_G3 (τ : ℂ) : Fin 3 → ℂ :=
  ![2 * ∑' n : ℤ, (Int.sign (6 * n + 1) : ℂ) * qOf (-((6 * n + 1 : ℂ) ^ 2 * τ / 24)),
    -2 * ∑' n : ℤ, (-1 : ℂ) ^ n * (Int.sign (3 * n + 1) : ℂ) *
      qOf (-((3 * n + 1 : ℂ) ^ 2 * τ / 6)),
    2 * ∑' n : ℤ, (Int.sign (3 * n + 1) : ℂ) * qOf (-((3 * n + 1 : ℂ) ^ 2 * τ / 6))]

theorem n73a_supp1 (m : ℕ) (h : n26_p8_e1 m ≠ 0) : ∃ n : ℤ, (6 * n + 1).natAbs = m := by
  rcases (show (m : ℤ) % 6 = 1 ∨ (m : ℤ) % 6 = 5 by
    unfold n26_p8_e1 at h; split_ifs at h <;> omega) with h1 | h1
  · exact ⟨((m : ℤ) - 1) / 6, by omega⟩
  · exact ⟨-(((m : ℤ) + 1) / 6), by omega⟩

theorem n73a_supp2 (e : ℤ → ℤ) (he : ∀ m : ℤ, e m ≠ 0 → m % 6 = 2 ∨ m % 6 = 4) (m : ℕ)
    (h : e m ≠ 0) : ∃ n : ℤ, (6 * n + 2).natAbs = m := by
  rcases he m h with h1 | h1
  · exact ⟨((m : ℤ) - 2) / 6, by omega⟩
  · exact ⟨-(((m : ℤ) + 2) / 6), by omega⟩

theorem n73a_X6 (τ : ℂ) (n : ℤ) :
    cexp (-(π * I * (((6 * n + 2 : ℤ) : ℂ)) ^ 2 * τ / 12)) =
      qOf (-((3 * n + 1 : ℂ) ^ 2 * τ / 6)) := by
  rw [qOf]; congr 1; push_cast; ring

theorem n73a_X1 (τ : ℂ) (n : ℤ) :
    cexp (-(π * I * (((6 * n + 1 : ℤ) : ℂ)) ^ 2 * τ / 12)) =
      qOf (-((6 * n + 1 : ℂ) ^ 2 * τ / 24)) := by
  rw [qOf]; congr 1; push_cast; ring

/-- `k₃·e^{πi/4}√12·Θ₃ = −12·Θ₃` is the explicit vector of Theorem 36. -/
theorem n73a_G3_eq (τ : ℂ) : (-12 : ℂ) • n73a_Theta3 τ = n73a_G3 τ := by
  set X : ℕ → ℂ := fun m ↦ cexp (-(π * I * (m : ℂ) ^ 2 * τ / ((12 : ℕ) : ℂ))) with hX
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, n73a_Theta3, n73a_c3,
      Matrix.cons_val_zero, n73a_G3]
    rw [← tsum_mul_left]
    have := n73a_reindex 1 (by norm_num) n26_p8_e1 (fun n ↦ -(Int.sign (6 * n + 1) : ℂ))
      (fun m ↦ -2 * X m) n73a_supp1 (fun n ↦ by rw [n73a_e1_at]; push_cast; rfl)
    rw [show (fun m : ℕ ↦ (-12 : ℂ) * (n26_p8_c1 m * cexp (-(π * I * (m : ℂ) ^ 2 * τ /
        ((12 : ℕ) : ℂ))))) = fun m : ℕ ↦ (n26_p8_e1 m : ℂ) * (-2 * X m) from
      funext fun m ↦ by simp only [n26_p8_c1, hX]; ring, this, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hX, n73a_X_at, ← n73a_X1]
    push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, n73a_Theta3, n73a_c3,
      Matrix.cons_val_one, Matrix.cons_val_zero, n73a_G3]
    rw [← tsum_mul_left]
    have := n73a_reindex 2 (by norm_num) n26_p8_e0
      (fun n ↦ (if n % 2 = 0 then 1 else -1) * (Int.sign (3 * n + 1) : ℂ))
      (fun m ↦ -2 * X m)
      (n73a_supp2 _ (fun m h ↦ by unfold n26_p8_e0 at h; split_ifs at h <;> omega))
      (fun n ↦ by rw [n73a_e0_at]; push_cast; split_ifs <;> simp)
    rw [show (fun m : ℕ ↦ (-12 : ℂ) * (n26_p8_c0 m * cexp (-(π * I * (m : ℂ) ^ 2 * τ /
        ((12 : ℕ) : ℂ))))) = fun m : ℕ ↦ (n26_p8_e0 m : ℂ) * (-2 * X m) from
      funext fun m ↦ by simp only [n26_p8_c0, hX]; ring, this, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hX, n73a_X_at, ← n73a_X6, n73a_neg_one_zpow]
    push_cast; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, n73a_Theta3, n73a_c3,
      Matrix.cons_val, n73a_G3]
    rw [← tsum_mul_left]
    have := n73a_reindex 2 (by norm_num) n26_p8_e2 (fun n ↦ (Int.sign (3 * n + 1) : ℂ))
      (fun m ↦ 2 * X m)
      (n73a_supp2 _ (fun m h ↦ by unfold n26_p8_e2 at h; split_ifs at h <;> omega))
      (fun n ↦ by rw [n73a_e2_at])
    rw [show (fun m : ℕ ↦ (-12 : ℂ) * (-n26_p8_c2 m * cexp (-(π * I * (m : ℂ) ^ 2 * τ /
        ((12 : ℕ) : ℂ))))) = fun m : ℕ ↦ (n26_p8_e2 m : ℂ) * (2 * X m) from
      funext fun m ↦ by simp only [n26_p8_c2, hX]; ring, this, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hX, n73a_X_at, ← n73a_X6]
    ring

/-! ## Theorem 36 -/

/-- Ramanujan's third-order `f(q) = Σ q^{n²}/(−q;q)ₙ²`. -/
def n73a_f3 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / ((-q; q)_n) ^ 2

/-- Ramanujan's third-order `ω(q) = Σ q^{2n(n+1)}/(q;q²)²ₙ₊₁`. -/
def n73a_omega3 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (2 * n * (n + 1)) / ((q; q ^ 2)_(n + 1)) ^ 2

/-- `F₃(τ) = (q^{−1/24}f(q), 2q^{1/3}ω(q^{1/2}), 2q^{1/3}ω(−q^{1/2}))ᵀ`, `q = e^{2πiτ}`. -/
def n73a_F3 (τ : ℂ) : Fin 3 → ℂ :=
  ![qOf (-τ / 24) * n73a_f3 (qOf τ), 2 * qOf (τ / 3) * n73a_omega3 (qOf (τ / 2)),
    2 * qOf (τ / 3) * n73a_omega3 (-qOf (τ / 2))]

theorem n73a_N_h3 (k u ω : ℂ) (hω : 0 ≤ ω.im) (hω0 : ω.im ≠ 0) :
    eichlerN n26_p8_h3 k u ω = eichlerN n73a_h3F k u ω := by
  unfold eichlerN
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have : 0 < (ω * t).im := by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_pos (lt_of_le_of_ne hω (Ne.symm hω0)) ht
  simp only [n73a_h3F_eq this]

/-- `N₃` continued to the cut plane: the same for `h₃` and for `n73a_h3F`. -/
theorem n73a_P_h3 (k u : ℂ) : eichlerP n26_p8_h3 k u = eichlerP n73a_h3F k u := by
  unfold eichlerP
  split_ifs with h
  · exact n73a_N_h3 k u (-u) (by simp; linarith) (by simp; linarith)
  · exact n73a_N_h3 k u I (by simp) (by simp)

/-- `k₃·∫_{−τ}^{−τ+i∞} h₃(z)(z + τ)^{−1/2} dz` is the explicit vector, `Im τ < 0`. -/
theorem n73a_G3_int {τ : ℂ} (hτ : τ.im < 0) : eichlerQ n73a_h3F n73a_k3 (-τ) τ = n73a_G3 τ := by
  have e : eichlerQ n73a_h3F n73a_k3 (-τ) τ = n73a_k3 • eichlerQ n73a_h3F 1 (-τ) τ := by
    unfold eichlerQ; rw [one_smul]
  rw [e, n73a_G_h3 hτ, smul_smul, n73a_k3_mul, n73a_G3_eq]

theorem n73a_rho3_sq : n26_p8_rho3 * n26_p8_rho3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, n26_p8_rho3]

/-- **Theorem 36** of v54. For `Im τ < 0` the law `G(τ) = c(τ)·ρ₃·G(−1/τ) + N₃(τ)`, with
`N₃(τ) = k₃·∫₀^{i∞} h₃(z)(z + τ)^{−1/2} dz` continued to the cut plane, has exactly one
solution,
`G(τ) = ( 2Σ_{n∈ℤ} sgn(6n + 1)Q^{(6n+1)²/24}, −2Σ_{n∈ℤ} (−1)ⁿ sgn(3n + 1)Q^{(3n+1)²/6},
2Σ_{n∈ℤ} sgn(3n + 1)Q^{(3n+1)²/6} )ᵀ`, `Q = e^{−2πiτ}`. Above the axis, given (W3),
`F₃ − k₃·∫_{−τ̄}^{i∞} h₃(z)(z + τ)^{−1/2} dz` satisfies the homogeneous law.

Scope: `N₃` continued is `eichlerP n26_p8_h3 n73a_k3` (the ray through `−τ` below the axis, the
imaginary axis above it); the law (W3) of `F₃` is the hypothesis of the last clause. Not
formalised: the reading of the first component as `2Q^{1/24}ψ(Q)` with Rogers' `ψ`, and the
readings `f° = 2ψ(Q)`, `ω° = −Q·W(Q)` in the functions.
[formalises: v54 Theorem 36 (vector form)] -/
theorem n73a_thm36 :
    (∀ τ : ℂ, τ.im < 0 → n73a_G3 τ =
      eichlerC τ • (n26_p8_rho3 *ᵥ n73a_G3 (-1 / τ)) + eichlerP n26_p8_h3 n73a_k3 τ) ∧
    (∀ G : ℂ → Fin 3 → ℂ, (∀ τ : ℂ, τ.im < 0 →
      G τ = eichlerC τ • (n26_p8_rho3 *ᵥ G (-1 / τ)) + eichlerP n26_p8_h3 n73a_k3 τ) →
      ∀ τ : ℂ, τ.im < 0 → G τ = n73a_G3 τ) ∧
    ((∀ τ : ℂ, 0 < τ.im → n73a_F3 τ =
      eichlerC τ • (n26_p8_rho3 *ᵥ n73a_F3 (-1 / τ)) + eichlerN n26_p8_h3 n73a_k3 τ I) →
      ∀ τ : ℂ, 0 < τ.im →
        n73a_F3 τ - eichlerQ n73a_h3F n73a_k3 (-conj τ) τ =
          eichlerC τ • (n26_p8_rho3 *ᵥ (n73a_F3 (-1 / τ) -
            eichlerQ n73a_h3F n73a_k3 (-conj (-1 / τ)) (-1 / τ)))) := by
  have P := n60_propP7 n73a_h3F_hyp n73a_k3
  refine ⟨fun τ hτ ↦ ?_, fun G hG τ hτ ↦ ?_, fun hW τ hτ ↦ ?_⟩
  · have h := P.1.1 τ hτ
    rw [n73a_G3_int hτ, n73a_G3_int (im_neg_one_div_neg hτ)] at h
    rwa [n73a_P_h3, eichlerP_of_im_neg _ hτ]
  · rw [← n73a_G3_int hτ]
    refine P.1.2 n73a_rho3_sq G (fun v hv ↦ ?_) τ hτ
    rw [hG v hv, n73a_P_h3, eichlerP_of_im_neg _ hv]
  · refine P.2.1.2.1 n73a_F3 τ hτ ?_
    rw [hW τ hτ, n73a_N_h3 _ _ _ (by simp) (by simp)]

/-! ## The readings `f° = 2ψ(Q)`, `ω° = −P·W(P)` -/

/-- Rogers' false theta function `ψ(q) = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})` (v54, second
form; the first form `Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)ₙ` is Rogers' identity). -/
def n73a_psiR (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))

/-- `W(P) = Σ_{n∈ℤ} (−1)ⁿ sgn(3n + 1)·P^{n(3n+2)}` (v54). -/
def n73a_W (P : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * (Int.sign (3 * n + 1) : ℂ) * P ^ (n * (3 * n + 2)).natAbs

theorem n73a_summ_e (e : ℤ → ℤ) (hper : Function.Periodic e 12) (h0 : e 0 = 0) {τ : ℂ}
    (hτ : τ.im < 0) :
    Summable fun m : ℕ ↦ (e m : ℂ) * cexp (-(π * I * (m : ℂ) ^ 2 * τ / ((12 : ℕ) : ℂ))) := by
  have hp : Function.Periodic (fun n : ℤ ↦ (e n : ℂ)) ((12 : ℕ) : ℤ) := fun n ↦ by
    simp only; rw [show ((12 : ℕ) : ℤ) = 12 from rfl, hper n]
  have hc := summable_oddChar_nat (M := 12) (by norm_num) hp (z := -τ) (by simpa using hτ)
  refine Summable.of_norm_bounded hc.norm fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h0]
  · rw [norm_mul, norm_mul, norm_mul, show -τ = -1 * τ by ring]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by simpa using (Nat.one_le_cast.2 hm : (1 : ℝ) ≤ m)
    have e1 : cexp (π * I * (m : ℂ) ^ 2 * (-1 * τ) / ((12 : ℕ) : ℂ)) =
        cexp (-(π * I * (m : ℂ) ^ 2 * τ / ((12 : ℕ) : ℂ))) := by congr 1; ring
    rw [e1]
    have := mul_nonneg (norm_nonneg ((e m : ℂ))) (norm_nonneg (cexp (-(π * I * (m : ℂ) ^ 2 * τ /
      ((12 : ℕ) : ℂ)))))
    nlinarith

theorem n73a_two_dvd (n : ℕ) : 2 ∣ n * (3 * n + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  exact ⟨k + n * n, by rw [show n * (3 * n + 1) = n * (n + 1) + 2 * (n * n) by ring, hk]; ring⟩

theorem n73a_cast_half (n : ℕ) : ((n * (3 * n + 1) / 2 : ℕ) : ℂ) = n * (3 * n + 1) / 2 := by
  rw [Nat.cast_div (n73a_two_dvd n) (by norm_num)]; push_cast; ring

/-- The first component is `2Q^{1/24}ψ(Q)`, `Q = e^{−2πiτ}`. -/
theorem n73a_G3_zero {τ : ℂ} (hτ : τ.im < 0) :
    n73a_G3 τ 0 = qOf (-τ / 24) * (2 * n73a_psiR (qOf (-τ))) := by
  set f : ℤ → ℂ := fun n ↦ (Int.sign (6 * n + 1) : ℂ) * qOf (-((6 * n + 1 : ℂ) ^ 2 * τ / 24))
    with hf
  have hg : Function.Injective fun n : ℤ ↦ (6 * n + 1).natAbs := fun a b h ↦ by
    simp only at h; omega
  have hs := ((n73a_summ_e n26_p8_e1 n26_p8_e1_periodic (by decide) hτ).comp_injective hg).neg
  have hfs : Summable f := by
    refine hs.congr fun n ↦ ?_
    simp only [Function.comp_apply, hf, n73a_e1_at, n73a_X_at, n73a_X1]
    push_cast; ring_nf
  set a : ℕ → ℂ := fun n ↦ qOf (-τ) ^ (n * (3 * n + 1) / 2) with ha
  have h1 : ∀ n : ℕ, f n = qOf (-τ / 24) * a n := fun n ↦ by
    simp only [hf, ha, qOf_pow, ← qOf_add, n73a_cast_half]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast; rw [one_mul]; congr 1; ring
  have h2 : ∀ n : ℕ, f (-(n + 1)) = -(qOf (-τ / 24) * (a n * qOf (-τ) ^ (2 * n + 1))) :=
    fun n ↦ by
    simp only [hf, ha, qOf_pow, ← qOf_add]
    rw [Int.sign_eq_neg_one_of_neg (by omega), n73a_cast_half, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_inj]
    congr 1; push_cast; ring
  have s1 : Summable fun n : ℕ ↦ f n := hfs.comp_injective Nat.cast_injective
  have s2 : Summable fun n : ℕ ↦ f (-(n + 1)) := by
    exact hfs.comp_injective (show Function.Injective (fun n : ℕ ↦ (-(n + 1) : ℤ)) from
      fun a b h ↦ by simp only at h; omega)
  have sa : Summable a := by
    have := s1.mul_left (qOf (-τ / 24))⁻¹
    refine this.congr fun n ↦ ?_
    rw [h1, ← mul_assoc, inv_mul_cancel₀ (qOf_ne_zero _), one_mul]
  have sb : Summable fun n : ℕ ↦ a n * qOf (-τ) ^ (2 * n + 1) := by
    have := s2.mul_left (-(qOf (-τ / 24))⁻¹)
    refine this.congr fun n ↦ ?_
    rw [h2, neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ (qOf_ne_zero _), one_mul]
  simp only [n73a_G3, Matrix.cons_val_zero]
  rw [show (∑' n : ℤ, (Int.sign (6 * n + 1) : ℂ) * qOf (-((6 * n + 1 : ℂ) ^ 2 * τ / 24))) =
    ∑' n : ℤ, f n from rfl, tsum_of_nat_of_neg_add_one s1 s2]
  simp only [h1, h2, tsum_mul_left, tsum_neg, n73a_psiR]
  rw [show (fun n : ℕ ↦ qOf (-τ) ^ (n * (3 * n + 1) / 2) * (1 - qOf (-τ) ^ (2 * n + 1))) =
    fun n ↦ a n - a n * qOf (-τ) ^ (2 * n + 1) from funext fun n ↦ by simp only [ha]; ring,
    sa.tsum_sub sb]
  ring

theorem n73a_nat_abs_W (n : ℤ) :
    (((n * (3 * n + 2)).natAbs : ℕ) : ℂ) = (n : ℂ) * (3 * n + 2) := by
  have h0 : 0 ≤ n * (3 * n + 2) := by
    rcases le_or_gt 0 n with h | h
    · positivity
    · nlinarith
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]
  push_cast; ring

theorem n73a_parity (n : ℤ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n * (3 * n + 2)).natAbs = 1 := by
  rcases Int.even_or_odd n with h | h
  · have he : Even (n * (3 * n + 2)).natAbs := Int.natAbs_even.2 (h.mul_right _)
    rw [h.neg_one_zpow, he.neg_one_pow, one_mul]
  · have ho : Odd (n * (3 * n + 2)).natAbs := by
      refine Int.natAbs_odd.2 (h.mul ?_)
      obtain ⟨k, hk⟩ := h
      exact ⟨3 * k + 2, by rw [hk]; ring⟩
    rw [h.neg_one_zpow, ho.neg_one_pow]; norm_num

/-- The second and third components are `2q^{1/3}·(−P·W(P))` and `2q^{1/3}·(P·W(−P))`,
`P = Q^{1/2} = e^{−πiτ}`, `q^{1/3} = e^{2πiτ/3}`. -/
theorem n73a_G3_one_two (τ : ℂ) :
    n73a_G3 τ 1 = 2 * qOf (τ / 3) * (-(qOf (-τ / 2) * n73a_W (qOf (-τ / 2)))) ∧
      n73a_G3 τ 2 = 2 * qOf (τ / 3) * (qOf (-τ / 2) * n73a_W (-qOf (-τ / 2))) := by
  have key : ∀ n : ℤ, qOf (-((3 * n + 1 : ℂ) ^ 2 * τ / 6)) =
      qOf (τ / 3) * (qOf (-τ / 2) * qOf (-τ / 2) ^ (n * (3 * n + 2)).natAbs) := fun n ↦ by
    rw [qOf_pow, n73a_nat_abs_W, ← qOf_add, ← qOf_add]; congr 1; ring
  constructor
  · simp only [n73a_G3, Matrix.cons_val_one, Matrix.cons_val_zero, n73a_W]
    simp only [← tsum_mul_left, ← tsum_neg, mul_neg]
    refine tsum_congr fun n ↦ ?_
    rw [key]; ring
  · simp only [n73a_G3, Matrix.cons_val, n73a_W]
    simp only [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [key, neg_pow]
    linear_combination (-2 * qOf (τ / 3) * qOf (-τ / 2) * (Int.sign (3 * n + 1) : ℂ) *
      qOf (-τ / 2) ^ (n * (3 * n + 2)).natAbs) * n73a_parity n

/-- The vector of Theorem 36 in the frame of `F₃`: below the axis
`G(τ) = (q^{−1/24}·2ψ(Q), 2q^{1/3}·(−P·W(P)), 2q^{1/3}·(−(−P)·W(−P)))ᵀ`, `Q = e^{−2πiτ}`,
`P = Q^{1/2}`; that is `f° = 2ψ(Q)` and `ω° = −P·W(P)` in the nome `P` of `ω`. -/
theorem n73a_G3_read {τ : ℂ} (hτ : τ.im < 0) :
    n73a_G3 τ = ![qOf (-τ / 24) * (2 * n73a_psiR (qOf (-τ))),
      2 * qOf (τ / 3) * (-(qOf (-τ / 2) * n73a_W (qOf (-τ / 2)))),
      2 * qOf (τ / 3) * (-(-qOf (-τ / 2) * n73a_W (-qOf (-τ / 2))))] := by
  obtain ⟨h1, h2⟩ := n73a_G3_one_two τ
  ext i
  fin_cases i
  · exact n73a_G3_zero hτ
  · exact h1
  · simp only [Fin.reduceFinMk, Matrix.cons_val, h2, neg_mul, neg_neg]

/-- **Theorem 36** of v54. For `Im τ < 0` the law `G(τ) = c(τ)·ρ₃·G(−1/τ) + N₃(τ)`, with `N₃`
continued to the cut plane, has exactly one solution,
`G(τ) = (2Q^{1/24}ψ(Q), −2Σ_{n∈ℤ}(−1)ⁿ sgn(3n + 1)Q^{(3n+1)²/6},
2Σ_{n∈ℤ} sgn(3n + 1)Q^{(3n+1)²/6})ᵀ`;
in the functions, `f° = 2ψ(Q)` and `ω° = −Q·W(Q)` in the nome of `ω` (the third component is
the same statement at `−q^{1/2}`). Above the axis, given (W3),
`F₃ − k₃·∫_{−τ̄}^{i∞} h₃(z)(z + τ)^{−1/2} dz` satisfies the homogeneous law (Proposition P7).

Scope: as in `n73a_thm36`; (W3) is the hypothesis of the last clause, as in the text ("given
(W3)"). Rogers' `ψ` is taken in its second form `Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})`
(`n73a_psiR`), the text's equality with `Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)ₙ` (Rogers' identity) is not
used; `W` is `n73a_W`.
[formalises: v54 Theorem 36] -/
theorem n73a_thm36_whole :
    (∀ τ : ℂ, τ.im < 0 → n73a_G3 τ =
      eichlerC τ • (n26_p8_rho3 *ᵥ n73a_G3 (-1 / τ)) + eichlerP n26_p8_h3 n73a_k3 τ) ∧
    (∀ G : ℂ → Fin 3 → ℂ, (∀ τ : ℂ, τ.im < 0 →
      G τ = eichlerC τ • (n26_p8_rho3 *ᵥ G (-1 / τ)) + eichlerP n26_p8_h3 n73a_k3 τ) →
      ∀ τ : ℂ, τ.im < 0 → G τ = n73a_G3 τ) ∧
    (∀ τ : ℂ, τ.im < 0 → n73a_G3 τ = ![qOf (-τ / 24) * (2 * n73a_psiR (qOf (-τ))),
      2 * qOf (τ / 3) * (-(qOf (-τ / 2) * n73a_W (qOf (-τ / 2)))),
      2 * qOf (τ / 3) * (-(-qOf (-τ / 2) * n73a_W (-qOf (-τ / 2))))]) ∧
    ((∀ τ : ℂ, 0 < τ.im → n73a_F3 τ =
      eichlerC τ • (n26_p8_rho3 *ᵥ n73a_F3 (-1 / τ)) + eichlerN n26_p8_h3 n73a_k3 τ I) →
      ∀ τ : ℂ, 0 < τ.im →
        n73a_F3 τ - eichlerQ n73a_h3F n73a_k3 (-conj τ) τ =
          eichlerC τ • (n26_p8_rho3 *ᵥ (n73a_F3 (-1 / τ) -
            eichlerQ n73a_h3F n73a_k3 (-conj (-1 / τ)) (-1 / τ)))) :=
  ⟨n73a_thm36.1, n73a_thm36.2.1, fun _ hτ ↦ n73a_G3_read hτ, n73a_thm36.2.2⟩

end MockTheta.N73

end
