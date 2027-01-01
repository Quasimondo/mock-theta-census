module

public import MockTheta.N77YRK3
import Mathlib.Tactic

/-!
# Exponential majorants for the chain sums of `H_N(k, ℓ; b; q)`

The chain sums `N6.n6_t278_cs fac' b ℓ N g' r i p c` with nonnegative real factors that are
bounded by exponentials of linear forms in `x = p/m`, `x' = p'/m`, `c/m`:

  `fac' p p' c ≤ C₀·exp(ν·t_i + a_i(x' − x) + γ_i·c/m − w_i·x')` (step `1 ≤ i ≤ R`, `p ≤ p' ≤ N`),
  `g' p c ≤ C₀·exp(ν·t_g + a_g(N/m − x) + γ_g·c/m)`,

with `γ_i, γ_g, a_g ≥ 0` and `N/m ≤ ν + 1`. Then (`n77_qr_cs_le`)

  `cs r i p c ≤ (C₀(N + 1))^r·C₀·exp(ν·E_ν(r, i) + E₁(r, i) − A(r, i)·x + M(r, i)·c/m)`
  (`1 ≤ i`, `i + r ≤ R + 1`, `p ≤ N`),

where `M`, `A`, `E_ν`, `E₁` are given by a backward recursion (`n77_qr_Mf`, `n77_qr_Af`,
`n77_qr_Ev`, `n77_qr_E1`): at each step `c' ≤ c + 2p' + 1`, and the coefficient `s` of `x'`
(`n77_qr_sv`) is replaced by `max(s, 0)·(ν + 1)`.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace MockTheta.N77

/-- The coefficients of the exponential bounds: per step `i` the `ν`-coefficient `t i`, the
coefficient `a i` of `x' − x`, `γ i` of `c/m` and `w i` of `−x'`; for the last factor `tg`,
`ag` (of `N/m − x`) and `γg`. -/
structure n77_qr_Coef where
  t : ℕ → ℝ
  a : ℕ → ℝ
  γ : ℕ → ℝ
  w : ℕ → ℝ
  tg : ℝ
  ag : ℝ
  γg : ℝ

namespace n77_qr_Coef

variable (κ : n77_qr_Coef)

/-- The coefficient of `c/m` after `r` further steps from position `i`. -/
def Mf : ℕ → ℕ → ℝ
  | 0, _ => κ.γg
  | r + 1, i => κ.γ i + Mf r (i + 1)

/-- The coefficient of `−x`. -/
def Af : ℕ → ℕ → ℝ
  | 0, _ => κ.ag
  | _ + 1, i => κ.a i

/-- The coefficient of `x'` in the step from position `i` with `r` steps after it. -/
def sv (r i : ℕ) : ℝ := κ.a i - κ.Af r (i + 1) - κ.w i + 2 * κ.Mf r (i + 1)

/-- The coefficient of `ν` in the exponent. -/
def Ev : ℕ → ℕ → ℝ
  | 0, _ => κ.tg + κ.ag
  | r + 1, i => κ.t i + max (κ.sv r i) 0 + Ev r (i + 1)

/-- The constant in the exponent. -/
def E1 : ℕ → ℕ → ℝ
  | 0, _ => κ.ag
  | r + 1, i => max (κ.sv r i) 0 + κ.Mf r (i + 1) + E1 r (i + 1)

lemma Mf_nonneg {R : ℕ} (hγ : ∀ i, 1 ≤ i → i ≤ R → 0 ≤ κ.γ i) (hγg : 0 ≤ κ.γg) :
    ∀ r i, 1 ≤ i → i + r ≤ R + 1 → 0 ≤ κ.Mf r i
  | 0, _, _, _ => hγg
  | r + 1, i, hi, hiR => add_nonneg (hγ i hi (by omega))
      (Mf_nonneg hγ hγg r (i + 1) (by omega) (by omega))

end n77_qr_Coef

/-- **The exponential majorant of a chain sum.** -/
theorem n77_qr_cs_le (b ℓ N m R : ℕ) (hm : 0 < m) (fac' : ℕ → ℕ → ℕ → ℝ) (g' : ℕ → ℕ → ℝ)
    (κ : n77_qr_Coef) (ν C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hX : (N : ℝ) / m ≤ ν + 1)
    (hγ : ∀ i, 1 ≤ i → i ≤ R → 0 ≤ κ.γ i) (hγg : 0 ≤ κ.γg) (hag : 0 ≤ κ.ag)
    (hf : ∀ i p p' c, 1 ≤ i → i ≤ R → p ≤ p' → p' ≤ N → 0 ≤ fac' p p' c ∧
      fac' p p' c ≤ C₀ * exp (ν * κ.t i + κ.a i * ((p' : ℝ) / m - p / m) +
        κ.γ i * ((c : ℝ) / m) - κ.w i * ((p' : ℝ) / m)))
    (hg : ∀ p c, p ≤ N → 0 ≤ g' p c ∧
      g' p c ≤ C₀ * exp (ν * κ.tg + κ.ag * ((N : ℝ) / m - p / m) + κ.γg * ((c : ℝ) / m))) :
    ∀ r i p c, 1 ≤ i → i + r ≤ R + 1 → p ≤ N → 0 ≤ N6.n6_t278_cs fac' b ℓ N g' r i p c ∧
      N6.n6_t278_cs fac' b ℓ N g' r i p c ≤ (C₀ * (N + 1)) ^ r * C₀ *
        exp (ν * κ.Ev r i + κ.E1 r i - κ.Af r i * ((p : ℝ) / m) + κ.Mf r i * ((c : ℝ) / m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM := κ.Mf_nonneg hγ hγg
  intro r
  induction r with
  | zero =>
    intro i p c _ _ hp
    refine ⟨(hg p c hp).1, (hg p c hp).2.trans ?_⟩
    simp only [pow_zero, one_mul, n77_qr_Coef.Ev, n77_qr_Coef.E1, n77_qr_Coef.Af,
      n77_qr_Coef.Mf]
    gcongr
    have : κ.ag * ((N : ℝ) / m) ≤ κ.ag * (ν + 1) := mul_le_mul_of_nonneg_left hX hag
    nlinarith
  | succ r ih =>
    intro i p c hi hiR hp
    simp only [N6.n6_t278_cs]
    set B : ℝ := (C₀ * (N + 1)) ^ r * C₀ * C₀ * exp (ν * κ.Ev (r + 1) i + κ.E1 (r + 1) i -
      κ.Af (r + 1) i * ((p : ℝ) / m) + κ.Mf (r + 1) i * ((c : ℝ) / m)) with hB
    have hB0 : 0 ≤ B := by positivity
    have hterm : ∀ p' ∈ Icc p N, 0 ≤ (if b ≤ c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) then
        fac' p p' c * N6.n6_t278_cs fac' b ℓ N g' r (i + 1) p'
          (c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) - b) else 0) ∧
        (if b ≤ c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) then
        fac' p p' c * N6.n6_t278_cs fac' b ℓ N g' r (i + 1) p'
          (c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) - b) else 0) ≤ B := by
      intro p' hp'
      obtain ⟨hpp', hp'N⟩ := mem_Icc.1 hp'
      split_ifs with hb
      swap
      · exact ⟨le_rfl, hB0⟩
      set c' := c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) - b with hc'
      have hc'le : (c' : ℝ) ≤ c + 2 * p' + 1 := by
        have : c' ≤ c + 2 * p' + 1 := by
          have := n77_yy_chi_le ℓ (i + 1); omega
        exact_mod_cast this
      obtain ⟨hf0, hf1⟩ := hf i p p' c hi (by omega) hpp' hp'N
      obtain ⟨hc0, hc1⟩ := ih (i + 1) p' c' (by omega) (by omega) hp'N
      refine ⟨mul_nonneg hf0 hc0, ?_⟩
      refine (mul_le_mul hf1 hc1 hc0 (by positivity)).trans ?_
      -- the exponents
      set x' : ℝ := (p' : ℝ) / m
      set x : ℝ := (p : ℝ) / m
      have hx' : 0 ≤ x' := by positivity
      have hx'N : x' ≤ ν + 1 := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hp'N)
        hm'.le) hX
      have hc'm : (c' : ℝ) / m ≤ (c : ℝ) / m + 2 * x' + 1 := by
        have h1 : (c' : ℝ) / m ≤ ((c : ℝ) + 2 * p' + 1) / m :=
          div_le_div_of_nonneg_right hc'le hm'.le
        have h2 : ((c : ℝ) + 2 * p' + 1) / m = (c : ℝ) / m + 2 * x' + 1 / m := by
          simp only [x']; ring
        have h3 : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm']; exact_mod_cast hm
        linarith
      have hsv : κ.sv r i * x' ≤ max (κ.sv r i) 0 * (ν + 1) := by
        calc κ.sv r i * x' ≤ max (κ.sv r i) 0 * x' :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hx'
          _ ≤ max (κ.sv r i) 0 * (ν + 1) :=
              mul_le_mul_of_nonneg_left hx'N (le_max_right _ _)
      have hMc := mul_le_mul_of_nonneg_left hc'm (hM r (i + 1) (by omega) (by omega))
      have hexp : (ν * κ.t i + κ.a i * (x' - x) + κ.γ i * ((c : ℝ) / m) - κ.w i * x') +
          (ν * κ.Ev r (i + 1) + κ.E1 r (i + 1) - κ.Af r (i + 1) * x' +
            κ.Mf r (i + 1) * ((c' : ℝ) / m)) ≤
          ν * κ.Ev (r + 1) i + κ.E1 (r + 1) i - κ.Af (r + 1) i * x +
            κ.Mf (r + 1) i * ((c : ℝ) / m) := by
        have e1 : κ.Ev (r + 1) i = κ.t i + max (κ.sv r i) 0 + κ.Ev r (i + 1) := rfl
        have e2 : κ.E1 (r + 1) i = max (κ.sv r i) 0 + κ.Mf r (i + 1) + κ.E1 r (i + 1) := rfl
        have e3 : κ.Af (r + 1) i = κ.a i := rfl
        have e4 : κ.Mf (r + 1) i = κ.γ i + κ.Mf r (i + 1) := rfl
        have e5 : κ.sv r i = κ.a i - κ.Af r (i + 1) - κ.w i + 2 * κ.Mf r (i + 1) := rfl
        rw [e1, e2, e3, e4]
        rw [e5] at hsv ⊢
        linear_combination hsv + hMc
      calc C₀ * exp (ν * κ.t i + κ.a i * (x' - x) + κ.γ i * ((c : ℝ) / m) - κ.w i * x') *
            ((C₀ * (N + 1)) ^ r * C₀ * exp (ν * κ.Ev r (i + 1) + κ.E1 r (i + 1) -
              κ.Af r (i + 1) * x' + κ.Mf r (i + 1) * ((c' : ℝ) / m)))
          = (C₀ * (N + 1)) ^ r * C₀ * C₀ *
            exp ((ν * κ.t i + κ.a i * (x' - x) + κ.γ i * ((c : ℝ) / m) - κ.w i * x') +
              (ν * κ.Ev r (i + 1) + κ.E1 r (i + 1) - κ.Af r (i + 1) * x' +
                κ.Mf r (i + 1) * ((c' : ℝ) / m))) := by
            simp only [exp_add, exp_sub]; ring
        _ ≤ B := by rw [hB]; gcongr
    refine ⟨sum_nonneg fun p' hp' ↦ (hterm p' hp').1, ?_⟩
    refine (sum_le_sum fun p' hp' ↦ (hterm p' hp').2).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((N + 1 - p : ℕ) : ℝ) ≤ N + 1 := by
      have : N + 1 - p ≤ N + 1 := Nat.sub_le _ _
      exact_mod_cast this
    calc ((N + 1 - p : ℕ) : ℝ) * B ≤ (N + 1) * B := mul_le_mul_of_nonneg_right hcard hB0
      _ = _ := by rw [hB, pow_succ]; ring

end MockTheta.N77
