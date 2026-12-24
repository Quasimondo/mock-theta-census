module

public import MockTheta.N75MP172f
import Mathlib.Tactic

/-!
# v178 Theorem 181: the functions `g_r(k)` and the block identities

`α, δ` odd, `σ = ±1`, `ζ` primitive of even order `N = 2M`, `q = ζe^{−t}`.
`Φ(z) = (αz² + δz)/2 + bgz` (`n75_m_Phi`), `E(h) = Φ(h)` for integers `h` (`n75_m_E`), and
`g_r(k) = σ^r ζ^{E(r)} e^{−tΦ(Nk+r)} D_r(k)` (`n75_m_G`), an entire function of `k`.
The phase identity `ζ^{E(Nk+r)} = ζ^{E(r)}(−1)^k` and Lemma P172 (b) give: `(−1)^k g_r(k)` is the
term of `I_g` at `h = Nk + r ≥ 0` (`n75_m_G_nonneg`) and `c_j(g)` at `h = −j < 0`
(`n75_m_G_neg`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

/-- `Φ(z) = (αz² + δz)/2 + bgz`. -/
def n75_m_Phi (α δ b : ℤ) (g : ℕ) (z : ℂ) : ℂ := (α * z ^ 2 + δ * z) / 2 + b * g * z

/-- `E(h) = (αh² + δh)/2 + bgh` for an integer `h`. -/
def n75_m_E (α δ b : ℤ) (g : ℕ) (h : ℤ) : ℤ := (α * h ^ 2 + δ * h) / 2 + b * g * h

/-- `g_r(k) = σ^r ζ^{E(r)} e^{−tΦ(Nk+r)} D_r(k)`. -/
def n75_m_G (M : ℕ) (ζ : ℂ) (α δ b : ℤ) (σ : ℂ) (t : ℝ) (g r : ℕ) (k : ℂ) : ℂ :=
  σ ^ r * ζ ^ (n75_m_E α δ b g r) * cexp (-(t * n75_m_Phi α δ b g (2 * M * k + r))) *
    n75_m_D M ζ t r k

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_two_dvd (hα : Odd α) (hδ : Odd δ) (h : ℤ) : (2 : ℤ) ∣ α * h ^ 2 + δ * h := by
  obtain ⟨a, rfl⟩ := hα
  obtain ⟨d, rfl⟩ := hδ
  rcases Int.even_or_odd h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨(2 * a + 1) * 2 * e ^ 2 + (2 * d + 1) * e, by ring⟩
  · exact ⟨(2 * a + 1) * (2 * e ^ 2 + 2 * e) + a + (2 * d + 1) * e + d + 1, by ring⟩

lemma n75_m_E_two (hα : Odd α) (hδ : Odd δ) (g : ℕ) (h : ℤ) :
    2 * n75_m_E α δ b g h = α * h ^ 2 + δ * h + 2 * (b * g * h) := by
  unfold n75_m_E
  rw [mul_add, Int.mul_ediv_cancel' (n75_m_two_dvd hα hδ h)]

lemma n75_m_Phi_int (hα : Odd α) (hδ : Odd δ) (g : ℕ) (h : ℤ) :
    n75_m_Phi α δ b g (h : ℂ) = (n75_m_E α δ b g h : ℂ) := by
  have e := n75_m_E_two (b := b) hα hδ g h
  have e' : (2 : ℂ) * (n75_m_E α δ b g h : ℂ) = α * (h : ℂ) ^ 2 + δ * h + 2 * (b * g * h) := by
    exact_mod_cast e
  unfold n75_m_Phi
  linear_combination -e' / 2

/-- `ζ^{E(Nk+r)} = ζ^{E(r)}·(−1)^k`. -/
lemma n75_m_zeta_E (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    (g : ℕ) (k r : ℤ) :
    ζ ^ (n75_m_E α δ b g (2 * M * k + r)) = ζ ^ (n75_m_E α δ b g r) * (-1) ^ k := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  set X : ℤ := α * 2 * M * k ^ 2 + 2 * α * k * r + δ * k with hX
  have hdiff : n75_m_E α δ b g (2 * M * k + r) = n75_m_E α δ b g r + M * X + 2 * M * (b * g * k)
      := by
    have h1 := n75_m_E_two (b := b) hα hδ g (2 * M * k + r)
    have h2 := n75_m_E_two (b := b) hα hδ g r
    have : 2 * n75_m_E α δ b g (2 * M * k + r) =
        2 * (n75_m_E α δ b g r + M * X + 2 * M * (b * g * k)) := by
      rw [hX]; linear_combination h1 - h2
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨d, rfl⟩ := hδ
  have hXk : X = 2 * (α * M * k ^ 2 + α * k * r + d * k) + k := by rw [hX]; ring
  rw [hdiff, zpow_add₀ hζ0, zpow_add₀ hζ0, zpow_mul, zpow_natCast, n75_m_zeta_M hζ hM,
    show (2 : ℤ) * M * (b * g * k) = ((2 * M : ℕ) : ℤ) * (b * g * k) by push_cast; ring,
    zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one, hXk, zpow_add₀ (by norm_num),
    zpow_mul]
  norm_num

lemma n75_m_q_zpow (t : ℝ) (n : ℤ) :
    (ζ * cexp (-(t : ℂ))) ^ n = ζ ^ n * cexp (-(t * n)) := by
  rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; ring

/-- `σ^{Nk + r} = σ^r` for `σ² = 1`. -/
lemma n75_m_sigma_pow {σ : ℂ} (hσ : σ ^ 2 = 1) (M k r : ℕ) : σ ^ (2 * M * k + r) = σ ^ r := by
  rw [pow_add, show 2 * M * k = 2 * (M * k) by ring, pow_mul, hσ, one_pow, one_mul]

/-- The term of `I_g` at `h = Nk + r ≥ 0`: `(−1)^k g_r(k) = σ^h q^{E(h)}/(−q)_h`. -/
lemma n75_m_G_nonneg (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (g r k : ℕ) :
    (-1) ^ k * n75_m_G M ζ α δ b σ t g r k =
      σ ^ (2 * M * k + r) * (ζ * cexp (-(t : ℂ))) ^ ((α * ((2 * M * k + r : ℕ) : ℤ) ^ 2 +
        δ * ((2 * M * k + r : ℕ) : ℤ)) / 2 + b * g * ((2 * M * k + r : ℕ) : ℤ)) /
        qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (2 * M * k + r) := by
  have hE : (α * ((2 * M * k + r : ℕ) : ℤ) ^ 2 + δ * ((2 * M * k + r : ℕ) : ℤ)) / 2 +
      b * g * ((2 * M * k + r : ℕ) : ℤ) = n75_m_E α δ b g (2 * M * (k : ℤ) + r) := by
    unfold n75_m_E; push_cast; ring_nf
  rw [hE, n75_m_q_zpow, n75_m_sigma_pow hσ, n75_m_zeta_E hζ hM hα hδ]
  unfold n75_m_G
  have hD := n75_m_D_nonneg hζ hM ht (r := r) (k := (k : ℤ)) (m := 2 * M * k + r)
    (by push_cast; ring)
  push_cast at hD
  rw [hD]
  have hP : (2 * M * ((k : ℕ) : ℂ) + r) = (((2 * M * (k : ℤ) + r : ℤ)) : ℂ) := by push_cast; ring
  rw [hP, n75_m_Phi_int hα hδ]
  simp only [zpow_natCast]
  ring

/-- The term at `h = Nk + r = −j < 0`: `(−1)^k g_r(k) = c_j(g)`. -/
lemma n75_m_G_neg (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (g r : ℕ) {k : ℤ} {j : ℕ} (hj : 0 < j)
    (hk : 2 * (M : ℤ) * k + r = -(j : ℤ)) :
    (-1) ^ k * n75_m_G M ζ α δ b σ t g r k = n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hq0 := n75_m_q_ne hζ hM t
  -- the sign `σ^r = σ^j`
  have hσr : σ ^ r = σ ^ j := by
    have hev : Even ((r : ℤ) + j) := ⟨-(M * k), by linarith⟩
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have : σ ^ ((r : ℤ) + j) = 1 := by
      obtain ⟨e, he⟩ := hev
      rw [he, show e + e = 2 * e by ring, zpow_mul,
        show (σ ^ (2 : ℤ)) = σ ^ 2 from zpow_natCast _ _,
        hσ, one_zpow]
    rw [zpow_add₀ hσ0, zpow_natCast, zpow_natCast] at this
    have h2 : σ ^ j * σ ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul, hσ, one_pow]
    calc σ ^ r = σ ^ r * (σ ^ j * σ ^ j) := by rw [h2, mul_one]
      _ = (σ ^ r * σ ^ j) * σ ^ j := by ring
      _ = σ ^ j := by rw [this, one_mul]
  -- the exponent
  have hE : n75_m_E α δ b g (-(j : ℤ)) - ((j * (j - 1) / 2 : ℕ) : ℤ) =
      n75_E0 α δ j - b * j * g := by
    have h1 := n75_m_E_two (b := b) hα hδ g (-(j : ℤ))
    have h2 : (2 : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ) = j * (j - 1 : ℤ) := by
      have : 2 * (j * (j - 1) / 2) = j * (j - 1) := Nat.two_mul_div_two_of_even
        (Nat.even_mul_pred_self j)
      have h3 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [← h3]; exact_mod_cast this
    have h3 : 2 * n75_E0 α δ j = (α - 1) * j ^ 2 - (δ - 1) * j := by
      unfold n75_E0
      refine Int.mul_ediv_cancel' ?_
      obtain ⟨a, rfl⟩ := hα; obtain ⟨d, rfl⟩ := hδ
      exact ⟨a * j ^ 2 - d * j, by ring⟩
    have : 2 * (n75_m_E α δ b g (-(j : ℤ)) - ((j * (j - 1) / 2 : ℕ) : ℤ)) =
        2 * (n75_E0 α δ j - b * j * g) := by
      linear_combination h1 - h2 - h3
    exact mul_left_cancel₀ two_ne_zero this
  have hkr : 2 * M * (k : ℂ) + r = ((-(j : ℤ) : ℤ) : ℂ) := by exact_mod_cast hk
  have hEk : n75_m_E α δ b g (-(j : ℤ)) = n75_m_E α δ b g (2 * M * k + r) := by rw [hk]
  unfold n75_m_G n75_c
  rw [n75_m_D_neg hζ hM ht hj hk, hkr, n75_m_Phi_int hα hδ, hσr]
  have hz := n75_m_zeta_E (b := b) hζ hM hα hδ g k r
  rw [← hEk] at hz
  have hq1 : (ζ * cexp (-(t : ℂ))) ^ (n75_E0 α δ j - b * j * g) =
      ζ ^ n75_m_E α δ b g (-(j : ℤ)) * cexp (-(t * (n75_m_E α δ b g (-(j : ℤ)) : ℂ))) *
        ((ζ * cexp (-(t : ℂ))) ^ (j * (j - 1) / 2))⁻¹ := by
    rw [← hE, zpow_sub₀ hq0, zpow_natCast, n75_m_q_zpow, div_eq_mul_inv]
  rw [hq1]
  have hm1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hz' : ζ ^ n75_m_E α δ b g r = ζ ^ n75_m_E α δ b g (-(j : ℤ)) * (-1) ^ k := by
    rw [hz, mul_assoc, hm1, mul_one]
  rw [hz']
  linear_combination (2 * σ ^ j * ζ ^ n75_m_E α δ b g (-(j : ℤ)) *
    cexp (-(t * (n75_m_E α δ b g (-(j : ℤ)) : ℂ))) *
    ((ζ * cexp (-(t : ℂ))) ^ (j * (j - 1) / 2))⁻¹ *
    qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)) * hm1

end MockTheta.N75
