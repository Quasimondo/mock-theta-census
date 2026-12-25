module

public import MockTheta.N54DL
public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# v41 Proposition G′ (i) and v40 Lemma L: the matrix `M` of v39 above the axis

Notation of v39 §1 above the axis: `Im τ > 0`, `b = √τ`, `r = e^{πiτ}`, `p = r̃ = e^{−πi/τ}`,
`q = r²`, `a₁ = (1 + τ)/2`, `ν = (i/b)·q^{1/48}·p^{−1/24}`, `I` the state integral of v12
(`n21_I τ δ`, on the line `e^{−iδ}ℝ` with `δ = (π/2 − arg b)/2`), and

  `M(τ) = ν·[I((a₁ − 1)/b), −p·I(a₁/b) ; I((a₁ + τ − 1)/b), −p·I((a₁ + τ)/b)]`,  `E = M·M′`,

a prime meaning "at `−1/τ`". Columns `D̂₊ = (A₁, −A₂/r)`, `D̂₋ = (B₁, A₃/r)`, rows
`m₊ = (A₃, −r·B₁)`, `m₋ = (A₂, r·A₁)` (v41 §2), `D₊ = r^{−1/12}(r²;r²)∞·D̂₊` (v39 §3).

* `n54_d_I_G`: Theorem C of v12 written with `G(x) = n20_hh r x` and `G̃(x) = n20_hh p x`;
* `n54_d_M00`, …, `n54_d_M11`: the four entries of `M` by `G(±i), G(±ir), G̃(±i), G̃(±ip)`;
* `n54_d_Gp_i_col`: `M·D̂_±′ = λ_±·D̂_±` (the Wronskian of v30 in the base `p`);
* `n54_d_Gp_i_row`: `m_±·M = λ_±·m_±′`;
* `n54_d_propGp_whole`: Proposition G′ (i), (iii), (v);
* `n54_d_lemmaL_whole`: Lemma L of v40: `ℓ = ½r^{1/12}(A₃, −rB₁)/(r²;r²)∞` satisfies `ℓ·E = ℓ`,
  `ℓ·D₊ = 1`, and is the only row with these two properties.
-/

@[expose] public section

open Complex Matrix
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 MockTheta.N27 MockTheta.N18 QSeries.Analytic
  QSeries.Modular

variable {τ : ℂ}

/-! ### Definitions -/

/-- `r = e^{πiτ}`. -/
def n54_d_r (τ : ℂ) : ℂ := cexp (π * I * τ)

/-- `D̂₊ = (A₁, −A₂/t)`. -/
def n54_d_Dhp (t : ℂ) : Fin 2 → ℂ := ![n20_A1 t, -(n54_d_A2 t / t)]

/-- `D̂₋ = (B₁, A₃/t)`. -/
def n54_d_Dhm (t : ℂ) : Fin 2 → ℂ := ![n20_B1 t, n54_d_A3 t / t]

/-- `m₊ = (A₃, −t·B₁)`. -/
def n54_d_mp (t : ℂ) : Fin 2 → ℂ := ![n54_d_A3 t, -(t * n20_B1 t)]

/-- `m₋ = (A₂, t·A₁)`. -/
def n54_d_mm (t : ℂ) : Fin 2 → ℂ := ![n54_d_A2 t, t * n20_A1 t]

/-- The line `e^{−iδ}ℝ` used for `M`: `δ = (π/2 − arg b)/2`. -/
def n54_d_del (τ : ℂ) : ℝ := (π / 2 - arg (z9_b τ)) / 2

/-- `ν = (i/b)·q^{1/48}·p^{−1/24} = (i/b)·e^{πiτ/24}·e^{πi/(24τ)}` (v39 §1). -/
def n54_d_nu (τ : ℂ) : ℂ := I / z9_b τ * cexp (π * I * τ / 24) * cexp (π * I / (24 * τ))

/-- `a₁ = (1 + τ)/2`. -/
def n54_d_a1 (τ : ℂ) : ℂ := (1 + τ) / 2

/-- The matrix `M(τ)` of v39 §1 above the axis. -/
def n54_d_M (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  n54_d_nu τ • !![n21_I τ (n54_d_del τ) ((n54_d_a1 τ - 1) / z9_b τ),
      -(n21_p τ * n21_I τ (n54_d_del τ) (n54_d_a1 τ / z9_b τ));
    n21_I τ (n54_d_del τ) ((n54_d_a1 τ + τ - 1) / z9_b τ),
      -(n21_p τ * n21_I τ (n54_d_del τ) ((n54_d_a1 τ + τ) / z9_b τ))]

/-- `E = M(τ)·M(−1/τ)`. -/
def n54_d_E (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := n54_d_M τ * n54_d_M (-1 / τ)

/-! ### Linear algebra in dimension 2 -/

lemma n54_d_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma n54_d_vecMul (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    v ᵥ* A = ![v 0 * A 0 0 + v 1 * A 1 0, v 0 * A 0 1 + v 1 * A 1 1] := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma n54_d_dot (v w : Fin 2 → ℂ) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Two rows that agree on a basis of columns are equal. -/
lemma n54_d_row_ext {u w v₁ v₂ : Fin 2 → ℂ} (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    (h1 : u ⬝ᵥ v₁ = w ⬝ᵥ v₁) (h2 : u ⬝ᵥ v₂ = w ⬝ᵥ v₂) : u = w := by
  rw [n54_d_dot, n54_d_dot] at h1 h2
  ext i
  fin_cases i
  · show u 0 = w 0
    exact mul_right_cancel₀ hdet (by linear_combination v₂ 1 * h1 - v₁ 1 * h2)
  · show u 1 = w 1
    exact mul_right_cancel₀ hdet (by linear_combination v₁ 0 * h2 - v₂ 0 * h1)

/-! ### Theorem C in the bases `r` and `p` -/

lemma n54_d_neg_inv_x (x : ℂ) : cexp (π * I * (-1 / x)) = n21_p x := by
  rw [n21_p_eq]; congr 1; ring

/-- Theorem C of v12 with `G = n20_hh (e^{πix})` and `G̃ = n20_hh p`:
`I(u) = c·e^{−πiu²/2}·½[(G(z) + G(−z))·G̃(−w) + (G(z) − G(−z))·G̃(w)]`,
`z = e^{πiub}e^{−πix/2}`, `w = p·e^{πiu/b}e^{πi/(2x)}`. -/
lemma n54_d_I_G {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_I x δ u = n21_c x * cexp (-(π * I * u ^ 2 / 2)) *
      ((n20_hh (cexp (π * I * x)) (cexp (π * I * u * z9_b x) * cexp (-(π * I * x / 2))) +
          n20_hh (cexp (π * I * x)) (-(cexp (π * I * u * z9_b x) * cexp (-(π * I * x / 2))))) *
        n20_hh (n21_p x) (-(n21_p x * cexp (π * I * u / z9_b x) * cexp (π * I / (2 * x)))) +
       (n20_hh (cexp (π * I * x)) (cexp (π * I * u * z9_b x) * cexp (-(π * I * x / 2))) -
          n20_hh (cexp (π * I * x)) (-(cexp (π * I * u * z9_b x) * cexp (-(π * I * x / 2))))) *
        n20_hh (n21_p x) (n21_p x * cexp (π * I * u / z9_b x) * cexp (π * I / (2 * x)))) /
      2 := by
  rw [n21_thmC hx hδ hδ' u, (n21_D_eq_H hx u).2, n21_He, n21_Ho]
  simp only [n27_d_H_eq_hh]
  have e2 : cexp (-(π * I * (-1 / x) / 2)) = cexp (π * I / (2 * x)) := by congr 1; ring
  rw [n54_d_neg_inv_x, e2, neg_mul, neg_mul]
  ring

lemma n54_d_r_ne (τ : ℂ) : n54_d_r τ ≠ 0 := Complex.exp_ne_zero _

lemma n54_d_expI (X : ℂ) (h : X = π / 2 * I) : cexp X = I := by
  rw [h, exp_pi_div_two_mul_I]

lemma n54_d_expnegI (X : ℂ) (h : X = -(π / 2 * I)) : cexp X = -I := by
  rw [h, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]

lemma n54_d_exp2pi (X Y : ℂ) (h : X = Y + 2 * π * I) : cexp X = cexp Y := by
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### The four entries -/

section Entries

variable (hτ : 0 < τ.im)
include hτ

lemma n54_d_del_pos : 0 < n54_d_del τ := by
  have := (z9_arg_b hτ).2; unfold n54_d_del; linarith

lemma n54_d_del_lt : n54_d_del τ < π / 2 - arg (z9_b τ) := by
  have := (z9_arg_b hτ).2; unfold n54_d_del; linarith

/-- `I(A/b)` for `A ∈ ℂ`, with `ub = A`, `u/b = A/τ`, `u² = A²/τ`. -/
lemma n54_d_I_A (A : ℂ) :
    n21_I τ (n54_d_del τ) (A / z9_b τ) = n21_c τ * cexp (-(π * I * A ^ 2 / (2 * τ))) *
      ((n20_hh (n54_d_r τ) (cexp (π * I * A) * cexp (-(π * I * τ / 2))) +
          n20_hh (n54_d_r τ) (-(cexp (π * I * A) * cexp (-(π * I * τ / 2))))) *
        n20_hh (n21_p τ) (-(n21_p τ * cexp (π * I * A / τ) * cexp (π * I / (2 * τ)))) +
       (n20_hh (n54_d_r τ) (cexp (π * I * A) * cexp (-(π * I * τ / 2))) -
          n20_hh (n54_d_r τ) (-(cexp (π * I * A) * cexp (-(π * I * τ / 2))))) *
        n20_hh (n21_p τ) (n21_p τ * cexp (π * I * A / τ) * cexp (π * I / (2 * τ)))) / 2 := by
  have hb := z9_b_ne_zero hτ
  rw [n54_d_I_G hτ (n54_d_del_pos hτ) (n54_d_del_lt hτ)]
  have e1 : π * I * (A / z9_b τ) * z9_b τ = π * I * A := by field_simp
  have e2 : π * I * (A / z9_b τ) / z9_b τ = π * I * A / τ := by
    rw [mul_div_assoc, n21_div_b_sq hτ, mul_div_assoc]
  have e3 : π * I * (A / z9_b τ) ^ 2 / 2 = π * I * A ^ 2 / (2 * τ) := by
    rw [div_pow, z9_b_sq hτ]; ring
  rw [e1, e2, e3, n54_d_r]

/-- The common Gaussian factor `g₀ = e^{−πiτ/8 − πi/(8τ)}`. -/
def n54_d_g0 (τ : ℂ) : ℂ := cexp (-(π * I * τ / 8) - π * I / (8 * τ))

/-- The entry `I((a₁ − 1)/b) = c·g₀·e^{πi/4}·½[(G(−i) + G(i))G̃(−ip) + (G(−i) − G(i))G̃(ip)]`. -/
lemma n54_d_M00 :
    n21_I τ (n54_d_del τ) ((n54_d_a1 τ - 1) / z9_b τ) =
      n21_c τ * n54_d_g0 τ * cexp (π * I / 4) *
        ((n20_hh (n54_d_r τ) (-I) + n20_hh (n54_d_r τ) I) * n20_hh (n21_p τ) (-(I * n21_p τ)) +
         (n20_hh (n54_d_r τ) (-I) - n20_hh (n54_d_r τ) I) * n20_hh (n21_p τ) (I * n21_p τ)) /
          2 := by
  have hτ0 := z9_ne_zero hτ
  rw [n54_d_I_A hτ]
  have hz : cexp (π * I * (n54_d_a1 τ - 1)) * cexp (-(π * I * τ / 2)) = -I := by
    rw [← Complex.exp_add]; apply n54_d_expnegI; unfold n54_d_a1; ring
  have hw : n21_p τ * cexp (π * I * (n54_d_a1 τ - 1) / τ) * cexp (π * I / (2 * τ)) =
      I * n21_p τ := by
    rw [n21_p_eq, ← Complex.exp_add, ← Complex.exp_add,
      show -(π * I / τ) + π * I * (n54_d_a1 τ - 1) / τ + π * I / (2 * τ) =
        π / 2 * I + -(π * I / τ) by unfold n54_d_a1; field_simp; ring,
      Complex.exp_add, exp_pi_div_two_mul_I]
  have hg : cexp (-(π * I * (n54_d_a1 τ - 1) ^ 2 / (2 * τ))) =
      n54_d_g0 τ * cexp (π * I / 4) := by
    rw [n54_d_g0, ← Complex.exp_add]; congr 1; unfold n54_d_a1; field_simp; ring
  rw [hz, hw, hg, neg_neg]
  ring

/-- The entry `I(a₁/b) = c·g₀·e^{−πi/4}·½[(G(i) + G(−i))G̃(−i) + (G(i) − G(−i))G̃(i)]`. -/
lemma n54_d_M01 :
    n21_I τ (n54_d_del τ) (n54_d_a1 τ / z9_b τ) =
      n21_c τ * n54_d_g0 τ * cexp (-(π * I / 4)) *
        ((n20_hh (n54_d_r τ) I + n20_hh (n54_d_r τ) (-I)) * n20_hh (n21_p τ) (-I) +
         (n20_hh (n54_d_r τ) I - n20_hh (n54_d_r τ) (-I)) * n20_hh (n21_p τ) I) / 2 := by
  have hτ0 := z9_ne_zero hτ
  rw [n54_d_I_A hτ]
  have hz : cexp (π * I * n54_d_a1 τ) * cexp (-(π * I * τ / 2)) = I := by
    rw [← Complex.exp_add]; apply n54_d_expI; unfold n54_d_a1; ring
  have hw : n21_p τ * cexp (π * I * n54_d_a1 τ / τ) * cexp (π * I / (2 * τ)) = I := by
    rw [n21_p_eq, ← Complex.exp_add, ← Complex.exp_add]
    apply n54_d_expI; unfold n54_d_a1; field_simp; ring
  have hg : cexp (-(π * I * n54_d_a1 τ ^ 2 / (2 * τ))) =
      n54_d_g0 τ * cexp (-(π * I / 4)) := by
    rw [n54_d_g0, ← Complex.exp_add]; congr 1; unfold n54_d_a1; field_simp; ring
  rw [hz, hw, hg]
  ring

/-- The entry `I((a₁ + τ − 1)/b) = c·g₀·e^{3πi/4}r⁻¹·½[(G(−ir) + G(ir))G̃(ip) +
(G(−ir) − G(ir))G̃(−ip)]`. -/
lemma n54_d_M10 :
    n21_I τ (n54_d_del τ) ((n54_d_a1 τ + τ - 1) / z9_b τ) =
      n21_c τ * n54_d_g0 τ * (cexp (3 * π * I / 4) / n54_d_r τ) *
        ((n20_hh (n54_d_r τ) (-(I * n54_d_r τ)) + n20_hh (n54_d_r τ) (I * n54_d_r τ)) *
            n20_hh (n21_p τ) (I * n21_p τ) +
         (n20_hh (n54_d_r τ) (-(I * n54_d_r τ)) - n20_hh (n54_d_r τ) (I * n54_d_r τ)) *
            n20_hh (n21_p τ) (-(I * n21_p τ))) / 2 := by
  have hτ0 := z9_ne_zero hτ
  have hr := n54_d_r_ne τ
  rw [n54_d_I_A hτ]
  have hz : cexp (π * I * (n54_d_a1 τ + τ - 1)) * cexp (-(π * I * τ / 2)) =
      -(I * n54_d_r τ) := by
    rw [n54_d_r, ← Complex.exp_add,
      show π * I * (n54_d_a1 τ + τ - 1) + -(π * I * τ / 2) = -(π / 2 * I) + π * I * τ by
        unfold n54_d_a1; ring,
      Complex.exp_add, n54_d_expnegI _ rfl]
    ring
  have hw : n21_p τ * cexp (π * I * (n54_d_a1 τ + τ - 1) / τ) * cexp (π * I / (2 * τ)) =
      -(I * n21_p τ) := by
    rw [n21_p_eq, ← Complex.exp_add, ← Complex.exp_add,
      n54_d_exp2pi _ (-(π / 2 * I) + -(π * I / τ)) (by unfold n54_d_a1; field_simp; ring),
      Complex.exp_add, n54_d_expnegI _ rfl]
    ring
  have hg : cexp (-(π * I * (n54_d_a1 τ + τ - 1) ^ 2 / (2 * τ))) =
      n54_d_g0 τ * (cexp (3 * π * I / 4) / n54_d_r τ) := by
    rw [n54_d_g0, n54_d_r, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; unfold n54_d_a1; field_simp; ring
  rw [hz, hw, hg, neg_neg]
  ring

/-- The entry `I((a₁ + τ)/b) = c·g₀·e^{−3πi/4}r⁻¹·½[(G(ir) + G(−ir))G̃(i) +
(G(ir) − G(−ir))G̃(−i)]`. -/
lemma n54_d_M11 :
    n21_I τ (n54_d_del τ) ((n54_d_a1 τ + τ) / z9_b τ) =
      n21_c τ * n54_d_g0 τ * (cexp (-(3 * π * I / 4)) / n54_d_r τ) *
        ((n20_hh (n54_d_r τ) (I * n54_d_r τ) + n20_hh (n54_d_r τ) (-(I * n54_d_r τ))) *
            n20_hh (n21_p τ) I +
         (n20_hh (n54_d_r τ) (I * n54_d_r τ) - n20_hh (n54_d_r τ) (-(I * n54_d_r τ))) *
            n20_hh (n21_p τ) (-I)) / 2 := by
  have hτ0 := z9_ne_zero hτ
  have hr := n54_d_r_ne τ
  rw [n54_d_I_A hτ]
  have hz : cexp (π * I * (n54_d_a1 τ + τ)) * cexp (-(π * I * τ / 2)) = I * n54_d_r τ := by
    rw [n54_d_r, ← Complex.exp_add,
      show π * I * (n54_d_a1 τ + τ) + -(π * I * τ / 2) = π / 2 * I + π * I * τ by
        unfold n54_d_a1; ring,
      Complex.exp_add, exp_pi_div_two_mul_I]
  have hw : n21_p τ * cexp (π * I * (n54_d_a1 τ + τ) / τ) * cexp (π * I / (2 * τ)) = -I := by
    rw [n21_p_eq, ← Complex.exp_add, ← Complex.exp_add,
      n54_d_exp2pi _ (-(π / 2 * I)) (by unfold n54_d_a1; field_simp; ring)]
    exact n54_d_expnegI _ rfl
  have hg : cexp (-(π * I * (n54_d_a1 τ + τ) ^ 2 / (2 * τ))) =
      n54_d_g0 τ * (cexp (-(3 * π * I / 4)) / n54_d_r τ) := by
    rw [n54_d_g0, n54_d_r, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; unfold n54_d_a1; field_simp; ring
  rw [hz, hw, hg, neg_neg]
  ring

end Entries

/-! ### Constants -/

lemma n54_d_sqrt2_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'

lemma n54_d_sqrt2_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `e^{πi/4} = (1 + i)/√2`. -/
lemma n54_d_exp4 : cexp (π * I / 4) = (1 + I) / ((√2 : ℝ) : ℂ) := by
  have hs := n54_d_sqrt2_ne
  have hs2 := n54_d_sqrt2_sq
  rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp
  push_cast
  linear_combination ((1 + I) / 2) * hs2

/-- `e^{−πi/4} = (1 − i)/√2`. -/
lemma n54_d_expm4 : cexp (-(π * I / 4)) = (1 - I) / ((√2 : ℝ) : ℂ) := by
  have hs := n54_d_sqrt2_ne
  have hs2 := n54_d_sqrt2_sq
  rw [Complex.exp_neg, n54_d_exp4]
  have h1 : (1 + I) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  field_simp
  linear_combination hs2 + I_sq

/-- `e^{3πi/4} = (i − 1)/√2`. -/
lemma n54_d_exp34 : cexp (3 * π * I / 4) = (I - 1) / ((√2 : ℝ) : ℂ) := by
  rw [show 3 * (π : ℂ) * I / 4 = π * I / 4 + π / 2 * I by ring, Complex.exp_add, n54_d_exp4,
    exp_pi_div_two_mul_I]
  field_simp
  linear_combination I_sq

/-- `e^{−3πi/4} = (−1 − i)/√2`. -/
lemma n54_d_expm34 : cexp (-(3 * π * I / 4)) = (-1 - I) / ((√2 : ℝ) : ℂ) := by
  rw [show -(3 * (π : ℂ) * I / 4) = -(π * I / 4) + -(π / 2 * I) by ring, Complex.exp_add,
    n54_d_expm4, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  field_simp
  linear_combination I_sq

/-- `c = (1 − i)/2·q^{−1/24}·q̃^{1/24}`: the constant of Theorem C. -/
lemma n54_d_c_eq (x : ℂ) :
    n21_c x = (1 - I) / 2 * qOf (-x / 24) * qOf (-1 / x / 24) := by
  have hs := n54_d_sqrt2_ne
  have hs2 := n54_d_sqrt2_sq
  rw [n21_c, n54_d_expm4]
  field_simp
  rw [hs2]
  ring

/-- `(r̃/r)^{1/6} = e^{−πi(τ + 1/τ)/6}`. -/
def n54_d_E6 (τ : ℂ) : ℂ := cexp (-(π * I * (τ + 1 / τ)) / 6)

/-- `ν·c·g₀ = (1 + i)·(r̃/r)^{1/6}/(2b)`. -/
lemma n54_d_nucg (hτ : 0 < τ.im) :
    n54_d_nu τ * n21_c τ * n54_d_g0 τ = (1 + I) * n54_d_E6 τ / (2 * z9_b τ) := by
  have hτ0 := z9_ne_zero hτ
  have hb := z9_b_ne_zero hτ
  have hE : cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) * qOf (-τ / 24) *
      qOf (-1 / τ / 24) * n54_d_g0 τ = n54_d_E6 τ := by
    rw [qOf, qOf, n54_d_g0, n54_d_E6, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; field_simp; ring
  rw [n54_d_nu, n54_d_c_eq, ← hE]
  linear_combination (-(cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) * qOf (-τ / 24) *
    qOf (-1 / τ / 24) * n54_d_g0 τ) / (2 * z9_b τ)) * I_sq

/-- `τ^{−1/2} = 1/b`. -/
lemma n54_d_cpow (τ : ℂ) : τ ^ (-(1 / 2) : ℂ) = (z9_b τ)⁻¹ := by
  rw [z9_b, Complex.sqrt, cpow_neg]
  norm_num

lemma n54_d_lamP_eq (τ : ℂ) :
    n54_d_lamP τ = (1 + I) / ((√2 : ℝ) : ℂ) * (z9_b τ)⁻¹ * n54_d_E6 τ := by
  rw [n54_d_lamP, n54_d_exp4, n54_d_cpow, n54_d_E6]

lemma n54_d_lamM_eq (τ : ℂ) :
    n54_d_lamM τ = (I - 1) / ((√2 : ℝ) : ℂ) * (z9_b τ)⁻¹ * n54_d_E6 τ := by
  rw [n54_d_lamM, n54_d_exp34, n54_d_cpow, n54_d_E6]

/-! ### Proposition G′ (i) -/

lemma n54_d_r_neg_inv (τ : ℂ) : n54_d_r (-1 / τ) = n21_p τ := by
  rw [n54_d_r]; exact n54_d_neg_inv_x τ

lemma n54_d_norm_rr (hτ : 0 < τ.im) : ‖n54_d_r τ‖ < 1 := n54_d_norm_r hτ

/-- **Proposition G′ (i)**, columns: `M·D̂₊′ = λ₊·D̂₊` and `M·D̂₋′ = λ₋·D̂₋`. -/
theorem n54_d_Gp_i_col (hτ : 0 < τ.im) :
    n54_d_M τ *ᵥ n54_d_Dhp (n54_d_r (-1 / τ)) = n54_d_lamP τ • n54_d_Dhp (n54_d_r τ) ∧
    n54_d_M τ *ᵥ n54_d_Dhm (n54_d_r (-1 / τ)) = n54_d_lamM τ • n54_d_Dhm (n54_d_r τ) := by
  have hp := n21_p_norm_lt hτ
  have hp0 := n21_p_ne τ
  have hrr := n54_d_norm_rr hτ
  have hr0 := n54_d_r_ne τ
  have hs := n54_d_sqrt2_ne
  have hb := z9_b_ne_zero hτ
  have hK := n54_d_nucg hτ
  have hw := n20_hh_wronskian hp I
  rw [neg_mul] at hw
  rw [n54_d_r_neg_inv τ, n54_d_lamP_eq, n54_d_lamM_eq]
  simp only [n54_d_M, n54_d_Dhp, n54_d_Dhm, n54_d_mulVec, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const,
    Matrix.smul_cons, Matrix.smul_empty]
  rw [n54_d_M00 hτ, n54_d_M01 hτ, n54_d_M10 hτ, n54_d_M11 hτ, n27_d_A1 hp, n27_d_B1 hp,
    n54_d_A2_eq hp, n54_d_A3_eq hp, n27_d_A1 hrr, n27_d_B1 hrr, n54_d_A2_eq hrr,
    n54_d_A3_eq hrr, n54_d_exp4, n54_d_expm4, n54_d_exp34, n54_d_expm34]
  simp only [neg_mul I]
  set r := n54_d_r τ
  set p := n21_p τ
  set a := n20_hh r I
  set ab := n20_hh r (-I)
  set cc := n20_hh r (I * r)
  set cb := n20_hh r (-(I * r))
  set al := n20_hh p I
  set alb := n20_hh p (-I)
  set be := n20_hh p (I * p)
  set beb := n20_hh p (-(I * p))
  set s2 : ℂ := ((√2 : ℝ) : ℂ)
  set ν := n54_d_nu τ
  set c := n21_c τ
  set g := n54_d_g0 τ
  set E6 := n54_d_E6 τ
  set K₀ := (1 + I) * E6 / (2 * z9_b τ)
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hP1 : (((ab + a) * beb + (ab - a) * be) / 2) * (((1 + I) * alb + (1 - I) * al) / 2) - I *
      (((a + ab) * alb + (a - ab) * al) / 2) * (((1 - I) * beb + (1 + I) * be) / 2) = (1 - I) *
      (((1 + I) * ab + (1 - I) * a) / 2) := by
    linear_combination (ab - I * a) / 2 * hw + (-(a * al * be - a * al * beb + a * alb * be - a
        * alb * beb + 2 * a - ab * al * be +
      ab * al * beb + ab * alb * be - ab * alb * beb - 2 * ab) / 4) * I_sq
  have hP2 : I * (((cb + cc) * be + (cb - cc) * beb) / 2) * (((1 + I) * alb + (1 - I) * al) / 2) -
      (((cc + cb) * al + (cc - cb) * alb) / 2) * (((1 - I) * beb + (1 + I) * be) / 2) = (I - 1) *
      (((1 - I) * cb + (1 + I) * cc) / 2) := by
    linear_combination (I * cb - cc) / 2 * hw + (-(al * be * cc + al * be * cb - al * beb * cc
        + al * beb * cb - alb * be * cc -
      alb * be * cb + alb * beb * cc - alb * beb * cb + 2 * cc - 2 * cb) / 4) * I_sq
  have hM1 : (((ab + a) * beb + (ab - a) * be) / 2) * (((1 - I) * alb + (1 + I) * al) / 2) + I *
      (((a + ab) * alb + (a - ab) * al) / 2) * (((1 + I) * beb + (1 - I) * be) / 2) = (1 + I) *
      (((1 - I) * ab + (1 + I) * a) / 2) := by
    linear_combination (I * a + ab) / 2 * hw + (-(a * al * be - a * al * beb + a * alb * be - a
        * alb * beb + 2 * a - ab * al * be +
      ab * al * beb + ab * alb * be - ab * alb * beb - 2 * ab) / 4) * I_sq
  have hM2 : I * (((cb + cc) * be + (cb - cc) * beb) / 2) * (((1 - I) * alb + (1 + I) * al) / 2) +
      (((cc + cb) * al + (cc - cb) * alb) / 2) * (((1 + I) * beb + (1 - I) * be) / 2) = (1 + I) *
      (((1 + I) * cb + (1 - I) * cc) / 2) := by
    linear_combination (cc + I * cb) / 2 * hw - (-(al * be * cc + al * be * cb - al * beb * cc
        + al * beb * cb - alb * be * cc -
      alb * be * cb + alb * beb * cc - alb * beb * cb + 2 * cc - 2 * cb) / 4) * I_sq
  constructor
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ((1 + I) / s2 * (((ab + a) * beb + (ab - a) * be) / 2) * (((1 + I) * alb
          + (1 - I) * al) / 2) + (1 - I) / s2 * (((a + ab) * alb + (a - ab) * al) / 2) * (((1 - I)
          * beb + (1 + I) * be) / 2)) * hK +
        K₀ * (1 + I) / s2 * hP1 + K₀ / s2 * ((((a + ab) * alb + (a - ab) * al) / 2) * (((1 - I)
            * beb + (1 + I) * be) / 2) - (((1 + I) * ab + (1 - I) * a) / 2)) * I_sq +
        ν * (c * g * ((1 - I) / s2) * (((a + ab) * alb + (a - ab) * al) / 2)) * (((1 - I) * beb +
            (1 + I) * be) / 2) * hpp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      linear_combination ((I - 1) / s2 / r * (((cb + cc) * be + (cb - cc) * beb) / 2) * (((1 + I)
          * alb + (1 - I) * al) / 2) + (-1 - I) / s2 / r * (((cc + cb) * al + (cc - cb)
          * alb) / 2) * (((1 - I) * beb + (1 + I) * be) / 2)) * hK +
        K₀ * (1 + I) / (r * s2) * hP2 + K₀ / (r * s2) * ((((1 - I) * cb + (1 + I) * cc) / 2) -
            (((cb + cc) * be + (cb - cc) * beb) / 2) * (((1 + I) * alb + (1 - I) * al) / 2))
            * I_sq +
        ν * (c * g * ((-1 - I) / s2 / r) * (((cc + cb) * al + (cc - cb) * alb) / 2)) * (((1 - I)
            * beb + (1 + I) * be) / 2) * hpp
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ((1 + I) / s2 * (((ab + a) * beb + (ab - a) * be) / 2) * (((1 - I) * alb
          + (1 + I) * al) / 2) - (1 - I) / s2 * (((a + ab) * alb + (a - ab) * al) / 2) * (((1 + I)
          * beb + (1 - I) * be) / 2)) * hK +
        K₀ * (1 + I) / s2 * hM1 +
        (K₀ / s2 * ((((1 - I) * ab + (1 + I) * a) / 2) - (((a + ab) * alb + (a - ab) * al) / 2) *
            (((1 + I) * beb + (1 - I) * be) / 2)) + E6 * (((1 - I) * ab + (1 + I) * a) / 2) /
            (z9_b τ * s2)) * I_sq -
        ν * (c * g * ((1 - I) / s2) * (((a + ab) * alb + (a - ab) * al) / 2)) * (((1 + I) * beb +
            (1 - I) * be) / 2) * hpp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      linear_combination ((I - 1) / s2 / r * (((cb + cc) * be + (cb - cc) * beb) / 2) * (((1 - I)
          * alb + (1 + I) * al) / 2) - (-1 - I) / s2 / r * (((cc + cb) * al + (cc - cb)
          * alb) / 2) * (((1 + I) * beb + (1 - I) * be) / 2)) * hK +
        K₀ * (1 + I) / (r * s2) * hM2 +
        (K₀ / (r * s2) * ((((1 + I) * cb + (1 - I) * cc) / 2) - (((cb + cc) * be + (cb - cc)
            * beb) / 2) * (((1 - I) * alb + (1 + I) * al) / 2)) + E6 * (((1 + I) * cb + (1 - I)
            * cc) / 2) / (z9_b τ * r * s2)) * I_sq -
        ν * (c * g * ((-1 - I) / s2 / r) * (((cc + cb) * al + (cc - cb) * alb) / 2)) * (((1 + I)
            * beb + (1 - I) * be) / 2) * hpp

/-- **Proposition G′ (i)**, rows: `m₊·M = λ₊·m₊′` and `m₋·M = λ₋·m₋′`. -/
theorem n54_d_Gp_i_row (hτ : 0 < τ.im) :
    n54_d_mp (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamP τ • n54_d_mp (n54_d_r (-1 / τ)) ∧
    n54_d_mm (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamM τ • n54_d_mm (n54_d_r (-1 / τ)) := by
  obtain ⟨hcp, hcm⟩ := n54_d_Gp_i_col hτ
  have hτ' := z9_im_neg_inv hτ
  have hr : ‖n54_d_r τ‖ < 1 := n54_d_norm_r hτ
  have hr' : ‖n54_d_r (-1 / τ)‖ < 1 := n54_d_norm_r hτ'
  obtain ⟨a1, a2, a3, a4⟩ := n54_d_rows hr (n54_d_r_ne τ)
  obtain ⟨b1, b2, b3, b4⟩ := n54_d_rows hr' (n54_d_r_ne (-1 / τ))
  have hc' := n54_d_casoratian hr'
  have hr0' := n54_d_r_ne (-1 / τ)
  have hdet : n54_d_Dhp (n54_d_r (-1 / τ)) 0 * n54_d_Dhm (n54_d_r (-1 / τ)) 1 -
      n54_d_Dhp (n54_d_r (-1 / τ)) 1 * n54_d_Dhm (n54_d_r (-1 / τ)) 0 ≠ 0 := by
    simp only [n54_d_Dhp, n54_d_Dhm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    intro h
    have : (2 : ℂ) / n54_d_r (-1 / τ) = 0 := by
      rw [← hc', ← h]; field_simp; ring
    exact div_ne_zero two_ne_zero hr0' this
  have key : ∀ (m m' D D' : Fin 2 → ℂ) (lam : ℂ), n54_d_M τ *ᵥ D' = lam • D →
      (m ᵥ* n54_d_M τ) ⬝ᵥ D' = lam * (m ⬝ᵥ D) := fun m m' D D' lam h ↦ by
    rw [← dotProduct_mulVec, h, dotProduct_smul, smul_eq_mul]
  constructor
  · refine n54_d_row_ext hdet ?_ ?_
    · rw [key _ 0 _ _ _ hcp, smul_dotProduct, smul_eq_mul, n54_d_dot, n54_d_dot]
      simp only [n54_d_mp, n54_d_Dhp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [a1, b1]
    · rw [key _ 0 _ _ _ hcm, smul_dotProduct, smul_eq_mul, n54_d_dot, n54_d_dot]
      simp only [n54_d_mp, n54_d_Dhm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [a2, b2]; ring
  · refine n54_d_row_ext hdet ?_ ?_
    · rw [key _ 0 _ _ _ hcp, smul_dotProduct, smul_eq_mul, n54_d_dot, n54_d_dot]
      simp only [n54_d_mm, n54_d_Dhp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [a4, b4]; ring
    · rw [key _ 0 _ _ _ hcm, smul_dotProduct, smul_eq_mul, n54_d_dot, n54_d_dot]
      simp only [n54_d_mm, n54_d_Dhm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [a3, b3]

lemma n54_d_neg_inv_neg_inv (hτ : 0 < τ.im) : -1 / (-1 / τ) = τ := by
  have := z9_ne_zero hτ; field_simp

/-- `E·D̂₊ = D̂₊` and `E·D̂₋ = −D̂₋` (from (i) at `τ` and `−1/τ` and (iii)). -/
theorem n54_d_E_col (hτ : 0 < τ.im) :
    n54_d_E τ *ᵥ n54_d_Dhp (n54_d_r τ) = n54_d_Dhp (n54_d_r τ) ∧
    n54_d_E τ *ᵥ n54_d_Dhm (n54_d_r τ) = -n54_d_Dhm (n54_d_r τ) := by
  have hτ' := z9_im_neg_inv hτ
  obtain ⟨hcp, hcm⟩ := n54_d_Gp_i_col hτ
  obtain ⟨hcp', hcm'⟩ := n54_d_Gp_i_col hτ'
  rw [n54_d_neg_inv_neg_inv hτ] at hcp' hcm'
  obtain ⟨hl1, hl2⟩ := n54_d_propGp.1 τ hτ
  rw [n54_d_E, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcp', hcm', Matrix.mulVec_smul,
    Matrix.mulVec_smul, hcp, hcm, smul_smul, smul_smul, mul_comm (n54_d_lamP (-1 / τ)),
    mul_comm (n54_d_lamM (-1 / τ)), hl1, hl2, one_smul, neg_one_smul]
  exact ⟨rfl, rfl⟩

/-- **Proposition G′** of v41, parts (i), (iii), (v). For `Im τ > 0`, with `M` the matrix of
v39 §1, `D̂₊ = (A₁, −A₂/r)`, `D̂₋ = (B₁, A₃/r)`, `m₊ = (A₃, −r·B₁)`, `m₋ = (A₂, r·A₁)` and
`λ₊ = e^{πi/4}·τ^{−1/2}·(r̃/r)^{1/6}`, `λ₋ = i·λ₊`: (i) `M·D̂_±′ = λ_±·D̂_±` and
`m_±·M = λ_±·m_±′`; (iii) `λ₊·λ₊′ = 1`, `λ₋·λ₋′ = −1`; (v) `w = ½(μ₊·D̂₊ + μ₋·D̂₋)` with
`μ_± = m_±·w`.

Scope: `M` is `n54_d_M τ`: the formula of v39 §1 with `ν = (i/b)q^{1/48}p^{−1/24}` and `I` the
state integral of v12 (`n21_I τ δ` on the line `e^{−iδ}ℝ`, `δ = (π/2 − arg b)/2`); a prime is
the same object at `−1/τ`, `r̃ = e^{πi(−1/τ)}`; `τ^{−1/2}` is principal and `(r̃/r)^{1/6}` is
`e^{−πi(τ + 1/τ)/6}`. (i) is proved from Theorem C of v12 and Lemma W of v30 in the base `r̃`,
not from Theorem 26 of v34; (v) is proved for every `w ∈ ℂ²`. Not included: (ii) and (iv),
which need the law `w = N + M·w′` (Theorem Y′ of v35 at the fixed point); they are
`N58.n58_gp_ii`, `N58.n58_gp_iv`.
[formalises: v41 Proposition G′ (i, iii and v)] -/
theorem n54_d_propGp_whole :
    (∀ τ : ℂ, 0 < τ.im →
      (n54_d_M τ *ᵥ n54_d_Dhp (n54_d_r (-1 / τ)) = n54_d_lamP τ • n54_d_Dhp (n54_d_r τ) ∧
        n54_d_M τ *ᵥ n54_d_Dhm (n54_d_r (-1 / τ)) = n54_d_lamM τ • n54_d_Dhm (n54_d_r τ)) ∧
      (n54_d_mp (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamP τ • n54_d_mp (n54_d_r (-1 / τ)) ∧
        n54_d_mm (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamM τ • n54_d_mm (n54_d_r (-1 / τ)))) ∧
    (∀ τ : ℂ, 0 < τ.im → n54_d_lamP τ * n54_d_lamP (-1 / τ) = 1 ∧
      n54_d_lamM τ * n54_d_lamM (-1 / τ) = -1) ∧
    (∀ r : ℂ, ‖r‖ < 1 → r ≠ 0 → ∀ w : Fin 2 → ℂ,
      w = (1 / 2 : ℂ) • ((n54_d_mp r ⬝ᵥ w) • n54_d_Dhp r + (n54_d_mm r ⬝ᵥ w) • n54_d_Dhm r)) := by
  refine ⟨fun τ hτ ↦ ⟨n54_d_Gp_i_col hτ, n54_d_Gp_i_row hτ⟩, n54_d_propGp.1, ?_⟩
  intro r hr hr0 w
  have h := n54_d_propGp.2 r hr hr0 (w 0) (w 1)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
  rw [n54_d_dot, n54_d_dot]
  ext i
  fin_cases i
  · simp only [n54_d_mp, n54_d_mm, n54_d_Dhp, n54_d_Dhm, Fin.zero_eta, Fin.isValue,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    linear_combination h.1
  · simp only [n54_d_mp, n54_d_mm, n54_d_Dhp, n54_d_Dhm, Fin.mk_one, Fin.isValue,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    linear_combination h.2

/-- **Lemma L** of v40 (the explicit covector). For `Im τ > 0`, `r = e^{πiτ}`, `r^{1/12} =
e^{πiτ/12}`, `E = M(τ)·M(−1/τ)` and `D₊ = r^{−1/12}(r²;r²)∞·(A₁, −A₂/r)ᵀ`, the row
`ℓ = ½·r^{1/12}·(A₃, −r·B₁)/(r²;r²)∞` satisfies `ℓ·E = ℓ` and `ℓ·D₊ = 1`, and it is the only
row vector with these two properties.

Scope: `M` is `n54_d_M` (v39 §1, with the state integral of v12; see `n54_d_propGp_whole`), and
`E` is `n54_d_E`. The proof is that of v41 (Corollary of Theorem 31): `ℓ` is a multiple of
`m₊ = (A₃, −r·B₁)`, which annihilates `D̂₋ = (B₁, A₃/r)` and has `m₊·D̂₊ = 2`
(`A₁A₃ + A₂B₁ = 2`); `E·D̂₊ = D̂₊`, `E·D̂₋ = −D̂₋` come from Proposition G′ (i), (iii) (proved
here from Theorem C of v12 and Lemma W of v30, not from Proposition S of v39).
[formalises: v40 Lemma L] -/
theorem n54_d_lemmaL_whole (hτ : 0 < τ.im) :
    let r := n54_d_r τ
    let J := qPochhammerInf (r ^ 2) (r ^ 2)
    let ℓ : Fin 2 → ℂ := ![1 / 2 * cexp (π * I * τ / 12) * n54_d_A3 r / J,
      -(1 / 2 * cexp (π * I * τ / 12) * (r * n20_B1 r) / J)]
    let Dp : Fin 2 → ℂ := ![cexp (-(π * I * τ / 12)) * J * n20_A1 r,
      -(cexp (-(π * I * τ / 12)) * J * (n54_d_A2 r / r))]
    ℓ ᵥ* n54_d_E τ = ℓ ∧ ℓ ⬝ᵥ Dp = 1 ∧
      ∀ ℓ₂ : Fin 2 → ℂ, ℓ₂ ᵥ* n54_d_E τ = ℓ₂ → ℓ₂ ⬝ᵥ Dp = 1 → ℓ₂ = ℓ := by
  intro r J ℓ Dp
  obtain ⟨hEp, hEm⟩ := n54_d_E_col hτ
  obtain ⟨hL1, hL2⟩ := n54_d_lemmaL hτ
  have hr : ‖r‖ < 1 := n54_d_norm_r hτ
  have hr0 := n54_d_r_ne τ
  have hJ : J ≠ 0 := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hr)
  have hc := n54_d_casoratian hr
  have hdet : n54_d_Dhp r 0 * n54_d_Dhm r 1 - n54_d_Dhp r 1 * n54_d_Dhm r 0 ≠ 0 := by
    simp only [n54_d_Dhp, n54_d_Dhm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    intro h
    have : (2 : ℂ) / r = 0 := by rw [← hc, ← h]; field_simp; ring
    exact div_ne_zero two_ne_zero hr0 this
  set g := cexp (-(π * I * τ / 12)) * J with hg
  have hg0 : g ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hJ
  have hDp : Dp = g • n54_d_Dhp r := by
    ext i; fin_cases i <;> simp [Dp, n54_d_Dhp, g] <;> ring
  have hLD : ℓ ⬝ᵥ Dp = 1 := by
    rw [n54_d_dot]; simpa [ℓ, Dp, r, J, n54_d_r] using hL1
  have hLm : ℓ ⬝ᵥ n54_d_Dhm r = 0 := by
    rw [n54_d_dot]; simpa [ℓ, n54_d_Dhm, r, J, n54_d_r] using hL2
  have hLp : ℓ ⬝ᵥ n54_d_Dhp r = 1 / g := by
    rw [hDp, dotProduct_smul, smul_eq_mul] at hLD
    field_simp; linear_combination hLD
  refine ⟨?_, hLD, fun ℓ₂ h1 h2 ↦ ?_⟩
  · refine n54_d_row_ext hdet ?_ ?_
    · rw [← dotProduct_mulVec, hEp]
    · rw [← dotProduct_mulVec, hEm, dotProduct_neg, hLm, neg_zero]
  · refine n54_d_row_ext hdet ?_ ?_
    · rw [hLp]
      rw [hDp, dotProduct_smul, smul_eq_mul] at h2
      field_simp; linear_combination h2
    · rw [hLm]
      have : ℓ₂ ⬝ᵥ n54_d_Dhm r = -(ℓ₂ ⬝ᵥ n54_d_Dhm r) := by
        conv_lhs => rw [← h1]
        rw [← dotProduct_mulVec, hEm, dotProduct_neg]
      linear_combination this / 2

end MockTheta.N54
