module

public import MockTheta.N73FT108
public import MockTheta.N73FT108S
public import MockTheta.N60FLemmaP74
import Mathlib.Tactic

/-!
# v99 Theorem 108 (b) and the whole Theorem 108; v95 Theorem 98

* `n73f_theorem108_b`: the vector `U_k = (u_{α,β})_{(α,β)∈𝒜_k}` of the `K₀`-series of Lemma P79
  (iii) satisfies `U_k(τ + 1) = D_k·U_k(τ)` and `U_k(−1/τ) = W_k·U_k(τ)`;
* `n73f_theorem108`: (a), (b), (c) together;
* `n73f_theorem98`: for `k = 1`, `U = (u₁, u₃)` with `u₁ = u_{(3/10,1/6)}`, `u₃ = u_{(−1/10,1/6)}`:
  `U(τ + 1) = diag(e(11/60), e(59/60))·U(τ)` and `U(−1/τ) = N·U(τ)`,
  `N = (2/√5)·[−s₂, s₁; s₁, s₂]`, `s_j = sin(jπ/5)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N60

variable (k : ℕ)

/-- `U_k(τ) = (u_{α,β}(τ))`, `α = 2i + 1`, `β = 2t + 1`, the `K₀`-series of Lemma P79 (iii). -/
def n73f_U (τ : ℂ) : Fin (k + 1) × Fin k → ℂ := fun x ↦
  n60f_u k (n60f_ev k (2 * (x.1 : ℕ) + 1) (2 * (x.2 : ℕ) + 1)) τ

/-- `D_k = diag(e(α²/(8p) − β²/(8p′)))`. -/
def n73f_D (x : Fin (k + 1) × Fin k) : ℂ :=
  cexp (2 * π * I * (((2 * (x.1 : ℕ) + 1 : ℝ)) ^ 2 / (8 * (2 * k + 3)) -
    ((2 * (x.2 : ℕ) + 1 : ℝ)) ^ 2 / (8 * (2 * k + 1)) : ℝ))

variable {k}

lemma n73f_odd_nat (i : ℕ) : Odd ((2 * i + 1 : ℕ) : ℤ) := ⟨i, by push_cast; ring⟩

lemma n73f_u_S (α β : ℤ) (hα : Odd α) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    n60f_u k (n60f_ev k α β) (-1 / τ) = 4 / (√((2 * k + 3) * (2 * k + 1) : ℝ) : ℂ) *
      ∑ i : Fin (k + 1), ∑ t : Fin k,
        (Real.cos (π * α * (2 * (i : ℕ) + 1) / (2 * (2 * k + 3))) : ℂ) *
          Real.cos (π * β * (2 * (t : ℕ) + 1) / (2 * (2 * k + 1))) *
          n60f_u k (n60f_ev k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ := by
  have hτ' : 0 < (-1 / τ).im := by
    rw [im_neg_inv]; have := hτ; positivity
  rw [← (n73f_theorem108_a α β hα hβ _ hτ').2, n73f_Uh_S_cos _ α β hα hβ τ hτ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have h := (n73f_theorem108_a (k := k) (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)
    ⟨i, by ring⟩ ⟨t, by ring⟩ τ hτ).2
  rw [h]

/-- **Theorem 108 (b)** of v99: `U_k(τ + 1) = D_k·U_k(τ)` and `U_k(−1/τ) = W_k·U_k(τ)`, with
`D_k = diag(e(α²/(8p) − β²/(8p′)))` and `W_k = (4/√(pp′))·[cos(παα′/(2p))·cos(πββ′/(2p′))]`.

Scope: every `k ≥ 0`, `p = 2k + 3`, `p′ = 2k + 1`; `U_k` is the vector of the `K₀`-series
`u_{α,β}` of Lemma P79 (iii) (`n60f_u`), indexed by `Fin (k + 1) × Fin k` via `α = 2i + 1`,
`β = 2t + 1`; `W_k` as `n73f_W`. The `S`-law uses Theorem 108 (a) (`Φ̂ = Φ`) and formula (S).

[formalises: v99 Theorem 108 (b)] -/
theorem n73f_theorem108_b :
    (∀ (τ : ℂ) (x : Fin (k + 1) × Fin k), n73f_U k (τ + 1) x = n73f_D k x * n73f_U k τ x) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n73f_U k (-1 / τ) = Matrix.mulVec ((n73f_W k).map (fun r : ℝ ↦ (r : ℂ))) (n73f_U k τ)) := by
  refine ⟨fun τ x ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hα := n73f_odd_nat (x.1 : ℕ)
    have hβ := n73f_odd_nat (x.2 : ℕ)
    push_cast at hα hβ
    simp only [n73f_U, n73f_D]
    rw [n60f_u_T (n60f_Q_int _ _ hα hβ), n60f_Q_ev]
    push_cast; ring_nf
  · funext x
    have hα := n73f_odd_nat (x.1 : ℕ)
    have hβ := n73f_odd_nat (x.2 : ℕ)
    push_cast at hα hβ
    simp only [n73f_U]
    rw [n73f_u_S _ _ hα hβ τ hτ]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Matrix.map_apply, n73f_W, n73f_U]
    push_cast
    ring_nf

/-- **Theorem 108** of v99: (a) `Φ̂_{a,b} = Φ_{a,b}` along Zwegers' hyperbola, so `û_a = u_a`;
(b) `U_k(τ + 1) = D_k·U_k(τ)`, `U_k(−1/τ) = W_k·U_k(τ)`; (c) `W_k` is symmetric and `W_k² = 1`.

Scope: as in the parts `n73f_theorem108_a`, `n73f_theorem108_b`, `n73f_theorem108_c`, for every
`k ≥ 0`; (a) is stated for all odd `α`, `β`.

[formalises: v99 Theorem 108] -/
theorem n73f_theorem108 :
    (∀ α β : ℤ, Odd α → Odd β → ∀ τ : ℂ, 0 < τ.im →
      n60f_Uh (n60f_hyp k) (n60f_ev k α β) τ = n60f_u k (n60f_ev k α β) τ) ∧
    type_of% (n73f_theorem108_b (k := k)) ∧ type_of% (n73f_theorem108_c k) :=
  ⟨fun α β hα hβ τ hτ ↦ (n73f_theorem108_a α β hα hβ τ hτ).2, n73f_theorem108_b,
    n73f_theorem108_c k⟩

/-! ### Theorem 98: `k = 1` -/

lemma n73f_cos_3 :
    Real.cos (π * ((3 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) =
    Real.sin (π / 5) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring

lemma n73f_cos_9 :
    Real.cos (π * ((3 : ℤ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) =
    -Real.sin (2 * π / 5) := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_sub]; congr 1; push_cast; ring

lemma n73f_cos_m1 :
    Real.cos (π * ((-1 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) =
    Real.sin (2 * π / 5) := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]; congr 1; push_cast; ring

lemma n73f_cos_m3 :
    Real.cos (π * ((-1 : ℤ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) =
    Real.sin (π / 5) := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]; congr 1; push_cast; ring

lemma n73f_cos_6 :
    Real.cos (π * ((1 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1))) =
    √3 / 2 := by
  rw [← Real.cos_pi_div_six]; congr 1; push_cast; ring

lemma n73f_const : 4 / (√((2 * (1 : ℕ) + 3) * (2 * (1 : ℕ) + 1) : ℝ) : ℂ) * ((√3 / 2 : ℝ) : ℂ) =
    2 / (√5 : ℝ) := by
  have h15 : √((2 * (1 : ℕ) + 3) * (2 * (1 : ℕ) + 1) : ℝ) = √5 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [h15]; push_cast
  field_simp
  ring

lemma n73f_u3_eq (τ : ℂ) (hτ : 0 < τ.im) :
    n60f_u 1 (n60f_ev 1 (2 * ((0 : ℕ) : ℤ) + 1) (2 * ((0 : ℕ) : ℤ) + 1)) τ = n60f_u3 τ := by
  rw [n60f_u3, ← (n73f_theorem108_a (-1) 1 (by decide) odd_one τ hτ).2,
    ← (n73f_theorem108_a _ _ (by decide) (by decide) τ hτ).2]
  rw [show n60f_ev 1 (-1) 1 = star' (n60f_ev 1 (2 * ((0 : ℕ) : ℤ) + 1)
    (2 * ((0 : ℕ) : ℤ) + 1)) by simp [n60f_ev, star', neg_div], n60f_Uh_star]

lemma n73f_sum2 (α : ℤ) (τ : ℂ) :
    (∑ i : Fin (1 + 1), ∑ t : Fin 1,
      (Real.cos (π * (α : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) : ℂ) *
        Real.cos (π * ((1 : ℤ) : ℝ) * (2 * ((t : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1))) *
        n60f_u 1 (n60f_ev 1 (2 * ((i : ℕ) : ℤ) + 1) (2 * ((t : ℕ) : ℤ) + 1)) τ) =
      (Real.cos (π * (α : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) : ℂ) *
        Real.cos (π * ((1 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1))) *
        n60f_u 1 (n60f_ev 1 (2 * ((0 : ℕ) : ℤ) + 1) (2 * ((0 : ℕ) : ℤ) + 1)) τ +
      (Real.cos (π * (α : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 3))) : ℂ) *
        Real.cos (π * ((1 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1))) *
        n60f_u 1 (n60f_ev 1 (2 * ((1 : ℕ) : ℤ) + 1) (2 * ((0 : ℕ) : ℤ) + 1)) τ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_one,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.succ_zero_eq_one, add_zero]
  rfl

/-- **Theorem 98** of v95: `U = (u₁, u₃)ᵀ` satisfies `U(τ + 1) = diag(e(11/60), e(59/60))·U(τ)` and
`U(−1/τ) = N·U(τ)`, `N = (2/√5)·[−s₂, s₁; s₁, s₂]`, `s_j = sin(jπ/5)`.

Scope: `u₁`, `u₃` are the `K₀`-series of Lemma P74 (ii) (`n60f_u1`, `n60f_u3`, i.e. Zwegers'
`Φ_{a,b}` for `a = (3/10, 1/6)`, `(−1/10, 1/6)`); the `T`-relation for all `τ`, the `S`-relation for
`Im τ > 0`. The quoted inputs of the text, formula (S) and `Φ̂ = Φ`, are proved
(`MockTheta.ZwegersS.Phihat_S`, `n73f_theorem108_a`); this is Theorem 108 (b) at `k = 1`.

[formalises: v95 Theorem 98] -/
theorem n73f_theorem98 :
    (∀ τ : ℂ, n60f_u1 (τ + 1) = cexp (2 * π * I * (11 / 60 : ℝ)) * n60f_u1 τ ∧
      n60f_u3 (τ + 1) = cexp (2 * π * I * (59 / 60 : ℝ)) * n60f_u3 τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n60f_u1 (-1 / τ) = 2 / (√5 : ℝ) * (-Real.sin (2 * π / 5) * n60f_u1 τ +
        Real.sin (π / 5) * n60f_u3 τ) ∧
      n60f_u3 (-1 / τ) = 2 / (√5 : ℝ) * (Real.sin (π / 5) * n60f_u1 τ +
        Real.sin (2 * π / 5) * n60f_u3 τ)) := by
  refine ⟨fun τ ↦ ⟨n60f_u_T n60f_Q1_int τ, n60f_u_T n60f_Q3_int τ⟩, fun τ hτ ↦ ?_⟩
  have hu1 : n60f_u 1 (n60f_ev 1 (2 * ((1 : ℕ) : ℤ) + 1) (2 * ((0 : ℕ) : ℤ) + 1)) τ =
      n60f_u1 τ := by rw [n60f_u1]; norm_num
  have h3 := n73f_u3_eq τ hτ
  refine ⟨?_, ?_⟩
  · rw [n60f_u1, n73f_u_S 3 1 (by decide) odd_one τ hτ, n73f_sum2 3]
    rw [hu1, h3, n73f_cos_3, n73f_cos_9, n73f_cos_6]
    simp only [ofReal_neg]
    linear_combination (n73f_const * (-((Real.sin (2 * π / 5) : ℂ)) * n60f_u1 τ +
      (Real.sin (π / 5) : ℂ) * n60f_u3 τ))
  · rw [n60f_u3, n73f_u_S (-1) 1 (by decide) odd_one τ hτ, n73f_sum2 (-1)]
    rw [hu1, h3, n73f_cos_m1, n73f_cos_m3, n73f_cos_6]
    linear_combination (n73f_const * ((Real.sin (π / 5) : ℂ) * n60f_u1 τ +
      (Real.sin (2 * π / 5) : ℂ) * n60f_u3 τ))

end MockTheta.N73

end
