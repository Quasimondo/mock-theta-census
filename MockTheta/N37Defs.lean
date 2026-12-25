module

public import MockTheta.N34LMCont
public import MockTheta.N27DThm20
public import MockTheta.N33ERegion
public import QSeries.Analytic.RecurrenceSumW
import Mathlib.Tactic

/-!
# v34: the family `𝔉(z, y; q)`, the frame `𝐉(P)` and the matrix of state integrals `𝐒_y(P)`

Notation of v34 for `Im x > 0`: a point is `P = (a, c₀, x)`, `b = √x` (`z9_b x`), `q = e^{2πix}`
(`z9_Q x`), `p = e^{−πi/x}` (`n21_p x`), `z = e^{2πia}`, `y = −q·e^{2πic₀}` (`n34_l_yv x c₀`),
`a₁ = a − c₀`, `w̃ = e^{2πic₀/x}`, `T = e^{πi(2a−1)/x}`, `κ = c₀ + x/2`, `ζ₁ = e^{πia₁}`,
`ζ̃₁ = e^{πia₁/x}`, `p^{1/2} = e(−1/(4x))`.

* `n37_F z y q = 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y; q)ₙ`; it converges absolutely for `‖q‖ < 1`
  and is entire in `y` (`n37_F_summable`, `n37_F_diff`); `n37_F_eq_t`: it is `Σ_{n≥0} t_n`.
* `n37_frame x a c₀ = 𝐉(P) = [1, 𝔉(z), 𝔉(zq); 0, H(ζ₁), μH(ζ₁q^{1/2}); 0, H(−ζ₁),
  −μH(−ζ₁q^{1/2})]`, `μ = e^{−2πic₀}q^{−3/4}/ζ₁`, `H = H(·; q)` (`n21_H x`).
* `n37_SyG Jf x δ a c₀ = [1, Jf(a), Jf(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]` with
  `𝒾₀(a) = ν(a)I(a₁/b)`, `𝒾₁(a) = ν(a)I((a₁−1)/b)` for a function `Jf` in the place of `𝒥`;
  `n37_Sy x δ a c₀` is `𝐒_y` with `𝒥 = n34_mc_cJ` (the continuation of Proposition M (i) of
  v35), and `n37_Sy34 x δ a c₀` the matrix of v34 with `𝒥(a) = ν(a)·J(a₁/b; w̃)` on the line
  `e^{−iδ}ℝ` through `0`.
* `n37_R`, `n37_K`, `n37_Del`: the elementary matrices `R`, `K`, `Δ_y` of v34 §2.
* `n37_Sa`, `n37_Sc`: the coordinates `(a − ½)/x + ½`, `(c₀ + ½)/x + ½` of `S·P` (with `−1/x`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-! ### The family `𝔉(z, y; q)` -/

/-- `𝔉(z, y; q) = Σ_{n≥0} zⁿq^{n(n+1)/2}(y; q)ₙ`. -/
def n37_F (z y q : ℂ) : ℂ := ∑' n : ℕ, z ^ n * q ^ (n * (n + 1) / 2) * (y; q)_n

lemma n37_choose_le (n : ℕ) : n.choose 2 ≤ n * (n + 1) / 2 := by
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

lemma n37_two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

/-- The series `𝔉(z, y; q)` converges absolutely for `‖q‖ < 1`. -/
lemma n37_F_summable {q : ℂ} (hq : ‖q‖ < 1) (z y : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n * q ^ (n * (n + 1) / 2) * (y; q)_n‖ :=
  summable_norm_pow_mul_pow_mul hq z (e := fun n ↦ n * (n + 1) / 2) n37_choose_le
    (fun n ↦ norm_qPochhammer_le y hq n)

/-- `𝔉(z, y; q)` is entire in `y` for `‖q‖ < 1`. -/
lemma n37_F_diff {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : Differentiable ℂ fun y ↦ n37_F z y q := by
  intro y₀
  set R := ‖y₀‖ + 1
  have hball : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hy₀ : y₀ ∈ ball (0 : ℂ) R := by simp [R]
  have hd : DifferentiableOn ℂ (fun y ↦ n37_F z y q) (ball (0 : ℂ) R) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ ‖z ^ n * q ^ (n * (n + 1) / 2)‖ * Real.exp (R / (1 - ‖q‖)))
      ?_ (fun n ↦ ?_) hball (fun n y hy ↦ ?_)
    · have h := summable_norm_pow_mul_pow_mul hq z (e := fun n ↦ n * (n + 1) / 2)
        n37_choose_le (c := fun _ ↦ (1 : ℂ)) (C := 1) (fun _ ↦ by simp)
      simp only [mul_one] at h
      exact h.mul_right _
    · have : Differentiable ℂ fun y ↦ (y; q)_n := by
        induction n with
        | zero => simp [qPochhammer_zero]
        | succ n ih =>
          simp only [qPochhammer_succ']
          exact ih.mul (by fun_prop)
      exact ((differentiable_const _).mul this).differentiableOn
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_qPochhammer_le y hq n).trans (Real.exp_le_exp.2 ?_)
      have h1 : 0 < 1 - ‖q‖ := by linarith
      have h2 : ‖y‖ ≤ R := by
        have := mem_ball_zero_iff.1 hy; linarith
      exact div_le_div_of_nonneg_right h2 h1.le
  exact (hd.differentiableAt (hball.mem_nhds hy₀))

/-- `𝔉(z, y; q) = Σ_{n≥0} t_n` with `t_n = zⁿq^{n(n+1)/2}(y; q)ₙ` (`n34_l_t`). -/
lemma n37_F_eq_t (a c₀ : ℂ) (n : ℕ) :
    cexp (2 * π * I * a) ^ n * z9_Q x ^ (n * (n + 1) / 2) * (n34_l_yv x c₀; z9_Q x)_n =
      n34_l_t x a c₀ n := by
  have e1 : cexp (2 * π * I * a) ^ n = cexp (2 * π * I * a * n) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have e2 : z9_Q x ^ (n * (n + 1) / 2) = cexp (π * I * x * n * (n + 1)) := by
    rw [z9_Q, ← Complex.exp_nat_mul]
    congr 1
    have h := n37_two_mul_tri n
    have h' : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = n * (n + 1) := by
      exact_mod_cast (by omega : (n * (n + 1) / 2) * 2 = n * (n + 1))
    linear_combination (π * I * x) * h'
  rw [n34_l_t, e1, e2, n34_l_poch, if_pos (by positivity), ← Complex.exp_add]
  simp

/-! ### `I(u)` is entire in `u` -/

/-- `u ↦ I(u)` is entire. -/
lemma n37_I_diff (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    Differentiable ℂ fun u ↦ n21_I x δ u := by
  have hδ'' : δ < π / 2 - |arg (z9_b x)| := by rwa [abs_of_pos (z9_arg_b hx).1]
  obtain ⟨V, hV, hxV, hVim, hI, -, -⟩ := n33_upper hx hδ hδ''
  intro u
  have hm : ((x, u) : ℂ × ℂ) ∈ V ×ˢ (univ : Set ℂ) := ⟨hxV, mem_univ u⟩
  have h := hI.differentiableAt ((hV.prod isOpen_univ).mem_nhds hm)
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ n29_FI δ x u) u :=
    h.comp u ((differentiableAt_const x).prodMk differentiableAt_id)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  simp [n29_FI, hx]

/-! ### The frame, the matrix of state integrals, and the elementary matrices -/

/-- `ζ₁ = e^{πia₁}`, `a₁ = a − c₀`. -/
def n37_z1 (a c₀ : ℂ) : ℂ := cexp (π * I * (a - c₀))

/-- `μ = e^{−2πic₀}·q^{−3/4}/ζ₁`. -/
def n37_mu (x a c₀ : ℂ) : ℂ := cexp (-(2 * π * I * c₀)) * qOf (-(3 * x / 4)) * (n37_z1 a c₀)⁻¹

/-- The frame `𝐉(P) = [1, 𝔉(z), 𝔉(zq); 0, H(ζ₁), μH(ζ₁q^{1/2}); 0, H(−ζ₁), −μH(−ζ₁q^{1/2})]`. -/
def n37_frame (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x),
      n37_F (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀) (z9_Q x);
    0, n21_H x (n37_z1 a c₀), n37_mu x a c₀ * n21_H x (n37_z1 a c₀ * qOf (x / 2));
    0, n21_H x (-n37_z1 a c₀), -(n37_mu x a c₀ * n21_H x (-(n37_z1 a c₀ * qOf (x / 2))))]

/-- `𝒾₀(a) = ν(a)·I(a₁/b)`. -/
def n37_i0 (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : ℂ := n34_l_nu x a c₀ * n21_I x δ ((a - c₀) / z9_b x)

/-- `𝒾₁(a) = ν(a)·I((a₁ − 1)/b)`. -/
def n37_i1 (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : ℂ :=
  n34_l_nu x a c₀ * n21_I x δ ((a - c₀ - 1) / z9_b x)

/-- `[1, Jf(a), Jf(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]`. -/
def n37_SyG (Jf : ℂ → ℂ) (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, Jf a, Jf (a + x);
    0, n37_i0 x δ a c₀, n37_i0 x δ (a + x) c₀;
    0, n37_i1 x δ a c₀, n37_i1 x δ (a + x) c₀]

/-- `𝐒_y(P)` with `𝒥 = n34_mc_cJ`, the continuation of Proposition M (i) of v35. -/
def n37_Sy (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n37_SyG (fun a ↦ n34_mc_cJ x a c₀) x δ a c₀

/-- `𝒥(a) = ν(a)·J(a₁/b; w̃)` on the line `e^{−iδ}ℝ` through `0` (v34). -/
def n37_cJ34 (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : ℂ :=
  n34_l_nu x a c₀ * n33_m_Jup x c₀ δ 0 ((a - c₀) / z9_b x)

/-- `𝐒_y(P)` of v34, with `𝒥` on the line `e^{−iδ}ℝ` through `0`. -/
def n37_Sy34 (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n37_SyG (fun a ↦ n37_cJ34 x δ a c₀) x δ a c₀

/-- `w̃ = e^{2πic₀/x}`. -/
def n37_wt (x c₀ : ℂ) : ℂ := cexp (2 * π * I * c₀ / x)

/-- `T = e^{πi(2a − 1)/x}`. -/
def n37_T (x a : ℂ) : ℂ := cexp (π * I * (2 * a - 1) / x)

/-- `R = [1, 0, 0; 0, 0, −w̃; 0, w̃pT, 0]`. -/
def n37_R (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, -n37_wt x c₀; 0, n37_wt x c₀ * n21_p x * n37_T x a, 0]

/-- `k = −1/(2w̃p^{1/2}ζ̃₁)`, `ζ̃₁ = e^{πia₁/x}`. -/
def n37_k (x a c₀ : ℂ) : ℂ :=
  -(1 / (2 * n37_wt x c₀ * qOf (1 / 2 * (-1 / x) / 2) * cexp (π * I * (a - c₀) / x)))

/-- `K = [1, 0, 0; 0, k, −k; 0, k, k]`. -/
def n37_K (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, n37_k x a c₀, -n37_k x a c₀; 0, n37_k x a c₀, n37_k x a c₀]

/-- `δ_y = ν(a)·c·e^{−πia₁²/(2x)}`, `c` the constant of Theorem C of v12. -/
def n37_dely (x a c₀ : ℂ) : ℂ :=
  n34_l_nu x a c₀ * n21_c x * cexp (-(π * I * (a - c₀) ^ 2 / (2 * x)))

/-- `Δ_y = diag(1, δ_y, δ_y)`. -/
def n37_Del (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, n37_dely x a c₀, 0; 0, 0, n37_dely x a c₀]

/-- The `a`-coordinate `(a − ½)/x + ½` of `S·P`. -/
def n37_Sa (x a : ℂ) : ℂ := (a - 1 / 2) / x + 1 / 2

/-- The `c₀`-coordinate `(c₀ + ½)/x + ½` of `S·P`. -/
def n37_Sc (x c₀ : ℂ) : ℂ := (c₀ + 1 / 2) / x + 1 / 2

/-- `C_T = [1, 0, 0; 0, (1+i)/2, (1−i)/2; 0, (1−i)/2, (1+i)/2]` (Theorem 21 of v30). -/
def n37_CT : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (1 + I) / 2, (1 - I) / 2; 0, (1 - I) / 2, (1 + I) / 2]

end MockTheta.N37
