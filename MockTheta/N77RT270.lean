module

public import QSeries.HolProj.Sturm
public import QSeries.ClassNumber.ZagierHat
public import QSeries.ClassNumber.BetaErfc
public import MockTheta.N72Step3
public import MockTheta.N72T270
import Mathlib.Tactic

/-!
# v247 Theorem 270: `3c_D(F₁₀)` is a coefficient of the holomorphic projection of `G₁₀`

`G₁₀(τ) = ½θ₂(20τ)·Ĥ(2τ)` with `½θ₂(20τ) = Σ_{j≥1 odd} q^{5j²}` (`n77_rr_th`) and Zagier's
`Ĥ = QSeries.ClassNumber.zagierHat`. With Sturm's weight-`2` formula
`c_D(π_hol G) = 4πD ∫₀^∞ a_D(v)e^{−2πDv} dv`, `a_D(v) = ∫₀¹ G(u + iv)e^{−2πiDu} du`
(`QSeries.HolProj.holProjCoeff`), `n77_rr_T270_coeff` proves for every `D ≡ 3 (mod 8)`:
`3c_D(π_hol G₁₀) = Σ_{j odd, 5j² < D} 3H((D − 5j²)/2) + Σ_{𝓟(D)} (5j − 3m)/2` (`N25.n25_F10 D`).

The proof: `G₁₀(u + iv) = Σ_i c_i(v)e^{2πiN_iu}`, absolutely convergent, over the pairs
`(j, n)` of the holomorphic part (`N = 5j² + 2n`, `c = H(n)e^{−2πNv}`) and `(j, x)` of the
non-holomorphic part (`N = 5j² − 2x²`, `c = β(8πx²v)/(16π√(2v))·e^{−2πNv}`); so
`a_D(v)` is the sum of the `c_i(v)` with `N_i = D` (`QSeries.HolProj.fourierCoeffAt_tsum`); the
`v`-integral is taken term by term; the holomorphic terms give `H((D − 5j²)/2)` and the
non-holomorphic ones the Pell sum of `N72.n72_step3_T270` (over `j > 0`, half of it).
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Set Finset QSeries.HolProj QSeries.ClassNumber

namespace MockTheta.N77

open MockTheta.N25 MockTheta.N72 MockTheta.Z4

/-! ### The form `G₁₀` -/

/-- The terms `q^{5(2k+1)²}` of `½θ₂(20τ)`. -/
def n77_rr_thTerm (τ : ℂ) (k : ℕ) : ℂ := cexp (2 * π * I * τ * ((5 * (2 * k + 1) ^ 2 : ℕ) : ℂ))

/-- `½θ₂(20τ) = Σ_{j≥1 odd} q^{5j²}`. -/
def n77_rr_th (τ : ℂ) : ℂ := ∑' k : ℕ, n77_rr_thTerm τ k

/-- `G₁₀(τ) = ½θ₂(20τ)·Ĥ(2τ)`. -/
def n77_rr_G10 (τ : ℂ) : ℂ := n77_rr_th τ * zagierHat (2 * τ)

/-- The index set: holomorphic pairs `(k, n)` and non-holomorphic pairs `(k, x)`, `j = 2k + 1`. -/
abbrev n77_rr_Idx := (ℕ × ℕ) ⊕ (ℕ × ℤ)

/-- The exponents `N = 5j² + 2n` and `N = 5j² − 2x²`. -/
def n77_rr_N : n77_rr_Idx → ℤ
  | Sum.inl p => 5 * (2 * p.1 + 1) ^ 2 + 2 * p.2
  | Sum.inr p => 5 * (2 * p.1 + 1) ^ 2 - 2 * p.2 ^ 2

/-- The coefficient of the holomorphic pair without the exponential: `H(n)`; of the
non-holomorphic pair: `β(8πx²v)/(16π√(2v))`. -/
def n77_rr_a (v : ℝ) : n77_rr_Idx → ℂ
  | Sum.inl p => (hurwitzH p.2 : ℂ)
  | Sum.inr p => ((betaZ (8 * π * (p.2 : ℝ) ^ 2 * v) / (16 * π * √(2 * v)) : ℝ) : ℂ)

/-- `c_i(v) = a_i(v)e^{−2πN_iv}`. -/
def n77_rr_t270c (v : ℝ) (i : n77_rr_Idx) : ℂ :=
  n77_rr_a v i * (Real.exp (-(2 * π * (n77_rr_N i : ℝ) * v)) : ℂ)

lemma n77_rr_cexp_split (u v A : ℝ) :
    cexp (2 * π * I * ((u : ℂ) + v * I) * A) =
      (Real.exp (-(2 * π * A * v)) : ℂ) * cexp (2 * π * I * A * u) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * π * A * v : ℂ) * I_mul_I

lemma n77_rr_term_inl (u v : ℝ) (k n : ℕ) :
    n77_rr_thTerm ((u : ℂ) + v * I) k *
        ((hurwitzH n : ℂ) * cexp (2 * π * I * (2 * ((u : ℂ) + v * I)) * n)) =
      n77_rr_t270c v (Sum.inl (k, n)) *
        cexp (2 * π * I * ((n77_rr_N (Sum.inl (k, n)) : ℤ) : ℂ) * u) := by
  simp only [n77_rr_thTerm, n77_rr_t270c, n77_rr_a, n77_rr_N]
  have e := n77_rr_cexp_split u v ((5 * (2 * k + 1) ^ 2 + 2 * n : ℕ) : ℝ)
  have e2 : cexp (2 * π * I * ((u : ℂ) + v * I) * ((5 * (2 * k + 1) ^ 2 : ℕ) : ℂ)) *
      cexp (2 * π * I * (2 * ((u : ℂ) + v * I)) * n) =
      cexp (2 * π * I * ((u : ℂ) + v * I) * (((5 * (2 * k + 1) ^ 2 + 2 * n : ℕ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  push_cast at e e2 ⊢
  linear_combination (hurwitzH n : ℂ) * e2 + (hurwitzH n : ℂ) * e

lemma n77_rr_term_inr (u v : ℝ) (k : ℕ) (x : ℤ) :
    n77_rr_thTerm ((u : ℂ) + v * I) k * zagierNonHolTerm (2 * ((u : ℂ) + v * I)) x =
      n77_rr_t270c v (Sum.inr (k, x)) *
        cexp (2 * π * I * ((n77_rr_N (Sum.inr (k, x)) : ℤ) : ℂ) * u) := by
  have him : (2 * ((u : ℂ) + v * I)).im = 2 * v := by simp
  simp only [n77_rr_thTerm, n77_rr_t270c, n77_rr_a, n77_rr_N, zagierNonHolTerm, him]
  have e := n77_rr_cexp_split u v (((5 * (2 * k + 1) ^ 2 : ℕ) : ℝ) - 2 * (x : ℝ) ^ 2)
  have e2 : cexp (2 * π * I * ((u : ℂ) + v * I) * ((5 * (2 * k + 1) ^ 2 : ℕ) : ℂ)) *
      cexp (-(2 * π * I * (2 * ((u : ℂ) + v * I)) * (x : ℂ) ^ 2)) =
      cexp (2 * π * I * ((u : ℂ) + v * I) *
        ((((5 * (2 * k + 1) ^ 2 : ℕ) : ℝ) - 2 * (x : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show 4 * π * (x : ℝ) ^ 2 * (2 * v) = 8 * π * (x : ℝ) ^ 2 * v by ring]
  set B : ℂ := ((betaZ (8 * π * (x : ℝ) ^ 2 * v) / (16 * π * √(2 * v)) : ℝ) : ℂ)
  push_cast at e e2 ⊢
  linear_combination B * e2 + B * e

lemma n77_rr_norm_thTerm (τ : ℂ) (k : ℕ) :
    ‖n77_rr_thTerm τ k‖ = Real.exp (-(2 * π * τ.im * ((5 * (2 * k + 1) ^ 2 : ℕ) : ℝ))) := by
  rw [n77_rr_thTerm, Complex.norm_exp, show ((5 * (2 * k + 1) ^ 2 : ℕ) : ℂ) =
    (((5 * (2 * k + 1) ^ 2 : ℕ) : ℝ) : ℂ) by norm_cast]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

lemma n77_rr_summable_th {τ : ℂ} (hτ : 0 < τ.im) : Summable fun k ↦ ‖n77_rr_thTerm τ k‖ := by
  set r := Real.exp (-(2 * π * τ.im))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith [pi_pos])
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [n77_rr_norm_thTerm, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hk : (k : ℝ) ≤ ((5 * (2 * k + 1) ^ 2 : ℕ) : ℝ) := by
    have : k ≤ 5 * (2 * k + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have h0 : 0 ≤ 2 * π * τ.im := by positivity
  nlinarith

/-- The summands of `G₁₀(u + iv)`. -/
def n77_rr_g (u v : ℝ) (i : n77_rr_Idx) : ℂ :=
  n77_rr_t270c v i * cexp (2 * π * I * ((n77_rr_N i : ℤ) : ℂ) * u)

lemma n77_rr_summable_inl (u : ℝ) {v : ℝ} (hv : 0 < v) :
    Summable fun p : ℕ × ℕ ↦ ‖n77_rr_g u v (Sum.inl p)‖ := by
  have h2 : 0 < (2 * ((u : ℂ) + v * I)).im := by simp [hv]
  refine ((n77_rr_summable_th (τ := (u : ℂ) + v * I) (by simp [hv])).mul_norm
    (summable_norm_zagierHol h2)).congr fun p ↦ ?_
  rw [n77_rr_g, ← n77_rr_term_inl]

lemma n77_rr_summable_inr (u : ℝ) {v : ℝ} (hv : 0 < v) :
    Summable fun p : ℕ × ℤ ↦ ‖n77_rr_g u v (Sum.inr p)‖ := by
  have h2 : 0 < (2 * ((u : ℂ) + v * I)).im := by simp [hv]
  refine ((n77_rr_summable_th (τ := (u : ℂ) + v * I) (by simp [hv])).mul_norm
    (summable_norm_zagierNonHol h2)).congr fun p ↦ ?_
  rw [n77_rr_g, ← n77_rr_term_inr]

lemma n77_rr_norm_g (u v : ℝ) (i : n77_rr_Idx) : ‖n77_rr_g u v i‖ = ‖n77_rr_t270c v i‖ := by
  rw [n77_rr_g, norm_mul,
    show 2 * π * I * ((n77_rr_N i : ℤ) : ℂ) * u = ((2 * π * (n77_rr_N i : ℤ) * u : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma n77_rr_t270_summable_c {v : ℝ} (hv : 0 < v) : Summable fun i ↦ ‖n77_rr_t270c v i‖ := by
  refine Summable.sum _ ?_ ?_
  · exact (n77_rr_summable_inl 0 hv).congr fun p ↦ by simp [n77_rr_norm_g]
  · exact (n77_rr_summable_inr 0 hv).congr fun p ↦ by simp [n77_rr_norm_g]

/-- **The expansion** `G₁₀(u + iv) = Σ_i c_i(v)e^{2πiN_iu}` for `v > 0`. -/
theorem n77_rr_G10_expand {v : ℝ} (hv : 0 < v) (u : ℝ) :
    n77_rr_G10 ((u : ℂ) + v * I) =
      ∑' i, n77_rr_t270c v i * cexp (2 * π * I * ((n77_rr_N i : ℤ) : ℂ) * u) := by
  have h2 : 0 < (2 * ((u : ℂ) + v * I)).im := by simp [hv]
  have hth := n77_rr_summable_th (τ := (u : ℂ) + v * I) (by simp [hv])
  change _ = ∑' i, n77_rr_g u v i
  rw [Summable.tsum_sum (f := n77_rr_g u v) (n77_rr_summable_inl u hv).of_norm
    (n77_rr_summable_inr u hv).of_norm]
  unfold n77_rr_G10 zagierHat n77_rr_th zagierHol zagierNonHol
  rw [mul_add, tsum_mul_tsum_of_summable_norm hth (summable_norm_zagierHol h2),
    tsum_mul_tsum_of_summable_norm hth (summable_norm_zagierNonHol h2)]
  congr 1
  · exact tsum_congr fun p ↦ by rw [n77_rr_g, n77_rr_term_inl]
  · exact tsum_congr fun p ↦ by rw [n77_rr_g, n77_rr_term_inr]

/-- **The Fourier coefficients of `G₁₀`**: `a_D(v) = Σ_{N_i = D} c_i(v)` for `v > 0`. -/
theorem n77_rr_fourier {v : ℝ} (hv : 0 < v) (D : ℤ) :
    fourierCoeffAt n77_rr_G10 D v = ∑' i, if n77_rr_N i = D then n77_rr_t270c v i else 0 :=
  fourierCoeffAt_tsum (n77_rr_t270_summable_c hv) n77_rr_N D (n77_rr_G10_expand hv)

/-! ### The `v`-integral -/

/-- `e^{−2πDv}`. -/
def n77_rr_e (D : ℕ) (v : ℝ) : ℝ := Real.exp (-(2 * π * D * v))

/-- The terms `[N_i = D]·a_i(v)e^{−2πDv}·e^{−2πDv}` of `a_D(v)e^{−2πDv}`. -/
def n77_rr_F (D : ℕ) (i : n77_rr_Idx) (v : ℝ) : ℂ :=
  if n77_rr_N i = D then n77_rr_a v i * (n77_rr_e D v : ℂ) * (n77_rr_e D v : ℂ) else 0

lemma n77_rr_fourier_mul (D : ℕ) {v : ℝ} (hv : 0 < v) :
    fourierCoeffAt n77_rr_G10 D v * (Real.exp (-(2 * π * D * v)) : ℂ) =
      ∑' i, n77_rr_F D i v := by
  rw [n77_rr_fourier hv, ← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  unfold n77_rr_F
  split_ifs with h
  · rw [n77_rr_t270c, n77_rr_e, show ((n77_rr_N i : ℤ) : ℝ) = (D : ℝ) by exact_mod_cast h]
  · simp

/-- `e^{−2πDv}·e^{−2πDv} = e^{(−4πD)v}`. -/
lemma n77_rr_e_sq (D : ℕ) (v : ℝ) :
    n77_rr_e D v * n77_rr_e D v = Real.exp ((-(4 * π * D)) * v) := by
  rw [n77_rr_e, ← Real.exp_add]; congr 1; ring

lemma n77_rr_int_e {D : ℕ} (hD : 0 < D) :
    IntegrableOn (fun v ↦ n77_rr_e D v * n77_rr_e D v) (Ioi 0) ∧
      4 * π * D * ∫ v in Ioi (0 : ℝ), n77_rr_e D v * n77_rr_e D v = 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hneg : -(4 * π * D) < 0 := by nlinarith [pi_pos]
  simp_rw [n77_rr_e_sq]
  refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
  rw [integral_exp_mul_Ioi hneg 0]
  field_simp
  simp

/-- `∫₀^∞ v^{−1/2}β(8πx²v)e^{−4πDv} dv` (the integral of `N72.n72_step3_T270`). -/
def n77_rr_J (D : ℕ) (x : ℤ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * QSeries.HolProj.betaInt (8 * π * (x : ℝ) ^ 2 * v) *
    Real.exp (-(4 * π * D * v))

/-- The real non-holomorphic integrand `β(8πx²v)/(16π√(2v))·e^{−2πDv}·e^{−2πDv}`. -/
def n77_rr_phi (D : ℕ) (x : ℤ) (v : ℝ) : ℝ :=
  betaZ (8 * π * (x : ℝ) ^ 2 * v) / (16 * π * √(2 * v)) * n77_rr_e D v * n77_rr_e D v

lemma n77_rr_phi_eq (D : ℕ) (x : ℤ) {v : ℝ} (hv : 0 < v) :
    n77_rr_phi D x v = 1 / (16 * π * √2) * (v ^ (-(1 / 2 : ℝ)) *
      QSeries.HolProj.betaInt (8 * π * (x : ℝ) ^ 2 * v) * Real.exp (-(4 * π * D * v))) := by
  rw [n77_rr_phi, mul_assoc _ (n77_rr_e D v), n77_rr_e_sq, betaInt_eq_betaZ,
    Real.sqrt_mul (by norm_num), Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
  have h2 : 0 < √2 := by positivity
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  rw [show -(4 * π * D) * v = -(4 * π * D * v) by ring]
  field_simp

lemma n77_rr_phi_int {D : ℕ} (hD : 0 < D) (x : ℤ) :
    IntegrableOn (n77_rr_phi D x) (Ioi 0) ∧
      4 * π * D * ∫ v in Ioi (0 : ℝ), n77_rr_phi D x v = (D : ℝ) / (4 * √2) * n77_rr_J D x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hI := (QSeries.HolProj.integrableOn_rpow_betaInt_exp (a := 8 * π * (x : ℝ) ^ 2)
    (b := 4 * π * D) (by positivity) (by positivity)).const_mul (1 / (16 * π * √2))
  have heq : EqOn (n77_rr_phi D x) (fun v ↦ 1 / (16 * π * √2) * (v ^ (-(1 / 2 : ℝ)) *
      QSeries.HolProj.betaInt (8 * π * (x : ℝ) ^ 2 * v) * Real.exp (-(4 * π * D * v)))) (Ioi 0) :=
    fun v hv ↦ n77_rr_phi_eq D x hv
  refine ⟨IntegrableOn.congr_fun (μ := volume) hI heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, n77_rr_J]
  have h2 : 0 < √2 := by positivity
  field_simp
  ring

lemma n77_rr_phi_nonneg (D : ℕ) (x : ℤ) {v : ℝ} (hv : 0 < v) : 0 ≤ n77_rr_phi D x v := by
  unfold n77_rr_phi n77_rr_e
  have : 0 ≤ betaZ (8 * π * (x : ℝ) ^ 2 * v) := by
    rw [← betaInt_eq_betaZ]; exact QSeries.HolProj.betaInt_nonneg _
  positivity

/-- The values: `H(n)` resp. `(D/(4√2))J(x)` when `N_i = D`, else `0`. -/
def n77_rr_val (D : ℕ) : n77_rr_Idx → ℂ
  | Sum.inl p => if n77_rr_N (Sum.inl p) = D then (hurwitzH p.2 : ℂ) else 0
  | Sum.inr p => if n77_rr_N (Sum.inr p) = D then (((D : ℝ) / (4 * √2) * n77_rr_J D p.2 : ℝ) : ℂ)
      else 0

lemma n77_rr_F_int {D : ℕ} (hD : 0 < D) (i : n77_rr_Idx) :
    IntegrableOn (n77_rr_F D i) (Ioi 0) ∧
      4 * π * D * ∫ v in Ioi (0 : ℝ), n77_rr_F D i v = n77_rr_val D i ∧
      4 * π * D * ∫ v in Ioi (0 : ℝ), ‖n77_rr_F D i v‖ = ‖n77_rr_val D i‖ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨he1, he2⟩ := n77_rr_int_e hD
  rcases i with ⟨k, n⟩ | ⟨k, x⟩
  · by_cases h : n77_rr_N (Sum.inl (k, n)) = D
    · have hF : n77_rr_F D (Sum.inl (k, n)) = fun v ↦
          (hurwitzH n : ℂ) * ((n77_rr_e D v * n77_rr_e D v : ℝ) : ℂ) := by
        funext v; simp only [n77_rr_F, h, ite_true, n77_rr_a]; push_cast; ring
      simp only [hF, n77_rr_val, h, ite_true]
      refine ⟨(he1.ofReal).const_mul _, ?_, ?_⟩
      · rw [integral_const_mul, integral_complex_ofReal,
          show (4 * π * D : ℂ) * ((hurwitzH n : ℂ) * ((∫ v in Ioi (0 : ℝ),
            n77_rr_e D v * n77_rr_e D v : ℝ) : ℂ)) = (hurwitzH n : ℂ) *
              ((4 * π * D * ∫ v in Ioi (0 : ℝ), n77_rr_e D v * n77_rr_e D v : ℝ) : ℂ) by
            push_cast; ring, he2]
        simp
      · have hpos : ∀ v, ‖(hurwitzH n : ℂ) * ((n77_rr_e D v * n77_rr_e D v : ℝ) : ℂ)‖ =
            ‖(hurwitzH n : ℂ)‖ * (n77_rr_e D v * n77_rr_e D v) := fun v ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold n77_rr_e; positivity)]
        simp_rw [hpos]
        rw [integral_const_mul, show 4 * π * D * (‖(hurwitzH n : ℂ)‖ *
          ∫ v in Ioi (0 : ℝ), n77_rr_e D v * n77_rr_e D v) = ‖(hurwitzH n : ℂ)‖ *
            (4 * π * D * ∫ v in Ioi (0 : ℝ), n77_rr_e D v * n77_rr_e D v) by ring, he2, mul_one]
    · have hF : n77_rr_F D (Sum.inl (k, n)) = fun _ ↦ 0 := by
        funext v; simp [n77_rr_F, h]
      simp [hF, n77_rr_val, h]
  · obtain ⟨hp1, hp2⟩ := n77_rr_phi_int hD x
    by_cases h : n77_rr_N (Sum.inr (k, x)) = D
    · have hF : n77_rr_F D (Sum.inr (k, x)) = fun v ↦ ((n77_rr_phi D x v : ℝ) : ℂ) := by
        funext v; simp only [n77_rr_F, h, ite_true, n77_rr_a, n77_rr_phi]; push_cast; ring
      simp only [hF, n77_rr_val, h, ite_true]
      refine ⟨hp1.ofReal, ?_, ?_⟩
      · rw [integral_complex_ofReal, ← hp2]; push_cast; ring
      · have hn : ∫ v in Ioi (0 : ℝ), ‖((n77_rr_phi D x v : ℝ) : ℂ)‖ =
            ∫ v in Ioi (0 : ℝ), n77_rr_phi D x v := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (n77_rr_phi_nonneg D x hv)]
        rw [hn, hp2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        rw [← hp2]
        exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
          fun v hv ↦ n77_rr_phi_nonneg D x hv)
    · have hF : n77_rr_F D (Sum.inr (k, x)) = fun _ ↦ 0 := by
        funext v; simp [n77_rr_F, h]
      simp [hF, n77_rr_val, h]

/-! ### The Pell sum over `j > 0` -/

/-- The family of `N72.n72_step3_T270`: `[5j² − 2x² = D]·(D/(4√2))·J(x)` on `ℤ²`. -/
def n77_rr_gT (D : ℕ) : ℤ × ℤ → ℝ :=
  (n72_T D).indicator fun p ↦ (D : ℝ) / (4 * √2) * n77_rr_J D p.2

lemma n77_rr_hasSum_gT {D : ℕ} (h8 : D % 8 = 3) :
    HasSum (n77_rr_gT D) (2 / 3 * (n25_e_F10non D : ℝ)) := n72_step3_T270 h8

lemma n77_rr_gT_nonneg (D : ℕ) (p : ℤ × ℤ) : 0 ≤ n77_rr_gT D p := by
  unfold n77_rr_gT
  refine Set.indicator_nonneg (fun p _ ↦ mul_nonneg (by positivity) ?_) p
  refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
  have := QSeries.HolProj.betaInt_nonneg (8 * π * (p.2 : ℝ) ^ 2 * v)
  have : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hv) _
  positivity

lemma n77_rr_odd_of_mem {D : ℕ} (h8 : D % 8 = 3) {p : ℤ × ℤ} (hp : p ∈ n72_T D) :
    p.1 % 2 = 1 := by
  simp only [n72_T, Set.mem_ofPred_eq] at hp
  rcases Int.emod_two_eq_zero_or_one p.1 with h | h
  · exfalso
    obtain ⟨a, ha⟩ : ∃ a, p.1 = 2 * a := ⟨p.1 / 2, by omega⟩
    rw [ha] at hp
    have : (5 * (2 * a) ^ 2 - 2 * p.2 ^ 2 : ℤ) = 2 * (10 * a ^ 2 - p.2 ^ 2) := by ring
    rw [this] at hp
    omega
  · exact h

lemma n77_rr_gT_neg (D : ℕ) (j x : ℤ) : n77_rr_gT D (-j, x) = n77_rr_gT D (j, x) := by
  unfold n77_rr_gT
  simp only [Set.indicator, n72_T, Set.mem_ofPred_eq, neg_sq]
  split_ifs <;> simp_all

/-- The map `(k, x) ↦ (2k + 1, x)`. -/
def n77_rr_phi1 (p : ℕ × ℤ) : ℤ × ℤ := (2 * (p.1 : ℤ) + 1, p.2)

lemma n77_rr_phi1_inj : Function.Injective n77_rr_phi1 := by
  rintro ⟨k, x⟩ ⟨k', x'⟩ h
  simp only [n77_rr_phi1, Prod.mk.injEq] at h
  ext <;> simp <;> omega

/-- **Half of the Pell sum**: `Σ_{j>0} = ½Σ_{j∈ℤ}`. -/
lemma n77_rr_hasSum_half {D : ℕ} (h8 : D % 8 = 3) :
    HasSum (n77_rr_gT D ∘ n77_rr_phi1) (1 / 3 * (n25_e_F10non D : ℝ)) := by
  have hS := n77_rr_hasSum_gT h8
  set Ψ : (ℕ × ℤ) ⊕ (ℕ × ℤ) → ℤ × ℤ := fun i ↦ match i with
    | Sum.inl p => (2 * (p.1 : ℤ) + 1, p.2)
    | Sum.inr p => (-(2 * (p.1 : ℤ) + 1), p.2) with hΨ
  have hinj : Function.Injective Ψ := by
    rintro (⟨k, x⟩ | ⟨k, x⟩) (⟨k', x'⟩ | ⟨k', x'⟩) h <;>
      simp only [hΨ, Prod.mk.injEq] at h <;> first
        | (congr 1; ext <;> simp <;> omega)
        | omega
  have hsupp : ∀ p, p ∉ Set.range Ψ → n77_rr_gT D p = 0 := by
    intro p hp
    by_contra hne
    have hmem : p ∈ n72_T D := by
      by_contra hn; exact hne (by simp [n77_rr_gT, hn])
    have hodd := n77_rr_odd_of_mem h8 hmem
    rcases le_or_gt 0 p.1 with h0 | h0
    · exact hp ⟨Sum.inl ((p.1 / 2).toNat, p.2), by
        simp only [hΨ]; (ext <;> simp); omega⟩
    · exact hp ⟨Sum.inr (((-p.1) / 2).toNat, p.2), by
        simp only [hΨ]; (ext <;> simp); omega⟩
  have hT : Summable (n77_rr_gT D ∘ n77_rr_phi1) :=
    hS.summable.comp_injective n77_rr_phi1_inj
  have h1 : HasSum (n77_rr_gT D ∘ Ψ) (2 / 3 * (n25_e_F10non D : ℝ)) :=
    (hinj.hasSum_iff hsupp).2 hS
  have h2 : HasSum (n77_rr_gT D ∘ Ψ) (∑' p, (n77_rr_gT D ∘ n77_rr_phi1) p +
      ∑' p, (n77_rr_gT D ∘ n77_rr_phi1) p) := by
    refine HasSum.sum ?_ ?_
    · exact hT.hasSum.congr_fun fun p ↦ rfl
    · refine hT.hasSum.congr_fun fun p ↦ ?_
      simp only [Function.comp_apply, hΨ, n77_rr_phi1]
      exact n77_rr_gT_neg D _ _
  have := h1.unique h2
  have e : ∑' p, (n77_rr_gT D ∘ n77_rr_phi1) p = 1 / 3 * (n25_e_F10non D : ℝ) := by linarith
  rw [← e]; exact hT.hasSum

/-! ### Assembly -/

lemma n77_rr_val_inr (D : ℕ) (p : ℕ × ℤ) :
    n77_rr_val D (Sum.inr p) = ((n77_rr_gT D (n77_rr_phi1 p) : ℝ) : ℂ) := by
  simp only [n77_rr_val, n77_rr_gT, n77_rr_phi1, n77_rr_N, Set.indicator, n72_T,
    Set.mem_ofPred_eq]
  split_ifs <;> simp_all

lemma n77_rr_N_inl_mem {D : ℕ} (h8 : D % 8 = 3) {k n : ℕ}
    (h : n77_rr_N (Sum.inl (k, n)) = D) :
    k < D + 1 ∧ 5 * (2 * k + 1) ^ 2 < D ∧ n = (D - 5 * (2 * k + 1) ^ 2) / 2 := by
  simp only [n77_rr_N] at h
  have h' : 5 * (2 * k + 1) ^ 2 + 2 * n = D := by exact_mod_cast h
  have hS : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  have hk : k ≤ (2 * k + 1) ^ 2 := by nlinarith
  rw [hS] at h' hk ⊢
  generalize k * k + k = K at *
  omega

lemma n77_rr_sum_inl {D : ℕ} (h8 : D % 8 = 3) :
    ∑' p : ℕ × ℕ, n77_rr_val D (Sum.inl p) = ((n25_e_F10hol D / 3 : ℚ) : ℂ) := by
  set s := ((range (D + 1)).filter fun k ↦ 5 * (2 * k + 1) ^ 2 < D).image
    fun k ↦ (k, (D - 5 * (2 * k + 1) ^ 2) / 2) with hs
  rw [tsum_eq_sum (s := s) fun p hp ↦ ?_]
  · rw [hs, sum_image (fun a _ b _ h ↦ by simpa using congrArg Prod.fst h)]
    have hval : ∀ k ∈ (range (D + 1)).filter (fun k ↦ 5 * (2 * k + 1) ^ 2 < D),
        n77_rr_val D (Sum.inl (k, (D - 5 * (2 * k + 1) ^ 2) / 2)) =
          (hurwitzH ((D - 5 * (2 * k + 1) ^ 2) / 2) : ℂ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hN : n77_rr_N (Sum.inl (k, (D - 5 * (2 * k + 1) ^ 2) / 2)) = D := by
        simp only [n77_rr_N]
        have hS : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        have : 5 * (2 * k + 1) ^ 2 + 2 * ((D - 5 * (2 * k + 1) ^ 2) / 2) = D := by
          rw [hS] at hk ⊢; generalize k * k + k = K at *; omega
        exact_mod_cast this
      simp [n77_rr_val, hN]
    rw [sum_congr rfl hval, n25_e_F10hol, Rat.cast_div, Rat.cast_sum, Finset.sum_div]
    refine Finset.sum_nbij' (fun k ↦ 2 * k + 1) (fun j ↦ j / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      exact ⟨by omega, by omega, hk.2⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj2 : 2 * (j / 2) + 1 = j := by omega
      rw [hj2]; exact ⟨by omega, hj.2.2⟩
    · intro k _; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hpos : 0 < (D - 5 * (2 * k + 1) ^ 2) / 2 := by
        have hS : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        rw [hS] at hk ⊢; generalize k * k + k = K at *; omega
      rw [n72_z4H3_eq_hurwitz hpos]
      push_cast; ring
  · by_contra hne
    have hN : n77_rr_N (Sum.inl p) = D := by
      by_contra h; exact hne (by simp [n77_rr_val, h])
    obtain ⟨k, n⟩ := p
    obtain ⟨h1, h2, h3⟩ := n77_rr_N_inl_mem h8 hN
    exact hp (by rw [hs, Finset.mem_image]; exact ⟨k, by simp [h1, h2], by rw [h3]⟩)

lemma n77_rr_summable_val {D : ℕ} (h8 : D % 8 = 3) : Summable fun i ↦ ‖n77_rr_val D i‖ := by
  refine Summable.sum _ ?_ ?_
  · refine summable_of_ne_finset_zero (s := range (D + 1) ×ˢ range (D + 1)) fun p hp ↦ ?_
    by_contra hne
    have hN : n77_rr_N (Sum.inl p) = D := by
      by_contra h; exact hne (by simp [n77_rr_val, h])
    obtain ⟨k, n⟩ := p
    obtain ⟨h1, h2, h3⟩ := n77_rr_N_inl_mem h8 hN
    exact hp (by simp only [Finset.mem_product, Finset.mem_range]; omega)
  · refine ((n77_rr_hasSum_gT h8).summable.comp_injective n77_rr_phi1_inj).congr fun p ↦ ?_
    simp only [Function.comp_apply, n77_rr_val_inr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (n77_rr_gT_nonneg D _)]

/-- **The coefficients of `π_hol(G₁₀)`**: for `D ≡ 3 (mod 8)`,
`3c_D(π_hol G₁₀) = 3·holProjCoeff G₁₀ D = n25_F10 D`. -/
theorem n77_rr_T270_coeff {D : ℕ} (h8 : D % 8 = 3) :
    3 * holProjCoeff n77_rr_G10 D = (n25_F10 D : ℂ) := by
  have hD : 0 < D := by omega
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hint : ∀ i, Integrable (n77_rr_F D i) (volume.restrict (Ioi 0)) :=
    fun i ↦ (n77_rr_F_int hD i).1
  have hsum : Summable fun i ↦ ∫ v, ‖n77_rr_F D i v‖ ∂(volume.restrict (Ioi 0)) := by
    refine ((n77_rr_summable_val h8).div_const (4 * π * D)).congr fun i ↦ ?_
    have := (n77_rr_F_int hD i).2.2
    field_simp
    linarith
  have hv : holProjCoeff n77_rr_G10 D = ∑' i, n77_rr_val D i := by
    unfold holProjCoeff
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ n77_rr_fourier_mul D hv),
      ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
    exact tsum_congr fun i ↦ (n77_rr_F_int hD i).2.1
  have hsv := (n77_rr_summable_val h8).of_norm
  rw [hv, Summable.tsum_sum (f := n77_rr_val D) (hsv.comp_injective Sum.inl_injective)
    (hsv.comp_injective Sum.inr_injective), n77_rr_sum_inl h8]
  simp_rw [n77_rr_val_inr]
  have hh := (n77_rr_hasSum_half h8).tsum_eq
  simp only [Function.comp_apply] at hh
  rw [← Complex.ofReal_tsum, hh, n25_F10]
  push_cast; ring

/-- **v247 Theorem 270** with `F₁₀ = π_hol(G₁₀)`, `G₁₀ = ½θ₂(20τ)Ĥ(2τ)`:
(1) for every `D ≡ 3 (mod 8)`, `3c_D(F₁₀) = Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2) +
Σ_{5j² − 2m² = D, j > 0 odd, 0 < 2m < 3j} (5j − 3m)/2` (`n25_F10 D`), an integer, and
`3c_D(F₁₀) ≡ 3H(D) (mod 2)`; (2) for `D ≡ 3 (mod 8)` with `(D/5) = +1` the statement of
`N41.n41_theorem270_two` (no Pell solution, the second sum vanishes, `nh₅(D)` even, and
`Σ 3H((D − 5j²)/2) ≡ H(D) + nh₅(D) (mod 2)`).

Scope: `c_D(F₁₀)` is Sturm's coefficient formula of the weight-`2` holomorphic projection,
`4πD ∫₀^∞ a_D(v)e^{−2πDv} dv` with `a_D(v) = ∫₀¹ G₁₀(u + iv)e^{−2πiDu} du`
(`QSeries.HolProj.holProjCoeff`; no regularisation is needed at `D ≡ 3 (mod 8)`), with
`Ĥ = zagierHat` and `½θ₂(20τ) = n77_rr_th`. Not formalised: that these coefficients form a
modular form in `M₂(Γ₀(80), χ₄₀)` (Zagier's modularity of `Ĥ`, Shimura's theta law and the
projection theorem); the congruence is proved without it (`N72.n72_T270`, exact identity and
valence instead of Sturm's theorem mod `2`).
[formalises: v247 Theorem 270 (1 and 2, with π_hol given by Sturm's formula)] -/
theorem n77_rr_theorem270 :
    (∀ D : ℕ, D % 8 = 3 → 3 * holProjCoeff n77_rr_G10 D = (n25_F10 D : ℂ) ∧
      ∃ a b : ℤ, 3 * holProjCoeff n77_rr_G10 D = a ∧ z4_H3 D = b ∧ a ≡ b [ZMOD 2]) ∧
    (∀ D : ℕ, D % 8 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
      (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
        (2 : ℤ) ∣ n25_nh5 D ∧
        ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2]) := by
  refine ⟨fun D h8 ↦ ?_, n72_theorem270.2⟩
  obtain ⟨a, b, ha, hb, hab⟩ := n72_T270 D h8
  refine ⟨n77_rr_T270_coeff h8, a, b, ?_, hb, hab⟩
  rw [n77_rr_T270_coeff h8, ha]; push_cast; rfl

end MockTheta.N77
