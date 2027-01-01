module

public import MockTheta.N73AThm34
public import MockTheta.N73AObsF1
import Mathlib.Tactic

/-!
# Theorem 35 (i) and (iii) of v53: the other sides of `χ₀, χ₁` and of `f₀, f₁`

Notation of v52, v53 and of `MockTheta.N73AThm34`: `𝔮 = e^{2πiu}`, `c(u) = e^{πi/4}u^{−1/2}`
(`eichlerC`), `κ = N60.n60a_kappa`, `𝒮J₀ = n26_p4_S * n26_p4_J0`,
`Θ^{AB} = (Θ_A, −Θ_B)ᵀ` (`n73a_ThetaAB`), `M` the kernel integrals (`N16.n16_M` above the axis,
continued to the cut plane as in `n73a_lemmaP6`), and

  `Ξ(u) = (𝔮^{71/120}·χ₁(𝔮), 𝔮^{−1/120}·(χ₀(𝔮) − 2))ᵀ` (`n73a_Xi`),
  `N_χ(u) = −(3/2)·M(u/2)` (`n73a_Nchi`; the form of (Q2) by Theorem 17 of v24),
  `h(w) = J₀·g^{AB}(2w)` (`n73a_hJ`), `k = −3√2·κ`.

* `n73a_hJ_hyp`: `h` satisfies the hypotheses of Proposition P7 with `ρ = 𝒮J₀`;
* `n73a_Nchi_below`, `n73a_Nchi_above`: `N_χ(u) = k·∫₀^{ω∞} h(w)(w + u)^{−1/2} dw` on the ray
  through `−u` below the axis and on the imaginary axis above it;
* `n73a_thm35_i`: **Theorem 35 (i)**: below the axis the law
  `G(u) = c(u)·𝒮J₀·G(−1/u) + N_χ(u)` has exactly one solution `Ξ°(u) = −(3/2)·J₀·Θ^{AB}(2u)
  = −(3/2)·(Θ_B(2u), Θ_A(2u))ᵀ`; above the axis, given the law (Q2) of `Ξ`,
  `Ξ − k·∫_{−ū}^{i∞} h(w)(w + u)^{−1/2} dw` satisfies the homogeneous law;
* `n73a_thm35_ii`, `n73a_thm35_iv`: (ii) (the definition of `F°`) and (iv) (consistency);
* `n73a_thm35_iii`: **Theorem 35 (iii)**: `f̂° = M + 2c₀·𝒮·F̂°` with `F̂° = −½Θ^{AB}(−1/x)` is
  `J₀·Θ^{AB}(4x) = (Θ_B(4x), Θ_A(4x))ᵀ` below the axis.
-/

@[expose] public section

open Complex Set MeasureTheory Matrix QSeries.Modular ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N16 MockTheta.N6

/-- `h(w) = J₀·g^{AB}(2w)` (v53 §3). -/
def n73a_hJ (w : ℂ) : Fin 2 → ℂ := n26_p4_J0 *ᵥ n73a_h w

/-- `Ξ(u) = (𝔮^{71/120}χ₁(𝔮), 𝔮^{−1/120}(χ₀(𝔮) − 2))ᵀ`, `𝔮 = e^{2πiu}`. -/
def n73a_Xi (u : ℂ) : Fin 2 → ℂ :=
  ![qOf (71 * u / 120) * n6_c101_chi1 (qOf u), qOf (-u / 120) * (n6_c101_chi0 (qOf u) - 2)]

/-- `N_χ(u) = −(3/2)·M(u/2)`, for a function `M` (the kernel integrals). -/
def n73a_Nchi (M : ℂ → Fin 2 → ℂ) (u : ℂ) : Fin 2 → ℂ := (-(3 / 2) : ℂ) • M (u / 2)

/-- `Ξ°(u) = −(3/2)·J₀·Θ^{AB}(2u) = −(3/2)·(Θ_B(2u), Θ_A(2u))ᵀ`. -/
def n73a_Xio (u : ℂ) : Fin 2 → ℂ := (-(3 / 2) : ℂ) • (n26_p4_J0 *ᵥ n73a_ThetaAB (2 * u))

/-- `k = −3√2·κ`. -/
def n73a_kchi : ℂ := -3 * ((√2 : ℝ) : ℂ) * n60a_kappa

theorem n73a_J0_S : n26_p4_J0 * n26_p4_S = -(n26_p4_S * n26_p4_J0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, n26_p4_S, n26_p4_J0]

/-- `h = J₀·g^{AB}(2w)` satisfies the hypotheses of Proposition P7 with `ρ = 𝒮J₀`. -/
theorem n73a_hJ_hyp : EichlerHyp n73a_hJ (n26_p4_S * n26_p4_J0) where
  holo := differentiableOn_mulVec n73a_h_hyp.holo
  law := fun w hw ↦ by
    unfold n73a_hJ
    rw [n73a_h_hyp.law w hw, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, n73a_rho, Matrix.mul_neg, ← Matrix.mul_assoc, n73a_J0_S,
      Matrix.neg_mul, neg_neg]
  decay := by
    obtain ⟨C, δ, hδ, hC⟩ := n73a_h_hyp.decay
    obtain ⟨K, hK, hKb⟩ := exists_mulVec_bound n26_p4_J0
    refine ⟨K * C, δ, hδ, fun w hw ↦ ?_⟩
    calc ‖n73a_hJ w‖ ≤ K * ‖n73a_h w‖ := hKb _
      _ ≤ K * (C * Real.exp (-δ * w.im)) := by gcongr; exact hC w hw
      _ = K * C * Real.exp (-δ * w.im) := by ring

theorem n73a_N_J0 {k u ω : ℂ}
    (hint : IntegrableOn (fun t : ℝ ↦ (ω * (ω * t + u) ^ (-(1 / 2 : ℂ))) • n73a_h (ω * t))
      (Ioi 0)) :
    eichlerN n73a_hJ k u ω = n26_p4_J0 *ᵥ eichlerN n73a_h k u ω := by
  unfold eichlerN n73a_hJ
  simp_rw [← Matrix.mulVec_smul]
  rw [integral_mulVec (ρ := n26_p4_J0) hint, Matrix.mulVec_smul]

theorem n73a_Q_J0 {k a u : ℂ}
    (hint : IntegrableOn (fun s : ℝ ↦ (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • n73a_h (a + I * s))
      (Ioi 0)) :
    eichlerQ n73a_hJ k a u = n26_p4_J0 *ᵥ eichlerQ n73a_h k a u := by
  unfold eichlerQ n73a_hJ
  simp_rw [← Matrix.mulVec_smul]
  rw [integral_mulVec (ρ := n26_p4_J0) hint, Matrix.mulVec_smul]

theorem n73a_eichlerN_k (h' : ℂ → Fin 2 → ℂ) (k u ω : ℂ) :
    eichlerN h' k u ω = k • eichlerN h' 1 u ω := by
  unfold eichlerN; rw [one_smul]

theorem n73a_eichlerQ_k (h' : ℂ → Fin 2 → ℂ) (k a u : ℂ) :
    eichlerQ h' k a u = k • eichlerQ h' 1 a u := by
  unfold eichlerQ; rw [one_smul]

/-- `M(u/2) = 2κ√2·J₀·P_h(u)` on the cut plane (Lemma P6 (ii)). -/
theorem n73a_M_half (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {u : ℂ} (hu : u ∈ slitPlane) :
    M (u / 2) = (2 * n60a_kappa * ((√2 : ℝ) : ℂ)) • (n26_p4_J0 *ᵥ eichlerP n73a_h 1 u) := by
  have hu2 : u / 2 ∈ slitPlane := by
    rcases hu with h | h
    · left; simp only [div_ofNat_re]; positivity
    · right; simpa using h
  rw [n73a_lemmaP6.2 M hM hMu (u / 2) hu2, n73a_Pi, show 4 * (u / 2) / 2 = u by ring,
    Matrix.mulVec_smul, smul_smul]

theorem n73a_kchi_eq : (-(3 / 2) : ℂ) * (2 * n60a_kappa * ((√2 : ℝ) : ℂ)) = n73a_kchi := by
  unfold n73a_kchi; ring

/-- `N_χ(u) = k·∫₀^{−u∞} h(w)(w + u)^{−1/2} dw` below the axis. -/
theorem n73a_Nchi_below (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {u : ℂ} (hu : u.im < 0) :
    n73a_Nchi M u = eichlerN n73a_hJ n73a_kchi u (-u) := by
  rw [n73a_Nchi, n73a_M_half M hM hMu (mem_slitPlane_of_im_ne hu.ne), eichlerP_of_im_neg _ hu,
    n73a_N_J0 (integrableOn_rayN n73a_h_hyp hu), smul_smul, n73a_kchi_eq,
    n73a_eichlerN_k n73a_h n73a_kchi, Matrix.mulVec_smul]

/-- `N_χ(u) = k·∫₀^{i∞} h(w)(w + u)^{−1/2} dw` above the axis. -/
theorem n73a_Nchi_above (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {u : ℂ} (hu : 0 < u.im) :
    n73a_Nchi M u = eichlerN n73a_hJ n73a_kchi u I := by
  have hint := integrableOn_rayI n73a_h_hyp one_pos hu
  simp only [ofReal_one, mul_one] at hint
  rw [n73a_Nchi, n73a_M_half M hM hMu (slitPlane_of_im_pos hu), eichlerP_of_im_nonneg _ hu.le,
    n73a_N_J0 hint, smul_smul, n73a_kchi_eq, n73a_eichlerN_k n73a_h n73a_kchi,
    Matrix.mulVec_smul]

/-- `k·∫_{−u}^{−u+i∞} h(w)(w + u)^{−1/2} dw = Ξ°(u)` below the axis. -/
theorem n73a_G_hJ {u : ℂ} (hu : u.im < 0) : eichlerQ n73a_hJ n73a_kchi (-u) u = n73a_Xio u := by
  have hint := integrableOn_vert n73a_h_hyp (a := -u) (u := u) (by simpa using hu) (by simp)
  rw [n73a_Q_J0 hint, n73a_eichlerQ_k, n73a_G_h hu, smul_smul, n73a_Xio, Matrix.mulVec_smul]
  congr 1
  have h120 : ((√120 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs : ((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ) = ((√120 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  unfold n73a_kchi n60a_kappa
  field_simp
  linear_combination (-(((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ))) * he - hs

/-- `Θ^{AB}(τ) = (𝔔^{1/120}A(𝔔), −𝔔^{49/120}B(𝔔))ᵀ`, `𝔔 = e^{−πiτ}`, termwise. -/
theorem n73a_ThetaAB_AB (τ : ℂ) :
    n73a_ThetaAB τ = ![qOf (-τ / 240) * n73a_falseA (qOf (-τ / 2)),
      -(qOf (-49 * τ / 240) * n73a_falseB (qOf (-τ / 2)))] := by
  have key : ∀ (n k c : ℕ), n ^ 2 = 120 * k + c →
      cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120)) = qOf (-(c : ℂ) * τ / 240) * qOf (-τ / 2) ^ k := by
    intro n k c h
    have hc : ((n : ℂ)) ^ 2 = 120 * k + c := by exact_mod_cast h
    rw [qOf, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add, hc]
    congr 1; ring
  ext i
  fin_cases i
  · simp only [n73a_ThetaAB, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, n73a_falseA]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [n26_p4_chiAB, Matrix.cons_val_zero]
    by_cases hA : n26_p4_chiA n = 0
    · rw [hA]; simp
    · obtain ⟨hsq, -⟩ := (n73a_chi1_A n).2 hA
      have hk : n ^ 2 = 120 * ((n ^ 2 - 1) / 120) + 1 := by omega
      rw [key n _ 1 hk]
      push_cast
      ring_nf
  · simp only [n73a_ThetaAB, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, n73a_falseB]
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [n26_p4_chiAB, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hB : n26_p4_chiB n = 0
    · rw [hB]; simp
    · obtain ⟨hsq, -⟩ := (n73a_chi7_B n).2 hB
      have hk : n ^ 2 = 120 * ((n ^ 2 - 49) / 120) + 49 := by omega
      rw [key n _ 49 hk]
      push_cast
      ring_nf

/-- **Theorem 35 (i)** of v53. Below the axis the continued law
`G(u) = c(u)·𝒮J₀·G(−1/u) + N_χ(u)` has the solution `Ξ°(u) = −(3/2)·J₀·Θ^{AB}(2u)`, and it is
the only one; `Ξ°(u) = −(3/2)·(𝔔^{49/120}B(𝔔), 𝔔^{1/120}A(𝔔))ᵀ`, `𝔔 = e^{−2πiu}`, that is
`(χ₀ − 2)° = −(3/2)A(𝔔)`, `χ₁° = −(3/2)𝔔B(𝔔)`. Above the axis, given the law (Q2) of
`Ξ = (𝔮^{71/120}χ₁(𝔮), 𝔮^{−1/120}(χ₀(𝔮) − 2))ᵀ`, the difference
`Ξ − k·∫_{−ū}^{i∞} h(w)(w + u)^{−1/2} dw` satisfies the homogeneous law.

Scope: `M` is any holomorphic function on the cut plane equal to `N16.n16_M` above the axis (the
kernel integrals; as in `n73a_lemmaP6`), `N_χ = −(3/2)·M(u/2)` (`n73a_Nchi`, the form of the
quoted law (Q2) by Theorem 17 of v24); (Q2) itself, the law of `Ξ` above the axis, is the
hypothesis of the last clause; `A`, `B` are the series `n73a_falseA`, `n73a_falseB`.
[formalises: v53 Theorem 35 (i)] -/
theorem n73a_thm35_i (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) :
    (∀ u : ℂ, u.im < 0 → n73a_Xio u =
      eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ n73a_Xio (-1 / u)) + n73a_Nchi M u) ∧
    (∀ G : ℂ → Fin 2 → ℂ, (∀ u : ℂ, u.im < 0 →
      G u = eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ G (-1 / u)) + n73a_Nchi M u) →
      ∀ u : ℂ, u.im < 0 → G u = n73a_Xio u) ∧
    (∀ u : ℂ, n73a_Xio u = (-(3 / 2) : ℂ) • ![qOf (-49 * (2 * u) / 240) *
      n73a_falseB (qOf (-u)), qOf (-(2 * u) / 240) * n73a_falseA (qOf (-u))]) ∧
    ((∀ u : ℂ, 0 < u.im → n73a_Xi u =
      eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ n73a_Xi (-1 / u)) + n73a_Nchi M u) →
      ∀ u : ℂ, 0 < u.im →
        n73a_Xi u - eichlerQ n73a_hJ n73a_kchi (-conj u) u =
          eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ (n73a_Xi (-1 / u) -
            eichlerQ n73a_hJ n73a_kchi (-conj (-1 / u)) (-1 / u)))) := by
  have P := n60_propP7 n73a_hJ_hyp n73a_kchi
  refine ⟨fun u hu ↦ ?_, fun G hG u hu ↦ ?_, fun u ↦ ?_, fun hQ u hu ↦ ?_⟩
  · have h := P.1.1 u hu
    rwa [n73a_G_hJ hu, n73a_G_hJ (im_neg_one_div_neg hu),
      ← n73a_Nchi_below M hM hMu hu] at h
  · rw [← n73a_G_hJ hu]
    refine P.1.2 n73a_SJ_sq G (fun v hv ↦ ?_) u hu
    rw [hG v hv, n73a_Nchi_below M hM hMu hv]
  · rw [n73a_Xio, n73a_ThetaAB_AB, show -(2 * u) / 2 = -u by ring]
    congr 1
    ext i
    fin_cases i <;> simp [n26_p4_J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine P.2.1.2.1 (n73a_Xi) u hu ?_
    rw [hQ u hu, n73a_Nchi_above M hM hMu hu]

/-- **Theorem 35 (iii)** of v53. Below the axis the formula of the family for `f₁`, `f₀`,
`f̂ = M + 2c₀·𝒮·F̂`, with `M` continued and `F̂` replaced by its other side
`F̂° = −½Θ^{AB}(−1/x)` (Theorem 35 (ii)), is `f̂°(x) = J₀·Θ^{AB}(4x) = (Θ_B(4x), Θ_A(4x))ᵀ`:
`f₀° = A(Q²)`, `f₁° = Q·B(Q²)`.

Scope: `M` as in `n73a_thm35_i`; `c₀(x) = eichlerC (2x)`; `F̂°` enters through its vector form
`−½Θ^{AB}(−1/x)` (the values of (ii) in the frame of Theorem 16); the final reading in `A`, `B`
is that of `n73a_ThetaAB_AB` at `4x`.
[formalises: v53 Theorem 35 (iii)] -/
theorem n73a_thm35_iii (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    M x + (2 * eichlerC (2 * x)) • (n26_p4_S *ᵥ (-(1 / 2 : ℂ)) • n73a_ThetaAB (-1 / x)) =
      n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x) := by
  have h := n73a_thm34 M hM hMu hx
  rw [Matrix.mulVec_smul, smul_smul]
  have e : (2 * eichlerC (2 * x)) * (-(1 / 2 : ℂ)) = -eichlerC (2 * x) := by ring
  rw [e, neg_smul, ← neg_neg (n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)), ← h, neg_add, neg_neg]

/-- **Theorem 35 (ii)** of v53 (a definition): with the other sides `(χ₀ − 2)° = −(3/2)A`,
`χ₁° = −(3/2)𝔔B` of (i) and `½A`, `−½B` of `φ₀(−𝔮)`, `φ₁(−𝔮)`, the relations
`χ₀ − 2 = 2(F₀ − 1) − φ₀(−q)` and `𝔮χ₁ = 2𝔮F₁ + φ₁(−𝔮)` (`𝔮 = 1/𝔔`) determine
`(F₀ − 1)° = −½A` and `F₁° = −½𝔔B`.

Scope: the values `A = A(𝔔)`, `B = B(𝔔)` are arbitrary complex numbers here, `𝔔 ≠ 0`.
[formalises: v53 Theorem 35 (ii)] -/
theorem n73a_thm35_ii (A B Q X Y : ℂ) (hQ : Q ≠ 0) :
    (-(3 / 2) * A = 2 * X - (1 / 2) * A ∧
      Q⁻¹ * (-(3 / 2) * Q * B) = 2 * Q⁻¹ * Y + (-(1 / 2) * B)) ↔
      (X = -(1 / 2) * A ∧ Y = -(1 / 2) * Q * B) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linear_combination -h1 / 2, ?_⟩
    field_simp at h2
    linear_combination -h2 / 4
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, ?_⟩
    field_simp
    ring

/-- **Theorem 35 (iv)** of v53, vector form: below the axis
`ψ̂° − f̂° = Ξ°(2x)`, where `ψ̂° = ½Ψ̂°` is the other side of
`(q^{11/60}ψ₁, q^{−1/60}ψ₀)ᵀ` (Theorem 34), `f̂°` that of `(q^{11/60}f₁, q^{−1/60}f₀)ᵀ`
((iii)) and `Ξ°` that of `(𝔮^{71/120}χ₁, 𝔮^{−1/120}(χ₀ − 2))ᵀ` ((i)); in components these are
(R3) `ψ₁ − f₁ = q·χ₁(q²)` and (R4) `ψ₀ − f₀ + 2 = χ₀(q²)` for the other sides.

Scope: `M` as in `n73a_thm35_i`.
[formalises: v53 Theorem 35 (iv)] -/
theorem n73a_thm35_iv (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    (1 / 2 : ℂ) • (-M x + eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x))) -
      (M x + (2 * eichlerC (2 * x)) • (n26_p4_S *ᵥ (-(1 / 2 : ℂ)) • n73a_ThetaAB (-1 / x))) =
      n73a_Xio (2 * x) := by
  rw [n73a_thm34 M hM hMu hx, n73a_thm35_iii M hM hMu hx, n73a_Xio,
    show 2 * (2 * x) = 4 * x by ring]
  ext i; fin_cases i <;> simp [n26_p4_J0, dotProduct] <;> ring

/-- **Theorem 35** of v53: (i)–(iv) together.
[formalises: v53 Theorem 35] -/
theorem n73a_thm35 (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) :
    ((∀ u : ℂ, u.im < 0 → n73a_Xio u =
      eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ n73a_Xio (-1 / u)) + n73a_Nchi M u) ∧
    (∀ G : ℂ → Fin 2 → ℂ, (∀ u : ℂ, u.im < 0 →
      G u = eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ G (-1 / u)) + n73a_Nchi M u) →
      ∀ u : ℂ, u.im < 0 → G u = n73a_Xio u) ∧
    (∀ u : ℂ, n73a_Xio u = (-(3 / 2) : ℂ) • ![qOf (-49 * (2 * u) / 240) *
      n73a_falseB (qOf (-u)), qOf (-(2 * u) / 240) * n73a_falseA (qOf (-u))]) ∧
    ((∀ u : ℂ, 0 < u.im → n73a_Xi u =
      eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ n73a_Xi (-1 / u)) + n73a_Nchi M u) →
      ∀ u : ℂ, 0 < u.im →
        n73a_Xi u - eichlerQ n73a_hJ n73a_kchi (-conj u) u =
          eichlerC u • ((n26_p4_S * n26_p4_J0) *ᵥ (n73a_Xi (-1 / u) -
            eichlerQ n73a_hJ n73a_kchi (-conj (-1 / u)) (-1 / u))))) ∧
    (∀ A B Q X Y : ℂ, Q ≠ 0 → ((-(3 / 2) * A = 2 * X - (1 / 2) * A ∧
      Q⁻¹ * (-(3 / 2) * Q * B) = 2 * Q⁻¹ * Y + (-(1 / 2) * B)) ↔
      (X = -(1 / 2) * A ∧ Y = -(1 / 2) * Q * B))) ∧
    (∀ x : ℂ, x.im < 0 →
      M x + (2 * eichlerC (2 * x)) • (n26_p4_S *ᵥ (-(1 / 2 : ℂ)) • n73a_ThetaAB (-1 / x)) =
        n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)) ∧
    (∀ x : ℂ, x.im < 0 →
      (1 / 2 : ℂ) • (-M x + eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x))) -
        (M x + (2 * eichlerC (2 * x)) • (n26_p4_S *ᵥ (-(1 / 2 : ℂ)) • n73a_ThetaAB (-1 / x))) =
        n73a_Xio (2 * x)) :=
  ⟨n73a_thm35_i M hM hMu, fun A B Q X Y hQ ↦ n73a_thm35_ii A B Q X Y hQ,
    fun _ hx ↦ n73a_thm35_iii M hM hMu hx, fun _ hx ↦ n73a_thm35_iv M hM hMu hx⟩

end MockTheta.N73

end
