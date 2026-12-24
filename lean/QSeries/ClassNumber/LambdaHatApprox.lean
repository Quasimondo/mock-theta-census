module

public import QSeries.ClassNumber.LambdaHat
public import QSeries.IndefTwo.ThetaHatLinLaws
import Mathlib.Tactic

/-!
# Non-degenerate approximants `Ψ̂_ε` of `Ψ̂` and their S-law

For `ε > 0` and `y = √v(b/ε − εa)`, `x = a − b`, let

  `Ψ̂_ε(τ) = Σ_{(a,b)∈ℤ²} φ_ε(a, b) q^{ab}`,
  `φ_ε = ½x(E(√v x) + E(y)) + e^{−πvx²}/(2π√v) − (1 + ε²)/(4πε√v)·e^{−πy²}`

(`psiEps`, `psiEpsCoef`). With `N₁ = N₂ = 2` (`Q(r) = r₁² − r₂²`), `w = (0, −1)`, `c₀ = (0, 1)`,
`c_ε = (1 − ε², 1 + ε²)` (`Q(c_ε) = −4ε²`, `c_ε → (1, 1)` isotropic) and
`r = ((a + b)/2, (a − b)/2)`, which identifies `ℤ² ⊔ ((½, ½) + ℤ²)` with `ℤ²` (`abEquiv`):

* `psiEps_eq_theta`: `Ψ̂_ε = −½[Θ̂^{c₀,c_ε}_w(0, 0) + Θ̂^{c₀,c_ε}_w((½, ½), 0)]`
  (`QSeries.IndefTwo.thetaHatLin`);
* `psiEps_S`: **`Ψ̂_ε(−1/τ) = τ²Ψ̂_ε(τ)`**, from `thetaHatLin_S`: the components with
  characteristic `(½, 0), (0, ½)` cancel because `Θ̂(p, (½, ½)) = e(p₁ − p₂)Θ̂(p, 0)`
  (`thetaHatLin_half`).

As `ε → 0⁺`, `Ψ̂_ε → Ψ̂` (`QSeries.ClassNumber.tendsto_psiEps`, `LambdaHatLimit`).
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Indefinite QSeries.IndefTwo

namespace QSeries.ClassNumber

/-- The direction `w = (0, −1)`, `B(r, w) = 2r₂`. -/
def wDir : ℝ × ℝ := (0, -1)

/-- `c₀ = (0, 1)`. -/
def cZero : ℝ × ℝ := (0, 1)

/-- `c_ε = (1 − ε², 1 + ε²)`, `Q(c_ε) = −4ε²`. -/
def cEps (ε : ℝ) : ℝ × ℝ := (1 - ε ^ 2, 1 + ε ^ 2)

/-- `φ_ε(a, b) = ½x(E(√v x) + E(y)) + e^{−πvx²}/(2π√v) − (1 + ε²)/(4πε√v)·e^{−πy²}`. -/
def psiEpsCoef (ε v : ℝ) (a b : ℤ) : ℝ :=
  ((a : ℝ) - b) * (erfE (√v * ((a : ℝ) - b)) + erfE (√v * (b / ε - ε * a))) / 2 +
    rexp (-π * v * ((a : ℝ) - b) ^ 2) / (2 * π * √v) -
      (1 + ε ^ 2) / (4 * π * ε * √v) * rexp (-π * (√v * (b / ε - ε * a)) ^ 2)

/-- The term `φ_ε(a, b) q^{ab}`. -/
def psiEpsTerm (ε : ℝ) (τ : ℂ) (p : ℤ × ℤ) : ℂ := (psiEpsCoef ε τ.im p.1 p.2 : ℂ) * qab τ p

/-- **The approximant** `Ψ̂_ε(τ) = Σ_{(a,b)∈ℤ²} φ_ε(a, b) q^{ab}`. -/
def psiEps (ε : ℝ) (τ : ℂ) : ℂ := ∑' p, psiEpsTerm ε τ p

/-- The lattice point `((a + b)/2, (a − b)/2)`. -/
def rAB (p : ℤ × ℤ) : ℝ × ℝ := (((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2)

/-- `ℤ² ⊔ ℤ² ≃ ℤ²`, `n ↦ (n₁ + n₂, n₁ − n₂)` resp. `(n₁ + n₂ + 1, n₁ − n₂)`. -/
def abEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun n ↦ (n.1 + n.2, n.1 - n.2)) (fun n ↦ (n.1 + n.2 + 1, n.1 - n.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  left_inv := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h
    · congr 1; ext <;> simp <;> omega
    · omega
    · omega
    · congr 1; ext <;> simp <;> omega
  right_inv := by
    rintro ⟨a, b⟩
    dsimp only
    split_ifs with h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> ext <;> simp <;> omega

lemma rAB_inl (n : ℤ × ℤ) : rAB (abEquiv (Sum.inl n)) = lpt 0 n := by
  simp only [rAB, abEquiv, Equiv.coe_fn_mk, Sum.elim_inl, lpt, Prod.mk.injEq, zero_add]
  push_cast
  constructor <;> ring

lemma rAB_inr (n : ℤ × ℤ) : rAB (abEquiv (Sum.inr n)) = lpt (1 / 2, 1 / 2) n := by
  simp only [rAB, abEquiv, Equiv.coe_fn_mk, Sum.elim_inr, lpt, Prod.mk.injEq, Prod.mk_add_mk]
  push_cast
  constructor <;> ring

/-! ### The pieces of the IndefTwo term at `r = ((a + b)/2, (a − b)/2)` -/

lemma negCone_cZero : NegCone 2 2 cZero := by
  constructor <;> simp [Qf, cZero]

lemma Qf_cEps (ε : ℝ) : Qf 2 2 (cEps ε) = -4 * ε ^ 2 := by
  simp only [Qf, cEps]; ring

lemma negCone_cEps {ε : ℝ} (hε : ε ≠ 0) : NegCone 2 2 (cEps ε) := by
  constructor
  · rw [Qf_cEps]; have := pow_pos (abs_pos.2 hε) 2; rw [sq_abs] at this; linarith
  · simp only [cEps]; positivity

lemma sqrt_cZero : √(-Qf 2 2 cZero) = 1 := by
  simp [Qf, cZero]

lemma sqrt_cEps {ε : ℝ} (hε : 0 < ε) : √(-Qf 2 2 (cEps ε)) = 2 * ε := by
  rw [Qf_cEps, show -(-4 * ε ^ 2) = (2 * ε) ^ 2 by ring, Real.sqrt_sq (by positivity)]

lemma Bf_rAB_wDir (p : ℤ × ℤ) : Bf 2 2 (rAB p) wDir = (p.1 : ℝ) - p.2 := by
  simp only [Bf, rAB, wDir]; ring

lemma Qf_rAB (p : ℤ × ℤ) : Qf 2 2 (rAB p) = (p.1 : ℝ) * p.2 := by
  simp only [Qf, rAB]; ring

lemma rhoC_cZero (v : ℝ) (p : ℤ × ℤ) :
    rhoC 2 2 cZero v (rAB p) = -erfE (√v * ((p.1 : ℝ) - p.2)) := by
  rw [rhoC, sqrt_cZero, div_one, ← erfE_neg]
  congr 1; simp only [Bf, cZero, rAB]; ring

lemma rhoC_cEps {ε : ℝ} (hε : 0 < ε) (v : ℝ) (p : ℤ × ℤ) :
    rhoC 2 2 (cEps ε) v (rAB p) = erfE (√v * (p.2 / ε - ε * p.1)) := by
  rw [rhoC, sqrt_cEps hε]
  congr 1; simp only [Bf, cEps, rAB]; field_simp; ring

lemma gaussC_cZero (v : ℝ) (p : ℤ × ℤ) :
    gaussC 2 2 wDir cZero v (rAB p) = 4 * √v * rexp (-π * v * ((p.1 : ℝ) - p.2) ^ 2) := by
  rcases le_or_gt v 0 with hv | hv
  · simp [gaussC, Real.sqrt_eq_zero'.2 hv]
  rw [gaussC, sqrt_cZero, div_one, div_one]
  have e1 : Bf 2 2 cZero (rAB p) = -((p.1 : ℝ) - p.2) := by simp only [Bf, cZero, rAB]; ring
  have e2 : Bf 2 2 cZero wDir = 2 := by simp only [Bf, cZero, wDir]; ring
  rw [e1, e2, mul_pow, Real.sq_sqrt hv.le]
  ring_nf

lemma gaussC_cEps {ε : ℝ} (hε : 0 < ε) (v : ℝ) (p : ℤ × ℤ) :
    gaussC 2 2 wDir (cEps ε) v (rAB p) =
      2 * √v * ((1 + ε ^ 2) / ε) * rexp (-π * (√v * (p.2 / ε - ε * p.1)) ^ 2) := by
  rw [gaussC, sqrt_cEps hε]
  have e1 : √v * Bf 2 2 (cEps ε) (rAB p) / (2 * ε) = √v * (p.2 / ε - ε * p.1) := by
    simp only [Bf, cEps, rAB]; field_simp; ring
  have e2 : √v * Bf 2 2 (cEps ε) wDir / (2 * ε) = √v * ((1 + ε ^ 2) / ε) := by
    simp only [Bf, cEps, wDir]; field_simp; ring
  rw [e1, e2]; ring

lemma linCoef_eq {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (E1 E2 e1 e2 a b : ℝ) :
    (a - b) * (-E1 - E2) - (4 * √v * e1 - 2 * √v * ((1 + ε ^ 2) / ε) * e2) / (4 * π * v) =
      -2 * ((a - b) * (E1 + E2) / 2 + e1 / (2 * π * √v) -
        (1 + ε ^ 2) / (4 * π * ε * √v) * e2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ v = s ^ 2 :=
    ⟨√v, Real.sqrt_pos.2 hv, (Real.sq_sqrt hv.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  field_simp
  ring

/-- At `r = ((a + b)/2, (a − b)/2)` the term of `Θ̂^{c₀,c_ε}_w(·, 0)` is `−2φ_ε(a, b)q^{ab}`. -/
theorem linTerm_rAB {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) (p : ℤ × ℤ) :
    linTerm 2 2 wDir cZero (cEps ε) 0 τ (rAB p) = -2 * psiEpsTerm ε τ p := by
  rw [linTerm, psiEpsTerm, qab, Bf_rAB_wDir, rhoC_cZero, rhoC_cEps hε, gaussC_cZero,
    gaussC_cEps hε, Qf_rAB, linCoef_eq hε hτ, psiEpsCoef]
  have hB0 : Bf 2 2 (rAB p) 0 = 0 := by simp [Bf]
  rw [hB0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

/-! ### `Ψ̂_ε` as a combination of IndefTwo thetas -/

lemma psiEpsTerm_inl {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) (n : ℤ × ℤ) :
    psiEpsTerm ε τ (abEquiv (Sum.inl n)) =
      -(1 / 2) * linTerm 2 2 wDir cZero (cEps ε) 0 τ (lpt 0 n) := by
  rw [← rAB_inl, linTerm_rAB hε τ hτ]; ring

lemma psiEpsTerm_inr {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) (n : ℤ × ℤ) :
    psiEpsTerm ε τ (abEquiv (Sum.inr n)) =
      -(1 / 2) * linTerm 2 2 wDir cZero (cEps ε) 0 τ (lpt (1 / 2, 1 / 2) n) := by
  rw [← rAB_inr, linTerm_rAB hε τ hτ]; ring

lemma summable_psiEpsTerm_comp {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (psiEpsTerm ε τ ∘ abEquiv) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  refine Summable.sum _ ?_ ?_
  · refine (((summable_norm_linTerm h2 h2 negCone_cZero (negCone_cEps hε.ne') wDir 0 0 τ
      hτ).of_norm).mul_left (-(1 / 2))).congr fun n ↦ ?_
    simp only [Function.comp, psiEpsTerm_inl hε τ hτ]
  · refine (((summable_norm_linTerm h2 h2 negCone_cZero (negCone_cEps hε.ne') wDir
      (1 / 2, 1 / 2) 0 τ hτ).of_norm).mul_left (-(1 / 2))).congr fun n ↦ ?_
    simp only [Function.comp, psiEpsTerm_inr hε τ hτ]

/-- `Σ φ_ε(a, b) q^{ab}` converges (absolutely: `Ψ̂_ε` is a finite sum of IndefTwo thetas). -/
theorem summable_psiEpsTerm {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (psiEpsTerm ε τ) :=
  (abEquiv.summable_iff).1 (summable_psiEpsTerm_comp hε τ hτ)

/-- **`Ψ̂_ε` is a combination of two weight-2 IndefTwo thetas**:
`Ψ̂_ε = −½[Θ̂^{c₀,c_ε}_w(0, 0) + Θ̂^{c₀,c_ε}_w((½, ½), 0)]`. -/
theorem psiEps_eq_theta {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) :
    psiEps ε τ = -(1 / 2) * (thetaHatLin 2 2 wDir cZero (cEps ε) 0 0 τ +
      thetaHatLin 2 2 wDir cZero (cEps ε) (1 / 2, 1 / 2) 0 τ) := by
  have hs := summable_psiEpsTerm_comp hε τ hτ
  rw [psiEps, ← abEquiv.tsum_eq]
  change ∑' c, (psiEpsTerm ε τ ∘ abEquiv) c = _
  rw [Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)]
  simp only [Function.comp, psiEpsTerm_inl hε τ hτ, psiEpsTerm_inr hε τ hτ, tsum_mul_left,
    thetaHatLin]
  ring

/-! ### The S-law -/

/-- `Θ̂(p, (½, ½)) = e(p₁ − p₂)·Θ̂(p, 0)` for `N₁ = N₂ = 2`. -/
lemma thetaHatLin_half (w c1 c2 p : ℝ × ℝ) (τ : ℂ) :
    thetaHatLin 2 2 w c1 c2 p (1 / 2, 1 / 2) τ =
      cexp (2 * π * I * (p.1 - p.2)) * thetaHatLin 2 2 w c1 c2 p 0 τ := by
  rw [thetaHatLin, thetaHatLin, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hB : Bf 2 2 (lpt p n) (1 / 2, 1 / 2) = p.1 - p.2 + ((n.1 - n.2 : ℤ) : ℝ) := by
    simp only [Bf, lpt, Prod.fst_add, Prod.snd_add]; push_cast; ring
  have hB0 : Bf 2 2 (lpt p n) 0 = 0 := by simp [Bf]
  simp only [linTerm, hB, hB0]
  have e : cexp (2 * π * I * (((p.1 - p.2 + ((n.1 - n.2 : ℤ) : ℝ)) : ℝ) : ℂ)) =
      cexp (2 * π * I * ((p.1 : ℂ) - p.2)) := by
    rw [show 2 * π * I * (((p.1 - p.2 + ((n.1 - n.2 : ℤ) : ℝ)) : ℝ) : ℂ) =
      2 * π * I * ((p.1 : ℂ) - p.2) + ((n.1 - n.2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

lemma cexp_half : cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) - 0)) = -1 := by
  rw [show 2 * π * I * (((1 / 2 : ℝ) : ℂ) - 0) = π * I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma cexp_neg_half : cexp (2 * π * I * (0 - ((1 / 2 : ℝ) : ℂ))) = -1 := by
  rw [show 2 * π * I * (0 - ((1 / 2 : ℝ) : ℂ)) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- `thetaHatLin_S` for `N₁ = N₂ = 2`, `b = 0`. -/
lemma thetaHatLin_S_two {c1 c2 : ℝ × ℝ} (h1 : NegCone 2 2 c1) (h2 : NegCone 2 2 c2)
    (w a : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin 2 2 w c1 c2 a 0 (-1 / τ) = τ ^ 2 / 2 *
      (thetaHatLin 2 2 w c1 c2 (0, 0) a τ + thetaHatLin 2 2 w c1 c2 (0, 1 / 2) a τ +
        thetaHatLin 2 2 w c1 c2 (1 / 2, 0) a τ + thetaHatLin 2 2 w c1 c2 (1 / 2, 1 / 2) a τ) := by
  have h1' : NegCone ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) c1 := by simpa using h1
  have h2' : NegCone ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) c2 := by simpa using h2
  have h := thetaHatLin_S 2 2 h1' h2' w a 0 τ hτ
  simp only [Nat.cast_ofNat, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, zero_div, neg_zero, zero_add] at h
  rw [h]
  have hB : Bf 2 2 a 0 = 0 := by simp [Bf]
  have hs : √((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hB, hs]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring

/-- **The S-law of the approximants**: `Ψ̂_ε(−1/τ) = τ²Ψ̂_ε(τ)` for `ε > 0`, `τ ∈ ℍ`. -/
theorem psiEps_S {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) :
    psiEps ε (-1 / τ) = τ ^ 2 * psiEps ε τ := by
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; positivity
  have h1 := negCone_cZero
  have h2 := negCone_cEps hε.ne'
  rw [psiEps_eq_theta hε _ hτ', psiEps_eq_theta hε τ hτ, thetaHatLin_S_two h1 h2 _ _ τ hτ,
    thetaHatLin_S_two h1 h2 _ _ τ hτ]
  simp only [thetaHatLin_half]
  have e0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
  simp only [sub_self, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, e0]
  rw [cexp_half, cexp_neg_half]
  ring

end QSeries.ClassNumber
