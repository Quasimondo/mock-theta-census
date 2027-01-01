module

public import MockTheta.N23P52
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# Theorem 84 (v84): the law of the pair in every direction

Notation of v67, v82, v84: `Im u > 0`, `R = e^{πiu}`, `R̃ = e^{−πi/u}`, `B = R²`,
`Π = (−R; R²)∞`, `J_B = (R²; R²)∞`; a direction `β ∉ ℤ + uℤ`, `ν = e^{2πiβ}`,
`ν̃ = e^{−2πiβ/u}`; `ε(ν)` the constant of Theorem 80 of v82 (`MockTheta.N18.n18_eps`);
`ρ₊ = −(−iu)^{−1/2}(R/R̃)^{1/6}` (`n26_t84_rho`).

* `n26_t84_prod_law`: `Π̃²·J̃³ = ρ₊·u²·Π²·J_B³` (from `𝔣(−1/u) = 𝔣(u)` and
  `η(−1/u) = (−iu)^{1/2}η(u)`; `QSeries.Modular.weberF_neg_inv`, `qPochhammerInf_self_dual`);
* `n26_theorem84_eps`: `ε[β](u) = ρ₊·ε[−β/u](−1/u)`;
* `n26_theorem84`: the law `N = 𝐠_ν(R) − M·𝐠_ν̃(R̃)`, given Theorem 50 of v65 and
  `M·V₊(R̃) = ρ₊·V₊(R)` as hypotheses;
* `n26_t84_nplus`: the form `n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)]` with `n₊` the coordinate
  of `N` along `V₊(R)` in the basis `V₊(R)`, `V₋(R)`, given also `M·V₋(R̃) ∈ ℂ·V₋(R)`.

The proof of the law of `ε` is that of the text with `P(·; q)` (`QSeries.AppellLerch.weierP`,
which is `−℘/(2πi)²` up to a constant) in place of `℘`: by Lemma P52 (b),
`2Π²J_B³·ε(ν) = [P(ν) − P(−1)] + [P(ν) − P(R)]`; under `(β, u) → (−β/u, −1/u)` differences of
`P` are multiplied by `u²` (`MockTheta.N23.n23_weierP_S`) and the points `−1`, `R` are exchanged
with `R̃`, `−1`.
-/

@[expose] public section

namespace MockTheta.N26

open Complex Real QSeries.AppellLerch QSeries.Identities QSeries.Analytic QSeries.Modular
  MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N23

/-- `ρ₊ = −(−iu)^{−1/2}·(R/R̃)^{1/6}` (v57, v67), with `(R/R̃)^{1/6} = e^{πi(u + 1/u)/6}` and the
principal branch of `(−iu)^{−1/2}`. -/
noncomputable def n26_t84_rho (u : ℂ) : ℂ :=
  -(-I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I * (u + 1 / u) / 6)

/-- `e^{πiu} = e(u/2)`. -/
theorem n26_t84_exp_eq (u : ℂ) : cexp (π * I * u) = qOf (u / 2) := by
  rw [qOf]; congr 1; ring

/-- `e^{−πi/u} = e((−1/u)/2)`. -/
theorem n26_t84_exp_inv_eq (u : ℂ) : cexp (-(π * I) / u) = qOf (-1 / u / 2) := by
  rw [qOf]; congr 1; ring

/-- `(−r; r²)∞ = r^{1/24}·𝔣(u)`, `r = e^{πiu}`. -/
theorem n26_t84_Pi_eq (u : ℂ) :
    qPochhammerInf (-qOf (u / 2)) (qOf (u / 2) ^ 2) = qOf (u / 48) * weberF u := by
  have e : qOf (u / 48) * qOf (-u / 48) = 1 := by
    rw [← qOf_add, show u / 48 + -u / 48 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  rw [weberF, qOf_half_sq]
  linear_combination (-qPochhammerInf (-qOf (u / 2)) (qOf u)) * e

/-- `Π̃²·J̃³ = ρ₊·u²·Π²·J³` in the variables `r = e(u/2)`, `r̃ = e((−1/u)/2)`. -/
theorem n26_t84_prod_law_qOf {u : ℂ} (hu : 0 < u.im) :
    qPochhammerInf (-qOf (-1 / u / 2)) (qOf (-1 / u / 2) ^ 2) ^ 2 *
        qPochhammerInf (qOf (-1 / u / 2) ^ 2) (qOf (-1 / u / 2) ^ 2) ^ 3 =
      n26_t84_rho u * u ^ 2 * (qPochhammerInf (-qOf (u / 2)) (qOf (u / 2) ^ 2) ^ 2 *
        qPochhammerInf (qOf (u / 2) ^ 2) (qOf (u / 2) ^ 2) ^ 3) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_im] at hu; exact lt_irrefl _ hu
  have hs0 : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hu0 h.1
  have hs2 : ((-I * u) ^ (1 / 2 : ℂ)) ^ 2 = -I * u := by
    rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hs4 : ((-I * u) ^ (1 / 2 : ℂ)) ^ 4 = -u ^ 2 := by
    rw [show ((-I * u) ^ (1 / 2 : ℂ)) ^ 4 = (((-I * u) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, hs2,
      mul_pow, neg_sq, I_sq]
    ring
  have hdual := qPochhammerInf_self_dual hu
  have hF := weberF_neg_inv hu
  have hP := n26_t84_Pi_eq u
  have hP' := n26_t84_Pi_eq (-1 / u)
  have a2 : qOf (u / 24) = qOf (u / 48) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have d2 : qOf (-1 / u / 24) = qOf (-1 / u / 48) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have hE : cexp (π * I * (u + 1 / u) / 6) * qOf (-1 / u / 48) ^ 4 = qOf (u / 48) ^ 4 := by
    rw [qOf_pow, qOf_pow, qOf, qOf, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hd0 : qOf (-1 / u / 48) ≠ 0 := qOf_ne_zero _
  rw [hP, hP', hF, qOf_half_sq, qOf_half_sq, n26_t84_rho, Complex.cpow_neg]
  rw [a2, d2] at hdual
  generalize qOf (u / 48) = a at hdual hE ⊢
  generalize qOf (-1 / u / 48) = d at hdual hE hd0 ⊢
  generalize (-I * u) ^ (1 / 2 : ℂ) = s at hs0 hs4 hdual ⊢
  generalize cexp (π * I * (u + 1 / u) / 6) = E at hE ⊢
  generalize qPochhammerInf (qOf u) (qOf u) = J at hdual ⊢
  generalize qPochhammerInf (qOf (-1 / u)) (qOf (-1 / u)) = J' at hdual ⊢
  generalize weberF u = F
  have hJ' : J' = s * (a ^ 2 * J) / d ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd0)]; linear_combination hdual
  have hE' : E = a ^ 4 / d ^ 4 := by rw [eq_div_iff (pow_ne_zero 4 hd0)]; exact hE
  rw [hJ', hE']
  field_simp
  linear_combination (a ^ 6 * F ^ 2 * J ^ 3) * hs4

/-- `Π̃²·J̃³ = ρ₊·u²·Π²·J_B³`. -/
theorem n26_t84_prod_law {u : ℂ} (hu : 0 < u.im) :
    qPochhammerInf (-cexp (-(π * I) / u)) (cexp (-(π * I) / u) ^ 2) ^ 2 *
        qPochhammerInf (cexp (-(π * I) / u) ^ 2) (cexp (-(π * I) / u) ^ 2) ^ 3 =
      n26_t84_rho u * u ^ 2 * (qPochhammerInf (-cexp (π * I * u)) (cexp (π * I * u) ^ 2) ^ 2 *
        qPochhammerInf (cexp (π * I * u) ^ 2) (cexp (π * I * u) ^ 2) ^ 3) := by
  rw [n26_t84_exp_eq, n26_t84_exp_inv_eq]
  exact n26_t84_prod_law_qOf hu

/-- `ρ₊ ≠ 0`. -/
theorem n26_t84_rho_ne_zero {u : ℂ} (hu : u ≠ 0) : n26_t84_rho u ≠ 0 := by
  rw [n26_t84_rho]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hu h.1

/-- The law of `ε` in the variables `r = e(u/2)`, `ν = e(β)`. -/
theorem n26_t84_eps_qOf {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    n18_eps (qOf (u / 2)) (qOf β) =
      n26_t84_rho u * n18_eps (qOf (-1 / u / 2)) (qOf (-β / u)) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_im] at hu; exact lt_irrefl _ hu
  have hu' := im_neg_inv_pos hu
  have hr0 := qOf_ne_zero (u / 2)
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hr0' := qOf_ne_zero (-1 / u / 2)
  have hr' := norm_qOf_lt_one (im_half_pos hu')
  have hB := n18_norm_sq_lt hr
  have hB' := n18_norm_sq_lt hr'
  -- the directions are off the poles
  have hν : ∀ k : ℤ, qOf β ≠ (qOf (u / 2) ^ 2) ^ k := by
    rw [qOf_half_sq]; exact n23_qOf_ne_zpow hβ
  have hνi : ∀ k : ℤ, qOf (-β) ≠ qOf u ^ k :=
    n23_qOf_ne_zpow fun m k h ↦ hβ (-m) (-k) (by push_cast; linear_combination -h)
  have hν' : ∀ k : ℤ, qOf (-β / u) ≠ qOf (-1 / u) ^ k :=
    n23_qOf_ne_zpow fun m k h ↦ hβ k (-m) (by
      have h' : -β / u * u = (m + k * (-1 / u)) * u := by rw [h]
      field_simp at h'
      push_cast
      linear_combination -h')
  have hν'2 : ∀ k : ℤ, qOf (-β / u) ≠ (qOf (-1 / u / 2) ^ 2) ^ k := by
    rw [qOf_half_sq]; exact hν'
  -- Lemma P52 (b) at the two moduli
  have h1 := n23_lemmaP52_b hr0 hr (qOf_ne_zero β) hν
  have h2 := n23_lemmaP52_b hr0' hr' (qOf_ne_zero (-β / u)) hν'2
  simp only [n20c_SB_eq] at h1 h2
  -- the points of order two
  have p1 : qOf (u / 2 / u) = -1 := by
    rw [show u / 2 / u = 1 / 2 by field_simp, qOf_one_half]
  have p2 : qOf (-1 / 2) = -1 := by
    rw [qOf, show 2 * (π : ℂ) * I * (-1 / 2) = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have p3 : qOf (-1 / 2 / u) = qOf (-1 / u / 2) := by congr 1; ring
  have c1 : ∀ k : ℤ, qOf (u / 2) ≠ qOf u ^ k := by
    rw [← qOf_half_sq u]; exact n18_ne_sq_zpow hr0 hr
  have c2 : ∀ k : ℤ, qOf (-1 / 2) ≠ qOf u ^ k := by
    rw [p2, ← qOf_half_sq u]; exact neg_one_ne_zpow two_ne_zero hB
  have c3 : ∀ k : ℤ, qOf (u / 2 / u) ≠ qOf (-1 / u) ^ k := by
    rw [p1, ← qOf_half_sq (-1 / u)]; exact neg_one_ne_zpow two_ne_zero hB'
  have c4 : ∀ k : ℤ, qOf (-1 / 2 / u) ≠ qOf (-1 / u) ^ k := by
    rw [p3, ← qOf_half_sq (-1 / u)]; exact n18_ne_sq_zpow hr0' hr'
  have ka := n23_weierP_S hu c1 hνi c3 hν'
  have kb := n23_weierP_S hu c2 hνi c4 hν'
  have hinv : weierP (qOf u) (qOf (-β)) = weierP (qOf u) (qOf β) := by
    rw [show qOf (-β) = (qOf β)⁻¹ by rw [qOf, qOf, ← Complex.exp_neg]; congr 1; ring]
    exact weierP_inv (qOf_ne_zero u) (qOf_ne_zero β)
  rw [p1, hinv] at ka
  rw [p2, p3, hinv] at kb
  have hprod := n26_t84_prod_law_qOf hu
  have hρ := n26_t84_rho_ne_zero hu0
  have hPi := n18_Pi_ne_zero hr
  have hJ := QSeries.Analytic.qPochhammerInf_self_ne_zero hB
  rw [qOf_half_sq, qOf_half_sq] at hprod
  rw [qOf_half_sq] at hPi hJ
  rw [h1, h2, qOf_half_sq, qOf_half_sq, hprod]
  generalize weierP (qOf (-1 / u)) (qOf (-β / u)) = Pν' at ka kb ⊢
  generalize weierP (qOf (-1 / u)) (-1) = Pm' at ka ⊢
  generalize weierP (qOf (-1 / u)) (qOf (-1 / u / 2)) = Pr' at kb ⊢
  generalize weierP (qOf u) (qOf β) = Pν at ka kb ⊢
  generalize weierP (qOf u) (-1) = Pm at kb ⊢
  generalize weierP (qOf u) (qOf (u / 2)) = Pr at ka ⊢
  generalize qPochhammerInf (-qOf (u / 2)) (qOf u) = P0 at hPi ⊢
  generalize qPochhammerInf (qOf u) (qOf u) = J at hJ ⊢
  generalize n26_t84_rho u = ρ at hρ ⊢
  field_simp
  linear_combination (-(1 : ℂ)) * ka - kb

/-- `e^{−2πiβ/u} = e(−β/u)`. -/
theorem n26_t84_dir_eq (u β : ℂ) : cexp (-(2 * π * I * β) / u) = qOf (-β / u) := by
  rw [qOf]; congr 1; ring

/-- **Theorem 84** (v84), the law of `ε`: for `Im u > 0` and every direction `β ∉ ℤ + uℤ`,
`ε[β](u) = ρ₊·ε[−β/u](−1/u)`, where `ε[β](u) = ε(ν)` at the nome `R = e^{πiu}` with
`ν = e^{2πiβ}`, and `ρ₊ = −(−iu)^{−1/2}(R/R̃)^{1/6}`.

Scope: `u, β ∈ ℂ`, `Im u > 0`, `β ≠ m + ku` for all integers `m`, `k`; `ε` is `n18_eps`
(`ε(ν) = [m(1, R², ν) − 𝔪(R²)]/Π² + ⅛Π⁶J_B`, the constant of Theorem 80 of v82) at
`R = e^{πiu}`, `ν = e^{2πiβ}` on the left and at `R̃ = e^{−πi/u}`, `ν̃ = e^{−2πiβ/u}` on the
right; `ρ₊` is `n26_t84_rho` (principal branch of `(−iu)^{−1/2}`,
`(R/R̃)^{1/6} = e^{πi(u + 1/u)/6}`). This is the statement to which the proof in the text
reduces Theorem 84; it uses neither Theorem 50 nor the sums `g_ν`. As the text remarks, `ε` is
even in the direction, so the same holds with `ν̃ = e^{2πiβ/u}`.
[formalises: v84 Theorem 84 (the law of ε)] -/
theorem n26_theorem84_eps {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    n18_eps (cexp (π * I * u)) (cexp (2 * π * I * β)) =
      n26_t84_rho u * n18_eps (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)) := by
  rw [n26_t84_exp_eq, n26_t84_exp_inv_eq, n26_t84_dir_eq]
  exact n26_t84_eps_qOf hu hβ

/-- `𝐠_ν(t) = (g_ν(−1), g_ν(−1/t²))`, the pair of lattice values of the sum `g_ν` of v81 for
the pair at the nome `t` (v84). -/
noncomputable def n26_t84_gvec (t ν : ℂ) : ℂ × ℂ :=
  (n20_g (t ^ 2) t ν (-1), n20_g (t ^ 2) t ν (-1 / t ^ 2))

/-- `W_{[β]} = W + 2ε(ν)`, the free component of `𝐠_ν` (v84), at the nome `t`. -/
noncomputable def n26_t84_Wdir (t ν : ℂ) : ℂ := n18_W t + 2 * n18_eps t ν

/-- `𝐠_ν = G + ε(ν)·V₊` at `R = e^{πiu}`, `ν = e^{2πiβ}` (Theorem 80 of v82). -/
theorem n26_t84_gvec_eq {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    n26_t84_gvec (cexp (π * I * u)) (cexp (2 * π * I * β)) =
      n20_G (cexp (π * I * u)) +
        n18_eps (cexp (π * I * u)) (cexp (2 * π * I * β)) • n20_Vp (cexp (π * I * u)) := by
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hν : ∀ k : ℤ, qOf β ≠ (qOf (u / 2) ^ 2) ^ k := by
    rw [qOf_half_sq]; exact n23_qOf_ne_zpow hβ
  rw [n26_t84_exp_eq]
  exact n20_g_pair_eq (qOf_ne_zero _) hr (qOf_ne_zero β) hν

/-- `𝐠_ν̃ = G + ε(ν̃)·V₊` at `R̃ = e^{−πi/u}`, `ν̃ = e^{−2πiβ/u}` (Theorem 80 of v82). -/
theorem n26_t84_gvec_eq_inv {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    n26_t84_gvec (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)) =
      n20_G (cexp (-(π * I) / u)) +
        n18_eps (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)) •
          n20_Vp (cexp (-(π * I) / u)) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_im] at hu; exact lt_irrefl _ hu
  have hr := norm_qOf_lt_one (im_half_pos (im_neg_inv_pos hu))
  have hν : ∀ k : ℤ, qOf (-β / u) ≠ (qOf (-1 / u / 2) ^ 2) ^ k := by
    rw [qOf_half_sq]
    exact n23_qOf_ne_zpow fun m k h ↦ hβ k (-m) (by
      have h' : -β / u * u = (m + k * (-1 / u)) * u := by rw [h]
      field_simp at h'
      push_cast
      linear_combination -h')
  rw [n26_t84_exp_inv_eq, n26_t84_dir_eq]
  exact n20_g_pair_eq (qOf_ne_zero _) hr (qOf_ne_zero _) hν

/-- **Theorem 84** (v84): let `Im u > 0`, `R = e^{πiu}`, `R̃ = e^{−πi/u}`, `β ∉ ℤ + uℤ`,
`ν = e^{2πiβ}`, `ν̃ = e^{−2πiβ/u}`, `𝐠_ν(R) = (g_ν(−1), g_ν(−1/R²))`. Then the continued law of
the pair holds for the Borel sums: `N = 𝐠_ν(R) − M·𝐠_ν̃(R̃)`, that is
`n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)]`, equivalently `ε[β](u) = ρ₊·ε[−β/u](−1/u)`.

Scope: `u, β ∈ ℂ`, `Im u > 0`, `β ≠ m + ku` for all integers `m`, `k`. `𝐠_ν(R)` is
`n26_t84_gvec` (with `g_ν = n20_g (R²) R ν` of v81), `W_{[β]} = W + 2ε(ν)` is `n26_t84_Wdir`,
`ε` is `n18_eps`, `ρ₊` is `n26_t84_rho`; `G`, `V₊`, `W` are `n20_G`, `n20_Vp`, `n18_W`. The
kernel integrals `N` and the matrix `M` of state integrals (v39, v57) are not formalised: `N` is
an arbitrary element of `ℂ²` and `M` an arbitrary linear map of `ℂ²`, subject to the two
hypotheses `h50` (Theorem 50 of v65, `N = G(R) − M·G(R̃)`) and `hV` (`M·V₊(R̃) = ρ₊·V₊(R)`,
Proposition T of v39, used in the proof in the text). Theorem 80 of v82 is proved in Lean
(`MockTheta.N20.n20_theorem80`), so it is not a hypothesis. In the middle form `n₊` is an
arbitrary number subject to the scalar form of Theorem 50, `n₊ = ½[W(R) − ρ₊·W(R̃)]`; for `n₊`
as the coordinate of `N` along `V₊(R)` see `n26_t84_nplus`. The last clause is
`n26_theorem84_eps` and needs no hypothesis.
[formalises: v84 Theorem 84 (given Theorem 50 and the law of V₊)] -/
theorem n26_theorem84 {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u)
    (M : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (N : ℂ × ℂ)
    (h50 : N = n20_G (cexp (π * I * u)) - M (n20_G (cexp (-(π * I) / u))))
    (hV : M (n20_Vp (cexp (-(π * I) / u))) = n26_t84_rho u • n20_Vp (cexp (π * I * u))) :
    N = n26_t84_gvec (cexp (π * I * u)) (cexp (2 * π * I * β)) -
        M (n26_t84_gvec (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u))) ∧
    (∀ np : ℂ, np = 1 / 2 * (n18_W (cexp (π * I * u)) -
        n26_t84_rho u * n18_W (cexp (-(π * I) / u))) →
      np = 1 / 2 * (n26_t84_Wdir (cexp (π * I * u)) (cexp (2 * π * I * β)) -
        n26_t84_rho u *
          n26_t84_Wdir (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)))) ∧
    n18_eps (cexp (π * I * u)) (cexp (2 * π * I * β)) =
      n26_t84_rho u * n18_eps (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)) := by
  have hε := n26_theorem84_eps hu hβ
  refine ⟨?_, fun np hnp ↦ ?_, hε⟩
  · rw [n26_t84_gvec_eq hu hβ, n26_t84_gvec_eq_inv hu hβ, map_add, map_smul, hV, h50, hε]
    module
  · rw [hnp, n26_t84_Wdir, n26_t84_Wdir, hε]
    ring

/-- **Theorem 84** (v84), the middle form with `n₊` as a coordinate: if `N = G(R) − M·G(R̃)`
(Theorem 50 of v65), `M·V₊(R̃) = ρ₊·V₊(R)` and `M·V₋(R̃) = c·V₋(R)` for some number `c`
(Propositions T, T′ of v39, v59), and `N = n₊·V₊(R) + n₋·V₋(R)`, then
`n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)]`. (`V₊(R)`, `V₋(R)` are linearly independent,
`MockTheta.N20.n20_wronskian`.) -/
theorem n26_t84_nplus {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u)
    (M : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (N : ℂ × ℂ) (c np nm : ℂ)
    (h50 : N = n20_G (cexp (π * I * u)) - M (n20_G (cexp (-(π * I) / u))))
    (hV : M (n20_Vp (cexp (-(π * I) / u))) = n26_t84_rho u • n20_Vp (cexp (π * I * u)))
    (hVm : M (n20_Vm (cexp (-(π * I) / u))) = c • n20_Vm (cexp (π * I * u)))
    (hN : N = np • n20_Vp (cexp (π * I * u)) + nm • n20_Vm (cexp (π * I * u))) :
    np = 1 / 2 * (n26_t84_Wdir (cexp (π * I * u)) (cexp (2 * π * I * β)) -
      n26_t84_rho u * n26_t84_Wdir (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u))) := by
  have ht0 : cexp (π * I * u) ≠ 0 := Complex.exp_ne_zero _
  have ht : ‖cexp (π * I * u)‖ < 1 := by
    rw [n26_t84_exp_eq]; exact norm_qOf_lt_one (im_half_pos hu)
  have hw := n20_wronskian ht0 ht
  refine (n26_theorem84 hu hβ M N h50 hV).2.1 np ?_
  rw [n20_G, n20_G, map_add, map_smul, map_smul, hV, hVm, hN] at h50
  have key : (np - 1 / 2 * (n18_W (cexp (π * I * u)) -
      n26_t84_rho u * n18_W (cexp (-(π * I) / u)))) • n20_Vp (cexp (π * I * u)) +
      (nm - (1 / 2 * n20_frt (cexp (π * I * u)) -
        1 / 2 * n20_frt (cexp (-(π * I) / u)) * c)) • n20_Vm (cexp (π * I * u)) = 0 := by
    rw [← sub_eq_zero] at h50
    rw [← h50]
    module
  have h1 := congrArg Prod.fst key
  have h2 := congrArg Prod.snd key
  simp only [n20_Vp, n20_Vm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
  generalize hx' : np - 1 / 2 * (n18_W (cexp (π * I * u)) -
      n26_t84_rho u * n18_W (cexp (-(π * I) / u))) = x at h1 h2
  have hx : x * (2 * cexp (π * I * u)) = 0 := by
    linear_combination (cexp (π * I * u) * n20_B0 (cexp (π * I * u))) * h1 +
      n20_B1 (cexp (π * I * u)) * h2 - x * cexp (π * I * u) * hw
  rcases mul_eq_zero.mp hx with h | h
  · rw [← hx'] at h
    exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero two_ne_zero ht0)

end MockTheta.N26
