module

public import MockTheta.N23Curve
public import MockTheta.N23AlSum
public import MockTheta.N23P65
public import MockTheta.N23T86
public import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Tactic

/-!
# Theorem 92 (v90): `D` has only removable singularities on the curves `d²rz = −w`

Notation of `MockTheta.N23Curve`: `F(d) = D(d, ω/(sd))`, `z = −ω²/(rd²)`, `μ = d²r`. With a
second, fixed direction `μ′` (`n23_U_add_change`) the function `F` is written with functions
that are analytic in `d`, the Appell–Lerch series on the curve (`n23_cG1`), `1/j_r(d)`,
`λ_r(d)` and `1/j(μ)` (`n23_F_eq`). Its possible poles are

* at `μ ∈ Q^ℤ` (the poles of `R_μ`, `K₁` in the direction): there `λ_r(d) = 1 − k`, and the
  factor `λ(μ′w) − λ(−μ′z) − λ_r(d) + 1` of `1/j(μ)` vanishes;
* at `d ∈ r^ℤ` (the poles of `Θ_d` and of `λ_r(d)`): the residues cancel by Lemma P65.

So `F` has a removable singularity at every `d₀ ≠ 0` (`n23_F_removable`).
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.V89

variable {s : ℂ}

/-! ### Removable singularities of quotients -/

/-- A quotient `N/D` of analytic functions, `D` of order at most `1` at `x` and `N(x) = 0` if
`D(x) = 0`, has a removable singularity at `x`. -/
theorem n23_removable_div {N Dn : ℂ → ℂ} {x : ℂ} (hN : AnalyticAt ℂ N x)
    (hD : AnalyticAt ℂ Dn x) (hDo : meromorphicOrderAt Dn x ≤ 1) (h0 : Dn x = 0 → N x = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ (fun d ↦ N d / Dn d) =ᶠ[𝓝[≠] x] g := by
  by_cases hx : Dn x = 0
  · have hm : MeromorphicAt (fun d ↦ N d / Dn d) x := hN.meromorphicAt.fun_div hD.meromorphicAt
    refine ⟨toMeromorphicNFAt (fun d ↦ N d / Dn d) x,
      hm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp ?_,
      hm.eq_nhdsNE_toMeromorphicNFAt⟩
    rw [show (fun d ↦ N d / Dn d) = N / Dn from rfl,
      meromorphicOrderAt_div hN.meromorphicAt hD.meromorphicAt]
    have hN1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt N x := by
      rw [hN.meromorphicOrderAt_eq]
      have h1 : analyticOrderAt N x ≠ 0 := hN.analyticOrderAt_ne_zero.mpr (h0 hx)
      generalize analyticOrderAt N x = n at h1
      induction n using ENat.recTopCoe with
      | top => simp
      | coe m =>
        have hm : m ≠ 0 := by exact_mod_cast h1
        have : (1 : ℤ) ≤ (m : ℤ) := by omega
        rw [ENat.map_natCast]
        exact_mod_cast this
    generalize meromorphicOrderAt N x = a at hN1
    generalize meromorphicOrderAt Dn x = b at hDo
    induction b using WithTop.recTopCoe with
    | top => exact absurd hDo (by simp)
    | coe d =>
      induction a using WithTop.recTopCoe with
      | top => simp
      | coe m =>
        have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hN1
        have h2 : d ≤ (1 : ℤ) := by exact_mod_cast hDo
        have : ((0 : ℤ) : WithTop ℤ) ≤ ((m - d : ℤ) : WithTop ℤ) := by
          exact_mod_cast (by linarith : (0 : ℤ) ≤ m - d)
        simpa using this
  · exact ⟨fun d ↦ N d / Dn d, hN.fun_div hD hx, Eventually.of_forall fun _ ↦ rfl⟩

/-! ### The functions on the curve -/

/-- `z = −(ω/(sd))²` on the curve. -/
noncomputable def n23_cz (s ω d : ℂ) : ℂ := -(ω / (s * d)) ^ 2

/-- `K₁(μ′) − z∂_zR_μ′ − (λ(w) + 1)·R_μ′` on the curve. -/
noncomputable def n23_cA (s ω μ' d : ℂ) : ℂ :=
  n20_K1 (s ^ 4) μ' (n23_cz s ω d) - n23_cz s ω d * deriv (n20_R (s ^ 4) μ') (n23_cz s ω d) -
    (n20_lam (s ^ 4) (ω ^ 2) + 1) * n20_R (s ^ 4) μ' (n23_cz s ω d)

/-- `R_μ′` on the curve. -/
noncomputable def n23_cB (s ω μ' d : ℂ) : ℂ := n20_R (s ^ 4) μ' (n23_cz s ω d)

/-- `ρ(1/z)/J` on the curve. -/
noncomputable def n23_cE (s ω d : ℂ) : ℂ :=
  n20_rho (s ^ 4) (1 / n23_cz s ω d) / qPochhammerInf (s ^ 4) (s ^ 4)

/-- `X·j(μ)` on the curve: `μ′J³·j(μ/μ′)·j(μ′w)/(j(w)·j(−μ′z)·j(μ′))`. -/
noncomputable def n23_cXn (s ω μ' d : ℂ) : ℂ :=
  μ' * qPochhammerInf (s ^ 4) (s ^ 4) ^ 3 * jTheta (s ^ 4) (d ^ 2 * s ^ 2 / μ') *
    jTheta (s ^ 4) (μ' * ω ^ 2) /
    (jTheta (s ^ 4) (ω ^ 2) * jTheta (s ^ 4) (-(μ' * n23_cz s ω d)) * jTheta (s ^ 4) μ')

/-- `λ(μ′w) − λ(−μ′z) + 1` on the curve. -/
noncomputable def n23_cC (s ω μ' d : ℂ) : ℂ :=
  n20_lam (s ^ 4) (μ' * ω ^ 2) - n20_lam (s ^ 4) (-(μ' * n23_cz s ω d)) + 1

/-- The numerator of the Appell–Lerch part of `Ĝ_d` on the curve. -/
noncomputable def n23_cG1 (s ω d : ℂ) : ℂ :=
  qPochhammerInf (s ^ 4) (s ^ 4) / 2 *
    (n23_Hi s (-(ω / (s * d))) * alSum (-ω / s ^ 2 / d) (s ^ 2) d +
      n23_Hi s (ω / (s * d)) * alSum (ω / s ^ 2 / d) (s ^ 2) d)

/-- The part of `Ĝ_d` on the curve without poles. -/
noncomputable def n23_cG2 (s ω d : ℂ) : ℂ :=
  1 / 2 * (n23_Hi s (-(ω / (s * d))) * n23_Tt s (ω / (s * d)) +
    n23_Hi s (ω / (s * d)) * n23_Tt s (-(ω / (s * d))))

/-- `Ĝ_d` on the curve: `G₁/j_r(d) − G₂`. -/
theorem n23_Ghat_curve (hs0 : s ≠ 0) {d : ℂ} (hd0 : d ≠ 0) (ω : ℂ) :
    n23_Ghat s d (ω / (s * d)) = n23_cG1 s ω d / jTheta (s ^ 2) d - n23_cG2 s ω d := by
  have e1 : -(ω / (s * d)) / s = -ω / s ^ 2 / d := by field_simp
  have e2 : - -(ω / (s * d)) / s = ω / s ^ 2 / d := by field_simp
  rw [n23_Ghat, n23_That, n23_That, n23_Theta, n23_Theta, appellLerch, appellLerch, e1, e2,
    n23_cG1, n23_cG2]
  ring

/-- `X = X_n/j(μ)` on the curve. -/
theorem n23_X_curve (hs0 : s ≠ 0) {d : ℂ} (hd0 : d ≠ 0) (ω μ' : ℂ) :
    n23_X (s ^ 4) (d ^ 2 * s ^ 2) μ' (n23_cz s ω d) =
      n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2) := by
  have ec : d ^ 2 * s ^ 2 * n23_cz s ω d = -ω ^ 2 := n23_curve_mul hs0 hd0 ω
  have e1 : -(d ^ 2 * s ^ 2 * n23_cz s ω d) = ω ^ 2 := by rw [ec, neg_neg]
  have e2 : -(d ^ 2 * s ^ 2 * μ' * n23_cz s ω d) = μ' * ω ^ 2 := by
    linear_combination -μ' * ec
  rw [n23_X, n23_cXn, e1, e2]
  ring

/-- **`F` in terms of a second direction** `μ′`: for `d ≠ 0` with `μ = d²r ∉ Q^ℤ` and
`θ₁(μ′z) ≠ 0`,
`F = G₁/j_r(d) − G₂ − A − λ_r(d)·R_μ′ + (ρ(1/z)/J)·(X_n/j(μ))·(C − λ_r(d))`. -/
theorem n23_F_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {μ' : ℂ} (hμ'0 : μ' ≠ 0)
    (hμ' : ∀ k : ℤ, μ' ≠ (s ^ 4) ^ k) (h5 : jTheta (s ^ 4) (μ' * ω ^ 2) ≠ 0) {d : ℂ}
    (hd0 : d ≠ 0) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k)
    (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d) ≠ 0) :
    n23_F s ω d = n23_cG1 s ω d / jTheta (s ^ 2) d - n23_cG2 s ω d - n23_cA s ω μ' d -
      n20_lam (s ^ 2) d * n23_cB s ω μ' d +
      n23_cE s ω d * (n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2)) *
        (n23_cC s ω μ' d - n20_lam (s ^ 2) d) := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hμ0 : d ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0)
  have hz : n23_cz s ω d ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hω0 (mul_ne_zero hs0 hd0)))
  have ec : d ^ 2 * s ^ 2 * n23_cz s ω d = -ω ^ 2 := n23_curve_mul hs0 hd0 ω
  have e1 : -(d ^ 2 * s ^ 2 * n23_cz s ω d) = ω ^ 2 := by rw [ec, neg_neg]
  have e2 : -(d ^ 2 * s ^ 2 * μ' * n23_cz s ω d) = μ' * ω ^ 2 := by
    linear_combination -μ' * ec
  have hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * n23_cz s ω d) ≠ 0 := by
    rw [n20_theta, e1]; exact hω
  have h5' : jTheta (s ^ 4) (-(d ^ 2 * s ^ 2 * μ' * n23_cz s ω d)) ≠ 0 := by rwa [e2]
  have key := n23_U_add_change hQ0 hQ hμ0 hμ hμ'0 hμ' hz hθ hθ' h5' (n20_lam (s ^ 2) d)
  rw [e1, e2, n23_X_curve hs0 hd0] at key
  have hD : n23_F s ω d = n23_Ghat s d (ω / (s * d)) -
      (n20_U (s ^ 4) (d ^ 2 * s ^ 2) (n23_cz s ω d) +
        (n20_lam (s ^ 2) d - 1 / 2 - n20_lam (s ^ 4) (d ^ 2 * s ^ 2)) *
          n20_R (s ^ 4) (d ^ 2 * s ^ 2) (n23_cz s ω d)) := by
    rw [n23_F, n23_D, n23_tau, n23_cz]
    ring
  rw [hD, key, n23_Ghat_curve hs0 hd0, n23_cA, n23_cB, n23_cE, n23_cC]
  ring

/-! ### Elementary facts on the lattices of exponents -/

/-- `((s²)^m)² = (s⁴)^m`. -/
theorem n23_sq_zpow (s : ℂ) (m : ℤ) : ((s ^ 2) ^ m) ^ 2 = (s ^ 4) ^ m := by
  rw [← zpow_natCast ((s ^ 2) ^ m) 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul]

/-- `s² ∉ (s⁴)^ℤ` for `0 < |s| < 1`. -/
theorem n23_sq_ne_zpow (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (n : ℤ) : s ^ 2 ≠ (s ^ 4) ^ n := fun h ↦ by
  have h1 : ‖s‖ ^ (2 : ℤ) = ‖s‖ ^ (4 * n) := by
    have := congrArg norm h
    rw [norm_pow, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_natCast ‖s‖ 4, ← zpow_mul] at this
    exact_mod_cast this
  have h2 := zpow_right_injective₀ (norm_pos_iff.mpr hs0) hs.ne h1
  omega

/-- If `j(ω²; Q) ≠ 0`, then `±ω/s² ∉ r^ℤ·r^m`. -/
theorem n23_u_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0)
    (m k : ℤ) : ω / s ^ 2 / (s ^ 2) ^ m ≠ (s ^ 2) ^ k ∧ -ω / s ^ 2 / (s ^ 2) ^ m ≠ (s ^ 2) ^ k := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have key : ∀ ε : ℂ, ε ^ 2 = 1 → ε * ω / s ^ 2 / (s ^ 2) ^ m ≠ (s ^ 2) ^ k := fun ε hε h ↦ by
    have h1 : ε * ω = (s ^ 2) ^ (k + m + 1) := by
      rw [zpow_add_one₀ hr0, zpow_add₀ hr0, ← h]
      field_simp
    have h2 : ω ^ 2 = (s ^ 4) ^ (k + m + 1) := by
      rw [← n23_sq_zpow, ← h1, mul_pow, hε, one_mul]
    exact hω (by rw [h2, jTheta_zpow (pow_ne_zero 4 hs0) (n23_norm_four_lt hs)])
  refine ⟨?_, ?_⟩
  · have := key 1 (by norm_num)
    rwa [one_mul] at this
  · have := key (-1) (by norm_num)
    rwa [neg_one_mul] at this

/-- `R_{Bᵏμ} = R_μ`. -/
theorem n23_R_zpow_mul {B : ℂ} (hB0 : B ≠ 0) (k : ℤ) (μ z : ℂ) :
    n20_R B (B ^ k * μ) z = n20_R B μ z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hB0, mul_comm (B ^ (k : ℤ)) B, mul_assoc, n23_R_mul hB0, ih]
  | pred k ih =>
    rw [← n23_R_mul hB0 (B ^ (-(k : ℤ) - 1) * μ), ← mul_assoc, ← zpow_one_add₀ hB0,
      show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih]

/-- `qᵏ·j′(qᵏ) = −(−1)ᵏq^{−k(k−1)/2}·(q; q)∞³`. -/
theorem n23_deriv_jTheta_zpow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    q ^ k * deriv (jTheta q) (q ^ k) =
      -((-1) ^ k * q ^ (-zChoose2 k) * qPochhammerInf q q ^ 3) := by
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ hq0
  have hd : HasDerivAt (jTheta q) (deriv (jTheta q) (q ^ k)) (q ^ k * 1) := by
    rw [mul_one]; exact (differentiableAt_jTheta hq hqk).hasDerivAt
  have hL : HasDerivAt (fun z : ℂ ↦ jTheta q (q ^ k * z))
      (deriv (jTheta q) (q ^ k) * (q ^ k * 1)) 1 :=
    hd.comp (1 : ℂ) ((hasDerivAt_id' (1 : ℂ)).const_mul (q ^ k))
  have hz := hasDerivAt_zpow (-k) (1 : ℂ) (Or.inl one_ne_zero)
  have hR := ((hz.const_mul ((-1) ^ k * q ^ (-zChoose2 k))).fun_mul
    (n20c_hasDerivAt_jTheta_one hq))
  have hev : (fun z : ℂ ↦ jTheta q (q ^ k * z)) =ᶠ[𝓝 1]
      fun z ↦ (-1) ^ k * q ^ (-zChoose2 k) * z ^ (-k) * jTheta q z := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
    exact jTheta_zpow_mul hq0 hq hz k
  have key := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [jTheta_one hq] at key
  simp only [one_zpow, mul_one, mul_zero, zero_add] at key
  linear_combination key

/-! ### Analyticity on the curve -/

section analytic

variable {ω μ' d₀ : ℂ}

theorem n23_analyticAt_cζ (hs0 : s ≠ 0) (hd0 : d₀ ≠ 0) (ω : ℂ) :
    AnalyticAt ℂ (fun d : ℂ ↦ ω / (s * d)) d₀ :=
  analyticAt_const.fun_div (analyticAt_const.fun_mul analyticAt_id) (mul_ne_zero hs0 hd0)

theorem n23_analyticAt_cz (hs0 : s ≠ 0) (hd0 : d₀ ≠ 0) (ω : ℂ) :
    AnalyticAt ℂ (n23_cz s ω) d₀ :=
  ((n23_analyticAt_cζ hs0 hd0 ω).fun_pow 2).fun_neg

theorem n23_cz_ne (hs0 : s ≠ 0) (hω0 : ω ≠ 0) (hd0 : d₀ ≠ 0) : n23_cz s ω d₀ ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hω0 (mul_ne_zero hs0 hd0)))

theorem n23_analyticAt_cA (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0) (hμ'0 : μ' ≠ 0)
    (hμ' : ∀ k : ℤ, μ' ≠ (s ^ 4) ^ k) (hd0 : d₀ ≠ 0)
    (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0) : AnalyticAt ℂ (n23_cA s ω μ') d₀ := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hz := n23_cz_ne hs0 hω0 hd0
  have hc := n23_analyticAt_cz hs0 hd0 ω
  have h1 : AnalyticAt ℂ (fun d ↦ n20_K1 (s ^ 4) μ' (n23_cz s ω d)) d₀ :=
    (n23_analyticAt_K1 hQ0 hQ hμ'0 hμ' hz hθ').comp hc
  have h2 : AnalyticAt ℂ (fun d ↦ deriv (n20_R (s ^ 4) μ') (n23_cz s ω d)) d₀ :=
    (n23_analyticAt_deriv_R hQ0 hQ hμ'0 hμ' hz hθ').comp hc
  have h3 : AnalyticAt ℂ (fun d ↦ n20_R (s ^ 4) μ' (n23_cz s ω d)) d₀ :=
    (n23_analyticAt_R hQ0 hQ hμ'0 hμ' hz hθ').comp hc
  exact (h1.fun_sub (hc.fun_mul h2)).fun_sub (analyticAt_const.fun_mul h3)

theorem n23_analyticAt_cB (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0) (hμ'0 : μ' ≠ 0)
    (hμ' : ∀ k : ℤ, μ' ≠ (s ^ 4) ^ k) (hd0 : d₀ ≠ 0)
    (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0) : AnalyticAt ℂ (n23_cB s ω μ') d₀ :=
  (n23_analyticAt_R (pow_ne_zero 4 hs0) (n23_norm_four_lt hs) hμ'0 hμ'
    (n23_cz_ne hs0 hω0 hd0) hθ').comp (n23_analyticAt_cz hs0 hd0 ω)

theorem n23_analyticAt_cE (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0) (hd0 : d₀ ≠ 0) :
    AnalyticAt ℂ (n23_cE s ω) d₀ := by
  have h1 : AnalyticAt ℂ (fun d ↦ 1 / n23_cz s ω d) d₀ :=
    analyticAt_const.fun_div (n23_analyticAt_cz hs0 hd0 ω) (n23_cz_ne hs0 hω0 hd0)
  have h2 : AnalyticAt ℂ (fun d ↦ n20_rho (s ^ 4) (1 / n23_cz s ω d)) d₀ :=
    (n23_analyticAt_rho (pow_ne_zero 4 hs0) (n23_norm_four_lt hs) _).comp h1
  exact h2.fun_div analyticAt_const (qPochhammerInf_self_ne_zero (n23_norm_four_lt hs))

theorem n23_analyticAt_jmu (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hd0 : d₀ ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    AnalyticAt ℂ (fun d : ℂ ↦ jTheta (s ^ 4) (d ^ 2 * s ^ 2 / c)) d₀ := by
  have h1 : AnalyticAt ℂ (fun d : ℂ ↦ d ^ 2 * s ^ 2 / c) d₀ :=
    ((analyticAt_id.fun_pow 2).fun_mul analyticAt_const).fun_div analyticAt_const hc
  have h0 : AnalyticAt ℂ (jTheta (s ^ 4)) (d₀ ^ 2 * s ^ 2 / c) :=
    analyticAt_jTheta (n23_norm_four_lt hs)
      (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0)) hc)
  exact AnalyticAt.comp (f := fun d : ℂ ↦ d ^ 2 * s ^ 2 / c) h0 h1

theorem n23_analyticAt_jmu_one (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hd0 : d₀ ≠ 0) :
    AnalyticAt ℂ (fun d : ℂ ↦ jTheta (s ^ 4) (d ^ 2 * s ^ 2)) d₀ := by
  have h := n23_analyticAt_jmu hs0 hs hd0 (one_ne_zero)
  simpa using h

theorem n23_analyticAt_cXn (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ (s ^ 4) ^ k)
    (hd0 : d₀ ≠ 0) (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0) :
    AnalyticAt ℂ (n23_cXn s ω μ') d₀ := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have h1 := n23_analyticAt_jmu hs0 hs hd0 hμ'0
  have h2 : AnalyticAt ℂ (fun d ↦ jTheta (s ^ 4) (-(μ' * n23_cz s ω d))) d₀ :=
    (n23_analyticAt_theta_mul hQ hμ'0 (n23_cz_ne hs0 hω0 hd0)).comp
      (n23_analyticAt_cz hs0 hd0 ω)
  have hj4 := jTheta_ne_zero hQ0 hQ hμ'0 hμ'
  exact ((analyticAt_const.fun_mul h1).fun_mul analyticAt_const).fun_div
    ((analyticAt_const.fun_mul h2).fun_mul analyticAt_const)
    (mul_ne_zero (mul_ne_zero hω hθ') hj4)

theorem n23_analyticAt_cC (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0) (hμ'0 : μ' ≠ 0)
    (hd0 : d₀ ≠ 0) (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0) :
    AnalyticAt ℂ (n23_cC s ω μ') d₀ := by
  have h2 : AnalyticAt ℂ (fun d ↦ n20_lam (s ^ 4) (-(μ' * n23_cz s ω d))) d₀ :=
    (n23_analyticAt_lam_neg_mul (n23_norm_four_lt hs) hμ'0 (n23_cz_ne hs0 hω0 hd0) hθ').comp
      (n23_analyticAt_cz hs0 hd0 ω)
  exact (analyticAt_const.fun_sub h2).fun_add analyticAt_const

theorem n23_analyticAt_cG1 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) (hd0 : d₀ ≠ 0) : AnalyticAt ℂ (n23_cG1 s ω) d₀ := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_norm_sq_lt hs
  have hζ := n23_analyticAt_cζ hs0 hd0 ω
  have hH := n23_differentiable_Hi hs0 hs
  have hu := fun k : ℤ ↦ n23_u_ne hs0 hs hω 0 k
  simp only [zpow_zero, div_one] at hu
  have h1 : AnalyticAt ℂ (fun d ↦ n23_Hi s (-(ω / (s * d)))) d₀ := (hH.analyticAt _).comp hζ.fun_neg
  have h2 : AnalyticAt ℂ (fun d ↦ n23_Hi s (ω / (s * d))) d₀ := (hH.analyticAt _).comp hζ
  have h3 : AnalyticAt ℂ (fun d ↦ alSum (-ω / s ^ 2 / d) (s ^ 2) d) d₀ :=
    (n23_differentiableOn_alSum_curve hr0 hr
      (div_ne_zero (neg_ne_zero.mpr hω0) hr0) fun k ↦ (hu k).2).analyticAt
      (isOpen_compl_singleton.mem_nhds hd0)
  have h4 : AnalyticAt ℂ (fun d ↦ alSum (ω / s ^ 2 / d) (s ^ 2) d) d₀ :=
    (n23_differentiableOn_alSum_curve hr0 hr
      (div_ne_zero hω0 hr0) fun k ↦ (hu k).1).analyticAt
      (isOpen_compl_singleton.mem_nhds hd0)
  exact analyticAt_const.fun_mul ((h1.fun_mul h3).fun_add (h2.fun_mul h4))

theorem n23_analyticAt_cG2 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hd0 : d₀ ≠ 0) (ω : ℂ) :
    AnalyticAt ℂ (n23_cG2 s ω) d₀ := by
  have hζ := n23_analyticAt_cζ hs0 hd0 ω
  have hH := n23_differentiable_Hi hs0 hs
  have hT := n23_differentiable_Tt hs0 hs
  have h1 : AnalyticAt ℂ (fun d ↦ n23_Hi s (-(ω / (s * d)))) d₀ := (hH.analyticAt _).comp hζ.fun_neg
  have h2 : AnalyticAt ℂ (fun d ↦ n23_Hi s (ω / (s * d))) d₀ := (hH.analyticAt _).comp hζ
  have h3 : AnalyticAt ℂ (fun d ↦ n23_Tt s (ω / (s * d))) d₀ := (hT.analyticAt _).comp hζ
  have h4 : AnalyticAt ℂ (fun d ↦ n23_Tt s (-(ω / (s * d)))) d₀ := (hT.analyticAt _).comp hζ.fun_neg
  exact analyticAt_const.fun_mul ((h1.fun_mul h3).fun_add (h2.fun_mul h4))

end analytic

/-! ### The cancellation at `d ∈ r^ℤ` -/

/-- At `d₀ = rᵐ` the residues of `Θ_d` and of `λ_r(d)·R_μ` cancel (Lemma P65):
`G₁(d₀) = d₀·j_r′(d₀)·R_{μ₀}(z₀)`, with `R_{μ₀} = R_μ′ + (ρ(1/z)/J)·X`. -/
theorem n23_cancel (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {μ' : ℂ} (hμ'0 : μ' ≠ 0)
    (hμ' : ∀ k : ℤ, μ' ≠ (s ^ 4) ^ k) (m : ℤ)
    (hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω ((s ^ 2) ^ m)) ≠ 0) :
    n23_cG1 s ω ((s ^ 2) ^ m) - (s ^ 2) ^ m * deriv (jTheta (s ^ 2)) ((s ^ 2) ^ m) *
      (n23_cB s ω μ' ((s ^ 2) ^ m) + n23_cE s ω ((s ^ 2) ^ m) *
        (n23_cXn s ω μ' ((s ^ 2) ^ m) / jTheta (s ^ 4) (((s ^ 2) ^ m) ^ 2 * s ^ 2))) = 0 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_norm_sq_lt hs
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hd0 : (s ^ 2) ^ m ≠ 0 := zpow_ne_zero _ hr0
  have hz := n23_cz_ne hs0 hω0 hd0
  have hμ₀ : ∀ k : ℤ, ((s ^ 2) ^ m) ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k := fun k h ↦ by
    refine n23_sq_ne_zpow hs0 hs (k - m) ?_
    rw [zpow_sub₀ hQ0, ← h, n23_sq_zpow]
    field_simp
  have hμ₀0 : ((s ^ 2) ^ m) ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) hr0
  have hθ : n20_theta (s ^ 4) (((s ^ 2) ^ m) ^ 2 * s ^ 2 * n23_cz s ω ((s ^ 2) ^ m)) ≠ 0 := by
    rw [n23_cz, n23_curve_mul hs0 hd0, n20_theta, neg_neg]; exact hω
  have hX := n23_X_curve hs0 hd0 ω μ'
  have hsub := n23_R_sub hQ0 hQ hμ₀0 hμ₀ hμ'0 hμ' hz hθ hθ'
  -- `R_μ′ + (ρ/J)·X = R_{μ₀} = R_r`
  have hR : n23_cB s ω μ' ((s ^ 2) ^ m) + n23_cE s ω ((s ^ 2) ^ m) *
      (n23_cXn s ω μ' ((s ^ 2) ^ m) / jTheta (s ^ 4) (((s ^ 2) ^ m) ^ 2 * s ^ 2)) =
      n20_R (s ^ 4) (s ^ 2) (n23_cz s ω ((s ^ 2) ^ m)) := by
    rw [← hX, n23_cB, n23_cE, ← n23_R_zpow_mul hQ0 m (s ^ 2), ← n23_sq_zpow]
    linear_combination -hsub
  -- Lemma P65
  have hu := fun k : ℤ ↦ n23_u_ne hs0 hs hω m k
  have hxp0 : ω / s ^ 2 / (s ^ 2) ^ m ≠ 0 := div_ne_zero (div_ne_zero hω0 hr0) hd0
  have hxm0 : -ω / s ^ 2 / (s ^ 2) ^ m ≠ 0 :=
    div_ne_zero (div_ne_zero (neg_ne_zero.mpr hω0) hr0) hd0
  have hjp := jTheta_ne_zero hr0 hr hxp0 fun k ↦ (hu k).1
  have hjm := jTheta_ne_zero hr0 hr hxm0 fun k ↦ (hu k).2
  have e1 : ω / (s * (s ^ 2) ^ m) / s = ω / s ^ 2 / (s ^ 2) ^ m := by field_simp
  have e2 : -(ω / (s * (s ^ 2) ^ m)) / s = -ω / s ^ 2 / (s ^ 2) ^ m := by field_simp
  have hP := n23_lemmaP65 hs0 hs (ζ := ω / (s * (s ^ 2) ^ m))
    (div_ne_zero hω0 (mul_ne_zero hs0 hd0)) (by rw [e1]; exact hjp) (by rw [e2]; exact hjm)
  rw [e1, e2] at hP
  -- the Appell–Lerch sums at `d = rᵐ`
  have hal : ∀ x : ℂ, x ≠ 0 → (∀ k : ℤ, x ≠ (s ^ 2) ^ k) →
      alSum x (s ^ 2) ((s ^ 2) ^ m) = (-1) ^ m * (s ^ 2) ^ (-zChoose2 m) *
        (-(qPochhammerInf (s ^ 2) (s ^ 2) ^ 3) / jTheta (s ^ 2) x) := fun x hx0 hx ↦ by
    have h := n23_alSum_zpow_mul hr0 hr (x := x) (one_ne_zero : (1 : ℂ) ≠ 0) m
    rw [mul_one, one_zpow, mul_one, n23_alSum_one hr0 hr hx0 hx] at h
    exact h
  have hD := n23_deriv_jTheta_zpow hr0 hr m
  rw [hR, n23_cz, hP, n23_cG1, hal _ hxp0 fun k ↦ (hu k).1, hal _ hxm0 fun k ↦ (hu k).2, hD]
  ring

/-! ### The removable singularities -/

/-- `j(d²r; Q)` has order at most `1` at every `d₀ ≠ 0`. -/
theorem n23_order_jmu_le (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d₀ : ℂ} (hd0 : d₀ ≠ 0) :
    meromorphicOrderAt (fun d : ℂ ↦ jTheta (s ^ 4) (d ^ 2 * s ^ 2)) d₀ ≤ 1 := by
  have hg : AnalyticAt ℂ (fun d : ℂ ↦ d ^ 2 * s ^ 2) d₀ :=
    (analyticAt_id.fun_pow 2).fun_mul analyticAt_const
  have hd : HasDerivAt (fun d : ℂ ↦ d ^ 2 * s ^ 2) (2 * d₀ ^ 1 * s ^ 2) d₀ :=
    (hasDerivAt_pow 2 d₀).mul_const (s ^ 2)
  have hg' : deriv (fun d : ℂ ↦ d ^ 2 * s ^ 2) d₀ ≠ 0 := by
    rw [hd.deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 1 hd0)) (pow_ne_zero 2 hs0)
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := jTheta (s ^ 4)) hg hg'
  rw [show (fun d : ℂ ↦ jTheta (s ^ 4) (d ^ 2 * s ^ 2)) =
    jTheta (s ^ 4) ∘ fun d : ℂ ↦ d ^ 2 * s ^ 2 from rfl, h]
  exact meromorphicOrderAt_jTheta_le (pow_ne_zero 4 hs0) (n23_norm_four_lt hs)
    (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0))

/-- **`F` has only removable singularities** on `ℂ ∖ {0}` (v90, the two residue computations
in the proof of Theorem 92). -/
theorem n23_F_removable (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {d₀ : ℂ} (hd0 : d₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g d₀ ∧ n23_F s ω =ᶠ[𝓝[≠] d₀] g := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_norm_sq_lt hs
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hz := n23_cz_ne hs0 hω0 hd0
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  -- the second direction
  obtain ⟨μ', hμ'0, hμ', hc1, hc2, -⟩ :=
    n20c_exists_dir (s ^ 4) (-1 / n23_cz s ω d₀) (1 / ω ^ 2) 1
  have hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0 := by
    refine jTheta_ne_zero hQ0 hQ (neg_ne_zero.mpr (mul_ne_zero hμ'0 hz)) fun k h ↦ hc1 k ?_
    rw [← h]; field_simp
  have ht0 : μ' * ω ^ 2 ≠ 0 := mul_ne_zero hμ'0 hω2
  have h5 : jTheta (s ^ 4) (μ' * ω ^ 2) ≠ 0 := by
    refine jTheta_ne_zero hQ0 hQ ht0 fun k h ↦ hc2 k ?_
    rw [← h]; field_simp
  -- the analytic pieces
  have aG1 := n23_analyticAt_cG1 hs0 hs hω0 hω hd0
  have aG2 := n23_analyticAt_cG2 hs0 hs hd0 ω
  have aA := n23_analyticAt_cA hs0 hs hω0 hμ'0 hμ' hd0 hθ'
  have aB := n23_analyticAt_cB hs0 hs hω0 hμ'0 hμ' hd0 hθ'
  have aE := n23_analyticAt_cE hs0 hs hω0 hd0
  have aX := n23_analyticAt_cXn hs0 hs hω0 hω hμ'0 hμ' hd0 hθ'
  have aC := n23_analyticAt_cC hs0 hs hω0 hμ'0 hd0 hθ'
  have aJ := n23_analyticAt_jmu_one hs0 hs hd0
  have aj := analyticAt_jTheta hr hd0
  -- the formula of `n23_F_eq` on a punctured neighbourhood
  have hθc : ContinuousAt (fun d ↦ jTheta (s ^ 4) (-(μ' * n23_cz s ω d))) d₀ :=
    ((n23_analyticAt_theta_mul hQ hμ'0 hz).comp (n23_analyticAt_cz hs0 hd0 ω)).continuousAt
  have ev1 : ∀ᶠ d in 𝓝[≠] d₀, n20_theta (s ^ 4) (μ' * n23_cz s ω d) ≠ 0 :=
    (hθc.eventually_ne hθ').filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ d in 𝓝[≠] d₀, d ≠ 0 :=
    (continuousAt_id.eventually_ne hd0).filter_mono nhdsWithin_le_nhds
  have ev3 : ∀ᶠ d in 𝓝[≠] d₀, jTheta (s ^ 4) (d ^ 2 * s ^ 2) ≠ 0 := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero aJ.meromorphicAt).mp fun h ↦ ?_
    have := n23_order_jmu_le hs0 hs hd0
    rw [h] at this
    exact absurd this (by simp)
  have hF : ∀ᶠ d in 𝓝[≠] d₀, n23_F s ω d =
      n23_cG1 s ω d / jTheta (s ^ 2) d - n23_cG2 s ω d - n23_cA s ω μ' d -
      n20_lam (s ^ 2) d * n23_cB s ω μ' d +
      n23_cE s ω d * (n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2)) *
        (n23_cC s ω μ' d - n20_lam (s ^ 2) d) := by
    filter_upwards [ev1, ev2, ev3] with d h1 h2 h3
    exact n23_F_eq hs0 hs hω0 hω hμ'0 hμ' h5 h2
      (fun k hk ↦ h3 (hk ▸ jTheta_zpow hQ0 hQ k)) h1
  by_cases hj : jTheta (s ^ 2) d₀ = 0
  · -- `d₀ ∈ r^ℤ`
    obtain ⟨m, rfl⟩ := (jTheta_eq_zero_iff hr0 hr hd0).mp hj
    have hJ0 : jTheta (s ^ 4) (((s ^ 2) ^ m) ^ 2 * s ^ 2) ≠ 0 := by
      refine jTheta_ne_zero hQ0 hQ (mul_ne_zero (pow_ne_zero 2 hd0) hr0) fun k h ↦ ?_
      refine n23_sq_ne_zpow hs0 hs (k - m) ?_
      rw [zpow_sub₀ hQ0, ← h, n23_sq_zpow]
      field_simp
    have aN : AnalyticAt ℂ (fun d ↦ n23_cG1 s ω d - d * deriv (jTheta (s ^ 2)) d *
        (n23_cB s ω μ' d + n23_cE s ω d *
          (n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2)))) ((s ^ 2) ^ m) :=
      aG1.fun_sub ((analyticAt_id.fun_mul aj.deriv).fun_mul
        (aB.fun_add (aE.fun_mul (aX.fun_div aJ hJ0))))
    obtain ⟨g, hg, hge⟩ := n23_removable_div aN aj
      (meromorphicOrderAt_jTheta_le hr0 hr hd0)
      (fun _ ↦ n23_cancel hs0 hs hω0 hω hμ'0 hμ' m hθ')
    refine ⟨fun d ↦ g d + (n23_cE s ω d * (n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2)) *
      n23_cC s ω μ' d - n23_cG2 s ω d - n23_cA s ω μ' d),
      hg.fun_add ((((aE.fun_mul (aX.fun_div aJ hJ0)).fun_mul aC).fun_sub aG2).fun_sub aA), ?_⟩
    filter_upwards [hF, hge] with d h1 h2
    rw [h1, ← h2, n20_lam]
    ring
  · -- `d₀ ∉ r^ℤ`
    have aL : AnalyticAt ℂ (n20_lam (s ^ 2)) d₀ := n23_analyticAt_lam hr hd0 hj
    have aN : AnalyticAt ℂ (fun d ↦ n23_cE s ω d * n23_cXn s ω μ' d *
        (n23_cC s ω μ' d - n20_lam (s ^ 2) d)) d₀ :=
      (aE.fun_mul aX).fun_mul (aC.fun_sub aL)
    obtain ⟨g, hg, hge⟩ := n23_removable_div aN aJ (n23_order_jmu_le hs0 hs hd0) (fun h0 ↦ by
      obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hQ0 hQ
        (mul_ne_zero (pow_ne_zero 2 hd0) hr0)).mp h0
      have ec : d₀ ^ 2 * s ^ 2 * n23_cz s ω d₀ = -ω ^ 2 := n23_curve_mul hs0 hd0 ω
      have hQk : (s ^ 4) ^ k ≠ 0 := zpow_ne_zero _ hQ0
      have e : -(μ' * n23_cz s ω d₀) = μ' * ω ^ 2 * (s ^ 4) ^ (-k) := by
        rw [hk] at ec
        have hcz : n23_cz s ω d₀ = -ω ^ 2 / (s ^ 4) ^ k := by
          rw [eq_div_iff hQk]; linear_combination ec
        rw [zpow_neg, hcz]
        field_simp
      have h1 := n23_lam_mul_zpow hQ0 hQ ht0 h5 (-k)
      have h2 := n23_lam_sqrt_inv hs0 hs hk
      rw [n23_cC, e, h1, h2]
      push_cast
      ring)
    refine ⟨fun d ↦ n23_cG1 s ω d / jTheta (s ^ 2) d - n23_cG2 s ω d - n23_cA s ω μ' d -
      n20_lam (s ^ 2) d * n23_cB s ω μ' d + g d,
      ((((aG1.fun_div aj hj).fun_sub aG2).fun_sub aA).fun_sub (aL.fun_mul aB)).fun_add hg, ?_⟩
    filter_upwards [hF, hge] with d h1 h2
    rw [h1, ← h2]
    ring

end MockTheta.N23
