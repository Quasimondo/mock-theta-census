module

public import MockTheta.N20T79a
public import MockTheta.N23T90Poles
public import MockTheta.N14T74c
public import MockTheta.T5078d
import Mathlib.Tactic

/-!
# The `q`-Borel sums `f_μ` of v79: definitions

Notation of `docs/addendum-v79.md` (base `Q`, `0 < |Q| < 1`):

* `n26_t77_theta`: `θ₁(x) = Σ_{n∈ℤ} Q^{n(n−1)/2}xⁿ` (`= j(−x; Q)`, `n26_t77_theta_eq`);
* `h_n = −½Q^{−n(n+1)/2}/(−Q; Q)_n` is `MockTheta.T5.cH` (v78);
* `n26_t77_phi`: the `q`-Borel transform
  `φ_∞(ξ) = −(1/(2(−Q; Q)∞))·Σ_{j≥0} Q^{j(j+1)/2}/((Q; Q)_j(1 − ξQ^{j−1}))`, which is
  `Σ_n h_n Q^{n(n−1)/2}ξⁿ` for `|ξ| < |Q|` (`n26_t77_hasSum_phi`);
* `n26_t77_H`, `n26_t77_f`: `H_μ(x) = Σ_{n∈ℤ} φ_∞(μQ^{−n})/θ₁(μQ^{−n}/x)` and
  `f_μ(z) = z⁻¹·H_μ(1/z)`.

These are the objects of v81 (`MockTheta.N20T78`: the equation with a parameter `s`, the sums
`g_ν`) at `s = 1`: `h_n = n20_h Q 1 n`, `φ_∞ = n20_phi Q 1`, `H_μ = n20_H Q 1 μ`,
`f_μ = n20_g Q 1 μ` (`n26_t77_h_eq`, `n26_t77_phi_eq`, `n26_t77_H_eq`, `n26_t77_f_eq`); the
lattice sums `Ψ^{(1)}_n`, `ν^{(1)}_n` of v82 are `Ψ_n`, `ν_n` (`n26_t77_Psi_eq`,
`n26_t77_nu_eq`). The file also has the local form of `f_μ` at its poles
(`n26_t77_analyticAt_f`, `n26_t77_simple_pole`).
-/

@[expose] public section

namespace MockTheta.N26

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.N23 MockTheta.T5

variable {Q μ : ℂ}

/-! ### Definitions -/

/-- `θ₁(x) = Σ_{n∈ℤ} Q^{n(n−1)/2}xⁿ` (v79). -/
noncomputable def n26_t77_theta (Q x : ℂ) : ℂ := ∑' n : ℤ, Q ^ zChoose2 n * x ^ n

/-- The `q`-Borel transform
`φ_∞(ξ) = −(1/(2(−Q; Q)∞))·Σ_{j≥0} Q^{j(j+1)/2}/((Q; Q)_j(1 − ξQ^{j−1}))` (v79, §0 item 1). -/
noncomputable def n26_t77_phi (Q ξ : ℂ) : ℂ :=
  -(1 / (2 * qPochhammerInf (-Q) Q)) * ∑' j : ℕ, Q ^ (j + 1).choose 2 /
    (qPochhammer Q Q j * (1 - ξ * Q ^ ((j : ℤ) - 1)))

/-- `H_μ(x) = Σ_{n∈ℤ} φ_∞(μQ^{−n})/θ₁(μQ^{−n}/x)` (v79). -/
noncomputable def n26_t77_H (Q μ x : ℂ) : ℂ :=
  ∑' n : ℤ, n26_t77_phi Q (μ * Q ^ (-n)) / n26_t77_theta Q (μ * Q ^ (-n) / x)

/-- The `q`-Borel sum `f_μ(z) = z⁻¹·H_μ(1/z)` in the direction `μ` (v79). -/
noncomputable def n26_t77_f (Q μ z : ℂ) : ℂ := z⁻¹ * n26_t77_H Q μ (1 / z)

/-! ### The objects of v81, v82 at `s = 1` -/

/-- `θ₁(x) = j(−x; Q)` for `x ≠ 0`. -/
theorem n26_t77_theta_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    n26_t77_theta Q x = n20_theta Q x := by
  rw [n20_theta, ← n14_ctheta_eq hQ0 hQ hx]
  rfl

/-- The series of `θ₁(x)` converges absolutely for `x ≠ 0`, to `j(−x; Q)`. -/
theorem n26_t77_hasSum_theta (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    Summable (fun n : ℤ ↦ ‖Q ^ zChoose2 n * x ^ n‖) ∧
    HasSum (fun n : ℤ ↦ Q ^ zChoose2 n * x ^ n) (n14_j (-x) Q) := by
  have h := MockTheta.V76C.summable_norm_theta hQ0 hQ hx
  refine ⟨h, ?_⟩
  have h2 := h.of_norm.hasSum
  rwa [show ∑' n : ℤ, Q ^ zChoose2 n * x ^ n = n14_j (-x) Q from
    n26_t77_theta_eq hQ0 hQ hx] at h2

/-- `1 + Qⁿ ≠ 0` for `n ≥ 0`: the parameter `s = 1` is admissible in v81. -/
theorem n26_t77_one_add_ne (hQ : ‖Q‖ < 1) (n : ℕ) : 1 + 1 * Q ^ n ≠ 0 := by
  rcases n with _ | n
  · norm_num
  · rw [one_mul]
    exact one_add_pow_ne_zero hQ n

/-- `(−1; Q)∞ = 2(−Q; Q)∞`. -/
theorem n26_t77_qinf_neg_one (hQ : ‖Q‖ < 1) :
    qPochhammerInf (-1) Q = 2 * qPochhammerInf (-Q) Q := by
  rw [qPochhammerInf_eq_one_sub_mul _ hQ, neg_one_mul]
  norm_num

/-- `(−Q; Q)∞ ≠ 0`. -/
theorem n26_t77_qinf_ne (hQ : ‖Q‖ < 1) : qPochhammerInf (-Q) Q ≠ 0 :=
  MockTheta.V76C.qinf_ne hQ (by rwa [norm_neg])

/-- `(−1; Q)_{n+1} = 2(−Q; Q)_n`. -/
theorem n26_t77_qPochhammer_neg_one (Q : ℂ) (n : ℕ) :
    qPochhammer (-1) Q (n + 1) = 2 * qPochhammer (-Q) Q n := by
  rw [qPochhammer, qPochhammer, prod_range_succ', pow_zero, mul_comm]
  congr 1
  · norm_num
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring

/-- `h_n` of v78, v79 is `h_n` of v81 at `s = 1`. -/
theorem n26_t77_h_eq (Q : ℂ) (n : ℕ) : cH Q n = n20_h Q 1 n := by
  rw [cH, n20_h, n26_t77_qPochhammer_neg_one]
  ring

/-- `φ_∞` is the Borel transform of v81 at `s = 1`. -/
theorem n26_t77_phi_eq (hQ : ‖Q‖ < 1) (ξ : ℂ) : n26_t77_phi Q ξ = n20_phi Q 1 ξ := by
  rw [n26_t77_phi, n20_phi, n26_t77_qinf_neg_one hQ]
  simp only [one_pow, mul_one]

/-- `H_μ` is `H_ν` of v81 at `s = 1`. -/
theorem n26_t77_H_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    n26_t77_H Q μ x = n20_H Q 1 μ x := by
  rw [n26_t77_H, n20_H]
  refine tsum_congr fun n ↦ ?_
  rw [n26_t77_phi_eq hQ,
    n26_t77_theta_eq hQ0 hQ (div_ne_zero (mul_ne_zero hμ0 (zpow_ne_zero _ hQ0)) hx)]

/-- `f_μ` is `g_ν` of v81 at `s = 1`. -/
theorem n26_t77_f_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    n26_t77_f Q μ z = n20_g Q 1 μ z := by
  rw [n26_t77_f, n20_g, n26_t77_H_eq hQ0 hQ hμ0 (one_div_ne_zero hz)]

/-- The numbers `α_n` of v76 in `MockTheta.N14T74a` and in `MockTheta.T5078` agree. -/
theorem n26_t77_alpha_eq (Q : ℂ) : n14_alpha Q = calpha Q := by
  funext n
  simp [n14_alpha, calpha, t5_w]

/-- `Ψ_i` of `MockTheta.N14T74a` is `Ψ_i` of `MockTheta.T5078`. -/
theorem n26_t77_Psi14_eq (Q : ℂ) (i : ℤ) : n14_Psi Q i = cPsi Q i := by
  rw [n14_Psi, cPsi, t5_N]
  refine tsum_congr fun j ↦ ?_
  rw [n14_Psit, t5_t, n26_t77_alpha_eq]

/-- `Ψ^{(1)}_i` of v82 is `Ψ_i`. -/
theorem n26_t77_Psi_eq (Q : ℂ) (i : ℤ) : n20_Psi Q 1 i = cPsi Q i := by
  rw [n20_Psi, cPsi, t5_N]
  refine tsum_congr fun j ↦ ?_
  rw [t5_t, n26_t77_alpha_eq]

/-- `ν^{(1)}_i` of v82 is `ν_i`. -/
theorem n26_t77_nu_eq (Q : ℂ) (i : ℤ) : n20_nu Q 1 i = MockTheta.V76C.cnu Q i := rfl

/-! ### The Borel transform (v79, §0 item 1) -/

/-- **The Borel transform** (v79, §0 item 1): for `|ξ| < |Q|`,
`Σ_n h_n Q^{n(n−1)/2}ξⁿ = φ_∞(ξ) = −(1/(2(−Q; Q)∞))·Σ_{j≥0} Q^{j(j+1)/2}/((Q; Q)_j(1 − ξQ^{j−1}))`,
with `h_n = −½Q^{−n(n+1)/2}/(−Q; Q)_n` (`MockTheta.T5.cH`). -/
theorem n26_t77_hasSum_phi (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {ξ : ℂ} (hξ : ‖ξ‖ < ‖Q‖) :
    HasSum (fun n : ℕ ↦ cH Q n * Q ^ n.choose 2 * ξ ^ n) (n26_t77_phi Q ξ) := by
  have h := n20_hasSum_phi hQ0 hQ (n26_t77_one_add_ne hQ) hξ
  rw [← n26_t77_phi_eq hQ] at h
  exact h.congr_fun fun n ↦ by rw [n26_t77_h_eq]

/-- The series of `φ_∞(ξ)` converges for `ξ ∉ Q^{1−ℕ₀}` (so `φ_∞` is meromorphic with at most
simple poles at `ξ = Q^{1−j}`). -/
theorem n26_t77_summable_phi (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {ξ : ℂ}
    (hξ : ∀ j : ℕ, ξ * Q ^ ((j : ℤ) - 1) ≠ 1) :
    Summable fun j : ℕ ↦ Q ^ (j + 1).choose 2 /
      (qPochhammer Q Q j * (1 - ξ * Q ^ ((j : ℤ) - 1))) := by
  have h := n20_summable_phi hQ0 hQ 1 hξ
  simpa only [one_pow, mul_one] using h

/-- The functional equation of the Borel transform: `ξφ_∞(Qξ) = 1 + φ_∞(Qξ) + φ_∞(Q²ξ)` for
`ξ ∉ Q^{−ℕ₀}`. -/
theorem n26_t77_phi_feq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {ξ : ℂ} (hξ : ∀ j : ℕ, ξ * Q ^ j ≠ 1) :
    ξ * n26_t77_phi Q (Q * ξ) = 1 + n26_t77_phi Q (Q * ξ) + n26_t77_phi Q (Q ^ 2 * ξ) := by
  have h := n20_phi_feq hQ0 hQ (n20_Pinf_ne_zero hQ (n26_t77_one_add_ne hQ)) hξ
  rw [one_mul] at h
  rwa [n26_t77_phi_eq hQ, n26_t77_phi_eq hQ]

/-- The series of `H_μ(x)` converges absolutely for `x ≠ 0`. -/
theorem n26_t77_summable_norm_H (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {x : ℂ} (hx : x ≠ 0) :
    Summable fun n : ℤ ↦
      ‖n26_t77_phi Q (μ * Q ^ (-n)) / n26_t77_theta Q (μ * Q ^ (-n) / x)‖ := by
  refine (n20_summable_norm_H hQ0 hQ 1 hμ0 hμ hx).congr fun n ↦ ?_
  rw [n26_t77_phi_eq hQ,
    n26_t77_theta_eq hQ0 hQ (div_ne_zero (mul_ne_zero hμ0 (zpow_ne_zero _ hQ0)) hx)]

/-! ### The poles of `f_μ` -/

/-- Off the spiral `−μ⁻¹Q^ℤ` the function `θ₁(μz)` does not vanish. -/
theorem n26_t77_theta_ne (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h : ∀ k : ℤ, z ≠ -(μ⁻¹ * Q ^ k)) : n20_theta Q (μ * z) ≠ 0 := by
  rw [n20_theta]
  refine jTheta_ne_zero hQ0 hQ (neg_ne_zero.mpr (mul_ne_zero hμ0 hz)) fun k hk ↦ h k ?_
  rw [← hk]
  field_simp

/-- On the spiral `−μ⁻¹Q^ℤ` the function `θ₁(μz)` vanishes. -/
theorem n26_t77_theta_eq_zero (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) {z : ℂ}
    (h : ∃ k : ℤ, z = -(μ⁻¹ * Q ^ k)) : n20_theta Q (μ * z) = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [n20_theta, show -(μ * -(μ⁻¹ * Q ^ k)) = Q ^ k by field_simp, jTheta_zpow hQ0 hQ]

/-- `f_μ` is analytic at every `z₀ ≠ 0` with `θ₁(μz₀) ≠ 0`. -/
theorem n26_t77_analyticAt_f (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hθ : n20_theta Q (μ * z₀) ≠ 0) :
    AnalyticAt ℂ (n26_t77_f Q μ) z₀ := by
  have hN : AnalyticAt ℂ (n20_gNum Q 1 μ) z₀ :=
    (n20_differentiableOn_gNum hQ0 hQ 1 hμ0 hμ).analyticAt (isOpen_compl_singleton.mem_nhds hz₀)
  have h : AnalyticAt ℂ (fun z ↦ n20_gNum Q 1 μ z / (z * n20_theta Q (μ * z))) z₀ :=
    hN.fun_div (analyticAt_id.fun_mul (n23_analyticAt_theta_mul hQ hμ0 hz₀))
      (mul_ne_zero hz₀ hθ)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hz₀] with z hz
  rw [n26_t77_f_eq hQ0 hQ hμ0 hz, n20_g_eq_div hQ0 hQ 1 hμ0 hμ hz]

/-- At a zero `z₀ ≠ 0` of `θ₁(μz)`: `f_μ(z) = g(z)/(z − z₀)` for all `z ≠ 0`, with `g` analytic
at `z₀` (at most a simple pole). -/
theorem n26_t77_simple_pole (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hθ : n20_theta Q (μ * z₀) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ z, z ≠ 0 → n26_t77_f Q μ z = g z / (z - z₀) := by
  obtain ⟨D, hD, hD0, hj, hDeq⟩ := n23_theta_mul_simple_zero hQ0 hQ hμ0 hz₀ hθ
  have hDne : D z₀ ≠ 0 := by
    rw [hD0]
    exact neg_ne_zero.mpr (mul_ne_zero hμ0 hj)
  have hN : AnalyticAt ℂ (n20_gNum Q 1 μ) z₀ :=
    (n20_differentiableOn_gNum hQ0 hQ 1 hμ0 hμ).analyticAt (isOpen_compl_singleton.mem_nhds hz₀)
  refine ⟨fun z ↦ n20_gNum Q 1 μ z / (z * D z),
    hN.fun_div (analyticAt_id.fun_mul hD) (mul_ne_zero hz₀ hDne), fun z hz ↦ ?_⟩
  rw [n26_t77_f_eq hQ0 hQ hμ0 hz, n20_g_eq_div hQ0 hQ 1 hμ0 hμ hz, hDeq z, div_div]
  congr 1
  ring

/-- At every `z₀ ≠ 0`: `f_μ(z) = g(z)/(z − z₀)` near `z₀`, `z ≠ z₀`, with `g` analytic at `z₀`;
so `f_μ` is meromorphic at `z₀` of order at least `−1`. -/
theorem n26_t77_order (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, n26_t77_f Q μ z = g z / (z - z₀)) ∧
    MeromorphicAt (n26_t77_f Q μ) z₀ ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n26_t77_f Q μ) z₀ := by
  have key : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, n26_t77_f Q μ z = g z / (z - z₀) := by
    by_cases hθ : n20_theta Q (μ * z₀) = 0
    · obtain ⟨g, hg, hgeq⟩ := n26_t77_simple_pole hQ0 hQ hμ0 hμ hz₀ hθ
      refine ⟨g, hg, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hz₀)] with z hz
      exact hgeq z hz
    · refine ⟨fun z ↦ (z - z₀) * n26_t77_f Q μ z,
        (analyticAt_id.fun_sub analyticAt_const).fun_mul
          (n26_t77_analyticAt_f hQ0 hQ hμ0 hμ hz₀ hθ), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      field_simp
  obtain ⟨g, hg, hgeq⟩ := key
  obtain ⟨hm, ho⟩ := n23_meromorphicAt_of_simple hg hgeq
  exact ⟨⟨g, hg, hgeq⟩, hm, ho⟩

end MockTheta.N26
