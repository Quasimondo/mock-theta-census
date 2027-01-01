module

public import MockTheta.N77A9GT124
public import MockTheta.N77WGT124
import Mathlib.Tactic

/-!
# v116 Observation M23 (b), (c) on the rays `α = 1.107, 1.2, 1.4, −1.2`

The rays `α = 1.107` (`N77.n77_gg_M23bc`), `α = 6/5` (`N77.n77_ww_g_M23bc`) and `α = 7/5`
(`n77_a9_g_M23bc`, with Lemma P103 on that ray in `MockTheta.N77A9KP103`) have `σ = −1`. The ray
`α = −6/5` (`σ = +1`) is the mirror image of `α = 6/5`: with `x′ = −x̄` one has `t(x′) = t̄`,
`p(x′) = p̄`, and `G(ε)`, `G′(ε)`, `ω₀` have real coefficients, so all quotients of (b), (c) are
complex conjugates of those on the ray `α = 6/5`, with `𝔄_ε^{+} = conj 𝔄_ε^{−}`
(`n77_a9_Aplus_eq`) and `exp(+i·Cl₂/T)` in place of `exp(−i·Cl₂/T)`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-! ### Complex conjugation -/

lemma n77_a9_conj_qp (a q : ℂ) (n : ℕ) :
    conj (qPochhammer a q n) = qPochhammer (conj a) (conj q) n := by
  unfold qPochhammer
  rw [map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [map_sub, map_mul, map_pow]

lemma n77_a9_conj_cω (p Y : ℂ) : conj (cω p Y) = cω (conj p) (conj Y) := by
  unfold cω
  rw [Complex.conj_tsum]
  refine tsum_congr fun s ↦ ?_
  unfold cωt
  rw [map_div₀, map_mul, map_pow, map_pow, n77_a9_conj_qp, map_pow]

lemma n77_a9_conj_a (p : ℂ) (n : ℤ) : conj (n74_d_a p n) = n74_d_a (conj p) n := by
  unfold n74_d_a
  rw [n77_a9_conj_cω, map_zpow₀]

lemma n77_a9_conj_c (p : ℂ) (r : ℕ) : conj (n74_d_c p r) = n74_d_c (conj p) r := by
  unfold n74_d_c
  rw [map_div₀, map_pow, n77_a9_conj_qp, map_pow, map_pow]

lemma n77_a9_conj_real {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : conj ε = ε := by
  rcases hε with rfl | rfl <;> simp

lemma n77_a9_conj_G {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (p : ℂ) :
    conj (n74_d_G ε p) = n74_d_G ε (conj p) := by
  unfold n74_d_G
  rw [Complex.conj_tsum]
  refine tsum_congr fun r ↦ ?_
  rw [map_mul, map_mul, map_pow, n77_a9_conj_real hε, n77_a9_conj_c, n77_a9_conj_a]

lemma n77_a9_conj_Gp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (p : ℂ) :
    conj (n74_d_Gp ε p) = n74_d_Gp ε (conj p) := by
  unfold n74_d_Gp
  rw [map_mul, map_mul, Complex.conj_tsum, map_neg, map_sub, map_one, n77_a9_conj_real hε]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_mul, map_pow, map_mul, map_neg, n77_a9_conj_real hε, n77_a9_conj_qp,
    map_pow, n77_a9_conj_a]

/-! ### The mirror ray -/

/-- The ray `α = −6/5` of v116: `x′ = −x̄` with `x = n77_ww_xr ρ` (`arg x′ = π/2 + 6/5`). -/
def n77_a9_xm (ρ : ℝ) : ℂ := -conj (n77_ww_xr ρ)

lemma n77_a9_xm_norm (ρ : ℝ) : ‖n77_a9_xm ρ‖ = ‖n77_ww_xr ρ‖ := by
  rw [n77_a9_xm, norm_neg, Complex.norm_conj]

lemma n77_a9_t_xm (ρ : ℝ) : n74_d_t (n77_a9_xm ρ) = conj (n74_d_t (n77_ww_xr ρ)) := by
  simp [n74_d_t, n77_a9_xm, map_mul, map_neg, map_ofNat]

/-- `t(x′) = t̄`, so `v116`'s `α` changes sign: `t = |t|e^{−iα}` becomes `|t|e^{iα}`. -/
lemma n77_a9_t_xm_norm (ρ : ℝ) : ‖n74_d_t (n77_a9_xm ρ)‖ = ‖n74_d_t (n77_ww_xr ρ)‖ := by
  rw [n77_a9_t_xm, Complex.norm_conj]

lemma n77_a9_exp_xm (ρ : ℝ) :
    cexp (π * I * n77_a9_xm ρ) = conj (cexp (π * I * n77_ww_xr ρ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [n77_a9_xm, map_mul]

lemma n77_a9_p_xm (ρ : ℝ) : n74_d_p (n77_a9_xm ρ) = conj (n74_d_p (n77_ww_xr ρ)) := by
  rw [n74_d_p, n74_d_p, n77_a9_exp_xm, map_neg]

lemma n77_a9_eC_xm (ρ : ℝ) : n74_d_eC (n77_a9_xm ρ) = conj (n74_d_fC (n77_ww_xr ρ)) := by
  rw [n74_d_eC, n74_d_fC, ← Complex.exp_conj, n77_a9_t_xm]
  congr 1
  rw [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- `𝔄_ε^{+} = (κ/2)·[1/(1 − (ε/2)e^{iπ/6}) + i/(1 + (ε/2)e^{iπ/6})]` (v116, `σ = +1`). -/
def n77_a9_Aplus (ε : ℂ) : ℂ :=
  n74_d_κ / 2 * (1 / (1 - ε * (cexp (π * I / 6) / 2)) + I / (1 + ε * (cexp (π * I / 6) / 2)))

lemma n77_a9_Aplus_eq {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : n77_a9_Aplus ε = conj (n74_d_A ε) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h6 : conj (6 : ℂ) = 6 := map_ofNat _ 6
  have hw : conj n74_d_w = cexp (π * I / 6) / 2 := by
    rw [n74_d_w, map_div₀, ← Complex.exp_conj, h2, map_neg, map_div₀, map_mul,
      Complex.conj_ofReal, Complex.conj_I, h6]
    congr 2; ring
  rw [n74_d_A, n77_a9_Aplus]
  simp only [map_mul, map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal, Complex.conj_I,
    n77_a9_conj_real hε, hw, h2]
  ring

/-- **v116 Observation M23 (b), (c) on the ray `α = −6/5`** (`σ = +1`): on the ray
`x′ = −x̄`, `x = ρe^{i(π/2 − 6/5)}`, for `ε = ±1` there are `K`, `δ` with, for `0 < ρ < δ`,
`|G′(ε)/(𝔄_ε^{+}·(1 + p₀)/2·exp(+i·Cl₂/T)) − 1| ≤ K·|t|` and
`|G(ε)/(𝔄_ε^{+}·exp(+i·Cl₂/T)) − 1| ≤ K·|t|` (`|t| = 2πρ`, `T = t(x′) = −2πix′`). -/
theorem n77_a9_M23bc_neg {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ‖n74_d_Gp ε (n74_d_p (n77_a9_xm ρ)) /
      (n77_a9_Aplus ε * ((1 + cexp (π * I * n77_a9_xm ρ)) / 2) * n74_d_eC (n77_a9_xm ρ)) - 1‖ ≤
      K * (2 * π * ρ) ∧
    ‖n74_d_G ε (n74_d_p (n77_a9_xm ρ)) / (n77_a9_Aplus ε * n74_d_eC (n77_a9_xm ρ)) - 1‖ ≤
      K * (2 * π * ρ) := by
  obtain ⟨K, δ, hK, hδ, h⟩ := n77_ww_g_M23bc hε
  refine ⟨K, δ, hK, hδ, fun ρ hρ hρδ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h ρ hρ hρδ
  have e1 : n74_d_Gp ε (n74_d_p (n77_a9_xm ρ)) /
      (n77_a9_Aplus ε * ((1 + cexp (π * I * n77_a9_xm ρ)) / 2) * n74_d_eC (n77_a9_xm ρ)) - 1 =
      conj (n74_d_Gp ε (n74_d_p (n77_ww_xr ρ)) /
        (n74_d_A ε * ((1 + cexp (π * I * n77_ww_xr ρ)) / 2) * n74_d_fC (n77_ww_xr ρ)) - 1) := by
    rw [n77_a9_p_xm, ← n77_a9_conj_Gp hε, n77_a9_Aplus_eq hε, n77_a9_exp_xm, n77_a9_eC_xm]
    simp only [map_sub, map_div₀, map_mul, map_add, map_one, map_ofNat]
  have e2 : n74_d_G ε (n74_d_p (n77_a9_xm ρ)) / (n77_a9_Aplus ε * n74_d_eC (n77_a9_xm ρ)) - 1 =
      conj (n74_d_G ε (n74_d_p (n77_ww_xr ρ)) / (n74_d_A ε * n74_d_fC (n77_ww_xr ρ)) - 1) := by
    rw [n77_a9_p_xm, ← n77_a9_conj_G hε, n77_a9_Aplus_eq hε, n77_a9_eC_xm]
    simp only [map_sub, map_div₀, map_mul, map_one]
  rw [e1, e2, Complex.norm_conj, Complex.norm_conj]
  exact ⟨h1, h2⟩

/-- **v116 Observation M23 (b), (c) on the rays `α = 1.107, 1.2, 1.4, −1.2`.** For `ε = ±1`, on
each of the rays `x = ρe^{i·arctan ½}` (`α = arctan 2 = 1.107`), `x = ρe^{i(π/2 − 6/5)}`
(`α = 6/5`), `x = ρe^{i(π/2 − 7/5)}` (`α = 7/5`), all with `σ = −1`, there are `K`, `δ` with, for
`0 < ρ < δ`, `|G′(ε)/(𝔄_ε·(1 + p₀)/2·exp(−i·Cl₂/T)) − 1| ≤ K·|t|` and
`|G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) − 1| ≤ K·|t|`; and on the ray `x′ = −x̄`, `x = ρe^{i(π/2 − 6/5)}`
(`α = −6/5`, `σ = +1`) the same with `𝔄_ε^{+}` and `exp(+i·Cl₂/T)` (`|t| = 2πρ`).

Scope: `T = t = −2πix`, `p₀ = e^{πix}`, `G`, `G′`, `𝔄_ε` as in `N74.n74_n_M23bc`; the measured
order `O(t)` of the error is proved in place of the numerical tables at `r = 0.01, 0.005, 0.0025`;
on the ray `α = 7/5` the proof of Theorem 124 of v121 is redone with (I), (I′) on that ray
(`n77_a9_k_P103`: `Λ ≤ 0.82` on `a ≥ 0.4`, `J₁ ≤ 0.4`, `J₂ ≤ 2`, checked by the kernel). Not
formalised: the rays `α = 0.9` (for (b); outside the range `0 < arg x ≤ arctan ½` of Theorem 123
of v120) and `α = 1.5` (where the bound by absolute values of v121 fails, `sup Λ ≈ 1.198 >
Cl₂·sin 1.5 ≈ 1.012`).
[formalises: v116 Observation M23 (b and c on the rays α = 1.107, 1.2, 1.4, −1.2)] -/
theorem n77_a9_M23bc {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    (∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ‖n74_d_Gp ε (n74_d_p (n74_d_xr ρ)) /
        (n74_d_A ε * ((1 + cexp (π * I * n74_d_xr ρ)) / 2) * n74_d_fC (n74_d_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ) ∧
      ‖n74_d_G ε (n74_d_p (n74_d_xr ρ)) / (n74_d_A ε * n74_d_fC (n74_d_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ)) ∧
    (∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ‖n74_d_Gp ε (n74_d_p (n77_ww_xr ρ)) /
        (n74_d_A ε * ((1 + cexp (π * I * n77_ww_xr ρ)) / 2) * n74_d_fC (n77_ww_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ) ∧
      ‖n74_d_G ε (n74_d_p (n77_ww_xr ρ)) / (n74_d_A ε * n74_d_fC (n77_ww_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ)) ∧
    (∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ‖n74_d_Gp ε (n74_d_p (n77_a9_xr ρ)) /
        (n74_d_A ε * ((1 + cexp (π * I * n77_a9_xr ρ)) / 2) * n74_d_fC (n77_a9_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ) ∧
      ‖n74_d_G ε (n74_d_p (n77_a9_xr ρ)) / (n74_d_A ε * n74_d_fC (n77_a9_xr ρ)) - 1‖ ≤
        K * (2 * π * ρ)) ∧
    (∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ‖n74_d_Gp ε (n74_d_p (n77_a9_xm ρ)) /
        (n77_a9_Aplus ε * ((1 + cexp (π * I * n77_a9_xm ρ)) / 2) * n74_d_eC (n77_a9_xm ρ)) - 1‖ ≤
        K * (2 * π * ρ) ∧
      ‖n74_d_G ε (n74_d_p (n77_a9_xm ρ)) / (n77_a9_Aplus ε * n74_d_eC (n77_a9_xm ρ)) - 1‖ ≤
        K * (2 * π * ρ)) :=
  ⟨n77_gg_M23bc hε, n77_ww_g_M23bc hε, n77_a9_g_M23bc hε, n77_a9_M23bc_neg hε⟩

end MockTheta.N77
