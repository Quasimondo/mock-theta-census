module

public import MockTheta.N18A
public import QSeries.AppellLerch.EllipticPoles
import Mathlib.Tactic

/-!
# Lemmas P18 and P19 of v64: the function `a(ζ)` as an elliptic function

Notation of v64 §3: `0 < |p| < 1`, `Q = p²`, `Π = (p; Q)∞`, `a(ζ) = −ζ·𝒜(ζ)/j(ζ; Q)` (`n18_a`),

`L(ζ) = −Σ_{k≥0} ζQᵏ/(1 − ζQᵏ) + Σ_{k≥1} (Qᵏ/ζ)/(1 − Qᵏ/ζ)` (`thetaL (p ^ 2)`),
`P(ζ) = −Σ_{k≥0} ζQᵏ/(1 − ζQᵏ)² − Σ_{k≥1} (Qᵏ/ζ)/(1 − Qᵏ/ζ)²` (`n14_P · (p ^ 2)`),
`ℓ(ζ) = L(ζ) − L(pζ)`.

* `n18_a_eq`: for `ζ, pζ ∉ Q^ℤ`, `a(ζ) = C + P(ζ)/(Π·(Q; Q)∞³) + β·ℓ(ζ)` with the explicit
  `β = −S₁/(Π²(Q; Q)∞²)`, `S₁ = Σ_j p^{2j²+3j+1}/((Q; Q)_j(1 − p^{2j+1}))` (so `β` is the value
  `S[1]/(Π²(Q; Q)∞²)` of the remark after Lemma P19, `S[1] = −S₁`).
* `n18_lemmaP19`: Lemma P19.
* `n18_lemmaP18`: Lemma P18 (`a(Qζ) = a(ζ)`; `a` is meromorphic on `ℂ ∖ {0}`, analytic off
  `Q^ℤ ∪ p⁻¹Q^ℤ`, with poles of order at most `2` on `Q^ℤ` and at most `1` on `p⁻¹Q^ℤ`;
  `(1 − ζ)²a(ζ) → −1/(Π·(Q; Q)∞³)` for `ζ → 1`).

The order of the proofs differs from the text. There Lemma P19 is derived from Lemma P18 by a
residue argument. Here `n18_a_eq` comes first, from Step B of the proof of Theorem 47 at a general
point (`n18_a_sub`: `a(ζ) − a(ζ')` is a combination of `m(1, Q, ζ) − m(1, Q, ζ')` and
`m(p, Q, ζ) − m(p, Q, ζ')`) and the formulas `m(1, q, z₁) − m(1, q, z₀) = [P(z₁) − P(z₀)]/(q; q)∞³`
and `m(x, q, z₁) − m(x, q, z₀) = [ℓ_x(z₁) − ℓ_x(z₀)]/j(x; q)`; parts 2 and 3 of Lemma P18 are then
read off from the poles of `P` and `ℓ`.
-/

@[expose] public section

namespace MockTheta.N18

open Filter Topology Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {p : ℂ}

/-- `β = −S₁/(Π²(Q; Q)∞²)`, the coefficient of `ℓ` in `a` (v64, remark after Lemma P19). -/
noncomputable def n18_beta (p : ℂ) : ℂ :=
  -n18_S1 p / (qPochhammerInf p (p ^ 2) ^ 2 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 2)

/-- The constant `C` of Lemma P19 (v64). -/
noncomputable def n18_C (p : ℂ) : ℂ :=
  n18_a p (-1) -
    weierP (p ^ 2) (-1) / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) -
      n18_beta p * thetaEll (p ^ 2) p (-1)

/-- **The function `a` in closed form**: for `ζ, pζ ∉ Q^ℤ`,
`a(ζ) = C + P(ζ)/(Π·(Q; Q)∞³) + β·ℓ(ζ)`, with `P`, `ℓ` as bilateral series. -/
theorem n18_a_eq (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) (hpζ : ∀ k : ℤ, p * ζ ≠ (p ^ 2) ^ k) :
    n18_a p ζ = n18_C p +
      weierP (p ^ 2) ζ / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) +
        n18_beta p * thetaEll (p ^ 2) p ζ := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hm1 : ∀ k : ℤ, (-1 : ℂ) ≠ (p ^ 2) ^ k := neg_one_ne_zpow two_ne_zero hQ
  have hpm1 : ∀ k : ℤ, p * (-1 : ℂ) ≠ (p ^ 2) ^ k := mul_neg_one_ne_sq_zpow hp0 hp
  have h := n18_a_sub hp0 hp hζ0 hζ hpζ h1 hm1 hpm1
  have e1 : n14_m 1 (p ^ 2) ζ - n14_m 1 (p ^ 2) (-1) =
      (weierP (p ^ 2) ζ - weierP (p ^ 2) (-1)) / qPochhammerInf (p ^ 2) (p ^ 2) ^ 3 :=
    appellLerch_one_sub_eq_weierP hQ0 hQ h1 hζ0 hm1 hζ
  have e2 : n14_m p (p ^ 2) ζ - n14_m p (p ^ 2) (-1) =
      (thetaEll (p ^ 2) p ζ - thetaEll (p ^ 2) p (-1)) / jTheta (p ^ 2) p :=
    appellLerch_sub_eq_thetaEll hQ0 hQ hp0 (n18_ne_sq_zpow hp0 hp) h1 hζ0 hm1 hζ hpm1 hpζ
  rw [e1, e2, jTheta_sq_self hp0] at h
  rw [n18_C, n18_beta]
  field_simp
  field_simp at h
  linear_combination h

/-- **Lemma P19** (v64): there are numbers `C`, `β` (depending on `p` only) with
`a(ζ) = C + P(ζ)/(Π·(Q; Q)∞³) + β·ℓ(ζ)`, `ℓ(ζ) = L(ζ) − L(pζ)`, for `ζ ∉ Q^ℤ ∪ p⁻¹Q^ℤ`; and
`a(−1/p) − a(−1) = −φ(−p)⁴/(4Π·(Q; Q)∞³) = −e₁⁷/(4e₂⁶)`, `e_k = (p^k; p^k)∞`.
Scope: the whole lemma, `P` and `L` being the one-sided series of the text (`n14_P`, `thetaL`).
The proof is not the residue argument of the text: the representation and the value come from
Step B at a general point (`n18_a_sub`) and the change of `z` in `m(x, q, z)`.
[formalises: v64 Lemma P19] -/
theorem n18_lemmaP19 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    (∃ C β : ℂ, ∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) →
      (∀ k : ℤ, p * ζ ≠ (p ^ 2) ^ k) →
        n18_a p ζ = C +
          n14_P ζ (p ^ 2) / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) +
            β * (thetaL (p ^ 2) ζ - thetaL (p ^ 2) (p * ζ))) ∧
    n18_a p (-p⁻¹) - n18_a p (-1) =
      -(n14_phi (-p) ^ 4 /
        (4 * qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3)) ∧
    n18_a p (-p⁻¹) - n18_a p (-1) =
      -(qPochhammerInf p p ^ 7 / (4 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 6)) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  refine ⟨⟨n18_C p, n18_beta p, fun ζ hζ0 hζ hpζ ↦ ?_⟩, n18_a_neg_inv_sub hp0 hp,
    n18_a_neg_inv_sub_eta hp0 hp⟩
  rw [n18_a_eq hp0 hp hζ0 hζ hpζ, n14_P_eq hQ0 hQ hζ0 hζ,
    thetaEll_eq_sub hQ0 hQ hp0 hζ0 hζ hpζ]

/-! ### Lemma P18 -/

/-- The term `r` of `𝒜(Qζ)` is `−(Qζ)⁻¹` times the term `r + 1` of `𝒜(ζ)`. -/
theorem n18_Aterm_mul (hp0 : p ≠ 0) {ζ : ℂ} (hζ0 : ζ ≠ 0) (r : ℤ) :
    n18_Aterm p (p ^ 2 * ζ) r = -(p ^ 2 * ζ)⁻¹ * n18_Aterm p ζ (r + 1) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hz : zTri (r + 1) = zTri r + r + 1 := by
    have h1 := zTri_mul_two (r + 1)
    have h2 := zTri_mul_two r
    have : zTri (r + 1) * 2 = (zTri r + r + 1) * 2 := by linear_combination h1 - h2
    omega
  have e1 : p ^ 2 * ζ * (p ^ 2) ^ r = ζ * (p ^ 2) ^ (r + 1) := by
    rw [zpow_add_one₀ hQ0]; ring
  have e2 : p ^ 2 * ζ * p * (p ^ 2) ^ r = ζ * p * (p ^ 2) ^ (r + 1) := by
    rw [zpow_add_one₀ hQ0]; ring
  have e3 : (-1 : ℂ) ^ (r + 1) = -(-1) ^ r := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have e4 : (p ^ 2) ^ zTri (r + 1) = (p ^ 2) ^ zTri r * (p ^ 2) ^ r * p ^ 2 := by
    rw [hz, zpow_add₀ hQ0, zpow_add₀ hQ0, zpow_one]
  have e5 : ζ ^ (r + 1) = ζ ^ r * ζ := zpow_add_one₀ hζ0 r
  have e6 : (p ^ 2 * ζ) ^ r = (p ^ 2) ^ r * ζ ^ r := mul_zpow _ _ _
  rw [n18_Aterm, n18_Aterm, e1, e2, e3, e4, e5, e6, ← mul_div_assoc]
  congr 1
  field_simp

/-- `𝒜(Qζ) = −(Qζ)⁻¹·𝒜(ζ)`. -/
theorem n18_A_mul (hp0 : p ≠ 0) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    n18_A p (p ^ 2 * ζ) = -(p ^ 2 * ζ)⁻¹ * n18_A p ζ := by
  rw [n18_A, n18_A, ← (Equiv.addRight (1 : ℤ)).tsum_eq (n18_Aterm p ζ), ← tsum_mul_left]
  exact tsum_congr fun r ↦ n18_Aterm_mul hp0 hζ0 r

/-- **Lemma P18, part 1** (v64): `a(Qζ) = a(ζ)`. -/
theorem n18_a_mul (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    n18_a p (p ^ 2 * ζ) = n18_a p ζ := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  rw [n18_a, n18_a, n18_A_mul hp0 hζ0,
    show n14_j (p ^ 2 * ζ) (p ^ 2) = jTheta (p ^ 2) (p ^ 2 * ζ) from rfl,
    jTheta_mul_q hQ0 hQ hζ0, show n14_j ζ (p ^ 2) = jTheta (p ^ 2) ζ from rfl]
  by_cases hj : jTheta (p ^ 2) ζ = 0
  · rw [hj]; simp
  · field_simp

/-- `a·j(ζ)²·j(pζ)`, a holomorphic function on `ℂ ∖ {0}`. -/
noncomputable def n18_aNum (p ζ : ℂ) : ℂ :=
  n18_C p * (jTheta (p ^ 2) ζ * (jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ))) +
    (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3)⁻¹ *
      (weierPHat (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ)) +
    n18_beta p * (thetaEllHat (p ^ 2) p ζ * jTheta (p ^ 2) ζ)

theorem n18_analyticAt_aNum (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    AnalyticAt ℂ (n18_aNum p) ζ := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hj := analyticAt_jTheta hQ hζ0
  have hjp := analyticAt_jTheta_mul hQ hp0 hζ0
  exact ((analyticAt_const.fun_mul (hj.fun_mul (hj.fun_mul hjp))).fun_add
    (analyticAt_const.fun_mul ((analyticAt_weierPHat hQ0 hQ hζ0).fun_mul hjp))).fun_add
      (analyticAt_const.fun_mul ((analyticAt_thetaEllHat hQ0 hQ hp0 hζ0).fun_mul hj))

/-- `a = n18_aNum/(j(ζ)²·j(pζ))` off the poles. -/
theorem n18_a_eq_div (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) (hpζ : ∀ k : ℤ, p * ζ ≠ (p ^ 2) ^ k) :
    n18_a p ζ = n18_aNum p ζ /
      (jTheta (p ^ 2) ζ * (jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ))) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  have hj := jTheta_ne_zero hQ0 hQ hζ0 hζ
  have hjp := jTheta_ne_zero hQ0 hQ (mul_ne_zero hp0 hζ0) hpζ
  rw [n18_a_eq hp0 hp hζ0 hζ hpζ, n18_aNum, weierPHat_eq hQ0 hQ hζ0 hζ,
    thetaEllHat_eq hQ0 hQ hp0 hζ0 hζ hpζ]
  generalize jTheta (p ^ 2) (p * ζ) = j2 at hjp ⊢
  generalize jTheta (p ^ 2) ζ = j1 at hj ⊢
  field_simp

/-- Near `ζ₀ ≠ 0`, `a = n18_aNum/(j(ζ)²·j(pζ))`. -/
theorem n18_eventuallyEq_a (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) :
    n18_a p =ᶠ[𝓝[≠] ζ₀] fun ζ ↦ n18_aNum p ζ /
      (jTheta (p ^ 2) ζ * (jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ))) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  filter_upwards [eventually_ne_zpow hQ0 hQ hζ₀, eventually_mul_ne_zpow hQ0 hQ hp0 hζ₀] with ζ hζ
    hpζ
  exact n18_a_eq_div hp0 hp hζ.1 hζ.2 hpζ

/-- `a` is meromorphic at every `ζ₀ ≠ 0`; its order is at least `−n` if `j(·; Q)` has order at
most `n − 1` at `ζ₀`. -/
theorem n18_meromorphicAt_a (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) {n : ℕ}
    (hn : meromorphicOrderAt (jTheta (p ^ 2)) ζ₀ + 1 ≤ n) :
    MeromorphicAt (n18_a p) ζ₀ ∧
      ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n18_a p) ζ₀ := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hj := analyticAt_jTheta hQ hζ₀
  have hjp := analyticAt_jTheta_mul hQ hp0 hζ₀
  refine neg_le_meromorphicOrderAt_of_eq_div (n18_analyticAt_aNum hp0 hp hζ₀)
    (hj.fun_mul (hj.fun_mul hjp)) ?_ (n18_eventuallyEq_a hp0 hp hζ₀)
  rw [show (fun ζ ↦ jTheta (p ^ 2) ζ * (jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ))) =
      jTheta (p ^ 2) * fun ζ ↦ jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ) from rfl,
    meromorphicOrderAt_mul hj.meromorphicAt (hj.fun_mul hjp).meromorphicAt]
  exact (add_le_add le_rfl (meromorphicOrderAt_jTheta_mul_jTheta_le hQ0 hQ hp0
    (n18_ne_sq_zpow hp0 hp) hζ₀)).trans hn

/-- **Lemma P18, part 2** (v64): `a` is analytic off `Q^ℤ ∪ p⁻¹Q^ℤ`. -/
theorem n18_analyticAt_a (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0)
    (hζ : ∀ k : ℤ, ζ₀ ≠ (p ^ 2) ^ k) (hpζ : ∀ k : ℤ, p * ζ₀ ≠ (p ^ 2) ^ k) :
    AnalyticAt ℂ (n18_a p) ζ₀ := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hj := jTheta_ne_zero hQ0 hQ hζ₀ hζ
  have hjp := jTheta_ne_zero hQ0 hQ (mul_ne_zero hp0 hζ₀) hpζ
  have haj := analyticAt_jTheta hQ hζ₀
  have hajp := analyticAt_jTheta_mul hQ hp0 hζ₀
  have hev : ∀ᶠ z in 𝓝 ζ₀, z ≠ 0 ∧ jTheta (p ^ 2) z ≠ 0 ∧ jTheta (p ^ 2) (p * z) ≠ 0 :=
    (continuousAt_id.eventually_ne hζ₀).and
      ((haj.continuousAt.eventually_ne hj).and (hajp.continuousAt.eventually_ne hjp))
  have ha : AnalyticAt ℂ (fun ζ ↦ n18_aNum p ζ /
      (jTheta (p ^ 2) ζ * (jTheta (p ^ 2) ζ * jTheta (p ^ 2) (p * ζ)))) ζ₀ :=
    (n18_analyticAt_aNum hp0 hp hζ₀).fun_div (haj.fun_mul (haj.fun_mul hajp))
      (mul_ne_zero hj (mul_ne_zero hj hjp))
  refine ha.congr ?_
  filter_upwards [hev] with z hz
  have hzk : ∀ k : ℤ, z ≠ (p ^ 2) ^ k := fun k hk ↦ hz.2.1 (hk ▸ jTheta_zpow hQ0 hQ k)
  have hpzk : ∀ k : ℤ, p * z ≠ (p ^ 2) ^ k := fun k hk ↦ hz.2.2 (hk ▸ jTheta_zpow hQ0 hQ k)
  exact (n18_a_eq_div hp0 hp hz.1 hzk hpzk).symm

/-- **Lemma P18, part 3** (v64): `(1 − ζ)²·a(ζ) → −1/(Π·(Q; Q)∞³)` for `ζ → 1`. -/
theorem n18_tendsto_a_one (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Tendsto (fun ζ ↦ (1 - ζ) ^ 2 * n18_a p ζ) (𝓝[≠] 1)
      (𝓝 (-1 / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3))) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have t0 : Tendsto (fun ζ : ℂ ↦ 1 - ζ) (𝓝[≠] 1) (𝓝 0) :=
    ((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)).mono_left
      nhdsWithin_le_nhds
  have t := (((t0.pow 2).mul_const (n18_C p)).add ((tendsto_weierP_one hQ0 hQ).div_const
    (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3))).add
      ((t0.mul (tendsto_thetaEll_one hQ0 hQ hp0 (n18_ne_sq_zpow hp0 hp))).const_mul (n18_beta p))
  have e : (0 : ℂ) ^ 2 * n18_C p +
      -1 / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) +
        n18_beta p * (0 * -1) =
      -1 / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) := by ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [eventually_ne_zpow hQ0 hQ one_ne_zero,
    eventually_mul_ne_zpow hQ0 hQ hp0 one_ne_zero] with ζ hζ hpζ
  rw [n18_a_eq hp0 hp hζ.1 hζ.2 hpζ]
  ring

/-- **Lemma P18** (v64): (1) `a(Qζ) = a(ζ)`; (2) `a` is meromorphic on `ℂ ∖ {0}`, with poles of
order at most `2` at the points of `Q^ℤ`, of order at most `1` at the points of `p⁻¹Q^ℤ`, and no
others; (3) `(1 − ζ)²·a(ζ) → −1/(Π·(Q; Q)∞³)` for `ζ → 1`.
Scope: the whole lemma; "pole of order at most `n`" is `−n ≤ meromorphicOrderAt`, "no others" is
analyticity of `a` (with the values of its series) at the other points. Parts 2 and 3 are proved
from the closed form `n18_a_eq`, not from the series of `𝒜` as in the text.
[formalises: v64 Lemma P18] -/
theorem n18_lemmaP18 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    (∀ ζ : ℂ, ζ ≠ 0 → n18_a p (p ^ 2 * ζ) = n18_a p ζ) ∧
    ((∀ ζ : ℂ, ζ ≠ 0 → MeromorphicAt (n18_a p) ζ) ∧
      (∀ k : ℤ, ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n18_a p) ((p ^ 2) ^ k)) ∧
      (∀ k : ℤ, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n18_a p) (p⁻¹ * (p ^ 2) ^ k)) ∧
      ∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) → (∀ k : ℤ, ζ ≠ p⁻¹ * (p ^ 2) ^ k) →
        AnalyticAt ℂ (n18_a p) ζ) ∧
    Tendsto (fun ζ ↦ (1 - ζ) ^ 2 * n18_a p ζ) (𝓝[≠] 1)
      (𝓝 (-1 / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3))) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  refine ⟨fun ζ hζ ↦ n18_a_mul hp0 hp hζ, ⟨fun ζ hζ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun ζ hζ0 hζ hpζ ↦ ?_⟩, n18_tendsto_a_one hp0 hp⟩
  · exact (n18_meromorphicAt_a hp0 hp hζ (n := 2)
      ((add_le_add (meromorphicOrderAt_jTheta_le hQ0 hQ hζ) le_rfl).trans (by norm_num))).1
  · have h := (n18_meromorphicAt_a hp0 hp (zpow_ne_zero k hQ0) (n := 2)
      ((add_le_add (meromorphicOrderAt_jTheta_le hQ0 hQ (zpow_ne_zero k hQ0)) le_rfl).trans
        (by norm_num))).2
    exact_mod_cast h
  · have h0 : p⁻¹ * (p ^ 2) ^ k ≠ 0 := mul_ne_zero (inv_ne_zero hp0) (zpow_ne_zero k hQ0)
    have hne : jTheta (p ^ 2) (p⁻¹ * (p ^ 2) ^ k) ≠ 0 :=
      jTheta_ne_zero hQ0 hQ h0 fun m hm ↦ n18_ne_sq_zpow hp0 hp (k - m) (by
        rw [zpow_sub₀ hQ0, ← hm]; field_simp)
    have h := (n18_meromorphicAt_a hp0 hp h0 (n := 1) (by
      rw [meromorphicOrderAt_eq_zero_of_ne (analyticAt_jTheta hQ h0) hne]; norm_num)).2
    exact_mod_cast h
  · refine n18_analyticAt_a hp0 hp hζ0 hζ fun k hk ↦ hpζ k ?_
    rw [← hk]; field_simp

end MockTheta.N18
