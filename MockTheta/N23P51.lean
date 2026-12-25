module

public import MockTheta.N23Hol
import Mathlib.Tactic

/-!
# Lemma P51 of v83: the elliptic functions `e_Q`, `e_P`

Lemma P51 (i), (ii) are `MockTheta.N20.n20_lemmaP51`. Here: the last sentence of the lemma, on
the theta quotients

* `n23_eQ`: `e_Q(z) = μ′J_Q³·j(μ/μ′)·j(−μμ′z)·j(−z)/(2(−Q; Q)∞·j(−μz)·j(−μ′z)·j(μ)·j(μ′))`,
  `j = j(·; Q)`;
* `n23_eP`: `e_P(w) = ν′J_B³·j(νν′·(−w))·j(ν/ν′)·j(−w)/(Π·j(−νw)·j(−ν′w)·j(ν)·j(ν′))`,
  `j = j(·; B)`, `B = R²`, `Π = (−R; B)∞`.

Both are constant multiples of `𝔢` (`MockTheta.N20.n20_ee`). Results:

* `n23_ee_period`: `𝔢(qz) = 𝔢(z)`;
* `n23_meromorphicOrderAt_ee`: the divisor of `𝔢` on `ℂ ∖ {0}`, for `μ ≠ μ′` modulo `q^ℤ`:
  `ord_{z₀} 𝔢 = [j(−z₀) = 0] + [j(−μμ′z₀) = 0] − [j(−μz₀) = 0] − [j(−μ′z₀) = 0]`;
* `n23_meromorphicOrderAt_ee_pole`: the order is `−1` on the two spirals;
* `n23_lemmaP51`: Lemma P51 of v83, the whole statement.
-/

@[expose] public section

namespace MockTheta.N23

open Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14
  MockTheta.N20

variable {q μ μ' : ℂ}

/-! ### Definitions -/

/-- `e_Q(z) = μ′J_Q³·j(μ/μ′)·j(−μμ′z)·j(−z)/(2(−Q; Q)∞·j(−μz)·j(−μ′z)·j(μ)·j(μ′))`,
`j = j(·; Q)` (Lemma P51 of v83). -/
noncomputable def n23_eQ (Q μ μ' z : ℂ) : ℂ :=
  μ' * qPochhammerInf Q Q ^ 3 * jTheta Q (μ / μ') * jTheta Q (-(μ * μ' * z)) * jTheta Q (-z) /
    (2 * qPochhammerInf (-Q) Q * jTheta Q (-(μ * z)) * jTheta Q (-(μ' * z)) * jTheta Q μ *
      jTheta Q μ')

/-- `e_P(w) = ν′J_B³·j(νν′·(−w))·j(ν/ν′)·j(−w)/(Π·j(−νw)·j(−ν′w)·j(ν)·j(ν′))`, `j = j(·; B)`,
`B = R²`, `Π = (−R; B)∞` (Lemma P51 of v83). -/
noncomputable def n23_eP (R ν ν' w : ℂ) : ℂ :=
  ν' * qPochhammerInf (R ^ 2) (R ^ 2) ^ 3 * jTheta (R ^ 2) (ν * ν' * (-w)) *
      jTheta (R ^ 2) (ν / ν') * jTheta (R ^ 2) (-w) /
    (qPochhammerInf (-R) (R ^ 2) * jTheta (R ^ 2) (-(ν * w)) * jTheta (R ^ 2) (-(ν' * w)) *
      jTheta (R ^ 2) ν * jTheta (R ^ 2) ν')

/-- `e_Q = 𝔢/(2(−Q; Q)∞)`. -/
theorem n23_eQ_eq (Q μ μ' : ℂ) :
    n23_eQ Q μ μ' = (fun _ ↦ (2 * qPochhammerInf (-Q) Q)⁻¹) * n20_ee Q μ μ' := by
  funext z
  simp only [n23_eQ, n20_ee, Pi.mul_apply]
  ring

/-- `e_P = 𝔢/Π` at the base `R²`. -/
theorem n23_eP_eq (R ν ν' : ℂ) :
    n23_eP R ν ν' = (fun _ ↦ (qPochhammerInf (-R) (R ^ 2))⁻¹) * n20_ee (R ^ 2) ν ν' := by
  funext w
  simp only [n23_eP, n20_ee, Pi.mul_apply, mul_neg]
  ring

/-! ### The period -/

/-- `𝔢(qz) = 𝔢(z)` for `z ≠ 0`. -/
theorem n23_ee_period (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hμ0 : μ ≠ 0) (hμ'0 : μ' ≠ 0) {z : ℂ}
    (hz : z ≠ 0) : n20_ee q μ μ' (q * z) = n20_ee q μ μ' z := by
  have e0 : jTheta q (-(q * z)) = -(jTheta q (-z) / -z) := by
    rw [← jTheta_mul_q hq0 hq (neg_ne_zero.mpr hz)]; congr 1; ring
  have e1 : jTheta q (-(μ * (q * z))) = -(jTheta q (-(μ * z)) / -(μ * z)) := by
    rw [← jTheta_mul_q hq0 hq (neg_ne_zero.mpr (mul_ne_zero hμ0 hz))]; congr 1; ring
  have e2 : jTheta q (-(μ' * (q * z))) = -(jTheta q (-(μ' * z)) / -(μ' * z)) := by
    rw [← jTheta_mul_q hq0 hq (neg_ne_zero.mpr (mul_ne_zero hμ'0 hz))]; congr 1; ring
  have e5 : jTheta q (-(μ * μ' * (q * z))) = -(jTheta q (-(μ * μ' * z)) / -(μ * μ' * z)) := by
    rw [← jTheta_mul_q hq0 hq (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz))]
    congr 1; ring
  have hc : (μ * μ' * z * z)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz) hz)
  rw [n20_ee, n20_ee, e0, e1, e2, e5]
  generalize jTheta q (-(μ * μ' * z)) = j5
  generalize jTheta q (-z) = j0
  generalize jTheta q (-(μ * z)) = j1
  generalize jTheta q (-(μ' * z)) = j2
  trans μ' * qPochhammerInf q q ^ 3 * jTheta q (μ / μ') * j5 * j0 * (μ * μ' * z * z)⁻¹ /
    (j1 * j2 * jTheta q μ * jTheta q μ' * (μ * μ' * z * z)⁻¹)
  · ring
  · exact mul_div_mul_right _ _ hc

/-! ### The divisor -/

/-- The order of `z ↦ j(−cz; q)` at `z₀ ≠ 0`: `1` at its zeros, `0` elsewhere. -/
theorem n23_meromorphicOrderAt_jTheta_neg_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {c z₀ : ℂ}
    (hc : c ≠ 0) (hz₀ : z₀ ≠ 0) :
    meromorphicOrderAt (fun z ↦ jTheta q (-(c * z))) z₀ =
      ((if jTheta q (-(c * z₀)) = 0 then 1 else 0 : ℤ) : WithTop ℤ) := by
  have e : (fun z ↦ jTheta q (-(c * z))) = fun z ↦ jTheta q (-c * z) :=
    funext fun z ↦ by rw [neg_mul]
  have h0 : -(c * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hz₀)
  rw [e, meromorphicOrderAt_jTheta_mul (neg_ne_zero.mpr hc), neg_mul]
  split_ifs with h
  · obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq h0).mp h
    rw [hk, meromorphicOrderAt_jTheta_zpow hq0 hq k]
    rfl
  · rw [meromorphicOrderAt_eq_zero_of_ne (analyticAt_jTheta hq h0) h]
    rfl

/-- **The divisor of `𝔢`** on `ℂ ∖ {0}`, for `μ ≠ μ′` modulo `q^ℤ`:
`ord_{z₀} 𝔢 = [j(−z₀) = 0] + [j(−μμ′z₀) = 0] − [j(−μz₀) = 0] − [j(−μ′z₀) = 0]`. -/
theorem n23_meromorphicOrderAt_ee (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ q ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ q ^ k)
    (hμμ' : ∀ k : ℤ, μ ≠ μ' * q ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    meromorphicOrderAt (n20_ee q μ μ') z₀ =
      (((if jTheta q (-z₀) = 0 then 1 else 0) +
        (if jTheta q (-(μ * μ' * z₀)) = 0 then 1 else 0) -
        (if jTheta q (-(μ * z₀)) = 0 then 1 else 0) -
        (if jTheta q (-(μ' * z₀)) = 0 then 1 else 0) : ℤ) : WithTop ℤ) := by
  have hJ := qPochhammerInf_self_ne_zero hq
  have hj3 := jTheta_ne_zero hq0 hq hμ0 hμ
  have hj4 := jTheta_ne_zero hq0 hq hμ'0 hμ'
  have hj6 : jTheta q (μ / μ') ≠ 0 :=
    jTheta_ne_zero hq0 hq (div_ne_zero hμ0 hμ'0) fun k h ↦ hμμ' k (by rw [← h]; field_simp)
  have hK : μ' * qPochhammerInf q q ^ 3 * jTheta q (μ / μ') / (jTheta q μ * jTheta q μ') ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hμ'0 (pow_ne_zero 3 hJ)) hj6) (mul_ne_zero hj3 hj4)
  have o0 := n23_meromorphicOrderAt_jTheta_neg_mul hq0 hq one_ne_zero hz₀
  have a0 : AnalyticAt ℂ (fun z ↦ jTheta q (-(1 * z))) z₀ :=
    n23_analyticAt_theta_mul hq one_ne_zero hz₀
  simp only [one_mul] at o0 a0
  have o1 := n23_meromorphicOrderAt_jTheta_neg_mul hq0 hq hμ0 hz₀
  have a1 : AnalyticAt ℂ (fun z ↦ jTheta q (-(μ * z))) z₀ := n23_analyticAt_theta_mul hq hμ0 hz₀
  have o2 := n23_meromorphicOrderAt_jTheta_neg_mul hq0 hq hμ'0 hz₀
  have a2 : AnalyticAt ℂ (fun z ↦ jTheta q (-(μ' * z))) z₀ :=
    n23_analyticAt_theta_mul hq hμ'0 hz₀
  have o5 := n23_meromorphicOrderAt_jTheta_neg_mul hq0 hq (mul_ne_zero hμ0 hμ'0) hz₀
  have a5 : AnalyticAt ℂ (fun z ↦ jTheta q (-(μ * μ' * z))) z₀ :=
    n23_analyticAt_theta_mul hq (mul_ne_zero hμ0 hμ'0) hz₀
  have e : n20_ee q μ μ' =
      (fun _ ↦ μ' * qPochhammerInf q q ^ 3 * jTheta q (μ / μ') / (jTheta q μ * jTheta q μ')) *
        (((fun z ↦ jTheta q (-(μ * μ' * z))) * fun z ↦ jTheta q (-z)) /
          ((fun z ↦ jTheta q (-(μ * z))) * fun z ↦ jTheta q (-(μ' * z)))) := by
    funext z
    simp only [n20_ee, Pi.mul_apply, Pi.div_apply]
    ring
  rw [e, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hK,
    meromorphicOrderAt_div (a5.meromorphicAt.mul a0.meromorphicAt)
      (a1.meromorphicAt.mul a2.meromorphicAt),
    meromorphicOrderAt_mul a5.meromorphicAt a0.meromorphicAt,
    meromorphicOrderAt_mul a1.meromorphicAt a2.meromorphicAt, o0, o1, o2, o5]
  generalize (if jTheta q (-z₀) = 0 then 1 else 0 : ℤ) = n0
  generalize (if jTheta q (-(μ * μ' * z₀)) = 0 then 1 else 0 : ℤ) = n5
  generalize (if jTheta q (-(μ * z₀)) = 0 then 1 else 0 : ℤ) = n1
  generalize (if jTheta q (-(μ' * z₀)) = 0 then 1 else 0 : ℤ) = n2
  have : ((n5 : WithTop ℤ) + n0 - (n1 + n2)) = ((n5 + n0 - (n1 + n2) : ℤ) : WithTop ℤ) := by
    norm_cast
  rw [this]
  congr 1
  ring

/-- **The poles of `𝔢`**: on the two spirals `−μ⁻¹q^ℤ`, `−μ′⁻¹q^ℤ` the order is `−1`. -/
theorem n23_meromorphicOrderAt_ee_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ q ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ q ^ k)
    (hμμ' : ∀ k : ℤ, μ ≠ μ' * q ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (h : jTheta q (-(μ * z₀)) = 0 ∨ jTheta q (-(μ' * z₀)) = 0) :
    meromorphicOrderAt (n20_ee q μ μ') z₀ = ((-1 : ℤ) : WithTop ℤ) := by
  have n0 : -z₀ ≠ 0 := neg_ne_zero.mpr hz₀
  have n1 : -(μ * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ0 hz₀)
  have n2 : -(μ' * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ'0 hz₀)
  have n5 : -(μ * μ' * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz₀)
  rw [n23_meromorphicOrderAt_ee hq0 hq hμ0 hμ hμ'0 hμ' hμμ' hz₀]
  rcases h with h | h
  · obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq n1).mp h
    have h0 : jTheta q (-z₀) ≠ 0 := jTheta_ne_zero hq0 hq n0 fun n hn ↦ hμ (k - n) (by
      rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    have h5 : jTheta q (-(μ * μ' * z₀)) ≠ 0 := jTheta_ne_zero hq0 hq n5 fun n hn ↦
      hμ' (n - k) (by rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    have h2 : jTheta q (-(μ' * z₀)) ≠ 0 := jTheta_ne_zero hq0 hq n2 fun n hn ↦
      hμμ' (k - n) (by rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    simp only [h0, h5, h, h2, ite_true, ite_false]
    rfl
  · obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq n2).mp h
    have h0 : jTheta q (-z₀) ≠ 0 := jTheta_ne_zero hq0 hq n0 fun n hn ↦ hμ' (k - n) (by
      rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    have h5 : jTheta q (-(μ * μ' * z₀)) ≠ 0 := jTheta_ne_zero hq0 hq n5 fun n hn ↦
      hμ (n - k) (by rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    have h1 : jTheta q (-(μ * z₀)) ≠ 0 := jTheta_ne_zero hq0 hq n1 fun n hn ↦
      hμμ' (n - k) (by rw [zpow_sub₀ hq0, ← hk, ← hn]; field_simp)
    simp only [h0, h5, h1, h, ite_true, ite_false]
    rfl

/-- The last sentence of Lemma P51 for a constant multiple `e = c·𝔢`, `c ≠ 0`: the period,
the divisor, and the simple poles on the two spirals. -/
theorem n23_P51_divisor (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ q ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ q ^ k)
    (hμμ' : ∀ k : ℤ, μ ≠ μ' * q ^ k) {c : ℂ} (hc : c ≠ 0) {e : ℂ → ℂ}
    (he : e = (fun _ ↦ c) * n20_ee q μ μ') :
    (∀ z : ℂ, z ≠ 0 → e (q * z) = e z) ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 → meromorphicOrderAt e z₀ =
      (((if jTheta q (-z₀) = 0 then 1 else 0) +
        (if jTheta q (-(μ * μ' * z₀)) = 0 then 1 else 0) -
        (if jTheta q (-(μ * z₀)) = 0 then 1 else 0) -
        (if jTheta q (-(μ' * z₀)) = 0 then 1 else 0) : ℤ) : WithTop ℤ)) ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 → jTheta q (-(μ * z₀)) = 0 ∨ jTheta q (-(μ' * z₀)) = 0 →
      meromorphicOrderAt e z₀ = ((-1 : ℤ) : WithTop ℤ)) := by
  subst he
  refine ⟨fun z hz ↦ ?_, fun z₀ hz₀ ↦ ?_, fun z₀ hz₀ h ↦ ?_⟩
  · simp only [Pi.mul_apply]
    rw [n23_ee_period hq0 hq hμ0 hμ'0 hz]
  · rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hc]
    exact n23_meromorphicOrderAt_ee hq0 hq hμ0 hμ hμ'0 hμ' hμμ' hz₀
  · rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hc]
    exact n23_meromorphicOrderAt_ee_pole hq0 hq hμ0 hμ hμ'0 hμ' hμμ' hz₀ h

/-! ### Lemma P51 -/

/-- **Lemma P51** (v83, classical). (i) For `z₀, z₁, xz₀, xz₁ ∉ q^ℤ`:
`m(x, q, z₁) − m(x, q, z₀) = z₀·J³·j(z₁/z₀)·j(xz₀z₁)/(j(z₀)·j(z₁)·j(xz₀)·j(xz₁))`
(`j = j(·; q)`, `J = (q; q)∞`). (ii) Hence, for directions `μ ≠ μ′` (mod `Q^ℤ`) and `ν ≠ ν′`
(mod `B^ℤ`): `f_μ(z) − f_μ′(z) = e_Q(z)·n_Q(z)` and `g_ν(w) − g_ν′(w) = e_P(w)·n_P(w)`, with
the theta quotients `e_Q` (`n23_eQ`), `e_P` (`n23_eP`), and `n_Q(z) = ρ(1/z)/j(−z; Q)`,
`ρ(y) = Σ_j Q^{j²}yʲ/(Q; Q)_j`, `n_P(w) = ρ_R(1/w)/j(−w; B)`,
`ρ_R(y) = Σ_j RʲB^{j²}yʲ/(B; B)_j`, `B = R²`. `e_Q` is invariant under `z → Qz` and `e_P` under
`w → Bw`; each has simple poles at the two points given by the directions, a zero on `−Q^ℤ`
(on `−B^ℤ`), and one further zero.

Scope: over `ℂ`, `0 < |q| < 1` (`Q`, `R` likewise, as free variables: no `x` with `Im x < 0`).
The five conjuncts are (i), the two identities of (ii), and the last sentence for `e_Q` and for
`e_P`. (i): `m` is `n14_m` (`appellLerch`), `j` is `jTheta`; additionally `x, z₀, z₁ ≠ 0`.
(ii): `f_μ` is the `q`-Borel sum `n20_g Q 1 μ` of the member `(Q, 1)` and `g_ν` is
`n20_g (R²) R ν` (Theorem 78 of v81); the directions are nonzero and not in `Q^ℤ` (`B^ℤ`);
pointwise for `z ≠ 0` off the poles of both sums (`j(−μz), j(−μ′z) ≠ 0`) and off the lattice
(`j(−z) ≠ 0`, where `e·n` is `0·∞` in the text and `0/0` in Lean); `μ ≠ μ′` modulo `Q^ℤ` is not
assumed in (ii) (both sides vanish otherwise). `ρ`, `ρ_R` are written out as `tsum`s. The last
sentence: for directions nonzero, not in `Q^ℤ`, and `μ ≠ μ′` modulo `Q^ℤ` (needed: otherwise
`e_Q = 0`), the period is pointwise for `z ≠ 0`, and "poles and zeros" is the divisor on
`ℂ ∖ {0}` as `meromorphicOrderAt` at every `z₀ ≠ 0` (the Lean functions have the junk value `0`
at the poles): `ord_{z₀} e_Q = [j(−z₀) = 0] + [j(−μμ′z₀) = 0] − [j(−μz₀) = 0] − [j(−μ′z₀) = 0]`
with indicators `if … then 1 else 0` in `ℤ`. So the order is `−1` exactly on the two spirals
`−μ⁻¹Q^ℤ`, `−μ′⁻¹Q^ℤ` (the "two points given by the directions", modulo the period; stated
separately as the third part), there is a zero on the lattice `−Q^ℤ` and one further zero on
`−(μμ′)⁻¹Q^ℤ`; if `μμ′ ∈ Q^ℤ` the two zeros coincide and the formula gives a double zero on the
lattice (the text does not mention this case). The same for `e_P` at the base `B = R²`.
[formalises: v83 Lemma P51] -/
theorem n23_lemmaP51 :
    (∀ q x z₀ z₁ : ℂ, q ≠ 0 → ‖q‖ < 1 → x ≠ 0 → z₀ ≠ 0 → z₁ ≠ 0 →
      (∀ k : ℤ, z₀ ≠ q ^ k) → (∀ k : ℤ, z₁ ≠ q ^ k) → (∀ k : ℤ, x * z₀ ≠ q ^ k) →
      (∀ k : ℤ, x * z₁ ≠ q ^ k) →
      n14_m x q z₁ - n14_m x q z₀ =
        z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁) /
          (jTheta q z₀ * jTheta q z₁ * jTheta q (x * z₀) * jTheta q (x * z₁))) ∧
    (∀ Q μ μ' z : ℂ, Q ≠ 0 → ‖Q‖ < 1 → μ ≠ 0 → (∀ k : ℤ, μ ≠ Q ^ k) → μ' ≠ 0 →
      (∀ k : ℤ, μ' ≠ Q ^ k) → z ≠ 0 → jTheta Q (-(μ * z)) ≠ 0 → jTheta Q (-(μ' * z)) ≠ 0 →
      jTheta Q (-z) ≠ 0 →
      n20_g Q 1 μ z - n20_g Q 1 μ' z = n23_eQ Q μ μ' z *
        ((∑' j : ℕ, Q ^ (j ^ 2) * (1 / z) ^ j / qPochhammer Q Q j) / jTheta Q (-z))) ∧
    (∀ R ν ν' w : ℂ, R ≠ 0 → ‖R‖ < 1 → ν ≠ 0 → (∀ k : ℤ, ν ≠ (R ^ 2) ^ k) → ν' ≠ 0 →
      (∀ k : ℤ, ν' ≠ (R ^ 2) ^ k) → w ≠ 0 → jTheta (R ^ 2) (-(ν * w)) ≠ 0 →
      jTheta (R ^ 2) (-(ν' * w)) ≠ 0 → jTheta (R ^ 2) (-w) ≠ 0 →
      n20_g (R ^ 2) R ν w - n20_g (R ^ 2) R ν' w = n23_eP R ν ν' w *
        ((∑' j : ℕ, R ^ j * (R ^ 2) ^ (j ^ 2) * (1 / w) ^ j / qPochhammer (R ^ 2) (R ^ 2) j) /
          jTheta (R ^ 2) (-w))) ∧
    (∀ Q μ μ' : ℂ, Q ≠ 0 → ‖Q‖ < 1 → μ ≠ 0 → (∀ k : ℤ, μ ≠ Q ^ k) → μ' ≠ 0 →
      (∀ k : ℤ, μ' ≠ Q ^ k) → (∀ k : ℤ, μ ≠ μ' * Q ^ k) →
      (∀ z : ℂ, z ≠ 0 → n23_eQ Q μ μ' (Q * z) = n23_eQ Q μ μ' z) ∧
      (∀ z₀ : ℂ, z₀ ≠ 0 → meromorphicOrderAt (n23_eQ Q μ μ') z₀ =
        (((if jTheta Q (-z₀) = 0 then 1 else 0) +
          (if jTheta Q (-(μ * μ' * z₀)) = 0 then 1 else 0) -
          (if jTheta Q (-(μ * z₀)) = 0 then 1 else 0) -
          (if jTheta Q (-(μ' * z₀)) = 0 then 1 else 0) : ℤ) : WithTop ℤ)) ∧
      (∀ z₀ : ℂ, z₀ ≠ 0 → jTheta Q (-(μ * z₀)) = 0 ∨ jTheta Q (-(μ' * z₀)) = 0 →
        meromorphicOrderAt (n23_eQ Q μ μ') z₀ = ((-1 : ℤ) : WithTop ℤ))) ∧
    (∀ R ν ν' : ℂ, R ≠ 0 → ‖R‖ < 1 → ν ≠ 0 → (∀ k : ℤ, ν ≠ (R ^ 2) ^ k) → ν' ≠ 0 →
      (∀ k : ℤ, ν' ≠ (R ^ 2) ^ k) → (∀ k : ℤ, ν ≠ ν' * (R ^ 2) ^ k) →
      (∀ w : ℂ, w ≠ 0 → n23_eP R ν ν' (R ^ 2 * w) = n23_eP R ν ν' w) ∧
      (∀ w₀ : ℂ, w₀ ≠ 0 → meromorphicOrderAt (n23_eP R ν ν') w₀ =
        (((if jTheta (R ^ 2) (-w₀) = 0 then 1 else 0) +
          (if jTheta (R ^ 2) (-(ν * ν' * w₀)) = 0 then 1 else 0) -
          (if jTheta (R ^ 2) (-(ν * w₀)) = 0 then 1 else 0) -
          (if jTheta (R ^ 2) (-(ν' * w₀)) = 0 then 1 else 0) : ℤ) : WithTop ℤ)) ∧
      (∀ w₀ : ℂ, w₀ ≠ 0 →
        jTheta (R ^ 2) (-(ν * w₀)) = 0 ∨ jTheta (R ^ 2) (-(ν' * w₀)) = 0 →
        meromorphicOrderAt (n23_eP R ν ν') w₀ = ((-1 : ℤ) : WithTop ℤ))) := by
  refine ⟨n20_lemmaP51.1, n20_lemmaP51.2.1, n20_lemmaP51.2.2, ?_, ?_⟩
  · intro Q μ μ' hQ0 hQ hμ0 hμ hμ'0 hμ' hμμ'
    have hP : qPochhammerInf (-Q) Q ≠ 0 := n20c_Pinf_ne_zero hQ (by rwa [norm_neg])
    exact n23_P51_divisor hQ0 hQ hμ0 hμ hμ'0 hμ' hμμ'
      (inv_ne_zero (mul_ne_zero two_ne_zero hP)) (n23_eQ_eq Q μ μ')
  · intro R ν ν' hR0 hR hν0 hν hν'0 hν' hνν'
    have hB0 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
    have hB : ‖R ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hR two_ne_zero
    have hP : qPochhammerInf (-R) (R ^ 2) ≠ 0 := n20c_Pinf_ne_zero hB (by rwa [norm_neg])
    exact n23_P51_divisor hB0 hB hν0 hν hν'0 hν' hνν' (inv_ne_zero hP) (n23_eP_eq R ν ν')

end MockTheta.N23
