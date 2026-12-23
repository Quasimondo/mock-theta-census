module

public import MockTheta.N20T90d
public import MockTheta.N20T80
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# Lemma P52 of v84: the constants as values of one elliptic function

Notation of `MockTheta.N20T90c`: `S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)²` (`n20_SB`, it is
`−P(ν; B)` with `QSeries.AppellLerch.weierP`). Part (a) is `MockTheta.N20.n20_lemmaP52_a`. Here:

* `n23_lemmaP52_b`: (b), `ε(ν) = [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²J_B³)` for `B = R²`, with
  the `ε` of Theorem 80 of v82 (`MockTheta.N18.n18_eps`);
* `n23_cHat`, `n23_cHat_eq`, `n23_lemmaP52_c`: `ĉ = φ_ev/(4J₁³)` (v73, v77) is the mean of
  `c_Q·T_Q²` over `±Q^{1/2}` (the part of Theorem 75 (b) of v77 that is used), and (c),
  `ĉ − c_Q·T_Q(−μ)² = [½S_Q(Q^{1/2}) + ½S_Q(−Q^{1/2}) − S_Q(μ)]/J_Q³`;
* `n23_weierP_S`, `n23_lemmaP52_d`: the law of `P(·; q)` under `τ → −1/τ`,
  `P(e(z′/τ); e(−1/τ)) − P(e(z/τ); e(−1/τ)) = τ²·[P(e(z′); e(τ)) − P(e(z); e(τ))]`, from the
  law of `ϑ` (`QSeries.Modular.oddTheta_S`) and of `η`; and (d);
* `n23_kappaP`, `n23_lemmaP52_e`: (e), `κ₊·x²/(Π²J_B³) = (Q; Q²)²∞/(2J_Q³)` for `R = −P`, from
  the laws of `η` (`QSeries.Modular.qPochhammerInf_self_dual`, `qPochhammerInf_neg_self_dual`);
* `n23_lemmaP52`: Lemma P52 of v84, the whole statement.
-/

@[expose] public section

namespace MockTheta.N23

open Complex Real QSeries.AppellLerch QSeries.Identities QSeries.Analytic QSeries.Modular
  MockTheta.N14 MockTheta.N18 MockTheta.N20

/-! ### (b) -/

/-- **Lemma P52 (b)** (v84): `ε(ν) = [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²·J_B³)` for `B = R²`.

Scope: `t ∈ ℂ` is the text's `R`, `0 < |t| < 1`, `B = t²`, `ν ≠ 0`, `ν ∉ B^ℤ`; `ε` is the
constant of Theorem 80 of v82, `n18_eps` (`[m(1, B, ν) − 𝔪(B)]/Π² + ⅛Π⁶J_B`),
`Π = (−t; t²)∞`, `J_B = (t²; t²)∞`, `S_B` is `n20_SB`. The text says "given Theorem 80"; the
part of Theorem 80 that is used (`ε(−1) + ε(R) = 0`) is proved in Lean, so there is no
hypothesis.
[formalises: v84 Lemma P52 (b)] -/
theorem n23_lemmaP52_b {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ν : ℂ} (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ (t ^ 2) ^ k) :
    n18_eps t ν = (n20_SB (t ^ 2) (-1) / 2 + n20_SB (t ^ 2) t / 2 - n20_SB (t ^ 2) ν) /
      (qPochhammerInf (-t) (t ^ 2) ^ 2 * qPochhammerInf (t ^ 2) (t ^ 2) ^ 3) := by
  have hB0 := n18_sq_ne_zero ht0
  have hB := n18_norm_sq_lt ht
  have h1 := n20_lemmaP52_a hB0 hB hν0 hν (neg_ne_zero.mpr one_ne_zero)
    (neg_one_ne_zpow two_ne_zero hB)
  have h2 := n20_lemmaP52_a hB0 hB hν0 hν ht0 (n18_ne_sq_zpow ht0 ht)
  have e1 := n18_eps_neg_one t
  have e2 := n18_eps_self ht0 ht
  simp only [n18_eps] at e1 e2 ⊢
  linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 +
    1 / (2 * qPochhammerInf (-t) (t ^ 2) ^ 2) * h1 +
    1 / (2 * qPochhammerInf (-t) (t ^ 2) ^ 2) * h2

/-! ### (c) -/

/-- `ĉ = φ_ev/(4J₁³)` with `φ_ev = ½[φ(Q^{1/2})⁴ + φ(−Q^{1/2})⁴]` (v73, v77), as a function of
`s = Q^{1/2}`. -/
noncomputable def n23_cHat (s : ℂ) : ℂ :=
  (n14_phi s ^ 4 + n14_phi (-s) ^ 4) / 2 / (4 * qPochhammerInf (s ^ 2) (s ^ 2) ^ 3)

/-- `c_Q·T_Q(−s)² = ¼(−s; Q)⁸∞·J_Q` at the half period `s = Q^{1/2}`. -/
theorem n23_cT_half {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 / (4 * n14_psi (s ^ 2) ^ 2) * n14_T (s ^ 2) (-s) ^ 2 =
      qPochhammerInf (-s) (s ^ 2) ^ 8 * qPochhammerInf (s ^ 2) (s ^ 2) / 4 := by
  have hPi := n18_Pi_ne_zero hs
  have h1 := n18_eps_eq hs0 hs hs0 (n18_ne_sq_zpow hs0 hs)
  rw [n18_eps_self hs0 hs] at h1
  have h2 : qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 / (4 * n14_psi (s ^ 2) ^ 2) *
      n14_T (s ^ 2) (-s) ^ 2 / qPochhammerInf (-s) (s ^ 2) ^ 2 =
      qPochhammerInf (-s) (s ^ 2) ^ 6 * qPochhammerInf (s ^ 2) (s ^ 2) / 4 := by
    linear_combination h1
  rw [div_eq_iff (pow_ne_zero 2 hPi)] at h2
  linear_combination h2

/-- **`ĉ` is the mean of `c_Q·T_Q²` over the two points `±Q^{1/2}`** (Theorem 75 (b) of v77,
the statement on `T₊`): `ĉ = c_Q·½[T_Q(s)² + T_Q(−s)²]`, `Q = s²`, `c_Q = J_Q³/(4ψ(Q)²)`. -/
theorem n23_cHat_eq {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n23_cHat s = qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 / (4 * n14_psi (s ^ 2) ^ 2) *
      (n14_T (s ^ 2) s ^ 2 + n14_T (s ^ 2) (-s) ^ 2) / 2 := by
  have hJ := QSeries.AppellLerch.qPochhammerInf_self_ne_zero (n18_norm_sq_lt hs)
  have h1 := n23_cT_half hs0 hs
  have h2 := n23_cT_half (neg_ne_zero.mpr hs0) (by rwa [norm_neg])
  rw [neg_sq, neg_neg] at h2
  rw [n23_cHat, n18_phi_eq_prod hs0 hs, n18_phi_neg_eq_prod hs0 hs, mul_add, add_div, h1, h2]
  field_simp
  ring

/-- **Lemma P52 (c)** (v84):
`δ(μ) := ĉ − c_Q·T_Q(−μ)² = [½S_Q(Q^{1/2}) + ½S_Q(−Q^{1/2}) − S_Q(μ)]/J_Q³`.

Scope: `s ∈ ℂ` is `Q^{1/2}`, `0 < |s| < 1`, `Q = s²`, `μ ≠ 0`, `μ ∉ Q^ℤ`;
`ĉ = φ_ev/(4J_Q³)`, `φ_ev = ½[φ(s)⁴ + φ(−s)⁴]` is `n23_cHat` (`φ = n14_phi`),
`c_Q = J_Q³/(4ψ(Q)²)` (`n14_psi`), `T_Q(z) = j(z; Q)/j(−z; Q)` (`n14_T`), `S_Q` is `n20_SB`.
The text says "given Theorem 75 (b) of v77"; the part of that theorem that is used (`ĉ` is the
mean of `c_Q·T_Q²` over `±Q^{1/2}`) is proved here (`n23_cHat_eq`, from Theorem 80 of v82), so
there is no hypothesis.
[formalises: v84 Lemma P52 (c)] -/
theorem n23_lemmaP52_c {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ (s ^ 2) ^ k) :
    n23_cHat s - qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 / (4 * n14_psi (s ^ 2) ^ 2) *
        n14_T (s ^ 2) (-μ) ^ 2 =
      (n20_SB (s ^ 2) s / 2 + n20_SB (s ^ 2) (-s) / 2 - n20_SB (s ^ 2) μ) /
        qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 := by
  have hQ0 := n18_sq_ne_zero hs0
  have hQ := n18_norm_sq_lt hs
  have hs' := n18_ne_sq_zpow hs0 hs
  have hns' : ∀ k : ℤ, -s ≠ (s ^ 2) ^ k := fun k ↦ by
    have := n18_ne_sq_zpow (neg_ne_zero.mpr hs0) (by rwa [norm_neg]) k
    rwa [neg_sq] at this
  have h74 := (n14_theorem74_b hQ0 hQ).2
  have t1 := h74 (-μ) (neg_ne_zero.mpr hμ0) fun k h ↦ hμ k (neg_injective h)
  have t2 := h74 (-s) (neg_ne_zero.mpr hs0) fun k h ↦ hs' k (neg_injective h)
  have t3 := h74 s hs0 fun k h ↦ hns' k (neg_eq_iff_eq_neg.mpr h)
  rw [neg_neg] at t1 t2
  have a1 := n20_lemmaP52_a hQ0 hQ hμ0 hμ hs0 hs'
  have a2 := n20_lemmaP52_a hQ0 hQ hμ0 hμ (neg_ne_zero.mpr hs0) hns'
  have hc := n23_cHat_eq hs0 hs
  linear_combination hc + (1 / 2 : ℂ) * a1 + (1 / 2 : ℂ) * a2 - t1 + (1 / 2 : ℂ) * t2 +
    (1 / 2 : ℂ) * t3

/-! ### (d): the law of `P(·; q)` under `τ → −1/τ` -/

/-- `ϑ(u, τ) = −(c/e^{πiu})·j(e(u); e(τ))` with `c = e^{πiτ/4}·i`. -/
theorem n23_oddTheta_eq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta u τ =
      -(cexp (π * I * τ / 4) * I / cexp (π * I * u)) * jTheta (qOf τ) (qOf u) := by
  have e1 : jtp (qOf τ * qOf u) (qOf τ) = jTheta (qOf τ) (qOf τ * qOf u) := by
    simp only [jtp, jTheta]; ring
  have e2 : cexp (π * I * τ / 4 + π * I * (u + 1 / 2)) =
      cexp (π * I * τ / 4) * cexp (π * I * u) * I := by
    rw [show π * I * τ / 4 + π * I * (u + 1 / 2) = π * I * τ / 4 + π * I * u + π / 2 * I by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have e3 : qOf u = cexp (π * I * u) ^ 2 := by
    rw [qOf, sq, ← Complex.exp_add]; congr 1; ring
  have hE : cexp (π * I * u) ≠ 0 := Complex.exp_ne_zero _
  rw [oddTheta_eq_jtp u hτ, e1, jTheta_mul_q (qOf_ne_zero τ) (norm_qOf_lt_one hτ)
    (qOf_ne_zero u), e2, e3]
  field_simp

/-- `ϑ(u, τ) ≠ 0` for `e(u) ∉ e(τ)^ℤ`. -/
theorem n23_oddTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ}
    (hu : ∀ k : ℤ, qOf u ≠ qOf τ ^ k) : oddTheta u τ ≠ 0 := by
  rw [n23_oddTheta_eq hτ]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero)
    (Complex.exp_ne_zero _)))
    (jTheta_ne_zero (qOf_ne_zero τ) (norm_qOf_lt_one hτ) (qOf_ne_zero u) hu)

/-- `P(e(a′)) − P(e(a))` as a quotient of the functions `ϑ`:
`c²J⁶·ϑ(a′ − a)·ϑ(a + a′)/(ϑ(a)²·ϑ(a′)²)`, `c = e^{πiτ/4}·i`. -/
theorem n23_weierP_sub_oddTheta {τ : ℂ} (hτ : 0 < τ.im) {a a' : ℂ}
    (ha : ∀ k : ℤ, qOf a ≠ qOf τ ^ k) (ha' : ∀ k : ℤ, qOf a' ≠ qOf τ ^ k) :
    weierP (qOf τ) (qOf a') - weierP (qOf τ) (qOf a) =
      (cexp (π * I * τ / 4) * I) ^ 2 * qPochhammerInf (qOf τ) (qOf τ) ^ 6 *
        oddTheta (a' - a) τ * oddTheta (a + a') τ / (oddTheta a τ ^ 2 * oddTheta a' τ ^ 2) := by
  have hq0 := qOf_ne_zero τ
  have hq := norm_qOf_lt_one hτ
  have h := weierP_sub hq0 hq (qOf_ne_zero a) (qOf_ne_zero a') ha ha'
  have hj3 := jTheta_ne_zero hq0 hq (qOf_ne_zero a) ha
  have hj4 := jTheta_ne_zero hq0 hq (qOf_ne_zero a') ha'
  have q1 : qOf a' / qOf a = qOf (a' - a) := by
    rw [div_eq_iff (qOf_ne_zero a), ← qOf_add]; congr 1; ring
  have q2 : qOf a * qOf a' = qOf (a + a') := (qOf_add a a').symm
  have w1 : cexp (π * I * (a' - a)) = cexp (π * I * a') / cexp (π * I * a) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have w2 : cexp (π * I * (a + a')) = cexp (π * I * a) * cexp (π * I * a') := by
    rw [← Complex.exp_add]; congr 1; ring
  have w3 : qOf a = cexp (π * I * a) ^ 2 := by
    rw [qOf, sq, ← Complex.exp_add]; congr 1; ring
  rw [h, q1, q2, n23_oddTheta_eq hτ (a' - a), n23_oddTheta_eq hτ (a + a'),
    n23_oddTheta_eq hτ a, n23_oddTheta_eq hτ a', w1, w2, w3]
  have hc : cexp (π * I * τ / 4) * I ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero
  have hA : cexp (π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hA' : cexp (π * I * a') ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * τ / 4) * I = c at hc ⊢
  generalize cexp (π * I * a) = A at hA ⊢
  generalize cexp (π * I * a') = A' at hA' ⊢
  generalize jTheta (qOf τ) (qOf a) = j3 at hj3 ⊢
  generalize jTheta (qOf τ) (qOf a') = j4 at hj4 ⊢
  field_simp

/-- `c²J⁶ = −(e(τ/24)·J)⁶` for `c = e^{πiτ/4}·i`. -/
theorem n23_c_sq (τ J : ℂ) :
    (cexp (π * I * τ / 4) * I) ^ 2 * J ^ 6 = -(qOf (τ / 24) * J) ^ 6 := by
  have e : cexp (π * I * τ / 4) ^ 2 = qOf (τ / 24) ^ 6 := by
    rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, I_sq, e]
  ring

/-- **The law of `P(·; q)` under `τ → −1/τ`**: for `Im τ > 0`,
`P(e(z′/τ); e(−1/τ)) − P(e(z/τ); e(−1/τ)) = τ²·[P(e(z′); e(τ)) − P(e(z); e(τ))]`
(`e(u) = e^{2πiu}`), off the poles. -/
theorem n23_weierP_S {τ : ℂ} (hτ : 0 < τ.im) {z z' : ℂ}
    (hz : ∀ k : ℤ, qOf z ≠ qOf τ ^ k) (hz' : ∀ k : ℤ, qOf z' ≠ qOf τ ^ k)
    (hw : ∀ k : ℤ, qOf (z / τ) ≠ qOf (-1 / τ) ^ k)
    (hw' : ∀ k : ℤ, qOf (z' / τ) ≠ qOf (-1 / τ) ^ k) :
    weierP (qOf (-1 / τ)) (qOf (z' / τ)) - weierP (qOf (-1 / τ)) (qOf (z / τ)) =
      τ ^ 2 * (weierP (qOf τ) (qOf z') - weierP (qOf τ) (qOf z)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.2 hτ0)
  have hS0 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0 h.1
  have hS2 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hdual := qPochhammerInf_self_dual hτ
  have hX : cexp (π * I * (z' - z) ^ 2 / τ) * cexp (π * I * (z + z') ^ 2 / τ) =
      cexp (π * I * z ^ 2 / τ) ^ 2 * cexp (π * I * z' ^ 2 / τ) ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hϑ3 := n23_oddTheta_ne_zero hτ hz
  have hϑ4 := n23_oddTheta_ne_zero hτ hz'
  rw [n23_weierP_sub_oddTheta hτ' hw hw', n23_weierP_sub_oddTheta hτ hz hz', n23_c_sq, n23_c_sq,
    hdual, ← sub_div, ← add_div, oddTheta_S (z' - z) hτ0, oddTheta_S (z + z') hτ0,
    oddTheta_S z hτ0, oddTheta_S z' hτ0]
  have hX3 : cexp (π * I * z ^ 2 / τ) ≠ 0 := Complex.exp_ne_zero _
  have hX4 : cexp (π * I * z' ^ 2 / τ) ≠ 0 := Complex.exp_ne_zero _
  have hX2 : cexp (π * I * (z + z') ^ 2 / τ) ≠ 0 := Complex.exp_ne_zero _
  have hX1 : cexp (π * I * (z' - z) ^ 2 / τ) =
      cexp (π * I * z ^ 2 / τ) ^ 2 * cexp (π * I * z' ^ 2 / τ) ^ 2 /
        cexp (π * I * (z + z') ^ 2 / τ) := by
    rw [eq_div_iff hX2]; exact hX
  have hM0 : -I * (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hS0
  have hI6 : (-I) ^ 6 = -1 := by
    rw [show (-I) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]; norm_num
  have hSK : ((-I * τ) ^ (1 / 2 : ℂ) * (qOf (τ / 24) * qPochhammerInf (qOf τ) (qOf τ))) ^ 6 =
      -(-I * (-I * τ) ^ (1 / 2 : ℂ)) ^ 6 * (qOf (τ / 24) * qPochhammerInf (qOf τ) (qOf τ)) ^ 6 := by
    rw [mul_pow, mul_pow (-I), hI6]; ring
  have hτ2 : τ ^ 2 = -(-I * (-I * τ) ^ (1 / 2 : ℂ)) ^ 4 := by
    rw [show (-I * (-I * τ) ^ (1 / 2 : ℂ)) ^ 4 =
        (I ^ 2) ^ 2 * (((-I * τ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, hS2, mul_pow, neg_sq, I_sq]
    ring
  have hM : ∀ X ϑ₀ : ℂ, -I * (-I * τ) ^ (1 / 2 : ℂ) * X * ϑ₀ =
      (-I * (-I * τ) ^ (1 / 2 : ℂ)) * (X * ϑ₀) := fun X ϑ₀ ↦ by ring
  rw [hτ2, hSK, hM, hM, hM, hM, hX1]
  generalize -I * (-I * τ) ^ (1 / 2 : ℂ) = M at hM0 ⊢
  generalize cexp (π * I * (z + z') ^ 2 / τ) = X2 at hX2 ⊢
  generalize cexp (π * I * z ^ 2 / τ) = X3 at hX3 ⊢
  generalize cexp (π * I * z' ^ 2 / τ) = X4 at hX4 ⊢
  generalize oddTheta z τ = ϑ3 at hϑ3 ⊢
  generalize oddTheta z' τ = ϑ4 at hϑ4 ⊢
  field_simp

/-- `e(a) ∉ e(τ)^ℤ` for `a ∉ ℤ + τℤ`. -/
theorem n23_qOf_ne_zpow {a τ : ℂ} (h : ∀ m k : ℤ, a ≠ m + k * τ) (k : ℤ) :
    qOf a ≠ qOf τ ^ k := fun e ↦ by
  have h1 : qOf (a - k * τ) = 1 := by
    rw [sub_eq_add_neg, qOf_add, e, qOf_zpow, qOf, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; ring
  obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one h1
  exact h n k (by linear_combination hn)

/-- **Lemma P52 (d)** (v84), the identity: for `B = P² = e^{2πi/x}` and `Q = e^{−2πix}`,
`S_B(e^{2πiα/x}) − S_B(e^{2πiα′/x}) = x²·[S_Q(e^{2πiα}) − S_Q(e^{2πiα′})]`. -/
theorem n23_lemmaP52_d_main {x : ℂ} (hx : x.im < 0) {α α' : ℂ}
    (hα : ∀ m n : ℤ, α ≠ m + n * x) (hα' : ∀ m n : ℤ, α' ≠ m + n * x) :
    n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α / x)) -
        n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α' / x)) =
      x ^ 2 * (n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α)) -
        n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α'))) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hτ : 0 < (-x).im := by rw [neg_im]; linarith
  have c1 : ∀ β : ℂ, (∀ m n : ℤ, β ≠ m + n * x) → ∀ k : ℤ, qOf (-β) ≠ qOf (-x) ^ k :=
    fun β hβ ↦ n23_qOf_ne_zpow fun m k h ↦ hβ (-m) k (by push_cast; linear_combination -h)
  have c2 : ∀ β : ℂ, (∀ m n : ℤ, β ≠ m + n * x) →
      ∀ k : ℤ, qOf (-β / -x) ≠ qOf (-1 / -x) ^ k :=
    fun β hβ ↦ n23_qOf_ne_zpow fun m k h ↦ hβ k m (by
      have h' : -β / -x * x = (m + k * (-1 / -x)) * x := by rw [h]
      field_simp at h'
      linear_combination h')
  have key := n23_weierP_S hτ (c1 α hα) (c1 α' hα') (c2 α hα) (c2 α' hα')
  have e1 : qOf (-1 / -x) = cexp (2 * π * I / x) := by
    rw [qOf]; congr 1; field_simp
  have e2 : ∀ β : ℂ, qOf (-β / -x) = cexp (2 * π * I * β / x) := fun β ↦ by
    rw [qOf]; congr 1; field_simp
  have e3 : qOf (-x) = cexp (-(2 * π * I * x)) := by
    rw [qOf]; congr 1; ring
  have e4 : ∀ β : ℂ, qOf (-β) = (cexp (2 * π * I * β))⁻¹ := fun β ↦ by
    rw [qOf, ← Complex.exp_neg]; congr 1; ring
  have hQ0 : cexp (-(2 * π * I * x)) ≠ 0 := Complex.exp_ne_zero _
  rw [e1, e2, e2, e3, e4, e4, weierP_inv hQ0 (Complex.exp_ne_zero _),
    weierP_inv hQ0 (Complex.exp_ne_zero _), neg_sq] at key
  rw [n20c_SB_eq, n20c_SB_eq, n20c_SB_eq, n20c_SB_eq]
  linear_combination key

/-- **Lemma P52 (d)** (v84), the points of order two: `α = x/2, ½ + x/2, ½` give
`μ = Q^{1/2}/Q, −Q^{1/2}/Q, −1` (so `μ ≡ Q^{1/2}, −Q^{1/2}, −1` modulo `Q^ℤ`) and
`ν = e^{2πiα/x} = −1, R, −R` for `R = −P`, `P = e^{πi/x}`; here `Q^{1/2} = e^{−πix}`. -/
theorem n23_lemmaP52_d_points {x : ℂ} (hx0 : x ≠ 0) :
    (cexp (2 * π * I * (x / 2)) = cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
      cexp (2 * π * I * (x / 2) / x) = -1) ∧
    (cexp (2 * π * I * (1 / 2 + x / 2)) = -cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
      cexp (2 * π * I * (1 / 2 + x / 2) / x) = -cexp (π * I / x)) ∧
    (cexp (2 * π * I * (1 / 2)) = -1 ∧ cexp (2 * π * I * (1 / 2) / x) = cexp (π * I / x)) := by
  have h1 : cexp (π * I) = -1 := by simp
  have e1 : cexp (2 * π * I * (x / 2)) = cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  refine ⟨⟨e1, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← h1]; congr 1; field_simp
  · rw [neg_div, ← e1, ← mul_neg_one, ← h1, ← Complex.exp_add]; congr 1; ring
  · rw [← mul_neg_one, ← h1, ← Complex.exp_add]; congr 1; field_simp
  · rw [← h1]; congr 1; ring
  · congr 1; field_simp

/-- **Lemma P52 (d)** (v84): for `B = P² = e^{2πi/x}`,
`S_B(e^{2πiα/x}) − S_B(e^{2πiα′/x}) = x²·[S_Q(e^{2πiα}) − S_Q(e^{2πiα′})]`, and the points of
order two correspond: `α = x/2, ½ + x/2, ½` (`μ ≡ Q^{1/2}, −Q^{1/2}, −1`) go to
`ν = −1, R, −R` for `R = −P`.

Scope: `x ∈ ℂ`, `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`; `α, α′ ∉ ℤ + xℤ` (off the poles;
on them `n20_SB` is a `tsum` with a term `1/0`); `S` is `n20_SB`. The second sentence is
stated as the six values `μ = e^{2πiα}` and `ν = e^{2πiα/x}` at the three `α`, with
`Q^{1/2} = e^{−πix}`: `μ = Q^{1/2}/Q, −Q^{1/2}/Q, −1` (the text's `≡` is modulo `Q^ℤ`) and
`ν = −1, −P, P`. The proof is not by `℘` but by the laws of `ϑ` and `η` under `τ → −1/τ`
(`n23_weierP_S`).
[formalises: v84 Lemma P52 (d)] -/
theorem n23_lemmaP52_d {x : ℂ} (hx : x.im < 0) :
    (∀ α α' : ℂ, (∀ m n : ℤ, α ≠ m + n * x) → (∀ m n : ℤ, α' ≠ m + n * x) →
      n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α / x)) -
          n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α' / x)) =
        x ^ 2 * (n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α)) -
          n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α')))) ∧
    ((cexp (2 * π * I * (x / 2)) = cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
      cexp (2 * π * I * (x / 2) / x) = -1) ∧
    (cexp (2 * π * I * (1 / 2 + x / 2)) = -cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
      cexp (2 * π * I * (1 / 2 + x / 2) / x) = -cexp (π * I / x)) ∧
    (cexp (2 * π * I * (1 / 2)) = -1 ∧ cexp (2 * π * I * (1 / 2) / x) = cexp (π * I / x))) :=
  ⟨fun _ _ hα hα' ↦ n23_lemmaP52_d_main hx hα hα',
    n23_lemmaP52_d_points fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx⟩

/-! ### (e) -/

/-- `κ₊ = −(ix)^{−1/2}·Q^{5/24}·P^{−1/6}` (v72, Theorem 64 of v73), with `Q^α = e^{−2πixα}`,
`P^α = e^{πiα/x}` and the principal branch of `(ix)^{−1/2}` (`Re(ix) > 0` for `Im x < 0`). -/
noncomputable def n23_kappaP (x : ℂ) : ℂ :=
  -(I * x) ^ (-(1 / 2) : ℂ) * cexp (-(2 * π * I * x) * (5 / 24)) * cexp (π * I * (-(1 / 6)) / x)

/-- The algebra of Lemma P52 (e). -/
theorem n23_P52e_alg {S a d' r A Bq x2 : ℂ} (hS : S ≠ 0) (ha : a ≠ 0) (hd' : d' ≠ 0)
    (hr : r ≠ 0) (hr2 : r ^ 2 = 2) (hA : A ≠ 0) (hBq : Bq ≠ 0) (hx2 : x2 = -S ^ 4) :
    -S⁻¹ * a ^ 5 * d' ^ 4 * x2 / ((Bq * r * a / d') ^ 2 * (S * a * A * d' ^ 2) ^ 3) =
      (1 / Bq) ^ 2 / (2 * A ^ 3) := by
  subst hx2
  rw [← hr2]
  field_simp

/-- **Lemma P52 (e)** (v84): `κ₊·x²/(Π²·J_B³) = (Q; Q²)²∞/(2J_Q³)` for `R = −P`.

Scope: `x ∈ ℂ`, `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, `R = −P`, `B = R²`;
`Π = (−R; R²)∞`, `J_B = (R²; R²)∞`, `J_Q = (Q; Q)∞`, with `R` written out as `−e^{πi/x}`;
`κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}` is `n23_kappaP` (v73; fractional powers of `Q`, `P` as
exponentials, `(ix)^{−1/2}` the principal branch). The laws of `η` are
`QSeries.Modular.qPochhammerInf_self_dual` and `qPochhammerInf_neg_self_dual`.
[formalises: v84 Lemma P52 (e)] -/
theorem n23_lemmaP52_e {x : ℂ} (hx : x.im < 0) :
    n23_kappaP x * x ^ 2 /
        (qPochhammerInf (-(-cexp (π * I / x))) ((-cexp (π * I / x)) ^ 2) ^ 2 *
          qPochhammerInf ((-cexp (π * I / x)) ^ 2) ((-cexp (π * I / x)) ^ 2) ^ 3) =
      qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x)) ^ 2) ^ 2 /
        (2 * qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) ^ 3) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hy : 0 < (-x).im := by rw [neg_im]; linarith
  have hQ := norm_qOf_lt_one hy
  have h1 := qPochhammerInf_self_dual hy
  have h2 := qPochhammerInf_neg_self_dual hy
  have eQ : qOf (-x) = cexp (-(2 * π * I * x)) := by rw [qOf]; congr 1; ring
  have eP : qOf (-1 / -x / 2) = cexp (π * I / x) := by rw [qOf]; congr 1; field_simp
  have eB : qOf (-1 / -x) = cexp (π * I / x) ^ 2 := by
    rw [← eP, qOf_pow]; congr 1; push_cast; field_simp
  have eS : -I * -x = I * x := by ring
  rw [eQ, eB, eS] at h1
  rw [eQ, eP] at h2
  -- the fractional powers
  have ha' : qOf (- -x / 24) * qOf (-x / 24) = 1 := by
    rw [← qOf_add, show - -x / 24 + -x / 24 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  have hd' : qOf (1 / -x / 48) ^ 2 * qOf (-1 / -x / 24) = 1 := by
    rw [qOf_pow, ← qOf_add, qOf, ← Complex.exp_zero]; congr 1; push_cast; field_simp; ring
  have hk1 : cexp (-(2 * π * I * x) * (5 / 24)) = qOf (-x / 24) ^ 5 := by
    rw [qOf_pow, qOf]; congr 1; push_cast; ring
  have hk2 : cexp (π * I * (-(1 / 6)) / x) * qOf (-1 / -x / 24) ^ 2 = 1 := by
    rw [qOf_pow, qOf, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; field_simp; ring
  have hS2 : ((I * x) ^ (1 / 2 : ℂ)) ^ 2 = I * x := by
    rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hS0 : (I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ mul_ne_zero I_ne_zero hx0 h.1
  have hx2 : x ^ 2 = -((I * x) ^ (1 / 2 : ℂ)) ^ 4 := by
    rw [show ((I * x) ^ (1 / 2 : ℂ)) ^ 4 = (((I * x) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, hS2,
      mul_pow, I_sq]
    ring
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- Euler: `(Q; Q²)∞·(−Q; Q)∞ = 1`
  have s1 := qPochhammerInf_split_sq (cexp (-(2 * π * I * x))) (by rwa [eQ] at hQ)
  have s2 := qPochhammerInf_mul_neg_sq (cexp (-(2 * π * I * x))) (by rwa [eQ] at hQ)
  rw [← pow_two] at s1
  have hA : qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) ≠ 0 :=
    QSeries.AppellLerch.qPochhammerInf_self_ne_zero (by rwa [eQ] at hQ)
  have hA2 : qPochhammerInf (cexp (-(2 * π * I * x)) ^ 2) (cexp (-(2 * π * I * x)) ^ 2) ≠ 0 :=
    fun h0 ↦ hA (by rw [s1, h0, mul_zero])
  have hEu : qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x)) ^ 2) *
      qPochhammerInf (-cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) = 1 := by
    apply mul_right_cancel₀ hA2
    linear_combination s2 - qPochhammerInf (-cexp (-(2 * π * I * x)))
      (cexp (-(2 * π * I * x))) * s1
  have hBq : qPochhammerInf (-cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) ≠ 0 :=
    right_ne_zero_of_mul_eq_one hEu
  have ha0 : qOf (-x / 24) ≠ 0 := qOf_ne_zero _
  have hd'0 : qOf (1 / -x / 48) ≠ 0 := qOf_ne_zero _
  rw [n23_kappaP, neg_neg, neg_sq, Complex.cpow_neg, hk1]
  generalize (I * x) ^ (1 / 2 : ℂ) = S at h1 hS0 hx2 ⊢
  generalize qOf (-x / 24) = a at h1 ha' ha0 ⊢
  generalize qOf (- -x / 24) = a' at h2 ha'
  generalize qOf (-1 / -x / 24) = d at h1 hd' hk2
  generalize qOf (1 / -x / 48) = d' at h2 hd' hd'0 ⊢
  generalize cexp (π * I * (-(1 / 6)) / x) = k2 at hk2 ⊢
  generalize ((√2 : ℝ) : ℂ) = r at h2 hr hr2
  generalize qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) = A at h1 hA ⊢
  generalize qPochhammerInf (-cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) = Bq
    at h2 hEu hBq
  generalize qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x)) ^ 2) = Eu
    at hEu ⊢
  generalize qPochhammerInf (cexp (π * I / x)) (cexp (π * I / x) ^ 2) = C at h2 ⊢
  generalize qPochhammerInf (cexp (π * I / x) ^ 2) (cexp (π * I / x) ^ 2) = D at h1 ⊢
  generalize x ^ 2 = x2 at hx2 ⊢
  have h2' : Bq * r = a' * d' * C := by rw [h2]; field_simp
  have hD : D = S * a * A * d' ^ 2 := by linear_combination d' ^ 2 * h1 - D * hd'
  have hC : C = Bq * r * a / d' := by
    rw [eq_div_iff hd'0]
    linear_combination -a * h2' - C * d' * ha'
  have hk : k2 = d' ^ 4 := by
    linear_combination d' ^ 4 * hk2 - k2 * (d' ^ 2 * d + 1) * hd'
  have hE : Eu = 1 / Bq := by rw [eq_div_iff hBq]; exact hEu
  rw [hD, hC, hk, hE]
  exact n23_P52e_alg hS0 ha0 hd'0 hr hr2 hA hBq hx2

/-! ### The whole lemma -/

/-- **Lemma P52** (v84), the constants as values of one elliptic function
`S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)²`:
(a) `m(1, B, ν) − m(1, B, ν′) = [S_B(ν′) − S_B(ν)]/J_B³` for every base `B`;
(b) `ε(ν) = [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²·J_B³)` for `B = R²`;
(c) `δ(μ) := ĉ − c_Q·T_Q(−μ)² = [½S_Q(Q^{1/2}) + ½S_Q(−Q^{1/2}) − S_Q(μ)]/J_Q³`;
(d) for `B = P² = e^{2πi/x}`:
`S_B(e^{2πiα/x}) − S_B(e^{2πiα′/x}) = x²·[S_Q(e^{2πiα}) − S_Q(e^{2πiα′})]`, and the points of
order two correspond;
(e) `κ₊·x²/(Π²·J_B³) = (Q; Q²)²∞/(2J_Q³)` for `R = −P`.

Scope: the conjunction of `n20_lemmaP52_a`, `n23_lemmaP52_b`, `n23_lemmaP52_c`,
`n23_lemmaP52_d`, `n23_lemmaP52_e`, each with its own quantifiers; see their scopes. In short:
in (a)–(c) the base is any `B` (resp. `B = t²`, `Q = s²`) with `0 < |B| < 1` and the
directions are nonzero and off `B^ℤ`; `t` is the text's `R`, `s` is `Q^{1/2}`; `ε` is
`n18_eps`, `ĉ` is `n23_cHat`. In (d), (e): `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`,
`α, α′ ∉ ℤ + xℤ`, `κ₊` is `n23_kappaP`, `R = −P` written out. The text has "(b) given
Theorem 80, (c) given Theorem 75 (b) of v77"; there are no hypotheses here, the parts of the
two theorems that are used are proved in Lean (`n18_eps_self`, `n23_cHat_eq`).
[formalises: v84 Lemma P52] -/
theorem n23_lemmaP52 :
    (∀ B ν ν' : ℂ, B ≠ 0 → ‖B‖ < 1 → ν ≠ 0 → (∀ k : ℤ, ν ≠ B ^ k) → ν' ≠ 0 →
      (∀ k : ℤ, ν' ≠ B ^ k) →
      n14_m 1 B ν - n14_m 1 B ν' = (n20_SB B ν' - n20_SB B ν) / qPochhammerInf B B ^ 3) ∧
    (∀ t ν : ℂ, t ≠ 0 → ‖t‖ < 1 → ν ≠ 0 → (∀ k : ℤ, ν ≠ (t ^ 2) ^ k) →
      n18_eps t ν = (n20_SB (t ^ 2) (-1) / 2 + n20_SB (t ^ 2) t / 2 - n20_SB (t ^ 2) ν) /
        (qPochhammerInf (-t) (t ^ 2) ^ 2 * qPochhammerInf (t ^ 2) (t ^ 2) ^ 3)) ∧
    (∀ s μ : ℂ, s ≠ 0 → ‖s‖ < 1 → μ ≠ 0 → (∀ k : ℤ, μ ≠ (s ^ 2) ^ k) →
      n23_cHat s - qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 / (4 * n14_psi (s ^ 2) ^ 2) *
          n14_T (s ^ 2) (-μ) ^ 2 =
        (n20_SB (s ^ 2) s / 2 + n20_SB (s ^ 2) (-s) / 2 - n20_SB (s ^ 2) μ) /
          qPochhammerInf (s ^ 2) (s ^ 2) ^ 3) ∧
    (∀ x : ℂ, x.im < 0 →
      (∀ α α' : ℂ, (∀ m n : ℤ, α ≠ m + n * x) → (∀ m n : ℤ, α' ≠ m + n * x) →
        n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α / x)) -
            n20_SB (cexp (2 * π * I / x)) (cexp (2 * π * I * α' / x)) =
          x ^ 2 * (n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α)) -
            n20_SB (cexp (-(2 * π * I * x))) (cexp (2 * π * I * α')))) ∧
      ((cexp (2 * π * I * (x / 2)) = cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
        cexp (2 * π * I * (x / 2) / x) = -1) ∧
      (cexp (2 * π * I * (1 / 2 + x / 2)) = -cexp (-(π * I * x)) / cexp (-(2 * π * I * x)) ∧
        cexp (2 * π * I * (1 / 2 + x / 2) / x) = -cexp (π * I / x)) ∧
      (cexp (2 * π * I * (1 / 2)) = -1 ∧
        cexp (2 * π * I * (1 / 2) / x) = cexp (π * I / x)))) ∧
    (∀ x : ℂ, x.im < 0 →
      n23_kappaP x * x ^ 2 /
          (qPochhammerInf (-(-cexp (π * I / x))) ((-cexp (π * I / x)) ^ 2) ^ 2 *
            qPochhammerInf ((-cexp (π * I / x)) ^ 2) ((-cexp (π * I / x)) ^ 2) ^ 3) =
        qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x)) ^ 2) ^ 2 /
          (2 * qPochhammerInf (cexp (-(2 * π * I * x))) (cexp (-(2 * π * I * x))) ^ 3)) :=
  ⟨fun _ _ _ hB0 hB hν0 hν hν'0 hν' ↦ n20_lemmaP52_a hB0 hB hν0 hν hν'0 hν',
    fun _ _ ht0 ht hν0 hν ↦ n23_lemmaP52_b ht0 ht hν0 hν,
    fun _ _ hs0 hs hμ0 hμ ↦ n23_lemmaP52_c hs0 hs hμ0 hμ,
    fun _ hx ↦ n23_lemmaP52_d hx, fun _ hx ↦ n23_lemmaP52_e hx⟩

end MockTheta.N23
