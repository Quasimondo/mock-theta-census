module

public import MockTheta.N14T74c
public import MockTheta.N18T66
public import MockTheta.N18T80
import Mathlib.Tactic

/-!
# Theorem 75 (b), (c) of v77: the generating function of `Ψ̂_i`

Notation of v77 over `ℂ`, `0 < |q| < 1`: `Ψ_i`, `ν_i`, `𝔪`, `ψ`, `T`, `ρ_n`, `Λ_i` as in
`MockTheta.N14T74a`, `MockTheta.N14T74c` (`n14_Psi`, `V76C.cnu`, `n14_frakm`, `n14_psi`, `n14_T`,
`n14_rho`, `n14_Lambda`), `φ_ev` of v73 (`n18_phiEv`), and

`ĉ = φ_ev/(4J₁³)` (`n26_t75_chat`),  `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i` (`n26_t75_PsiHat`).

* `n26_t75_chat_eq`: `ĉ = (J₁³/(4ψ²))·½[T(r)² + T(−r)²]` for `r² = q` (v77, summary item 2);
* `n26_t75_frakm_sub`: `𝔪 − ĉ = ½[m(1, q, r) + m(1, q, −r)]` for `r² = q`;
* `n26_theorem75_b`: Theorem 75 (b);
* `n26_theorem75_c`: Theorem 75 (c).

Part (a) is in `MockTheta.N26T75a`.
-/

@[expose] public section

namespace MockTheta.N26

open MockTheta.V76C QSeries.AppellLerch QSeries.Analytic QSeries.Identities
  MockTheta.N14 MockTheta.N18

variable {q : ℂ}

/-- `ĉ = φ_ev/(4J₁³)` (v77). -/
noncomputable def n26_t75_chat (q : ℂ) : ℂ := n18_phiEv q / (4 * qPochhammerInf q q ^ 3)

/-- `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i` (v77). -/
noncomputable def n26_t75_PsiHat (q : ℂ) (i : ℤ) : ℂ :=
  n14_Psi q i - (n14_frakm q - n26_t75_chat q) * cnu q i

/-- `ψ(r²) = J/(ab)²` with `a = (r; r²)∞`, `b = (−r; r²)∞`, `J = (r²; r²)∞`, in the form
`ψ·(ab)² = J`. -/
theorem n26_t75_psi_mul {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n14_psi (r ^ 2) * (qPochhammerInf r (r ^ 2) * qPochhammerInf (-r) (r ^ 2)) ^ 2 =
      qPochhammerInf (r ^ 2) (r ^ 2) := by
  have hq0 := n18_sq_ne_zero hr0
  have hq := n18_norm_sq_lt hr
  have h1 := n14_psi_eq hq0 hq
  change jTheta (r ^ 2) (-1) = _ at h1
  rw [jTheta_neg_one hq] at h1
  have h2 := qPochhammerInf_mul_neg hq r
  have h3 := qPochhammerInf_neg_mul_odd hq
  rw [h2]
  set N := qPochhammerInf (-r ^ 2) (r ^ 2)
  set O := qPochhammerInf (r ^ 2) ((r ^ 2) ^ 2)
  set J := qPochhammerInf (r ^ 2) (r ^ 2)
  linear_combination (-(O ^ 2) / 2) * h1 + (J * (N * O + 1)) * h3

/-- `ĉ = (J₁³/(4ψ²))·T₊`, `T₊ = ½[T(q^{1/2})² + T(−q^{1/2})²]` (v77, summary item 2 and the proof
of Theorem 75 (b)), for every square root `r` of `q`. -/
theorem n26_t75_chat_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℂ} (hrq : r ^ 2 = q) :
    n26_t75_chat q = qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) *
      (1 / 2 * (n14_T q r ^ 2 + n14_T q (-r) ^ 2)) := by
  have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [← hrq, h]; norm_num)
  have hr : ‖r‖ < 1 := by
    have h1 : ‖r‖ ^ 2 < 1 := by rwa [← norm_pow, hrq]
    exact (sq_lt_one_iff₀ (norm_nonneg r)).mp h1
  have hψ := n26_t75_psi_mul hr0 hr
  have hJ := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hr)
  have hb := n18_Pi_ne_zero hr
  have ha : qPochhammerInf r (r ^ 2) ≠ 0 := qinf_ne (n18_norm_sq_lt hr) hr
  have hψ0 : n14_psi (r ^ 2) ≠ 0 := fun h ↦ hJ (by rw [← hψ, h, zero_mul])
  subst hrq
  rw [n26_t75_chat, n18_phiEv_eq rfl, n18_phi_eq_prod hr0 hr, n18_phi_neg_eq_prod hr0 hr]
  simp only [n14_T, n14_j, neg_neg]
  rw [jTheta_sq_self hr0, jTheta_sq_neg hr0]
  set a := qPochhammerInf r (r ^ 2)
  set b := qPochhammerInf (-r) (r ^ 2)
  set J := qPochhammerInf (r ^ 2) (r ^ 2)
  set P := n14_psi (r ^ 2)
  have hJP : J = P * (a * b) ^ 2 := hψ.symm
  rw [hJP]
  field_simp
  ring

/-- `𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})]` (v77, Theorem 75 (b)), for every square
root `r` of `q`. -/
theorem n26_t75_frakm_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℂ} (hrq : r ^ 2 = q) :
    n14_frakm q - n26_t75_chat q = 1 / 2 * (n14_m 1 q r + n14_m 1 q (-r)) := by
  have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [← hrq, h]; norm_num)
  have hr : ‖r‖ < 1 := by
    have h1 : ‖r‖ ^ 2 < 1 := by rwa [← norm_pow, hrq]
    exact (sq_lt_one_iff₀ (norm_nonneg r)).mp h1
  have h1 := n14_lemmaP22.2 r hr0 hr
  have h2 := n14_lemmaP22.2 (-r) (neg_ne_zero.mpr hr0) (by rwa [norm_neg])
  rw [neg_sq] at h2
  subst hrq
  rw [n26_t75_chat, n18_phiEv_eq rfl, h1, h2]
  ring

/-- **Theorem 75 (b)** (v77): with `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i`, for `|q| < |z| < 1`,
`Σ_i zⁱq^{i(i−1)/2}·Ψ̂_i = E(z)·[ĉ − (J₁³/(4ψ²))·T(z)²]
= (q/z;q)∞·(J₁³/(4ψ²))·[T₊·j(−z; q) − j(z; q)²/j(−z; q)]`, with
`T₊ = ½[T(q^{1/2})² + T(−q^{1/2})²]`. Equivalently
`𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})]`.

Scope: `q, z ∈ ℂ`, `0 < |q| < 1`; `q^{1/2}` is any `r ∈ ℂ` with `r² = q` (both square roots are
covered; `T₊`, `φ_ev` and the mean of `m` do not depend on the choice). `Ψ̂_i` is
`n26_t75_PsiHat` (`Ψ_i` = `n14_Psi`, `ν_i` = `MockTheta.V76C.cnu`, `𝔪 = m(1, q, −1)` =
`n14_frakm`), `ĉ = φ_ev/(4J₁³)` is `n26_t75_chat` with `φ_ev = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴]` =
`n18_phiEv`, `J₁ = (q; q)∞`, `ψ` = `n14_psi`, `T(z) = j(z; q)/j(−z; q)` = `n14_T`,
`E(z) = (q/z; q)∞·j(−z; q)`, `i(i−1)/2` = `zChoose2 i`; the sum over `ℤ` as `HasSum`.
[formalises: v77 Theorem 75 (b)] -/
theorem n26_theorem75_b (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℂ} (hrq : r ^ 2 = q) :
    (∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * n26_t75_PsiHat q i)
        (qPochhammerInf (q / z) q * n14_j (-z) q * (n26_t75_chat q -
          qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2)) ∧
      qPochhammerInf (q / z) q * n14_j (-z) q * (n26_t75_chat q -
          qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2) =
        qPochhammerInf (q / z) q * (qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2)) *
          (1 / 2 * (n14_T q r ^ 2 + n14_T q (-r) ^ 2) * n14_j (-z) q -
            n14_j z q ^ 2 / n14_j (-z) q)) ∧
    n14_frakm q - n26_t75_chat q = 1 / 2 * (n14_m 1 q r + n14_m 1 q (-r)) := by
  refine ⟨fun z hqz hz ↦ ?_, n26_t75_frakm_sub hq0 hq hrq⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have hnz := n14_neg_ne_zpow hq0 hq hqz hz
  have hj : n14_j (-z) q ≠ 0 := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) hnz
  obtain ⟨ha, -, ha3⟩ := n14_theorem74_a hq0 hq hqz hz
  have hν := (theorem72_a_gen hq0 hq hz0).2
  rw [n14_ctheta_eq hq0 hq hz0] at hν
  have hb := (n14_theorem74_b hq0 hq).2 z hz0 fun k h ↦ hnz k (by rw [h, neg_neg])
  rw [ha3] at ha
  constructor
  · have h := ha.sub (hν.mul_left (n14_frakm q - n26_t75_chat q))
    have ev : qPochhammerInf (q / z) q * n14_j (-z) q * n14_m 1 q (-z) -
        (n14_frakm q - n26_t75_chat q) * (qPochhammerInf (q / z) q * jTheta q (-z)) =
        qPochhammerInf (q / z) q * n14_j (-z) q * (n26_t75_chat q -
          qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2) := by
      rw [hb]
      change _ - (appellLerch 1 q (-1) - _) * (_ * n14_j (-z) q) = _
      ring
    rw [ev] at h
    exact h.congr_fun fun i ↦ by rw [n26_t75_PsiHat]; ring
  · rw [n26_t75_chat_eq hq0 hq hrq, n14_T, n14_T, n14_T]
    field_simp

/-- **Theorem 75 (c)** (v77): for all `i ∈ ℤ`,
`q^{i(i−1)/2}·Ψ̂_i = ĉ·q^{i(i−1)/2}·ν_i − ((−1)ⁱ/(2ψ))·Λ_i`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i` is `n26_t75_PsiHat`, `ĉ = φ_ev/(4J₁³)`
is `n26_t75_chat` (`φ_ev` = `n18_phiEv`, with the principal square root; any square root gives
the same value, `n18_phiEv_eq`), `ν_i` is `MockTheta.V76C.cnu`, `ψ` is `n14_psi`, `Λ_i` is
`n14_Lambda` (with `ρ_n` = `n14_rho`), `i(i−1)/2` is `zChoose2 i`.
[formalises: v77 Theorem 75 (c)] -/
theorem n26_theorem75_c (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    q ^ zChoose2 i * n26_t75_PsiHat q i =
      n26_t75_chat q * q ^ zChoose2 i * cnu q i -
        (-1) ^ i / (2 * n14_psi q) * n14_Lambda q i := by
  have h := (n14_theorem74_d hq0 hq).2 i
  rw [n26_t75_PsiHat]
  linear_combination h

end MockTheta.N26
