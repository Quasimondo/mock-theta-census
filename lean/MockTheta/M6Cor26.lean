module

public import MockTheta.M6Eval
import Mathlib.Tactic

/-!
# v150 Corollary 26 (d): the relation (†) of v108

With `Q = e(z)`, `s = Q^{1/2} = e(z/2)` (`Im z > 0`):

* `N⁻_a(z) = Q^{−Q_k(a)}𝒩⁻_a(Q)` (v108, notation), the cone sum `𝒩⁻_a` of v99, v105 summed as a
  series in `s` (`m6_Nneg`); `N₁ = (N⁻_{(3,1)}, N⁻_{(1,1)})` for `k = 1` (`m6_N1`) and
  `N₂ = (N⁻_a)_a` for the six components `a = (5,3), (5,1), (3,3), (3,1), (1,3), (1,1)` of `k = 2`
  (`m6_N2`);
* `ĉ(z)_a = ε_a·e(−Q₂(a)z)·𝒞*_a(Q)` (v108 §0 item 1), `𝒞*_a` the rule of the component applied to
  the remainders `c_κ = u_{−κ} − a_κu₀ − b_κu₋₁` (`m6_chat`);
* `m(z)`, `W₁`, `W₂` as in v108 (`MockTheta.M5.m5_mat`, `m5_W1`, `m5_W2`), `Ψ_k` the period
  functions of v99 built from `N_k` (`MockTheta.M5.m5_Psi`).

All the series converge absolutely (`m6_converge`). `N₂ = mN₁ + ĉ` (`m6_decomp`) is
`𝒩⁻_a = ε_a(𝒜*_a u₀ + ℬ*_a u₋₁ + 𝒞*_a)` (`m6_formal`, from Corollary 26 (b)) evaluated, with the
entries of `m` the values of `−ε_a e(…)𝒜*_a`, `−ε_a e(…)ℬ*_a` (`m6_link`, Theorems 116, 117);
with Theorem 119 it gives (†) (`m5_dagger_of_decomp`, the argument of Corollary 10 of v112).
-/

open Finset Filter Complex Matrix
open QSeries.Analytic QSeries.Modular QSeries.Identities
open scoped Real QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.M6

open MockTheta.ZS MockTheta.RS MockTheta.Theorem31 MockTheta.V107
open MockTheta.V152 MockTheta.M5

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ ℂ

/-- `s = e(z/2) = Q^{1/2}`. -/
def m6_s (z : ℂ) : ℂ := cexp (π * I * z)

/-- `N⁻_a(z) = Q^{−Q_k(a)}𝒩⁻_a(Q)`, `a = (α, β)`, the cone sum summed as a series in
`s = e(z/2)`. -/
def m6_Nneg (k : ℕ) (α β : ℤ) (z : ℂ) : ℂ :=
  m6_Φ z (-m6_Qk k α β) * m6_ev (𝓛 (NminusG k α β)) (m6_s z)

/-- `N₁(z) = (N⁻_{(3,1)}(z), N⁻_{(1,1)}(z))`, `k = 1`. -/
def m6_N1 (z : ℂ) : Fin 2 → ℂ := ![m6_Nneg 1 3 1 z, m6_Nneg 1 1 1 z]

/-- `N₂(z) = (N⁻_a(z))_a`, `k = 2`, rows `(5,3), (5,1), (3,3), (3,1), (1,3), (1,1)`. -/
def m6_N2 (z : ℂ) : Fin 6 → ℂ := fun i ↦ m6_Nneg 2 (m6_al i) (m6_be i) z

/-- `ĉ(z)_a = ε_a·e(−Q₂(a)z)·𝒞*_a(Q)`, `𝒞*_a` the rule of row `a` applied to the remainders
`c_κ` (v108 §0 item 1). -/
def m6_chat (z : ℂ) : Fin 6 → ℂ := fun i ↦
  (m6_eps i : ℂ) * m6_Φ z (-m6_Qk 2 (m6_al i) (m6_be i)) * m6_ev (m6_rule i m6_c) (qOf z)

lemma m6_s_sq (z : ℂ) : m6_s z ^ 2 = qOf z := by
  rw [m6_s, qOf, ← Complex.exp_nat_mul]; ring_nf

lemma m6_s_ne (z : ℂ) : m6_s z ≠ 0 := Complex.exp_ne_zero _

lemma m6_s_lt {z : ℂ} (hz : 0 < z.im) : ‖m6_s z‖ < 1 := by
  rw [m6_s, Complex.norm_exp]
  have h : (π * I * z).re = -(π * z.im) := by simp [Complex.mul_re]
  rw [h, ← Real.exp_zero, Real.exp_lt_exp]
  nlinarith [Real.pi_pos]

lemma m6_qOf_ne (z : ℂ) : qOf z ≠ 0 := Complex.exp_ne_zero _

lemma m6_qOf_lt {z : ℂ} (hz : 0 < z.im) : ‖qOf z‖ < 1 := by
  rw [← m6_s_sq, norm_pow]
  have := m6_s_lt hz
  have h0 := norm_nonneg (m6_s z)
  nlinarith

lemma m6_eps_sq (i : ℕ) : (m6_eps i : ℂ) ^ 2 = 1 := by
  unfold m6_eps; split_ifs <;> norm_num

/-- `u₀ = −𝒩⁻_{(3,1)}`, `u₋₁ = −Q·𝒩⁻_{(1,1)}` (`k = 1`), in `ℂ((s))`. -/
lemma m6_U01 : kf_U (K := ℂ) 0 = -𝓛 (NminusG 1 3 1) ∧
    kf_U (K := ℂ) 1 = -(sL ^ 2 * 𝓛 (NminusG 1 1 1)) := by
  refine ⟨by simp [kf_U, uK, NminusG_one], ?_⟩
  simp only [kf_U, uK, NminusG_one, map_neg, map_mul, map_pow]
  rfl

/-- **`𝒞*_a` converges**, with value `ε_a𝒩⁻_a + 𝒜*_a𝒩⁻_{(3,1)} + Q·ℬ*_a𝒩⁻_{(1,1)}` (all at
`s = e(z/2)`). -/
lemma m6_lev_C (i : Fin 6) {z : ℂ} (hz : 0 < z.im) :
    ∃ B, LEv (m6_rule i m6_c) (qOf z)
      ((m6_eps i : ℂ) * m6_ev (𝓛 (NminusG 2 (m6_al i) (m6_be i))) (m6_s z) +
        (qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Arow i) (qOf z) *
          m6_ev (𝓛 (NminusG 1 3 1)) (m6_s z) +
        (qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Brow i) (qOf z) *
          m6_ev (𝓛 (NminusG 1 1 1)) (m6_s z)) B := by
  have hs0 := m6_s_ne z
  have hs := m6_s_lt hz
  obtain ⟨B2, h2⟩ := m6_lev_cone 2 (m6_al i) (m6_be i) hs0 hs
  obtain ⟨B31, h31⟩ := m6_lev_cone 1 3 1 hs0 hs
  obtain ⟨B11, h11⟩ := m6_lev_cone 1 1 1 hs0 hs
  obtain ⟨⟨BA, hA⟩, ⟨BB, hB⟩⟩ := m6_lev_AB i (m6_qOf_ne z) (m6_qOf_lt hz)
  rw [← m6_s_sq, ← LEv.expandL_iff] at hA hB
  have hf := m6_formal (K := ℂ) two_ne_zero i
  obtain ⟨u0, u1⟩ := m6_U01
  have hC : expandL 2 (m6_rule i m6_c) = (m6_eps i : ℂ⸨X⸩) * 𝓛 (NminusG 2 (m6_al i) (m6_be i)) +
      expandL 2 (m6_rule i (aSeq pp)) * 𝓛 (NminusG 1 3 1) +
      expandL 2 (pp * m6_rule i (bSeq pp)) * 𝓛 (NminusG 1 1 1) := by
    rw [hf, u0, u1, map_mul (expandL 2) pp, kf_σ_pp, Qt_eq2]
    ring
  have hL := ((((LEv.C (m6_eps i : ℂ) (m6_s z)).mul h2).add (hA.mul h31)).add (hB.mul h11))
  rw [map_intCast, ← hC, LEv.expandL_iff, m6_s_sq] at hL
  exact ⟨_, hL⟩

/-- **All the series converge**: the cone sums at `s = e(z/2)` and the series `𝒞*_a` at
`Q = e(z)`, absolutely. -/
theorem m6_converge {z : ℂ} (hz : 0 < z.im) :
    (∀ (k : ℕ) (α β : ℤ), ∃ B, LEv (𝓛 (NminusG k α β)) (m6_s z) (m6_ev (𝓛 (NminusG k α β))
      (m6_s z)) B) ∧
    ∀ i : Fin 6, ∃ B, LEv (m6_rule i m6_c) (qOf z) (m6_ev (m6_rule i m6_c) (qOf z)) B :=
  ⟨fun k α β ↦ m6_lev_cone k α β (m6_s_ne z) (m6_s_lt hz),
    fun i ↦ (m6_lev_C i hz).imp fun _ h ↦ m6_lev_ev h⟩

/-- **`N₂ = m·N₁ + ĉ`** on the upper half plane (v108 §0 item 1 with Observation M15, here from
Theorem 145 through Corollary 26 (b)). -/
theorem m6_decomp {z : ℂ} (hz : 0 < z.im) : m6_N2 z = m5_mat z *ᵥ m6_N1 z + m6_chat z := by
  funext i
  obtain ⟨B, hC⟩ := m6_lev_C i hz
  obtain ⟨l0, l1⟩ := m6_link i hz
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, m5_mat, Matrix.of_apply,
    m6_N1, m6_N2, m6_chat, m6_Nneg, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  rw [Fin.val_zero, Fin.val_one, l0, l1, m6_ev_eq hC]
  have hΦ1 : m6_Φ z (m6_Qk 1 3 1 - m6_Qk 2 (m6_al i) (m6_be i)) * m6_Φ z (-m6_Qk 1 3 1) =
      m6_Φ z (-m6_Qk 2 (m6_al i) (m6_be i)) := by rw [m6_Φ_add]; ring_nf
  have hΦ2 : m6_Φ z (m6_Qk 1 1 1 - m6_Qk 2 (m6_al i) (m6_be i)) * m6_Φ z (-m6_Qk 1 1 1) =
      m6_Φ z (-m6_Qk 2 (m6_al i) (m6_be i)) := by rw [m6_Φ_add]; ring_nf
  have hε := m6_eps_sq i
  set X := m6_Φ z (-m6_Qk 2 (m6_al i) (m6_be i))
  set n := m6_ev (𝓛 (NminusG 2 (m6_al i) (m6_be i))) (m6_s z)
  set A := (qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Arow i) (qOf z)
  set Bv := (qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Brow i) (qOf z)
  set e : ℂ := (m6_eps i : ℂ)
  linear_combination (-(X * n)) * hε + (e * A * m6_ev (𝓛 (NminusG 1 3 1)) (m6_s z)) * hΦ1 +
    (e * Bv * m6_ev (𝓛 (NminusG 1 1 1)) (m6_s z)) * hΦ2

/-- **Corollary 26 (d)** (v150): the relation (†) of v108,

  `ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)`   for all `z` with `Im z > 0`,

holds; the series involved converge absolutely.

Scope: over `ℂ`, `Q = e(z)`, the cone sums `𝒩⁻` of v99, v105 (`NminusG`, series in
`s = Q^{1/2}`) evaluated at `s = e(z/2)`; `N_k`, `ĉ`, `m`, `W_k`, `Ψ_k` as in v108 and v112
(`m6_N1`, `m6_N2`, `m6_chat`, `m5_mat`, `m5_W1`, `m5_W2`, `m5_Psi`); `ĉ` is built from the rules
`R1`, `RA3`, `R3` of v104, v105 (double sums) applied to the remainders `c_κ` (`m6_c`), as
`𝒜*`, `ℬ*` are in Theorems 116, 117. The first two conjuncts state that the cone sums (every
`k`, `α`, `β`) and the six series `𝒞*` converge absolutely, so that the values are the sums of
the series. The proof is that of the text: `N₂ = mN₁ + ĉ` (`m6_decomp`, from Theorem 145 in the
form of Corollary 26 (b), Theorems 116, 117) and Corollary 10 of v112 with Theorem 119
(`m5_dagger_of_decomp`, `theorem119`). Theorem 108 (c) of v99 (`W₂² = 1`) is not needed for this
direction. The period functions `Ψ_k` are used as defined from `N_k`
(`Ψ_k(x) = F_k(x) − x⁻¹W_kF_k(−1/x)`, `F_k(x) = −N_k(−x)`); their continuation to the cut plane
(Theorem 109 of v99) is not part of the statement.

[formalises: v150 Corollary 26 (d)] -/
theorem corollary26_d {z : ℂ} (hz : 0 < z.im) :
    (∀ (k : ℕ) (α β : ℤ), ∃ B, LEv (𝓛 (NminusG k α β)) (m6_s z) (m6_ev (𝓛 (NminusG k α β))
      (m6_s z)) B) ∧
    (∀ i : Fin 6, ∃ B, LEv (m6_rule i m6_c) (qOf z) (m6_ev (m6_rule i m6_c) (qOf z)) B) ∧
    m6_chat z + z⁻¹ • m5_W2 *ᵥ m6_chat (-1 / z) =
      m5_mat z *ᵥ m5_Psi m5_W1 m6_N1 (-z) - m5_Psi m5_W2 m6_N2 (-z) :=
  ⟨(m6_converge hz).1, (m6_converge hz).2,
    m5_dagger_of_decomp m6_N1 m6_N2 m6_chat (fun _ hw ↦ m6_decomp hw) hz⟩

section Whole

open MockTheta.V104

variable {K : Type*} [Field K]

local notation "𝓚" => HahnSeries.ofPowerSeries ℤ K
local notation "𝔷" a:max b:max => expandL (K := K) 2 (zR a b)

/-- **Corollary 26** (v150), (a) to (d): for `k = 2`, `ℓ = 1, 2`, `β = 5 − 2ℓ`,
(a) Observation M11: `R_{2,ℓ} = −𝒩⁻_{(5,β)}`, `R^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}`;
(b) (★) of v104 and its analogues: `𝔲_±`, `𝔴_±`, `𝔳_±` through the cone sums;
(c) Observation M30 (a) of v144: `Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)}`, `r = 1, 2, 3`;
(d) the relation (†) of v108 for all `z` in the upper half plane.

Scope: (a)–(c) as `corollary26_a`, `corollary26_b_whole`, `corollary26_c` (in `K((s))`,
`Q = s²`, `K` a field with `2 ≠ 0`; (a), (c) proved from Corollary 27 of v151 and Theorem 146
rather than through the equivalences of v145; (b) by inverting `C_{ℓ,ρ}`); (d) as
`corollary26_d`, over `ℂ`, with the convergence of the series included and `Ψ_k` the period
functions defined from `N_k` (their continuation to the cut plane is not part of the statement).

[formalises: v150 Corollary 26] -/
theorem corollary26 (h2 : (2 : K) ≠ 0) :
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 →
      ruleB 0 ℓ 1 = -𝓚 (NminusG 2 5 (5 - 2 * ℓ)) ∧
        MockTheta.V152.R3 0 ℓ = 𝓚 (NminusG 2 1 (5 - 2 * ℓ))) ∧
    ((kf_uPq Qt kf_U = -(𝔷 1 0 * 𝓚 (NminusG 2 5 3)) - 𝔷 0 1 * 𝓚 (NminusG 2 5 1) ∧
      kf_uMq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓚 (NminusG 2 5 3)) - 𝔷 0 0 * 𝓚 (NminusG 2 5 1)) ∧
    (kf_wPq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓚 (NminusG 2 3 3)) - 𝔷 0 0 * 𝓚 (NminusG 2 3 1) ∧
      kf_wMq Qt kf_U = -(Qt * 𝔷 1 0 * 𝓚 (NminusG 2 3 3)) - Qt * 𝔷 0 1 * 𝓚 (NminusG 2 3 1)) ∧
    (kf_vPq Qt kf_U = -(Qt ^ 2 * 𝔷 1 0 * 𝓚 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 1 * 𝓚 (NminusG 2 1 1) ∧
      kf_vMq Qt kf_U =
        -(Qt ^ 3 * 𝔷 1 1 * 𝓚 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 0 * 𝓚 (NminusG 2 1 1))) ∧
    (∀ ℓ r : ℕ, 1 ≤ ℓ → ℓ ≤ 2 → 1 ≤ r → r ≤ 3 →
      ∑ ρ ∈ Icc (1 : ℕ) 2, 𝓚 (Cm 2 ℓ ρ) * frakN 2 r ρ =
        -𝓚 (PowerSeries.X ^ (r - 1) * NminusG 2 (7 - 2 * r) (5 - 2 * ℓ))) ∧
    ∀ z : ℂ, 0 < z.im →
      m6_chat z + z⁻¹ • m5_W2 *ᵥ m6_chat (-1 / z) =
        m5_mat z *ᵥ m5_Psi m5_W1 m6_N1 (-z) - m5_Psi m5_W2 m6_N2 (-z) :=
  ⟨fun ℓ h1 h2' ↦ corollary26_a h2 ℓ h1 h2', corollary26_b_whole h2,
    fun ℓ r a b c d ↦ corollary26_c h2 ℓ r a b c d, fun _ hz ↦ (corollary26_d hz).2.2⟩

end Whole

end MockTheta.M6
