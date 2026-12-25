module

public import MockTheta.N71GP270Tag
public import MockTheta.N71CP269
public import MockTheta.N71BP248
public import MockTheta.N71BBi
public import MockTheta.N71EP271b
public import MockTheta.N71FFinal
import Mathlib.Tactic

/-!
# v218 Lemmas P269, P271 and Theorem 231 with the hypotheses discharged

* Lemma P269 whole: (a) is `n71_b_P269_a` (helper B), (b)–(e) are `n71_c_P269bcde`.
* Lemma P271 (a), (b): `n71_e_P271_a`, `n71_e_P271_b` with `𝔟_i` from `n71_b_BI` (Lemma P269 (a))
  and Lemma P270 `n71_gp_P270`; they discharge `n71_f_H271a`, `n71_f_H271` of `N71FHyp.lean`.
* Theorem 231, Corollary 82 (b) and Corollary 83 of v219 then depend only on Lemma P250 (c) of
  v212 (`n71_f_H250`).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N71

/-- **Lemma P269** of v218, all parts: (a) `n71_b_P269_a`, (b)–(e) `n71_c_P269bcde`.

Scope: the conjunction of the parts with their scopes; in (a) the winding number 2 is replaced by
what the text uses it for (`x₀` is the only zero of `f` in `Ḡ_i`).
[formalises: v218 Lemma P269] -/
theorem n71_z_P269 : type_of% n71_b_P269_a ∧ type_of% n71_c_P269bcde :=
  ⟨n71_b_P269_a, n71_c_P269bcde⟩

/-- **Lemma P271 (a)** of v218: `|β_j| ≤ K·j!·0.385^{−j}` (`β_j = b_j = V190.bP j`).

Scope: `n71_e_P271_a` with Lemma P269 (a) supplied by `n71_b_BI`.
[formalises: v218 Lemma P271 (a)] -/
theorem n71_z_P271a : ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j :=
  n71_e_P271_a n71_b_BI

/-- **Lemma P271 (b)** of v218: for `0 < t ≤ t₀`, `0.4 ≤ σ ≤ 8`, `J ≥ 1`,
`|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j| ≤ C·t^{−k}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J)`.

Scope: `n71_e_P271_b` with Lemma P269 (a) supplied by `n71_b_BI` and Lemma P270 by
`n71_gp_P270`; the power `t^{−k}` with a natural `k` stands for the text's `t^{−C}`.
[formalises: v218 Lemma P271 (b)] -/
theorem n71_z_P271b : n71_f_H271 := n71_e_P271_b n71_b_BI n71_gp_P270

/-- **Lemma P271** of v218, both parts: `n71_z_P271a` and `n71_z_P271b`.
[formalises: v218 Lemma P271] -/
theorem n71_z_P271 : type_of% n71_z_P271a ∧ n71_f_H271 := ⟨n71_z_P271a, n71_z_P271b⟩

/-- **Theorem 231** of v218 given Lemma P250 (c) of v212: with `J = ⌊√n/2⌋`,
`|c(n) − C_J(n) − F₄(n)| ≤ K·n^{−1}e^{(√V/2)√n}` for `n ≥ 1`.

Scope: `n71_f_theorem231` with Lemma P271 discharged (`n71_z_P271b`, `n71_z_P271a`); Lemma P250
(c) of v212 remains the hypothesis `n71_f_H250`.
[formalises: v218 Theorem 231 (given Lemma P250)] -/
theorem n71_z_theorem231 (h250 : n71_f_H250) :
    ∃ K, ∀ n : ℕ, 1 ≤ n → |N55.n55_c n - n71_f_C n - N44.n44_F4 n| ≤
      K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_theorem231 n71_z_P271b n71_z_P271a h250

/-- **Corollary 82 (b)** of v218 given Lemma P250 (c) of v212: under `(L1)`,
`−2p(n) = C_J(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.

Scope: `n71_f_corollary82b` with Lemma P271 discharged; `(L1)` a hypothesis on arbitrary
sequences, Lemma P250 (c) the hypothesis `n71_f_H250`.
[formalises: v218 Corollary 82 (b, given Lemma P250)] -/
theorem n71_z_corollary82b (h250 : n71_f_H250) (V1 p : ℕ → ℝ)
    (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n) :
    ∃ K, ∀ n : ℕ, 1 ≤ n →
      |-2 * p n - (n71_f_C n + N44.n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_corollary82b n71_z_P271b n71_z_P271a h250 V1 p hL1

/-- **Corollary 83** of v219 given Lemma P250 (c) of v212: (a) `(−1)ⁿM(n) = F₄(n)`; (b)
`−2p(n) = C_J(n) + O(n^{−1}e^{w})` under `(L1)` and the theorem of Folsom, Males, Rolen and
Storzer.

Scope: `n71_f_corollary83` with Lemma P271 discharged; `(L1)` and the literature theorem stay
hypotheses on arbitrary sequences, as in the text; Lemma P250 (c) is `n71_f_H250`.
[formalises: v219 Corollary 83 (given Lemma P250)] -/
theorem n71_z_corollary83 (h250 : n71_f_H250) (V1 p : ℕ → ℝ)
    (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - N44.n44_M n| ≤
      K * ((√n)⁻¹ * |N44.n44_M n| + (√n)⁻¹ * Real.exp (N44.n44_wn n / 2))) :
    (∀ n, 1 ≤ n → (-1 : ℝ) ^ n * N44.n44_M n = N44.n44_F4 n) ∧
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - n71_f_C n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_corollary83 n71_z_P271b n71_z_P271a h250 V1 p hL1 hFMRS

end MockTheta.N71
