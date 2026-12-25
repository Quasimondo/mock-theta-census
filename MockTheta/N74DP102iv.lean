module

public import MockTheta.V118P99C
import Mathlib.Tactic

/-!
# v121 Lemma P102 (iv): the determinant of the system for `A_c`, `B_c` is `1`

Notation of v118, v120, v121 (`MockTheta.V118C`): `Im x > 0`, `A_c = W(i·Q^c)`,
`B_c = W(−i·Q^c)` (`cA`, `cB`), `Ẽ`, `Õ` the even and odd parts of `ω(·; Q̃)` (`cE`, `cO` with
`Q̃^{1/4} = crt x`), `Ỹ_c = cYt x c`, `M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)` (`cM`), and (v120)
`N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c)` (`n74_d_N`).

* `n74_d_EO_det`: `E(Y)·E(q^{1/2}Y) − O(Y)·O(q^{1/2}Y) = 1` for every nome `0 < |q| < 1` and
  every `Y`: Lemma P99 (i) (`cω_wronskian`) in the variable `Z = Y·q^{−1/4}`;
* `n74_d_lemmaP102_iv` (tagged): this, and the solved system
  `A_c = Ẽ(Q̃^{1/2}Ỹ_c)·M_c − Õ(Ỹ_c)·N_c`, `B_c = Ẽ(Ỹ_c)·N_c − Õ(Q̃^{1/2}Ỹ_c)·M_c`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C

/-- `N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c)` (v120). -/
def n74_d_N (x : ℂ) (c : ℝ) : ℂ :=
  cB x c * cE (crt x) (crt x ^ 2 * cYt x c) + cA x c * cO (crt x) (crt x ^ 2 * cYt x c)

/-- `E(Y)·E(r²Y) − O(Y)·O(r²Y) = 1` for the even and odd parts of `ω(·; r⁴)`, `0 < |r| < 1`. -/
theorem n74_d_EO_det {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (Y : ℂ) :
    cE r Y * cE r (r ^ 2 * Y) - cO r Y * cO r (r ^ 2 * Y) = 1 := by
  have hp : ‖r ^ 2‖ < 1 := norm_sq_lt_one hr
  have h := cω_wronskian hp (Y / r)
  have e1 : cωq r Y = cω (r ^ 2) (Y / r) := cωq_eq hr0 Y
  have e2 : cωq r (-Y) = cω (r ^ 2) (-(Y / r)) := by rw [cωq_eq hr0]; ring_nf
  have e3 : cωq r (r ^ 2 * Y) = cω (r ^ 2) (r ^ 2 * (Y / r)) := by
    rw [cωq_eq hr0]; congr 1; field_simp
  have e4 : cωq r (-(r ^ 2 * Y)) = cω (r ^ 2) (-(r ^ 2 * (Y / r))) := by
    rw [cωq_eq hr0]; congr 1; field_simp
  simp only [cE, cO]
  rw [e1, e2, e3, e4]
  linear_combination h / 2

/-- **v121 Lemma P102 (iv)**: `Ẽ(Y)·Ẽ(Q̃^{1/2}Y) − Õ(Y)·Õ(Q̃^{1/2}Y) = 1` for every `Y`; hence
`A_c = Ẽ(Q̃^{1/2}Ỹ_c)·M_c − Õ(Ỹ_c)·N_c` and `B_c = Ẽ(Ỹ_c)·N_c − Õ(Q̃^{1/2}Ỹ_c)·M_c` exactly.

Scope: over `ℂ`, `Im x > 0`, `c` real; the identity for `Ẽ`, `Õ` is proved for every nome
`q = r⁴` with `0 < |r| < 1` (`n74_d_EO_det`), at `r = Q̃^{1/4} = e^{−πi/(2x)}` here.
[formalises: v121 Lemma P102 (iv)] -/
theorem n74_d_lemmaP102_iv {x : ℂ} (hx : 0 < x.im) (c : ℝ) :
    (∀ Y : ℂ, cE (crt x) Y * cE (crt x) (crt x ^ 2 * Y) -
      cO (crt x) Y * cO (crt x) (crt x ^ 2 * Y) = 1) ∧
    cA x c = cE (crt x) (crt x ^ 2 * cYt x c) * cM x c - cO (crt x) (cYt x c) * n74_d_N x c ∧
    cB x c = cE (crt x) (cYt x c) * n74_d_N x c -
      cO (crt x) (crt x ^ 2 * cYt x c) * cM x c := by
  have hd := n74_d_EO_det (crt_ne_zero x) (norm_crt_lt_one hx)
  refine ⟨hd, ?_, ?_⟩
  · have h := hd (cYt x c)
    simp only [cM, n74_d_N]
    linear_combination (-(cA x c)) * h
  · have h := hd (cYt x c)
    simp only [cM, n74_d_N]
    linear_combination (-(cB x c)) * h

end MockTheta.N74
