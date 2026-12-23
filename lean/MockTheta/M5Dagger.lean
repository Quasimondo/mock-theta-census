module

public import MockTheta.M5Theorem119
import Mathlib.Tactic

/-!
# v108 §2: the relation (†) from `N₂ = mN₁ + ĉ` and Theorem 119

The derivation of v108 §2, as a statement about arbitrary vector functions: with the period
functions of v99, `Ψ_k(x) = F_k(x) − x⁻¹W_kF_k(−1/x)`, `F_k(x) = −N_k(−x)` (`m5_Psi`), the
relation

  (†)  `ĉ(z) + z⁻¹W₂ĉ(−1/z) = m(z)Ψ₁(−z) − Ψ₂(−z)`   (`Im z > 0`)

follows from `N₂(w) = m(w)N₁(w) + ĉ(w)` on the upper half plane and Theorem 119
(`m5_dagger_of_decomp`). This is the reduction used for v150 Corollary 26 (d); the analytic
identity `N₂ = mN₁ + ĉ` for the cone sums of v99 and the remainders of the rule is not proved
here.
-/

@[expose] public section

open Complex Matrix

noncomputable section

namespace MockTheta.M5

/-- The period function of v99: `Ψ(x) = F(x) − x⁻¹W F(−1/x)`, `F(x) = −N(−x)`. -/
def m5_Psi {n : Type*} [Fintype n] (W : Matrix n n ℂ) (N : ℂ → n → ℂ) (x : ℂ) : n → ℂ :=
  -N (-x) - x⁻¹ • W *ᵥ (-N (-(-1 / x)))

lemma m5_Psi_neg {n : Type*} [Fintype n] (W : Matrix n n ℂ) (N : ℂ → n → ℂ) (z : ℂ) :
    m5_Psi W N (-z) = -N z - z⁻¹ • W *ᵥ N (-1 / z) := by
  rw [m5_Psi, neg_neg, show -(-1 / -z) = -1 / z by ring, mulVec_neg, inv_neg, neg_smul,
    smul_neg]
  abel

/-- **(†) of v108 from the decomposition** `N₂ = mN₁ + ĉ` (v108 §2, derivation): if
`N₂(w) = m(w)N₁(w) + ĉ(w)` for all `w` in the upper half plane, then
`ĉ(z) + z⁻¹W₂ĉ(−1/z) = m(z)Ψ₁(−z) − Ψ₂(−z)` for `Im z > 0`, with `Ψ_k` built from `N_k` and
`W_k` as in v99. Uses Theorem 119 (`theorem119`). -/
theorem m5_dagger_of_decomp (N₁ : ℂ → Fin 2 → ℂ) (N₂ c : ℂ → Fin 6 → ℂ)
    (h : ∀ w : ℂ, 0 < w.im → N₂ w = m5_mat w *ᵥ N₁ w + c w) {z : ℂ} (hz : 0 < z.im) :
    c z + z⁻¹ • m5_W2 *ᵥ c (-1 / z) =
      m5_mat z *ᵥ m5_Psi m5_W1 N₁ (-z) - m5_Psi m5_W2 N₂ (-z) := by
  have hz' : 0 < (-1 / z).im := by
    have : (-1 / z) = -z⁻¹ := by ring
    rw [this, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.2 fun h0 ↦ by rw [h0, zero_im] at hz; exact lt_irrefl _ hz)
  have h119 := theorem119 hz
  rw [m5_Psi_neg, m5_Psi_neg, h z hz, h (-1 / z) hz', mulVec_sub, mulVec_neg, mulVec_smul,
    mulVec_mulVec, h119, ← mulVec_mulVec, mulVec_add, smul_add]
  abel

end MockTheta.M5
