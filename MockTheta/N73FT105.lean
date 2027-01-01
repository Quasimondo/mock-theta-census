module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# v97 Theorem 105 (and v85 Observation M3): the lattice values at the roots of unity

`𝒢_M(z; q) = Σ_{n<M} zⁿ q^{n(n+1)/2} (q; q)_n` (`n73fG`). At a primitive `m`-th root of unity
`ξ` the terms with `n ≥ m` vanish, and `𝒢(z; ξ) = 𝒢_m(z; ξ)` is the finite sum. The truncations
satisfy `𝒢_{M+1}(z) = 1 + zq𝒢_M(zq) − zq²𝒢_M(zq²)` identically (`n73f_G_rec`), so the finite
sums `v_k = 𝒢(−ζᵏ; ζ⁻¹)` satisfy the three-term relation `v_k = 1 − ζ^{k−1}v_{k−1} +
ζ^{k−2}v_{k−2}` of the lattice `u_k = Ĝ(−Qᵏ)` of v85 at `Q = ζ`. With the limits for `k = 0, −1`
(Theorem 104 (c) with Theorem 103) the limits for all `k ∈ ℤ` follow
(`n73f_theorem105`, `n73f_obsM3`).
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace MockTheta.N73

/-- `𝒢_M(z; q) = Σ_{n<M} zⁿ q^{n(n+1)/2} (q; q)_n`. -/
def n73fG (z q : ℂ) (M : ℕ) : ℂ :=
  ∑ n ∈ range M, z ^ n * q ^ (n * (n + 1) / 2) * qPochhammer q q n

lemma n73f_tri (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ two_pos]

/-- `𝒢_{M+1}(z) = 1 + zq𝒢_M(zq) − zq²𝒢_M(zq²)`. -/
lemma n73f_G_rec (z q : ℂ) (M : ℕ) :
    n73fG z q (M + 1) = 1 + z * q * n73fG (z * q) q M - z * q ^ 2 * n73fG (z * q ^ 2) q M := by
  simp only [n73fG]
  rw [sum_range_succ', mul_sum, mul_sum, add_sub_assoc, ← sum_sub_distrib]
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, qPochhammer, range_zero,
    prod_empty]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [prod_range_succ, n73f_tri, pow_add]
  ring

/-- At a primitive `m`-th root of unity `(ξ; ξ)_n = 0` for `n ≥ m`. -/
lemma n73f_qPoch_root {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {n : ℕ}
    (hn : m ≤ n) : qPochhammer ξ ξ n = 0 := by
  refine prod_eq_zero (i := m - 1) (mem_range.2 (by omega : m - 1 < n)) ?_
  rw [← pow_succ', Nat.sub_add_cancel hm, hξ.pow_eq_one, sub_self]

lemma n73f_G_stable {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (z : ℂ) :
    n73fG z ξ (m + 1) = n73fG z ξ m := by
  rw [n73fG, sum_range_succ, n73f_qPoch_root hξ hm le_rfl, mul_zero, add_zero]; rfl

/-- The finite sums `v_k = 𝒢(−ζᵏ; ζ⁻¹)` satisfy `v_k = 1 − ζ^{k−1}v_{k−1} + ζ^{k−2}v_{k−2}`. -/
lemma n73f_v_rec {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (k : ℤ) :
    n73fG (-ζ ^ k) ζ⁻¹ m = 1 - ζ ^ (k - 1) * n73fG (-ζ ^ (k - 1)) ζ⁻¹ m +
      ζ ^ (k - 2) * n73fG (-ζ ^ (k - 2)) ζ⁻¹ m := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  rw [← n73f_G_stable hζ.inv hm, n73f_G_rec]
  have e1 : -ζ ^ k * ζ⁻¹ = -ζ ^ (k - 1) := by rw [zpow_sub_one₀ hζ0]; ring
  have e2 : -ζ ^ k * ζ⁻¹ ^ 2 = -ζ ^ (k - 2) := by
    rw [show k - 2 = k + (-2 : ℤ) by ring, zpow_add₀ hζ0]; simp [zpow_neg]
  rw [e1, e2]; ring

/-- **v97 Theorem 105**, given the limits for `k = 0, −1`. Let `ζ` be a primitive `m`-th root
of unity, `l` any filter with `Q → ζ` along `l` (e.g. non-tangential approach inside the disc),
and `u_k` (`k ∈ ℤ`) functions with `u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` eventually along
`l` (the rule of v85 for `u_k = Ĝ(−Qᵏ)`), `u₀ → 𝒢(−1; ζ⁻¹)` and `u₋₁ → 𝒢(−ζ⁻¹; ζ⁻¹)`. Then
`u_k → 𝒢(−ζᵏ; ζ⁻¹)` for every `k ∈ ℤ`, the finite sum of the member at `q = ζ⁻¹`,
`z = −q^{−k}`.

Scope: the lattice `u_k` is abstract, given by the three-term relation of v85; the two base
limits (from Theorem 104 (c) and Theorem 103: `Ĝ(−1) = −P₁`, `Ĝ(−1/Q) = −Q·P₃`) are hypotheses.
[formalises: v97 Theorem 105 (given Theorem 103 and Theorem 104 (c))] -/
theorem n73f_theorem105 {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    {l : Filter ℂ} (hl : Tendsto id l (𝓝 ζ)) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ Q in l,
      u k Q = 1 - Q ^ (k - 1) * u (k - 1) Q + Q ^ (k - 2) * u (k - 2) Q)
    (h0 : Tendsto (u 0) l (𝓝 (n73fG (-1) ζ⁻¹ m)))
    (h1 : Tendsto (u (-1)) l (𝓝 (n73fG (-ζ⁻¹) ζ⁻¹ m))) (k : ℤ) :
    Tendsto (u k) l (𝓝 (n73fG (-ζ ^ k) ζ⁻¹ m)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set v : ℤ → ℂ := fun k ↦ n73fG (-ζ ^ k) ζ⁻¹ m
  have hpow : ∀ j : ℤ, Tendsto (fun Q : ℂ ↦ Q ^ j) l (𝓝 (ζ ^ j)) := fun j ↦
    ((continuousAt_zpow₀ ζ j (Or.inl hζ0)).tendsto).comp hl
  set P : ℤ → Prop := fun k ↦ Tendsto (u k) l (𝓝 (v k))
  have up : ∀ k, P k → P (k - 1) → P (k + 1) := by
    intro k hk hk1
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub ((hpow k).mul hk)).add
      ((hpow (k - 1)).mul hk1)
    have e := n73f_v_rec hζ hm (k + 1)
    simp only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring] at e
    change Tendsto (u (k + 1)) l (𝓝 (v (k + 1)))
    simp only [v]; rw [e]
    refine h.congr' ?_
    filter_upwards [hrec (k + 1)] with Q hQ
    rw [hQ]; simp only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring]
  have down : ∀ k, P k → P (k - 1) → P (k - 2) := by
    intro k hk hk1
    have h := (hpow (-(k - 2))).mul ((hk.sub (tendsto_const_nhds (x := (1 : ℂ)))).add
      ((hpow (k - 1)).mul hk1))
    have e := n73f_v_rec hζ hm k
    have hz : ζ ^ (k - 2) ≠ 0 := zpow_ne_zero _ hζ0
    have e' : v (k - 2) = ζ ^ (-(k - 2)) * (v k - 1 + ζ ^ (k - 1) * v (k - 1)) := by
      simp only [v]; rw [e, zpow_neg]; field_simp; ring
    change Tendsto (u (k - 2)) l (𝓝 (v (k - 2)))
    rw [e']
    refine h.congr' ?_
    have hne : ∀ᶠ Q in l, Q ^ (k - 2) ≠ 0 :=
      (hpow (k - 2)).eventually (isOpen_ne.mem_nhds hz)
    filter_upwards [hrec k, hne] with Q hQ hQ0
    rw [hQ, zpow_neg]; field_simp; ring
  have base : P 0 ∧ P (-1) := ⟨by simpa [P, v] using h0, by simpa [P, v, zpow_neg_one] using h1⟩
  have all : ∀ k : ℤ, P k ∧ P (k - 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using base
    | succ n ih => exact ⟨up n ih.1 ih.2, by simpa using ih.1⟩
    | pred n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have := down (-(n : ℤ)) ih.1 ih.2
      simpa [show -(n : ℤ) - 2 = -(n : ℤ) - 1 - 1 by ring] using this
  exact (all k).1

/-- **v85 Observation M3**: for every `k` the radial (non-tangential) limits of `Ĝ(−Qᵏ)` at a
root of unity `ζ` are the member at `q = 1/ζ`, `z = −q^{−k}`, a finite sum; this is
`n73f_theorem105`.

Scope: as in `n73f_theorem105` (all `k ∈ ℤ`; the text checks `k = −1, 0, 1, 2` numerically).
[formalises: v85 Observation M3 (given Theorem 103 and Theorem 104 (c))] -/
theorem n73f_obsM3 {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    {l : Filter ℂ} (hl : Tendsto id l (𝓝 ζ)) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ Q in l,
      u k Q = 1 - Q ^ (k - 1) * u (k - 1) Q + Q ^ (k - 2) * u (k - 2) Q)
    (h0 : Tendsto (u 0) l (𝓝 (n73fG (-1) ζ⁻¹ m)))
    (h1 : Tendsto (u (-1)) l (𝓝 (n73fG (-ζ⁻¹) ζ⁻¹ m))) :
    ∀ k : ℤ, Tendsto (u k) l (𝓝 (n73fG (-ζ ^ k) ζ⁻¹ m)) :=
  n73f_theorem105 hζ hm hl u hrec h0 h1

end MockTheta.N73
