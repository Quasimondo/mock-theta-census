module

public import MockTheta.N74BT171
import Mathlib.Tactic

/-!
# v169 Corollary 36: the class `𝔉_C` at roots of even order

`𝔉_C(d, e) = Σ_{m,n} q^{m(m+d)/2 + mn + n² + en/2}(−q)_m/(−q)_n` is Theorem 171 of v174 with
`a = b = 1`, `s₁ = +1`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- **v169 Corollary 36** (the decomposition and the limit). For odd `d ≥ 1` and even
`e = 2l ≥ 0`: `𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m)`, and at `q = ζe^{−t}`, `ζ` primitive
of even order `N = 2M`, `𝔉_C(d, e)/E → Σ_{m<M} ζ^{m(m+d)/2}(−ζ; ζ)_m·Λ_{e+2m}(ζ)`; at `q = −1`,
`𝔉_C(d, e)/f₀ → Λ_e/Λ₀ = 1, −φ, 1/φ` for `e = 0, 2, 4`.

Scope: `𝔉_C(d, e) = n74_b_f ζ t 1 1 1 1 2 d e (−1) 1`, `d` any odd integer; `Φ`, `E`, `Λ`, `f₀`
as in Theorem 161 (`n74_a_Phi`, `n74_a_E`, `n74_a_Lam`); `λ_{e+2m} = Λ_{e+2m}` here since
`e + 2m ≥ 0`; the decomposition for `0 < t ≤ 1`. Not formalised: the error bound
`O(t^{ν(J)−5/2}e^{π²/(15N²t)})` for the sum cut after `m < J` (only the cut at `m < 6N` with
error `O(t²e^{π²/(15N²t)})` is used, inside the proof of Theorem 171).
[formalises: v169 Corollary 36 (the decomposition and the limit)] -/
theorem n74_b_corollary36 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {d : ℤ} (hd : Odd d) (l : ℕ) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 =
      ∑' m : ℕ, (ζ * cexp (-t)) ^ n74_b_Em 1 d m *
        qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m * n74_a_Phi ζ t (l + m)) ∧
    Tendsto (fun t ↦ n74_b_f ζ t 1 1 1 1 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (∑ m ∈ range M, ζ ^ n74_b_Em 1 d m * qPochhammer (-ζ) ζ m *
        n74_a_Lam M ζ (l + m))) ∧
    (Tendsto (fun t ↦ n74_b_f (-1) t 1 1 1 1 2 d (2 * l) (-1) 1 / n74_a_Phi (-1) t 0)
      (𝓝[>] 0) (𝓝 (n74_a_Lam 1 (-1) l / n74_a_Lam 1 (-1) 0)) ∧
      n74_a_Lam 1 (-1) 0 / n74_a_Lam 1 (-1) 0 = 1 ∧
      n74_a_Lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
      n74_a_Lam 1 (-1) 2 / n74_a_Lam 1 (-1) 0 = (Real.goldenRatio : ℂ)⁻¹) := by
  have had : Even (1 - d) := by
    obtain ⟨k, hk⟩ := hd; exact ⟨-k, by omega⟩
  have hs : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨hdec, hlim, -, -, -, hneg, v0, v1, v2⟩ :=
    n74_b_theorem171 (b := 1) hζ hM hs le_rfl (by norm_num) (by norm_num) had l
  have hlam : ∀ (M' : ℕ) (ζ' : ℂ) (k : ℕ), n74_a_lam M' ζ' (k : ℤ) = n74_a_Lam M' ζ' k := by
    intro M' ζ' k; simp [n74_a_lam]
  refine ⟨fun t ht ht1 ↦ ?_, ?_, ?_⟩
  · rw [hdec t ht ht1]
    refine tsum_congr fun m ↦ ?_
    simp [n74_b_A171]
  · convert hlim using 2
    refine sum_congr rfl fun m _ ↦ ?_
    rw [one_mul, show (l : ℤ) + m = ((l + m : ℕ) : ℤ) by push_cast; ring, hlam]
    simp [n74_b_A171z]
  · simp only [← hlam] at v0 v1 v2 ⊢
    exact ⟨hneg, v0, v1, v2⟩

end MockTheta.N74
