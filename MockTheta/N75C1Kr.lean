module

public import MockTheta.N75C1Kf
import Mathlib.Tactic

/-!
# The recipe `(R₃)` at the order 3, exactly

The coefficients `c₁, c₂` of the recipe `(R₃)` at `ξ = ω²`, `w₀ = ω^k/a` (`k = 0, 1, 2`) as
elements of the model `n75_c1_KE` of `ℚ(φ^{1/3}, ω)` (one kernel computation each), and the two
identities `Σ_k t_k c_j(k) = (closed form)·Σ_k t_k` for `j = 1, 2` behind Corollary 78 of v216.
-/

@[expose] public section

namespace MockTheta.N75

lemma n75_c1_recK_0_1 : n75_c1_recK 0 1 =
    ⟨⟨(7 / 24), (-4 / 15), (-1 / 3), (1 / 60), (-4 / 15), (4 / 15)⟩,
      ⟨0, (-1 / 15), (1 / 15), 0, (-4 / 15), (4 / 15)⟩⟩ := by
  decide +kernel

lemma n75_c1_recK_0_2 : n75_c1_recK 0 2 =
    ⟨⟨(2287 / 9600), (11 / 30), (-271 / 360), (-187 / 360), (17 / 30), (77 / 180)⟩,
      ⟨(-4 / 45), (197 / 360), (-13 / 40), (-2 / 45), (77 / 180), (-77 / 180)⟩⟩ := by
  decide +kernel

lemma n75_c1_recK_1_1 : n75_c1_recK 1 1 =
    ⟨⟨(7 / 24), (1 / 5), (-1 / 15), (1 / 60), 0, (-4 / 15)⟩,
      ⟨0, (4 / 15), (-2 / 5), 0, (4 / 15), 0⟩⟩ := by
  decide +kernel

lemma n75_c1_recK_1_2 : n75_c1_recK 1 2 =
    ⟨⟨(2287 / 9600), (13 / 72), (13 / 40), (-187 / 360), (-5 / 36), (77 / 180)⟩,
      ⟨(-4 / 45), (-11 / 30), (-77 / 180), (-2 / 45), (-17 / 30), (77 / 90)⟩⟩ := by
  decide +kernel

lemma n75_c1_recK_2_1 : n75_c1_recK 2 1 =
    ⟨⟨(7 / 24), (1 / 15), (2 / 5), (1 / 60), (4 / 15), 0⟩,
      ⟨0, (-1 / 5), (1 / 3), 0, 0, (-4 / 15)⟩⟩ := by
  decide +kernel

lemma n75_c1_recK_2_2 : n75_c1_recK 2 2 =
    ⟨⟨(2287 / 9600), (-197 / 360), (77 / 180), (-187 / 360), (-77 / 180), (-77 / 90)⟩,
      ⟨(-4 / 45), (-13 / 72), (271 / 360), (-2 / 45), (5 / 36), (-77 / 180)⟩⟩ := by
  decide +kernel

lemma n75_c1_K1 : n75_c1_tK 0 * n75_c1_recK 0 1 + n75_c1_tK 1 * n75_c1_recK 1 1 +
    n75_c1_tK 2 * n75_c1_recK 2 1 = n75_c1_cl1K * n75_c1_StK := by
  rw [n75_c1_recK_0_1, n75_c1_recK_1_1, n75_c1_recK_2_1]; decide +kernel

lemma n75_c1_K2 : n75_c1_tK 0 * n75_c1_recK 0 2 + n75_c1_tK 1 * n75_c1_recK 1 2 +
    n75_c1_tK 2 * n75_c1_recK 2 2 = n75_c1_cl2K * n75_c1_StK := by
  rw [n75_c1_recK_0_2, n75_c1_recK_1_2, n75_c1_recK_2_2]; decide +kernel

end MockTheta.N75
