module

public import MockTheta.N75UM51a
public import MockTheta.N75UM51b
public import MockTheta.N75UM51c
public import MockTheta.N75OT173b
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) for all even `N ≤ 120`

The 60 certificates of `N75UM51a`–`N75UM51c` combined; with Theorem 173 (iv)
(`n75_o_theorem173`) the zeros of `Ξ` for `N ≤ 120`, and the census list: among the members
`𝔉(d, e)` with `d, e ∈ {0, 2, 4}` the only zero is `𝔉(2, 2)` = d1243 at `N = 2`; for the sign
twist `𝔉⁻(0, 2)` = d1187 and `𝔉⁻(4, 2)` = d1315 at `N = 2`, `𝔉⁻(2, 2)` = d1254 and
`𝔉⁻(2, 4)` = d1279 at `N = 4`, `𝔉⁻(4, 2)` = d1315 at `N = 6`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N75

open MockTheta.RK MockTheta.N74

/-- `T_s(k; p) = 0` exactly in the cases of Theorem 173 (iv), at every primitive root of unity `p`
of even order `N = 2M ≤ 120`, `0 ≤ s < N`. -/
theorem n75_u_M51_all {M : ℕ} (hM : 0 < M) (hM60 : M ≤ 60) {p : ℂ}
    (hp : IsPrimitiveRoot p (2 * M)) {s : ℕ} (hs : s < 2 * M) (k : ℤ) :
    rk_Ts p s k = 0 ↔ n75_u_famP (2 * M) s k := by
  interval_cases M
  · exact n75_u_M51_N2 p hp s hs k
  · exact n75_u_M51_N4 p hp s hs k
  · exact n75_u_M51_N6 p hp s hs k
  · exact n75_u_M51_N8 p hp s hs k
  · exact n75_u_M51_N10 p hp s hs k
  · exact n75_u_M51_N12 p hp s hs k
  · exact n75_u_M51_N14 p hp s hs k
  · exact n75_u_M51_N16 p hp s hs k
  · exact n75_u_M51_N18 p hp s hs k
  · exact n75_u_M51_N20 p hp s hs k
  · exact n75_u_M51_N22 p hp s hs k
  · exact n75_u_M51_N24 p hp s hs k
  · exact n75_u_M51_N26 p hp s hs k
  · exact n75_u_M51_N28 p hp s hs k
  · exact n75_u_M51_N30 p hp s hs k
  · exact n75_u_M51_N32 p hp s hs k
  · exact n75_u_M51_N34 p hp s hs k
  · exact n75_u_M51_N36 p hp s hs k
  · exact n75_u_M51_N38 p hp s hs k
  · exact n75_u_M51_N40 p hp s hs k
  · exact n75_u_M51_N42 p hp s hs k
  · exact n75_u_M51_N44 p hp s hs k
  · exact n75_u_M51_N46 p hp s hs k
  · exact n75_u_M51_N48 p hp s hs k
  · exact n75_u_M51_N50 p hp s hs k
  · exact n75_u_M51_N52 p hp s hs k
  · exact n75_u_M51_N54 p hp s hs k
  · exact n75_u_M51_N56 p hp s hs k
  · exact n75_u_M51_N58 p hp s hs k
  · exact n75_u_M51_N60 p hp s hs k
  · exact n75_u_M51_N62 p hp s hs k
  · exact n75_u_M51_N64 p hp s hs k
  · exact n75_u_M51_N66 p hp s hs k
  · exact n75_u_M51_N68 p hp s hs k
  · exact n75_u_M51_N70 p hp s hs k
  · exact n75_u_M51_N72 p hp s hs k
  · exact n75_u_M51_N74 p hp s hs k
  · exact n75_u_M51_N76 p hp s hs k
  · exact n75_u_M51_N78 p hp s hs k
  · exact n75_u_M51_N80 p hp s hs k
  · exact n75_u_M51_N82 p hp s hs k
  · exact n75_u_M51_N84 p hp s hs k
  · exact n75_u_M51_N86 p hp s hs k
  · exact n75_u_M51_N88 p hp s hs k
  · exact n75_u_M51_N90 p hp s hs k
  · exact n75_u_M51_N92 p hp s hs k
  · exact n75_u_M51_N94 p hp s hs k
  · exact n75_u_M51_N96 p hp s hs k
  · exact n75_u_M51_N98 p hp s hs k
  · exact n75_u_M51_N100 p hp s hs k
  · exact n75_u_M51_N102 p hp s hs k
  · exact n75_u_M51_N104 p hp s hs k
  · exact n75_u_M51_N106 p hp s hs k
  · exact n75_u_M51_N108 p hp s hs k
  · exact n75_u_M51_N110 p hp s hs k
  · exact n75_u_M51_N112 p hp s hs k
  · exact n75_u_M51_N114 p hp s hs k
  · exact n75_u_M51_N116 p hp s hs k
  · exact n75_u_M51_N118 p hp s hs k
  · exact n75_u_M51_N120 p hp s hs k

/-- The index `s ∈ {0, …, N − 1}` with `s ≡ −(i + j) mod N`. -/
def n75_u_sIdx (N : ℕ) (i j : ℤ) : ℕ := ((-(i + j)) % (N : ℤ)).toNat

lemma n75_u_sIdx_spec {N : ℕ} (hN : 0 < N) (i j : ℤ) :
    n75_u_sIdx N i j < N ∧ (N : ℤ) ∣ (n75_u_sIdx N i j : ℤ) + i + j := by
  have h0 : (0 : ℤ) ≤ (-(i + j)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (-(i + j)) % (N : ℤ) < N := Int.emod_lt_of_pos _ (by omega)
  have e : (n75_u_sIdx N i j : ℤ) = (-(i + j)) % (N : ℤ) := Int.toNat_of_nonneg h0
  refine ⟨by omega, ?_⟩
  rw [e, Int.emod_def]
  exact ⟨-((-(i + j)) / (N : ℤ)), by ring⟩

/-- The zeros of `Ξ_{2i,2j}(ζ)` for `N = 2M ≤ 120`: exactly the cases of Theorem 173 (iv). -/
theorem n75_u_Xi_zero_iff {M : ℕ} (hM : 0 < M) (hM60 : M ≤ 60) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * M)) (i j : ℤ) :
    n75_o_Xi M ζ i j = 0 ↔ n75_u_famP (2 * M) (n75_u_sIdx (2 * M) i j) (-i) := by
  obtain ⟨hs, hd⟩ := n75_u_sIdx_spec (N := 2 * M) (by omega) i j
  rw [(n75_o_theorem173 hζ hM).2.2.2.1.1 i j _ hd]
  exact n75_u_M51_all hM hM60 hζ.inv hs (-i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma n75_u_census_dec : ∀ M : ℕ, M < 61 → 0 < M → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    (n75_u_famP (2 * M) (n75_u_sIdx (2 * M) i j) (-(i : ℤ)) ↔ (M = 1 ∧ i = 1 ∧ j = 1)) ∧
    (n75_u_famP (2 * M) (n75_u_sIdx (2 * M) ((i : ℤ) + M) j) (-((i : ℤ) + M)) ↔
      (M = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1))) ∨ (M = 2 ∧ ((i = 1 ∧ j = 1) ∨
        (i = 1 ∧ j = 2))) ∨ (M = 3 ∧ i = 2 ∧ j = 1)) := by
  unfold n75_u_famP n75_u_sIdx
  decide +kernel

/-- **v175 Observation M51** (a): for every even `N = 2M ≤ 120` and every primitive root of unity
`p` of order `N` (in particular `p = ζ̄`), `0 ≤ s < N`, `k ∈ ℤ`: `T_s(k; p) = 0` exactly in the
cases of Theorem 173 (iv) (`s = 0` with `k` odd; if `4 ∣ N`, `s = N − 1` with `k ≡ N/2` or
`N/2 − 1 mod N`). Hence for `N ≤ 120` these are all zeros of `Ξ_{2i,2j}(ζ)`, and for
`i, j ∈ {0, 1, 2}` (members `𝔉(2i, 2j)`): `Ξ_{2i,2j}(ζ) = 0` only for d1243 = `𝔉(2, 2)` at
`N = 2`; for the sign twist (`Ξ⁻_{2i,2j} = Ξ_{2i+N,2j}`): only `(2i, 2j) = (0, 2)` (d1187),
`(4, 2)` (d1315) at `N = 2`, `(2, 2)` (d1254), `(2, 4)` (d1279) at `N = 4`, `(4, 2)` (d1315) at
`N = 6`.

Scope: `T_s = rk_Ts` (Lemma P169) at roots of unity in `ℂ`, which is the statement in `ℤ[ζ_N]`;
`Ξ_{2i,2j} = n75_o_Xi`, `Ξ⁻` is `n74_b_Xif M ζ (−1) 1 2 (−1) 2` (Theorem 173 (v)); the census
names are given by their indices `(d, e)` (table of §5 of the addendum). The nonvanishing is
proved by a nonzero value modulo a prime `P ≡ 1 mod N` (kernel computation, `N75UM51a`–`c`).
[formalises: v175 Observation M51 (a)] -/
theorem n75_u_obsM51a :
    (∀ M : ℕ, 0 < M → M ≤ 60 → ∀ p : ℂ, IsPrimitiveRoot p (2 * M) → ∀ s : ℕ, s < 2 * M →
      ∀ k : ℤ, rk_Ts p s k = 0 ↔ n75_u_famP (2 * M) s k) ∧
    (∀ M : ℕ, 0 < M → M ≤ 60 → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ∀ i j : ℤ,
      n75_o_Xi M ζ i j = 0 ↔ n75_u_famP (2 * M) (n75_u_sIdx (2 * M) i j) (-i)) ∧
    (∀ M : ℕ, 0 < M → M ≤ 60 → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ∀ i j : ℕ, i < 3 → j < 3 →
      (n75_o_Xi M ζ i j = 0 ↔ (M = 1 ∧ i = 1 ∧ j = 1)) ∧
      (n74_b_Xif M ζ (-1) 1 2 (-1) 2 i j = 0 ↔
        (M = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1))) ∨
          (M = 2 ∧ ((i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2))) ∨ (M = 3 ∧ i = 2 ∧ j = 1))) := by
  refine ⟨fun M hM hM60 p hp s hs k ↦ n75_u_M51_all hM hM60 hp hs k,
    fun M hM hM60 ζ hζ i j ↦ n75_u_Xi_zero_iff hM hM60 hζ i j,
    fun M hM hM60 ζ hζ i j hi hj ↦ ?_⟩
  have hd := n75_u_census_dec M (by omega) hM i hi j hj
  refine ⟨(n75_u_Xi_zero_iff hM hM60 hζ i j).trans hd.1, ?_⟩
  rw [((n75_o_theorem173 hζ hM).2.2.2.2 i j).1]
  exact (n75_u_Xi_zero_iff hM hM60 hζ _ _).trans hd.2

end MockTheta.N75
