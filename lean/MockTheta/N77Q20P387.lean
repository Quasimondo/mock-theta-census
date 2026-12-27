module

public import MockTheta.N77Q20Pat1
public import MockTheta.N77Q20Pat2
public import MockTheta.N77Q20Pat3
public import MockTheta.N77Q20Pat4
import Mathlib.Tactic

/-!
# v280 Lemma P387 (whole): the certified 12-patch descent atlas

`n77_q20_P387` (tagged): uniform `C_U, t₀` for all 12 patches; on each patch the patch function is
analytic on the open `ε`-sector with `|t| < t₀`, equals the target on the real axis (and is its
unique continuation), the half-blocks cover the sector with overlaps `≥ ½°`, the integrand obeys
`|H| ≤ C_U e^{−κ|s|}` on every half-block, the integral over every pair of half-blocks equals
the patch function, and on `J-half`, `JI-half` the `ψ₀*` integrands obey
`|·| ≤ C_U e^{−κ|s|/2}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- `n77_q20_Patch` together with the analyticity of the patch function on the open sector
`ε₋ < ε < ε₊`, `|t| < t₀` (`|x| < t₀/2π`). -/
def n77_q20_PatchA (Ls Rs : List n77_q20_HB) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ)
    (c : ℝ → ℝ) (tgt : ℝ → ℝ → ℂ) (e1 e2 : ℤ) (κ C t0 : ℝ) : Prop :=
  n77_q20_Patch Ls Rs P S c tgt e1 e2 κ C t0 ∧
    ∀ a ∈ S, DifferentiableOn ℂ (n77_q10_Fp P (c a)) (n77_q10_sec (t0 / (2 * π)) e1 e2)

lemma n77_q20_PatchA_of {Ls Rs : List n77_q20_HB} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ} {e1 e2 : ℤ} {κ C t0 : ℝ} (ht : 0 < t0)
    (h : n77_q20_Patch Ls Rs P S c tgt e1 e2 κ C t0) :
    ∃ t1 : ℝ, 0 < t1 ∧ ∀ C' t0' : ℝ, C ≤ C' → 0 < t0' → t0' ≤ t1 →
      n77_q20_PatchA Ls Rs P S c tgt e1 e2 κ C' t0' := by
  obtain ⟨x1, A, B, tt, hx1, -, -, -, -, hT⟩ := h.1
  have hpi := Real.pi_pos
  refine ⟨min t0 (2 * π * x1), ?_, fun C' t0' hC ht0 ht1 ↦ ⟨n77_q20_Patch_mono h hC
    (ht1.trans (min_le_left _ _)), fun a ha ↦ (hT a ha).1.mono ?_⟩⟩
  · exact lt_min ht (by positivity)
  · rintro x ⟨h1, h2, h3, h4⟩
    refine ⟨h1, lt_of_lt_of_le h2 ?_, h3, h4⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [ht1.trans (min_le_right _ _)]

/-- **v280 Lemma P387** (certified 12-patch descent atlas): there are `C_U, t₀ > 0` such that on
each of the 12 patches `J-half`, `JI-half`, `J-1`–`J-6`, `JI-1`–`JI-4` (with the table's
`a`-ranges, `ε`-sectors `[ε₋, ε₊]` and `κ`), assembled from left and right half-blocks of Lemma
P386 that cover `[ε₋, ε₊]` with overlaps `≥ ½°`: the integral `F(a; t)` is analytic on
`ε₋ < ε < ε₊`, `0 < |t| < t₀`, independent of the choice of half-blocks containing `ε`, equal to
`iPe^{−πia}J(a/b)` (`J` patches), resp. `iPe^{−πia}(J − I)(a/b)` (`J − I` patches) on the real
axis, and `|H_a(s)| ≤ C_U e^{−κ|s|}` (resp. `|H̃_a(s)| ≤ C_U e^{−κ|s|}`) on every half-block,
uniformly in `(a, ε)`; on `J-half` and `JI-half` (`t₀ ≤ κ/2`) the `ψ₀*` integrands obey
`|H⁽⁰⁾_{1/2}(s)|, |H̃⁽⁰⁾_{1/2}(s)| ≤ C_U e^{−κ|s|/2}`.
Scope: `t = −2πix`, `ε = arg x`, `H̃_a = H_{a+1}`, `H⁽⁰⁾_{1/2} = H_{1/2}e^{its}`,
`H̃⁽⁰⁾_{1/2} = H_{3/2}e^{its}`, the half-blocks (`n77_q20_HB`) are Q9's certified blocks, `F(a; ·)`
is `n77_q10_Fp P (c a)` (the integral over a straight block of Theorem 316's list `P`), and
"agreeing with the target" is `n77_q10_T307F` (equality at small real `x > 0` and uniqueness of
the continuation).  `JI-1` is taken on the closed range `[0, 0.15]` with `r_c = 117965/65536` for
`1.8`, and right rays exclude `s = 0` (which lies on the left half).  Nothing else is left out.
[formalises: v280 Lemma P387] -/
theorem n77_q20_P387 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_PatchA n77_q20_LJh n77_q20_RJh n77_q14_PJ n77_q13_Sh
      (fun a ↦ a) n77_m9_tgtJ (-328) 322 (3 / 100) C t0 ∧
    n77_q20_PatchA n77_q20_LJIh n77_q20_RJIh (n77_q13_P (-32) 339) n77_q13_Sh
      (fun a ↦ a + 1) n77_m9_tgtJI (-32) 339 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJ1 n77_q20_RJ1 n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25}
      (fun a ↦ a) n77_m9_tgtJ (-338) 84 (1 / 50) C t0 ∧
    n77_q20_PatchA n77_q20_LJ2 n77_q20_RJ2 n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50}
      (fun a ↦ a) n77_m9_tgtJ (-334) 156 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJ3 n77_q20_RJ3 n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5}
      (fun a ↦ a) n77_m9_tgtJ (-328) 228 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJ4 n77_q20_RJ4 n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25}
      (fun a ↦ a) n77_m9_tgtJ (-312) 276 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJ5 n77_q20_RJ5 n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25}
      (fun a ↦ a) n77_m9_tgtJ (-256) 308 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJ6 n77_q20_RJ6 n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1}
      (fun a ↦ a) n77_m9_tgtJ (-168) 324 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJI1 n77_q20_RJI1 (n77_q13_P (-60) 328) n77_q13_S1
      (fun a ↦ a + 1) n77_m9_tgtJI (-60) 328 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJI2 n77_q20_RJI2 (n77_q13_P (-46) 332) n77_q13_S2
      (fun a ↦ a + 1) n77_m9_tgtJI (-46) 332 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJI3 n77_q20_RJI3 (n77_q13_P (-36) 334) n77_q13_S3
      (fun a ↦ a + 1) n77_m9_tgtJI (-36) 334 (1 / 40) C t0 ∧
    n77_q20_PatchA n77_q20_LJI4 n77_q20_RJI4 (n77_q13_P (-26) 337) n77_q13_S4
      (fun a ↦ a + 1) n77_m9_tgtJI (-26) 337 (1 / 50) C t0 ∧
    n77_q20_P0 n77_q20_LJh n77_q20_RJh n77_q13_Sh (fun a ↦ a) (-328) 322 (3 / 100) C t0 ∧
    n77_q20_P0 n77_q20_LJIh n77_q20_RJIh n77_q13_Sh (fun a ↦ a + 1) (-32) 339 (1 / 40) C t0 := by
  obtain ⟨C0, t0, hC0, ht0, h0⟩ := n77_q20_pJh
  obtain ⟨s0, hs0, g0⟩ := n77_q20_PatchA_of ht0 h0
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := n77_q20_pJIh
  obtain ⟨s1, hs1, g1⟩ := n77_q20_PatchA_of ht1 h1
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := n77_q20_pJ1
  obtain ⟨s2, hs2, g2⟩ := n77_q20_PatchA_of ht2 h2
  obtain ⟨C3, t3, hC3, ht3, h3⟩ := n77_q20_pJ2
  obtain ⟨s3, hs3, g3⟩ := n77_q20_PatchA_of ht3 h3
  obtain ⟨C4, t4, hC4, ht4, h4⟩ := n77_q20_pJ3
  obtain ⟨s4, hs4, g4⟩ := n77_q20_PatchA_of ht4 h4
  obtain ⟨C5, t5, hC5, ht5, h5⟩ := n77_q20_pJ4
  obtain ⟨s5, hs5, g5⟩ := n77_q20_PatchA_of ht5 h5
  obtain ⟨C6, t6, hC6, ht6, h6⟩ := n77_q20_pJ5
  obtain ⟨s6, hs6, g6⟩ := n77_q20_PatchA_of ht6 h6
  obtain ⟨C7, t7, hC7, ht7, h7⟩ := n77_q20_pJ6
  obtain ⟨s7, hs7, g7⟩ := n77_q20_PatchA_of ht7 h7
  obtain ⟨C8, t8, hC8, ht8, h8⟩ := n77_q20_pJI1
  obtain ⟨s8, hs8, g8⟩ := n77_q20_PatchA_of ht8 h8
  obtain ⟨C9, t9, hC9, ht9, h9⟩ := n77_q20_pJI2
  obtain ⟨s9, hs9, g9⟩ := n77_q20_PatchA_of ht9 h9
  obtain ⟨C10, t10, hC10, ht10, h10⟩ := n77_q20_pJI3
  obtain ⟨s10, hs10, g10⟩ := n77_q20_PatchA_of ht10 h10
  obtain ⟨C11, t11, hC11, ht11, h11⟩ := n77_q20_pJI4
  obtain ⟨s11, hs11, g11⟩ := n77_q20_PatchA_of ht11 h11
  set T := min s0 (min s1 (min s2 (min s3 (min s4 (min s5 (min s6 (min s7 (min s8 (min s9 (min s10
      (min s11 (1 / 80)))))))))))) with hT
  have hT0 : 0 < T := by
    simp only [hT, lt_min_iff]
    exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, by norm_num⟩
  have hle : ∀ u ∈ ({s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, 1 / 80} : Set ℝ),
      T ≤ u := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    simp only [hT, min_le_iff]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  set Cs := C0 + C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10 + C11 with hCs'
  have hCs : 0 < Cs := by positivity
  have k0 := g0 Cs T (by linarith) hT0 (hle _ (by simp))
  have k1 := g1 Cs T (by linarith) hT0 (hle _ (by simp))
  have k2 := g2 Cs T (by linarith) hT0 (hle _ (by simp))
  have k3 := g3 Cs T (by linarith) hT0 (hle _ (by simp))
  have k4 := g4 Cs T (by linarith) hT0 (hle _ (by simp))
  have k5 := g5 Cs T (by linarith) hT0 (hle _ (by simp))
  have k6 := g6 Cs T (by linarith) hT0 (hle _ (by simp))
  have k7 := g7 Cs T (by linarith) hT0 (hle _ (by simp))
  have k8 := g8 Cs T (by linarith) hT0 (hle _ (by simp))
  have k9 := g9 Cs T (by linarith) hT0 (hle _ (by simp))
  have k10 := g10 Cs T (by linarith) hT0 (hle _ (by simp))
  have k11 := g11 Cs T (by linarith) hT0 (hle _ (by simp))
  refine ⟨Cs, T, hCs, hT0, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11,
    n77_q20_P0_of k0.1.2.2.2 ((hle (1 / 80) (by simp)).trans (by norm_num)),
    n77_q20_P0_of k1.1.2.2.2 ((hle (1 / 80) (by simp)).trans (by norm_num))⟩

end MockTheta.N77
