module

public import MockTheta.N77M9T308F
public import MockTheta.N77M9P377a
public import MockTheta.N77M9P377d
public import MockTheta.N77M9T307All
import Mathlib.Tactic

/-!
# v276 Lemma P377 (3), Lemma P377, Theorem 307 and Theorem 308 with the analytic part proved

* `n77_m9_AProp`: the analytic part of Lemma P377 (3) on a patch (holomorphy of `F(a; ·)` on the
  open sector, independence of the block, the values on the real axis);
* `n77_m9_lemP377_threeAll` (Lemma P377 (3)), `n77_m9_lemP377` (Lemma P377),
  `n77_m9_thm307_threeF` (Theorem 307 (3)), `n77_m9_thm307_all` (Theorem 307),
  `n77_m9_thm308F` (Theorem 308 (1), (2) and the jump of (3)).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N62

/-- The analytic part of Lemma P377 (3) on the patch `P` (`a ∈ S`, integrand `G a`, `F(a; ·) =
n77_m9_Fp P (c a)`, sector `(e₁, e₂)`, real values `tgt a x`): for some `x₁ > 0`, `F(a; ·)` is
holomorphic on `{0 < |x| < x₁, e₁ < arg x < e₂}`, equals the block integral over every block of
`P` containing `x` (`0 < |x| ≤ x₁`), and equals `tgt a x` at real `0 < x < x₁`. -/
def n77_m9_AProp (G : ℝ → ℂ → ℂ → ℂ) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ)
    (tgt : ℝ → ℝ → ℂ) (e1 e2 : ℤ) : Prop :=
  ∃ x1 : ℝ, 0 < x1 ∧ ∀ a ∈ S,
    DifferentiableOn ℂ (n77_m9_Fp P (c a)) (n77_m9_sec x1 e1 e2) ∧
    (∀ g lo hi : ℤ, (g, lo, hi) ∈ P → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x1 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi →
      n77_m9_Fp P (c a) x = cexp (n62_s_t x / 8) *
        ∫ r : ℝ, G a x ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2)) *
          n62_s_eg x (n77_m9_deg g - arg x / 2)) ∧
    (∀ x : ℝ, 0 < x → x < x1 → n77_m9_Fp P (c a) x = tgt a x)

theorem n77_m9_AProp_of {G : ℝ → ℂ → ℂ → ℂ} {P : List (ℤ × ℤ × ℤ)}
    (hok : ∀ b ∈ P, n77_m9_blkOK b) {S : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ} {e1 e2 : ℤ}
    (hG : ∀ a x s, G a x s = n77_m9_H x (c a) s) (hch : n77_m9_chain P e1 e2 = true)
    {g0 lo0 hi0 : ℤ} (hb0 : (g0, lo0, hi0) ∈ P) (hlo0 : lo0 ≤ -g0) (hhi0 : -g0 ≤ hi0)
    (htgt : ∀ a ∈ S, ∀ x : ℝ, 0 < x → x ≤ 1 / 4 →
      I * n33_P x * cexp (-(π * I * (c a : ℝ))) * n29_FJ (π / 18) x ((c a : ℂ) / z9_b x) =
        tgt a x) :
    n77_m9_AProp G P S c tgt e1 e2 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  set x1 := min x0 (1 / 4)
  have hx1 : 0 < x1 := lt_min hx0 (by norm_num)
  have hx10 : x1 ≤ x0 := min_le_left _ _
  have hx14 : x1 ≤ 1 / 4 := min_le_right _ _
  refine ⟨x1, hx1, fun a ha ↦ ⟨?_, fun g lo hi hb x hx hxs h1 h2 ↦ ?_, fun x hx hxx ↦ ?_⟩⟩
  · exact (n77_m9_Fp_holo hC0 hΦ hok (c a)).mono fun x ⟨hx, hn, ha, hb⟩ ↦ by
      obtain ⟨b, hb, hb'⟩ := n77_m9_chain_open P e1 e2 hch (arg x) ha hb
      exact ⟨b, hb, hx, by linarith, hb'⟩
  · rw [n77_m9_Fp_eq hC0 hΦ hok hb hx (hxs.trans hx10) h1 h2, n77_m9_heg]
    simp only [hG]
  · rw [n77_m9_Fp_real hC0 hΦ hok hb0 hlo0 hhi0 (c a) hx (by linarith) (by linarith)]
    exact htgt a ha x hx (by linarith)

/-- **v276 Lemma P377 (3)**: on each patch (A: `0 < a ≤ 0.11`, `H̃_a`, `κ = 0.035`,
`−36° < ε < 145°`; B: `0.10 ≤ a ≤ 0.16`, `κ = 0.019`, `−112° < ε < 70°`; C: `0.15 ≤ a ≤ 0.88`,
`κ = 0.034`, `−112° < ε < 92°`; D: `0.85 ≤ a ≤ 1`, `κ = 0.120`, `−72° < ε < 138°`; and at
`a = ½` the extended Patch C with C5-5, `−112° < ε < 139°`), `|H_a(s)| ≤ C_U·e^{−κ|s|}`
(`|H̃_a(s)|` on Patch A) on every block, and `F(a; t)` is holomorphic on the open sector for
small `|t|`, independent of the block, and equal to `iPe^{−πia}(J − I)` (Patch A) resp.
`iPe^{−πia}J` at small real `x > 0`.

Scope: `F(a; ·)` on Patch A is the block integral of `H_{a+1} = H̃_a`; `t₀` is given through
`|x| ≤ x₀`, `|t| = 2π|x|`; the bound on Patch C5-5 is stated for its own block, the analytic
part for the blocks of Patch C together with C5-5.
[formalises: v276 Lemma P377 (3)] -/
theorem n77_m9_lemP377_threeAll :
    (n77_m9_UProp (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
      (35 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
      (19 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
      (34 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
      (120 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2}
      (143 / 1000)) ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
      (fun a ↦ a + 1) n77_m9_tgtJI (-36) 145 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
      (fun a ↦ a) n77_m9_tgtJ (-112) 70 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
      (fun a ↦ a) n77_m9_tgtJ (-112) 92 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
      (fun a ↦ a) n77_m9_tgtJ (-72) 138 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) (n77_m9_blocksC ++ n77_m9_blocksE)
      {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a) n77_m9_tgtJ (-112) 139 :=
  ⟨n77_m9_lemP377_three,
    n77_m9_AProp_of (by decide) (fun a x s ↦ n77_m9_Ht_eq x a s) (by decide) (g0 := 47)
      (lo0 := -83) (hi0 := 31) (by decide) (by norm_num) (by norm_num)
      fun a _ x hx _ ↦ n77_m9_tgt_Ht a hx,
    n77_m9_AProp_of (by decide) (fun _ _ _ ↦ rfl) (by decide) (g0 := 41) (lo0 := -84)
      (hi0 := 29) (by decide) (by norm_num) (by norm_num) fun _ _ _ _ _ ↦ rfl,
    n77_m9_AProp_of (by decide) (fun _ _ _ ↦ rfl) (by decide) (g0 := 52) (lo0 := -84)
      (hi0 := 40) (by decide) (by norm_num) (by norm_num) fun _ _ _ _ _ ↦ rfl,
    n77_m9_AProp_of (by decide) (fun _ _ _ ↦ rfl) (by decide) (g0 := 10) (lo0 := -82)
      (hi0 := 6) (by decide) (by norm_num) (by norm_num) fun _ _ _ _ _ ↦ rfl,
    n77_m9_AProp_of (by decide) (fun _ _ _ ↦ rfl) (by decide) (g0 := 52) (lo0 := -84)
      (hi0 := 40) (by decide) (by norm_num) (by norm_num) fun _ _ _ _ _ ↦ rfl⟩

/-- **v276 Lemma P377**, parts (1), (2), (3): see `n77_m9_lemP377_one`, `n77_m9_lemP377_two`
and `n77_m9_lemP377_threeAll`.
[formalises: v276 Lemma P377] -/
theorem n77_m9_lemP377 :
    (∀ α u : ℝ, |α| < π / 2 → 0 ≤ u →
      (α ≤ 0 →
        -(n77_m9_tauA α * u) ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ∧
        (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ≤ |Real.sin α| / 2 * u) ∧
      (0 ≤ α →
        -(Real.sin α / 2 * u) ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ∧
        (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ≤ n77_m9_tauA α * u) ∧
      max (-(n77_m9_MA α * u)) (Real.log 2 - n77_m9_KA α * u) ≤
        (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ∧
      (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ≤ Real.log 2) ∧
    (∀ αm γm εm : ℝ, 0 < αm → αm < π / 2 → 0 < γm → γm < π / 2 → 0 < εm → εm < π →
      ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
        ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm → ∀ r : ℝ,
          ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((cexp (-((arg x - π / 2 : ℝ) : ℂ) * I) *
            n77_m9_Gs x δ r).re / ‖n62_s_t x‖)) ∧
    ((n77_m9_UProp (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
      (35 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
      (19 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
      (34 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
      (120 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2}
      (143 / 1000)) ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
      (fun a ↦ a + 1) n77_m9_tgtJI (-36) 145 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
      (fun a ↦ a) n77_m9_tgtJ (-112) 70 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
      (fun a ↦ a) n77_m9_tgtJ (-112) 92 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
      (fun a ↦ a) n77_m9_tgtJ (-72) 138 ∧
    n77_m9_AProp (fun a x s ↦ n77_m9_H x a s) (n77_m9_blocksC ++ n77_m9_blocksE)
      {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a) n77_m9_tgtJ (-112) 139) :=
  ⟨fun _ _ hα hu ↦ n77_m9_lemP377_one hα hu,
    fun _ _ _ h1 h2 h3 h4 h5 h6 ↦ n77_m9_lemP377_two h1 h2 h3 h4 h5 h6, n77_m9_lemP377_threeAll⟩

/-- **v276 Theorem 307 (3)**: on each patch of Lemma P377 (3) there are `x₁, A, B, t₀ > 0`
(`t₀ ≤ 2πx₁`) such that for every `a` of the patch, `F(a; ·)` is holomorphic on the open sector
`ε₋ < arg x < ε₊`, `0 < |x| < x₁`, equals `iPe^{−πia}(J(a/b) − I(a/b))` (Patch A) resp.
`iPe^{−πia}J(a/b)` (B, C, D, C5-5) at real `0 < x < x₁`, is the only function holomorphic on the
sector with these real values, and
`|F(a; t) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)^K` for `ε₋ ≤ ε ≤ ε₊`, `0 < |t| ≤ t₀`, `K ≥ 0`.

Scope: `F(a; ·) = n77_m9_Fp`, the block integral over any block containing `x`; `J = n29_FJ
(π/18)`, `I = n29_FI (π/18)` as in Theorem 307 (1), (2).
[formalises: v276 Theorem 307 (3)] -/
theorem n77_m9_thm307_threeF :
    n77_m9_T307F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} (fun a ↦ a + 1) n77_m9_tgtJI
      (-36) 145 ∧
    n77_m9_T307F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 70 ∧
    n77_m9_T307F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 92 ∧
    n77_m9_T307F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ (-72) 138 ∧
    n77_m9_T307F (n77_m9_blocksC ++ n77_m9_blocksE) {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a)
      n77_m9_tgtJ (-112) 139 :=
  ⟨n77_m9_thm307F_A, n77_m9_thm307F_B, n77_m9_thm307F_C, n77_m9_thm307F_D, n77_m9_thm307F_E⟩

/-- **v276 Theorem 307**: parts (1) and (2) at real `x = 1/X` (`n77_m9_thm307_one`,
`n77_m9_thm307_two`) and part (3) for `F(a; t)` on the patches (`n77_m9_thm307_threeF`).

Scope: part (2) is stated for `0 ≤ a ≤ a₁` (the text has `0 < a`).
[formalises: v276 Theorem 307] -/
theorem n77_m9_thm307_all :
    (∀ a₁ : ℝ, 0 < a₁ →
      ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, a₁ ≤ a → a ≤ 1 →
        ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K) ∧
    (∀ a₁ : ℝ, a₁ < n45_gamma →
      ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, 0 ≤ a → a ≤ a₁ →
        ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            (n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
              n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K) ∧
    (n77_m9_T307F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} (fun a ↦ a + 1) n77_m9_tgtJI
      (-36) 145 ∧
    n77_m9_T307F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 70 ∧
    n77_m9_T307F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 92 ∧
    n77_m9_T307F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ (-72) 138 ∧
    n77_m9_T307F (n77_m9_blocksC ++ n77_m9_blocksE) {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a)
      n77_m9_tgtJ (-112) 139) :=
  ⟨fun _ h ↦ n77_m9_thm307_one h, fun _ h ↦ n77_m9_thm307_two h, n77_m9_thm307_threeF⟩

/-- **v276 Theorem 308** (parts (1), (2) and the jump identity of (3)):

(1), (2) on each patch, with the directions `θ₀ ∈ [−36°, −35°]` (A), `[−112°, −110°]` (B),
`[−112°, −88°]` (C), `[−72°, −42°]` (D), `[−112°, −41°]` (C5-5 at `a = ½`), there are
`A, σ, R > 0` such that for every `a` of the patch the Borel transform `B` of `Σ c_k(z)tᵏ` is
holomorphic on the strips of width `1/σ` around the rays `θ₀`, `|B(ξ)| ≤ C·e^{|ξ|/R}` on the
strips of width `1/σ′`, `σ′ > σ`, `F(a; t) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)`, and
`iPe^{−πia}(J − I)` (A) resp. `iPe^{−πia}J` `= 𝒮_{θ₀}[B](t)` at real `0 < 2πx < R·cos(θ₀ + 90°)`;
(3) for `a ∈ [0.10, 0.11]` and small real `x > 0`, `𝒮_{−111°} − 𝒮_{−35.5°} = iPe^{−πia}I(a/b)`,
for any holomorphic continuations of `Σ c_k ξᵏ/k!` to strips around the two rays.

Scope: the text's `[−120°, −41°]` at `a = ½` uses v17 Theorem 5 and is not formalised here;
the singularity of `B` in `−111° < arg ξ < −35.5°` (which rests on `I(a/b) ≠ 0`, v19 Theorem 7)
is not formalised.
[formalises: v276 Theorem 308 (1, 2 and the jump of 3)] -/
theorem n77_m9_thm308F :
    n77_m9_T308F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} (fun a ↦ a + 1) n77_m9_tgtJI
      (n77_m9_deg (-36)) (n77_m9_deg (-35)) ∧
    n77_m9_T308F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-112)) (n77_m9_deg (-110)) ∧
    n77_m9_T308F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-112)) (n77_m9_deg (-88)) ∧
    n77_m9_T308F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-72)) (n77_m9_deg (-42)) ∧
    n77_m9_T308F (n77_m9_blocksC ++ n77_m9_blocksE) {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a)
      n77_m9_tgtJ (n77_m9_deg (-112)) (n77_m9_deg (-41)) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, 10 / 100 ≤ a → a ≤ 11 / 100 →
      ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (n77_m9_deg (-71) / 2 + π / 2) →
      2 * π * x < R * Real.cos (n77_m9_deg (-111) + π / 2) →
      ∀ ρ : ℝ, 0 < ρ → ∀ BA BB : ℂ → ℂ,
      DifferentiableOn ℂ BA
        {ξ : ℂ | cexp (-((n77_m9_deg (-71) / 2 : ℝ) * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ BB {ξ : ℂ | cexp (-((n77_m9_deg (-111) : ℝ) * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (BA ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (BB ξ)) →
      borelSum (n77_m9_deg (-111)) BB (n62_s_t x) -
          borelSum (n77_m9_deg (-71) / 2) BA (n62_s_t x) =
        I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x)) :=
  ⟨n77_m9_thm308F_A, n77_m9_thm308F_B, n77_m9_thm308F_C, n77_m9_thm308F_D, n77_m9_thm308F_E,
    n77_m9_thm308F_jump⟩

end MockTheta.N77
