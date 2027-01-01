module

public import MockTheta.N77S9P390B
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Cell bounds and quadtree checks for `Λ` uniformly on a ball of directions (v281 Lemma P390)

For `z ∈ ℂ` with `Re z = s > 0` let

  `Λ_z(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b)`   (`n77_s9_Lz`),

with `g₁`, `g₂` of `MockTheta.N74KG`; at `z = t̂ = sin ε − i·cos ε` this is `Λ(a, b; ε)` of v121.
The cell bounds of `MockTheta.N77K9KCell` (v122 Lemma P103 (b), (c)) are proved here for every
`z` with `σ ≤ Re z ≤ s_h`, the Lipschitz constant `D(Re z, u)` replaced by `D(σ, u)`
(`D(s, u) = −log(1 − e^{−su})` decreases in `s`). `n77_s9_chkL` runs them over a quadtree of
cells from tables (`n77_s9_V1`, `n77_s9_V2`, `n77_s9_VD`, `n77_s9_VI`), and `n77_s9_chkL_spec`
turns a successful run into `Λ_z ≤ M` on the root square, for every such `z`.
`n77_s9_Lz_tail` is the bound `Λ_z ≤ −(s/2)(a² − ab + b²/2) + π²/(3s)` used off the square.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball QSeries.Ball.CBall
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

/-- `Λ_z(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b)`, `s = Re z`. -/
def n77_s9_Lz (z : ℂ) (a b : ℝ) : ℝ :=
  -(z.re / 2) * (a ^ 2 - a * b + b ^ 2 / 2) + n74_k_g2 z a + n74_k_g1 z b

/-- `D(s, u)` decreases in `s`. -/
lemma n77_s9_D_anti_s {sl s u : ℝ} (hsl : 0 < sl) (h : sl ≤ s) (hu : 0 < u) :
    n74_k_D s u ≤ n74_k_D sl u := by
  unfold n74_k_D
  have h1 : Real.exp (-(s * u)) ≤ Real.exp (-(sl * u)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(sl * u)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have := Real.log_le_log (by linarith) (by linarith : 1 - Real.exp (-(sl * u)) ≤
    1 - Real.exp (-(s * u)))
  linarith

lemma n77_s9_D_nonneg {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) : 0 ≤ n74_k_D s u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]; simp [n74_k_D]
  · exact n74_k_D_nonneg hs h

/-- `∫₀^h D(s, ·) ≤ ∫₀^h D(σ, ·)` for `0 < σ ≤ s`. -/
lemma n77_s9_intD_anti {sl s h : ℝ} (hsl : 0 < sl) (hs : sl ≤ s) (hh : 0 ≤ h) :
    ∫ u in (0 : ℝ)..h, n74_k_D s u ≤ ∫ u in (0 : ℝ)..h, n74_k_D sl u :=
  intervalIntegral.integral_mono_on_of_le_Ioo hh (n74_k_D_intble (hsl.trans_le hs) hh)
    (n74_k_D_intble hsl hh) fun _ hu ↦ n77_s9_D_anti_s hsl hs hu.1

/-- `∫₀^b D(s, ·) ≤ ∫₀^h D(s, ·)` for `0 ≤ b ≤ h`. -/
lemma n77_s9_intD_mono {s b h : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hbh : b ≤ h) :
    ∫ u in (0 : ℝ)..b, n74_k_D s u ≤ ∫ u in (0 : ℝ)..h, n74_k_D s u := by
  have j1 := n74_k_D_intble hs (hb.trans hbh)
  have j2 := n74_k_D_intble hs hb
  have e2 := intervalIntegral.integral_interval_sub_left j1 j2
  have : 0 ≤ ∫ u in b..h, n74_k_D s u :=
    intervalIntegral.integral_nonneg hbh fun u hu ↦ n77_s9_D_nonneg hs (hb.trans hu.1)
  linarith

/-- `−(s/2)·X ≤ nhs(X)` for `sl ≤ s ≤ sh`. -/
def n77_s9_nhsR (sl sh X : ℝ) : ℝ := if 0 ≤ X then -(sl / 2) * X else -(sh / 2) * X

lemma n77_s9_nhsR_le {sl sh s X : ℝ} (h1 : sl ≤ s) (h2 : s ≤ sh) :
    -(s / 2) * X ≤ n77_s9_nhsR sl sh X := by
  unfold n77_s9_nhsR; split_ifs with h <;> nlinarith

/-- `g(a) ≤ G + (a − a₀)·d` from `g(a₀) ≤ G` and `D(σ, a₀) ≤ d`, `0 < a₀ ≤ a`. -/
lemma n77_s9_g_step {η z : ℂ} (hη : ‖η‖ = 1) {sl : ℝ} (hsl : 0 < sl) (hz : sl ≤ z.re)
    {a₀ a G d : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hG : n74_k_gη η z a₀ ≤ G)
    (hd : n74_k_D sl a₀ ≤ d) : n74_k_gη η z a ≤ G + (a - a₀) * d := by
  have L := n74_k_g_lip hη (hsl.trans_le hz) ha₀ ha
  have h1 := n77_s9_D_anti_s hsl hz ha₀
  have := (abs_le.1 L).2
  have := mul_le_mul_of_nonneg_left (h1.trans hd) (by linarith : 0 ≤ a - a₀)
  linarith

/-- **The cell bound for `Λ_z`, `b₀ > 0`.** -/
theorem n77_s9_leafL_real {z : ℂ} {sl sh a₀ b₀ h G2 G1 dA dB M : ℝ} (hsl0 : 0 < sl)
    (hsl : sl ≤ z.re) (hsh : z.re ≤ sh) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hG2 : n74_k_g2 z a₀ ≤ G2) (hG1 : n74_k_g1 z b₀ ≤ G1)
    (hdA : n74_k_D sl a₀ ≤ dA) (hdB : n74_k_D sl b₀ ≤ dB)
    (hM : -(sl / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) + G2 + G1 +
      h * max 0 (n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) +
      h * max 0 (n77_s9_nhsR sl sh (b₀ - a₀) + dB) ≤ M)
    {a b : ℝ} (ha1 : a₀ ≤ a) (ha2 : a ≤ a₀ + h) (hb1 : b₀ ≤ b) (hb2 : b ≤ b₀ + h) :
    n77_s9_Lz z a b ≤ M := by
  have g2b := n77_s9_g_step (η := -1) (by simp) hsl0 hsl ha₀ ha1
    (by rw [← n74_k_g2_eq_gη]) hdA
  have g1b := n77_s9_g_step (η := 1) (by simp) hsl0 hsl hb₀ hb1
    (by rw [← n74_k_g1_eq_gη]) hdB
  rw [← n74_k_g2_eq_gη] at g2b
  rw [← n74_k_g1_eq_gη] at g1b
  have hs : 0 < z.re := hsl0.trans_le hsl
  have hq0 : 0 ≤ a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2 := by nlinarith [sq_nonneg (a₀ - b₀ / 2)]
  have e1 := n77_s9_nhsR_le (X := 2 * a₀ - (b₀ + h)) hsl hsh
  have e2 := n77_s9_nhsR_le (X := b₀ - a₀) hsl hsh
  have hq : -(z.re / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤
      -(z.re / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) +
      (a - a₀) * (-(z.re / 2) * (2 * a₀ - (b₀ + h))) +
      (b - b₀) * (-(z.re / 2) * (b₀ - a₀)) := by
    have k1 : (a - a₀) * (2 * a₀ - (b₀ + h)) ≤ (a - a₀) * (a + a₀ - b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : (b - b₀) * (b₀ - a₀) ≤ (b - b₀) * ((b + b₀) / 2 - a₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : a ^ 2 - a * b + b ^ 2 / 2 = (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) +
        (a - a₀) * (a + a₀ - b) + (b - b₀) * ((b + b₀) / 2 - a₀) := by ring
    rw [this]
    have hs2 : 0 ≤ z.re / 2 := by positivity
    have k1' := mul_le_mul_of_nonneg_left k1 hs2
    have k2' := mul_le_mul_of_nonneg_left k2 hs2
    linarith
  have hq0' : -(z.re / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) ≤
      -(sl / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_right hsl hq0; linarith
  have m1 : (a - a₀) * (n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) ≤
      h * max 0 (n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) := by
    have := le_max_right 0 (n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA)
    have := le_max_left 0 (n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA)
    nlinarith
  have m2 : (b - b₀) * (n77_s9_nhsR sl sh (b₀ - a₀) + dB) ≤
      h * max 0 (n77_s9_nhsR sl sh (b₀ - a₀) + dB) := by
    have := le_max_right 0 (n77_s9_nhsR sl sh (b₀ - a₀) + dB)
    have := le_max_left 0 (n77_s9_nhsR sl sh (b₀ - a₀) + dB)
    nlinarith
  have f1 : (a - a₀) * (-(z.re / 2) * (2 * a₀ - (b₀ + h))) ≤
      (a - a₀) * n77_s9_nhsR sl sh (2 * a₀ - (b₀ + h)) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f2 : (b - b₀) * (-(z.re / 2) * (b₀ - a₀)) ≤ (b - b₀) * n77_s9_nhsR sl sh (b₀ - a₀) :=
    mul_le_mul_of_nonneg_left e2 (by linarith)
  unfold n77_s9_Lz
  linarith

/-- **The cell bound for `Λ_z`, `b₀ = 0`.** -/
theorem n77_s9_leafL0_real {z : ℂ} {sl sh a₀ h G2 dA IH M : ℝ} (hsl0 : 0 < sl)
    (hsl : sl ≤ z.re) (hsh : z.re ≤ sh) (ha₀ : 0 < a₀) (hh : 0 ≤ h)
    (hG2 : n74_k_g2 z a₀ ≤ G2) (hdA : n74_k_D sl a₀ ≤ dA)
    (hI : ∫ u in (0 : ℝ)..h, n74_k_D sl u ≤ IH)
    (hM : -(sl / 2) * a₀ ^ 2 + G2 + h * max 0 (n77_s9_nhsR sl sh (2 * a₀ - h) + dA) +
      sh / 2 * a₀ * h + IH ≤ M)
    {a b : ℝ} (ha1 : a₀ ≤ a) (ha2 : a ≤ a₀ + h) (hb1 : 0 ≤ b) (hb2 : b ≤ h) :
    n77_s9_Lz z a b ≤ M := by
  have hs : 0 < z.re := hsl0.trans_le hsl
  have g2b := n77_s9_g_step (η := -1) (by simp) hsl0 hsl ha₀ ha1
    (by rw [← n74_k_g2_eq_gη]) hdA
  rw [← n74_k_g2_eq_gη] at g2b
  have g1b : n74_k_g1 z b ≤ IH := by
    have h1 := n74_k_g_le_intD (η := 1) (by simp) hs hb1
    rw [← n74_k_g1_eq_gη] at h1
    have h2 := n77_s9_intD_mono hs hb1 hb2
    have h3 := n77_s9_intD_anti hsl0 hsl hh
    linarith
  have e1 := n77_s9_nhsR_le (X := 2 * a₀ - h) hsl hsh
  have hq : -(z.re / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤
      -(z.re / 2) * a₀ ^ 2 + (a - a₀) * (-(z.re / 2) * (2 * a₀ - h)) +
      z.re / 2 * a₀ * h := by
    have k1 : (a - a₀) * (2 * a₀ - h) ≤ (a - a₀) * (a + a₀ - b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : a ^ 2 - a * b + b ^ 2 / 2 = a₀ ^ 2 + (a - a₀) * (a + a₀ - b) - a₀ * b + b ^ 2 / 2 := by
      ring
    rw [this]
    have hs2 : 0 ≤ z.re / 2 := by positivity
    have k1' := mul_le_mul_of_nonneg_left k1 hs2
    have k3 : z.re / 2 * (a₀ * b) ≤ z.re / 2 * (a₀ * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 ha₀.le) hs2
    have k4 : 0 ≤ z.re / 2 * (b ^ 2 / 2) := by positivity
    linarith
  have hq0' : -(z.re / 2) * a₀ ^ 2 ≤ -(sl / 2) * a₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsl (sq_nonneg a₀); linarith
  have m1 : (a - a₀) * (n77_s9_nhsR sl sh (2 * a₀ - h) + dA) ≤
      h * max 0 (n77_s9_nhsR sl sh (2 * a₀ - h) + dA) := by
    have := le_max_right 0 (n77_s9_nhsR sl sh (2 * a₀ - h) + dA)
    have := le_max_left 0 (n77_s9_nhsR sl sh (2 * a₀ - h) + dA)
    nlinarith
  have f1 : (a - a₀) * (-(z.re / 2) * (2 * a₀ - h)) ≤
      (a - a₀) * n77_s9_nhsR sl sh (2 * a₀ - h) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f2 : z.re / 2 * a₀ * h ≤ sh / 2 * a₀ * h := by
    have := mul_le_mul_of_nonneg_right hsh (mul_nonneg ha₀.le hh); linarith
  unfold n77_s9_Lz
  linarith

/-- **Off the square**: `Λ_z(a, b) ≤ −(s/2)(a² − ab + b²/2) + π²/(3s)`, and
`a² − ab + b²/2 ≥ max(a²/2, b²/4)`. -/
lemma n77_s9_Lz_tail {z : ℂ} (hz : 0 < z.re) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lz z a b ≤ -(z.re / 2) * (a ^ 2 - a * b + b ^ 2 / 2) + π ^ 2 / (3 * z.re) := by
  have h1 := n74_k_g_le (η := -1) (by simp) hz ha
  have h2 := n74_k_g_le (η := 1) (by simp) hz hb
  rw [← n74_k_g2_eq_gη] at h1
  rw [← n74_k_g1_eq_gη] at h2
  have e : π ^ 2 / (3 * z.re) = π ^ 2 / (6 * z.re) + π ^ 2 / (6 * z.re) := by
    field_simp; ring
  unfold n77_s9_Lz; linarith

/-! ### Tables -/

/-- An entry `(n, k, N, lo, hi)`. -/
abbrev n77_s9_Ent := ℕ × ℕ × ℕ × ℤ × ℤ

/-- The upper bound `hi` of the first entry with point `n`. -/
def n77_s9_look (L : List n77_s9_Ent) (n : ℕ) : Option ℤ :=
  (L.find? fun e ↦ e.1 == n).map fun e ↦ e.2.2.2.2

lemma n77_s9_look_mem {L : List n77_s9_Ent} {n : ℕ} {hi : ℤ}
    (h : n77_s9_look L n = some hi) : ∃ k N lo, (n, k, N, lo, hi) ∈ L := by
  unfold n77_s9_look at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some he
  have hn := List.find?_some he
  simp only [beq_iff_eq] at hn
  obtain ⟨n', k, N, lo', hi'⟩ := e
  simp only at he2 hn
  subst he2
  exact ⟨k, N, lo', by rw [← hn]; exact hm⟩

/-- Every entry bounds `g₁` at `z` from above. -/
def n77_s9_V1 (z : ℂ) (L : List n77_s9_Ent) : Prop :=
  ∀ e ∈ L, n74_k_g1 z (n77_s9_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry bounds `g₂` at `z` from above. -/
def n77_s9_V2 (z : ℂ) (L : List n77_s9_Ent) : Prop :=
  ∀ e ∈ L, n74_k_g2 z (n77_s9_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry bounds `D(σ, ·)` from above. -/
def n77_s9_VD (sl : ℝ) (L : List n77_s9_Ent) : Prop :=
  ∀ e ∈ L, n74_k_D sl (n77_s9_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry bounds `∫₀^x D(σ, ·)` from above. -/
def n77_s9_VI (sl : ℝ) (L : List n77_s9_Ent) : Prop :=
  ∀ e ∈ L, ∫ u in (0 : ℝ)..(n77_s9_pt e.1), n74_k_D sl u ≤ (e.2.2.2.2 : ℝ) / S

/-- The check of a `g₁` table on the ball `zB`. -/
def n77_s9_ok1 (zB : CBall) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n77_s9_hiB (n77_s9_g1B zB e.1 e.2.1 e.2.2.1) e.2.2.2.2

/-- The check of a `g₂` table on the ball `zB`. -/
def n77_s9_ok2 (zB : CBall) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n77_s9_hiB (n77_s9_g2B zB e.1 e.2.1 e.2.2.1) e.2.2.2.2

/-- The check of a `D` table at `σ = sN/S`: `−log(σ·n/U) ≤ lo/S` and `lo + sN·n/(2U) ≤ hi`. -/
def n77_s9_okD (sN : ℤ) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.1) && n77_s9_Lok sN e.1 e.2.2.2.1 &&
    decide ((e.2.2.2.1 : ℚ) + (sN : ℚ) * e.1 / (2 * 20480) ≤ e.2.2.2.2)

/-- The check of an `∫D` table at `σ = sN/S`. -/
def n77_s9_okI (sN : ℤ) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n77_s9_hiB (n77_s9_IB sN e.1 e.2.1 e.2.2.1) e.2.2.2.2

lemma n77_s9_ok1_spec {z : ℂ} {zB : CBall} (hz : Mem z zB) (hzi : z⁻¹ = (starRingEnd ℂ) z)
    (hzr : 0 < z.re) {L : List n77_s9_Ent} (h : n77_s9_ok1 zB L = true) : n77_s9_V1 z L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n77_s9_g1B_spec hz hzi hzr this.1 this.2

lemma n77_s9_ok2_spec {z : ℂ} {zB : CBall} (hz : Mem z zB) (hzi : z⁻¹ = (starRingEnd ℂ) z)
    (hzr : 0 < z.re) {L : List n77_s9_Ent} (h : n77_s9_ok2 zB L = true) : n77_s9_V2 z L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n77_s9_g2B_spec hz hzi hzr this.1 this.2

/-- `D(s, u) ≤ −log(su) + su/2`, from `1 − e^{−x} ≥ x·e^{−x/2}` (`2 sinh(x/2) ≥ x`). -/
lemma n77_s9_D_le_log {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    n74_k_D s u ≤ -Real.log (s * u) + s * u / 2 := by
  set x := s * u
  have hx : 0 < x := mul_pos hs hu
  have hsh := Real.self_le_sinh_iff.2 (by linarith : (0 : ℝ) ≤ x / 2)
  rw [Real.sinh_eq] at hsh
  have hpos : 0 < x * Real.exp (-(x / 2)) := mul_pos hx (Real.exp_pos _)
  have key : x * Real.exp (-(x / 2)) ≤ 1 - Real.exp (-x) := by
    have h2 : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by linarith
    have e2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have e3 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(x / 2))).le]
  have hl := Real.log_le_log hpos key
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  unfold n74_k_D
  linarith

lemma n77_s9_okD_spec {sN : ℤ} (hs : 0 < sN) {L : List n77_s9_Ent} (h : n77_s9_okD sN L = true) :
    n77_s9_VD ((sN : ℝ) / S) L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hn, hL⟩, hq⟩ := this
  have hS := S_pos
  have hσ : 0 < (sN : ℝ) / S := div_pos (by exact_mod_cast hs) hS
  have hU : (n77_s9_U : ℝ) = 20480 := by norm_num [n77_s9_U]
  have hu : 0 < n77_s9_pt e.1 :=
    div_pos (by exact_mod_cast hn) (by exact_mod_cast n77_s9_U_pos)
  have h1 := n77_s9_D_le_log hσ hu
  have h2 := n77_s9_Lok_spec hs hn hL
  have h4 : ((e.2.2.2.1 : ℝ) + (sN : ℝ) * e.1 / (2 * 20480)) ≤ e.2.2.2.2 := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this
    exact this
  have h5 : (e.2.2.2.1 : ℝ) / S + (sN : ℝ) / S * n77_s9_pt e.1 / 2 ≤ (e.2.2.2.2 : ℝ) / S := by
    rw [n77_s9_pt, hU]
    have : (e.2.2.2.1 : ℝ) / S + (sN : ℝ) / S * ((e.1 : ℝ) / 20480) / 2 =
        ((e.2.2.2.1 : ℝ) + (sN : ℝ) * e.1 / (2 * 20480)) / S := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h4 hS.le
  linarith

lemma n77_s9_okI_spec {sN : ℤ} (hs : 0 < sN) {L : List n77_s9_Ent}
    (h : n77_s9_okI sN L = true) : n77_s9_VI ((sN : ℝ) / S) L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n77_s9_IB_spec hs this.1 this.2

/-! ### Rational arithmetic and the cells -/

/-- `S` in `ℚ`. -/
def n77_s9_qS : ℚ := 18446744073709551616

/-- A value `v/S`. -/
def n77_s9_v (v : ℤ) : ℚ := v / n77_s9_qS

/-- A point `n/U`. -/
def n77_s9_p (n : ℕ) : ℚ := n / 20480

lemma n77_s9_v_cast (v : ℤ) : ((n77_s9_v v : ℚ) : ℝ) = (v : ℝ) / S := by
  simp [n77_s9_v, n77_s9_qS, S]

lemma n77_s9_p_cast (n : ℕ) : ((n77_s9_p n : ℚ) : ℝ) = n77_s9_pt n := by
  simp [n77_s9_p, n77_s9_pt, n77_s9_U]

/-- `nhs` in `ℚ` with `sl = sN/S`, `sh = hN/S`. -/
def n77_s9_nhsQ (sN hN : ℤ) (X : ℚ) : ℚ :=
  if 0 ≤ X then -(n77_s9_v sN / 2) * X else -(n77_s9_v hN / 2) * X

lemma n77_s9_nhsQ_cast (sN hN : ℤ) (X : ℚ) :
    ((n77_s9_nhsQ sN hN X : ℚ) : ℝ) = n77_s9_nhsR ((sN : ℝ) / S) ((hN : ℝ) / S) (X : ℝ) := by
  unfold n77_s9_nhsQ n77_s9_nhsR
  by_cases h : 0 ≤ X
  · have h' : (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
    simp only [h, h', ↓reduceIte]; push_cast [n77_s9_v_cast]; ring
  · have h' : ¬ (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
    simp only [h, h', ↓reduceIte]; push_cast [n77_s9_v_cast]; ring

/-- The bound for the cell `[A, A + H] × [B, B + H]` (over `U`) is at most `M`. -/
def n77_s9_leafL (sN hN : ℤ) (T1 T2 TD TI : List n77_s9_Ent) (M : ℚ) (A B H : ℕ) : Bool :=
  match n77_s9_look T2 A, n77_s9_look TD A with
  | some g2, some dA =>
    decide (0 < A) &&
    (if B = 0 then
      match n77_s9_look TI H with
      | some iH =>
        decide (-(n77_s9_v sN / 2) * n77_s9_p A ^ 2 + n77_s9_v g2 +
          n77_s9_p H * max 0 (n77_s9_nhsQ sN hN (2 * n77_s9_p A - n77_s9_p H) + n77_s9_v dA) +
          n77_s9_v hN / 2 * n77_s9_p A * n77_s9_p H + n77_s9_v iH ≤ M)
      | none => false
    else
      match n77_s9_look T1 B, n77_s9_look TD B with
      | some g1, some dB =>
        decide (-(n77_s9_v sN / 2) * (n77_s9_p A ^ 2 - n77_s9_p A * n77_s9_p B +
            n77_s9_p B ^ 2 / 2) + n77_s9_v g2 + n77_s9_v g1 +
          n77_s9_p H * max 0 (n77_s9_nhsQ sN hN (2 * n77_s9_p A - (n77_s9_p B + n77_s9_p H)) +
            n77_s9_v dA) +
          n77_s9_p H * max 0 (n77_s9_nhsQ sN hN (n77_s9_p B - n77_s9_p A) + n77_s9_v dB) ≤ M)
      | _, _ => false)
  | _, _ => false

lemma n77_s9_pt_add (m n : ℕ) : n77_s9_pt (m + n) = n77_s9_pt m + n77_s9_pt n := by
  simp [n77_s9_pt, add_div]

lemma n77_s9_pt_pos {n : ℕ} (h : 0 < n) : 0 < n77_s9_pt n :=
  div_pos (by exact_mod_cast h) (by exact_mod_cast n77_s9_U_pos)

/-- The hypotheses on `z` and the tables. -/
structure n77_s9_Hyp (z : ℂ) (sN hN : ℤ) (T1 T2 TD TI : List n77_s9_Ent) : Prop where
  hs : 0 < sN
  hsl : (sN : ℝ) / S ≤ z.re
  hsh : z.re ≤ (hN : ℝ) / S
  h1 : n77_s9_V1 z T1
  h2 : n77_s9_V2 z T2
  hD : n77_s9_VD ((sN : ℝ) / S) TD
  hI : n77_s9_VI ((sN : ℝ) / S) TI

theorem n77_s9_leafL_spec {z : ℂ} {sN hN : ℤ} {T1 T2 TD TI : List n77_s9_Ent}
    (H0 : n77_s9_Hyp z sN hN T1 T2 TD TI) {M : ℚ} {A B H : ℕ}
    (h : n77_s9_leafL sN hN T1 T2 TD TI M A B H = true) {a b : ℝ} (ha1 : n77_s9_pt A ≤ a)
    (ha2 : a ≤ n77_s9_pt (A + H)) (hb1 : n77_s9_pt B ≤ b) (hb2 : b ≤ n77_s9_pt (B + H)) :
    n77_s9_Lz z a b ≤ M := by
  have hσ : 0 < (sN : ℝ) / S := div_pos (by exact_mod_cast H0.hs) S_pos
  rw [n77_s9_pt_add] at ha2 hb2
  unfold n77_s9_leafL at h
  split at h
  · rename_i g2 dA e2 eD
    obtain ⟨k2, N2, l2, m2⟩ := n77_s9_look_mem e2
    obtain ⟨kD, ND, lD, mD⟩ := n77_s9_look_mem eD
    have hg2 := H0.h2 _ m2
    have hdA := H0.hD _ mD
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hA, h⟩ := h
    have hA' := n77_s9_pt_pos hA
    split_ifs at h with hB
    · split at h
      · rename_i iH eI
        obtain ⟨kI, NI, lI, mI⟩ := n77_s9_look_mem eI
        have hiH := H0.hI _ mI
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n77_s9_nhsQ_cast, n77_s9_v_cast, n77_s9_p_cast] at hR
        subst hB
        simp only [Nat.cast_zero, n77_s9_pt, zero_div] at hb1
        refine n77_s9_leafL0_real hσ H0.hsl H0.hsh hA' (n77_s9_pt_nonneg H) hg2 hdA hiH
          hR ha1 ha2 (by simpa using hb1) ?_
        simpa [n77_s9_pt] using hb2
      · simp at h
    · split at h
      · rename_i g1 dB e1 eD'
        obtain ⟨k1, N1, l1, m1⟩ := n77_s9_look_mem e1
        obtain ⟨kD', ND', lD', mD'⟩ := n77_s9_look_mem eD'
        have hg1 := H0.h1 _ m1
        have hdB := H0.hD _ mD'
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n77_s9_nhsQ_cast, n77_s9_v_cast, n77_s9_p_cast] at hR
        exact n77_s9_leafL_real hσ H0.hsl H0.hsh hA' (n77_s9_pt_pos (Nat.pos_of_ne_zero hB))
          hg2 hg1 hdA hdB hR ha1 ha2 hb1 hb2
      · simp at h
  · simp at h

/-- A quadtree of cells. -/
inductive n77_s9_QT
  | leaf
  | node (t₁ t₂ t₃ t₄ : n77_s9_QT)

/-- The check over a quadtree: the four children of `[A, A + H] × [B, B + H]` have side `H/2`. -/
def n77_s9_chkL (sN hN : ℤ) (T1 T2 TD TI : List n77_s9_Ent) (M : ℚ) :
    ℕ → ℕ → ℕ → n77_s9_QT → Bool
  | A, B, H, .leaf => n77_s9_leafL sN hN T1 T2 TD TI M A B H
  | A, B, H, .node t₁ t₂ t₃ t₄ =>
    (H % 2 == 0) && n77_s9_chkL sN hN T1 T2 TD TI M A B (H / 2) t₁ &&
      n77_s9_chkL sN hN T1 T2 TD TI M (A + H / 2) B (H / 2) t₂ &&
      n77_s9_chkL sN hN T1 T2 TD TI M A (B + H / 2) (H / 2) t₃ &&
      n77_s9_chkL sN hN T1 T2 TD TI M (A + H / 2) (B + H / 2) (H / 2) t₄

lemma n77_s9_chkL_node {sN hN : ℤ} {T1 T2 TD TI : List n77_s9_Ent} {M : ℚ} {A B H : ℕ}
    {t₁ t₂ t₃ t₄ : n77_s9_QT} (h0 : H % 2 = 0)
    (h1 : n77_s9_chkL sN hN T1 T2 TD TI M A B (H / 2) t₁ = true)
    (h2 : n77_s9_chkL sN hN T1 T2 TD TI M (A + H / 2) B (H / 2) t₂ = true)
    (h3 : n77_s9_chkL sN hN T1 T2 TD TI M A (B + H / 2) (H / 2) t₃ = true)
    (h4 : n77_s9_chkL sN hN T1 T2 TD TI M (A + H / 2) (B + H / 2) (H / 2) t₄ = true) :
    n77_s9_chkL sN hN T1 T2 TD TI M A B H (.node t₁ t₂ t₃ t₄) = true := by
  simp [n77_s9_chkL, h0, h1, h2, h3, h4]

lemma n77_s9_split {x : ℝ} {A H : ℕ} (hH : H % 2 = 0) (h1 : n77_s9_pt A ≤ x)
    (h2 : x ≤ n77_s9_pt (A + H)) :
    (n77_s9_pt A ≤ x ∧ x ≤ n77_s9_pt (A + H / 2)) ∨
      (n77_s9_pt (A + H / 2) ≤ x ∧ x ≤ n77_s9_pt (A + H / 2 + H / 2)) := by
  have e : A + H / 2 + H / 2 = A + H := by omega
  rw [e]
  rcases le_total x (n77_s9_pt (A + H / 2)) with h | h
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨h, h2⟩

theorem n77_s9_chkL_spec {z : ℂ} {sN hN : ℤ} {T1 T2 TD TI : List n77_s9_Ent}
    (H0 : n77_s9_Hyp z sN hN T1 T2 TD TI) {M : ℚ} (t : n77_s9_QT) :
    ∀ {A B H : ℕ}, n77_s9_chkL sN hN T1 T2 TD TI M A B H t = true → ∀ {a b : ℝ},
      n77_s9_pt A ≤ a → a ≤ n77_s9_pt (A + H) → n77_s9_pt B ≤ b → b ≤ n77_s9_pt (B + H) →
      n77_s9_Lz z a b ≤ M := by
  induction t with
  | leaf => intro A B H h a b; exact n77_s9_leafL_spec H0 h
  | node t₁ t₂ t₃ t₄ i₁ i₂ i₃ i₄ =>
    intro A B H h a b ha1 ha2 hb1 hb2
    simp only [n77_s9_chkL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hH, c₁⟩, c₂⟩, c₃⟩, c₄⟩ := h
    have e : A + H / 2 + H / 2 = A + H := by omega
    have e' : B + H / 2 + H / 2 = B + H := by omega
    rcases n77_s9_split hH ha1 ha2 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rcases n77_s9_split hH hb1 hb2 with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact i₁ c₁ x1 x2 y1 y2
    · exact i₃ c₃ x1 x2 y1 y2
    · exact i₂ c₂ x1 x2 y1 y2
    · exact i₄ c₄ x1 x2 y1 y2

end MockTheta.N77
