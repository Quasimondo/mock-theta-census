module

public import MockTheta.N34PhiB
public import MockTheta.N29Psi
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# v16 Lemma Φ (ii): the meromorphic continuation in `z`, and Lemma Φ whole

`Φ_b(z) = e^{F(z)}`, `F(z) = n34_fad b z ε_b` with the height `ε_b = π·min(Re b, Re(1/b))/2`,
is continued to all of `ℂ` by the functional equation in the direction `ib`:
`Φ_b(z) = Φ_b(z + iNb)·∏_{0≤j<N}(1 + e^{2πb(z + i(j + ½)b)})` (and the inverse product for
`N < 0`), `N` the integer with `Im z + N·Re b ∈ (−Re b/2, Re b/2]` (`n34_Phic`). Each piece is
meromorphic, the pieces agree where both are defined (`n34_rep_eq`), and on the strip
`|Im z| < Re(b + 1/b)/2` the continuation is `e^{F}` (`n34_Phic_strip`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open QSeries.Analytic MockTheta.Z9

/-- The canonical height `ε_b = π·min(Re b, Re(1/b))/2` of the line `ℝ + i0`. -/
def n34_eps (b : ℂ) : ℝ := π * min b.re (b⁻¹).re / 2

lemma n34_eps_valid {b : ℂ} (hb : 0 < b.re) :
    0 < n34_eps b ∧ n34_eps b < π * b.re ∧ n34_eps b < π * (b⁻¹).re := by
  have hpi := Real.pi_pos
  have hbi := n34_inv_re_pos hb
  have hm : 0 < min b.re (b⁻¹).re := lt_min hb hbi
  refine ⟨by unfold n34_eps; positivity, ?_, ?_⟩ <;> unfold n34_eps
  · have := min_le_left b.re (b⁻¹).re; nlinarith
  · have := min_le_right b.re (b⁻¹).re; nlinarith

/-- `Φ_b = e^{F}` on the strip, with the canonical height. -/
def n34_Phi (b z : ℂ) : ℂ := cexp (n34_fad b z (n34_eps b))

/-- The factor `1 + e^{2πb(z + i(j + ½)b)}` of the functional equation in the direction `ib`. -/
def n34_f (b z : ℂ) (j : ℤ) : ℂ := 1 + cexp (2 * π * b * (z + I * (j + 1 / 2) * b))

/-- `P_N = ∏_{0≤j<N} f_j` for `N ≥ 0` and `(∏_{N≤j<0} f_j)⁻¹` for `N < 0`. -/
def n34_P (b z : ℂ) (N : ℤ) : ℂ :=
  if 0 ≤ N then ∏ j ∈ Finset.range N.toNat, n34_f b z j
  else (∏ k ∈ Finset.range (-N).toNat, n34_f b z (-1 - k))⁻¹

/-- The piece `Φ_b(z + iNb)·P_N(z)`. -/
def n34_rep (b z : ℂ) (N : ℤ) : ℂ := n34_Phi b (z + I * N * b) * n34_P b z N

/-- The integer `N` with `Im z + N·Re b ∈ (−Re b/2, Re b/2]`. -/
def n34_N (b z : ℂ) : ℤ := ⌊-z.im / b.re + 1 / 2⌋

/-- **The meromorphic continuation of `Φ_b`** to `ℂ`. -/
def n34_Phic (b z : ℂ) : ℂ := n34_rep b z (n34_N b z)

lemma n34_P_succ {b z : ℂ} {N : ℤ} (hf : n34_f b z N ≠ 0) :
    n34_P b z (N + 1) = n34_P b z N * n34_f b z N := by
  unfold n34_P
  rcases le_or_gt 0 N with h | h
  · rw [if_pos (by omega), if_pos h,
      show (N + 1).toNat = N.toNat + 1 by omega, Finset.prod_range_succ,
      show ((N.toNat : ℕ) : ℤ) = N by omega]
  · have hm : (-N).toNat = (-(N + 1)).toNat + 1 := by omega
    rw [if_neg (by omega : ¬ (0 : ℤ) ≤ N), hm, Finset.prod_range_succ,
      show (-1 : ℤ) - ((-(N + 1)).toNat : ℕ) = N by omega]
    split_ifs with h0
    · have : N = -1 := by omega
      subst this
      simp [hf]
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ hf, mul_one]

lemma n34_im_shift (b z : ℂ) (N : ℤ) : (z + I * N * b).im = z.im + N * b.re := by
  simp [mul_im, mul_re]

/-- One step: `rep_{N+1} = rep_N` when `|Im z + N·Re b + Re b/2| < Re(1/b)/2`. -/
lemma n34_rep_succ {b z : ℂ} (hb : 0 < b.re) {N : ℤ}
    (h : 2 * |z.im + N * b.re + b.re / 2| < (b⁻¹).re) :
    n34_rep b z (N + 1) = n34_rep b z N := by
  obtain ⟨h0, h1, h2⟩ := n34_eps_valid hb
  set z' := z + I * N * b + I * b / 2
  have hs := n34_fad_shift (z := z') h0 h1 h2 (by
    rw [show z'.im = z.im + N * b.re + b.re / 2 by simp [z', mul_im, mul_re]]; exact h)
  rw [show z' - I * b / 2 = z + I * N * b by simp [z'],
    show z' + I * b / 2 = z + I * ((N + 1 : ℤ) : ℂ) * b by simp [z']; ring] at hs
  have hf : n34_f b z N = 1 + cexp (2 * π * b * z') := by
    simp only [n34_f, z']; congr 2; ring
  rw [← hf] at hs
  have hf0 : n34_f b z N ≠ 0 := by
    intro e; rw [e, zero_mul] at hs; exact Complex.exp_ne_zero _ hs
  unfold n34_rep n34_Phi
  rw [n34_P_succ hf0, hs]; ring

/-- The pieces agree: `rep_N = rep_M` if `z + iNb` and `z + iMb` lie in the strip. -/
lemma n34_rep_eq {b z : ℂ} (hb : 0 < b.re) {N M : ℤ}
    (hN : 2 * |(z + I * N * b).im| < b.re + (b⁻¹).re)
    (hM : 2 * |(z + I * M * b).im| < b.re + (b⁻¹).re) :
    n34_rep b z N = n34_rep b z M := by
  rw [n34_im_shift] at hN hM
  have hbi := n34_inv_re_pos hb
  -- the case `N ≤ M`, `M = N + d`
  have key : ∀ N : ℤ, ∀ d : ℕ, 2 * |z.im + N * b.re| < b.re + (b⁻¹).re →
      2 * |z.im + ((N + d : ℤ) : ℝ) * b.re| < b.re + (b⁻¹).re →
      n34_rep b z N = n34_rep b z (N + d) := by
    intro N d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
      intro hN hM
      push_cast at hM ih ⊢
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      obtain ⟨hN1, -⟩ := abs_lt.1 (show |z.im + N * b.re| < (b.re + (b⁻¹).re) / 2 by linarith)
      obtain ⟨-, hM2⟩ := abs_lt.1
        (show |z.im + (N + (d + 1)) * b.re| < (b.re + (b⁻¹).re) / 2 by linarith)
      have hK : 2 * |z.im + (N + d) * b.re| < b.re + (b⁻¹).re := by
        have : |z.im + (N + d) * b.re| < (b.re + (b⁻¹).re) / 2 :=
          abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        linarith
      rw [ih hN hK, show N + ((d : ℤ) + 1) = (N + d : ℤ) + 1 by ring]
      rw [n34_rep_succ hb]
      · have : |z.im + ((N + d : ℤ) : ℝ) * b.re + b.re / 2| < (b⁻¹).re / 2 := by
          push_cast; exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        linarith
  rcases le_total N M with h | h
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : M = N + d := by omega
    subst e
    exact key N d hN hM
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : N = M + d := by omega
    subst e
    exact (key M d hM hN).symm

lemma n34_N_spec {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    -(b.re / 2) < z.im + n34_N b z * b.re ∧ z.im + n34_N b z * b.re ≤ b.re / 2 := by
  have h1 := Int.floor_le (-z.im / b.re + 1 / 2)
  have h2 := Int.lt_floor_add_one (-z.im / b.re + 1 / 2)
  rw [n34_N]
  set N := ⌊-z.im / b.re + 1 / 2⌋
  have e : -z.im = b.re * (-z.im / b.re) := by field_simp
  constructor <;> nlinarith

lemma n34_N_mem {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    2 * |(z + I * n34_N b z * b).im| < b.re + (b⁻¹).re := by
  rw [n34_im_shift]
  obtain ⟨h1, h2⟩ := n34_N_spec hb z
  have := n34_inv_re_pos hb
  have : |z.im + n34_N b z * b.re| ≤ b.re / 2 := abs_le.2 ⟨h1.le, h2⟩
  linarith

/-- **On the strip the continuation is `Φ_b = e^{F}`.** -/
theorem n34_Phic_strip {b z : ℂ} (hb : 0 < b.re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    n34_Phic b z = n34_Phi b z := by
  rw [n34_Phic, n34_rep_eq hb (n34_N_mem hb z) (M := 0) (by simpa using hz), n34_rep]
  simp [n34_P]

/-- **The continuation is meromorphic on `ℂ`.** -/
theorem n34_Phic_meromorphic {b : ℂ} (hb : 0 < b.re) : MeromorphicOn (n34_Phic b) univ := by
  intro z₀ _
  obtain ⟨h0, h1, h2⟩ := n34_eps_valid hb
  set N₀ := n34_N b z₀
  set S := {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re}
  have hSo := n34_strip_open b
  -- near `z₀`, `z + iN₀b` stays in the strip
  have hcz : Continuous fun z : ℂ ↦ z + I * N₀ * b := by fun_prop
  have hev : ∀ᶠ z in 𝓝 z₀, z + I * N₀ * b ∈ S :=
    hcz.continuousAt.preimage_mem_nhds (hSo.mem_nhds (n34_N_mem hb z₀))
  have heq : n34_Phic b =ᶠ[𝓝 z₀] fun z ↦ n34_rep b z N₀ := by
    filter_upwards [hev] with z hz
    exact n34_rep_eq hb (n34_N_mem hb z) hz
  -- the piece `rep_{N₀}` is meromorphic at `z₀`
  have hF : AnalyticAt ℂ (fun z ↦ n34_Phi b (z + I * N₀ * b)) z₀ := by
    have hd : DifferentiableOn ℂ (fun z ↦ n34_Phi b (z + I * N₀ * b))
        {z : ℂ | z + I * N₀ * b ∈ S} := by
      unfold n34_Phi
      exact Complex.differentiable_exp.comp_differentiableOn
        ((n34_differentiableOn_fad_z h0 h1 h2).comp (by fun_prop) fun z hz ↦ hz)
    exact hd.analyticAt ((hSo.preimage hcz).mem_nhds (n34_N_mem hb z₀))
  have hfd : ∀ j : ℤ, Differentiable ℂ fun z ↦ n34_f b z j := fun j ↦ by
    unfold n34_f; fun_prop
  have hP : MeromorphicAt (fun z ↦ n34_P b z N₀) z₀ := by
    unfold n34_P
    split_ifs with hN
    · refine (Differentiable.analyticAt (fun z ↦ ?_) z₀).meromorphicAt
      exact MockTheta.N29.n29_differentiableAt_prod_range _ fun j _ ↦ (hfd j) z
    · have hA : AnalyticAt ℂ (fun z ↦ ∏ k ∈ Finset.range (-N₀).toNat, n34_f b z (-1 - k)) z₀ :=
        Differentiable.analyticAt (fun z ↦
          MockTheta.N29.n29_differentiableAt_prod_range _ fun j _ ↦ (hfd _) z) z₀
      exact hA.meromorphicAt.inv.congr (Eventually.of_forall fun z ↦ by simp)
  have hrep : MeromorphicAt (fun z ↦ n34_rep b z N₀) z₀ :=
    (hF.meromorphicAt.mul hP).congr (Eventually.of_forall fun z ↦ by simp [n34_rep])
  exact hrep.congr (heq.symm.filter_mono nhdsWithin_le_nhds)

end MockTheta.N34
