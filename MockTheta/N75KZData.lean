module

public import MockTheta.N75KGenE
public import MockTheta.N48FP272
import Mathlib.Tactic

/-!
# v219 Lemma P273: the amplitude, the kernel and the set for `c = ±z`

In the variable `û = 2ũ + π/2` (`τ′ = 4τ`), the integrand of `G_{±z}` (`c = e^{iθ}z`, `θ = 0` for
`z`, `θ = π` for `−z`) is `A_θ(û)e^{Φ̂(û)/τ′}(1 + ∫₀^∞ e^{−s/τ′}K_θ(û, s) ds)` with
`A_θ(û) = e^{i(û − π/2)/4}(1 − e^{i(û/2 + θ)})^{−1/2}` (`n75_k_Az`) and
`K_θ(û, s) = E⁽⁴⁾(û/2 + θ, s/4)/4` (`n75_k_Kz`, Lemma P272 (b) of v219). `K_θ` is holomorphic on
`Ω = {|s| < π·dist(û, 2πℤ)}` (`(û, s) ∈ Ω` gives `(û/2 + θ, s/4) ∈ Ω⁽⁴⁾`), and `A_θ` on
`G_θ = GdW ∩ {1 − e^{i(û/2 + θ)} ∉ (−∞, 0]}`, which contains `0 < Re û < 2π` in `GdW`, hence the
rectangle `K` and the Morse disc of `N71` (`n75_k_Geo`; `ν = û/2 + θ` stays away from `πℤ`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N75

open N71

/-- `A_θ(û) = e^{i(û − π/2)/4}(1 − e^{i(û/2 + θ)})^{−1/2}`. -/
def n75_k_Az (θ : ℝ) (w : ℂ) : ℂ :=
  cexp (I * (w - π / 2) / 4) * (1 - cexp (I * (w / 2 + θ))) ^ (-1 / 2 : ℂ)

/-- `K_θ(û, s) = E⁽⁴⁾(û/2 + θ, s/4)/4`. -/
def n75_k_Kz (θ : ℝ) (p : ℂ × ℂ) : ℂ := N48.n48_fE4 (p.1 / 2 + θ, p.2 / 4) / 4

/-- `G_θ = GdW ∩ {1 − e^{i(û/2 + θ)} ∈ slitPlane}`. -/
def n75_k_Gz (θ : ℝ) : Set ℂ := {w | w ∈ V211.GdW ∧ 1 - cexp (I * (w / 2 + θ)) ∈ slitPlane}

lemma n75_k_isOpen_Gz (θ : ℝ) : IsOpen (n75_k_Gz θ) :=
  V211.isOpen_GdW.inter (isOpen_slitPlane.preimage (by fun_prop))

lemma n75_k_cexp_two_theta {θ : ℝ} (hθ : θ = 0 ∨ θ = π) : cexp (I * (2 * θ)) = 1 := by
  rcases hθ with rfl | rfl
  · simp
  · rw [show I * (2 * ((π : ℝ) : ℂ)) = 2 * π * I by ring]; exact Complex.exp_two_pi_mul_I

lemma n75_k_mem_S2pi {θ : ℝ} (hθ : θ = 0 ∨ θ = π) (k : ℤ) :
    (2 * π * k : ℂ) - 2 * θ ∈ V210.S2pi := by
  rcases hθ with rfl | rfl
  · exact ⟨k, by push_cast; ring⟩
  · exact ⟨k - 1, by push_cast; ring⟩

lemma n75_k_infDist {θ : ℝ} (hθ : θ = 0 ∨ θ = π) (w : ℂ) :
    infDist w V210.S2pi ≤ 2 * infDist (w / 2 + θ) N48.n48_fSpi := by
  have h : infDist w V210.S2pi / 2 ≤ infDist (w / 2 + θ) N48.n48_fSpi := by
    refine (le_infDist (Set.range_nonempty _)).2 fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := hy
    have h1 := infDist_le_dist_of_mem (x := w) (n75_k_mem_S2pi hθ k)
    rw [dist_eq_norm] at h1
    rw [dist_eq_norm]
    have e : w - ((2 * π * k : ℂ) - 2 * θ) = 2 * (w / 2 + θ - π * k) := by ring
    rw [e, norm_mul, Complex.norm_two] at h1
    linarith
  linarith

lemma n75_k_mapsTo_Omega4 {θ : ℝ} (hθ : θ = 0 ∨ θ = π) {p : ℂ × ℂ} (hp : p ∈ V210.Omega) :
    ((p.1 / 2 + θ, p.2 / 4) : ℂ × ℂ) ∈ N48.n48_fOmega4 := by
  change ‖p.2 / 4‖ < π / 2 * infDist (p.1 / 2 + θ) N48.n48_fSpi
  have hp' : ‖p.2‖ < π * infDist p.1 V210.S2pi := hp
  have h := n75_k_infDist hθ p.1
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
  nlinarith [Real.pi_pos]

lemma n75_k_diffOn_Kz {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    DifferentiableOn ℂ (n75_k_Kz θ) V210.Omega := by
  intro p hp
  have hE := (N48.n48_fP272_b.2.2.2.1).differentiableAt
    (N48.n48_fOmega4_open.mem_nhds (n75_k_mapsTo_Omega4 hθ hp))
  have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ ((p.1 / 2 + θ, p.2 / 4) : ℂ × ℂ)) p := by
    fun_prop
  have hc : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ N48.n48_fE4 (p.1 / 2 + θ, p.2 / 4)) p :=
    DifferentiableAt.comp (g := N48.n48_fE4) p hE hf
  have e : n75_k_Kz θ = fun p : ℂ × ℂ ↦ N48.n48_fE4 (p.1 / 2 + θ, p.2 / 4) * (1 / 4) := by
    funext p; rw [n75_k_Kz]; ring
  rw [e]
  exact (hc.mul_const _).differentiableWithinAt

lemma n75_k_diffOn_Az (θ : ℝ) : DifferentiableOn ℂ (n75_k_Az θ) (n75_k_Gz θ) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - cexp (I * (w / 2 + θ))) w := by fun_prop
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * (w - π / 2) / 4)) w).mul
    (h1.cpow (differentiableAt_const _) hw.2)

theorem n75_k_hyp {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    n75_k_Hyp (n75_k_Az θ) (n75_k_Kz θ) (n75_k_Gz θ) :=
  ⟨n75_k_isOpen_Gz θ, fun _ hw ↦ hw.1, n75_k_diffOn_Az θ, n75_k_diffOn_Kz hθ⟩

/-- `1 − e^{i(û/2 + θ)} ∈ slitPlane` for `0 < Re û < 2π`. -/
lemma n75_k_slit {θ : ℝ} (hθ : θ = 0 ∨ θ = π) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 2 * π) :
    1 - cexp (I * (w / 2 + θ)) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  have hs : 0 < Real.sin (w.re / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hre : (I * (w / 2 + θ)).re = -(w.im / 2) := by simp
  have him : (I * (w / 2 + θ)).im = w.re / 2 + θ := by simp
  rw [sub_im, one_im, Complex.exp_im, hre, him]
  have he := Real.exp_pos (-(w.im / 2))
  rcases hθ with rfl | rfl
  · rw [add_zero]; nlinarith [mul_pos he hs]
  · rw [Real.sin_add_pi]; nlinarith [mul_pos he hs]

theorem n75_k_geo {θ : ℝ} (hθ : θ = 0 ∨ θ = π) : n75_k_Geo (n75_k_Gz θ) := by
  have hpi := Real.pi_gt_three
  refine ⟨fun w hw ↦ ⟨n71_h_Kr_GdW hw, ?_⟩, fun s hs ↦ ⟨n71_h_hypL.good hs, ?_⟩⟩
  · obtain ⟨h1, h2, -, -⟩ := n71_h_Kr_iff.1 hw
    exact n75_k_slit hθ (by linarith) (by linarith)
  · obtain ⟨h1, h2, -, -⟩ := n71_b_M.mapsTo hs
    have e : (n71_h_uh s).re = (n71_b_M.u s).re + π / 2 := by simp [n71_h_uh]
    exact n75_k_slit hθ (by rw [e]; linarith [Real.pi_gt_d2]) (by rw [e]; linarith)

end MockTheta.N75
