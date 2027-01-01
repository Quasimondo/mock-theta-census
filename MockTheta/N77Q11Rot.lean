module

public import MockTheta.N77Q10P386
public import MockTheta.N77M9Rem
import Mathlib.Tactic

/-!
# Turning `H_a·G` between admissible rays, and `D_N` off the rays (for v280 Lemma P386)

* `n77_q11_D_le`: v276 Lemma P375 (2) / v17 Lemma G for an arbitrary point `w` whose segments
  `[0, w + t(j − ½)]` stay at distance `≥ d` from `iπ(2ℤ + 1)`;
* `n77_q11_D_diff`: `D_N` is holomorphic at such points;
* `n77_q11_rotate_half_mul`, `n77_q11_rotate_any_mul`: the half-ray integrals of `H_a·G` agree on
  any two admissible rays (bounds `α_max`, `γ_max`, `ε_max`) when `G` is holomorphic with
  `|G| ≤ Be^{M|r|}` on the rays in between;
* `n77_q11_IV_hom_D`: `∫_{Γ_γ} H_a·D_N = ∫_{Γ_{γ_L, γ_R}} H_a·D_N` for `N|t| ≤ c₁ < π cos α_max`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N63

/-- **`D_N` at an arbitrary point** (v17 Lemma G): if every segment `[0, w + t(j − ½)]`,
`1 ≤ j ≤ N`, stays at distance `≥ d` from `iπ(2ℤ + 1)` and `N|t| ≤ c₁`, then
`|D_N(w)| ≤ exp(−(log 2 − L(d)c₁)N + L(d)c₁|w|/|t|)`. -/
theorem n77_q11_D_le {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {t : ℂ} (ht : t ≠ 0) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖t‖ ≤ c₁) {w : ℂ}
    (hw : ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
      d ≤ ‖(s : ℂ) * (w + t * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖) :
    ‖n43_D t w N‖ ≤
      Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) + n77_m9_L d * c₁ * (‖w‖ / ‖t‖)) := by
  have hL := (n77_m9_L_pos hd0 hd1).le
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hfac : ∀ j ∈ Finset.range N,
      ‖n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
        1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : ‖t * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
      rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) + 1 / 2 ≤ N := by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
        linarith
      nlinarith
    refine (n77_m9_lemmaG hd0 hd1 fun s hs m ↦ hw j hj s hs m).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by linarith)
  have hprod : ‖n43_D t w N‖ ≤ (1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁))) ^ N := by
    unfold n43_D
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ Finset.range N, 1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have e2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e : (1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁))) ^ N =
      Real.exp (-(Real.log 2) * N + N * (n77_m9_L d * (‖w‖ + c₁))) := by
    rw [e2, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  rw [e] at hprod
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  have hNw : N * ‖w‖ ≤ c₁ * (‖w‖ / ‖t‖) := by
    rw [mul_div_assoc', le_div_iff₀ htn]
    nlinarith [norm_nonneg w]
  nlinarith [mul_le_mul_of_nonneg_left hNw hL]

/-- **`D_N` is holomorphic** at a point `w₀` with `w₀ + t(j − ½) ∉ iπ(2ℤ + 1)`, `j ≤ N`. -/
theorem n77_q11_D_diff {t w₀ : ℂ} {N : ℕ} {d : ℝ} (hd0 : 0 < d)
    (hw : ∀ j < N, ∀ m : ℤ, d ≤ ‖w₀ + t * ((j : ℂ) + 1 - 1 / 2) - I * π * (2 * m + 1)‖) :
    DifferentiableAt ℂ (fun w ↦ n43_D t w N) w₀ := by
  unfold n43_D
  have : ∀ j ∈ Finset.range N, DifferentiableAt ℂ
      (fun w ↦ n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))) w₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    set ω := w₀ + t * ((j : ℂ) + 1 - 1 / 2)
    have hne : 1 + cexp (-ω) ≠ 0 := by
      intro h0
      have h1 : cexp (-ω) = cexp (π * I) := by
        rw [Complex.exp_pi_mul_I]; linear_combination h0
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      have := hw j hj (-n - 1)
      have e : ω - I * π * (2 * ((-n - 1 : ℤ) : ℂ) + 1) = 0 := by
        push_cast; linear_combination -hn
      rw [e, norm_zero] at this; linarith
    unfold n43_g
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) hne
  have h := DifferentiableAt.finsetProd (u := Finset.range N)
    (f := fun j w ↦ n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))) this
  convert h using 1
  ext w; simp [Finset.prod_apply]

/-- **Turning a half-ray of `H_a·G`** across a sector of width `≤ 80°` of admissible rays. -/
theorem n77_q11_rotate_half_mul {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm)
    (hC0 : 0 < C0) (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (hΔ : δ₂ - δ₁ ≤ n77_m9_deg 80)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) {G : ℂ → ℂ} {B M : ℝ}
    (hG : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤ B * Real.exp (M * |r|))
    (ε : ℝ) (hε1 : ε = 1 ∨ ε = -1) :
    IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
          G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨h84p, h84, h83p, h83, -, h150⟩ := id hP
  have h80 : n77_m9_deg 80 < π / 2 := by
    have := n77_m9_deg_lt (show (80 : ℤ) < 90 by norm_num); rwa [n77_m9_deg_90] at this
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hc80 : 0 < Real.cos (n77_m9_deg 80) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(n77_m9_deg_pos (show (0 : ℤ) < 80 by norm_num) (by norm_num)).1], h80⟩
  have hmid : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
      |arg x / 2 - δ| ≤ αm ∧ |arg x / 2 + δ| ≤ γm ∧
      min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂)) ≤ Real.sin (2 * δ) := by
    intro δ hd1 hd2
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    refine ⟨by linarith, ?_, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    · rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · exact n77_m9_sin_ge_min (by linarith) (by linarith) (by linarith) (by linarith)
  set smin := min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂))
  have hsmin : 0 < smin := by
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    exact lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  set q := π * ‖x‖ * smin
  have hq : 0 < q := by positivity
  set L := 2 * π * n77_m9_cm a + |M|
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hG δ₁ le_rfl h12 0).2
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set K := C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) * B *
    Real.exp ((L + 1) ^ 2 / (4 * q))
  have hK83 := n77_m9_cK_pos (γ := γm) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83⟩)
  have hray : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ,
      ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ) * G ((r : ℂ) * n62_s_eg x δ)‖ ≤
        K * Real.exp (-|r|) := by
    intro δ hd1 hd2 r
    obtain ⟨hδ, -, hα, hγ, hs⟩ := hmid δ hd1 hd2
    rw [norm_mul]
    have hH := n77_q10_H_gauss hP hC0 hΦ hx0 hxs hε hδ hα hγ a r
    have hGr := (hG δ hd1 hd2 r).2
    have h1 : -(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r| + M * |r| ≤
        -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖x‖ * Real.sin (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π * ‖x‖); linarith
      have hM : M * |r| ≤ |M| * |r| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg r)
      simp only [L]
      nlinarith [sq_nonneg r]
    have h2 := n77_m9_gauss_lin (L := L) (r := r) hq
    have h3 := Real.exp_le_exp.2 (h1.trans h2)
    rw [sub_eq_add_neg, Real.exp_add (_ / _), Real.exp_add] at h3
    calc _ ≤ (C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
          Real.exp (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|)) *
          (B * Real.exp (M * |r|)) := mul_le_mul hH hGr (norm_nonneg _) (by positivity)
      _ = C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) * B *
          (Real.exp (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|) *
            Real.exp (M * |r|)) := by ring
      _ ≤ C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) * B *
          (Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hdiff : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ a' : ℝ, 0 ≤ a' → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ (fun s ↦ n77_m9_H x a s * G s)
        (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂)) ∧
      ‖n77_m9_H x a (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂)) *
        G (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂))‖ ≤
        K * Real.exp (-(Real.cos (n77_m9_deg 80) * (a' + c))) := by
    intro ε hε a' ha c hc
    obtain ⟨γ', ρ', hg1, hg2, hρ', he⟩ := n77_m9_sector_pt (γ₁ := arg x / 2 + δ₁)
      (γ₂ := arg x / 2 + δ₂) (by linarith) (by linarith) ha hc
    set δ := γ' - arg x / 2
    have hd1 : δ₁ ≤ δ := by simp only [δ]; linarith
    have hd2 : δ ≤ δ₂ := by simp only [δ]; linarith
    obtain ⟨hδ, hδ', -, -, -⟩ := hmid δ hd1 hd2
    have hpt : (0 : ℂ) + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂) =
        ((ε * ρ' : ℝ) : ℂ) * n62_s_eg x δ := by
      rw [n77_m9_eg_eq, n77_m9_eg_eq, n77_m9_eg_eq,
        show arg x / 2 + δ = γ' by simp only [δ]; ring]
      have := congrArg (fun w ↦ (ε : ℂ) * w) he
      push_cast at this ⊢
      linear_combination this
    rw [hpt]
    refine ⟨(n77_m9_H_diffAt hslit hδ hδ' a _).mul (hG δ hd1 hd2 _).1,
      (hray δ hd1 hd2 _).trans ?_⟩
    have hK0 : 0 ≤ K := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
    have hcos : (a' + c) * Real.cos (n77_m9_deg 80) ≤ (a' + c) *
        Real.cos (arg x / 2 + δ₂ - (arg x / 2 + δ₁)) := by
      refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith) (by linarith)) (by linarith)
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
  exact ray_rotate_of_sector_bound_exp (f := fun s ↦ n77_m9_H x a s * G s)
    (fun a' ha c hc ↦ (hdiff ε hε1 a' ha c hc).1) hc80
    (C := K) (R₀ := 0) fun a' c ha hc _ ↦ (hdiff ε hε1 a' ha c hc).2

/-- **Turning a half-ray of `H_a·G`**, any two admissible rays. -/
theorem n77_q11_rotate_any_mul {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm)
    (hC0 : 0 < C0) (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h2 : 0 < δ₂) (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) {G : ℂ → ℂ} {B M : ℝ}
    (hG : ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm → ∀ r : ℝ,
      DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤ B * Real.exp (M * |r|))
    (ε : ℝ) (hε1 : ε = 1 ∨ ε = -1) :
    IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂) := by
  have key : ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → |arg x / 2 - d₁| ≤ αm →
      |arg x / 2 - d₂| ≤ αm → |arg x / 2 + d₁| ≤ γm → |arg x / 2 + d₂| ≤ γm →
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x d₁)) *
        G (0 + r * (ε * n62_s_eg x d₁)) * (ε * n62_s_eg x d₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x d₂)) *
        G (0 + r * (ε * n62_s_eg x d₂)) * (ε * n62_s_eg x d₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x d₁)) *
          G (0 + r * (ε * n62_s_eg x d₁)) * (ε * n62_s_eg x d₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x d₂)) *
          G (0 + r * (ε * n62_s_eg x d₂)) * (ε * n62_s_eg x d₂) := by
    intro d₁ d₂ hd1 h12 a1 a2 b1 b2
    have A1 := abs_le.1 a1; have A2 := abs_le.1 a2
    have B1 := abs_le.1 b1; have B2 := abs_le.1 b2
    have h80 : γm + γm ≤ 3 * n77_m9_deg 80 := by
      have := hP.2.2.2.1; unfold n77_m9_deg; have := Real.pi_pos; push_cast; nlinarith
    set e := (d₂ - d₁) / 3
    have he : e ≤ n77_m9_deg 80 := by simp only [e]; linarith
    have he0 : 0 ≤ e := by simp only [e]; linarith
    have mid : ∀ d : ℝ, d₁ ≤ d → d ≤ d₂ → 0 < d ∧ |arg x / 2 - d| ≤ αm ∧
        |arg x / 2 + d| ≤ γm := fun d h h' ↦
      ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have hG' : ∀ u v : ℝ, d₁ ≤ u → v ≤ d₂ → ∀ δ : ℝ, u ≤ δ → δ ≤ v → ∀ r : ℝ,
        DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
        ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤ B * Real.exp (M * |r|) := fun u v hu hv δ h h' r ↦ by
      obtain ⟨m0, ma, mb⟩ := mid δ (by linarith) (by linarith)
      exact hG δ m0 ma mb r
    obtain ⟨m1, m1a, m1b⟩ := mid (d₁ + e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨m2, m2a, m2b⟩ := mid (d₁ + 2 * e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨i1, -, s1⟩ := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε hd1
      (by linarith : d₁ ≤ d₁ + e) (by linarith) a1 m1a b1 m1b a
      (hG' d₁ (d₁ + e) le_rfl (by simp only [e]; linarith)) ε hε1
    obtain ⟨-, -, s2⟩ := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε m1
      (by linarith : d₁ + e ≤ d₁ + 2 * e) (by linarith) m1a m2a m1b m2b a
      (hG' (d₁ + e) (d₁ + 2 * e) (by linarith) (by simp only [e]; linarith)) ε hε1
    obtain ⟨-, i3, s3⟩ := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε m2
      (by simp only [e]; linarith : d₁ + 2 * e ≤ d₂) (by simp only [e]; linarith) m2a a2 m2b b2
      a (hG' (d₁ + 2 * e) d₂ (by linarith) le_rfl) ε hε1
    exact ⟨i1, i3, by rw [s1, s2, s3]⟩
  rcases le_total δ₁ δ₂ with h | h
  · obtain ⟨i1, -, s⟩ := key δ₁ δ₂ h1 h hα1 hα2 hγ1 hγ2
    exact ⟨i1, s⟩
  · obtain ⟨-, i1, s⟩ := key δ₂ δ₁ h2 h hα2 hα1 hγ2 hγ1
    exact ⟨i1, s.symm⟩

/-- `G(s) = D_N(its)` on an admissible ray with `|α| ≤ α_max`, `N|t| ≤ c₁`,
`d ≤ π cos α_max − c₁`: holomorphic, `|G| ≤ e^{−νN}·e^{L(d)c₁|r|}`. -/
lemma n77_q11_DN_ray {αm : ℝ} (hαm : αm < π / 2) {x : ℂ} (hx0 : x ≠ 0) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos αm - c₁) {δ : ℝ} (hα : |arg x / 2 - δ| ≤ αm) (r : ℝ) :
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        ((r : ℂ) * n62_s_eg x δ) ∧
      ‖n43_D (n62_s_t x) (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)) N‖ ≤
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
          Real.exp (n77_m9_L d * c₁ * |r|) := by
  have ht := n62_s_t_ne hx0
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 ht
  have hseg : ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤
      ‖(σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
        n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := fun j hj σ hσ m ↦
    hdc.trans (n77_q10_seg_dist hαm hα hN r hj hσ m)
  refine ⟨?_, ?_⟩
  · have hD := n77_q11_D_diff (t := n62_s_t x) (N := N) hd0 (w₀ := I * n62_s_t x *
      ((r : ℂ) * n62_s_eg x δ)) fun j hj m ↦ by
        have := hseg j hj 1 ⟨zero_le_one, le_rfl⟩ m
        simpa using this
    exact hD.comp _ (by fun_prop)
  · have h := n77_q11_D_le hd0 hd1 ht hN hseg
    have hw : ‖I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)‖ / ‖n62_s_t x‖ = |r| := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_mul, n77_m9_norm_eg, mul_one, norm_real,
        Real.norm_eq_abs]
      field_simp
    rw [hw] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]

/-- **`∫_{Γ_γ} H_a·D_N = ∫_{Γ_{γ_L, γ_R}} H_a·D_N`** for `N|t| ≤ c₁`, `d ≤ π cos α_max − c₁`. -/
theorem n77_q11_IV_hom_D {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℝ) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdc : d ≤ π * Real.cos αm - c₁) :
    n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  set G : ℂ → ℂ := fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N
  have hG : ∀ δ' : ℝ, 0 < δ' → |arg x / 2 - δ'| ≤ αm → |arg x / 2 + δ'| ≤ γm → ∀ r : ℝ,
      DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ') ∧ ‖G ((r : ℂ) * n62_s_eg x δ')‖ ≤
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
          Real.exp (n77_m9_L d * c₁ * |r|) := fun δ' _ hα _ r ↦
    n77_q11_DN_ray hP.2.1 hx0 hd0 hd1 hN hdc hα r
  obtain ⟨-, eR⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε hR1 h1 hR2 h2 hR3 h3 a hG 1
    (Or.inl rfl)
  obtain ⟨-, eL⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε hL1 h1 hL2 h2 hL3 h3 a hG (-1)
    (Or.inr rfl)
  obtain ⟨i1, -⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a hG 1
    (Or.inl rfl)
  obtain ⟨i2, -⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a hG (-1)
    (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eR eL i1 i2
  have Lδ := n63_e_line_integrable (f := fun s ↦ n77_m9_H x a s * G s) i1 i2
  have sδ := integral_line_eq_rays (f := fun s ↦ n77_m9_H x a s * G s) (g := 0) Lδ
  simp only [zero_add] at sδ eR eL
  rw [n77_q10_IV]
  simp only [G] at sδ eR eL ⊢
  rw [sδ, eR, eL]

end MockTheta.N77
