module

public import MockTheta.N76DT298
public import MockTheta.N50P358
public import MockTheta.N54SThm
public import MockTheta.N21M2
import Mathlib.Tactic

/-!
# v265 Corollary 132: `F` at an angle

Notation: `x = |x|e^{iε}`, `z = e^{2πia}`, `P = N33.n33_P x`, `I(u) = n29_FI (π/18) x u`,
`J(u) = n29_FJ (π/18) x u`, `G = −i·P·e^{−πia}·I((a−1)/b)`, `K = i·P·e^{−πia}·I(a/b)`,
`p = n21_p x`, `T = e^{πi(2a−1)/x}`, `γ = n45_gamma`.

* `n76_compact_margin`: a positive continuous margin on a compact set is uniformly positive;
* `n76_cor132_one`, `n76_cor132_two`, `n76_cor132_K`: the three statements of Corollary 132;
* `n76_cor132` (tagged): v265 Corollary 132.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N54

/-- A margin that is positive at every point of a compact set (for a suitable parameter) is
bounded below by a positive constant there. -/
lemma n76_compact_margin {S : Set (ℝ × ℝ)} (hS : IsCompact S) (g : ℝ × ℝ → ℝ → ℝ)
    (hg : ∀ θ, Continuous fun p ↦ g p θ) (h : ∀ p ∈ S, ∃ θ, 0 < g p θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ S, ∃ θ, η ≤ g p θ := by
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun i : ℝ × ℕ ↦ {p | 1 / ((i.2 : ℝ) + 1) < g p i.1})
    (fun i ↦ isOpen_lt continuous_const (hg i.1)) (by
      intro p hp
      obtain ⟨θ, hθ⟩ := h p hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hθ
      exact mem_iUnion.2 ⟨(θ, n), hn⟩)
  refine ⟨1 / ((t.sup Prod.snd : ℕ) + 1 : ℝ), by positivity, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
  refine ⟨i.1, le_trans ?_ (le_of_lt hpi)⟩
  have : i.2 ≤ t.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
  gcongr

lemma n76_gamma_pos : 0 < n45_gamma := by
  unfold n45_gamma; have := Real.log_pos one_lt_two; positivity

lemma n76_gamma_lt : n45_gamma < 1 / 8 := by
  unfold n45_gamma
  rw [div_lt_iff₀ (by positivity)]
  have := Real.log_two_lt_d9
  have := Real.pi_gt_three
  nlinarith

/-- `arctan y < θ < π/2` gives `y·cos θ < sin θ`. -/
lemma n76_arctan_lt {y θ : ℝ} (hθ : θ < π / 2) (h : Real.arctan y < θ) :
    y * Real.cos θ < Real.sin θ := by
  have h0 := Real.neg_pi_div_two_lt_arctan y
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two h0 hθ h
  rwa [Real.tan_arctan, Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at h1

/-- `−π/2 < θ < arctan y` gives `sin θ < y·cos θ`. -/
lemma n76_lt_arctan {y θ : ℝ} (hθ : -(π / 2) < θ) (h : θ < Real.arctan y) :
    Real.sin θ < y * Real.cos θ := by
  have h0 := Real.arctan_lt_pi_div_two y
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ, by linarith⟩
  have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two hθ h0 h
  rwa [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_iff₀ hc] at h1

/-- `arctan((1 + a)/γ) > 60°` for `a > 0`. -/
lemma n76_arctan_big {a : ℝ} (ha : 0 < a) : π / 3 < Real.arctan ((1 + a) / n45_gamma) := by
  have hpi := Real.pi_pos
  have hg := n76_gamma_pos
  have hg8 := n76_gamma_lt
  rw [← Real.arctan_tan (x := π / 3) (by linarith) (by linarith), Real.tan_pi_div_three]
  apply Real.arctan_strictMono
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hg]
  nlinarith

/-- The margin of Theorem 298 (a) at `p = (a, ε)` and `θ_s`. -/
def n76_g1 (p : ℝ × ℝ) (θs : ℝ) : ℝ :=
  min (min (n45_gamma * Real.sin θs - p.1 * Real.cos θs)
    ((1 + p.1) * Real.cos θs - n45_gamma * Real.sin θs))
    (min (θs - p.2) (min (p.2 + π / 4 - θs) (17 * π / 36 - θs)))

/-- The margin of Theorem 298 (b) at `p = (a, ε)` and `θ_s`. -/
def n76_g2 (p : ℝ × ℝ) (θs : ℝ) : ℝ :=
  min (min (p.1 * Real.cos θs - n45_gamma * Real.sin θs) (n45_gamma * Real.sin θs))
    (min (θs - p.2) (min (p.2 + π / 4 - θs) (17 * π / 36 - θs)))

lemma n76_g1_cont (θs : ℝ) : Continuous fun p : ℝ × ℝ ↦ n76_g1 p θs := by
  unfold n76_g1; fun_prop

lemma n76_g2_cont (θs : ℝ) : Continuous fun p : ℝ × ℝ ↦ n76_g2 p θs := by
  unfold n76_g2; fun_prop

lemma n76_g1_pos {a ε : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3)
    (h : Real.arctan (a / n45_gamma) < min (ε + π / 4) (17 * π / 36)) :
    ∃ θs, 0 < n76_g1 (a, ε) θs := by
  have hpi := Real.pi_pos
  have hg := n76_gamma_pos
  have hbig := n76_arctan_big ha
  have hlt : Real.arctan (a / n45_gamma) < Real.arctan ((1 + a) / n45_gamma) :=
    Real.arctan_strictMono (by gcongr; linarith)
  set lo := max ε (Real.arctan (a / n45_gamma))
  set hi := min (min (ε + π / 4) (17 * π / 36)) (Real.arctan ((1 + a) / n45_gamma))
  have hlohi : lo < hi := by
    refine max_lt (lt_min (lt_min (by linarith) (by linarith)) (by linarith)) (lt_min h hlt)
  refine ⟨(lo + hi) / 2, ?_⟩
  have h1 : lo < (lo + hi) / 2 := by linarith
  have h2 : (lo + hi) / 2 < hi := by linarith
  have hlo1 : ε < (lo + hi) / 2 := lt_of_le_of_lt (le_max_left _ _) h1
  have hlo2 : Real.arctan (a / n45_gamma) < (lo + hi) / 2 := lt_of_le_of_lt (le_max_right _ _) h1
  have hhi1 : (lo + hi) / 2 < ε + π / 4 := lt_of_lt_of_le h2 ((min_le_left _ _).trans
    (min_le_left _ _))
  have hhi2 : (lo + hi) / 2 < 17 * π / 36 := lt_of_lt_of_le h2 ((min_le_left _ _).trans
    (min_le_right _ _))
  have hhi3 : (lo + hi) / 2 < Real.arctan ((1 + a) / n45_gamma) :=
    lt_of_lt_of_le h2 (min_le_right _ _)
  have e1 := n76_arctan_lt (by linarith) hlo2
  have e2 := n76_lt_arctan (by linarith) hhi3
  rw [div_mul_eq_mul_div, div_lt_iff₀ hg] at e1
  rw [div_mul_eq_mul_div, lt_div_iff₀ hg] at e2
  unfold n76_g1
  simp only [lt_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

lemma n76_g2_pos {a ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3)
    (h : ε < Real.arctan (a / n45_gamma)) :
    ∃ θs, 0 < n76_g2 (a, ε) θs := by
  have hpi := Real.pi_pos
  have hg := n76_gamma_pos
  set hi := min (Real.arctan (a / n45_gamma)) (min (ε + π / 4) (17 * π / 36))
  have hlohi : ε < hi := lt_min h (lt_min (by linarith) (by linarith))
  refine ⟨(ε + hi) / 2, ?_⟩
  have h2 : (ε + hi) / 2 < hi := by linarith
  have hhi1 : (ε + hi) / 2 < Real.arctan (a / n45_gamma) := lt_of_lt_of_le h2 (min_le_left _ _)
  have hhi2 : (ε + hi) / 2 < ε + π / 4 :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have hhi3 : (ε + hi) / 2 < 17 * π / 36 :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  have e2 := n76_lt_arctan (by linarith) hhi1
  rw [div_mul_eq_mul_div, lt_div_iff₀ hg] at e2
  have hs : 0 < Real.sin ((ε + hi) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold n76_g2
  simp only [lt_min_iff]
  refine ⟨⟨by linarith, by positivity⟩, by linarith, by linarith, by linarith⟩

/-- The facts at `x` with `ε₀ ≤ arg x ≤ 60°`, `|x| ≤ sin(min(ε₀, 1))`. -/
lemma n76_angle_facts {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x : ℂ} (hx0 : x ≠ 0) (h0 : ε₀ ≤ arg x)
    (h1 : arg x ≤ π / 3) (hx : ‖x‖ ≤ Real.sin (min ε₀ 1)) :
    0 < x.im ∧ ‖x‖ ≤ Real.sin (arg x) ∧ π / 18 < π / 2 - arg (z9_b x) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.sin_arg, lt_div_iff₀ hn, zero_mul] at hs; exact hs
  · refine hx.trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ (by linarith)
      ((min_le_left _ _).trans h0))
    have : 0 < min ε₀ 1 := lt_min hε₀ one_pos
    linarith
  · rw [n54_s_arg_b hx0]; linarith

lemma n76_FI_upper {x : ℂ} (hx : 0 < x.im) (δ : ℝ) (u : ℂ) : n29_FI δ x u = n21_I x δ u := by
  rw [n29_FI, if_pos hx]

lemma n76_FJ_upper {x : ℂ} (hx : 0 < x.im) (δ : ℝ) (u : ℂ) : n29_FJ δ x u = n21_J x δ u := by
  rw [n29_FJ, if_pos hx]

lemma n76_exp_pi_le : Real.exp (-π) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.add_one_le_exp π
  have := Real.pi_gt_three
  norm_num; linarith

/-- **Corollary 132 (1).** -/
theorem n76_cor132_one {ε₀ : ℝ} (hε₀ : 0 < ε₀) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hSa : ∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      Real.arctan (p.1 / n45_gamma) < min (p.2 + π / 4) (17 * π / 36)) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ∃ δ₁ δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          -(I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x)) *
            (1 + δ₁) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  obtain ⟨η, hη, hmar⟩ := n76_compact_margin hS n76_g1 n76_g1_cont (fun p hp ↦ by
    obtain ⟨h1, -, h3, h4, h5⟩ := hSa p hp
    exact n76_g1_pos h1 (by linarith) h4 h5)
  obtain ⟨C, x₀', hC, hx₀', h298⟩ := n76_thm298 hη
  have hs0 : 0 < Real.sin (min ε₀ 1) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos) ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨C, min x₀' (Real.sin (min ε₀ 1)), hC, lt_min hx₀' hs0, ?_⟩
  intro a x haS hx0 hx
  obtain ⟨ha0, ha1, hε0, hε1, -⟩ := hSa _ haS
  change ε₀ ≤ arg x at hε0
  change arg x ≤ π / 3 at hε1
  obtain ⟨hxi, hsmall, hδb⟩ := n76_angle_facts hε₀ hx0 hε0 hε1 (hx.trans (min_le_right _ _))
  obtain ⟨θs, hθs⟩ := hmar _ haS
  simp only [n76_g1, le_min_iff] at hθs
  obtain ⟨⟨c1, c2⟩, c3, c4, c5⟩ := hθs
  have h := (h298 x hx0 (hx.trans (min_le_left _ _)) (by linarith) hε1 (θs - arg x)
    (by linarith) (by linarith) (by linarith) a ha0 ha1.le).1
  rw [show θs - arg x + arg x = θs by ring] at h
  have hK := h c1 c2
  obtain ⟨hP358, δ₁, δ₂, hF, hδ₁, hδ₂, hpT⟩ :=
    MockTheta.N50.n50_lemmaP358 hxi ha0 ha1 hsmall (by positivity : (0 : ℝ) < π / 18) hδb
  have hP : n21_P x = n33_P x := n21_m_P hxi
  have hep := hP358.2.1
  refine ⟨δ₁, n21_p x * cexp (π * I * (2 * a - 1) / x) * (1 + δ₂),
    I * n33_P x * cexp (-(π * I * a)) *
      (n29_FJ (π / 18) x (a / z9_b x) - n29_FI (π / 18) x (a / z9_b x)) -
      1 / (1 - 2 * cexp (2 * π * I * a)), ?_, hδ₁, ?_, hK⟩
  · rw [hF, hP, n76_FI_upper hxi, n76_FI_upper hxi, n76_FJ_upper hxi]
    ring
  · rw [norm_mul, hpT]
    have h1 : ‖1 + δ₂‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      have := n76_exp_pi_le
      rw [norm_one]; linarith
    calc Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) * ‖1 + δ₂‖ ≤
        Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) * 2 := by gcongr
      _ = _ := by ring

/-- **Corollary 132 (2).** -/
theorem n76_cor132_two {ε₀ : ℝ} (hε₀ : 0 < ε₀) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hSa : ∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      p.2 < Real.arctan (p.1 / n45_gamma)) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ∃ δ₁ δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          -(I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x)) *
            (1 + δ₁) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
          Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  obtain ⟨η, hη, hmar⟩ := n76_compact_margin hS n76_g2 n76_g2_cont (fun p hp ↦ by
    obtain ⟨-, -, h3, h4, h5⟩ := hSa p hp
    exact n76_g2_pos (by linarith) h4 h5)
  obtain ⟨C, x₀', hC, hx₀', h298⟩ := n76_thm298 hη
  have hs0 : 0 < Real.sin (min ε₀ 1) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos) ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨C, min x₀' (Real.sin (min ε₀ 1)), hC, lt_min hx₀' hs0, ?_⟩
  intro a x haS hx0 hx
  obtain ⟨ha0, ha1, hε0, hε1, -⟩ := hSa _ haS
  change ε₀ ≤ arg x at hε0
  change arg x ≤ π / 3 at hε1
  obtain ⟨hxi, hsmall, hδb⟩ := n76_angle_facts hε₀ hx0 hε0 hε1 (hx.trans (min_le_right _ _))
  obtain ⟨θs, hθs⟩ := hmar _ haS
  simp only [n76_g2, le_min_iff] at hθs
  obtain ⟨⟨c1, c2⟩, c3, c4, c5⟩ := hθs
  have h := (h298 x hx0 (hx.trans (min_le_left _ _)) (by linarith) hε1 (θs - arg x)
    (by linarith) (by linarith) (by linarith) a ha0 ha1.le).2
  rw [show θs - arg x + arg x = θs by ring] at h
  have hK := h c1 c2
  obtain ⟨-, δ₁, δ₂, hF, hδ₁, hδ₂, hpT⟩ :=
    MockTheta.N50.n50_lemmaP358 hxi ha0 ha1 hsmall (by positivity : (0 : ℝ) < π / 18) hδb
  have hP : n21_P x = n33_P x := n21_m_P hxi
  refine ⟨δ₁, δ₂, I * n33_P x * cexp (-(π * I * a)) * n29_FJ (π / 18) x (a / z9_b x) -
      1 / (1 - 2 * cexp (2 * π * I * a)), ?_, hδ₁, hδ₂, hpT, hK⟩
  rw [hF, hP, n76_FI_upper hxi, n76_FI_upper hxi, n76_FJ_upper hxi]
  ring

/-- **Corollary 132, the formula for `K`** (v26 Theorem 7′): for fixed `a` and the root `W`,
`K = T_ker·(1 + O(t))` uniformly on `0 ≤ arg x ≤ 60°`. -/
theorem n76_cor132_K {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) -
          I * n33_P x * cexp (-(π * I * a)) * n54_s_M a W x‖ ≤
        C * ‖x‖ * ‖I * n33_P x * cexp (-(π * I * a)) * n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h7⟩ := n54_s_thm7 ha0 ha1 hW hWi (δ := π / 18) (by positivity)
    (by linarith)
  refine ⟨C, x₁, hx₁, fun x hx0 hx h0 h1 ↦ ?_⟩
  have h := h7 x hx0 hx h0 h1
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) *
      (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
      cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
        Li2c (-cexp (Complex.log W))) / (-2 * π * I * x)) := by
    simp only [n54_s_M, N51.n51_dV]
  rw [← hM] at h
  rw [← mul_sub, norm_mul, norm_mul (I * n33_P x * cexp (-(π * I * a)))]
  calc ‖I * n33_P x * cexp (-(π * I * a))‖ * ‖n29_FI (π / 18) x (a / z9_b x) - n54_s_M a W x‖ ≤
      ‖I * n33_P x * cexp (-(π * I * a))‖ * (C * ‖x‖ * ‖n54_s_M a W x‖) := by gcongr
    _ = _ := by ring

/-- **v265 Corollary 132.** Let `0 < ε₀ ≤ ε ≤ 60°`, `G := −i·P·e^{−πia}·I((a−1)/b)`,
`K := i·P·e^{−πia}·I(a/b)`. (1) On every compact set of pairs `(a, ε)`, `0 < a < 1`, with
`arctan(a/γ) < min(ε + 45°, 85°)`: `F(z; q) = G(1 + δ₁) + K(1 + δ₃) + 1/(1 − 2z) + O(|x|)`,
`|δ₁| ≤ 2e^{−π sin ε/|x|}`, `|δ₃| ≤ 2e^{−2π(1−a) sin ε/|x|}`. (2) On every compact set of pairs
with `arctan(a/γ) > ε`: `F(z; q) = G(1 + δ₁) + pT·K(1 + δ₂) + 1/(1 − 2z) + O(|x|)`,
`|δ₂| ≤ 2e^{−π sin ε/|x|}`, `|pT| = e^{−2π(1−a) sin ε/|x|}`. In both, `K = T_ker·(1 + O(t))`
with `T_ker = i·P·e^{−πia}·(2πb)^{−1}·(2πt(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V_a(w₁)/t}`.

Scope: `F = n21_F (qOf x)`, `z = e^{2πia}`, `P = N33.n33_P x`, `I = n29_FI (π/18) x` (the state
integral of Theorem Z for `Im x > 0`), `p = n21_p x`, `T = e^{πi(2a−1)/x}`, `x` with
`arg x = ε`; a compact set is a compact `S ⊆ ℝ × ℝ` of pairs `(a, ε)`; `T_ker` is
`i·P·e^{−πia}·N54.n54_s_M a W x` for a fixed `a` and a root `W` of `W² + W = e^{−2πia}` with
`Im W < 0` (the constant depends on `a`, as in v26 Theorem 7′, on the sector `0 ≤ ε ≤ 60°`).
[formalises: v265 Corollary 132] -/
theorem n76_cor132 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      Real.arctan (p.1 / n45_gamma) < min (p.2 + π / 4) (17 * π / 36)) →
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ∃ δ₁ δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          -(I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x)) *
            (1 + δ₁) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
    (∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      p.2 < Real.arctan (p.1 / n45_gamma)) →
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ∃ δ₁ δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          -(I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x)) *
            (1 + δ₁) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
          Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
    (∀ a : ℝ, ∀ W : ℂ, 0 < a → a < 1 → W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) -
          I * n33_P x * cexp (-(π * I * a)) * n54_s_M a W x‖ ≤
        C * ‖x‖ * ‖I * n33_P x * cexp (-(π * I * a)) * n54_s_M a W x‖) :=
  ⟨fun _ hS hSa ↦ n76_cor132_one hε₀ hS hSa, fun _ hS hSa ↦ n76_cor132_two hε₀ hS hSa,
    fun _ _ ha0 ha1 hW hWi ↦ n76_cor132_K ha0 ha1 hW hWi⟩

end MockTheta.N76
