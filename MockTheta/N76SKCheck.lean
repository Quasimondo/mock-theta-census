module

public import MockTheta.N76SDefs
import Mathlib.Tactic

/-!
# v225 Lemma P285 (d): reduction of the statement (K) to segments

For `σ ∈ [σ_a, σ_b]` the sets `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` lie in the triangle `Q = n76_ss_Q σ_a s G`
(`n76_ss_cover`), and the points `u ∈ Ḡ″` with `ℓ_φ(u) ≤ ℓ₀` lie in the half-plane
`h(u) := σ_a·Re û − Im û ≤ c`, `c = ℓ₀·M`, `M ≥ (1 + σ_b²)^{1/2}`. The set
`A = {u ∈ Ḡ″ : f(u) ∈ Q}` is the image under the inverse `u(𝗌)` of v222 of the star-shaped set
`{𝗌 : 𝗌²/2 ∈ Q}` (`|Ξ| ≤ 0.46 < ρ′` on `Q`, and Lemma P285 (a)), so it is connected, and it
contains `x₀`, where `h = σ_a·π/3 > c`. So `A` misses the half-plane as soon as it misses its
boundary line `h = c` (`n76_ss_noQ`): a one-parameter statement, checked on segments of the line
in ball arithmetic (`n76_ss_segOK`; `f` by `n76_kk_fiA`). This replaces the grid of the text
(688 746 nodes × 9 826 values of `σ`) by five lines.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open QSeries.Ball QSeries.Ball.CBall MockTheta.N71 MockTheta.N75

/-! ### The connectedness argument -/

/-- The line `h(u) = σ_a(Re u + π/2) − Im u`. -/
def n76_ss_h (σa : ℝ) (u : ℂ) : ℝ := σa * (u.re + π / 2) - u.im

lemma n76_ss_h_cont (σa : ℝ) : Continuous (n76_ss_h σa) := by
  unfold n76_ss_h; fun_prop

/-- **Connectedness**: if `f` misses `Q` on the line `h = c` in `Ḡ″`, it misses `Q` on the whole
half-plane `h ≤ c` in `Ḡ″` (`c < σ_a·π/3 = h(x₀)`). -/
theorem n76_ss_noQ {σa s G : ℚ} {c : ℝ} (hG : (0 : ℝ) ≤ G) (hc : c < σa * (π / 3))
    (hL : ∀ u ∈ n76_kk_Gppc, n76_ss_h σa u = c → n71_fi u ∉ n76_ss_Q σa s G) :
    ∀ u ∈ n76_kk_Gppc, n71_fi u ∈ n76_ss_Q σa s G → c < n76_ss_h σa u := by
  set B := ball (0 : ℂ) (√(2 * n75_c2_rho)) with hB
  set T := {z ∈ B | z ^ 2 / 2 ∈ n76_ss_Q σa s G} with hT
  have hstar : StarConvex ℝ 0 T := by
    intro z hz a b ha hb hab
    obtain ⟨hzB, hzQ⟩ := hz
    have e : a • (0 : ℂ) + b • z = (b : ℂ) * z := by simp [Complex.real_smul]
    rw [e]
    have hb1 : b ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [hB, mem_ball_zero_iff] at hzB ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
      calc b * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ < _ := by rw [one_mul]; exact hzB
    · have := n76_ss_Q_smul hzQ (sq_nonneg b) (by nlinarith) hG
      convert this using 1; push_cast; ring
  have hTB : T ⊆ B := fun z hz ↦ hz.1
  have h0T : (0 : ℂ) ∈ T := by
    refine ⟨mem_ball_self n75_c2_sqrt_pos, ?_⟩
    have e : (0 : ℂ) ^ 2 / 2 = 0 := by simp
    rw [e]
    exact ⟨by simp, by simp, by simp, by simpa using hG, by norm_num⟩
  have hTpc : IsPreconnected T := (hstar.isPathConnected h0T).isConnected.isPreconnected
  have hApc : IsPreconnected (n75_c2_U '' T) :=
    hTpc.image _ (n75_c2_U_diff.continuousOn.mono hTB)
  have hx0 : n76_ss_h σa (n75_c2_U 0) = σa * (π / 3) := by
    rw [n75_c2_U_zero, n76_ss_h, n71_b_x0]; simp only [ofReal_re, ofReal_im]; ring
  intro u hu hfu
  by_contra hle
  push Not at hle
  -- `u ∈ A`
  have hn46 : ‖n71_fi u‖ ≤ 0.46 := hfu.2.2.2.2
  have huG : u ∈ n76_kk_Gpp := by
    by_contra hG'
    have := n76_kk_bdry285 hu hG'
    linarith
  set z := n75_c2_sg u with hz
  have hzB : z ∈ B := by
    rw [hB, mem_ball_zero_iff]
    have h1 := n75_c2_sg_norm u
    rw [← hz] at h1
    have h2 : ‖z‖ ^ 2 < √(2 * n75_c2_rho) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num [n75_c2_rho]), h1]; norm_num [n75_c2_rho]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by norm_num)).1 h2
  have huU : u = n75_c2_U z := (n76_lemP285_a.2.2.2.2.2.2 z hzB).2.2.2 u huG rfl
  have hzT : z ∈ T := by
    refine ⟨hzB, ?_⟩
    have := n75_c2_sg_sq u
    rw [← hz] at this
    rw [this]; convert hfu using 1; ring
  have huA : u ∈ n75_c2_U '' T := ⟨z, hzT, huU.symm⟩
  have hx0A : n75_c2_U 0 ∈ n75_c2_U '' T := ⟨0, h0T, rfl⟩
  have hivt := hApc.intermediate_value huA hx0A (n76_ss_h_cont σa).continuousOn
  obtain ⟨u', ⟨z', hz'T, rfl⟩, hu'⟩ := hivt ⟨hle, by rw [hx0]; exact hc.le⟩
  refine hL _ (n76_kk_Gpp_sub (n76_kk_U_Gpp hz'T.1)) hu' ?_
  rw [n75_c2_f_U hz'T.1]
  exact hz'T.2

/-! ### The check of a segment of the line -/

/-- `⌊(π/2)·S⌋ − 1` and `⌈(π/2)·S⌉ + 1` (bounds for `(π/2)·S`). -/
def n76_ss_hpLo : ℤ := 28976077832308491368
def n76_ss_hpHi : ℤ := 28976077832308491371

lemma n76_ss_hp_bounds : (n76_ss_hpLo : ℝ) ≤ π / 2 * S ∧ π / 2 * S ≤ n76_ss_hpHi := by
  obtain ⟨h1, h2, -, -⟩ := n71_c_re_im_bounds mem_pi
  have hS := S_pos
  simp only [piB, ofReal_re] at h1 h2
  rw [div_le_iff₀ hS] at h1
  rw [le_div_iff₀ hS] at h2
  simp only [n76_ss_hpLo, n76_ss_hpHi]
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-- The `Im u`-range (scaled by `S`) of the line `Im u = σ_a(Re u + π/2) − c` over
`t₀ ≤ S·Re u ≤ t₁`. -/
def n76_ss_y0 (σa c : ℚ) (t0 : ℤ) : ℤ := ⌊σa * (t0 + n76_ss_hpLo) - c * S⌋
def n76_ss_y1 (σa c : ℚ) (t1 : ℤ) : ℤ := ⌈σa * (t1 + n76_ss_hpHi) - c * S⌉

lemma n76_ss_y_spec {σa c : ℚ} (hσ : (0 : ℚ) ≤ σa) {t0 t1 : ℤ} {u : ℂ}
    (h0 : (t0 : ℝ) ≤ u.re * S) (h1 : u.re * S ≤ t1) (hu : n76_ss_h σa u = c) :
    (n76_ss_y0 σa c t0 : ℝ) ≤ u.im * S ∧ u.im * S ≤ n76_ss_y1 σa c t1 := by
  obtain ⟨p1, p2⟩ := n76_ss_hp_bounds
  have hσ' : (0 : ℝ) ≤ σa := by exact_mod_cast hσ
  have hS := S_pos
  rw [n76_ss_h] at hu
  have him : u.im * S = σa * (u.re * S + π / 2 * S) - c * S := by
    have : u.im = σa * (u.re + π / 2) - c := by linarith
    rw [this]; ring
  constructor
  · have e := Int.floor_le (σa * (t0 + n76_ss_hpLo) - c * S : ℚ)
    have e' : ((⌊σa * (t0 + n76_ss_hpLo) - c * S⌋ : ℤ) : ℝ) ≤
        ((σa * (t0 + n76_ss_hpLo) - c * S : ℚ) : ℝ) := by exact_mod_cast e
    push_cast at e'
    rw [n76_ss_y0, him]
    have := mul_le_mul_of_nonneg_left (add_le_add h0 p1) hσ'
    simp only [S] at *
    push_cast at *
    linarith
  · have e := Int.le_ceil (σa * (t1 + n76_ss_hpHi) - c * S : ℚ)
    have e' : ((σa * (t1 + n76_ss_hpHi) - c * S : ℚ) : ℝ) ≤
        ((⌈σa * (t1 + n76_ss_hpHi) - c * S⌉ : ℤ) : ℝ) := by exact_mod_cast e
    push_cast at e'
    rw [n76_ss_y1, him]
    have := mul_le_mul_of_nonneg_left (add_le_add h1 p2) hσ'
    simp only [S] at *
    push_cast at *
    linarith

/-- `⌊0.46·S⌋ + 1`. -/
def n76_ss_q46 : ℤ := 8485502273906393744

/-- The ball `y` misses `Q`: by one of `Re < 0`, `Im < 0`, `Im < s·Re`, `Re + σ_a·Im > G`,
`|·| > 0.46`. -/
def n76_ss_missQ (y : CBall) (σa s G : ℚ) : Bool :=
  decide ((y.re : ℚ) + y.rad < 0) || decide ((y.im : ℚ) + y.rad < 0) ||
    decide (0 < s * y.re - y.im - (s + 1) * y.rad) ||
    decide (G * S < y.re + σa * y.im - (1 + σa) * y.rad) ||
    absGe y n76_ss_q46

lemma n76_ss_missQ_spec {w : ℂ} {y : CBall} (hw : Mem w y) {σa s G : ℚ} (hσ : 0 ≤ σa)
    (hs : 0 ≤ s) (h : n76_ss_missQ y σa s G = true) : w ∉ n76_ss_Q σa s G := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  have hS := S_pos
  obtain ⟨r1, r2, i1, i2⟩ := n71_c_re_im_bounds hw
  push_cast at r1 r2 i1 i2
  have hσ' : (0 : ℝ) ≤ σa := by exact_mod_cast hσ
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hr0 : (0 : ℝ) ≤ y.rad := rad_nonneg hw
  rw [div_le_iff₀ hS] at r1 i1
  rw [le_div_iff₀ hS] at r2 i2
  simp only [n76_ss_missQ, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · have : ((y.re : ℚ) + y.rad : ℝ) < 0 := by exact_mod_cast h
    push_cast at this; nlinarith
  · have : ((y.im : ℚ) + y.rad : ℝ) < 0 := by exact_mod_cast h
    push_cast at this; nlinarith
  · have : (0 : ℝ) < ((s * y.re - y.im - (s + 1) * y.rad : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this
    have a := mul_le_mul_of_nonneg_left r2 hs'
    nlinarith
  · have : ((G * S : ℚ) : ℝ) < ((y.re + σa * y.im - (1 + σa) * y.rad : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    have a := mul_le_mul_of_nonneg_left i2 hσ'
    have b := mul_le_mul_of_nonneg_right h4 hS.le
    nlinarith
  · have := absGe_spec hw h
    simp only [n76_ss_q46, S] at this
    norm_num at this
    linarith

/-- The check of the segment `t₀ ≤ S·Re u ≤ t₁` of the line `h = c`. -/
def n76_ss_segOK (σa s G c : ℚ) (t0 t1 ρ : ℤ) (N : ℕ) : Bool :=
  n76_kk_rectOK t0 t1 (n76_ss_y0 σa c t0) (n76_ss_y1 σa c t1) &&
    (n76_kk_fiA (n76_kk_rect t0 t1 (n76_ss_y0 σa c t0) (n76_ss_y1 σa c t1)) ρ N).elim false
      fun y ↦ n76_ss_missQ y σa s G

lemma n76_ss_segOK_spec {σa s G c : ℚ} {t0 t1 ρ : ℤ} {N : ℕ}
    (h : n76_ss_segOK σa s G c t0 t1 ρ N = true) (hσ : 0 ≤ σa) (hs : 0 ≤ s) {u : ℂ}
    (hu : u ∈ n76_kk_Gppc) (hl : n76_ss_h σa u = c) (h0 : (t0 : ℝ) ≤ u.re * S)
    (h1 : u.re * S ≤ t1) : n71_fi u ∉ n76_ss_Q σa s G := by
  simp only [n76_ss_segOK, Bool.and_eq_true] at h
  obtain ⟨hr, hf⟩ := h
  obtain ⟨y0, y1⟩ := n76_ss_y_spec hσ h0 h1 hl
  have hm := n76_kk_mem_rect hr h0 h1 y0 y1
  obtain ⟨g1, g2, -, -⟩ := hu
  have hp := Real.pi_gt_d2
  cases hy : n76_kk_fiA (n76_kk_rect t0 t1 (n76_ss_y0 σa c t0) (n76_ss_y1 σa c t1)) ρ N with
  | none => rw [hy] at hf; cases hf
  | some y =>
    rw [hy] at hf
    exact n76_ss_missQ_spec (n76_kk_mem_fiA hm (by linarith) (by linarith) hy) hσ hs hf

/-! ### The chain of segments -/

/-- A cell: `(t₀, t₁, ρ, N)`. -/
abbrev n76_ss_Cell := ℤ × ℤ × ℤ × ℕ

/-- The line leaves `Ḡ″` at `S·Re u = t`: `t ≥ 0.75·S`, or `Im u > 1.2` beyond `t`. -/
def n76_ss_endOK (σa c : ℚ) (t : ℤ) : Bool :=
  decide (75 / 100 * (S : ℚ) ≤ t ∨ (12 / 10 + c) * S ≤ σa * (t + n76_ss_hpLo))

/-- The cells cover the line from `S·Re u = lo` to its exit from `Ḡ″`. -/
def n76_ss_chain (σa c : ℚ) : ℤ → List n76_ss_Cell → Bool
  | _, [] => false
  | lo, x :: xs => decide (x.1 ≤ lo) && (n76_ss_endOK σa c x.2.1 || n76_ss_chain σa c x.2.1 xs)

lemma n76_ss_endOK_spec {σa c : ℚ} (hσ : 0 < σa) {t : ℤ} (h : n76_ss_endOK σa c t = true)
    {u : ℂ} (hu : u ∈ n76_kk_Gppc) (hl : n76_ss_h σa u = c) : u.re * S ≤ t := by
  obtain ⟨-, g2, -, g4⟩ := hu
  have hS := S_pos
  simp only [n76_ss_endOK, decide_eq_true_eq] at h
  rcases h with h | h
  · have : ((75 / 100 * (S : ℚ) : ℚ) : ℝ) ≤ ((t : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; nlinarith
  · have : (((12 / 10 + c) * S : ℚ) : ℝ) ≤ ((σa * (t + n76_ss_hpLo) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    obtain ⟨p1, -⟩ := n76_ss_hp_bounds
    have hσ' : (0 : ℝ) < σa := by exact_mod_cast hσ
    rw [n76_ss_h] at hl
    by_contra hc; push Not at hc
    have a : (σa : ℝ) * (t + n76_ss_hpLo) < σa * (u.re * S + π / 2 * S) := by
      apply mul_lt_mul_of_pos_left _ hσ'; linarith
    have b : (σa : ℝ) * (u.re * S + π / 2 * S) = (u.im + c) * S := by
      have : (σa : ℝ) * (u.re + π / 2) = u.im + c := by linarith
      rw [← this]; ring
    nlinarith

lemma n76_ss_chain_spec {σa c : ℚ} (hσ : 0 < σa) : ∀ (L : List n76_ss_Cell) (lo : ℤ),
    n76_ss_chain σa c lo L = true → ∀ u ∈ n76_kk_Gppc, n76_ss_h σa u = c →
      (lo : ℝ) ≤ u.re * S → ∃ x ∈ L, (x.1 : ℝ) ≤ u.re * S ∧ u.re * S ≤ x.2.1 := by
  intro L
  induction L with
  | nil => intro lo h; simp [n76_ss_chain] at h
  | cons x xs ih =>
    intro lo h u hu hl hlo
    simp only [n76_ss_chain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hx, hr⟩ := h
    have hx' : (x.1 : ℝ) ≤ lo := by exact_mod_cast hx
    rcases le_total (u.re * S) x.2.1 with h2 | h2
    · exact ⟨x, List.mem_cons_self, by linarith, h2⟩
    · rcases hr with he | hc
      · exact ⟨x, List.mem_cons_self, by linarith, n76_ss_endOK_spec hσ he hu hl⟩
      · obtain ⟨y, hy, hh⟩ := ih _ hc u hu hl h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hh⟩

/-- `⌊−1.54·S⌋`. -/
def n76_ss_lo : ℤ := -28407985873512709489

/-- The check of one interval `[σ_a, σ_b]`: the data of the triangle, `M ≥ (1 + σ_b²)^{1/2}`, and
the cells along the line `h = 0.004·M`. -/
def n76_ss_ivOK (σa σb s G M : ℚ) (L : List n76_ss_Cell) : Bool :=
  n76_ss_qOK σa σb s G && decide (0 ≤ M ∧ 1 + σb ^ 2 ≤ M ^ 2 ∧ 0 ≤ G ∧ 4 / 1000 * M < σa) &&
    n76_ss_chain σa (4 / 1000 * M) n76_ss_lo L &&
    L.all fun x ↦ n76_ss_segOK σa s G (4 / 1000 * M) x.1 x.2.1 x.2.2.1 x.2.2.2

/-- **One interval of `σ`**: (K) for `σ ∈ [σ_a, σ_b]` from a successful check. -/
theorem n76_ss_ivOK_spec {σa σb s G M : ℚ} {L : List n76_ss_Cell}
    (h : n76_ss_ivOK σa σb s G M L = true) {σ : ℝ} (h1 : (σa : ℝ) ≤ σ) (h2 : σ ≤ σb)
    {u : ℂ} (hu : u ∈ n76_kk_Gppc) (hl : n76_ss_ell σ u ≤ 0.004) :
    n71_fi u ∉ n76_ss_Y1 σ ∪ n76_ss_Y2 σ := by
  simp only [n76_ss_ivOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hq, hM0, hM, hG, hMσ⟩, hch⟩, hall⟩ := h
  have hq' := hq
  simp only [n76_ss_qOK, decide_eq_true_eq] at hq'
  obtain ⟨p1, -, -, p4, -⟩ := hq'
  have hσa : (0 : ℚ) < σa := by linarith
  have hσa' : (0 : ℝ) < σa := by exact_mod_cast hσa
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hM' : (1 : ℝ) + σb ^ 2 ≤ M ^ 2 := by exact_mod_cast hM
  have hMσ' : ((4 / 1000 * M : ℚ) : ℝ) < σa := by exact_mod_cast hMσ
  have hp := Real.pi_gt_three
  have hc : ((4 / 1000 * M : ℚ) : ℝ) < σa * (π / 3) := by
    have : (σa : ℝ) ≤ σa * (π / 3) := by nlinarith
    linarith
  intro hY
  have hQ := n76_ss_cover hq h1 h2 hY
  have hline : ∀ v ∈ n76_kk_Gppc, n76_ss_h σa v = ((4 / 1000 * M : ℚ) : ℝ) →
      n71_fi v ∉ n76_ss_Q σa s G := by
    intro v hv hvl
    have hlo : (n76_ss_lo : ℝ) ≤ v.re * S := by
      have := hv.1
      simp only [n76_ss_lo, S]; push_cast; nlinarith
    obtain ⟨x, hx, hx1, hx2⟩ := n76_ss_chain_spec hσa L n76_ss_lo hch v hv hvl hlo
    exact n76_ss_segOK_spec (hall x hx) hσa.le p4 hv hvl hx1 hx2
  have hlt := n76_ss_noQ hG' hc hline u hu hQ
  -- but `h(u) ≤ 0.004·M`
  have hσ0 : 0 < σ := by linarith
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  rw [n76_ss_ell_eq, div_le_iff₀ hm] at hl
  have hre : 0 ≤ u.re + π / 2 := by have := hu.1; linarith [Real.pi_gt_d2]
  have hmM : √(1 + σ ^ 2) ≤ M := by
    rw [Real.sqrt_le_left hM0']; nlinarith [mul_le_mul h2 h2 hσ0.le (by linarith)]
  have : n76_ss_h σa u ≤ ((4 / 1000 * M : ℚ) : ℝ) := by
    rw [n76_ss_h]
    push_cast
    have a := mul_le_mul_of_nonneg_left h1 hre
    nlinarith
  linarith

end MockTheta.N76
