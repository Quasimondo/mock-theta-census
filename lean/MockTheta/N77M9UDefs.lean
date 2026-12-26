module

public import MockTheta.N62SProp2
import Mathlib.Tactic

/-!
# The continuation `Ψ` of `1/Φ_b` and its functional equation for every `Re x > 0`

`MockTheta.N62SPsi` proves the functional equation `Ψ(y − ib)·(1 + e^{2πby − πix}) = Ψ(y)` for
`0 < Re x < 1`. Here the restriction `Re x < 1` is removed:

* `n77_m9_uT_eq`: `T_M(w) = T_{N(w)}(w)` for every integer `M` with `|Im w − 2πM| < π(1 + Re x)`,
  by stepping `T_{K+1} = T_K` (`N29.n29_T_succ`) through the admissible integers between;
* `n77_m9_uPsi_shift`, `n77_m9_uPsi_shift_iter`: the functional equation, as in `MockTheta.N62SPsi`;
* `n77_m9_cc x = min(½, Re(1/x)/2)`, `n77_m9_uPsi = n29_Psi x (n77_m9_cc x)` (admissible for every
  `Re x > 0`), and the functions `n77_m9_uf`, `n77_m9_ures`, `n77_m9_uH`, `n77_m9_uH0` of
  `MockTheta.N62SDefs`, `MockTheta.N62SShift` with `uPsi` in place of `n62_s_Psi`;
* `n77_m9_uPsi_half`: `P·b·Ψ(−ib/2) = e^{t/8}/2`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  QSeries.Analytic

variable {x : ℂ}

/-- `T_{K+1} = T_K` when `K` and `K + 1` are both admissible. -/
lemma n77_m9_uT_step {c : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    {w : ℂ} {K : ℤ} (h1 : |w.im - 2 * π * K| < π * (1 + x.re))
    (h2 : |w.im - 2 * π * (K + 1 : ℤ)| < π * (1 + x.re)) :
    n29_T x c w (K + 1) = n29_T x c w K := by
  refine n29_T_succ hx hc hc1 hcx ?_
  push_cast at h2
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> nlinarith

/-- **`T_M = T_{N(w)}`** for every admissible `M` (any `Re x > 0`). -/
theorem n77_m9_uT_eq {c : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {w : ℂ} {M : ℤ} (hM : |w.im - 2 * π * M| < π * (1 + x.re)) :
    n29_T x c w M = n29_T x c w (n29_N w) := by
  have hpi := Real.pi_pos
  obtain ⟨hN1, hN2⟩ := n29_N_spec w
  set N := n29_N w
  have hR : 0 < x.re := hx
  have up : ∀ k : ℕ, |w.im - 2 * π * ((N + k : ℤ) : ℝ)| < π * (1 + x.re) →
      n29_T x c w (N + k) = n29_T x c w N := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have hk' : |w.im - 2 * π * ((N + k : ℤ) : ℝ)| < π * (1 + x.re) := by
        rw [abs_lt] at hk ⊢; push_cast at hk ⊢
        constructor <;> nlinarith [abs_lt.1 (show |w.im - 2 * π * N| < π * (1 + x.re) by
          rw [abs_lt]; constructor <;> nlinarith)]
      rw [show N + ((k + 1 : ℕ) : ℤ) = (N + k) + 1 by push_cast; ring,
        n77_m9_uT_step hx hc hc1 hcx hk' (by
          rw [show N + (k : ℤ) + 1 = N + ((k + 1 : ℕ) : ℤ) by push_cast; ring]; exact hk)]
      exact ih hk'
  have down : ∀ k : ℕ, |w.im - 2 * π * ((N - k : ℤ) : ℝ)| < π * (1 + x.re) →
      n29_T x c w (N - k) = n29_T x c w N := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have hk' : |w.im - 2 * π * ((N - k : ℤ) : ℝ)| < π * (1 + x.re) := by
        rw [abs_lt] at hk ⊢; push_cast at hk ⊢
        constructor <;> nlinarith [abs_lt.1 (show |w.im - 2 * π * N| < π * (1 + x.re) by
          rw [abs_lt]; constructor <;> nlinarith)]
      have e : N - ((k + 1 : ℕ) : ℤ) + 1 = N - k := by push_cast; ring
      rw [← ih hk', ← e]
      exact (n77_m9_uT_step hx hc hc1 hcx hk (by rw [e]; exact hk')).symm
  rcases le_total N M with hNM | hMN
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hNM)
    have hM' : M = N + k := by omega
    subst hM'; exact up k hM
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hMN)
    have hM' : M = N - k := by omega
    subst hM'; exact down k hM

lemma n77_m9_uw_sub (hx : 0 < x.re) (y : ℂ) :
    n29_w x (y - I * z9_b x) = n29_w x y - 2 * π * I * x := by
  have hb2 := n29_b_sq hx
  unfold n29_w
  linear_combination (-2 * π * I) * hb2

/-- The functional equation where the strip condition holds strictly. -/
lemma n77_m9_uPsi_shift_strict {c : ℝ} (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} {M : ℤ}
    (hM : |(n29_w x y - π * I * x).im - 2 * π * M| < π) :
    n29_Psi x c (y - I * z9_b x) * (1 + cexp (n29_w x y - π * I * x)) = n29_Psi x c y := by
  have hpi := Real.pi_pos
  set w := n29_w x y
  have hw' : |(w - π * I * x - 2 * π * I * M).im| < π := by
    simpa [mul_im, sub_im] using hM
  have hs := fadInt_exp_shift_x (w := w - π * I * x - 2 * π * I * M) hx hc hc1 hcx hw'
  have e1 : w - π * I * x - 2 * π * I * M - π * I * x = (w - 2 * π * I * x) - 2 * π * I * M := by
    ring
  have e2 : w - π * I * x - 2 * π * I * M + π * I * x = w - 2 * π * I * M := by ring
  have e3 : cexp (w - π * I * x - 2 * π * I * M) = cexp (w - π * I * x) := by
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-M, by push_cast; ring⟩
  rw [e1, e2, e3] at hs
  have hre : (w - π * I * x).im = w.im - π * x.re := by simp [mul_im]
  rw [hre, abs_lt] at hM
  have hM1 : |(w - 2 * π * I * x).im - 2 * π * M| < π * (1 + x.re) := by
    rw [show (w - 2 * π * I * x).im = w.im - 2 * π * x.re by simp [mul_im], abs_lt]
    constructor <;> nlinarith
  have hM2 : |w.im - 2 * π * M| < π * (1 + x.re) := by
    rw [abs_lt]; constructor <;> nlinarith
  rw [n29_Psi, n29_Psi, n77_m9_uw_sub hx, ← n77_m9_uT_eq hx hc hc1 hcx hM1,
    ← n77_m9_uT_eq hx hc hc1 hcx hM2, n29_T, n29_T]
  have hP : n29_P x (w - 2 * π * I * x) M = n29_P x w M := by
    have hx0 : x ≠ 0 := n29_ne_zero_of_re hx
    have hf : ∀ j : ℤ, n29_f x (w - 2 * π * I * x) j = n29_f x w j := fun j ↦ by
      unfold n29_f
      congr 1
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by field_simp; push_cast; ring⟩
    unfold n29_P
    simp only [hf]
  rw [hP, Complex.exp_neg, Complex.exp_neg, hs]
  have h0 : cexp (fadInt x (w - 2 * π * I * M) c) ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 + cexp (w - π * I * x) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hs; exact Complex.exp_ne_zero _ hs
  field_simp

lemma n77_m9_uw_path (hx : 0 < x.re) (y : ℂ) (s : ℝ) :
    n29_w x (y + s * (I / z9_b x)) = n29_w x y + 2 * π * I * s := by
  have hb := n29_b_ne hx
  unfold n29_w
  field_simp

/-- **The functional equation in the direction `b`**: `Ψ(y − ib)·(1 + e^{2πby − πix}) = Ψ(y)`
at every `y` such that neither `y` nor `y − ib` is a pole of `Ψ`. -/
theorem n77_m9_uPsi_shift {c : ℝ} (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} (hg : n29_good x y)
    (hg' : n29_good x (y - I * z9_b x)) :
    n29_Psi x c (y - I * z9_b x) * (1 + cexp (n29_w x y - π * I * x)) = n29_Psi x c y := by
  have hpi := Real.pi_pos
  set a := (n29_w x y - π * I * x).im
  set k : ℤ := ⌊a / (2 * π) + 1 / 2⌋
  have hk1 := Int.floor_le (a / (2 * π) + 1 / 2)
  have hk2 := Int.lt_floor_add_one (a / (2 * π) + 1 / 2)
  have ea : a = 2 * π * (a / (2 * π)) := by field_simp
  have hlo : -π ≤ a - 2 * π * k := by nlinarith
  have hhi : a - 2 * π * k < π := by nlinarith
  set d : ℝ := (π - (a - 2 * π * k)) / (2 * π)
  have hd : 0 < d := by unfold d; apply div_pos <;> linarith
  -- the path `z(s) = y + s·(i/b)`
  set z : ℝ → ℂ := fun s ↦ y + s * (I / z9_b x)
  have hz : Continuous z := by fun_prop
  have hz0 : z 0 = y := by simp [z]
  set F₁ : ℂ → ℂ := fun v ↦ n29_Psi x c (v - I * z9_b x) * (1 + cexp (n29_w x v - π * I * x))
  set F₂ : ℂ → ℂ := fun v ↦ n29_Psi x c v
  have hF₁ : ContinuousAt F₁ y := by
    have h1 := (n29_continuousAt_Psi hx hc hc1 hcx hg').comp
      (f := fun v : ℂ ↦ (x, v - I * z9_b x)) (x := y) (by fun_prop)
    have h2 : ContinuousAt (fun v ↦ 1 + cexp (n29_w x v - π * I * x)) y := by
      unfold n29_w; fun_prop
    exact h1.mul h2
  have hF₂ : ContinuousAt F₂ y :=
    (n29_continuousAt_Psi hx hc hc1 hcx hg).comp (f := fun v : ℂ ↦ (x, v)) (x := y)
      (by fun_prop)
  have t1 : Tendsto (fun s ↦ F₁ (z s)) (𝓝[>] (0 : ℝ)) (𝓝 (F₁ y)) := by
    rw [← hz0]; exact (hF₁.comp_of_eq hz.continuousAt hz0).tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun s ↦ F₂ (z s)) (𝓝[>] (0 : ℝ)) (𝓝 (F₂ y)) := by
    rw [← hz0]; exact (hF₂.comp_of_eq hz.continuousAt hz0).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), F₁ (z s) = F₂ (z s) := by
    filter_upwards [Ioo_mem_nhdsGT hd] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    refine n77_m9_uPsi_shift_strict hx hc hc1 hcx (M := k) ?_
    have e : (n29_w x (z s) - π * I * x).im = a + 2 * π * s := by
      simp only [z, n77_m9_uw_path hx, a]; simp; ring
    rw [e, abs_lt]
    have : s * (2 * π) < π - (a - 2 * π * k) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hs1; linarith
    constructor <;> nlinarith
  exact tendsto_nhds_unique (t1.congr' hev) t2

/-- The functional equation iterated: `Ψ(y − iNb)·Π_{j<N}(1 + e^{2πby − πix(2j+1)}) = Ψ(y)`
when no `y − ijb`, `0 ≤ j ≤ N`, is a pole. -/
theorem n77_m9_uPsi_shift_iter {c : ℝ} (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} (N : ℕ)
    (hg : ∀ j ≤ N, n29_good x (y - I * j * z9_b x)) :
    n29_Psi x c (y - I * N * z9_b x) *
      ∏ j ∈ Finset.range N, (1 + cexp (n29_w x y - π * I * x * (2 * j + 1))) =
        n29_Psi x c y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih fun j hj ↦ hg j (by omega)]
    have h := n77_m9_uPsi_shift hx hc hc1 hcx (y := y - I * N * z9_b x) (hg N (by omega))
      (by
        have := hg (N + 1) le_rfl
        rwa [show y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x by
          push_cast; ring] at this)
    rw [← h]
    have e1 : y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x := by
      push_cast; ring
    have e2 : n29_w x (y - I * N * z9_b x) - π * I * x =
        n29_w x y - π * I * x * (2 * (N : ℂ) + 1) := by
      have hb2 := n29_b_sq hx
      unfold n29_w
      linear_combination (-2 * π * I * N) * hb2
    rw [e1, e2]; ring


/-- The admissible `c` for every `Re x > 0`: `min(½, Re(1/x)/2)`. -/
def n77_m9_cc (x : ℂ) : ℝ := min (1 / 2) ((x⁻¹).re / 2)

lemma n77_m9_cc_pos (hx : 0 < x.re) : 0 < n77_m9_cc x :=
  lt_min (by norm_num) (by have := n34_e_inv_re_pos hx; positivity)

lemma n77_m9_cc_lt_one (x : ℂ) : n77_m9_cc x < 1 := (min_le_left _ _).trans_lt (by norm_num)

lemma n77_m9_cc_lt (hx : 0 < x.re) : n77_m9_cc x < (x⁻¹).re :=
  (min_le_right _ _).trans_lt (by have := n34_e_inv_re_pos hx; linarith)

/-- `Ψ = n29_Psi x c` with `c = n77_m9_cc x`. -/
def n77_m9_uPsi (x y : ℂ) : ℂ := n29_Psi x (n77_m9_cc x) y

/-- `f_u(y) = e^{−πiy² + 2πuy}·Ψ(y)/(1 + e^{2πy/b})`. -/
def n77_m9_uf (x u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n77_m9_uPsi x y / (1 + cexp (2 * π * y / z9_b x))

/-- The residue term at `y_n = −i(n + ½)b`. -/
def n77_m9_ures (x : ℂ) (δ : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) + 2 * π * u * n62_s_pt x δ (n + 1 / 2) 0) *
    n77_m9_uPsi x (n62_s_pt x δ (n + 1 / 2) 0) * (-(z9_b x / (2 * π)))

/-- `H(s) = C₀·e^{ts²/2}·Ψ(bs)/(2·cosh πs)`. -/
def n77_m9_uH (x s : ℂ) : ℂ :=
  n62_s_C0 x * cexp (n62_s_t x * s ^ 2 / 2) * n77_m9_uPsi x (z9_b x * s) /
    (2 * Complex.cosh (π * s))

/-- `H(s)·e^{w}`, `w = i·t·s`. -/
def n77_m9_uH0 (x s : ℂ) : ℂ := n77_m9_uH x s * cexp (I * n62_s_t x * s)

/-- `P·b·Ψ(−ib/2) = e^{t/8}/2` for every `Re x > 0`. -/
theorem n77_m9_uPsi_half (hx : 0 < x.re) :
    N33.n33_P x * z9_b x * n77_m9_uPsi x (-(I * z9_b x / 2)) = cexp (n62_s_t x / 8) / 2 := by
  have hs : x ∈ slitPlane := Or.inl hx
  rw [n77_m9_uPsi, ← n34_e_iPhi_eq_Psi hx (n77_m9_cc_pos hx) (n77_m9_cc_lt_one x)
    (n77_m9_cc_lt hx) (n62_s_good_half hs)]
  exact n62_s_iPhi_half hs

end MockTheta.N77
