module

public import MockTheta.N54YT29
public import MockTheta.N33PropE
public import QSeries.Analytic.LocMer
import Mathlib.Tactic

/-!
# v37 Theorem 29 (ii), local part: `W = R·𝐒_y` and `W⁻¹` on the cut plane

Coordinates `q = (x, a, c₀)`, `κ = c₀ + x/2`, `x ∈ ℂ \ (−∞, 0]` (`n39_S`).

* `n58_y_Zp`: `κ ∈ P(x) = {(m + ½)x + n + ½}` (the poles of `ν`); `n58_y_Zn`: `κ ∈ −P(x)` (the zeros
  of `ν`). Off `P`, `ν ≠ 0` exactly off `−P` (`n58_y_nu_ne`).
* `n58_y_det_W`: **`det W = E·ν²`** on the cut plane, `E = det R·ρ·det 𝐒(a₁, x)/(P(a₁)P(a₁ + x))`
  (`n58_y_Ew`, `a₁ = a − c₀`) an explicit elementary function (exponentials of rational functions of
  `x, a, c₀` and `1/x`), holomorphic and nowhere zero on the cut plane (`n58_y_Ew_diff`,
  `n58_y_Ew_ne`). It comes from `det 𝐒` of Proposition E of v30 (`n33_det_S_eq`) and
  `ν(a + x) = ρ·ν(a)`.
* `n58_y_W_locMer`: the entries of `W` are meromorphic with poles at most on `P`
  (`QSeries.Analytic.LocMer`, from `n39_W_mer`);
* `n58_y_Winv_locMer`: the entries of `W⁻¹` are meromorphic with poles at most on `−P`; the formula
  `W⁻¹` (a matrix inverse) is used off `P ∪ −P`. The proof factors `𝐒_y = M·diag(1, ν(a), ν(a+x))`
  with `M` locally holomorphic off `−P` (`𝒥/ν` is locally `J_k + Σ 2πi·Res`, `n39_nu_res`) and
  `det M = det 𝐒/(P·P)` holomorphic and nowhere zero.
-/

@[expose] public section

open Complex Set Filter Topology Matrix
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N37
  MockTheta.N39 MockTheta.N54 QSeries.Analytic QSeries.Modular

/-! ### The pole and zero sets -/

/-- `κ = c₀ + x/2 ∈ P(x)`: the poles of `ν`. -/
def n58_y_Zp : Set (ℂ × ℂ × ℂ) := {q | q.2.2 + q.1 / 2 ∈ n34_mc_P q.1}

/-- `−P(x) = {−(m + ½)x − n − ½ : m, n ≥ 0}`. -/
def n58_y_nP (x : ℂ) : Set ℂ := {κ | ∃ m n : ℕ, κ = -(((m : ℂ) + 1 / 2) * x + n + 1 / 2)}

/-- `κ = c₀ + x/2 ∈ −P(x)`: the zeros of `ν`. -/
def n58_y_Zn : Set (ℂ × ℂ × ℂ) := {q | q.2.2 + q.1 / 2 ∈ n58_y_nP q.1}

lemma n58_y_good_iff {x : ℂ} (hx : x ∈ slitPlane) (c₀ : ℂ) :
    n29_good x (n34_l_s x c₀ 0) ↔ c₀ + x / 2 ∉ n58_y_nP x := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have key : ∀ m n : ℕ, n34_l_s x c₀ 0 = -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) ↔
      c₀ + x / 2 = -(((n : ℂ) + 1 / 2) * x + m + 1 / 2) := by
    intro m n
    unfold n34_l_s
    generalize z9_b x = b at hb hb2
    subst hb2
    constructor
    · intro h
      have h' : b * (b * (I * ((0 : ℤ) + 1 / 2) + I * c₀ / b ^ 2)) =
          b * -(I * ((m + 1 / 2) / b + (n + 1 / 2) * b)) := by rw [h]
      field_simp at h'
      push_cast at h'
      linear_combination h' / 2
    · intro h
      have hc : c₀ = -(((n : ℂ) + 1 / 2) * b ^ 2 + m + 1 / 2) - b ^ 2 / 2 := by
        linear_combination h
      rw [hc]
      field_simp
      push_cast
      ring
  constructor
  · rintro hg ⟨m, n, hmn⟩
    exact hg n m ((key n m).2 hmn)
  · intro hP m n h
    exact hP ⟨n, m, (key m n).1 h⟩

lemma n58_y_mem_Om {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_S) (hP : q ∉ n58_y_Zp) : q ∈ n39_Om := ⟨hq, hP⟩

lemma n58_y_mem_Ws {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_S) (hN : q ∉ n58_y_Zn) : q ∈ n39_Ws :=
  ⟨hq, (n58_y_good_iff hq q.2.2).2 hN⟩

lemma n58_y_Zn_of {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_S) (hg : ¬ n29_good q.1 (n34_l_s q.1 q.2.2 0)) :
    q ∈ n58_y_Zn := by
  by_contra h; exact hg ((n58_y_good_iff hq q.2.2).2 h)

/-- `s₀` not a zero of `Φ_b` implies the same for `s_n`, `n ≥ 0`. -/
lemma n58_y_good_sn {x c₀ : ℂ} (hg : n29_good x (n34_l_s x c₀ 0)) {n : ℤ} (hn : 0 ≤ n) :
    n29_good x (n34_l_s x c₀ n) := by
  intro m m' h
  apply hg m (m' + n.toNat)
  have e : n34_l_s x c₀ 0 = n34_l_s x c₀ n - I * n * z9_b x := by unfold n34_l_s; push_cast; ring
  rw [e, h]
  have : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hn
  push_cast; rw [this]; ring

/-! ### `ν` -/

/-- `ρ = ν(a + x)/ν(a) = e^{−πix}·e^{−2πixc₀/x}`. -/
def n58_y_rho (x c₀ : ℂ) : ℂ := cexp (-(π * I * x)) * cexp (-(2 * π * I * x * c₀ / x))

lemma n58_y_nu_shift (x a c₀ : ℂ) : n39_nu x (a + x) c₀ = n39_nu x a c₀ * n58_y_rho x c₀ := by
  unfold n39_nu n58_y_rho
  have e1 : cexp (-(π * I * (a + x))) = cexp (-(π * I * a)) * cexp (-(π * I * x)) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (π * I * c₀ ^ 2 / x - 2 * π * I * (a + x) * c₀ / x) =
      cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) * cexp (-(2 * π * I * x * c₀ / x)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e1, e2]; ring

lemma n58_y_rho_ne (x c₀ : ℂ) : n58_y_rho x c₀ ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

lemma n58_y_nuE_ne {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) : n39_nuE x a c₀ ≠ 0 := by
  unfold n39_nuE
  exact div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)) (mul_ne_zero (n33_b_ne hx) (Complex.exp_ne_zero _))

/-- **`ν ≠ 0` off `P ∪ −P`.** -/
theorem n58_y_nu_ne {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_S) (hP : q ∉ n58_y_Zp) (hN : q ∉ n58_y_Zn) :
    n39_nu q.1 q.2.1 q.2.2 ≠ 0 := by
  intro h0
  have e := n39_iPhi_nu (a := q.2.1) hq (n58_y_mem_Ws hq hN).2 (n39_Om_good (n58_y_mem_Om hq hP))
  rw [h0, mul_zero] at e
  exact n58_y_nuE_ne hq _ _ e.symm

/-! ### `det W` -/

/-- `det 𝐒(a₁, x)/(P(a₁)·P(a₁ + x))`, `a₁ = a − c₀` (`P` the prefactor of v30). -/
def n58_y_dM (x a c₀ : ℂ) : ℂ :=
  n33_detS x (a - c₀) / (n33_pre x (a - c₀) * n33_pre x (a + x - c₀))

/-- The elementary factor `E = det R·ρ·det 𝐒(a₁, x)/(P(a₁)·P(a₁ + x))` of `det W = E·ν²`. -/
def n58_y_Ew (x a c₀ : ℂ) : ℂ := (n37_R x a c₀).det * n58_y_rho x c₀ * n58_y_dM x a c₀

lemma n58_y_pre_ne {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) : n33_pre x a ≠ 0 := by
  unfold n33_pre n33_P
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  exact mul_ne_zero (mul_ne_zero I_ne_zero (div_ne_zero (mul_ne_zero (qOf_ne_zero _)
    (qOf_ne_zero _)) (mul_ne_zero h2 (n33_b_ne hx)))) (Complex.exp_ne_zero _)

/-- The `2 × 2` determinant of the `I`-entries is `det 𝐒/(P·P)` on the cut plane. -/
lemma n58_y_detI {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) :
    n33_FI x ((a - c₀) / z9_b x) * n33_FI x ((a + x - c₀ - 1) / z9_b x) -
      n33_FI x ((a + x - c₀) / z9_b x) * n33_FI x ((a - c₀ - 1) / z9_b x) = n58_y_dM x a c₀ := by
  have h := n33_det_S_eq hx (a - c₀)
  rw [n33_det_S] at h
  unfold n33_i0 n33_i1 at h
  rw [show a - c₀ + x = a + x - c₀ by ring] at h
  unfold n58_y_dM
  rw [eq_div_iff (mul_ne_zero (n58_y_pre_ne hx _) (n58_y_pre_ne hx _)), ← h]
  ring

lemma n58_y_det_Sy {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) :
    (n39_Sy x a c₀).det = n39_nu x a c₀ ^ 2 * n58_y_rho x c₀ * n58_y_dM x a c₀ := by
  rw [← n58_y_detI hx, Matrix.det_fin_three]
  simp only [n39_Sy, n39_i0, n39_i1, n58_y_nu_shift, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  ring

/-- **`det W = E·ν²`** for `x ∈ ℂ \ (−∞, 0]` and all `a, c₀`. -/
theorem n58_y_det_W {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) :
    (n54_y_W x a c₀).det = n58_y_Ew x a c₀ * n39_nu x a c₀ ^ 2 := by
  rw [n54_y_W, Matrix.det_mul, n58_y_det_Sy hx, n58_y_Ew]; ring

lemma n58_y_dM_ne {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) : n58_y_dM x a c₀ ≠ 0 :=
  div_ne_zero (n33_detS_ne (slitPlane_ne_zero hx) _)
    (mul_ne_zero (n58_y_pre_ne hx _) (n58_y_pre_ne hx _))

lemma n58_y_detR_ne (x a c₀ : ℂ) : (n37_R x a c₀).det ≠ 0 := by
  rw [n37_det_R]
  unfold n37_wt n21_p n37_T
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (qOf_ne_zero _))
    (Complex.exp_ne_zero _)

/-- `E` is nowhere zero on the cut plane. -/
theorem n58_y_Ew_ne {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) : n58_y_Ew x a c₀ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (n58_y_detR_ne x a c₀) (n58_y_rho_ne x c₀)) (n58_y_dM_ne hx a c₀)

lemma n58_y_pre_diff (t : ℂ) : DifferentiableOn ℂ
    (fun q : ℂ × ℂ × ℂ ↦ n33_pre q.1 (q.2.1 + t * q.1 - q.2.2)) n39_S := by
  intro q hq
  have hP : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n33_P q.1) q :=
    (n33_differentiableAt_P hq).comp q differentiableAt_fst
  unfold n33_pre
  exact (((differentiableAt_const _).mul hP).mul (by fun_prop)).differentiableWithinAt

lemma n58_y_dM_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n58_y_dM q.1 q.2.1 q.2.2) n39_S := by
  intro q hq
  have hx0 : q.1 ≠ 0 := slitPlane_ne_zero hq
  have hS : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n33_detS q.1 (q.2.1 - q.2.2)) q := by
    have hi : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1⁻¹) q := differentiableAt_fst.inv hx0
    have e : (fun q : ℂ × ℂ × ℂ ↦ n33_detS q.1 (q.2.1 - q.2.2)) = fun q ↦
        -(I / 2 * q.1⁻¹) * qOf (-(7 * q.1 / 6)) * qOf (7 / 12 * (-1 * q.1⁻¹) / 2) *
          cexp (-(3 * π * I * (q.2.1 - q.2.2)) + π * I * (q.2.1 - q.2.2) * q.1⁻¹ -
            π * I * (q.2.1 - q.2.2) ^ 2 * q.1⁻¹) := by
      funext q; unfold n33_detS; congr 2; ring_nf
    rw [e]; unfold qOf
    fun_prop
  have h0 := (n58_y_pre_diff 0 q hq).differentiableAt (n39_S_open.mem_nhds hq)
  have h1 := (n58_y_pre_diff 1 q hq).differentiableAt (n39_S_open.mem_nhds hq)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
      n33_pre q.1 (q.2.1 - q.2.2) * n33_pre q.1 (q.2.1 + q.1 - q.2.2)) q := h0.mul h1
  unfold n58_y_dM
  simp only [div_eq_mul_inv]
  exact (hS.mul (hd.inv (mul_ne_zero (n58_y_pre_ne hq _)
    (n58_y_pre_ne hq _)))).differentiableWithinAt

lemma n58_y_R_diff (i l : Fin 3) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n37_R q.1 q.2.1 q.2.2 i l) n39_S := by
  intro q hq
  have hx0 := slitPlane_ne_zero (show q.1 ∈ slitPlane from hq)
  refine DifferentiableAt.differentiableWithinAt ?_
  fin_cases i <;> fin_cases l <;>
    simp only [n37_R, n37_wt, n37_T, n21_p, QSeries.Modular.qOf, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;>
      fun_prop (disch := exact hx0)

lemma n58_y_rho_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n58_y_rho q.1 q.2.2) n39_S := by
  intro q hq
  have hx0 := slitPlane_ne_zero (show q.1 ∈ slitPlane from hq)
  unfold n58_y_rho
  exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact hx0))

/-- `E` is holomorphic in `(x, a, c₀)` on the cut plane. -/
theorem n58_y_Ew_diff :
    DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n58_y_Ew q.1 q.2.1 q.2.2) n39_S := by
  have hR : DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ (n37_R q.1 q.2.1 q.2.2).det) n39_S := by
    simp only [Matrix.det_fin_three]
    have := n58_y_R_diff
    fun_prop (disch := assumption)
  exact (hR.mul n58_y_rho_diff).mul n58_y_dM_diff

/-! ### Meromorphy of `W` and `W⁻¹` -/

/-- **The entries of `W` are meromorphic on the cut plane with poles at most on `P`.** -/
theorem n58_y_W_locMer (i j : Fin 3) :
    LocMer n39_S n58_y_Zp ∅ fun q ↦ n54_y_W q.1 q.2.1 q.2.2 i j := by
  intro p hp
  obtain ⟨U, hU, g, H, hg, hH, e⟩ := (n39_W_mer i j).2 p hp
  exact ⟨U, hU, g, H, hg, hH, fun q hq hS hZ ↦ ⟨(e q hq (n58_y_mem_Om hS hZ)).1,
    fun _ ↦ (e q hq (n58_y_mem_Om hS hZ)).2⟩⟩

/-- `1/ν` is meromorphic with poles at most on `−P` (the formula is used off `P ∪ −P`). -/
theorem n58_y_inu_locMer :
    LocMer n39_S n58_y_Zn (n58_y_Zp ∪ n58_y_Zn) fun q ↦ (n39_nu q.1 q.2.1 q.2.2)⁻¹ := by
  intro p hp
  rcases n39_good_or hp (n34_l_s p.1 p.2.2 0) with hg | hg
  · refine ⟨n39_Ws, n39_Ws_open.mem_nhds ⟨hp, hg⟩, fun _ ↦ 1,
      fun q ↦ n34_e_iPhi q.1 (n34_l_s q.1 q.2.2 0) * (n39_nuE q.1 q.2.1 q.2.2)⁻¹,
      differentiableOn_const _, ?_, fun q hq hS hN ↦ ⟨one_ne_zero, fun hE ↦ ?_⟩⟩
    · exact n39_g_diff.mul fun q hq ↦
        ((n39_nuE_diff hq.1).inv (n58_y_nuE_ne hq.1 _ _)).differentiableWithinAt
    · have hP : q ∉ n58_y_Zp := fun h ↦ hE (Or.inl h)
      have hg0 := n39_Om_good (n58_y_mem_Om hS hP)
      have e := n39_iPhi_nu (a := q.2.1) hS hq.2 hg0
      have hiP := n39_iPhi_ne hS hq.2 hg0
      beta_reduce
      rw [one_mul, ← e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hiP, one_mul]
  · have hpΩ : p ∈ n39_Om := by rw [n39_Om_eq]; exact ⟨hp, hg⟩
    refine ⟨n39_Om, n39_Om_open.mem_nhds hpΩ, fun q ↦ n39_nu q.1 q.2.1 q.2.2, fun _ ↦ 1,
      fun q hq ↦ (n39_nu_diff hq.1 (n39_Om_good hq)).differentiableWithinAt,
      differentiableOn_const _, fun q hq hS hN ↦ ?_⟩
    have hν := n58_y_nu_ne hS hq.2 hN
    exact ⟨hν, fun _ ↦ (mul_inv_cancel₀ hν).symm⟩

lemma n58_y_psi_diff {q : ℂ × ℂ × ℂ} (hq : q.1 ∈ slitPlane) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ ((q.1, q.2.2), (q.2.1 - q.2.2) / z9_b q.1)) q := by
  have hb := (n33_differentiableAt_b hq).comp q differentiableAt_fst
  refine (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) q).prodMk ?_
  simp only [div_eq_mul_inv]
  exact (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.1 - q.2.2) q).mul
    (hb.inv (n33_b_ne hq))

/-- `𝒥/ν` is meromorphic with poles at most on `−P`: near a point off `−P` it is
`J_k(a₁/b) + Σ_{0≤n<k} 2πi·Res_{s_n}` (`n39_nu_res`), holomorphic also across `P`. -/
theorem n58_y_j_locMer : LocMer n39_S n58_y_Zn (n58_y_Zp ∪ n58_y_Zn)
    fun q ↦ n39_cJ q.1 q.2.1 q.2.2 / n39_nu q.1 q.2.1 q.2.2 := by
  intro p hp
  rcases n39_good_or hp (n34_l_s p.1 p.2.2 0) with hg | hg
  · obtain ⟨k, hk, δ, h₀, ha⟩ := n39_chart hp p.2.2
    refine ⟨n39_Ws ∩ n39_D k δ h₀, inter_mem (n39_Ws_open.mem_nhds ⟨hp, hg⟩)
      ((n39_D_open k δ h₀).mem_nhds ⟨hp, ha⟩), fun _ ↦ 1, fun q ↦
        n39_J δ h₀ q.1 q.2.2 ((q.2.1 - q.2.2) / z9_b q.1) + ∑ n ∈ Finset.Ico 0 k,
          2 * π * I * n39_R q.1 q.2.2 ((q.2.1 - q.2.2) / z9_b q.1) n,
      differentiableOn_const _, fun q hq ↦ ?_, fun q hq hS hN ↦ ⟨one_ne_zero, fun hE ↦ ?_⟩⟩
    · refine DifferentiableAt.differentiableWithinAt ((n39_Js_diff hq.2.1 hq.2.2).add ?_)
      refine DifferentiableAt.fun_sum fun n hn ↦ ?_
      have hn0 : 0 ≤ n := (Finset.mem_Ico.1 hn).1
      have hR := n39_R_diff n (q := ((q.1, q.2.2), (q.2.1 - q.2.2) / z9_b q.1)) hq.1.1
        (n58_y_good_sn hq.1.2 hn0)
      have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
          n39_R q.1 q.2.2 ((q.2.1 - q.2.2) / z9_b q.1) n) q := by
        have h3 := hR.comp q (n58_y_psi_diff hq.1.1)
        exact h3
      exact (differentiableAt_const _).mul h2
    · have hP : q ∉ n58_y_Zp := fun h ↦ hE (Or.inl h)
      have hg0 := n39_Om_good (n58_y_mem_Om hS hP)
      have hν := n58_y_nu_ne hS hP hN
      beta_reduce
      rw [one_mul, eq_div_iff hν, n39_cJ_eq hS hk hq.2.2 hg0, n39_G, n34_mc_tsum, ite_eq_left hk,
        Finset.sum_congr rfl fun n hn ↦ (n39_nu_res hS (Finset.mem_Ico.1 hn).1
          (n58_y_good_sn hq.1.2 (Finset.mem_Ico.1 hn).1) hg0).symm, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun n _ ↦ by ring
  · have hpΩ : p ∈ n39_Om := by rw [n39_Om_eq]; exact ⟨hp, hg⟩
    refine ⟨n39_Om, n39_Om_open.mem_nhds hpΩ, fun q ↦ n39_nu q.1 q.2.1 q.2.2,
      fun q ↦ n39_cJ q.1 q.2.1 q.2.2,
      fun q hq ↦ (n39_nu_diff hq.1 (n39_Om_good hq)).differentiableWithinAt,
      fun q hq ↦ (n39_cJ_diffAt hq).differentiableWithinAt, fun q hq hS hN ↦ ?_⟩
    have hν := n58_y_nu_ne hS hq.2 hN
    exact ⟨hν, fun _ ↦ (mul_div_cancel₀ _ hν).symm⟩

/-- The shift `a ↦ a + x` preserves `LocMer` with `P`-type sets (they do not depend on `a`). -/
lemma n58_y_locMer_sh {f : ℂ × ℂ × ℂ → ℂ} {Z E : Set (ℂ × ℂ × ℂ)}
    (hZ : ∀ q, n39_sh q ∈ Z → q ∈ Z) (hE : ∀ q, n39_sh q ∈ E → q ∈ E)
    (hf : LocMer n39_S Z E f) : LocMer n39_S Z E fun q ↦ f (n39_sh q) := by
  have hd : Differentiable ℂ n39_sh := by unfold n39_sh; fun_prop
  exact (hf.comp n39_S_open hd.differentiableOn (fun q hq ↦ hq)).mono hZ hE

/-- `M = [1, 𝒥(a)/ν(a), 𝒥(a+x)/ν(a+x); 0, I(a₁/b), I((a₁+x)/b); 0, I((a₁−1)/b), I((a₁+x−1)/b)]`,
so that `𝐒_y = M·diag(1, ν(a), ν(a + x))`. -/
def n58_y_M (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n39_cJ x a c₀ / n39_nu x a c₀, n39_cJ x (a + x) c₀ / n39_nu x (a + x) c₀;
    0, n33_FI x ((a - c₀) / z9_b x), n33_FI x ((a + x - c₀) / z9_b x);
    0, n33_FI x ((a - c₀ - 1) / z9_b x), n33_FI x ((a + x - c₀ - 1) / z9_b x)]

/-- `diag(1, 1/ν(a), 1/ν(a + x))`. -/
def n58_y_Dinv (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (n39_nu x a c₀)⁻¹, 0; 0, 0, (n39_nu x (a + x) c₀)⁻¹]

lemma n58_y_det_M {x : ℂ} (hx : x ∈ slitPlane) (a c₀ : ℂ) :
    (n58_y_M x a c₀).det = n58_y_dM x a c₀ := by
  rw [← n58_y_detI hx, Matrix.det_fin_three]
  simp [n58_y_M]

/-- **`W⁻¹ = diag(1, 1/ν(a), 1/ν(a+x))·M⁻¹·R⁻¹`** where `ν(a) ≠ 0`. -/
theorem n58_y_Winv_eq {x a c₀ : ℂ} (hν : n39_nu x a c₀ ≠ 0) :
    (n54_y_W x a c₀)⁻¹ = n58_y_Dinv x a c₀ * ((n58_y_M x a c₀)⁻¹ * (n37_R x a c₀)⁻¹) := by
  have hν' : n39_nu x (a + x) c₀ ≠ 0 := by
    rw [n58_y_nu_shift]; exact mul_ne_zero hν (n58_y_rho_ne x c₀)
  set D : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1, 0, 0; 0, n39_nu x a c₀, 0; 0, 0, n39_nu x (a + x) c₀] with hD
  have hS : n39_Sy x a c₀ = n58_y_M x a c₀ * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n39_Sy, n58_y_M, hD, Matrix.mul_apply, Fin.sum_univ_three, n39_i0, n39_i1,
        mul_comm] <;> field_simp
  have hDi : D⁻¹ = n58_y_Dinv x a c₀ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n58_y_Dinv, hD, Matrix.mul_apply, Fin.sum_univ_three, hν, hν']
  rw [n54_y_W, hS, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDi, Matrix.mul_assoc]

/-- **The entries of `W⁻¹` are meromorphic on the cut plane with poles at most on `−P`** (the
formula `W⁻¹` is used off `P ∪ −P`). -/
theorem n58_y_Winv_locMer (i j : Fin 3) :
    LocMer n39_S n58_y_Zn (n58_y_Zp ∪ n58_y_Zn) fun q ↦ (n54_y_W q.1 q.2.1 q.2.2)⁻¹ i j := by
  set Z := n58_y_Zn
  set E := n58_y_Zp ∪ n58_y_Zn
  have hsh : ∀ {f : ℂ × ℂ × ℂ → ℂ}, LocMer n39_S Z E f → LocMer n39_S Z E fun q ↦ f (n39_sh q) :=
    fun hf ↦ n58_y_locMer_sh (fun _ h ↦ h) (fun _ h ↦ h) hf
  have hc : ∀ c : ℂ, LocMer n39_S Z E fun _ ↦ c := fun c ↦ LocMer.const c
  have hFI : ∀ t s : ℂ, LocMer n39_S Z E fun q ↦
      n33_FI q.1 ((q.2.1 + t * q.1 - q.2.2 - s) / z9_b q.1) :=
    fun t s ↦ LocMer.of_diff n39_S_open (n39_FI_diff t s)
  have hM : ∀ k l : Fin 3, LocMer n39_S Z E fun q ↦ n58_y_M q.1 q.2.1 q.2.2 k l := by
    intro k l
    fin_cases k <;> fin_cases l
    · exact hc 1
    · exact n58_y_j_locMer
    · exact hsh n58_y_j_locMer
    · exact hc 0
    · simpa [n58_y_M] using hFI 0 0
    · simpa [n58_y_M] using hFI 1 0
    · exact hc 0
    · simpa [n58_y_M] using hFI 0 1
    · simpa [n58_y_M] using hFI 1 1
  have hDi : ∀ k l : Fin 3, LocMer n39_S Z E fun q ↦ n58_y_Dinv q.1 q.2.1 q.2.2 k l := by
    intro k l
    fin_cases k <;> fin_cases l
    all_goals first
      | exact hc _
      | exact n58_y_inu_locMer
      | exact hsh n58_y_inu_locMer
  have hRd : DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ (n37_R q.1 q.2.1 q.2.2).det) n39_S := by
    simp only [Matrix.det_fin_three]
    have := n58_y_R_diff
    fun_prop (disch := assumption)
  have hMi : ∀ k l : Fin 3, LocMer n39_S Z E fun q ↦
      (n58_y_dM q.1 q.2.1 q.2.2)⁻¹ * (n58_y_M q.1 q.2.1 q.2.2).adjugate k l := fun k l ↦
    (LocMer.of_diff n39_S_open (n58_y_dM_diff.inv fun q hq ↦ n58_y_dM_ne hq _ _)).mulS
      (LocMer.adjugate hM k l)
  have hRi : ∀ k l : Fin 3, LocMer n39_S Z E fun q ↦
      ((n37_R q.1 q.2.1 q.2.2).det)⁻¹ * (n37_R q.1 q.2.1 q.2.2).adjugate k l := fun k l ↦
    (LocMer.of_diff n39_S_open (hRd.inv fun q _ ↦ n58_y_detR_ne _ _ _)).mulS
      (LocMer.adjugate (fun a b ↦ LocMer.of_diff n39_S_open (n58_y_R_diff a b)) k l)
  have hall := LocMer.matrix_mul hDi (LocMer.matrix_mul (A := fun q ↦
    (n58_y_dM q.1 q.2.1 q.2.2)⁻¹ • (n58_y_M q.1 q.2.1 q.2.2).adjugate)
    (B := fun q ↦ ((n37_R q.1 q.2.1 q.2.2).det)⁻¹ • (n37_R q.1 q.2.1 q.2.2).adjugate)
    (by simpa only [Matrix.smul_apply, smul_eq_mul] using hMi)
    (by simpa only [Matrix.smul_apply, smul_eq_mul] using hRi)) i j
  refine hall.congr fun q hS hN hE ↦ ?_
  have hP : q ∉ n58_y_Zp := fun h ↦ hE (Or.inl h)
  rw [n58_y_Winv_eq (n58_y_nu_ne hS hP hN), Matrix.inv_def (n58_y_M _ _ _),
    Matrix.inv_def (n37_R _ _ _),
    n58_y_det_M hS, Ring.inverse_eq_inv']

end MockTheta.N58
