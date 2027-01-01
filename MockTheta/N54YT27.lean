module

public import MockTheta.N54YScal
public import MockTheta.N54YLat
public import MockTheta.N39Glue
import Mathlib.Tactic

/-!
# v35 Theorem 27 (= v34 Proposition I): the inverse of the matrix of state integrals

Notation of v34, v35 (`MockTheta.N37Defs`, `MockTheta.N39Glue`). `W(P) = R(P)·𝐒_y(P)` with `𝐒_y` the
continued matrix of Proposition M (`n39_Sy`, for `Im x > 0` equal to `n37_Sy`); `Q = (a, c₀, x)`,
`Q′ = ρ·S̃·Q` the reflected dual point (`n54_y_Qx`, `n54_y_Qa`, `n54_y_Qc`, modulus `1/x̄`).

* `n54_y_frame_det`: `det 𝐉(P) = −2μ ≠ 0` (Lemma W of v30);
* `n54_y_Kinv`: `K⁻¹ = [1, 0, 0; 0, 1/(2k), 1/(2k); 0, −1/(2k), 1/(2k)]`;
* `n54_y_conj_pts`: the coordinates of `ρ·S·Q′ = Q⁺` and of `ρQ′ = S̃Q`;
* `n54_y_SLaw`: the S-law `K·𝐉(S·P)·W(P) = Δ_y·𝐉(P)` with `W` from `n39_Sy`;
* `n54_y_thm27`: **Theorem 27** of v35, `conj W(Q′)·W(Q)·𝐀_lat(Q) = 1`,
  `W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′)`;
* `n54_y_propI`: **Proposition I** of v34, the same with the matrices of v34 (lines through `0`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N37 MockTheta.N39 QSeries.Analytic QSeries.Modular

/-- `W(P) = R(P)·𝐒_y(P)`, `𝐒_y` the continued matrix of state integrals (`n39_Sy`). -/
def n54_y_W (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n37_R x a c₀ * n39_Sy x a c₀

/-- `det 𝐉(P) = −2μ` (Lemma W of v30), for `Im x > 0`. -/
theorem n54_y_frame_det {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    (n37_frame x a c₀).det = -2 * n37_mu x a c₀ := by
  have hW := (n27_d_lemmaW_H hx (n37_z1 a c₀)).1
  have hq : qOf (x / 2) = cexp (π * I * x) := by rw [qOf]; congr 1; ring
  rw [Matrix.det_fin_three]
  simp only [n37_frame, hq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linear_combination (-n37_mu x a c₀) * hW

lemma n54_y_mu_ne (x a c₀ : ℂ) : n37_mu x a c₀ ≠ 0 := by
  unfold n37_mu
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (qOf_ne_zero _))
    (inv_ne_zero (Complex.exp_ne_zero _))

lemma n54_y_k_ne (x a c₀ : ℂ) : n37_k x a c₀ ≠ 0 := by
  unfold n37_k
  exact neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.exp_ne_zero _)) (qOf_ne_zero _)) (Complex.exp_ne_zero _)))

/-- `K⁻¹ = [1, 0, 0; 0, 1/(2k), 1/(2k); 0, −1/(2k), 1/(2k)]`. -/
theorem n54_y_Kinv (x a c₀ : ℂ) :
    (n37_K x a c₀)⁻¹ = !![1, 0, 0; 0, 1 / (2 * n37_k x a c₀), 1 / (2 * n37_k x a c₀);
      0, -(1 / (2 * n37_k x a c₀)), 1 / (2 * n37_k x a c₀)] := by
  have hk := n54_y_k_ne x a c₀
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n37_K, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- The coordinates of `ρ·S·Q′ = Q⁺ = (a + x − 1, c₀ − x, x)` and of `ρQ′ = S̃Q`. -/
theorem n54_y_conj_pts {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    -conj (-1 / n54_y_Qx x) = x ∧
    -conj (n37_Sa (n54_y_Qx x) (n54_y_Qa x a)) = a + x - 1 ∧
    -conj (n37_Sc (n54_y_Qx x) (n54_y_Qc x c₀)) = c₀ - x ∧
    -conj (n54_y_Qx x) = -1 / x ∧
    -conj (n54_y_Qa x a) = n37_Sa x a ∧
    -conj (n54_y_Qc x c₀) = n37_Sc x c₀ - 1 := by
  have hx0 := z9_ne_zero hx
  have hcx := n54_y_conj_Qx x
  have ha : conj (n54_y_Qa x a) = -n37_Sa x a := by simp [n54_y_Qa]
  have hc : conj (n54_y_Qc x c₀) = -(n37_Sc x c₀ - 1) := by simp [n54_y_Qc]
  refine ⟨?_, ?_, ?_, ?_, by rw [ha, neg_neg], by rw [hc, neg_neg]⟩
  · simp only [map_div₀, map_neg, map_one, hcx]; field_simp
  · simp only [n37_Sa, map_add, map_div₀, map_sub, map_one, map_ofNat, hcx, ha]
    field_simp; ring
  · simp only [n37_Sc, map_add, map_div₀, map_sub, map_one, map_ofNat, hcx, hc]
    field_simp; ring
  · rw [hcx]; field_simp

lemma n54_y_delta (hx : 0 < x.im) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π / 2 - arg (z9_b x) := by
  have := (z9_arg_b hx).2
  exact ⟨(π / 2 - arg (z9_b x)) / 2, by linarith, by linarith⟩

/-- The S-law of Theorem 26 / Proposition M (ii) with `W = n54_y_W`, for `Im x > 0`, `κ ∉ P`. -/
theorem n54_y_SLaw {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n54_y_W x a c₀ =
      n37_Del x a c₀ * n37_frame x a c₀ := by
  obtain ⟨δ, hδ, hδ'⟩ := n54_y_delta hx
  rw [n54_y_W, n39_Sy_upper hx hδ hδ' a c₀ hP]
  exact n37_propM_ii hx hδ hδ' a c₀ hP

/-- **Theorem 27** of v35 (the inverse matrix). For `Im x > 0`:
`conj W(Q′)·W(Q)·𝐀_lat(Q) = 1`, that is `W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′)`, where `Q = (a, c₀, x)`,
`Q′ = ρ·S̃·Q = (−conj((a − ½)/x + ½), −conj((c₀ + ½)/x − ½), 1/x̄)` is the reflected dual point and
`𝐀_lat(Q) = [1, q/y, (q/y)²; 0, −r, −r·q/y; 0, r·zq, r·(zq²/y − 1)]`, `r = q/y − 1`.

Scope: `W = R·𝐒_y` with `𝐒_y` the continued matrix of Proposition M (`n39_Sy`; for `Im x > 0` the
matrix `n37_Sy`, on line integrals where `κ ∉ Σ(x)`); `conj` is entrywise (`Matrix.map`). The text
states an identity of meromorphic functions of `(a, κ)`; it is proved here at every point where
both sides are given by the formulas: `κ = c₀ + x/2 ∉ P` and `κ(Q′) ∉ P(1/x̄)` (off the poles of
`ν` at `Q` and `Q′`), and where the product formula for `Φ_b(iκ/b)` has a nonzero denominator at
`Q` and at `Q′` (`(pw̃; p²)_∞ ≠ 0`, `D(s₀) ≠ 0`: isolated values of `c₀`). The proof is the text's:
Theorem 26 (S) at `Q` and, conjugated, at `Q′` (`n54_y_SLaw`, `n54_y_frame_conj`), the frame under
the lattice shift (`n54_y_frame_lat`), the scalar identity (`n54_y_scalar`), `det 𝐉 = −2μ`.
[formalises: v35 Theorem 27] -/
theorem n54_y_thm27 {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x)
    (hP' : n54_y_Qc x c₀ + n54_y_Qx x / 2 ∉ n34_mc_P (n54_y_Qx x))
    (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hD' : z9_D (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0) ≠ 0) :
    (n54_y_W (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)).map conj * n54_y_W x a c₀ *
        n54_y_Alat x a c₀ = 1 ∧
      (n54_y_W x a c₀)⁻¹ =
        n54_y_Alat x a c₀ * (n54_y_W (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)).map conj := by
  have hx' := n54_y_Qx_im hx
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := n54_y_conj_pts hx a c₀
  -- the S-law at `Q` and, conjugated, at `Q′`
  have hS := n54_y_SLaw hx a c₀ hP
  have hS' := congrArg (fun M ↦ M.map conj) (n54_y_SLaw hx' (n54_y_Qa x a) (n54_y_Qc x c₀) hP')
  simp only [Matrix.map_mul (f := starRingEnd ℂ), n54_y_frame_conj, e1, e2, e3, e4, e5, e6,
    n54_y_frame_shift] at hS'
  set x' := n54_y_Qx x
  set a' := n54_y_Qa x a
  set c' := n54_y_Qc x c₀
  -- the lattice shift
  obtain ⟨-, hr⟩ := n54_y_Phi_ref hx c₀ hD hD'
  have hyq : n34_l_yv x c₀ ≠ z9_Q x := by
    have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
    intro h; apply hr; rw [h, div_self hq0, sub_self]
  rw [n54_y_frame_lat hx a c₀ hyq] at hS'
  set F := n37_frame x a c₀
  set G := n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀)
  set W := n54_y_W x a c₀
  set W' := (n54_y_W x' a' c').map conj
  set A := n54_y_Alat x a c₀
  set Pm : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  set K := n37_K x a c₀
  set K' := (n37_K x' a' c').map conj
  set Λ := n54_y_Llat x c₀
  set Δ := n37_Del x a c₀
  set Δ' := (n37_Del x' a' c').map conj
  -- `G·W = K⁻¹·Δ·F`
  have hKu : IsUnit K.det := by
    rw [n37_det_K]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 (n54_y_k_ne x a c₀)))
  have hGW : G * W = K⁻¹ * Δ * F := by
    rw [Matrix.mul_assoc K⁻¹, ← hS, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hKu]
  -- the matrix identity `K̄′·Λ = Δ̄′·Pm·K⁻¹·Δ` (the scalar identity)
  have hsc := n54_y_scalar hx a c₀ hD hD'
  have hmat : K' * Λ = Δ' * Pm * K⁻¹ * Δ := by
    have hk := n54_y_k_ne x a c₀
    have hk' : conj (n37_k x' a' c') ≠ 0 := (map_ne_zero conj).2 (n54_y_k_ne x' a' c')
    have hr0 : z9_Q x / n34_l_yv x c₀ - 1 ≠ 0 := by
      intro h; apply hyq; field_simp [n54_y_yv_ne x c₀] at h; linear_combination -h
    have hsc' : n37_dely x a c₀ * conj (n37_dely x' a' c') / (2 * n37_k x a c₀) =
        -(conj (n37_k x' a' c') / (z9_Q x / n34_l_yv x c₀ - 1)) := by
      rw [show n37_dely x a c₀ * conj (n37_dely x' a' c') / (2 * n37_k x a c₀) =
        n37_dely x a c₀ * conj (n37_dely x' a' c') / (2 * n37_k x a c₀ *
          conj (n37_k x' a' c')) * conj (n37_k x' a' c') by field_simp, hsc]
      ring
    rw [n54_y_Kinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K', Λ, Δ', Pm, Δ, n37_K, n54_y_Llat, n37_Del, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination hsc' | linear_combination -hsc'
  -- `(K̄′·Λ·F)·(𝐀_lat·conj W(Q′)·W(Q)) = K̄′·Λ·F`
  have h1 : K' * Λ * F * (A * W' * W) = K' * Λ * F := by
    calc K' * Λ * F * (A * W' * W) = K' * (Λ * F * A) * W' * W := by
          simp only [Matrix.mul_assoc]
      _ = Δ' * (Pm * G) * W := by rw [hS']
      _ = Δ' * Pm * (G * W) := by simp only [Matrix.mul_assoc]
      _ = (Δ' * Pm * K⁻¹ * Δ) * F := by rw [hGW]; simp only [Matrix.mul_assoc]
      _ = K' * Λ * F := by rw [hmat]
  have hU : IsUnit (K' * Λ * F).det := by
    have hr0 : z9_Q x / n34_l_yv x c₀ - 1 ≠ 0 := by
      intro h; apply hyq; field_simp [n54_y_yv_ne x c₀] at h; linear_combination -h
    have hK' : K'.det = conj (2 * n37_k x' a' c' ^ 2) := by
      rw [← n37_det_K, RingHom.map_det]; rfl
    have hΛ : Λ.det = -(1 / (z9_Q x / n34_l_yv x c₀ - 1)) ^ 2 := by
      simp only [Λ, n54_y_Llat]
      generalize z9_Q x / n34_l_yv x c₀ - 1 = r
      simp [Matrix.det_fin_three]
      ring
    rw [Matrix.det_mul, Matrix.det_mul, hK', hΛ, n54_y_frame_det hx]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero ((map_ne_zero conj).2
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (n54_y_k_ne _ _ _)))) ?_)
      (mul_ne_zero (by norm_num) (n54_y_mu_ne x a c₀)))
    exact neg_ne_zero.2 (pow_ne_zero 2 (one_div_ne_zero hr0))
  have hM : A * W' * W = 1 := by
    calc A * W' * W = (K' * Λ * F)⁻¹ * (K' * Λ * F * (A * W' * W)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
      _ = 1 := by rw [h1, Matrix.nonsing_inv_mul _ hU]
  refine ⟨?_, (Matrix.inv_eq_left_inv hM)⟩
  rw [Matrix.mul_assoc] at hM
  exact mul_eq_one_comm.1 hM

/-- On an admissible line through `0` and off `P`, the matrix of v34 is the continued one. -/
theorem n54_y_Sy34_eq {x : ℂ} (hx : 0 < x.im) {δ : ℝ} {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (a : ℂ) :
    n37_R x a c₀ * n37_Sy34 x δ a c₀ = n54_y_W x a c₀ := by
  have hδ' : δ < π / 2 - arg (z9_b x) := by
    have := hadm.2.1
    rwa [n34_l_g_n27_b hx, abs_of_pos (z9_arg_b hx).1] at this
  have hJ : (fun a ↦ n37_cJ34 x δ a c₀) = fun a ↦ n34_mc_cJ x a c₀ := by
    funext a
    rw [n37_cJ34, (n34_mc_propM_i hx).2.1 a c₀ δ 0 hadm hP]
  rw [n54_y_W, n39_Sy_upper hx hadm.1 hδ' a c₀ hP, n37_Sy34, hJ, n37_Sy]

/-- **Proposition I** of v34. Let `Im x > 0`, and let `Q` and `ρ·S̃·Q` both be admissible (lines
`e^{−iδ}ℝ`, `e^{−iδ′}ℝ` through `0`). Then `conj W(ρ·S̃·Q)·W(Q)·𝐀_lat(Q) = 1`, that is
`W(Q)⁻¹ = 𝐀_lat(Q)·conj W(ρ·S̃·Q)`.

Scope: `W = R·𝐒_y` with `𝐒_y` the matrix of v34 (`n37_Sy34`, `J(·; w̃)` on the admissible line
through `0`); `ρ·S̃·Q` is `(n54_y_Qa x a, n54_y_Qc x c₀, n54_y_Qx x)` with modulus `1/x̄`. As in
`n54_y_thm27`: stated off the poles of `ν` at both points and where the product formula for
`Φ_b(iκ/b)` has nonzero denominators at both points. The proof is that of Theorem 27 of v35
(`n54_y_thm27`), to which the statement reduces since on admissible lines the matrix of v34 is the
continued one (`n54_y_Sy34_eq`).
[formalises: v34 Proposition I] -/
theorem n54_y_propI {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) {δ δ' : ℝ} (hadm : n28_adm x c₀ δ 0)
    (hadm' : n28_adm (n54_y_Qx x) (n54_y_Qc x c₀) δ' 0) (hP : c₀ + x / 2 ∉ n34_mc_P x)
    (hP' : n54_y_Qc x c₀ + n54_y_Qx x / 2 ∉ n34_mc_P (n54_y_Qx x))
    (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hD' : z9_D (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0) ≠ 0) :
    (n37_R (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀) *
        n37_Sy34 (n54_y_Qx x) δ' (n54_y_Qa x a) (n54_y_Qc x c₀)).map conj *
      (n37_R x a c₀ * n37_Sy34 x δ a c₀) * n54_y_Alat x a c₀ = 1 := by
  rw [n54_y_Sy34_eq hx hadm hP, n54_y_Sy34_eq (n54_y_Qx_im hx) hadm' hP']
  exact (n54_y_thm27 hx a c₀ hP hP' hD hD').1

end MockTheta.N54
