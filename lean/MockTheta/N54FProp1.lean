module

public import MockTheta.N54FThm21
import Mathlib.Tactic

/-!
# v31 §1: the reflected matrix `𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄)`, Propositions 1 and 2

* `n54_f_Sc`: `𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄)`; holomorphic in `(a, x)` for `x ∈ ℂ \ [0, ∞)`
  (`n54_f_Sc_holo`) and invertible there (`n54_f_Sc_det_ne`);
* `n54_f_conj_Jq`, `n54_f_conj_Jt`, `n54_f_conj_del`: `conj 𝐉(−ā; −x̄) = 𝐉(a; x)`,
  `conj 𝐉̃(−ā; −x̄) = 𝐉̃(−a; x)`, `conj δ(−ā, −x̄) = δ(a, x)` (`Im x > 0`);
* `n54_f_prop1`: **Proposition 1** of v31: `𝐉̃(−a; x)·𝐒ᶜ(a, x) = Δ(a, x)·𝐉(a; x)`;
* `n54_f_Om2`: `Ω⁽²⁾(a, x) = 𝐒ᶜ(a, x)⁻¹·𝐒ᶜ(a′, x′)`; `n54_f_prop2`: **Proposition 2** of v31.
-/

@[expose] public section

open Complex Set
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 QSeries.Modular QSeries.Analytic

/-- `𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄)` (v31 §1). -/
def n54_f_Sc (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n33_S (-conj x) (-conj a)).map conj

/-- `Ω⁽²⁾(a, x) = 𝐒ᶜ(a, x)⁻¹·𝐒ᶜ(a′, x′)` (v31 Proposition 2). -/
def n54_f_Om2 (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n54_f_Sc x a)⁻¹ * n54_f_Sc (n54_f_xp x) (n54_f_ap x a)

/-! ### Conjugation of the series -/

lemma n54_f_conj_qOf (w : ℂ) : conj (qOf w) = qOf (-conj w) := by
  rw [qOf, qOf, ← Complex.exp_conj]; congr 1; simp [map_ofNat]

lemma n54_f_conj_H (y w : ℂ) : conj (n21_H y w) = n21_H (-conj y) (conj w) := by
  unfold n21_H
  rw [Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [map_div₀, map_mul, map_pow, qPochhammer, map_prod, map_sub, map_one,
    n54_f_conj_qOf]
  congr 3; simp [map_ofNat]; ring

lemma n54_f_conj_He (y w : ℂ) : conj (n21_He y w) = n21_He (-conj y) (conj w) := by
  unfold n21_He; simp [map_div₀, map_ofNat, n54_f_conj_H]

lemma n54_f_conj_Ho (y w : ℂ) : conj (n21_Ho y w) = n21_Ho (-conj y) (conj w) := by
  unfold n21_Ho; simp [map_div₀, map_ofNat, n54_f_conj_H]

lemma n54_f_conj_F (q z : ℂ) : conj (n21_F q z) = n21_F (conj q) (conj z) := by
  unfold n21_F
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [qPochhammer, map_prod]

lemma n54_f_conj_W (p T : ℂ) : conj (n21_W p T) = n21_W (conj p) (conj T) := by
  unfold n21_W
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [qPochhammer, map_prod]

lemma n54_f_conj_exp (w : ℂ) : conj (cexp w) = cexp (conj w) := (Complex.exp_conj w).symm

/-- `conj 𝐉(−ā; −x̄) = 𝐉(a; x)`. -/
lemma n54_f_conj_Jq (x a : ℂ) : (n27_d_Jq (-conj x) (-conj a)).map conj = n27_d_Jq x a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_Jq, n27_d_mu, n54_f_conj_F, n54_f_conj_H, n54_f_conj_qOf, n54_f_conj_exp,
      map_ofNat, map_div₀] <;> ring_nf

/-- `conj 𝐉̃(−ā; −x̄) = 𝐉̃(−a; x)`. -/
lemma n54_f_conj_Jt (x a : ℂ) : (n27_d_Jt (-conj x) (-conj a)).map conj = n27_d_Jt x (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_Jt, n27_d_T, n21_p, n54_f_conj_W, n54_f_conj_He, n54_f_conj_Ho, n54_f_conj_qOf,
      n54_f_conj_exp, map_ofNat, map_div₀] <;> ring_nf

/-- `√(−x) = −i·√x` for `Im x > 0`. -/
lemma n54_f_sqrt_neg {x : ℂ} (hx : 0 < x.im) : Complex.sqrt (-x) = -I * Complex.sqrt x := by
  apply sqrt_eq_of_sq_of_re_pos
  · rw [mul_pow, sqrt_sq_self]; simp
  · simpa using im_sqrt_pos hx

/-- `conj δ(−ā, −x̄) = δ(a, x)`. -/
lemma n54_f_conj_del {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    conj (n27_d_del (-conj x) (-conj a)) = n27_d_del x a := by
  have hx' : 0 < (-conj x).im := by simpa using hx
  have hx0 := n54_f_ne_zero hx
  have hb := MockTheta.Z7.z7_sqrt_ne hx0
  have hs : conj (Complex.sqrt (-conj x)) = -I * Complex.sqrt x := by
    rw [conj_sqrt (Or.inr hx'.ne'), map_neg, Complex.conj_conj, n54_f_sqrt_neg hx]
  rw [n54_f_del_eq hx', n54_f_del_eq hx, map_mul, map_div₀, map_mul, hs, n54_f_conj_exp,
    n54_f_conj_exp]
  have e1 : conj (π * I / 4) = π * I / 4 - π / 2 * I := by simp [map_ofNat]; ring
  have e2 : conj (2 * π * I * (-(5 * -conj x / 24)) + 2 * π * I * (1 / 24 * (-1 / -conj x) / 2) +
      (-(π * I * -conj a) - π * I * (-conj a) ^ 2 / (2 * -conj x))) =
      2 * π * I * (-(5 * x / 24)) + 2 * π * I * (1 / 24 * (-1 / x) / 2) +
        (-(π * I * a) - π * I * a ^ 2 / (2 * x)) := by
    simp [map_div₀, map_ofNat]; ring
  rw [e1, e2, Complex.exp_sub, exp_pi_div_two_mul_I]
  simp only [map_ofNat]
  field_simp
  ring_nf
  simp [I_sq]

/-! ### Proposition 1 -/

/-- **Proposition 1** of v31. For `Im x > 0` and every `a`:
`𝐉̃(−a; x)·𝐒ᶜ(a, x) = Δ(a, x)·𝐉(a; x)`, where `𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄)`.

Scope: `𝐒 = n33_S` (Proposition E of v30), `𝐒ᶜ = n54_f_Sc`, `𝐉 = n27_d_Jq`, `𝐉̃ = n27_d_Jt`,
`Δ = n27_d_Del`; `conj` of a matrix is entrywise (`Matrix.map`). The proof is the one of the
text (Theorem 20 at `(−ā, −x̄)`, conjugated).
[formalises: v31 Proposition 1] -/
theorem n54_f_prop1 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_Jt x (-a) * n54_f_Sc x a = n27_d_Del x a * n27_d_Jq x a := by
  have hx' : 0 < (-conj x).im := by simpa using hx
  have h := congrArg (fun M ↦ M.map conj) (n54_f_thm20 hx' (-conj a))
  simp only [Matrix.map_mul] at h
  rw [n54_f_conj_Jt, n54_f_conj_Jq] at h
  have hD : (n27_d_Del (-conj x) (-conj a)).map conj = n27_d_Del x a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n27_d_Del, n54_f_conj_del hx]
  rw [hD] at h
  exact h

/-! ### Holomorphy and invertibility of `𝐒ᶜ` -/

lemma n54_f_negconj_slit {x : ℂ} (hx : -x ∈ slitPlane) : -conj x ∈ slitPlane := by
  rcases hx with h | h
  · left; simpa using h
  · right; simpa using h

lemma n54_f_Sc_det {x a : ℂ} : (n54_f_Sc x a).det = conj (n33_S (-conj x) (-conj a)).det := by
  rw [n54_f_Sc, RingHom.map_det]; rfl

lemma n54_f_Sc_det_ne {x : ℂ} (hx : -x ∈ slitPlane) (a : ℂ) : (n54_f_Sc x a).det ≠ 0 := by
  rw [n54_f_Sc_det, map_ne_zero]
  exact n54_f_S_det_ne (n54_f_negconj_slit hx) _

lemma n54_f_Sc_unit {x : ℂ} (hx : -x ∈ slitPlane) (a : ℂ) : IsUnit (n54_f_Sc x a) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (n54_f_Sc_det_ne hx a))

/-- **`𝐒ᶜ` is holomorphic** in `(a, x)` for `x ∈ ℂ \ [0, ∞)`. -/
theorem n54_f_Sc_holo (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Sc p.2 p.1 i j) (univ ×ˢ {x | -x ∈ slitPlane}) := by
  have hG : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n33_S (-q.2) (-q.1) i j)
      (univ ×ˢ {x | -x ∈ slitPlane}) := by
    refine (n33_S_holo i j).comp (f := fun q : ℂ × ℂ ↦ (-q.1, -q.2)) (by fun_prop) ?_
    rintro ⟨a, x⟩ ⟨-, hx⟩
    exact ⟨mem_univ _, hx⟩
  have hopen : IsOpen ((univ : Set ℂ) ×ˢ {x : ℂ | -x ∈ slitPlane}) :=
    isOpen_univ.prod (isOpen_slitPlane.preimage continuous_neg)
  have h := differentiableOn_conj_conj_prod hopen hG
  refine h.congr_mono ?_ ?_
  · rintro ⟨a, x⟩ -
    simp [n54_f_Sc, conjPair]
  · rintro ⟨a, x⟩ ⟨-, hx⟩
    exact ⟨mem_univ _, by simpa [conjPair] using n54_f_negconj_slit hx⟩

/-! ### Proposition 2 -/

/-- `ℂ \ ((−∞, −½] ∪ [0, ∞))`. -/
def n54_f_D2 : Set ℂ := {x | x.im ≠ 0 ∨ (-(1 / 2) < x.re ∧ x.re < 0)}

lemma n54_f_D2_neg {x : ℂ} (hx : x ∈ n54_f_D2) : -x ∈ slitPlane := by
  rcases hx with h | h
  · right; simpa using h
  · left; simp; linarith [h.2]

lemma n54_f_D2_one_add {x : ℂ} (hx : x ∈ n54_f_D2) : 1 + 2 * x ≠ 0 := by
  intro h
  have : x = -(1 / 2) := by linear_combination h / 2
  rw [this] at hx
  rcases hx with h | h <;> norm_num at h

lemma n54_f_D2_xp {x : ℂ} (hx : x ∈ n54_f_D2) : -n54_f_xp x ∈ slitPlane := by
  have h1 := n54_f_D2_one_add hx
  by_cases hi : x.im = 0
  · have h : -(1 / 2) < x.re ∧ x.re < 0 := hx.resolve_left (not_not.2 hi)
    left
    have hx' : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [n54_f_xp, hx', show (1 : ℂ) + 2 * x.re = ((1 + 2 * x.re : ℝ) : ℂ) by norm_cast,
      ← ofReal_div, ← ofReal_neg, ofReal_re]
    have : 0 < 1 + 2 * x.re := by linarith [h.1]
    have : x.re / (1 + 2 * x.re) < 0 := div_neg_of_neg_of_pos h.2 this
    linarith
  · right
    simp only [neg_im, ne_eq, neg_eq_zero]
    rw [n54_f_im_xp]
    exact div_ne_zero hi (normSq_pos.2 h1).ne'

/-- `Ω⁽²⁾` is holomorphic on `ℂ × (ℂ \ ((−∞, −½] ∪ [0, ∞)))`. -/
theorem n54_f_Om2_holo (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Om2 p.2 p.1 i j) (univ ×ˢ n54_f_D2) := by
  have hsub : univ ×ˢ n54_f_D2 ⊆ univ ×ˢ {x : ℂ | -x ∈ slitPlane} :=
    prod_mono (subset_rfl : (univ : Set ℂ) ⊆ univ) fun x hx ↦ n54_f_D2_neg hx
  have hS : ∀ k l, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Sc p.2 p.1 k l)
      (univ ×ˢ n54_f_D2) := fun k l ↦ (n54_f_Sc_holo k l).mono hsub
  have hinv : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (n54_f_Sc p.2 p.1)⁻¹ k l)
      (univ ×ˢ n54_f_D2) := fun k l ↦
    differentiableOn_inv_fin_three (M := fun p : ℂ × ℂ ↦ n54_f_Sc p.2 p.1) hS
      (fun p hp ↦ n54_f_Sc_det_ne (n54_f_D2_neg hp.2) p.1) k l
  have hS' : ∀ k l : Fin 3, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ n54_f_Sc (n54_f_xp p.2) (n54_f_ap p.2 p.1) k l) (univ ×ˢ n54_f_D2) := by
    intro k l
    refine (n54_f_Sc_holo k l).comp (f := fun p : ℂ × ℂ ↦ (n54_f_ap p.2 p.1, n54_f_xp p.2)) ?_ ?_
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      have h1 := n54_f_D2_one_add hx
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold n54_f_ap n54_f_xp
      exact DifferentiableAt.prodMk (by fun_prop (disch := simpa using h1))
        (by fun_prop (disch := simpa using h1))
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      exact ⟨mem_univ _, n54_f_D2_xp hx⟩
  simp only [n54_f_Om2, Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hinv i 0).mul (hS' 0 j)).add ((hinv i 1).mul (hS' 1 j))).add
    ((hinv i 2).mul (hS' 2 j))

lemma n54_f_Jq_det_ne {x : ℂ} (hx : 0 < x.im) (a : ℂ) : (n27_d_Jq x a).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (n54_f_thm20 hx a)
  rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero, n27_d_det_Jt hx] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (inv_ne_zero (qOf_ne_zero _)) h2
  · exact n54_f_S_det_ne (Or.inr hx.ne') a h2

lemma n54_f_lam_ne {x : ℂ} (hx : 0 < x.im) (a : ℂ) : n54_f_lam x a ≠ 0 := by
  intro h
  have := n54_f_del_ratio hx a
  rw [h, zero_mul] at this
  exact n54_f_del_ne hx a this

/-- `Ω⁽²⁾ = Ω_γ` above the axis. -/
lemma n54_f_Om2_eq {x : ℂ} (hx : 0 < x.im) (a : ℂ) : n54_f_Om2 x a = n54_f_Om x a := by
  have hx0 := n54_f_ne_zero hx
  have h1 := n54_f_one_add_ne (Or.inr hx.ne' : x ∈ slitPlane)
  have hxp := n54_f_xp_upper hx
  have hnx : -x ∈ slitPlane := Or.inr (by simpa using hx.ne')
  set x' := n54_f_xp x
  set a' := n54_f_ap x a
  have hP1 := n54_f_prop1 hx a
  have hP2 := n54_f_prop1 hxp a'
  have hE : n27_d_Jt x' (-a') = n54_f_E * n27_d_Jt x (-a) := by
    refine n54_f_Jt_E (n54_f_inv_xp hx0 h1) ?_
    rw [neg_div, neg_div, n54_f_ap_div hx0 h1]
  have hU := n54_f_Sc_unit hnx a
  have hd := n54_f_del_ratio hx a
  have hd' := n54_f_del_ne hxp a'
  have hJt : n27_d_Jt x (-a) = n27_d_Del x a * n27_d_Jq x a * (n54_f_Sc x a)⁻¹ := by
    rw [← hP1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.mul_one]
  have hDL : n27_d_Del x' a' * n54_f_Lam x a = n54_f_E * n27_d_Del x a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n27_d_Del, n54_f_Lam, n54_f_E, Matrix.mul_apply, Fin.sum_univ_three, hd] <;> ring
  have hDu : IsUnit (n27_d_Del x' a').det := by
    simp [n27_d_Del, Matrix.det_fin_three, hd']
  have key : n27_d_Del x' a' * n27_d_Jq x' a' =
      n27_d_Del x' a' * (n54_f_Lam x a * n27_d_Jq x a * n54_f_Om2 x a) := by
    rw [← hP2, hE, hJt, n54_f_Om2]
    simp only [← Matrix.mul_assoc]
    rw [hDL]
  have h2 := congrArg (fun M ↦ (n27_d_Del x' a')⁻¹ * M) key
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul] at h2
  have h3 := n54_f_gamma hx a
  rw [h3] at h2
  have hLJ : IsUnit (n54_f_Lam x a * n27_d_Jq x a).det := by
    rw [Matrix.det_mul]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero ?_ (n54_f_Jq_det_ne hx a))
    simp [n54_f_Lam, Matrix.det_fin_three, n54_f_lam_ne hx a]
  have h4 := congrArg (fun M ↦ (n54_f_Lam x a * n27_d_Jq x a)⁻¹ * M) h2
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLJ, Matrix.one_mul] at h4
  exact h4.symm

/-- **Proposition 2** of v31. Put `Ω⁽²⁾(a, x) := 𝐒ᶜ(a, x)⁻¹·𝐒ᶜ(a′, x′)`, `x′ = x/(1 + 2x)`,
`a′ = a/(1 + 2x)`. For `Im x > 0`, `Ω⁽²⁾ = Ω_γ`; and `Ω⁽²⁾` is holomorphic in `(a, x)` for
`x ∈ ℂ \ ((−∞, −½] ∪ [0, ∞))`.

Scope: `Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′)` with `𝐒 = n33_S` (Theorem 21 of v30, `n54_f_theorem21`),
`𝐒ᶜ = n54_f_Sc`; the domain is written `{x | Im x ≠ 0 ∨ −½ < Re x < 0}`; holomorphy is
entrywise and joint in `(a, x)`.
[formalises: v31 Proposition 2] -/
theorem n54_f_prop2 :
    (∀ x a : ℂ, 0 < x.im → (n54_f_Sc x a)⁻¹ * n54_f_Sc (x / (1 + 2 * x)) (a / (1 + 2 * x)) =
      (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
    ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ((n54_f_Sc p.2 p.1)⁻¹ * n54_f_Sc (p.2 / (1 + 2 * p.2)) (p.1 / (1 + 2 * p.2))) i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ (-(1 / 2) < x.re ∧ x.re < 0)}) :=
  ⟨fun _ a hx ↦ n54_f_Om2_eq hx a, n54_f_Om2_holo⟩

end MockTheta.N54
