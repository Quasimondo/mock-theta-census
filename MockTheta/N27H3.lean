module

public import MockTheta.N27H2
import Mathlib.Tactic

/-!
# Lemma P41, Theorems 65 and 67 of v73 (conditional on Theorems 37, 64 and 49)

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, `Π = (P; P²)∞`, `U₊ = T5.cUp Q`,
`U₋ = T5.cUm Q`:

* `n27_h_lemmaP41`: Lemma P41 (i), (ii), (iii) of v73, given Theorem 37 of v55 at `a = ½`,
  `½ + x` (hypotheses `h37J`, `h37I`);
* `n27_h_frame_det`: `det[U₊, U₋] = Q`, so `U₊`, `U₋` is a basis of `ℂ²`;
* `n27_h_theorem65`: Theorem 65 (the rigid half), given `h37J`;
* `n27_h_theorem67`: Theorem 67, `Ψ = X·U₊ + Y·U₋`, given `h37J`, Theorem 64 (`h64p`, `h64m`)
  and Theorem 49 of v65 in its third form (`h49`);
* `n27_h_theorem67_full`: Theorem 67 with both components, `n₊ = X − ½κ₊W(−P)` and
  `n₋ = Y − ½κ₋𝔱(−P)`.

The final algebra in the fractional powers is done in the units `u = Q^{1/24}`, `v = P^{1/24}`
(`n27_h_Qpz`, `n27_h_Ppz`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open Finset QSeries.Analytic QSeries.Identities QSeries.AppellLerch
  MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26

variable {x : ℂ}

/-- `𝐧 = (ν₀, −Qν₁)` (v73 Lemma P41). -/
def n27_h_nvec (x : ℂ) : ℂ × ℂ := (V76C.cnu (n27_Q x) 0, -(n27_Q x * V76C.cnu (n27_Q x) 1))

/-- `𝐯₀ = Q^{−1/8}·(−Ψ₀, Q·Ψ₁)` (v73 Lemma P41). -/
def n27_h_v0 (x : ℂ) : ℂ × ℂ :=
  n27_Qp x (-(1 / 8)) • (-T5.cPsi (n27_Q x) 0, n27_Q x * T5.cPsi (n27_Q x) 1)

/-- `𝐯₁ = i·Q^{−1/8}·(Υ₀, −Q·Υ₁)` (v73 Lemma P41). -/
def n27_h_v1 (x : ℂ) : ℂ × ℂ :=
  (I * n27_Qp x (-(1 / 8))) • (V76C.cUps (n27_Q x) 0, -(n27_Q x * V76C.cUps (n27_Q x) 1))

lemma n27_h_ca_half (x : ℂ) : n27_ca x (1 / 2) = n27_P0 x := by
  rw [n27_ca, n27_h_exp_quarter]; linear_combination (-n27_P0 x) * I_mul_I

lemma n27_h_ca_halfx (x : ℂ) : n27_ca x (1 / 2 + x) = n27_P0 x * n27_Qp x (1 / 2) := by
  rw [n27_ca, n27_h_exp_quarter_x]; linear_combination (-(n27_P0 x * n27_Qp x (1 / 2))) * I_mul_I

lemma n27_h_Qp_half_sq (x : ℂ) : n27_Qp x (1 / 2) * n27_Qp x (1 / 2) = n27_Q x := by
  rw [n27_h_Qp_add, show (1 / 2 + 1 / 2 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, n27_h_Qp_nat, pow_one]

lemma n27_h_Qp_half_38 (x : ℂ) :
    n27_Qp x (1 / 2) * n27_Qp x (3 / 8) = n27_Qp x (-(1 / 8)) * n27_Q x := by
  rw [n27_h_Qp_add, ← pow_one (n27_Q x), ← n27_h_Qp_nat, n27_h_Qp_add]; congr 1; push_cast; ring

/-- **Lemma P41 (i)** (v73), given Theorem 37: `𝒩 = P₀b·{𝒜·𝐧 + r₀·𝐯₀ + C·𝐯₁}`. -/
theorem n27_h_P41_i (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a) :
    n27_calN x = (n27_P0 x * n27_b x) •
      (n27_h_A x • n27_h_nvec x + n27_h_r0 x • n27_h_v0 x + n27_h_C x • n27_h_v1 x) := by
  rw [n27_calN, h37J, h37J, n27_h_T38_half hx, n27_h_T38_halfx hx, n27_h_ca_half,
    n27_h_ca_halfx, n27_h_nvec, n27_h_v0, n27_h_v1]
  have e1 := n27_h_Qp_half_sq x
  have e2 := n27_h_Qp_half_38 x
  ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · ring
  · linear_combination (n27_P0 x * n27_b x * (-(n27_h_A x * V76C.cnu (n27_Q x) 1))) * e1 +
      (n27_P0 x * n27_b x * (n27_h_r0 x * T5.cPsi (n27_Q x) 1 -
        I * n27_h_C x * V76C.cUps (n27_Q x) 1)) * e2

/-- **Lemma P41 (ii)** (v73), given Theorem 37: `(c_a·I(a/b))_{a=½,½+x} = P₀b·{𝒜″·𝐧 + C″·𝐯₁}`,
and this vector is `P` times the second column of `ℳ`. -/
theorem n27_h_P41_ii (hx : x.im < 0)
    (h37I : ∀ a : ℂ, n27_I x 0 (a / n27_b x) = n27_b x * n27_T37I x a) :
    (n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
        n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
      (n27_P0 x * n27_b x) • (n27_h_A2 x • n27_h_nvec x + n27_h_C2 x • n27_h_v1 x) ∧
    (n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
        n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
      n27_P x • n27_calM x (0, 1) := by
  constructor
  · rw [h37I, h37I, n27_h_T37I_half hx, n27_h_T37I_halfx hx, n27_h_ca_half,
      n27_h_ca_halfx, n27_h_nvec, n27_h_v1]
    have e1 := n27_h_Qp_half_sq x
    have e2 := n27_h_Qp_half_38 x
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · ring
    · linear_combination (n27_P0 x * n27_b x * (-(n27_h_A2 x * V76C.cnu (n27_Q x) 1))) * e1 -
        (n27_P0 x * n27_b x * (I * n27_h_C2 x * V76C.cUps (n27_Q x) 1)) * e2
  · have hP := n27_h_P_ne x
    rw [n27_calM, n27_lin_apply]
    ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> field_simp <;> ring

/-! ### The frame `U₊`, `U₋` is a basis -/

/-- `det[U₊, U₋] = Q` over `ℂ` (Lemma P36 (i) of v72, here from Lemmas P37, P38 (iii) and
Proposition U of v73 over `ℂ`). -/
theorem n27_h_frame_det {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (T5.cUp q).1 * (T5.cUm q).2 - (T5.cUp q).2 * (T5.cUm q).1 = q := by
  obtain ⟨p1, p2⟩ := T5.t5d_P37 hq
  obtain ⟨u1, u2⟩ := T5.t5d_U hq0 hq
  have hW := T5.t5_W_zero hq0 hq
  simp only [T5.t5_W, zero_add] at hW
  have hO := T5.t5d_qodd_mul hq
  have hJ := T5.t5d_qinf_mul hq
  have hM : qPochhammerInf (-q) q ≠ 0 := V76C.qinf_ne hq (by rwa [norm_neg])
  have hP : qPochhammerInf q q ≠ 0 := V76C.qinf_ne hq hq
  have hO0 : qPochhammerInf q (q ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one hO
  have hJ0 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := by rw [← hJ]; exact mul_ne_zero hP hM
  have e1 : (T5.cUp q).1 = V76C.cnu q 0 / qPochhammerInf q (q ^ 2) := by
    rw [p1]; field_simp
  have e2 : (T5.cUp q).2 = -(q * V76C.cnu q 1) / qPochhammerInf q (q ^ 2) := by
    rw [p2]; field_simp
  have e3 : (T5.cUm q).1 = -V76C.cUps q 0 / qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [u1]; field_simp
  have e4 : (T5.cUm q).2 = q * V76C.cUps q 1 / qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [eq_div_iff hJ0]; linear_combination u2
  rw [e1, e2, e3, e4, ← hJ]
  field_simp
  linear_combination hW - qPochhammerInf q q * hO

/-- Components in a basis of `ℂ × ℂ` are unique. -/
lemma n27_h_frame_unique {U V : ℂ × ℂ} (hd : U.1 * V.2 - U.2 * V.1 ≠ 0) {a b a' b' : ℂ}
    (h : a • U + b • V = a' • U + b' • V) : a = a' ∧ b = b' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  constructor
  · apply mul_right_cancel₀ hd
    linear_combination V.2 * h1 - V.1 * h2
  · apply mul_right_cancel₀ hd
    linear_combination U.1 * h2 - U.2 * h1

/-! ### Fractional powers in the units `Q^{1/24}`, `P^{1/24}` -/

lemma n27_h_Qpz (x α : ℂ) (n : ℤ) (h : α = n / 24) : n27_Qp x α = n27_Qp x (1 / 24) ^ n := by
  rw [h, n27_Qp, n27_Qp, ← Complex.exp_int_mul]; congr 1; ring

lemma n27_h_Ppz (x α : ℂ) (n : ℤ) (h : α = n / 24) : n27_Pp x α = n27_Pp x (1 / 24) ^ n := by
  rw [h, n27_Pp, n27_Pp, ← Complex.exp_int_mul]; congr 1; ring


lemma n27_h_M_ne (hx : x.im < 0) : (-n27_Q x; n27_Q x)_∞ ≠ 0 :=
  V76C.qinf_ne (n27_h_normQ hx) (by rw [norm_neg]; exact n27_h_normQ hx)

lemma n27_h_O_eq (hx : x.im < 0) :
    (n27_Q x; n27_Q x ^ 2)_∞ = ((-n27_Q x; n27_Q x)_∞)⁻¹ :=
  eq_inv_of_mul_eq_one_left (T5.t5d_qodd_mul (n27_h_normQ hx))

lemma n27_h_sqrt2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma n27_h_sqrt2_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'

/-- The `U₋`-component in the proof of Theorem 65: `(−Q; Q)∞(½ + Λ) − i·C·(Q; Q)∞/(2r₀)
= Y − ½κ₋·𝔱(−P)`. -/
theorem n27_h_nm_eq (hx : x.im < 0) :
    (-n27_Q x; n27_Q x)_∞ * (1 / 2 + T5.cLam (n27_Q x)) +
        -(I * n27_h_C x / n27_h_r0 x) / 2 * (n27_Q x; n27_Q x)_∞ =
      n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x) := by
  have hQ0 := n27_h_Q_ne x
  have hQ := n27_h_normQ hx
  have hY : n26_t75_Y (n27_Q x) = (-n27_Q x; n27_Q x)_∞ * (1 / 2 + T5.cLam (n27_Q x)) := by
    rw [n26_t75_Y, n26_t75_lemmaP39 hQ0 hQ]; ring
  have hPi := n27_h_Pi_ne hx
  have hJ : (n27_Q x; n27_Q x)_∞ ≠ 0 := V76C.qinf_ne hQ hQ
  have hg := n27_h_g_mul hx
  rw [hY, n27_h_C_eq hx, n27_h_r0, n27_h_PP hx, n27_kapM, n27_kapP]
  rw [n27_h_eta3 hx]
  rw [n27_h_Qpz x (-(1 / 4)) (-6) (by norm_num), n27_h_Qpz x (5 / 24) 5 (by norm_num),
    n27_h_Qpz x (1 / 24) 1 (by norm_num), n27_h_Ppz x (-(1 / 4)) (-6) (by norm_num),
    n27_h_Ppz x (-(1 / 6)) (-4) (by norm_num), n27_h_Ppz x (-(1 / 12)) (-2) (by norm_num)]
  have hu := n27_h_Qp_ne x (1 / 24)
  have hv := n27_h_Pp_ne x (1 / 24)
  set g := (I * x) ^ (-(1 / 2) : ℂ)
  set g' := (I * x) ^ (1 / 2 : ℂ)
  have hg' : g' ≠ 0 := right_ne_zero_of_mul_eq_one hg
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  linear_combination (-(I * n20_frt (-n27_P x))) * hg


/-- The `U₊`-component in the proof of Theorem 65:
`𝒮/(Q²; Q²)∞ + 𝒜·Q^{1/8}(Q; Q²)∞²/(2r₀) = ½Q^{1/8}(Q; Q²)∞²μ(½) − ½κ₊Δ(−P) + 𝒮/(Q²; Q²)∞`. -/
theorem n27_h_np_eq (hx : x.im < 0) :
    T5.cSS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞ -
        -(n27_h_A x * n27_Qp x (1 / 8) / n27_h_r0 x) / 2 * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 =
      1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
        1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
        n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞ := by
  have hQ0 := n27_h_Q_ne x
  have hQ := n27_h_normQ hx
  have hA : n27_h_A x = n27_h_r0 x * n27_mu x (1 / 2) +
      (1 / 2 * n27_gam x 0 * n27_h_C x + n27_h_E x) := by rw [n27_h_A]; ring
  have hPi := n27_h_Pi_ne hx
  have hM := n27_h_M_ne hx
  rw [hA, n27_h_CE_eq hx, n27_h_r0, n26_t75_cSS_eq hQ0 hQ, n27_kapP, n27_h_O_eq hx,
    n27_h_eta1 hx]
  rw [n27_h_Qpz x (1 / 8) 3 (by norm_num), n27_h_Qpz x (5 / 24) 5 (by norm_num),
    n27_h_Qpz x (1 / 24) 1 (by norm_num), n27_h_Ppz x (-(1 / 4)) (-6) (by norm_num),
    n27_h_Ppz x (-(1 / 6)) (-4) (by norm_num), n27_h_Ppz x (1 / 24) 1 (by norm_num)]
  have hu := n27_h_Qp_ne x (1 / 24)
  have hv := n27_h_Pp_ne x (1 / 24)
  have h2 := n27_h_sqrt2
  have hr := n27_h_sqrt2_ne
  have hJ2 : (n27_Q x ^ 2; n27_Q x ^ 2)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero
    (n18_norm_sq_lt hQ)
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  rw [h2]
  ring


/-- The decomposition `𝒩 = n₊U₊ + n₋U₋` of Theorem 65 (v73), given Theorem 37. -/
theorem n27_h_calN_frame (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a) :
    n27_calN x =
      (1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
          1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
          n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞) • T5.cUp (n27_Q x) +
        (n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) • T5.cUm (n27_Q x) := by
  have hQ0 := n27_h_Q_ne x
  have hQ := n27_h_normQ hx
  have hM := n27_h_M_ne hx
  have hr0 : n27_h_r0 x ≠ 0 := inv_ne_zero (n27_h_Pi_ne hx)
  set a := -(n27_h_A x * n27_Qp x (1 / 8) / n27_h_r0 x) with ha
  set b := -(I * n27_h_C x / n27_h_r0 x) with hb
  set G : ℤ → ℂ := fun i ↦ -(-1) ^ i * n27_Q x ^ zChoose2 i *
    (T5.cPsi (n27_Q x) (-i) + a * V76C.cnu (n27_Q x) (-i) + b * V76C.cUps (n27_Q x) (-i)) /
      (2 * (-n27_Q x; n27_Q x)_∞) with hG
  have hF := T5.t5d_frame hQ0 hQ a b G fun i ↦ rfl
  rw [← n27_h_np_eq hx, ← n27_h_nm_eq hx, ← hF]
  have hG0 : G 0 = -(T5.cPsi (n27_Q x) 0 + a * V76C.cnu (n27_Q x) 0 +
      b * V76C.cUps (n27_Q x) 0) / (2 * (-n27_Q x; n27_Q x)_∞) := by
    simp only [hG, show zChoose2 0 = 0 by decide, neg_zero, zpow_zero]; ring
  have hm1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  have hG1 : G (-1) = n27_Q x * (T5.cPsi (n27_Q x) 1 + a * V76C.cnu (n27_Q x) 1 +
      b * V76C.cUps (n27_Q x) 1) / (2 * (-n27_Q x; n27_Q x)_∞) := by
    simp only [hG, show zChoose2 (-1) = 1 by decide, neg_neg, zpow_one, hm1]; ring
  have hP0b : n27_P0 x * n27_b x = n27_Qp x (1 / 8) / (2 * (-n27_Q x; n27_Q x)_∞) / n27_h_r0 x := by
    rw [eq_div_iff hr0, n27_h_P0b_r0 hx]
  have hu : n27_Qp x (1 / 8) * n27_Qp x (-(1 / 8)) = 1 := by
    rw [n27_h_Qp_add]; simp [n27_Qp]
  rw [n27_h_P41_i hx h37J, hG0, hG1, hP0b, n27_h_nvec, n27_h_v0, n27_h_v1, ha, hb]
  ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> field_simp
  · linear_combination (-(n27_h_r0 x * T5.cPsi (n27_Q x) 0) +
      n27_h_C x * I * V76C.cUps (n27_Q x) 0) * hu
  · linear_combination (n27_h_r0 x * T5.cPsi (n27_Q x) 1 -
      n27_h_C x * I * V76C.cUps (n27_Q x) 1) * hu


/-! ### Theorem 67 -/

lemma n27_h_R_eq (x : ℂ) : n27_R x = n27_Qp x (1 / 2) := by
  rw [n27_R, n27_Qp]; congr 1; ring

lemma n27_h_R_sq (x : ℂ) : n27_R x ^ 2 = n27_Q x := by
  rw [n27_h_R_eq, sq, n27_h_Qp_half_sq]

lemma n27_h_normR (hx : x.im < 0) : ‖n27_R x‖ < 1 := by
  have h : ‖n27_R x‖ ^ 2 < 1 := by rw [← norm_pow, n27_h_R_sq]; exact n27_h_normQ hx
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp h

lemma n27_h_R_ne (x : ℂ) : n27_R x ≠ 0 := Complex.exp_ne_zero _

/-- Jacobi's `φ(R)⁴ − φ(−R)⁴ = 16R·ψ(Q)⁴`, `ψ(Q) = (Q; Q)∞(−Q; Q)∞²`, at `R = Q^{1/2}`. -/
lemma n27_h_jacobi (hx : x.im < 0) :
    n14_phi (n27_R x) ^ 4 = n14_phi (-n27_R x) ^ 4 +
      16 * n27_R x * (n27_Q x; n27_Q x)_∞ ^ 4 * (-n27_Q x; n27_Q x)_∞ ^ 8 := by
  have hR0 := n27_h_R_ne x
  have hR := n27_h_normR hx
  have h1 := n18_phi_eq_prod hR0 hR
  have h2 := n18_phi_neg_eq_prod hR0 hR
  have h3 := qPochhammerInf_quartic hR0 hR
  rw [h1, h2, ← n27_h_R_sq]
  linear_combination qPochhammerInf (n27_R x ^ 2) (n27_R x ^ 2) ^ 4 * h3

/-- The `U₊`-component in the proof of Theorem 67, given Theorem 49 of v65 (third form):
`½Q^{1/8}(Q; Q²)∞²μ(½) − ½κ₊Δ(−P) + 𝒮/(Q²; Q²)∞ = X − ½κ₊W(−P)`. -/
theorem n27_h_np_X (hx : x.im < 0)
    (h49 : n27_mu x (1 / 2) = cexp (π * I * x / 4) * n14_frakm (n27_R x ^ 2) -
      I * n27_cc x * n27_Pp x (-(1 / 4)) * n14_frakm (n27_P x ^ 2) -
      cexp (π * I * x / 4) * n14_phi (n27_R x) ^ 4 / (4 * (n27_R x ^ 2; n27_R x ^ 2)_∞ ^ 3)) :
    1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
        1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
        n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞ =
      n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x) := by
  have hQ0 := n27_h_Q_ne x
  have hQ := n27_h_normQ hx
  have hP0 := n27_h_P_ne x
  have hP := n27_h_normP hx
  have hM := n27_h_M_ne hx
  have hJ : (n27_Q x; n27_Q x)_∞ ≠ 0 := V76C.qinf_ne hQ hQ
  have hJ2 : (n27_Q x ^ 2; n27_Q x ^ 2)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero
    (n18_norm_sq_lt hQ)
  have hPi := n27_h_Pi_ne hx
  have hX := (n18_theorem66 hQ0 hQ).1
  have hev := n18_phiEv_eq (n27_h_R_sq x)
  have hW := n18_W_sub_Delta (t := -n27_P x) (neg_ne_zero.mpr hP0) (by rwa [norm_neg])
  simp only [neg_neg, neg_sq] at hW
  have hW' : n18_W (-n27_P x) = n18_Delta (n27_P x) +
      2 * n14_frakm (n27_P x ^ 2) / (n27_P x; n27_P x ^ 2)_∞ ^ 2 -
      (n27_P x; n27_P x ^ 2)_∞ ^ 6 * (n27_P x ^ 2; n27_P x ^ 2)_∞ / 4 := by
    linear_combination hW
  have hcc : I * n27_cc x = -(I * x) ^ (-(1 / 2) : ℂ) := by
    rw [← n27_h_cc hx]; ring
  have hexp : cexp (π * I * x / 4) = n27_Qp x (-(1 / 8)) := by rw [n27_Qp]; congr 1; ring
  have hg := n27_h_g_mul hx
  have hg' : (I * x) ^ (1 / 2 : ℂ) = ((I * x) ^ (-(1 / 2) : ℂ))⁻¹ :=
    (eq_inv_of_mul_eq_one_right hg)
  have hPi2 : (n27_P x; n27_P x ^ 2)_∞ ^ 2 =
      2 * (n27_Pp x (1 / 24) * n27_Qp x (1 / 24) * (-n27_Q x; n27_Q x)_∞) ^ 2 := by
    rw [n27_h_eta1 hx, mul_pow, mul_pow, mul_pow, n27_h_sqrt2]; ring
  have hPi6 : (n27_P x; n27_P x ^ 2)_∞ ^ 6 =
      8 * (n27_Pp x (1 / 24) * n27_Qp x (1 / 24) * (-n27_Q x; n27_Q x)_∞) ^ 6 := by
    rw [show (n27_P x; n27_P x ^ 2)_∞ ^ 6 = ((n27_P x; n27_P x ^ 2)_∞ ^ 2) ^ 3 by ring, hPi2]
    ring
  rw [hW', hX, h49, hev, n27_h_jacobi hx, hcc, hexp, n27_h_R_sq, hPi2, hPi6, n27_h_eta3 hx, hg',
    n27_kapP, n27_h_O_eq hx, n27_h_R_eq]
  rw [n27_h_Qpz x (1 / 8) 3 (by norm_num), n27_h_Qpz x (-(1 / 8)) (-3) (by norm_num),
    n27_h_Qpz x (5 / 24) 5 (by norm_num), n27_h_Qpz x (1 / 2) 12 (by norm_num),
    n27_h_Qpz x (1 / 24) 1 (by norm_num), n27_h_Ppz x (-(1 / 4)) (-6) (by norm_num),
    n27_h_Ppz x (-(1 / 6)) (-4) (by norm_num), n27_h_Ppz x (-(1 / 12)) (-2) (by norm_num),
    n27_h_Ppz x (1 / 24) 1 (by norm_num)]
  have hu := n27_h_Qp_ne x (1 / 24)
  have hv := n27_h_Pp_ne x (1 / 24)
  have hg0 : (I * x) ^ (-(1 / 2) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hg
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring


/-- `ℳ·G(−P) = ½W(−P)·κ₊U₊ + ½𝔱(−P)·κ₋U₋`, given Theorem 64 of v73. -/
theorem n27_h_calM_G
    (h64p : n27_calM x (n20_Vp (-n27_P x)) = n27_kapP x • T5.cUp (n27_Q x))
    (h64m : n27_calM x (n20_Vm (-n27_P x)) = n27_kapM x • T5.cUm (n27_Q x)) :
    n27_calM x (n20_G (-n27_P x)) =
      (1 / 2 * n18_W (-n27_P x) * n27_kapP x) • T5.cUp (n27_Q x) +
        (1 / 2 * n20_frt (-n27_P x) * n27_kapM x) • T5.cUm (n27_Q x) := by
  rw [n20_G, map_add, map_smul, map_smul, h64p, h64m, smul_smul, smul_smul, add_comm]

/-- **Theorem 67** of v73 (Observation S3 of v72), second statement:
`Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋` for `Im x < 0`.

Scope: conditional. `h37J` is Theorem 37 of v55 for `J` at the two points `a = ½`, `½ + x`
(through Lemma P41 (i)); `h64p`, `h64m` are Theorem 64 of v73 (`ℳ·V_± (−P) = κ_±U_±`); `h49`
is Theorem 49 of v65 in its third form at `τ = x`. Theorem 37 for `I` (`h37I`) is not needed.
Covers: the displayed identity of Theorem 67 (the component form is
`n27_h_theorem67_full`). -/
theorem n27_h_theorem67 (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a)
    (h64p : n27_calM x (n20_Vp (-n27_P x)) = n27_kapP x • T5.cUp (n27_Q x))
    (h64m : n27_calM x (n20_Vm (-n27_P x)) = n27_kapM x • T5.cUm (n27_Q x))
    (h49 : n27_mu x (1 / 2) = cexp (π * I * x / 4) * n14_frakm (n27_R x ^ 2) -
      I * n27_cc x * n27_Pp x (-(1 / 4)) * n14_frakm (n27_P x ^ 2) -
      cexp (π * I * x / 4) * n14_phi (n27_R x) ^ 4 / (4 * (n27_R x ^ 2; n27_R x ^ 2)_∞ ^ 3)) :
    n27_Psi x = n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) := by
  rw [n27_Psi, n27_h_calN_frame hx h37J, n27_h_np_X hx h49, n27_h_calM_G h64p h64m]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring


/-! ### The main statements -/

/-- **Lemma P41** of v73: with `𝐧 = (ν₀, −Qν₁)`, `𝐯₀ = Q^{−1/8}(−Ψ₀, QΨ₁)`,
`𝐯₁ = iQ^{−1/8}(Υ₀, −QΥ₁)` (`n27_h_nvec`, `n27_h_v0`, `n27_h_v1`), `C = C(½)`, `C″ = C″(½)`,
`𝒜 = r₀μ(½) + ½γ(0)C + E(½)`, `𝒜″ = ½γ(0)C″ + E″(½)` (`n27_h_C`, `n27_h_C2`, `n27_h_A`,
`n27_h_A2`; `r₀ = 1/Π`, `n27_h_r0`):
(i) `𝒩 = P₀b·{𝒜·𝐧 + r₀·𝐯₀ + C·𝐯₁}`;
(ii) `(c_a·I(a/b))_{a=½,½+x} = P₀b·{𝒜″·𝐧 + C″·𝐯₁}`, and this is `P` times the second column
of `ℳ`;
(iii) `P₀b·r₀ = Q^{1/8}/(2(−Q; Q)∞)`, `C = −P^{−1/4}𝔱(−P)/(P; P)∞`,
`C″ = P^{−1/4}A₁(−P)/(P; P)∞`, `½γ(0)C + E(½) = ½(ix)^{−1/2}P^{−1/4}·Π·Δ(−P)`,
`𝒜″ = ½(ix)^{−1/2}P^{−1/4}·Π·B₁(−P)`.
Here `Δ(−P)` of v73 is `n18_Delta (n27_P x)` (the `Δ` of v64 in the base `p = P`).

Scope: conditional; `h37J` (Theorem 37 of v55 for `J`) is used for (i), `h37I` (Theorem 37
for `I`) for the first half of (ii); the second half of (ii) and all of (iii) are
unconditional (Theorems 42, 43 and (P) of v60 are used in their formalised forms).
Covers: (i), (ii), (iii), all five values of (iii). -/
theorem n27_h_lemmaP41 (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a)
    (h37I : ∀ a : ℂ, n27_I x 0 (a / n27_b x) = n27_b x * n27_T37I x a) :
    n27_calN x = (n27_P0 x * n27_b x) •
        (n27_h_A x • n27_h_nvec x + n27_h_r0 x • n27_h_v0 x + n27_h_C x • n27_h_v1 x) ∧
      ((n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
          n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
        (n27_P0 x * n27_b x) • (n27_h_A2 x • n27_h_nvec x + n27_h_C2 x • n27_h_v1 x) ∧
      (n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
          n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
        n27_P x • n27_calM x (0, 1)) ∧
      n27_P0 x * n27_b x * n27_h_r0 x = n27_Qp x (1 / 8) / (2 * (-n27_Q x; n27_Q x)_∞) ∧
      n27_h_C x = -(n27_Pp x (-(1 / 4)) * n20_frt (-n27_P x) / (n27_P x; n27_P x)_∞) ∧
      n27_h_C2 x = n27_Pp x (-(1 / 4)) * n20_A1 (-n27_P x) / (n27_P x; n27_P x)_∞ ∧
      1 / 2 * n27_gam x 0 * n27_h_C x + n27_h_E x = 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) *
        n27_Pp x (-(1 / 4)) * (n27_P x; n27_P x ^ 2)_∞ * n18_Delta (n27_P x) ∧
      n27_h_A2 x = 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) *
        (n27_P x; n27_P x ^ 2)_∞ * n20_B1 (-n27_P x) :=
  ⟨n27_h_P41_i hx h37J, n27_h_P41_ii hx h37I, n27_h_P0b_r0 hx, n27_h_C_eq hx, n27_h_C2_eq hx,
    n27_h_CE_eq hx, n27_h_A2_eq hx⟩

/-- **Theorem 65** of v73 (the rigid half): `𝒩 = n₊U₊ + n₋U₋` with
`n₋ = Y − ½κ₋𝔱(−P)` and `n₊ = ½Q^{1/8}(Q; Q²)∞²μ(½) − ½κ₊Δ(−P) + 𝒮/(Q²; Q²)∞`, and these are
the only components of `𝒩` in the basis `U₊`, `U₋` (`det[U₊, U₋] = Q ≠ 0`).
Here `Δ(−P)` of v73 is `n18_Delta (n27_P x)`.

Scope: conditional on Theorem 37 of v55 for `J` at `a = ½`, `½ + x` (`h37J`, through Lemma
P41 (i)). Proposition U of v73 is used in its unconditional form (Theorem 72 of v76,
`T5.t5d_U`), as in v76 §6.
Covers: both formulas of Theorem 65 and the decomposition `𝒩 = n₊U₊ + n₋U₋`. -/
theorem n27_h_theorem65 (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a) :
    n27_calN x =
        (1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
            1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
            n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞) • T5.cUp (n27_Q x) +
          (n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) • T5.cUm (n27_Q x) ∧
      ∀ np nm : ℂ, n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x) →
        np = 1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
            1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
            n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞ ∧
          nm = n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x) := by
  have hN := n27_h_calN_frame hx h37J
  refine ⟨hN, fun np nm h ↦ ?_⟩
  have hd : (T5.cUp (n27_Q x)).1 * (T5.cUm (n27_Q x)).2 -
      (T5.cUp (n27_Q x)).2 * (T5.cUm (n27_Q x)).1 ≠ 0 := by
    rw [n27_h_frame_det (n27_h_Q_ne x) (n27_h_normQ hx)]; exact n27_h_Q_ne x
  exact n27_h_frame_unique hd (h.symm.trans hN)

/-- **Theorem 67** of v73 (Observation S3 of v72), full statement: the components of `𝒩` in
the basis `U₊`, `U₋` are `n₊ = X − ½κ₊W(−P)` and `n₋ = Y − ½κ₋𝔱(−P)` (and no others), and
`Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋`.

Scope: conditional. `h37J` is Theorem 37 of v55 for `J` at `a = ½`, `½ + x`; `h49` is Theorem
49 of v65 in its third form at `τ = x` (used for `n₊`); `h64p`, `h64m` are Theorem 64 of v73
(used only for `Ψ`). Theorem 66 of v73, Theorem 47 of v64 (`W − Δ`), the laws of `η` and
Jacobi's quartic identity are used in their formalised (unconditional) forms.
Covers: `n₊ = X − ½κ₊W(−P)`, `n₋ = Y − ½κ₋𝔱(−P)` (Theorem 65), uniqueness of the components,
and `Ψ = X·U₊ + Y·U₋`. -/
theorem n27_h_theorem67_full (hx : x.im < 0)
    (h37J : ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a)
    (h64p : n27_calM x (n20_Vp (-n27_P x)) = n27_kapP x • T5.cUp (n27_Q x))
    (h64m : n27_calM x (n20_Vm (-n27_P x)) = n27_kapM x • T5.cUm (n27_Q x))
    (h49 : n27_mu x (1 / 2) = cexp (π * I * x / 4) * n14_frakm (n27_R x ^ 2) -
      I * n27_cc x * n27_Pp x (-(1 / 4)) * n14_frakm (n27_P x ^ 2) -
      cexp (π * I * x / 4) * n14_phi (n27_R x) ^ 4 / (4 * (n27_R x ^ 2; n27_R x ^ 2)_∞ ^ 3)) :
    n27_calN x = (n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x)) • T5.cUp (n27_Q x) +
        (n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) • T5.cUm (n27_Q x) ∧
      (∀ np nm : ℂ, n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x) →
        np = n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x) ∧
          nm = n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) ∧
      n27_Psi x = n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) := by
  obtain ⟨hN, hU⟩ := n27_h_theorem65 hx h37J
  rw [n27_h_np_X hx h49] at hN hU
  exact ⟨hN, hU, n27_h_theorem67 hx h37J h64p h64m h49⟩

end MockTheta.N27
