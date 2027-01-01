module

public import MockTheta.N73DP50b
public import QSeries.Analytic.FactorThrough
import Mathlib.Tactic

/-!
# Lemma P50 of v83 (the image of the flat solution, `y = −q`)

Notation of `MockTheta.N73DP50b`. Lemma P50 in the normalisation `𝒦ᴱ` (`n73d_P50`):
`𝒦ᴱ_0[n⁰_P] = κ₀·n⁰_Q` off `½ + ℤ + xℤ`. The proof is v83's in the regularised form:

* `X = D·Ŷ − K·Ẑ` is entire, has period `1` and solves `z·X(a) − z·X(a + x) − Q·X(a + 2x) = 0`
  (from `L·(D·𝒦ᴱ[n_P] − K·n_Q) = 0`, multiplied by `j(−z; Q)`);
* `X(½) = X(½ + x) = 0` by Theorem 64 of v73 (`n73d_P50_vals`), so `X` vanishes on `½ + ℤ + xℤ`
  (the recursion of the residues);
* `X/j(−z; Q)` is entire (the zeros of `j(−z; Q)` are simple, `n73d_JA_deriv`), has period `1`
  and solves `L·u = 0`; by Lemma P60 it vanishes (Lemma U0 of v31 in v83).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x : ℂ}

/-- `D = (Q;Q²)∞·(P;P²)∞·r·G(½)`. -/
def n73d_D50 (x : ℂ) : ℂ :=
  qPochhammerInf (n73e_Q x) (n73e_Q x ^ 2) * qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
    n73d_r x * n73d_GA x (1 / 2)

/-- `K = κ₊/(b·e^{2πix/8}·P₀)`. -/
def n73d_K50 (x : ℂ) : ℂ := n27_kapP x / (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x)

lemma n73d_D50_ne (hx : x.im < 0) : n73d_D50 x ≠ 0 := by
  have hQ := n73d_norm_Q hx
  have hP : ‖n73e_P x‖ < 1 := by
    have h := n73d_norm_P2 hx
    rw [norm_pow] at h
    nlinarith [norm_nonneg (n73e_P x)]
  have hQ2 : ‖n73e_Q x ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (n73e_Q x)]
  unfold n73d_D50
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (n20c_Pinf_ne_zero hQ2 hQ)
    (n20c_Pinf_ne_zero (n73d_norm_P2 hx) hP)) (n73d_r_ne hx)) (n73d_GA_ne x _)

/-- **The values at `a = ½, ½ + x`** (the residues of v83): `D·Ŷ = K·Ẑ` there, by Theorem 64 of
v73, the product formulas (P) and Lemma P37 over `ℂ`. -/
theorem n73d_P50_vals (hx : x.im < 0) :
    n73d_D50 x * n73d_Yh x (1 / 2) = n73d_K50 x * n73d_Zh x (1 / 2) ∧
      n73d_D50 x * n73d_Yh x (1 / 2 + x) = n73d_K50 x * n73d_Zh x (1 / 2 + x) := by
  have hs := n33_lower_slit hx
  have hPP : n27_P x = n73e_P x := rfl
  have hQQ : n27_Q x = n73e_Q x := rfl
  have hP2 := n73d_norm_P2 hx
  have hP : ‖n73e_P x‖ < 1 := by
    rw [norm_pow] at hP2; nlinarith [norm_nonneg (n73e_P x)]
  have hP0 := n73e_P_ne (x := x)
  have hQ0 := n73d_eQ_ne x
  have hA1 := n20_P_A1 (t := -n73e_P x) (neg_ne_zero.2 hP0) (by rwa [norm_neg])
  have hA0 := n20_P_A0 (t := -n73e_P x) (neg_ne_zero.2 hP0) (by rwa [norm_neg])
  simp only [neg_neg, neg_sq] at hA1 hA0
  rw [n73d_nu_zero] at hA1
  rw [n73d_nu_one] at hA0
  have t64 := (n27_theorem64 hx).1
  have e1 := congrArg Prod.fst t64
  have e2 := congrArg Prod.snd t64
  simp only [n27_calM, n27_lin_apply, n20_Vp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hPP, hQQ, n73e_n27_b hs, hA1, hA0] at e1 e2
  obtain ⟨p1, p2⟩ := T5.t5d_P37 (n73d_norm_Q hx)
  have hv1 := n73d_Yh_T1 hx (n73d_T_half x)
  have hv2 := n73d_Yh_T1 hx (n73d_T_halfx hx)
  rw [n73d_GA_halfx hx] at hv2
  have i01 : n73e_i0E x 0 (1 / 2) = -(n27_ca x (1 / 2) /
      (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) * n27_I x 0 ((1 / 2 - 1) / z9_b x)) := by
    rw [n73e_i0E, n73d_nuE_zero hs, n73d_wt_zero, sub_zero, n73d_FI_eq hx, mul_one]
  have i11 : n73e_i1E x 0 (1 / 2) = n27_ca x (1 / 2) /
      (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) * (n73e_P x)⁻¹ *
        n27_I x 0 (1 / 2 / z9_b x) := by
    rw [n73e_i1E, n73d_nuE_zero hs, n73d_wt_zero, sub_zero, n73d_FI_eq hx, n73d_T_half]; ring
  have i02 : n73e_i0E x 0 (1 / 2 + x) = -(n27_ca x (1 / 2 + x) /
      (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) *
        n27_I x 0 ((1 / 2 + x - 1) / z9_b x)) := by
    rw [n73e_i0E, n73d_nuE_zero hs, n73d_wt_zero, sub_zero, n73d_FI_eq hx, mul_one]
  have i12 : n73e_i1E x 0 (1 / 2 + x) = n27_ca x (1 / 2 + x) /
      (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) * (n73e_P x)⁻¹ *
        n27_I x 0 ((1 / 2 + x) / z9_b x) := by
    rw [n73e_i1E, n73d_nuE_zero hs, n73d_wt_zero, sub_zero, n73d_FI_eq hx, n73d_T_halfx hx]
    ring
  rw [i01, i11] at hv1
  rw [i02, i12] at hv2
  set C3 := z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x
  set O := qPochhammerInf (n73e_Q x) (n73e_Q x ^ 2)
  set Pi := qPochhammerInf (n73e_P x) (n73e_P x ^ 2)
  constructor
  · rw [n73d_Zh_half, p1]
    unfold n73d_D50 n73d_K50
    linear_combination O * Pi * hv1 + O / C3 * e1
  · rw [n73d_Zh_halfx]
    apply mul_left_cancel₀ (neg_ne_zero.2 hQ0)
    unfold n73d_D50 n73d_K50
    linear_combination O * Pi * hv2 + O / C3 * e2 - n27_kapP x / C3 * p2

lemma n73d_hE_zero (hx : x.im < 0) (k : ℤ) : -n73e_E 0 ≠ n73e_Q x ^ k := by
  intro h
  rw [n73d_E_zero] at h
  have hn := congrArg norm h
  simp only [norm_neg, norm_one, norm_zpow] at hn
  have h0 : 0 < ‖n73e_Q x‖ := norm_pos_iff.2 (n73d_eQ_ne x)
  have hk : k = 0 := (zpow_right_strictAnti₀ h0 (n73d_norm_Q hx)).injective
    (show ‖n73e_Q x‖ ^ k = ‖n73e_Q x‖ ^ (0 : ℤ) by rw [← hn, zpow_zero])
  rw [hk, zpow_zero] at h
  norm_num at h

/-- **Lemma P50** (v83), in the normalisation `𝒦ᴱ`: for `Im x < 0` there is `κ₀` with
`𝒦ᴱ_0[n⁰_P] = κ₀·n⁰_Q` off `½ + ℤ + xℤ`, where `𝒦ᴱ_0[n] = i₀ᴱ·n(−T) + i₁ᴱ·n(−T/P²)` and
`i₀ᴱ, i₁ᴱ` are the integrals `i₀, i₁` of v83 with `c_a` replaced by `ν°(a) = c_a/(b·e^{2πix/8}·P₀)`
(`n73d_nuE_zero`), `n⁰_P(w) = ρ_{P²}(P/w)/j(−w; P²)`, `n⁰_Q(z) = ρ_Q(−1/z)/j(−z; Q)`.
Scope: the normalisation differs from v83's `𝒦[n_P] = κ·n_Q` by the constant factor
`b·e^{2πix/8}·P₀ ≠ 0`, so the two statements are equivalent; the value of `κ` and the first two
clauses (`n_Q`, `n_P` solve the homogeneous equations: `n73d_LE_nQ`, `n73d_nP_eq`) are not part of
this statement. The proof uses Theorem 64 of v73 (`n27_theorem64`), as in v83.
[formalises: v83 Lemma P50 (proportionality)] -/
theorem n73d_lemmaP50 (hx : x.im < 0) : n73d_P50 x := by
  have hs := n33_lower_slit hx
  have hx' : x.im ≠ 0 := hx.ne
  have hQ0 := n73d_eQ_ne x
  have hD := n73d_D50_ne hx
  set D := n73d_D50 x
  set K := n73d_K50 x
  set W : ℂ → ℂ := fun a ↦
    D * n73d_KE x 0 (n73d_nP x 0) a - K * n73d_nQ x 0 (cexp (2 * π * I * a)) with hWdef
  set X : ℂ → ℂ := fun a ↦ D * n73d_Yh x a - K * n73d_Zh x a with hXdef
  have hXd : Differentiable ℂ X :=
    ((n73d_Yh_diff hx).const_mul D).sub ((n73d_Zh_diff hx).const_mul K)
  have hXW : ∀ a, a ∉ n73d_L x (1 / 2) → X a = W a * n73d_JA x a := by
    intro a ha
    have hJ := n73d_JA_ne hx ha
    simp only [hXdef, hWdef, n73d_KE_Yh hx ha, n73d_nQ_Zh]
    field_simp
  have hKE := n73d_KE_eq hs (n := n73d_nP x 0) (fun w hw ↦ n73d_nP_eq hx hw)
  have hW1 : ∀ a, W (a + 1) = W a := by
    intro a
    simp only [hWdef, (hKE a).1, n73d_exp_add_one]
  have hWL : ∀ a, n73e_LE x 0 W a = 0 := by
    intro a
    have h1 := (hKE a).2
    have h2 := n73d_LE_nQ (c₀ := 0) hx a
    unfold n73e_LE at h1 h2 ⊢
    simp only [hWdef]
    linear_combination D * h1 - K * h2
  have hX1 : ∀ a, X (a + 1) = X a :=
    n73d_eq_of_countable (hXd.continuous.comp (continuous_id.add continuous_const))
      hXd.continuous (n73d_L_countable x (1 / 2)) fun a ha ↦ by
        rw [hXW _ (n73d_L_add_one ha), hXW a ha, hW1, n73d_JA_add_one]
  have hXc : Continuous X := hXd.continuous
  have hXe : ∀ a, cexp (2 * π * I * a) * X a - cexp (2 * π * I * a) * X (a + x) -
      n73e_Q x * X (a + 2 * x) = 0 := by
    refine n73d_eq_of_countable (by fun_prop) continuous_const (n73d_L_countable x (1 / 2))
      fun a ha ↦ ?_
    have hl := hWL a
    unfold n73e_LE at hl
    rw [n73d_E_zero, one_mul] at hl
    rw [hXW a ha, hXW _ (n73d_L_add_x ha), hXW _ (n73d_L_add_two_x ha), n73d_JA_add_x hx,
      n73d_JA_add_two_x hx]
    set z := cexp (2 * π * I * a)
    set J := n73d_JA x a
    have key : n73e_Q x * (z / n73e_Q x ^ 2 * (z / n73e_Q x * J)) = z * (z / n73e_Q x ^ 2 * J) := by
      field_simp
    linear_combination z * J * hl - W (a + 2 * x) * key
  -- the values on the lattice
  obtain ⟨v1, v2⟩ := n73d_P50_vals hx
  have hlat : ∀ k : ℤ, X (1 / 2 + k * x) = 0 ∧ X (1 / 2 + (k + 1) * x) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      simp only [Int.cast_zero, zero_mul, add_zero, zero_add, one_mul, hXdef]
      exact ⟨by linear_combination v1, by linear_combination v2⟩
    | succ i ih =>
      push_cast at ih ⊢
      refine ⟨ih.2, ?_⟩
      have h := hXe (1 / 2 + (i : ℂ) * x)
      rw [show 1 / 2 + (i : ℂ) * x + x = 1 / 2 + ((i : ℂ) + 1) * x by ring,
        show 1 / 2 + (i : ℂ) * x + 2 * x = 1 / 2 + ((i : ℂ) + 1 + 1) * x by ring,
        ih.1, ih.2] at h
      have := mul_eq_zero.1 (show n73e_Q x * X (1 / 2 + ((i : ℂ) + 1 + 1) * x) = 0 by
        linear_combination -h)
      exact this.resolve_left hQ0
    | pred i ih =>
      push_cast at ih ⊢
      refine ⟨?_, by convert ih.1 using 3; ring⟩
      have h := hXe (1 / 2 + (-(i : ℂ) - 1) * x)
      rw [show 1 / 2 + (-(i : ℂ) - 1) * x + x = 1 / 2 + -(i : ℂ) * x by ring,
        show 1 / 2 + (-(i : ℂ) - 1) * x + 2 * x = 1 / 2 + (-(i : ℂ) + 1) * x by ring,
        ih.1, ih.2] at h
      have := mul_eq_zero.1 (show cexp (2 * π * I * (1 / 2 + (-(i : ℂ) - 1) * x)) *
        X (1 / 2 + (-(i : ℂ) - 1) * x) = 0 by linear_combination h)
      exact this.resolve_left (Complex.exp_ne_zero _)
  have hper : Function.Periodic X 1 := hX1
  have hL : ∀ u, u ∈ n73d_L x (1 / 2) → X u = 0 := by
    rintro u ⟨m, n, rfl⟩
    have := (hper.int_mul m) (1 / 2 + n * x)
    rw [mul_one] at this
    rw [show 1 / 2 + (m : ℂ) + n * x = 1 / 2 + n * x + m by ring, this]
    exact (hlat n).1
  -- the quotient
  obtain ⟨hV, hVX⟩ := QSeries.Analytic.differentiableOn_div_of_simple_zeros isOpen_univ
    hXd.differentiableOn (n73d_JA_diff hx).differentiableOn
    fun u _ h0 ↦ ⟨hL u (n73d_JA_zero hx h0), n73d_JA_deriv hx h0⟩
  set V : ℂ → ℂ := fun u ↦ if n73d_JA x u = 0 then deriv X u / deriv (n73d_JA x) u
    else X u / n73d_JA x u with hVdef
  have hVd : Differentiable ℂ V := fun u ↦ (hV u (mem_univ u)).differentiableAt
    (isOpen_univ.mem_nhds (mem_univ u))
  have hVW : ∀ a, a ∉ n73d_L x (1 / 2) → V a = W a := by
    intro a ha
    have hJ := n73d_JA_ne hx ha
    simp only [hVdef, hJ, ite_false, hXW a ha]
    field_simp
  have hV1 : ∀ a, V (a + 1) = V a :=
    n73d_eq_of_countable (hVd.continuous.comp (continuous_id.add continuous_const))
      hVd.continuous (n73d_L_countable x (1 / 2)) fun a ha ↦ by
        rw [hVW _ (n73d_L_add_one ha), hVW a ha, hW1]
  have hVc := hVd.continuous
  have hVL : ∀ a, n73e_LE x 0 V a = 0 := by
    refine n73d_eq_of_countable ?_ continuous_const (n73d_L_countable x (1 / 2)) fun a ha ↦ ?_
    · unfold n73e_LE; fun_prop
    · have := hWL a
      unfold n73e_LE at this ⊢
      rw [hVW a ha, hVW _ (n73d_L_add_x ha), hVW _ (n73d_L_add_two_x ha), this]
  obtain ⟨-, h0⟩ := n73d_vanish hx (c₀ := 0) (n73d_hE_zero hx) hVd hV1 hVL
  refine ⟨K / D, fun a ha ↦ ?_⟩
  have hw : W a = 0 := by rw [← hVW a ha]; exact h0 a
  simp only [hWdef] at hw
  field_simp
  linear_combination hw

/-- **Theorem 89** (v88), given Theorem 64 of v73 only through Lemma P50 (`n73d_lemmaP50`, which
uses `n27_theorem64`): no hypothesis beyond the statement of v88. Let `Im x < 0`, `κ̂ > −½`,
`y ∉ q^ℕ` (`y = −E·q`, `q = e^{2πix}`: the condition is `−E ∉ q^ℕ₀`), and a line admissible for
the strip `0` (one exists by `n73e_adm_of_kh`). For every direction `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`, and every `a ∉ ½ − α + ℤ + xℤ`:

  `f_μ(e^{2πia}) = ν_y(a)·[J₀ − w̃·I((a₁−1)/b)·g_ν(−T) + w̃P⁻¹T·I(a₁/b)·g_ν(−T/P²)]`.

Scope: the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are left out; the sums are
`n20_g` (`n73d_f`, `n73d_g`), the right side is `n73e_Phi`, `I = n33_FI` (Proposition Q (i) of
v30 enters through Lemma P57), `J₀` along the given line (Proposition M (iii) of v35).
[formalises: v88 Theorem 89] -/
theorem n73d_theorem89_full (hx : x.im < 0) {c₀ : ℂ} (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ 0 δ h₀) {α : ℂ} (hα : α ∉ n73d_L x 0) (a : ℂ)
    (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73d_f x c₀ (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a :=
  n73d_theorem89_of_P50 hx hk hy ha (n73d_lemmaP50 hx) hα a haα

/-- **Lemma P59** (v88), the proportionality: `𝒦_y[n_P] = κ_y·n_Q` off `½ + ℤ + xℤ` and
`c₀ + ½ + ℤ + xℤ`, for every `c₀` and `Im x < 0`, with `κ_y = Φ_b(s₀)·κ₀`.
Scope: the value of `κ_y` in the form of v88 is not stated; the first two clauses are
`n73d_LE_nQ` and `n73d_nP_eq`. The tagged form, off `½ + ℤ + xℤ` only and with the first two
clauses, is `n73d_lemmaP59_main` (`MockTheta.N73DCor`). -/
theorem n73d_lemmaP59_full (hx : x.im < 0) {c₀ : ℂ} :
    ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)) :=
  n73d_lemmaP59 hx (n73d_lemmaP50 hx)

end MockTheta.N73
