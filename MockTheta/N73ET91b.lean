module

public import MockTheta.N73ET91a
public import MockTheta.N73DTheta
public import MockTheta.N20T90b
import Mathlib.Tactic

/-!
# v89 Theorem 91 (b) for `𝒰_μ`: the order `δ⁰` of Theorem 89 at `c₀ = ½ + δ`

Notation of `MockTheta.N73ET91a`. Instead of the Laurent expansion of the text we use the identity
`K^Q(z; μ, E(c₀)) = N_X(c₀)·ν°(a, c₀)·[ℬ₀(c₀) + 𝒦^♯_{c₀}[G_{c₀}](a)]` of holomorphic functions of
`c₀` near `½` (Theorem 89 multiplied by `(1 + E)(−EQ; Q)∞`, `n73e_T89_K`), where
`N_X(c₀) = (e^{πi(1+2c₀)/x}; P²)∞` and `ν° = n39_nuE`; its value at `½` is Theorem 91 (a), its
derivative at `½` is the order `δ⁰`. With the `a`-derivative of (a) (the derivatives of the
integrals cancel), the Jacobi transformation of the `q`-logarithm `λ` (`n73e_lam_jt`) and (λ1)
this gives `𝒰^Q_μ = L[𝒰^P_ν]` (`n73e_theorem91_b_U`).

* `n73e_L91`: `L[g](a) = N(a)·{ℬ₀′(½) − (2πi/x)·𝒦^♯[g](a)}` along an admissible line;
* `n73e_lam_jt`: `λ_P(e^{2πiβ/x}) = x·λ_Q(e^{2πiβ}) − β + ½ − x/2`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39 QSeries.AppellLerch QSeries.Analytic

variable {x : ℂ}

/-! ### Definitions -/

/-- `L[g](a) = N(a)·{ℬ₀′(½) − (2πi/x)·𝒦^♯[g](a)}` (v89), `ℬ₀` along the line `(δ, h₀)`. -/
def n73e_L91 (x : ℂ) (δ h₀ : ℝ) (g : ℂ → ℂ) (a : ℂ) : ℂ :=
  n73e_N91 x a * (deriv (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2) -
    2 * π * I / x * n73e_Ksh x (1 / 2) g a)

/-- `c₁(B) = Σ_{k≥1} Bᵏ/(1 − Bᵏ)`. -/
def n73e_c1 (B : ℂ) : ℂ := ∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))

/-! ### The algebra of the order `δ⁰` -/

/-- The linear algebra of the proof of Theorem 91 (b) for `𝒰`. -/
lemma n73e_alg91 (JQ JP K1Q RQ dRQ z M nu nuc nua Nfd c1 Bd A1 A2 I1 I0 dI1 dI0 R1 R2 dR1 dR2
    K11 K12 w1 w2 lQmz lQm lP1 lP2 lPn N x a α : ℂ) (hx : x ≠ 0) (hJ : JQ ≠ 0)
    (h0 : JQ * RQ = M * (A1 * I1 * R1 - A2 * I0 * R2))
    (hi : -(2 * π * I) * JQ * K1Q = Nfd * nu * (A1 * I1 * R1 - A2 * I0 * R2) +
      JP * nuc * (A1 * I1 * R1 - A2 * I0 * R2) + M * (Bd + ((2 * π * I / x) * A1 * I1 * R1 +
        A1 * (-dI1) * R1 + A1 * I1 * (-(2 * π * I / x) * (K11 - c1 * R1)) -
        ((2 * π * I / x) * A2 * I0 * R2 + A2 * (-dI0) * R2 +
          A2 * I0 * (-(2 * π * I / x) * (K12 - c1 * R2))))))
    (hii : 2 * π * I * z * dRQ * JQ = JP * nua * (A1 * I1 * R1 - A2 * I0 * R2) +
      M * ((2 * π * I / x) * A1 * I1 * R1 + A1 * dI1 * R1 +
        A1 * I1 * (dR1 * ((2 * π * I / x) * w1)) - ((4 * π * I / x) * A2 * I0 * R2 +
          A2 * dI0 * R2 + A2 * I0 * (dR2 * ((2 * π * I / x) * w2)))))
    (hM : M = JP * nu) (hNfd : Nfd = -(2 * π * I / x) * c1 * JP)
    (hnuc : nuc = (π * I / x - 2 * π * I * a / x) * nu) (hnua : nua = (-(π * I) - π * I / x) * nu)
    (hN : N * (-(2 * π * I) * JQ) = M)
    (hl1 : lP1 = x * lQmz - a - α + 2 - x / 2) (hl2 : lP2 = lP1 + 1)
    (hln : lPn = x * lQm - α + 1 / 2 - x / 2) :
    K1Q - (z * dRQ + (lQmz - lQm + 1 / 2) * RQ) =
      N * (Bd - (2 * π * I / x) * (A1 * I1 * (K11 - (w1 * dR1 + (lP1 - lPn + 1 / 2) * R1)) -
        A2 * I0 * (K12 - (w2 * dR2 + (lP2 - lPn + 1 / 2) * R2)))) := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  subst hM hNfd hnuc hnua hl2 hl1 hln
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 hπ) hJ)
  linear_combination (norm := skip) hi + hii + 2 * π * I * (lQmz - lQm + 1 / 2) * h0 -
    (Bd - (2 * π * I / x) * (A1 * I1 * (K11 - (w1 * dR1 + ((x * lQmz - a - α + 2 - x / 2) -
      (x * lQm - α + 1 / 2 - x / 2) + 1 / 2) * R1)) -
        A2 * I0 * (K12 - (w2 * dR2 + ((x * lQmz - a - α + 2 - x / 2) + 1 -
          (x * lQm - α + 1 / 2 - x / 2) + 1 / 2) * R2)))) * hN
  field_simp
  ring

/-! ### Elementary derivatives -/

lemma n73e_hasDerivAt_E (c : ℂ) : HasDerivAt n73e_E (n73e_E c * (2 * π * I)) c := by
  have h := ((hasDerivAt_id c).const_mul (2 * π * I)).cexp
  unfold n73e_E
  convert h using 1 <;> simp

lemma n73e_hasDerivAt_wt (x c : ℂ) :
    HasDerivAt (n73e_wt x) (n73e_wt x c * (2 * π * I / x)) c := by
  have h := (((hasDerivAt_id c).const_mul (2 * π * I)).div_const x).cexp
  unfold n73e_wt
  convert h using 1
  · funext c; simp
  · simp

lemma n73e_hasDerivAt_T (x a : ℂ) :
    HasDerivAt (n73e_T x) (n73e_T x a * (2 * π * I / x)) a := by
  have h := ((((hasDerivAt_id a).const_mul 2).sub_const 1).const_mul (π * I)).div_const x |>.cexp
  unfold n73e_T
  convert h using 1
  · funext c; simp
  · simp; ring

lemma n73e_hasDerivAt_nuE_c (x a c : ℂ) :
    HasDerivAt (fun c ↦ n39_nuE x a c)
      (n39_nuE x a c * (2 * π * I * c / x - 2 * π * I * a / x)) c := by
  have h1 : HasDerivAt (fun c : ℂ ↦ π * I * c ^ 2 / x - 2 * π * I * a * c / x)
      (2 * π * I * c / x - 2 * π * I * a / x) c := by
    have := ((((hasDerivAt_id c).pow 2).const_mul (π * I)).div_const x).sub
      (((hasDerivAt_id c).const_mul (2 * π * I * a)).div_const x)
    convert this using 1
    · funext c; simp
    · simp; ring
  have h := ((h1.cexp).const_mul (I * cexp (-(π * I * a)))).div_const
    (z9_b x * cexp (2 * π * I * x / 8))
  unfold n39_nuE
  convert h using 1
  ring

lemma n73e_hasDerivAt_nuE_a (x a c : ℂ) :
    HasDerivAt (fun a ↦ n39_nuE x a c)
      (n39_nuE x a c * (-(π * I) - 2 * π * I * c / x)) a := by
  have h1 : HasDerivAt (fun a : ℂ ↦ -(π * I * a) + (π * I * c ^ 2 / x - 2 * π * I * a * c / x))
      (-(π * I) - 2 * π * I * c / x) a := by
    have := (((hasDerivAt_id a).const_mul (π * I)).neg).add
      (HasDerivAt.const_sub (π * I * c ^ 2 / x)
        ((((hasDerivAt_id a).const_mul (2 * π * I)).mul_const c).div_const x))
    convert this using 1
    · funext a; simp only [Pi.add_apply, Pi.neg_apply, id]
    · ring
  have h := ((h1.cexp).const_mul I).div_const (z9_b x * cexp (2 * π * I * x / 8))
  unfold n39_nuE
  convert h using 1
  · funext a; rw [mul_assoc I, ← Complex.exp_add]
  · rw [mul_assoc I, ← Complex.exp_add]; ring

/-! ### The Jacobi transformation of `λ` -/

/-- `λ_P(e^{2πiβ/x}) = x·λ_Q(e^{2πiβ}) − β + ½ − x/2` (the logarithmic derivative of
`n73d_jt`). -/
lemma n73e_lam_jt (hx : x.im < 0) (β : ℂ)
    (hj : jTheta (n73e_Q x) (cexp (2 * π * I * β)) ≠ 0) :
    n20_lam (n73e_P x ^ 2) (cexp (2 * π * I * β / x)) =
      x * n20_lam (n73e_Q x) (cexp (2 * π * I * β)) - β + 1 / 2 - x / 2 := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hcr := n73d_cr hx0
  set C : ℂ := (I * x) ^ (-(1 / 2) : ℂ)
  have hC : C ≠ 0 := left_ne_zero_of_mul_eq_one hcr
  set e : ℂ → ℂ := fun w ↦ cexp (2 * π * I * w)
  set e' : ℂ → ℂ := fun w ↦ cexp (2 * π * I * w / x)
  set ge : ℂ → ℂ := fun w ↦ cexp (π * I * (w - 1 / 2 + x / 2) ^ 2 / x)
  have hjt : ∀ w, jTheta (n73e_Q x) (e w) = C * ge w * jTheta (n73e_P x ^ 2) (e' w) :=
    fun w ↦ n73d_jt hx w
  have he : HasDerivAt e (e β * (2 * π * I)) β := by
    have := ((hasDerivAt_id β).const_mul (2 * π * I)).cexp
    convert this using 1 <;> simp [e]
  have he' : HasDerivAt e' (e' β * (2 * π * I / x)) β := by
    have := (((hasDerivAt_id β).const_mul (2 * π * I)).div_const x).cexp
    convert this using 1
    · funext w; simp [e']
    · simp [e']
  have hge : HasDerivAt ge (ge β * (2 * π * I * (β - 1 / 2 + x / 2) / x)) β := by
    have := ((((hasDerivAt_id β).sub_const (1 / 2 : ℂ)).add_const (x / 2)).pow 2
      |>.const_mul (π * I)).div_const x |>.cexp
    convert this using 1
    · funext w; simp [ge]
    · simp [ge]; ring
  have hjP : jTheta (n73e_P x ^ 2) (e' β) ≠ 0 := by
    intro h0; apply hj; rw [show cexp (2 * π * I * β) = e β from rfl, hjt, h0, mul_zero]
  have hd1 : HasDerivAt (fun w ↦ jTheta (n73e_Q x) (e w))
      (deriv (jTheta (n73e_Q x)) (e β) * (e β * (2 * π * I))) β :=
    (differentiableAt_jTheta hQ (show e β ≠ 0 from Complex.exp_ne_zero _)).hasDerivAt.comp β he
  have hd2 : HasDerivAt (fun w ↦ C * ge w * jTheta (n73e_P x ^ 2) (e' w))
      (C * (ge β * (2 * π * I * (β - 1 / 2 + x / 2) / x)) * jTheta (n73e_P x ^ 2) (e' β) +
        C * ge β * (deriv (jTheta (n73e_P x ^ 2)) (e' β) * (e' β * (2 * π * I / x)))) β :=
    (hge.const_mul C).mul
      ((differentiableAt_jTheta hP2 (show e' β ≠ 0 from Complex.exp_ne_zero _)).hasDerivAt.comp
        β he')
  have hfun : (fun w ↦ jTheta (n73e_Q x) (e w)) =
      fun w ↦ C * ge w * jTheta (n73e_P x ^ 2) (e' w) := funext hjt
  rw [hfun] at hd1
  have hd := hd1.unique hd2
  have hge0 : ge β ≠ 0 := Complex.exp_ne_zero _
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  unfold n20_lam
  rw [show cexp (2 * π * I * β) = e β from rfl, show cexp (2 * π * I * β / x) = e' β from rfl,
    hjt β]
  field_simp
  linear_combination (norm := skip) (-(2 * x) / (2 * π * I)) * hd
  field_simp
  ring

/-! ### The factors near `c₀ = ½` -/

/-- `N_X(c₀) = (e^{πi(1+2c₀)/x}; P²)∞`, the numerator of `Φ_b(s₀)` at the modulus `1/x`. -/
def n73e_Nf (x c : ℂ) : ℂ := qPochhammerInf (cexp (π * I * (1 + 2 * c) / x)) (n73e_P x ^ 2)

lemma n73e_Nf_half (x : ℂ) : n73e_Nf x (1 / 2) = qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) := by
  unfold n73e_Nf; rw [n73d_P2_eq]; congr 2; ring

lemma n73e_hasDerivAt_Nf (hx : x.im < 0) :
    HasDerivAt (n73e_Nf x) (-(2 * π * I / x) * n73e_c1 (n73e_P x ^ 2) *
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2)) (1 / 2) := by
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hP := n73e_P_ne (x := x)
  have hD := n20c_hasDerivAt_D hP2
  have hE : HasDerivAt (fun c : ℂ ↦ -cexp (π * I * (1 + 2 * c) / x) / n73e_P x ^ 2)
      (-(cexp (π * I * (1 + 2 * (1 / 2 : ℂ)) / x) * (2 * π * I / x)) / n73e_P x ^ 2) (1 / 2) := by
    have h := ((((hasDerivAt_id (1 / 2 : ℂ)).const_mul 2).const_add 1).const_mul (π * I)
      |>.div_const x).cexp.neg.div_const (n73e_P x ^ 2)
    convert h using 1
    · funext c; simp
    · simp; ring
  have h1 : cexp (π * I * (1 + 2 * (1 / 2 : ℂ)) / x) = n73e_P x ^ 2 := by
    rw [n73d_P2_eq]; congr 1; ring
  rw [h1] at hE
  have h := hD.comp_of_eq (1 / 2 : ℂ) hE (by
    show (-1 : ℂ) = -cexp (π * I * (1 + 2 * (1 / 2 : ℂ)) / x) / n73e_P x ^ 2
    rw [h1]; field_simp)
  have e : (fun E : ℂ ↦ qPochhammerInf (-E * n73e_P x ^ 2) (n73e_P x ^ 2)) ∘
      (fun c : ℂ ↦ -cexp (π * I * (1 + 2 * c) / x) / n73e_P x ^ 2) = n73e_Nf x := by
    funext c; simp only [Function.comp, n73e_Nf]; congr 1; field_simp
  rw [e] at h
  convert h using 1
  unfold n73e_c1
  field_simp

lemma n73e_hasDerivAt_KE (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun c ↦ n20_K (n73e_Q x) (n73e_E c) (cexp (2 * π * I * α)) z)
      (qPochhammerInf (n73e_Q x) (n73e_Q x) * n20_K1 (n73e_Q x) (cexp (2 * π * I * α)) z *
        (-(2 * π * I))) (1 / 2) := by
  have hQ := n73d_norm_Q hx
  have hK := n20c_differentiable_K (n73d_eQ_ne x) hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hα) hz
  have h := (hK (n73e_E (1 / 2))).hasDerivAt.comp (1 / 2 : ℂ) (n73e_hasDerivAt_E (1 / 2))
  rw [n73e_E_one_half] at h
  refine h.congr_deriv ?_
  have hJ := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
  unfold n20_K1
  field_simp

lemma n73e_hasDerivAt_G (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun c ↦ n73e_G91 x c (cexp (2 * π * I * α / x)) w)
      (-(2 * π * I / x) * (n20_K1 (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) w -
        n73e_c1 (n73e_P x ^ 2) * n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) w)) (1 / 2) := by
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hP := n73e_P_ne (x := x)
  have hJ := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2
  have hK := n20c_differentiable_K hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) hw
  have hD := n20c_hasDerivAt_D hP2
  have hD1 : qPochhammerInf (-(-1 : ℂ) * n73e_P x ^ 2) (n73e_P x ^ 2) =
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) := by rw [neg_neg, one_mul]
  have hG := (hK (-1)).hasDerivAt.div hD (by rw [hD1]; exact hJ)
  have hE : HasDerivAt (fun c ↦ -(n73e_wt x c * n73e_P x) / n73e_P x ^ 2)
      (-(n73e_wt x (1 / 2) * (2 * π * I / x) * n73e_P x) / n73e_P x ^ 2) (1 / 2) :=
    (((n73e_hasDerivAt_wt x (1 / 2)).mul_const (n73e_P x)).neg).div_const _
  rw [n73e_wt_one_half] at hE
  have h := hG.comp_of_eq (1 / 2 : ℂ) hE (by
    show (-1 : ℂ) = -(n73e_wt x (1 / 2) * n73e_P x) / n73e_P x ^ 2
    rw [n73e_wt_one_half]; field_simp)
  have e : (fun c ↦ n73e_G91 x c (cexp (2 * π * I * α / x)) w) =
      ((fun E ↦ n20_K (n73e_P x ^ 2) E (cexp (2 * π * I * α / x)) w) /
        fun E ↦ qPochhammerInf (-E * n73e_P x ^ 2) (n73e_P x ^ 2)) ∘
      (fun c ↦ -(n73e_wt x c * n73e_P x) / n73e_P x ^ 2) := by
    funext c; simp only [Function.comp, Pi.div_apply, n73e_G91]; congr 2; field_simp
  rw [e]
  refine h.congr_deriv ?_
  rw [hD1]
  unfold n20_K1 n20_R n73e_c1
  field_simp

/-- The identity `K^Q(z; μ, E(c₀)) = N_X·ν°·[ℬ₀(c₀) + 𝒦^♯_{c₀}[G]]` near `½`, `c₀ ≠ ½`. -/
theorem n73e_T89_K (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    ∀ᶠ c in 𝓝[≠] (1 / 2), n20_K (n73e_Q x) (n73e_E c) (cexp (2 * π * I * α))
      (cexp (2 * π * I * a)) = n73e_Nf x c * n39_nuE x a c * (n73e_B0 x c δ h₀ a +
        n73e_Ksh x c (n73e_G91 x c (cexp (2 * π * I * α / x))) a) := by
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hadmEv : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), n34_l_adm x c 0 δ h₀ :=
    (n34_l_g_adm_isOpen x 0 δ h₀).mem_nhds hadm
  have hNc : ContinuousAt (n73e_Nf x) (1 / 2) := (n73e_hasDerivAt_Nf hx).continuousAt
  have hNev : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), n73e_Nf x c ≠ 0 := hNc.eventually_ne (by
    rw [n73e_Nf_half]; exact QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2)
  have hDev : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x) ≠ 0 := by
    refine (continuousAt_qPochhammerInf_comp (by unfold n73e_E; fun_prop) continuousAt_const
      hQ).eventually_ne ?_
    rw [n73e_E_one_half, neg_neg, one_mul]
    exact QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
  filter_upwards [nhdsWithin_le_nhds (n73e_half_ball hx), nhdsWithin_le_nhds hadmEv,
    nhdsWithin_le_nhds hNev, nhdsWithin_le_nhds hDev, self_mem_nhdsWithin]
    with c hc hac hN hD hne
  have hE := n73e_half_E hx hc hne
  obtain ⟨hg1, hg2⟩ := n73e_half_good hx hc hne
  have h := n73e_T89_near hx hc hne hac hα haα
  have hNs : z9_N x⁻¹ (n34_l_s x c 0) = n73e_Nf x c := n73e_N_s0 hx c
  rw [n73e_nu_eq hx hg1 hg2 (hNs ▸ hN) a, hNs, n73e_D_s0 hx,
    qPochhammerInf_eq_one_sub_mul (-n73e_E c) hQ, sub_neg_eq_add] at h
  unfold n73d_f at h
  rw [n20c_g_eq, qPochhammerInf_eq_one_sub_mul (-n73e_E c) hQ, sub_neg_eq_add] at h
  generalize qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x) = D at hD h
  generalize 1 + n73e_E c = e at hE h
  field_simp at h
  linear_combination h

/-! ### Tools for the main proof -/

/-- `N(a)·(−2πi)·(Q; Q)∞ = (P²; P²)∞·ν°(a, ½)`. -/
lemma n73e_N91_rel (hx : x.im < 0) (a : ℂ) :
    n73e_N91 x a * (-(2 * π * I) * qPochhammerInf (n73e_Q x) (n73e_Q x)) =
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) * n39_nuE x a (1 / 2) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hb := n33_b_ne hs
  have hJ := QSeries.AppellLerch.qPochhammerInf_self_ne_zero (n73d_norm_Q hx)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  unfold n73e_N91 n39_nuE
  have hexp : cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)
      = cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hq : cexp (2 * π * I * x / 8) = cexp (π * I * x / 4) := by congr 1; ring
  rw [hq, show I * cexp (-(π * I * a)) *
      cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x) = I * (cexp (-(π * I * a)) *
      cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)) by ring, hexp]
  field_simp

/-- Two functions continuous at `p` that agree on a punctured neighbourhood agree near `p`. -/
lemma n73e_eventuallyEq_of_punct {f g : ℂ → ℂ} {p : ℂ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (h : ∀ᶠ y in 𝓝[≠] p, f y = g y) : f =ᶠ[𝓝 p] g := by
  have hp : f p = g p := tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun y hy ↦ hy.symm))
  filter_upwards [eventually_nhdsWithin_iff.1 h] with y hy
  by_cases hyp : y = p
  · rw [hyp, hp]
  · exact hy hyp

/-- `θ₁(ν·(−T/P^{2k}))` at the base `P²` does not vanish off `½ − α + ℤ + xℤ`. -/
lemma n73e_thetaP (hx : x.im < 0) {α a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) (k : ℤ) :
    n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / (n73e_P x ^ 2) ^ k))
      ≠ 0 := by
  have h := n73d_jP_ne hx (β := α) (-k) haα
  unfold n20_theta
  convert h using 2
  rw [zpow_neg, n73d_P2_eq, n73e_T, neg_div, mul_neg, neg_neg, ← mul_div_assoc,
    div_eq_mul_inv, ← Complex.exp_add]
  congr 2
  ring

lemma n73e_w1_eq (x a : ℂ) :
    -n73e_T x a / n73e_P x ^ 2 = -n73e_T x a / (n73e_P x ^ 2) ^ (1 : ℤ) := by
  rw [zpow_one]

lemma n73e_w2_eq (x a : ℂ) :
    -n73e_T x a / n73e_P x ^ 4 = -n73e_T x a / (n73e_P x ^ 2) ^ (2 : ℤ) := by
  rw [zpow_two, ← pow_add]

/-- (λ) at the point `νT/P²`: `λ_P(νT/P²) = x·λ_Q(−μz) − a − α + 2 − x/2`. -/
lemma n73e_lam_P1 (hx : x.im < 0) {α a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))) =
      x * n20_lam (n73e_Q x) (-(cexp (2 * π * I * α) * cexp (2 * π * I * a))) - a - α + 2 -
        x / 2 := by
  have hx0 := n27_x_ne_zero hx
  have e1 : cexp (2 * π * I * (a + α - 3 / 2)) =
      -(cexp (2 * π * I * α) * cexp (2 * π * I * a)) := by
    rw [show 2 * π * I * (a + α - 3 / 2) = 2 * π * I * α + 2 * π * I * a +
      ((-2 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have e2 : cexp (2 * π * I * (a + α - 3 / 2) / x) =
      -(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)) := by
    rw [n73d_P2_eq, n73e_T, neg_div, mul_neg, neg_neg, ← mul_div_assoc, ← Complex.exp_add,
      ← Complex.exp_sub]
    congr 1; field_simp; ring
  have hj : jTheta (n73e_Q x) (cexp (2 * π * I * (a + α - 3 / 2))) ≠ 0 := by
    rw [e1, n73d_mu_z]; exact n73d_jQ_ne hx haα
  have h := n73e_lam_jt hx (a + α - 3 / 2) hj
  rw [e1, e2] at h
  linear_combination h

/-- `c₀ ↦ ℬ₀(c₀)(a)` is holomorphic at `½`. -/
lemma n73e_B0_diff (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀) (a : ℂ) :
    DifferentiableAt ℂ (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hJd : DifferentiableAt ℂ (fun c ↦ n39_J δ h₀ x c ((a - c) / z9_b x)) (1 / 2) := by
    have h0 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h₀ q.1.1 q.1.2 q.2)
        ((x, 1 / 2), (a - 1 / 2) / z9_b x) :=
      (n39_J_diff 0 δ h₀).differentiableAt
        (((n39_dom_open 0 δ h₀).prod isOpen_univ).mem_nhds ⟨⟨hs, hadm⟩, trivial⟩)
    have h1 : DifferentiableAt ℂ (fun c : ℂ ↦ ((x, c), (a - c) / z9_b x)) (1 / 2) := by
      fun_prop
    have := h0.comp (1 / 2 : ℂ) h1
    exact this
  have hI1 := n73d_FI_diff hs (f := fun c ↦ (a - c - 1) / z9_b x) (by fun_prop)
  have hI0 := n73d_FI_diff hs (f := fun c ↦ (a - c) / z9_b x) (by fun_prop)
  have hw : Differentiable ℂ fun c ↦ n73e_wt x c := by unfold n73e_wt; fun_prop
  unfold n73e_B0
  exact (hJd.sub ((hw _).mul (hI1 _))).add ((((hw _).mul_const _).mul_const _).mul (hI0 _))

/-! ### Theorem 91 (b) for `𝒰` -/

/-- **Theorem 91 (b), the part for `𝒰_μ`** (v89). Let `Im x < 0`, `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`. Then for `z = e^{2πia}`: `𝒰^Q_μ(z) = L[𝒰^P_ν](a)`.

Scope: `𝒰 = n20_U` at the bases `Q = e^{−2πix}` and `P² = e^{2πi/x}`;
`L[g] = N·{ℬ₀′(½) − (2πi/x)·𝒦^♯[g]}` (`n73e_L91`), with `ℬ₀′(½)` the derivative in `c₀` of
`ℬ₀(c₀)(a)` (`n73e_B0`) along any line admissible for the strip `0` at `c₀ = ½`, `I = n33_FI`;
the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are left out. -/
theorem n73e_theorem91_b_U (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_U (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_L91 x δ h₀ (n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hb := n33_b_ne hs
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hP := n73e_P_ne (x := x)
  have hJQ := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
  have hz : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hT := n73e_T_ne (x := x) a
  have hw1 : (-n73e_T x a / n73e_P x ^ 2) ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP)
  have hw2 : (-n73e_T x a / n73e_P x ^ 4) ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 4 hP)
  have hθ1 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))
      ≠ 0 := by
    rw [n73e_w1_eq]; exact n73e_thetaP hx haα 1
  have hθ2 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4))
      ≠ 0 := by
    rw [n73e_w2_eq]; exact n73e_thetaP hx haα 2
  have hθQ : n20_theta (n73e_Q x) (cexp (2 * π * I * α) * cexp (2 * π * I * a)) ≠ 0 := by
    unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx haα
  have hνne := n73d_nu_ne hx hα
  have hμne := n73d_mu_ne hx hα
  have hFId : Differentiable ℂ (n33_FI x) := n73d_FI_diff hs (f := fun u ↦ u) differentiable_id
  have hwt := n73e_hasDerivAt_wt x (1 / 2)
  -- (i): the derivative in `c₀` at fixed `a`
  have hI1c : HasDerivAt (fun c ↦ n33_FI x ((a - c - 1) / z9_b x))
      (deriv (n33_FI x) ((a - 1 / 2 - 1) / z9_b x) * (-1 / z9_b x)) (1 / 2) := by
    have hl : HasDerivAt (fun c : ℂ ↦ (a - c - 1) / z9_b x) (-1 / z9_b x) (1 / 2) := by
      have := (((hasDerivAt_id (1 / 2 : ℂ)).const_sub a).sub_const 1).div_const (z9_b x)
      convert this using 1; funext c; rfl
    exact (hFId ((a - 1 / 2 - 1) / z9_b x)).hasDerivAt.comp (1 / 2 : ℂ) hl
  have hI0c : HasDerivAt (fun c ↦ n33_FI x ((a - c) / z9_b x))
      (deriv (n33_FI x) ((a - 1 / 2) / z9_b x) * (-1 / z9_b x)) (1 / 2) := by
    have hl : HasDerivAt (fun c : ℂ ↦ (a - c) / z9_b x) (-1 / z9_b x) (1 / 2) := by
      have := ((hasDerivAt_id (1 / 2 : ℂ)).const_sub a).div_const (z9_b x)
      convert this using 1; funext c; rfl
    exact (hFId ((a - 1 / 2) / z9_b x)).hasDerivAt.comp (1 / 2 : ℂ) hl
  have hG1 := n73e_hasDerivAt_G hx hα hw1
  have hG2 := n73e_hasDerivAt_G hx hα hw2
  have hKc := ((((hwt.mul_const ((n73e_P x ^ 2)⁻¹)).mul_const (n73e_T x a)).mul hI1c).mul
    hG1).sub ((((hwt.mul_const ((n73e_P x ^ 5)⁻¹)).mul_const (n73e_T x a ^ 2)).mul hI0c).mul hG2)
  have hBd := n73e_B0_diff hx hadm a
  have hH2 := ((n73e_hasDerivAt_Nf hx).mul (n73e_hasDerivAt_nuE_c x a (1 / 2))).mul
    (hBd.hasDerivAt.add hKc)
  have hH1 := n73e_hasDerivAt_KE hx hα (cexp (2 * π * I * a)) hz
  have heq : (fun c ↦ n20_K (n73e_Q x) (n73e_E c) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)))
      =ᶠ[𝓝 (1 / 2)]
      fun c ↦ n73e_Nf x c * n39_nuE x a c * (n73e_B0 x c δ h₀ a +
        (n73e_wt x c * (n73e_P x ^ 2)⁻¹ * n73e_T x a * n33_FI x ((a - c - 1) / z9_b x) *
            n73e_G91 x c (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2) -
          n73e_wt x c * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - c) / z9_b x) *
            n73e_G91 x c (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 4))) :=
    n73e_eventuallyEq_of_punct hH1.continuousAt hH2.continuousAt (n73e_T89_K hx hadm hα haα)
  have hi_raw := hH1.unique (hH2.congr_of_eventuallyEq heq)
  obtain ⟨-, hP63⟩ := n73e_lemmaP63 hx
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, n73e_G91_half, hP63 δ h₀ hadm a,
    n73e_Nf_half] at hi_raw
  -- (ii): the derivative in `a` of (a)
  have hRQd := n20c_differentiableAt_R hQ0 hQ (Complex.exp_ne_zero _) hμne hz hθQ
  have hexp : HasDerivAt (fun a ↦ cexp (2 * π * I * a)) (cexp (2 * π * I * a) * (2 * π * I)) a := by
    have := ((hasDerivAt_id a).const_mul (2 * π * I)).cexp
    convert this using 1 <;> simp
  have hL := (hRQd.hasDerivAt.comp a hexp).const_mul (qPochhammerInf (n73e_Q x) (n73e_Q x))
  have hTa := n73e_hasDerivAt_T x a
  have hT2a : HasDerivAt (fun a ↦ n73e_T x a ^ 2) (2 * n73e_T x a * (n73e_T x a * (2 * π * I / x)))
      a := by
    convert hTa.pow 2 using 1; norm_num
  have hI1a : HasDerivAt (fun a ↦ n33_FI x ((a - 1 / 2 - 1) / z9_b x))
      (deriv (n33_FI x) ((a - 1 / 2 - 1) / z9_b x) * (1 / z9_b x)) a := by
    have hl : HasDerivAt (fun a : ℂ ↦ (a - 1 / 2 - 1) / z9_b x) (1 / z9_b x) a := by
      have := (((hasDerivAt_id a).sub_const (1 / 2 : ℂ)).sub_const 1).div_const (z9_b x)
      convert this using 1; funext c; rfl
    exact (hFId ((a - 1 / 2 - 1) / z9_b x)).hasDerivAt.comp a hl
  have hI0a : HasDerivAt (fun a ↦ n33_FI x ((a - 1 / 2) / z9_b x))
      (deriv (n33_FI x) ((a - 1 / 2) / z9_b x) * (1 / z9_b x)) a := by
    have hl : HasDerivAt (fun a : ℂ ↦ (a - 1 / 2) / z9_b x) (1 / z9_b x) a := by
      have := ((hasDerivAt_id a).sub_const (1 / 2 : ℂ)).div_const (z9_b x)
      convert this using 1; funext c; rfl
    exact (hFId ((a - 1 / 2) / z9_b x)).hasDerivAt.comp a hl
  have hR1a := (n20c_differentiableAt_R hP0 hP2 (Complex.exp_ne_zero _) hνne hw1
    hθ1).hasDerivAt.comp a (hTa.neg.div_const (n73e_P x ^ 2))
  have hR2a := (n20c_differentiableAt_R hP0 hP2 (Complex.exp_ne_zero _) hνne hw2
    hθ2).hasDerivAt.comp a (hTa.neg.div_const (n73e_P x ^ 4))
  have hKa := ((((hTa.const_mul (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹)).mul hI1a).mul hR1a).sub
    (((hT2a.const_mul (n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹)).mul hI0a).mul hR2a))
  have hRa := ((n73e_hasDerivAt_nuE_a x a (1 / 2)).const_mul
    (qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2))).mul hKa
  have hEa : (fun a' ↦ qPochhammerInf (n73e_Q x) (n73e_Q x) *
      n20_R (n73e_Q x) (cexp (2 * π * I * α))
      (cexp (2 * π * I * a'))) =ᶠ[𝓝 a] fun a' ↦ qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
        n39_nuE x a' (1 / 2) * (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a' *
          n33_FI x ((a' - 1 / 2 - 1) / z9_b x) * n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))
            (-n73e_T x a' / n73e_P x ^ 2) - n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ *
          n73e_T x a' ^ 2 * n33_FI x ((a' - 1 / 2) / z9_b x) *
            n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a' / n73e_P x ^ 4)) := by
    filter_upwards [n73d_L_eventually_nhds hx.ne haα] with a' ha'
    have h := n73e_theorem91_a hx hα ha'
    have hN := n73e_N91_rel hx a'
    unfold n73e_Lh n73e_Ksh at h
    rw [h]
    linear_combination (norm := skip) (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a' *
          n33_FI x ((a' - 1 / 2 - 1) / z9_b x) * n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))
            (-n73e_T x a' / n73e_P x ^ 2) - n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ *
          n73e_T x a' ^ 2 * n33_FI x ((a' - 1 / 2) / z9_b x) *
            n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a' / n73e_P x ^ 4)) * hN
    field_simp
    ring
  have hii_raw := hL.unique (hRa.congr_of_eventuallyEq hEa)
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Pi.neg_apply] at hii_raw
  -- order `0`: (a) itself
  have h0 : qPochhammerInf (n73e_Q x) (n73e_Q x) *
      n20_R (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) * n39_nuE x a (1 / 2) *
        (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a * n33_FI x ((a - 1 / 2 - 1) / z9_b x) *
            n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2) -
          n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - 1 / 2) / z9_b x) *
            n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 4)) :=
    hEa.eq_of_nhds
  -- the `q`-logarithms
  have hl1 := n73e_lam_P1 hx haα
  have hj1 : jTheta (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)))
      ≠ 0 := hθ1
  have hl2 : n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4)))
      = n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)))
        + 1 := by
    have h := n20_lam_div hP0 hP2 (neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) hw1)) hj1
    have e : -(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4)) =
        -(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)) / n73e_P x ^ 2 := by
      field_simp
    rw [e]; exact h
  have hln := n73e_lam_jt hx α (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _) hμne)
  -- the algebra
  unfold n20_U n73e_L91 n73e_Ksh
  exact n73e_alg91 (qPochhammerInf (n73e_Q x) (n73e_Q x))
    (qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2))
    (n20_K1 (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)))
    (n20_R (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)))
    (deriv (n20_R (n73e_Q x) (cexp (2 * π * I * α))) (cexp (2 * π * I * a)))
    (cexp (2 * π * I * a)) (qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) * n39_nuE x a (1 / 2))
    (n39_nuE x a (1 / 2)) (n39_nuE x a (1 / 2) * (2 * π * I * (1 / 2) / x - 2 * π * I * a / x))
    (n39_nuE x a (1 / 2) * (-(π * I) - 2 * π * I * (1 / 2) / x))
    (-(2 * π * I / x) * n73e_c1 (n73e_P x ^ 2) * qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2))
    (n73e_c1 (n73e_P x ^ 2)) (deriv (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2))
    (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a)
    (n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2)
    (n33_FI x ((a - 1 / 2 - 1) / z9_b x)) (n33_FI x ((a - 1 / 2) / z9_b x))
    (deriv (n33_FI x) ((a - 1 / 2 - 1) / z9_b x) * (1 / z9_b x))
    (deriv (n33_FI x) ((a - 1 / 2) / z9_b x) * (1 / z9_b x))
    (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2))
    (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 4))
    (deriv (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) (-n73e_T x a / n73e_P x ^ 2))
    (deriv (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) (-n73e_T x a / n73e_P x ^ 4))
    (n20_K1 (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2))
    (n20_K1 (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 4))
    (-n73e_T x a / n73e_P x ^ 2) (-n73e_T x a / n73e_P x ^ 4)
    (n20_lam (n73e_Q x) (-(cexp (2 * π * I * α) * cexp (2 * π * I * a))))
    (n20_lam (n73e_Q x) (cexp (2 * π * I * α)))
    (n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))))
    (n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4))))
    (n20_lam (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) (n73e_N91 x a) x a α hx0
    hJQ h0 (by linear_combination hi_raw) (by linear_combination hii_raw) rfl rfl
    (by ring) (by ring) (n73e_N91_rel hx a) hl1 hl2 hln

/-! ### Theorem 91 (b) for `𝒢̃` -/

/-- The linear algebra of the part of Theorem 91 (b) for `𝒢̃`. -/
lemma n73e_alg91G (K1Q dRQ RQ z μ dμ lQz lQmz lQm N Bd A1 A2 I1 I0 K11 K12 w1 w2 dR1 dR2 R1 R2
    ν dν1 dν2 lPw1 lPw2 lP1 lP2 lPn x a α : ℂ) (hx : x ≠ 0)
    (hU : K1Q - (z * dRQ + (lQmz - lQm + 1 / 2) * RQ) =
      N * (Bd - (2 * π * I / x) * (A1 * I1 * (K11 - (w1 * dR1 + (lP1 - lPn + 1 / 2) * R1)) -
        A2 * I0 * (K12 - (w2 * dR2 + (lP2 - lPn + 1 / 2) * R2)))))
    (h0 : RQ = x * (-(2 * π * I / x) * N * (A1 * I1 * R1 - A2 * I0 * R2)))
    (hd : dμ * (μ * (2 * π * I)) = x * (-(2 * π * I / x) * N *
      (A1 * I1 * (dν1 * (ν * (2 * π * I / x))) - A2 * I0 * (dν2 * (ν * (2 * π * I / x))))))
    (hJ1 : lPw1 = x * lQz - a + 2 - x / 2) (hJ2 : lPw2 = lPw1 + 1)
    (hl1 : lP1 = x * lQmz - a - α + 2 - x / 2) (hl2 : lP2 = lP1 + 1)
    (hln : lPn = x * lQm - α + 1 / 2 - x / 2) :
    K1Q - (z * dRQ - μ * dμ + lQz * RQ) =
      N * (Bd - (2 * π * I / x) * (A1 * I1 * (K11 - (w1 * dR1 - ν * dν1 + lPw1 * R1)) -
        A2 * I0 * (K12 - (w2 * dR2 - ν * dν2 + lPw2 * R2)))) := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  subst hJ2 hJ1 hl2 hl1 hln
  have hd' : μ * dμ = -(2 * π * I / x) * N * ν * (A1 * I1 * dν1 - A2 * I0 * dν2) := by
    apply mul_left_cancel₀ hπ
    linear_combination (norm := skip) hd
    field_simp
    ring
  linear_combination (norm := skip) hU + hd' + (lQmz - lQm + 1 / 2 - lQz) * h0
  field_simp
  ring

/-- `a ∈ ½ − α + ℤ + xℤ` iff `α ∈ ½ − a + ℤ + xℤ`. -/
lemma n73e_L_swap {α a : ℂ} (h : a ∉ n73d_L x (1 / 2 - α)) : α ∉ n73d_L x (1 / 2 - a) := by
  rintro ⟨m, n, hmn⟩
  exact h ⟨m, n, by linear_combination hmn⟩

/-- `j(e^{2πiβ}; Q) ≠ 0` gives `j(e^{2πiβ/x}; P²) ≠ 0`. -/
lemma n73e_jP_of_jQ (hx : x.im < 0) {β : ℂ} (hj : jTheta (n73e_Q x) (cexp (2 * π * I * β)) ≠ 0) :
    jTheta (n73e_P x ^ 2) (cexp (2 * π * I * β / x)) ≠ 0 := by
  intro h0; apply hj; rw [n73d_jt hx β, h0, mul_zero]

/-- **Theorem 91 (b), the part for `𝒢̃_μ`** (v89). Let `Im x < 0`, `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`. Then for `z = e^{2πia}`: `𝒢̃^Q_μ(z) = L[𝒢̃^P_ν](a)`.

Scope: as `n73e_theorem91_b_U`, with `𝒢̃ = n20_Gt`; the points of the lattice `a ∈ ½ + ℤ + xℤ`,
where `𝒢̃^Q_μ` has its poles, are also left out. -/
theorem n73e_theorem91_b_Gt (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α))
    (ha : a ∉ n73d_L x (1 / 2)) :
    n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_L91 x δ h₀ (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hP := n73e_P_ne (x := x)
  have hT := n73e_T_ne (x := x) a
  have hw1 : -n73e_T x a / n73e_P x ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP)
  have hw2 : -n73e_T x a / n73e_P x ^ 4 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 4 hP)
  have hθ1 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))
      ≠ 0 := by rw [n73e_w1_eq]; exact n73e_thetaP hx haα 1
  have hθ2 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4))
      ≠ 0 := by rw [n73e_w2_eq]; exact n73e_thetaP hx haα 2
  have hθQ : n20_theta (n73e_Q x) (cexp (2 * π * I * α) * cexp (2 * π * I * a)) ≠ 0 := by
    unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx haα
  have hU := n73e_theorem91_b_U hx hadm hα haα
  unfold n20_U n73e_L91 n73e_Ksh at hU
  have h0 := n73e_theorem91_a hx hα haα
  unfold n73e_Lh n73e_Ksh at h0
  -- the derivative of (a) in the direction
  have hexpα : HasDerivAt (fun α ↦ cexp (2 * π * I * α))
      (cexp (2 * π * I * α) * (2 * π * I)) α := by
    have := ((hasDerivAt_id α).const_mul (2 * π * I)).cexp
    convert this using 1 <;> simp
  have hexpν : HasDerivAt (fun α ↦ cexp (2 * π * I * α / x))
      (cexp (2 * π * I * α / x) * (2 * π * I / x)) α := by
    have := (((hasDerivAt_id α).const_mul (2 * π * I)).div_const x).cexp
    convert this using 1
    · funext c; simp
    · simp
  have hF := (n20c_hasDerivAt_R_dir hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hα)
    (Complex.exp_ne_zero _) hθQ).differentiableAt.hasDerivAt.comp α hexpα
  have hR1 := (n20c_hasDerivAt_R_dir hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) hw1
    hθ1).differentiableAt.hasDerivAt.comp α hexpν
  have hR2 := (n20c_hasDerivAt_R_dir hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) hw2
    hθ2).differentiableAt.hasDerivAt.comp α hexpν
  have hG := (((hR1.const_mul (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a *
    n33_FI x ((a - 1 / 2 - 1) / z9_b x))).sub (hR2.const_mul (n73e_wt x (1 / 2) *
      (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - 1 / 2) / z9_b x)))).const_mul
        (-(2 * π * I / x) * n73e_N91 x a)).const_mul x
  have heqα : (fun α' ↦ n20_R (n73e_Q x) (cexp (2 * π * I * α')) (cexp (2 * π * I * a))) =ᶠ[𝓝 α]
      fun α' ↦ x * (-(2 * π * I / x) * n73e_N91 x a *
        (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a * n33_FI x ((a - 1 / 2 - 1) / z9_b x) *
          n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α' / x)) (-n73e_T x a / n73e_P x ^ 2) -
        n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - 1 / 2) / z9_b x) *
          n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α' / x)) (-n73e_T x a / n73e_P x ^ 4))) := by
    filter_upwards [n73d_L_eventually_nhds hx.ne hα,
      n73d_L_eventually_nhds hx.ne (n73e_L_swap haα)] with α' h1 h2
    have h := n73e_theorem91_a hx h1 (a := a) (fun h3 ↦ n73e_L_swap (α := a) (a := α')
      (fun h4 ↦ h2 h4) h3)
    unfold n73e_Lh n73e_Ksh at h
    exact h
  have hd_raw := hF.unique (hG.congr_of_eventuallyEq heqα)
  -- the `q`-logarithms
  have hl1 := n73e_lam_P1 hx haα
  have hj1 : jTheta (n73e_P x ^ 2)
      (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))) ≠ 0 := hθ1
  have hl2 : n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4)))
      = n20_lam (n73e_P x ^ 2) (-(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)))
        + 1 := by
    have h := n20_lam_div hP0 hP2 (neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) hw1)) hj1
    have e : -(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 4)) =
        -(cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2)) / n73e_P x ^ 2 := by
      field_simp
    rw [e]; exact h
  have hln := n73e_lam_jt hx α (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hα))
  have eQ : cexp (2 * π * I * (a - 3 / 2)) = -cexp (2 * π * I * a) := by
    rw [show 2 * π * I * (a - 3 / 2) = 2 * π * I * a + ((-2 : ℤ) : ℂ) * (2 * π * I) + π * I by
      push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    ring
  have eP : cexp (2 * π * I * (a - 3 / 2) / x) = -(-n73e_T x a / n73e_P x ^ 2) := by
    rw [n73d_P2_eq, n73e_T, neg_div, neg_neg, ← Complex.exp_sub]
    congr 1; field_simp; ring
  have hjz : jTheta (n73e_Q x) (cexp (2 * π * I * (a - 3 / 2))) ≠ 0 := by
    rw [eQ]
    have := n73d_jQ_ne hx (β := 0) (a := a) (by rwa [sub_zero])
    rwa [zero_add] at this
  have hJ1 := n73e_lam_jt hx (a - 3 / 2) hjz
  rw [eQ, eP] at hJ1
  have hjw : jTheta (n73e_P x ^ 2) (-(-n73e_T x a / n73e_P x ^ 2)) ≠ 0 := by
    have := n73e_jP_of_jQ hx hjz; rwa [eP] at this
  have hJ2 : n20_lam (n73e_P x ^ 2) (-(-n73e_T x a / n73e_P x ^ 4)) =
      n20_lam (n73e_P x ^ 2) (-(-n73e_T x a / n73e_P x ^ 2)) + 1 := by
    have h := n20_lam_div hP0 hP2 (neg_ne_zero.2 hw1) hjw
    have e : -(-n73e_T x a / n73e_P x ^ 4) = -(-n73e_T x a / n73e_P x ^ 2) / n73e_P x ^ 2 := by
      field_simp
    rw [e]; exact h
  unfold n20_Gt n73e_L91 n73e_Ksh
  exact n73e_alg91G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x a α hx0 hU h0
    (by linear_combination hd_raw) (by linear_combination hJ1) hJ2 hl1 hl2 hln

/-- Below the axis, lines admissible for the strip `0` at `c₀ = ½` exist: here `s₀ = c_b` and
`s₋₁ = c_b − ib`, and every small `δ > 0` has `h(ib) > 0`, `h(c_b) > 0`. -/
lemma n73e_half_adm_lower (hx : x.im < 0) : ∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hu := n33_b_re_pos hs
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  set b := z9_b x with hbdef
  have hcb : n34_l_cb x = I * (b + 1 / b) / 2 := rfl
  have hlin : ∀ (δ : ℝ) (y w : ℂ), n28_ht δ (y + w) = n28_ht δ y + n28_ht δ w := by
    intro δ y w; unfold n28_ht; rw [add_mul, add_im]
  have hneg : ∀ (δ : ℝ) (y : ℂ), n28_ht δ (-y) = -n28_ht δ y := by
    intro δ y; unfold n28_ht; rw [neg_mul, neg_im]
  have hs0 : n34_l_s x (1 / 2) 0 = n34_l_cb x := by
    rw [n34_l_s, hcb, ← hbdef, ← hb2]; push_cast; field_simp; ring
  have hs1 : n34_l_s x (1 / 2) (0 - 1) = n34_l_cb x + -(I * b) := by
    rw [n34_l_s, hcb, ← hbdef, ← hb2]; push_cast; field_simp; ring
  have h0b : 0 < n28_ht 0 (I * b) := by
    simp [n28_ht, hu]
  have h0c : 0 < n28_ht 0 (n34_l_cb x) := by
    rw [hcb]
    have hn : 0 < Complex.normSq b := Complex.normSq_pos.2 hb0
    simp only [n28_ht, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    simp [Complex.inv_re]
    positivity
  have harg : 0 < π / 2 - |arg b| := by
    have := (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hu)
    linarith
  have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < n28_ht δ (I * b) :=
    continuousAt_const.eventually_lt (n34_l_g_ht_continuous _).continuousAt h0b
  have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < n28_ht δ (n34_l_cb x) :=
    continuousAt_const.eventually_lt (n34_l_g_ht_continuous _).continuousAt h0c
  have e3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < π / 2 - |arg b| := Iio_mem_nhds harg
  obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
  set C := n28_ht δ (n34_l_cb x)
  set B := n28_ht δ (I * b)
  have r1 : n28_ht δ (n34_l_s x (1 / 2) (0 - 1)) = C - B := by
    rw [hs1, hlin, hneg]; ring
  have r2 : n28_ht δ (-n34_l_cb x) = -C := hneg _ _
  have r3 : n28_ht δ (n34_l_s x (1 / 2) 0) = C := by rw [hs0]
  have hm : max (C - B) (-C) < C := max_lt_iff.2 ⟨by linarith, by linarith⟩
  have hm1 := le_max_left (C - B) (-C)
  have hm2 := le_max_right (C - B) (-C)
  refine ⟨δ, (max (C - B) (-C) + C) / 2, h4, h3, ?_, ?_, ?_⟩
  · rw [r1]; linarith
  · rw [r2]; linarith
  · rw [r3]; linarith

/-- Theorem 91 (b) along a given admissible line `(δ, h₀)`; `n73e_theorem91_b` is the tagged
form, with the existence of such lines. -/
theorem n73e_theorem91_b_line (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_U (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_L91 x δ h₀ (n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
      (a ∉ n73d_L x (1 / 2) →
        n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a) :=
  ⟨n73e_theorem91_b_U hx hadm hα haα, fun ha ↦ n73e_theorem91_b_Gt hx hadm hα haα ha⟩

/-- **Theorem 91 (b)** (v89): for `Im x < 0`, `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}`
and `z = e^{2πia}`: `𝒰^Q_μ(z) = L[𝒰^P_ν](a)` and `𝒢̃^Q_μ(z) = L[𝒢̃^P_ν](a)`.

Scope: the conjunction of `n73e_theorem91_b_U` and `n73e_theorem91_b_Gt` (see there): `L` is
`n73e_L91` along any line admissible for the strip `0` at `c₀ = ½`; such lines exist
(`n73e_half_adm_lower`); the points `a ∈ ½ − α + ℤ + xℤ` are left out, and for `𝒢̃` also the
lattice `a ∈ ½ + ℤ + xℤ`, where `𝒢̃^Q_μ` has its poles.
Scope: the text's "for all a" is an identity of meromorphic functions; at the lattice
`a ∈ ½ + ℤ + xℤ` both sides of the second identity have poles (Theorem 90 (c)), so it is
stated off that lattice.

[formalises: v89 Theorem 91 (b)] -/
theorem n73e_theorem91_b (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ}
    (haα : a ∉ n73d_L x (1 / 2 - α)) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      n20_U (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
        (a ∉ n73d_L x (1 / 2) →
          n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
            n73e_L91 x δ h₀ (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a) :=
  ⟨n73e_half_adm_lower hx, fun _ _ hadm ↦ n73e_theorem91_b_line hx hadm hα haα⟩

end MockTheta.N73
