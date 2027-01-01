module

public import MockTheta.N73ET91b
public import MockTheta.N20T90d
public import QSeries.AppellLerch.ThetaLogDeriv
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Tactic

/-!
# v89 Theorem 91 (c): the law for `n` and for `𝒢^∘`

Notation of `MockTheta.N73ET91a` and `MockTheta.N73ET91b`; `n = n20_flat`, `S_B = n20_SB`,
`J_B = (B; B)∞`, `𝒢^∘_μ = 𝒢̃_μ + S_B(μ)·n/J_B` (`n73e_Gc`).

* `n73e_SB_const`: `S_Q(e^{2πiα}) − S_{P²}(e^{2πiα/x})/x² = i/(2πx)`. The text takes this
  constant from the law of `E₂`; here it is the `α`-derivative of the Jacobi law of `λ`
  (`n73e_lam_jt`), with `ζ∂_ζλ = P = −S` (`QSeries.AppellLerch.hasDerivAt_thetaL`).
* `n73e_theorem91_c_flat`: `L_h[n^P] = J_{P²}·n^Q/(x²·J_Q)`, from (b) for `𝒢̃` at two directions
  `α, α′` with `S_Q(μ) ≠ S_Q(μ′)` and Theorem 90 (c) (`n20_Gt_sub`) on both sides.
* `n73e_theorem91_c_Gc`: `𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q`.
* `n73e_theorem91_c`, `n73e_theorem91`: (c) and the whole theorem; the admissible lines exist
  (`n73e_half_adm_lower`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39 QSeries.AppellLerch QSeries.Analytic

variable {x : ℂ}

/-- `𝒢^∘_μ(z) = 𝒢̃_μ(z) + S_B(μ)·n(z)/J_B` (v89, Theorem 90 (c)). -/
def n73e_Gc (B μ z : ℂ) : ℂ :=
  n20_Gt B μ z + n20_SB B μ * n20_flat B z / qPochhammerInf B B

/-- `ζ∂_ζλ = P`: `λ′(t) = P(t)/t` where `j(t) ≠ 0`. -/
lemma n73e_hasDerivAt_lam {B t : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (ht : t ≠ 0)
    (hj : jTheta B t ≠ 0) : HasDerivAt (n20_lam B) (weierP B t / t) t := by
  refine (hasDerivAt_thetaL hB0 hB ht (n20c_ne_zpow_of_jTheta hB0 hB hj)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht,
    (differentiableAt_jTheta hB ht).continuousAt.eventually_ne hj] with s hs hjs
  exact n20c_lam_eq_thetaL hB0 hB hs (n20c_ne_zpow_of_jTheta hB0 hB hjs)

/-- A countable set of `ℂ` misses a point. -/
lemma n73e_exists_not_mem {S : Set ℂ} (hS : S.Countable) : ∃ α, α ∉ S := by
  by_contra h
  rw [Set.eq_univ_of_forall fun α ↦ not_not.mp fun h' ↦ h ⟨α, h'⟩] at hS
  exact not_countable_complex hS

/-- **The constant of the law of `S`**: `S_Q(e^{2πiα}) − S_{P²}(e^{2πiα/x})/x² = i/(2πx)` for
`α ∉ ℤ + xℤ`. -/
theorem n73e_SB_const (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) :
    n20_SB (n73e_Q x) (cexp (2 * π * I * α)) - n20_SB (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) /
      x ^ 2 = I / (2 * π * x) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hjQ : ∀ β, β ∉ n73d_L x 0 → jTheta (n73e_Q x) (cexp (2 * π * I * β)) ≠ 0 :=
    fun β hβ ↦ jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hβ)
  have hjP : jTheta (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) ≠ 0 :=
    jTheta_ne_zero hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα)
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
  have d1 := (n73e_hasDerivAt_lam hP0 hP2 (Complex.exp_ne_zero _) hjP).comp α hexpν
  have d2 := ((((n73e_hasDerivAt_lam hQ0 hQ (Complex.exp_ne_zero _) (hjQ α hα)).comp α
    hexpα).const_mul x).sub (hasDerivAt_id α)).add_const (1 / 2) |>.sub_const (x / 2)
  have heq : (fun β ↦ n20_lam (n73e_P x ^ 2) (cexp (2 * π * I * β / x))) =ᶠ[𝓝 α]
      fun β ↦ x * n20_lam (n73e_Q x) (cexp (2 * π * I * β)) - β + 1 / 2 - x / 2 := by
    filter_upwards [n73d_L_eventually_nhds hx.ne hα] with β hβ
    exact n73e_lam_jt hx β (hjQ β hβ)
  have key := d1.unique (d2.congr_of_eventuallyEq heq)
  rw [n20c_SB_eq, n20c_SB_eq]
  have hμ : cexp (2 * π * I * α) ≠ 0 := Complex.exp_ne_zero _
  have hν : cexp (2 * π * I * α / x) ≠ 0 := Complex.exp_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : I ^ 2 = -1 := I_sq
  generalize weierP (n73e_Q x) (cexp (2 * π * I * α)) = wQ at key ⊢
  generalize weierP (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) = wP at key ⊢
  generalize cexp (2 * π * I * α) = μ at key hμ ⊢
  generalize cexp (2 * π * I * α / x) = ν at key hν ⊢
  field_simp at key
  have hwP : wP = x * (2 * π * I * x * wQ - 1) / (2 * π * I) := by
    field_simp; linear_combination key
  rw [hwP]
  field_simp
  linear_combination (-1 : ℂ) * hI

/-- The direction `α ∉ ½ − a + ℤ + xℤ` is the point `a ∉ ½ − α + ℤ + xℤ`. -/
lemma n73e_L_swap2 {α a : ℂ} (h : α ∉ n73d_L x (1 / 2 - a)) : a ∉ n73d_L x (1 / 2 - α) :=
  n73e_L_swap h

/-- `θ_{P²}(w_k) ≠ 0` (`w_k = −T/(P²)^k`) off the lattice `a ∈ ½ + ℤ + xℤ`. -/
lemma n73e_thetaP0 (hx : x.im < 0) {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) (k : ℤ) :
    n20_theta (n73e_P x ^ 2) (-n73e_T x a / (n73e_P x ^ 2) ^ k) ≠ 0 := by
  have h := n73e_thetaP hx (α := 0) (a := a) (by rwa [sub_zero]) k
  rwa [mul_zero, zero_div, Complex.exp_zero, one_mul] at h

/-- `θ_Q(z) ≠ 0` off the lattice. -/
lemma n73e_thetaQ0 (hx : x.im < 0) {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) :
    n20_theta (n73e_Q x) (cexp (2 * π * I * a)) ≠ 0 := by
  have h := n73d_jQ_ne hx (β := 0) (a := a) (by rwa [sub_zero])
  rw [zero_add] at h
  exact h

/-- The algebra of `n73e_theorem91_c_flat`. -/
lemma n73e_alg91c (GQ1 GQ2 G11 G12 G21 G22 nQ nP1 nP2 SQ1 SQ2 SP1 SP2 JQ JP N Bd A B c x k : ℂ)
    (hx : x ≠ 0) (hJQ : JQ ≠ 0) (hJP : JP ≠ 0) (hD : SQ2 - SQ1 ≠ 0)
    (hb1 : GQ1 = N * (Bd - c * (A * G11 - B * G12)))
    (hb2 : GQ2 = N * (Bd - c * (A * G21 - B * G22)))
    (sQ : GQ1 - GQ2 = (SQ2 - SQ1) * nQ / JQ) (sP1 : G11 - G21 = (SP2 - SP1) * nP1 / JP)
    (sP2 : G12 - G22 = (SP2 - SP1) * nP2 / JP)
    (hc1 : SQ1 - SP1 / x ^ 2 = k) (hc2 : SQ2 - SP2 / x ^ 2 = k) :
    -c * N * (A * nP1 - B * nP2) = JP * nQ / (x ^ 2 * JQ) := by
  have hS : SP2 - SP1 = x ^ 2 * (SQ2 - SQ1) := by
    have h : (SQ2 - SP2 / x ^ 2) - (SQ1 - SP1 / x ^ 2) = 0 := by rw [hc1, hc2, sub_self]
    field_simp at h
    linear_combination -h
  have E : (SQ2 - SQ1) * nQ / JQ = (SP2 - SP1) / JP * (-c * N * (A * nP1 - B * nP2)) := by
    rw [← sQ, hb1, hb2]
    linear_combination (-c * N * A) * sP1 + (c * N * B) * sP2
  rw [hS] at E
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  calc -c * N * (A * nP1 - B * nP2)
      = (x ^ 2 * (SQ2 - SQ1) / JP * (-c * N * (A * nP1 - B * nP2))) *
          (JP / (x ^ 2 * (SQ2 - SQ1))) := by field_simp
    _ = (SQ2 - SQ1) * nQ / JQ * (JP / (x ^ 2 * (SQ2 - SQ1))) := by rw [← E]
    _ = JP * nQ / (x ^ 2 * JQ) := by field_simp

/-- The algebra of `n73e_theorem91_c_Gc`. -/
lemma n73e_alg91c2 (GQ G1 G2 nQ n1 n2 SQ SP JQ JP N Bd A B c x k : ℂ)
    (hx : x ≠ 0) (hJQ : JQ ≠ 0) (hJP : JP ≠ 0)
    (hb : GQ = N * (Bd - c * (A * G1 - B * G2)))
    (hn : -c * N * (A * n1 - B * n2) = JP * nQ / (x ^ 2 * JQ))
    (hc : SQ - SP / x ^ 2 = k) :
    GQ + SQ * nQ / JQ = N * (Bd - c * (A * (G1 + SP * n1 / JP) - B * (G2 + SP * n2 / JP))) +
      k / JQ * nQ := by
  rw [← hc, hb]
  have h2 : N * (Bd - c * (A * (G1 + SP * n1 / JP) - B * (G2 + SP * n2 / JP))) =
      N * (Bd - c * (A * G1 - B * G2)) + SP / JP * (-c * N * (A * n1 - B * n2)) := by ring
  rw [h2, hn]
  field_simp
  ring

/-- `S_Q(μ′) ≠ S_Q(μ)` for `α′ ∉ ±α + ℤ + xℤ`. -/
lemma n73e_SB_ne (hx : x.im < 0) {α α' : ℂ} (hα : α ∉ n73d_L x 0) (hα' : α' ∉ n73d_L x 0)
    (h1 : α' ∉ n73d_L x α) (h2 : α' ∉ n73d_L x (-α)) :
    n20_SB (n73e_Q x) (cexp (2 * π * I * α')) - n20_SB (n73e_Q x) (cexp (2 * π * I * α)) ≠ 0 := by
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have e1 : cexp (2 * π * I * α') / cexp (2 * π * I * α) = cexp (2 * π * I * (α' - α)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have e2 : cexp (2 * π * I * α) * cexp (2 * π * I * α') = cexp (2 * π * I * (α' + α)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have m1 : α' - α ∉ n73d_L x 0 := by
    rintro ⟨m, n, h⟩; exact h1 ⟨m, n, by linear_combination h⟩
  have m2 : α' + α ∉ n73d_L x 0 := by
    rintro ⟨m, n, h⟩; exact h2 ⟨m, n, by linear_combination h⟩
  rw [n20c_SB_eq, n20c_SB_eq, show ∀ u v : ℂ, -u - -v = -(u - v) from fun u v ↦ by ring,
    weierP_sub hQ0 hQ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (n73d_mu_ne hx hα)
      (n73d_mu_ne hx hα'), e1, e2]
  refine neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.exp_ne_zero _) (pow_ne_zero _ (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ)))
    (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx m1)))
    (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx m2)))
    (mul_ne_zero (pow_ne_zero _ (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _)
      (n73d_mu_ne hx hα))) (pow_ne_zero _ (jTheta_ne_zero hQ0 hQ (Complex.exp_ne_zero _)
      (n73d_mu_ne hx hα')))))

/-- **Theorem 91 (c), the law of `n`** (v89): `L_h[n^P](a) = J_{P²}·n^Q(z)/(x²·J_Q)`.

Scope: `Im x < 0`, `z = e^{2πia}`, `n = n20_flat`, `L_h = n73e_Lh`; off the lattice
`a ∈ ½ + ℤ + xℤ`, where `n^Q` and the terms of `L_h[n^P]` have their poles. The proof uses (b)
for `𝒢̃` at two directions, so it assumes a line admissible for the strip `0` at `c₀ = ½`
(`hadm`, as in (b)); the statement does not depend on it. -/
theorem n73e_theorem91_c_flat (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) :
    n73e_Lh x (n20_flat (n73e_P x ^ 2)) a =
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) * n20_flat (n73e_Q x) (cexp (2 * π * I * a)) /
        (x ^ 2 * qPochhammerInf (n73e_Q x) (n73e_Q x)) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  obtain ⟨α, hα⟩ := n73e_exists_not_mem ((n73d_L_countable x 0).union
    (n73d_L_countable x (1 / 2 - a)))
  simp only [mem_union, not_or] at hα
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨α', hα'⟩ := n73e_exists_not_mem ((((n73d_L_countable x 0).union
    (n73d_L_countable x (1 / 2 - a))).union (n73d_L_countable x α)).union
    (n73d_L_countable x (-α)))
  simp only [mem_union, not_or] at hα'
  obtain ⟨⟨⟨h0', h1'⟩, h2'⟩, h3'⟩ := hα'
  have haα := n73e_L_swap2 hα1
  have haα' := n73e_L_swap2 h1'
  have hb1 := n73e_theorem91_b_Gt hx hadm hα0 haα ha
  have hb2 := n73e_theorem91_b_Gt hx hadm h0' haα' ha
  have hz1 := n73e_thetaQ0 hx ha
  have hθ : n20_theta (n73e_Q x) (cexp (2 * π * I * α) * cexp (2 * π * I * a)) ≠ 0 := by
    unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx haα
  have hθ' : n20_theta (n73e_Q x) (cexp (2 * π * I * α') * cexp (2 * π * I * a)) ≠ 0 := by
    unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx haα'
  have sQ := n20_Gt_sub hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hα0)
    (Complex.exp_ne_zero _) (n73d_mu_ne hx h0') (Complex.exp_ne_zero _) hθ hθ' hz1
  have hT := n73e_T_ne (x := x) a
  have hP := n73e_P_ne (x := x)
  have hw1 : -n73e_T x a / n73e_P x ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP)
  have hw2 : -n73e_T x a / n73e_P x ^ 4 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 4 hP)
  have tP : ∀ β, a ∉ n73d_L x (1 / 2 - β) → ∀ k : ℤ,
      n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * β / x) * (-n73e_T x a / (n73e_P x ^ 2) ^ k))
        ≠ 0 := fun β h k ↦ n73e_thetaP hx h k
  have sP1 := n20_Gt_sub hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα0)
    (Complex.exp_ne_zero _) (n73d_nu_ne hx h0') hw1
    (by rw [n73e_w1_eq]; exact tP α haα 1) (by rw [n73e_w1_eq]; exact tP α' haα' 1)
    (by rw [n73e_w1_eq]; exact n73e_thetaP0 hx ha 1)
  have sP2 := n20_Gt_sub hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα0)
    (Complex.exp_ne_zero _) (n73d_nu_ne hx h0') hw2
    (by rw [n73e_w2_eq]; exact tP α haα 2) (by rw [n73e_w2_eq]; exact tP α' haα' 2)
    (by rw [n73e_w2_eq]; exact n73e_thetaP0 hx ha 2)
  unfold n73e_L91 n73e_Ksh at hb1 hb2
  unfold n73e_Lh n73e_Ksh
  have h := n73e_alg91c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ hx0
    (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ)
    (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2)
    (n73e_SB_ne hx hα0 h0' h2' h3') hb1 hb2 sQ sP1 sP2 (n73e_SB_const hx hα0)
    (n73e_SB_const hx h0')
  linear_combination h

/-- **Theorem 91 (c), the law of `𝒢^∘`** (v89):
`𝒢^∘_Q(z) = L[𝒢^∘_P](a) + (i/(2πx·J_Q))·n^Q(z)`.

Scope: as `n73e_theorem91_b_Gt`; `𝒢^∘ = n73e_Gc` at the paired directions `μ = e^{2πiα}` and
`ν = e^{2πiα/x}` (it does not depend on the direction, Theorem 90 (c)). The constant
`i/(2πx)` is `n73e_SB_const`. -/
theorem n73e_theorem91_c_Gc (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α))
    (ha : a ∉ n73d_L x (1 / 2)) :
    n73e_Gc (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_L91 x δ h₀ (n73e_Gc (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a +
        I / (2 * π * x * qPochhammerInf (n73e_Q x) (n73e_Q x)) *
          n20_flat (n73e_Q x) (cexp (2 * π * I * a)) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hb := n73e_theorem91_b_Gt hx hadm hα haα ha
  have hn := n73e_theorem91_c_flat hx hadm ha
  unfold n73e_L91 n73e_Ksh at hb
  unfold n73e_Lh n73e_Ksh at hn
  unfold n73e_Gc n73e_L91 n73e_Ksh
  beta_reduce
  have h := n73e_alg91c2 (n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)))
    (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2))
    (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 4))
    (n20_flat (n73e_Q x) (cexp (2 * π * I * a)))
    (n20_flat (n73e_P x ^ 2) (-n73e_T x a / n73e_P x ^ 2))
    (n20_flat (n73e_P x ^ 2) (-n73e_T x a / n73e_P x ^ 4))
    (n20_SB (n73e_Q x) (cexp (2 * π * I * α)))
    (n20_SB (n73e_P x ^ 2) (cexp (2 * π * I * α / x)))
    (qPochhammerInf (n73e_Q x) (n73e_Q x)) (qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2))
    (n73e_N91 x a) (deriv (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2))
    (n73e_wt x (1 / 2) * (n73e_P x ^ 2)⁻¹ * n73e_T x a * n33_FI x ((a - 1 / 2 - 1) / z9_b x))
    (n73e_wt x (1 / 2) * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - 1 / 2) / z9_b x))
    (2 * π * I / x) x (I / (2 * π * x)) hx0
    (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ)
    (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2) hb
    (by linear_combination hn) (n73e_SB_const hx hα)
  linear_combination h

/-- Theorem 91 (c) along a given admissible line; `n73e_theorem91_c` is the tagged form. -/
theorem n73e_theorem91_c_line (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) :
    n73e_Lh x (n20_flat (n73e_P x ^ 2)) a =
        qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
          n20_flat (n73e_Q x) (cexp (2 * π * I * a)) /
            (x ^ 2 * qPochhammerInf (n73e_Q x) (n73e_Q x)) ∧
      ∀ α : ℂ, α ∉ n73d_L x 0 → a ∉ n73d_L x (1 / 2 - α) →
        n73e_Gc (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n73e_Gc (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a +
            I / (2 * π * x * qPochhammerInf (n73e_Q x) (n73e_Q x)) *
              n20_flat (n73e_Q x) (cexp (2 * π * I * a)) :=
  ⟨n73e_theorem91_c_flat hx hadm ha, fun _ hα haα ↦ n73e_theorem91_c_Gc hx hadm hα haα ha⟩


/-- Theorem 91 along a given admissible line; `n73e_theorem91` is the tagged form. -/
theorem n73e_theorem91_line (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_R (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        x * n73e_Lh x (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
      n20_U (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_L91 x δ h₀ (n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
      (a ∉ n73d_L x (1 / 2) →
        n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
        n73e_Lh x (n20_flat (n73e_P x ^ 2)) a =
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
            n20_flat (n73e_Q x) (cexp (2 * π * I * a)) /
              (x ^ 2 * qPochhammerInf (n73e_Q x) (n73e_Q x)) ∧
        n73e_Gc (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n73e_Gc (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a +
            I / (2 * π * x * qPochhammerInf (n73e_Q x) (n73e_Q x)) *
              n20_flat (n73e_Q x) (cexp (2 * π * I * a))) :=
  ⟨n73e_theorem91_a hx hα haα, n73e_theorem91_b_U hx hadm hα haα, fun ha ↦
    ⟨n73e_theorem91_b_Gt hx hadm hα haα ha, n73e_theorem91_c_flat hx hadm ha,
      n73e_theorem91_c_Gc hx hadm hα haα ha⟩⟩


/-- **Theorem 91 (c)** (v89): `L_h[n^P] = J_{P²}·n^Q/(x²·J_Q)` and
`𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q`.

Scope: the conjunction of `n73e_theorem91_c_flat` and `n73e_theorem91_c_Gc` (see there), along
any line admissible for the strip `0` at `c₀ = ½` (such lines exist, `n73e_half_adm_lower`). The
text's "for all a" is an identity of meromorphic functions: at the lattice `a ∈ ½ + ℤ + xℤ`
`n^Q`, `𝒢^∘_Q` and the terms of the right sides have poles, so it is stated off that lattice
(and the second identity off `a ∈ ½ − α + ℤ + xℤ`, the poles of `𝒢^∘` in the direction).
[formalises: v89 Theorem 91 (c)] -/
theorem n73e_theorem91_c (hx : x.im < 0) {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      n73e_Lh x (n20_flat (n73e_P x ^ 2)) a =
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
            n20_flat (n73e_Q x) (cexp (2 * π * I * a)) /
              (x ^ 2 * qPochhammerInf (n73e_Q x) (n73e_Q x)) ∧
        ∀ α : ℂ, α ∉ n73d_L x 0 → a ∉ n73d_L x (1 / 2 - α) →
          n73e_Gc (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
            n73e_L91 x δ h₀ (n73e_Gc (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a +
              I / (2 * π * x * qPochhammerInf (n73e_Q x) (n73e_Q x)) *
                n20_flat (n73e_Q x) (cexp (2 * π * I * a)) :=
  ⟨n73e_half_adm_lower hx, fun _ _ hadm ↦ n73e_theorem91_c_line hx hadm ha⟩

/-- **Theorem 91** (v89), the whole theorem: for `Im x < 0`, `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`, `z = e^{2πia}`: (a) `R^Q_μ = x·L_h[R^P_ν]`; (b) `𝒰^Q_μ = L[𝒰^P_ν]` and
`𝒢̃^Q_μ = L[𝒢̃^P_ν]`; (c) `L_h[n^P] = J_{P²}·n^Q/(x²J_Q)` and
`𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q`.

Scope: the conjunction of `n73e_theorem91_a`, `n73e_theorem91_b`, `n73e_theorem91_c`, with `L`
along any line admissible for the strip `0` at `c₀ = ½` (such lines exist,
`n73e_half_adm_lower`). The text's "for all a" is an identity of meromorphic functions; the
poles are left out: `a ∈ ½ − α + ℤ + xℤ` everywhere, and the lattice `a ∈ ½ + ℤ + xℤ` for `𝒢̃`,
`n` and `𝒢^∘`.
[formalises: v89 Theorem 91] -/
theorem n73e_theorem91 (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ}
    (haα : a ∉ n73d_L x (1 / 2 - α)) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      n20_R (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          x * n73e_Lh x (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
        n20_U (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
        (a ∉ n73d_L x (1 / 2) →
          n20_Gt (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
            n73e_L91 x δ h₀ (n20_Gt (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a ∧
          n73e_Lh x (n20_flat (n73e_P x ^ 2)) a =
            qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
              n20_flat (n73e_Q x) (cexp (2 * π * I * a)) /
                (x ^ 2 * qPochhammerInf (n73e_Q x) (n73e_Q x)) ∧
          n73e_Gc (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
            n73e_L91 x δ h₀ (n73e_Gc (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a +
              I / (2 * π * x * qPochhammerInf (n73e_Q x) (n73e_Q x)) *
                n20_flat (n73e_Q x) (cexp (2 * π * I * a))) :=
  ⟨n73e_half_adm_lower hx, fun _ _ hadm ↦ n73e_theorem91_line hx hadm hα haα⟩

end MockTheta.N73
