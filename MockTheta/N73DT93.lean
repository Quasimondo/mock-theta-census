module

public import MockTheta.N73DKappa
import Mathlib.Tactic

/-!
# Theorem 93 of v91: the residue of `D = f_μ − Φ_y[g_ν]` at `α = 0`

Notation of `MockTheta.N73DT89`. `D(α, a) = f_μ(z) − Φ_y[g_ν](a)` (`n73d_D`), `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`. The elliptic function `𝔢(z; μ, μ′)` of Lemma P51 (ii) (`n20_ee`) has a simple
pole at `μ = 1`; with `μ = e^{κα}`, `α·𝔢 → 1/κ` (`n73d_ee_res`). So `f_μ` has the residue
`n_Q(z)/(2πi·(−E;Q)∞)` at `α = 0` (`n73d_F_res`) and `g_ν(w)` the residue
`x·n_P(w)/(2πi·(w̃P;P²)∞)` (`n73d_G_res`), and
`Res_{α=0} D = (2πi)⁻¹·[n_Q(z)/(−E;Q)∞ − x·𝒦_y[n_P](a)/(w̃P;P²)∞]` (`n73d_D_res`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x c₀ : ℂ} {δ h₀ : ℝ}

/-- `α·𝔢(z; e^{κα}, μ′) → 1/κ` as `α → 0`. -/
theorem n73d_ee_res {B μ' z κ : ℂ} (hB : ‖B‖ < 1) (hκ : κ ≠ 0) (hμ' : μ' ≠ 0) (hz : z ≠ 0)
    (h1 : jTheta B μ' ≠ 0) (h2 : jTheta B (-(μ' * z)) ≠ 0) (h3 : jTheta B (-z) ≠ 0) :
    Tendsto (fun α ↦ α * n20_ee B (cexp (κ * α)) μ' z) (𝓝[≠] 0) (𝓝 κ⁻¹) := by
  set A : ℂ → ℂ := fun μ ↦ μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') *
    jTheta B (-(μ * μ' * z)) * jTheta B (-z) /
    (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ' * jThetaHat B μ) with hA
  have hJ := qPochhammerInf_self_ne_zero hB
  have hA1 : A 1 = -1 := by
    simp only [hA, one_mul, jThetaHat_one, one_div]
    rw [jTheta_inv hB hμ']
    field_simp
  have hAc : ContinuousAt A 1 := by
    have c1 : ContinuousAt (fun μ : ℂ ↦ jTheta B (μ / μ')) 1 :=
      ContinuousAt.comp (g := jTheta B) (f := fun μ : ℂ ↦ μ / μ')
        (differentiableAt_jTheta hB (by simpa using inv_ne_zero hμ')).continuousAt
        (by fun_prop)
    have c2 : ContinuousAt (fun μ : ℂ ↦ jTheta B (-(μ * μ' * z))) 1 :=
      ContinuousAt.comp (g := jTheta B) (f := fun μ : ℂ ↦ -(μ * μ' * z))
        (differentiableAt_jTheta hB (by simpa using mul_ne_zero hμ' hz)).continuousAt
        (by fun_prop)
    have c3 : ContinuousAt (fun μ : ℂ ↦ jTheta B (-(μ * z))) 1 :=
      ContinuousAt.comp (g := jTheta B) (f := fun μ : ℂ ↦ -(μ * z))
        (differentiableAt_jTheta hB (by simpa using hz)).continuousAt (by fun_prop)
    have c4 : ContinuousAt (jThetaHat B) 1 :=
      (differentiableAt_jThetaHat hB one_ne_zero).continuousAt
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [one_mul, jThetaHat_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h1) (pow_ne_zero 3 hJ)
  have heq : ∀ α : ℂ, α * n20_ee B (cexp (κ * α)) μ' z =
      A (cexp (κ * α)) * -((cexp (κ * α) - 1) / α)⁻¹ := by
    intro α
    rw [n20_ee, jTheta_eq hB (cexp (κ * α)), inv_div, show 1 - cexp (κ * α) =
      -(cexp (κ * α) - 1) by ring]
    simp only [hA]
    generalize cexp (κ * α) - 1 = d
    ring
  simp only [heq]
  have hd : HasDerivAt (fun α : ℂ ↦ cexp (κ * α)) κ 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul κ).cexp
    simpa using this
  have hs : Tendsto (fun α : ℂ ↦ (cexp (κ * α) - 1) / α) (𝓝[≠] 0) (𝓝 κ) := by
    have := hd.tendsto_slope_zero
    simp only [zero_add, mul_zero, Complex.exp_zero, smul_eq_mul] at this
    refine this.congr fun α ↦ ?_
    rw [div_eq_inv_mul]
  have hmu : Tendsto (fun α : ℂ ↦ cexp (κ * α)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun α : ℂ ↦ cexp (κ * α) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have := (hAc.tendsto.comp hmu).mul (hs.inv₀ hκ).neg
  rw [hA1, show (-1 : ℂ) * -κ⁻¹ = κ⁻¹ by ring] at this
  exact this

/-- Near `α = 0`: `α ∉ ℤ + xℤ` and `a ∉ ½ − α + ℤ + xℤ`, for `a ∉ ½ + ℤ + xℤ`. -/
lemma n73d_ev_dir (hx : x.im < 0) {a : ℂ} (ha0 : a ∉ n73d_L x (1 / 2)) :
    ∀ᶠ α in 𝓝[≠] (0 : ℂ), α ∉ n73d_L x 0 ∧ a ∉ n73d_L x (1 / 2 - α) := by
  have hx' : x.im ≠ 0 := hx.ne
  have h0 : (0 : ℂ) ∉ n73d_L x (1 / 2 - a) := by
    rintro ⟨m, n, h⟩; exact ha0 ⟨m, n, by linear_combination h⟩
  have h2 := (n73d_L_eventually_nhds hx' h0).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [n73d_L_eventually hx' 0 0, h2] with α h1 h3
  refine ⟨h1, ?_⟩
  rintro ⟨m, n, h⟩; exact h3 ⟨m, n, by linear_combination h⟩

/-- A second direction `t` with `a ∉ ½ − t + ℤ + xℤ`. -/
lemma n73d_dir_off (hx : x.im < 0) (a : ℂ) :
    ∃ t : ℂ, t ∉ n73d_L x 0 ∧ a ∉ n73d_L x (1 / 2 - t) := by
  obtain ⟨t, ht, hat⟩ := n73d_other_dir hx (a - 1 / 2)
  exact ⟨t, ht, fun ⟨m, n, h⟩ ↦ hat ⟨m, n, by linear_combination h⟩⟩

/-- **The residue of `f_μ` at `α = 0`**: `α·f_μ(z) → n_Q(z)/(2πi·(−E;Q)∞)`. -/
theorem n73d_F_res (hx : x.im < 0) (c₀ : ℂ) {a : ℂ} (ha0 : a ∉ n73d_L x (1 / 2)) :
    Tendsto (fun α ↦ α * n73d_F x c₀ α a) (𝓝[≠] 0)
      (𝓝 ((2 * π * I)⁻¹ * n73d_nQ x c₀ (cexp (2 * π * I * a)) /
        qPochhammerInf (-n73e_E c₀) (n73e_Q x))) := by
  obtain ⟨t, ht, hat⟩ := n73d_dir_off hx a
  have hQ := n73d_norm_Q hx
  have hee := n73d_ee_res (κ := 2 * π * I) (μ' := cexp (2 * π * I * t))
    (z := cexp (2 * π * I * a)) hQ (by simp [Real.pi_ne_zero]) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)
    (jTheta_ne_zero (n73d_eQ_ne x) hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx ht))
    (by rw [n73d_mu_z]; exact n73d_jQ_ne hx hat)
    (by have := n73d_jQ_ne hx (β := 0) (a := a) (by simpa using ha0); simpa using this)
  have hlim := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
    (n73d_F x c₀ t a)).add (hee.mul_const (n73d_nQ x c₀ (cexp (2 * π * I * a)) /
      qPochhammerInf (-n73e_E c₀) (n73e_Q x)))
  rw [zero_mul, zero_add] at hlim
  refine (hlim.congr' ?_).trans (by rw [mul_div_assoc])
  filter_upwards [n73d_ev_dir hx ha0] with α ⟨h1, h2⟩
  simp only [id]
  have := n73d_F_sub (c₀ := c₀) hx h1 ht h2 hat ha0
  linear_combination (-α) * this

/-- **The residue of `g_ν` at `α = 0`**: `α·g_ν(w) → x·n_P(w)/(2πi·(w̃P;P²)∞)` at
`w = −T·P^{2k}`. -/
theorem n73d_G_res (hx : x.im < 0) (c₀ : ℂ) {a : ℂ} (ha0 : a ∉ n73d_L x (1 / 2)) (k : ℤ) :
    Tendsto (fun α ↦ α * n73d_g x c₀ (cexp (2 * π * I * α / x))
        (-(n73e_T x a * (n73e_P x ^ 2) ^ k))) (𝓝[≠] 0)
      (𝓝 (x / (2 * π * I) * n73d_nP x c₀ (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) /
        qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2))) := by
  obtain ⟨t, ht, hat⟩ := n73d_dir_off hx a
  have hx0 := n27_x_ne_zero hx
  have hP2 := n73d_norm_P2 hx
  have hw0 : -(n73e_T x a * (n73e_P x ^ 2) ^ k) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (n73e_T_ne a) (zpow_ne_zero _ (n73d_P2_ne x)))
  have hee := n73d_ee_res (κ := 2 * π * I / x) (μ' := cexp (2 * π * I * t / x))
    (z := -(n73e_T x a * (n73e_P x ^ 2) ^ k)) hP2 (by simp [Real.pi_ne_zero, hx0])
    (Complex.exp_ne_zero _) hw0
    (jTheta_ne_zero (n73d_P2_ne x) hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx ht))
    (by
      have := n73d_jP_ne hx k hat
      rw [← n73d_nu_T x t a k] at this
      convert this using 2; ring)
    (by
      have := n73d_jP_ne hx (β := 0) (a := a) k (by simpa using ha0)
      rw [neg_neg]; convert this using 2; rw [n73e_T]; congr 1; ring)
  simp only [show ∀ α : ℂ, 2 * π * I / x * α = 2 * π * I * α / x from fun α ↦ by ring,
    inv_div] at hee
  have hlim := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
    (n73d_g x c₀ (cexp (2 * π * I * t / x)) (-(n73e_T x a * (n73e_P x ^ 2) ^ k)))).add
    (hee.mul_const (n73d_nP x c₀ (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) /
      qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)))
  rw [zero_mul, zero_add] at hlim
  refine (hlim.congr' ?_).trans (by rw [mul_div_assoc])
  filter_upwards [n73d_ev_dir hx ha0] with α ⟨h1, h2⟩
  simp only [id]
  have := n73d_G_sub (c₀ := c₀) hx h1 ht h2 hat ha0 k
  linear_combination (-α) * this

/-- **The residue of `D` at `α = 0`** (Theorem 93 of v91):
`α·D(α, a) → (2πi)⁻¹·[n_Q(z)/(−E;Q)∞ − x·𝒦_y[n_P](a)/(w̃P;P²)∞]`. -/
theorem n73d_D_res (hx : x.im < 0) (c₀ : ℂ) (δ h₀ : ℝ) {a : ℂ} (ha0 : a ∉ n73d_L x (1 / 2)) :
    Tendsto (fun α ↦ α * n73d_D x c₀ δ h₀ α a) (𝓝[≠] 0)
      (𝓝 ((2 * π * I)⁻¹ * (n73d_nQ x c₀ (cexp (2 * π * I * a)) /
        qPochhammerInf (-n73e_E c₀) (n73e_Q x) - x * n73e_K x c₀ (n73d_nP x c₀) a /
          qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)))) := by
  have e0 : -n73e_T x a = -(n73e_T x a * (n73e_P x ^ 2) ^ (0 : ℤ)) := by simp
  have e1 : -n73e_T x a / n73e_P x ^ 2 = -(n73e_T x a * (n73e_P x ^ 2) ^ (-1 : ℤ)) := by
    rw [zpow_neg_one]; ring
  have hF := n73d_F_res hx c₀ ha0
  have hG0 := (n73d_G_res hx c₀ ha0 0).const_mul (n73e_i0 x c₀ a)
  have hG1 := (n73d_G_res hx c₀ ha0 (-1)).const_mul (n73e_i1 x c₀ a)
  have hj := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))).mul_const
    (n73e_j0 x c₀ δ h₀ a)
  have h := ((hF.sub hj).sub hG0).sub hG1
  simp only [id] at h
  rw [← e0, ← e1, zero_mul, sub_zero] at h
  convert h using 1
  · funext α
    unfold n73d_D n73e_Phi
    rw [e1, e0]
    ring
  · unfold n73e_K
    congr 1
    field_simp
    ring

lemma n73d_D_zero (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) (ha : n34_l_adm x c₀ 0 δ h₀) {α a : ℂ}
    (hα : α ∉ n73d_L x 0) (haα : a ∉ n73d_L x (1 / 2 - α)) : n73d_D x c₀ δ h₀ α a = 0 := by
  unfold n73d_D n73d_F
  rw [n73d_theorem89_full hx hk hy ha hα a haα, sub_self]

/-- **Theorem 93** (v91). Let `Im x < 0`, `κ̂ > −½`, `y ∉ q^ℕ` and a line admissible for the
strip `0`, and `D(α, a) = f_μ(z) − Φ_y[g_ν](a)`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}`, `z = e^{2πia}`.
(i) Off its poles (`α ∈ ℤ + xℤ`, `α + a ∈ ½ + ℤ + xℤ`), `D` is elliptic in `α` for `ℤ + xℤ`,
has period `1` in `a` and solves `L_E·D = 0` in `a`;
(ii) for `a ∉ ½ + ℤ + xℤ`, `D` has at `α = 0` at most a simple pole, with
`Res_{α=0} D = (2πi)⁻¹·[n_Q(z)/(−E;Q)∞ − x·𝒦_y[n_P](a)/(w̃P;P²)∞]`;
(iii) Theorem 89 (`D = 0`) holds iff `𝒦_y[n_P] = κ_y·n_Q` with `κ_y = (w̃P;P²)∞/(x·(−E;Q)∞)`.
Scope: the residue is the limit of `α·D(α, a)` as `α → 0`. (ii) is proved directly (from
Lemma P51 (ii) for both families, `n73d_F_res`, `n73d_G_res`). (i) is read off from Theorem 89
(`n73d_theorem89_full`, by which `D = 0`), not proved as in v91 from Theorem 78 and Lemma P57;
in (iii) the direction "⇐" is likewise Theorem 89, not Lemma P67, and "⇒" is (ii).
Meromorphy of `D` on `ℂ²` is not stated.
[formalises: v91 Theorem 93] -/
theorem n73d_theorem93 (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) (ha : n34_l_adm x c₀ 0 δ h₀) :
    (∀ α, α ∉ n73d_L x 0 → ∀ a, a ∉ n73d_L x (1 / 2 - α) →
      n73d_D x c₀ δ h₀ (α + 1) a = n73d_D x c₀ δ h₀ α a ∧
      n73d_D x c₀ δ h₀ (α + x) a = n73d_D x c₀ δ h₀ α a ∧
      n73d_D x c₀ δ h₀ α (a + 1) = n73d_D x c₀ δ h₀ α a ∧
      n73e_LE x c₀ (n73d_D x c₀ δ h₀ α) a = 0) ∧
    (∀ a, a ∉ n73d_L x (1 / 2) →
      Tendsto (fun α ↦ α * n73d_D x c₀ δ h₀ α a) (𝓝[≠] 0)
        (𝓝 ((2 * π * I)⁻¹ * (n73d_nQ x c₀ (cexp (2 * π * I * a)) /
          qPochhammerInf (-n73e_E c₀) (n73e_Q x) - x * n73e_K x c₀ (n73d_nP x c₀) a /
            qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2))))) ∧
    ((∀ α, α ∉ n73d_L x 0 → ∀ a, a ∉ n73d_L x (1 / 2 - α) → n73d_D x c₀ δ h₀ α a = 0) ↔
      ∀ a, a ∉ n73d_L x (1 / 2) → n73e_K x c₀ (n73d_nP x c₀) a =
        qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) /
          (x * qPochhammerInf (-n73e_E c₀) (n73e_Q x)) * n73d_nQ x c₀ (cexp (2 * π * I * a))) := by
  have hZ := fun {α a : ℂ} ↦ n73d_D_zero (α := α) (a := a) hx hk hy ha
  refine ⟨fun α hα a haα ↦ ?_, fun a ha0 ↦ n73d_D_res hx c₀ δ h₀ ha0, ⟨fun hD a ha0 ↦ ?_,
    fun _ α hα a haα ↦ hZ hα haα⟩⟩
  · have h1 : α + 1 ∉ n73d_L x 0 := by
      simpa using n73d_L_shift (x := x) (a := α) 1 0 hα
    have h2 : α + x ∉ n73d_L x 0 := by
      simpa using n73d_L_shift (x := x) (a := α) 0 1 hα
    have h3 : a ∉ n73d_L x (1 / 2 - (α + 1)) := fun ⟨m, n, h⟩ ↦
      haα ⟨m - 1, n, by push_cast; linear_combination h⟩
    have h4 : a ∉ n73d_L x (1 / 2 - (α + x)) := fun ⟨m, n, h⟩ ↦
      haα ⟨m, n - 1, by push_cast; linear_combination h⟩
    refine ⟨by rw [hZ h1 h3, hZ hα haα], by rw [hZ h2 h4, hZ hα haα],
      by rw [hZ hα (n73d_L_add_one haα), hZ hα haα], ?_⟩
    unfold n73e_LE
    rw [hZ hα haα, hZ hα (n73d_L_add_x haα), hZ hα (n73d_L_add_two_x haα)]
    ring
  · have hres := n73d_D_res hx c₀ δ h₀ ha0
    have h0 : Tendsto (fun α ↦ α * n73d_D x c₀ δ h₀ α a) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [n73d_ev_dir hx ha0] with α ⟨h1, h2⟩
      rw [hD α h1 a h2, mul_zero]
    have hR := tendsto_nhds_unique hres h0
    have hx0 := n27_x_ne_zero hx
    have hPE := n73d_PE_ne hx (n73d_hE_of hx hk hy)
    have hPW := n73d_PW_ne hx (n73d_hs_of hx hk hy)
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [mul_eq_zero, sub_eq_zero] at hR
    rcases hR with h | h
    · exact absurd h (inv_ne_zero h2pi)
    · field_simp at h ⊢
      linear_combination -h

end MockTheta.N73
