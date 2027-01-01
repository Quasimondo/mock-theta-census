module

public import MockTheta.N73DKappa
import Mathlib.Tactic

/-!
# Whole forms of Theorems 81, 82, 83, Observation D2 and Lemmas P50, P55, P59 (v81–v88)

With `ν_{−q}(a) = c_a` (`n73d_nu_eq_ca`) the right side `Φ_y[g]` of Theorem 89 at `c₀ = 0` is
`c_a·[J(a/b) − I((a−1)/b)·g(−T) + P⁻¹T·I(a/b)·g(−T/P²)]` (`n73d_Phi0_ca`), so Theorems 81, 82,
83 and Observation D2 hold as stated, with `c_a` (`MockTheta.N73DCor` had them with `ν_{−q}`).
The constants: `κ_y = (w̃P; P²)∞/(x·(−E; Q)∞)` (`n73d_kappa_y`) gives the constant of Lemma P50
(`n73d_kap0_eq`), of Lemma P55 (`n73d_kapN_eq`) and of Lemma P59.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x : ℂ}

/-- `Φ_y[g](a)` at `c₀ = 0` is `c_a·[J(a/b) − I((a−1)/b)·g(−T) + P⁻¹T·I(a/b)·g(−T/P²)]`. -/
theorem n73d_Phi0_ca (hx : x ∈ slitPlane) (δ h₀ : ℝ) (g : ℂ → ℂ) (a : ℂ) :
    n73e_Phi x 0 δ h₀ g a = n27_ca x a * (n39_J δ h₀ x 0 (a / z9_b x) -
      n33_FI x ((a - 1) / z9_b x) * g (-n73e_T x a) +
      (n73e_P x)⁻¹ * n73e_T x a * n33_FI x (a / z9_b x) * g (-n73e_T x a / n73e_P x ^ 2)) := by
  unfold n73e_Phi n73e_j0 n73e_i0 n73e_i1
  simp only [n73d_nu_eq_ca hx, n73d_wt_zero, sub_zero]
  ring

/-- **Theorem 83** (v84), the case `y = −q` of Theorem 89: for `Im x < 0`, a line admissible for
the strip `0` at `c₀ = 0`, every `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}` and every
`a ∉ ½ − α + ℤ + xℤ`:
`f_μ(e^{2πia}) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−T) + P⁻¹T·I(a/b)·g_ν(−T/P²)]`, with `f_μ` the
sums of `(E_{Q,1})` and `g_ν` those of `(E_{P²,−P})` (`n20_g`).
Scope: `c_a = n27_ca x a`, `I = n33_FI` (`= n27_I x 0`, `n73d_FI_eq`), `J = n39_J` along the
given line (one exists: `n73d_adm_zero`); the pole points `a ∈ ½ − α + ℤ + xℤ` are left out.
[formalises: v84 Theorem 83] -/
theorem n73d_theorem83_ca (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n27_ca x a * (n39_J δ h₀ x 0 (a / z9_b x) -
        n33_FI x ((a - 1) / z9_b x) *
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x)) (-n73e_T x a) +
        (n73e_P x)⁻¹ * n73e_T x a * n33_FI x (a / z9_b x) *
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))
            (-n73e_T x a / n73e_P x ^ 2)) := by
  rw [n73d_theorem83 hx ha hα a haα, n73d_Phi0_ca (n33_lower_slit hx)]

/-- **Theorem 82** (v83): the three pairs `(μ_k, ν_k) = (Q^{1/2}, −1), (−Q^{1/2}, −P), (−1, P)`
(`α = −x/2, ½ − x/2, ½`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}`) and the means
`F° = ½(f_{μ₁} + f_{μ₂})`, `U° = ½(g_{ν₁} + g_{ν₂})`: for `Im x < 0`, `k = 1, 2, 3` and all `a`
off the poles, `f_{μ_k}(z) = Φ[g_{ν_k}](a)` and `F°(z) = Φ[U°](a)`, where
`Φ[g](a) = c_a·[J(a/b) − I((a−1)/b)·g(−T) + P⁻¹T·I(a/b)·g(−T/P²)]`.
Scope: as in `n73d_theorem83_ca`; `Φ[g] = n73e_Phi x 0`, which is this expression
(`n73d_Phi0_ca`); the pole points are left out.
[formalises: v83 Theorem 82] -/
theorem n73d_theorem82_ca (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    (∀ g : ℂ → ℂ, ∀ a, n73e_Phi x 0 δ h₀ g a = n27_ca x a * (n39_J δ h₀ x 0 (a / z9_b x) -
      n33_FI x ((a - 1) / z9_b x) * g (-n73e_T x a) +
      (n73e_P x)⁻¹ * n73e_T x a * n33_FI x (a / z9_b x) * g (-n73e_T x a / n73e_P x ^ 2))) ∧
    (∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a, a ∉ n73d_L x (1 / 2 - α) →
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a) ∧
    ∀ a, a ∉ n73d_L x (1 / 2 - -x / 2) → a ∉ n73d_L x (1 / 2 - (-x / 2 + 1 / 2)) →
      (n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2))) (cexp (2 * π * I * a)) +
        n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2 + 1 / 2))) (cexp (2 * π * I * a))) / 2 =
      n73e_Phi x 0 δ h₀ (fun w ↦
        (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2) / x)) w +
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2 + 1 / 2) / x)) w) / 2)
        a :=
  ⟨n73d_Phi0_ca (n33_lower_slit hx) δ h₀, n73d_theorem82 hx ha⟩

/-- **Observation D2** (v81, the duality at the three points of order two): the statement of
Theorem 82 of v83 (`n73d_theorem82_ca`), with `c_a`. Same scope.
[formalises: v81 Observation D2] -/
theorem n73d_observationD2_ca (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    (∀ g : ℂ → ℂ, ∀ a, n73e_Phi x 0 δ h₀ g a = n27_ca x a * (n39_J δ h₀ x 0 (a / z9_b x) -
      n33_FI x ((a - 1) / z9_b x) * g (-n73e_T x a) +
      (n73e_P x)⁻¹ * n73e_T x a * n33_FI x (a / z9_b x) * g (-n73e_T x a / n73e_P x ^ 2))) ∧
    (∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a, a ∉ n73d_L x (1 / 2 - α) →
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a) ∧
    ∀ a, a ∉ n73d_L x (1 / 2 - -x / 2) → a ∉ n73d_L x (1 / 2 - (-x / 2 + 1 / 2)) →
      (n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2))) (cexp (2 * π * I * a)) +
        n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2 + 1 / 2))) (cexp (2 * π * I * a))) / 2 =
      n73e_Phi x 0 δ h₀ (fun w ↦
        (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2) / x)) w +
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2 + 1 / 2) / x)) w) / 2)
        a :=
  n73d_theorem82_ca hx ha

/-- **Theorem 81** (v82): for `a = ½` (`z = −1`) and `a = ½ + x` (`z = −q`), and `(μ, ν)` one of
`(Q^{1/2}, −1), (−Q^{1/2}, R), (−1, −R)` (`α = −x/2, ½ − x/2, ½`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`, `R = −P`):
`f_μ(z) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−1) + P⁻¹·I(a/b)·g_ν(−1/P²)]`.
Scope: as in `n73d_theorem83_ca`; `T = 1` at both points (`n73d_T_half`, `n73d_T_halfx`).
[formalises: v82 Theorem 81] -/
theorem n73d_theorem81_ca (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    ∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a ∈ ({1 / 2, 1 / 2 + x} : Set ℂ),
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n27_ca x a * (n39_J δ h₀ x 0 (a / z9_b x) -
          n33_FI x ((a - 1) / z9_b x) *
            n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x)) (-1) +
          (n73e_P x)⁻¹ * n33_FI x (a / z9_b x) *
            n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x)) (-1 / n73e_P x ^ 2)) := by
  intro α hα a ha'
  have hT : n73e_T x a = 1 := by
    rcases ha' with rfl | rfl
    · exact n73d_T_half x
    · exact n73d_T_halfx hx
  rw [n73d_theorem81 hx ha α hα a ha', n73d_Phi0_ca (n33_lower_slit hx), hT]
  ring_nf

/-! ### The constants -/

/-- **Lemma P50** (v83): for `Im x < 0`, `n_Q(z) = ρ(1/z)/j(−z; Q)` (`n73d_nQ x 0`,
`ρ(y) = Σ_j Q^{j²}yʲ/(Q;Q)_j`) solves `(E_{Q,1})` without the `1` (in the variable `a`,
`z = e^{2πia}`), `n_P(w) = ρ_R(1/w)/j(−w; P²)` (`n73d_nP x 0`) solves the equation `(E_{P²,−P})`
of the pair without the `1`, and `𝒦[n_P] = κ·n_Q` with
`κ = x·κ₊·(−Q;Q)∞·J_Q³/(Π·J_B³)`, `J_Q = (Q;Q)∞`, `J_B = (P²;P²)∞`, `Π = (P;P²)∞`.
Scope: `𝒦 = n73e_K x 0` (with `ν_{−q} = c_a`, `n73d_nu_eq_ca`), `κ₊ = n27_kapP`; the identity is
stated off the poles `½ + ℤ + xℤ`. The proof is not v83's residue comparison: `κ` comes from
step 4 of the proof of Theorem 89 (`λ = 1`, `n73d_kappa_y`) and Jacobi's transformation.
[formalises: v83 Lemma P50] -/
theorem n73d_lemmaP50_whole (hx : x.im < 0) :
    (∀ a, n73e_LE x 0 (fun a ↦ n73d_nQ x 0 (cexp (2 * π * I * a))) a = 0) ∧
    (∀ w, w ≠ 0 → n73d_nP x 0 w = 0 + w / n73e_P x ^ 2 * n73d_nP x 0 (w / n73e_P x ^ 2) +
      -n73e_P x * (w / (n73e_P x ^ 2) ^ 2) * n73d_nP x 0 (w / (n73e_P x ^ 2) ^ 2)) ∧
    ∀ a, a ∉ n73d_L x (1 / 2) → n73e_K x 0 (n73d_nP x 0) a =
      x * n27_kapP x * qPochhammerInf (-n73e_Q x) (n73e_Q x) *
        qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
        (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) *
        n73d_nQ x 0 (cexp (2 * π * I * a)) := by
  refine ⟨fun a ↦ n73d_LE_nQ hx a, fun w hw ↦ ?_, fun a ha ↦ ?_⟩
  · have h := n73d_nP_eq (c₀ := 0) hx hw
    rwa [n73d_wt_zero, one_mul] at h
  · have h := n73d_kappa_y hx (c₀ := 0) (by rw [n73d_kh_zero]; norm_num) (n73d_hy_zero hx) a ha
    rwa [n73d_wt_zero, n73d_E_zero, one_mul, n73d_kap0_eq hx] at h

/-- **Lemma P59** (v88), the image of the flat solution: for `Im x < 0`, `κ̂ > −½` and
`y ∉ q^ℕ`: `n_Q` solves `L_E·n_Q = 0` (in `a`), `n_P` solves `(E_{P², −w̃P})` without the `1`,
and `𝒦_y[n_P] = κ_y·n_Q` with `κ_y = κ₀·(Pw̃;P²)∞·(−1;Q)∞/((P;P²)∞·(−E;Q)∞)`, `κ₀` the constant
of Lemma P50 (`x·κ₊·(−Q;Q)∞·J_Q³/(Π·J_B³)`), and `κ_y = (w̃P;P²)∞/(x·(−E;Q)∞)` (v91).
Scope: `n_Q = n73d_nQ`, `n_P = n73d_nP`, `𝒦_y = n73e_K`; the identity is stated off `½ + ℤ + xℤ`;
`y ∉ q^ℕ` is written `−E ≠ q^k` (`k ∈ ℕ`); the first two clauses hold for every `c₀`.
[formalises: v88 Lemma P59] -/
theorem n73d_lemmaP59_whole (hx : x.im < 0) {c₀ : ℂ} (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) :
    (∀ a, n73e_LE x c₀ (fun a ↦ n73d_nQ x c₀ (cexp (2 * π * I * a))) a = 0) ∧
    (∀ w, w ≠ 0 → n73d_nP x c₀ w = 0 + w / n73e_P x ^ 2 * n73d_nP x c₀ (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) *
        n73d_nP x c₀ (w / (n73e_P x ^ 2) ^ 2)) ∧
    (∀ a, a ∉ n73d_L x (1 / 2) → n73e_K x c₀ (n73d_nP x c₀) a =
      x * n27_kapP x * qPochhammerInf (-n73e_Q x) (n73e_Q x) *
          qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) *
        (qPochhammerInf (n73e_P x * n73e_wt x c₀) (n73e_P x ^ 2) *
          qPochhammerInf (-1) (n73e_Q x) /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (-n73e_E c₀) (n73e_Q x))) *
        n73d_nQ x c₀ (cexp (2 * π * I * a))) ∧
    x * n27_kapP x * qPochhammerInf (-n73e_Q x) (n73e_Q x) *
          qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) *
        (qPochhammerInf (n73e_P x * n73e_wt x c₀) (n73e_P x ^ 2) *
          qPochhammerInf (-1) (n73e_Q x) /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (-n73e_E c₀) (n73e_Q x))) =
      qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) /
        (x * qPochhammerInf (-n73e_E c₀) (n73e_Q x)) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hP : ‖n73e_P x‖ < 1 := by
    rw [norm_pow] at hP2; nlinarith [norm_nonneg (n73e_P x)]
  have hPi := n20c_Pinf_ne_zero hP2 hP
  have hm1 : qPochhammerInf (-1) (n73e_Q x) ≠ 0 := by
    rw [QSeries.Analytic.qPochhammerInf_eq_one_sub_mul (-1) hQ]
    exact mul_ne_zero (by norm_num) (n20c_Pinf_ne_zero hQ (by rwa [neg_one_mul, norm_neg]))
  have hPE := n73d_PE_ne hx (n73d_hE_of hx hk hy)
  have hval : x * n27_kapP x * qPochhammerInf (-n73e_Q x) (n73e_Q x) *
          qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) *
        (qPochhammerInf (n73e_P x * n73e_wt x c₀) (n73e_P x ^ 2) *
          qPochhammerInf (-1) (n73e_Q x) /
          (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
            qPochhammerInf (-n73e_E c₀) (n73e_Q x))) =
      qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) /
        (x * qPochhammerInf (-n73e_E c₀) (n73e_Q x)) := by
    rw [← n73d_kap0_eq hx, mul_comm (n73e_P x) (n73e_wt x c₀)]
    field_simp
  refine ⟨fun a ↦ n73d_LE_nQ hx a, fun w hw ↦ n73d_nP_eq hx hw, fun a ha ↦ ?_, hval⟩
  rw [hval]
  exact n73d_kappa_y hx hk hy a ha

/-- **Lemma P55** (v87): for `Im x < 0`, with `n_R(z) = ρ_R(1/z)/j(−z; Q)`,
`ρ_R(y) = Σ_j RʲQ^{j²}yʲ/(Q;Q)_j` (`n73d_nQ x (−x/2)`, `R = e^{−πix}`) and
`n_P(w) = ρ_P(1/w)/j(−w; P²)` (`n73d_nP x (−x/2)`): `n_R` solves `L_R·n_R = 0` (in `a`), `n_P`
solves `(E_{P², P})` without the `1`, and `𝒦♮[n_P] = κ♮·n_R` with
`κ♮ = x·ρ₊·Π_R·J_Q³/(Π_P·J_{P²}³)`, `Π_t = (−t;t²)∞`, `ρ₊ = −(ix)^{−1/2}(R/P)^{1/6}`.
Scope: `𝒦♮ = n73e_K x (−x/2)`, `ρ₊ = n26_t84_rho (−x)`; the identity is stated off `½ + ℤ + xℤ`.
The proof is not v87's (through `M·V₊(P) = ρ₊·V₊(R)`): `κ♮` comes from Lemma P59 at
`c₀ = −x/2` (`n73d_kappa_y`, `κ♮ = (−P;P²)∞/(x(−R;Q)∞)`) and Jacobi's transformation.
[formalises: v87 Lemma P55] -/
theorem n73d_lemmaP55_whole (hx : x.im < 0) :
    (∀ a, n73e_LE x (-x / 2) (fun a ↦ n73d_nQ x (-x / 2) (cexp (2 * π * I * a))) a = 0) ∧
    (∀ w, w ≠ 0 → n73d_nP x (-x / 2) w = 0 + w / n73e_P x ^ 2 * n73d_nP x (-x / 2)
      (w / n73e_P x ^ 2) + n73e_P x * (w / (n73e_P x ^ 2) ^ 2) *
        n73d_nP x (-x / 2) (w / (n73e_P x ^ 2) ^ 2)) ∧
    ∀ a, a ∉ n73d_L x (1 / 2) → n73e_K x (-x / 2) (n73d_nP x (-x / 2)) a =
      x * N26.n26_t84_rho (-x) * qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x) *
        qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
        (qPochhammerInf (-n73e_P x) (n73e_P x ^ 2) *
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) *
        n73d_nQ x (-x / 2) (cexp (2 * π * I * a)) := by
  have hx0 := n27_x_ne_zero hx
  have hc : (-x / 2).im = -(x.im / 2) := by simp [neg_div]
  refine ⟨fun a ↦ n73d_LE_nQ hx a, fun w hw ↦ ?_, fun a ha ↦ ?_⟩
  · have h := n73d_nP_eq (c₀ := -x / 2) hx hw
    rwa [n73e_wt_half hx0, neg_one_mul, neg_neg] at h
  · have h := n73d_kappa_y hx (c₀ := -x / 2) (by rw [n73d_kh_half hx hc]; norm_num)
      (n73d_hy_half hx hc) a ha
    rwa [n73e_wt_half hx0, n73e_E_half, neg_one_mul, n73d_kapN_eq hx] at h

end MockTheta.N73
