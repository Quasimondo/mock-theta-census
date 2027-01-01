module

public import MockTheta.N73DT89
public import MockTheta.N73EP63
import Mathlib.Tactic

/-!
# Lemma P59 of v88 from the case `c₀ = 0`

Notation of `MockTheta.N73DT89`. `𝒦ᴱ_y[n](a) = i₀ᴱ(a)·n(−T) + i₁ᴱ(a)·n(−T/P²)` (`n73d_KE`) is
`𝒦_y` with `ν_y(a)` replaced by its explicit factor `ν°(a)` (`n39_nuE`); `ν_y = Φ_b(s₀)·ν°`
(`n73d_nu_split`), so `𝒦_y = Φ_b(s₀)·𝒦ᴱ_y` (`n73d_K_eq`).

`n73d_KE_transfer`: if `𝒦ᴱ_0[n⁰_P] = κ₀·n⁰_Q` at the point `a₁ = a − c₀` (the member `y = −q`,
`c₀ = 0`), then `𝒦ᴱ_y[n_P] = κ₀·n_Q` at `a`. The proof is v88's:
`n_P(w) = n⁰_P(w/w̃)·j(−w/w̃)/j(−w)`, `n_Q(z) = n⁰_Q(z/E)·j(−z/E)/j(−z)`, and
`h(a) = j(T; P²)/j(−z; Q)` is the explicit exponential of `n73d_h_eq`; all exponentials cancel.
In the normalisation `𝒦ᴱ` the factor `r(a)` of v88 is `1`; the factor `Φ_b(s₀)` of
`ν_y` becomes the constant `κ_y = Φ_b(s₀)·κ₀`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x c₀ : ℂ}

/-- `𝒦ᴱ_y[n](a) = i₀ᴱ(a)·n(−T) + i₁ᴱ(a)·n(−T/P²)`, with `ν°` in place of `ν_y`. -/
def n73d_KE (x c₀ : ℂ) (n : ℂ → ℂ) (a : ℂ) : ℂ :=
  n73e_i0E x c₀ a * n (-n73e_T x a) + n73e_i1E x c₀ a * n (-n73e_T x a / n73e_P x ^ 2)

lemma n73d_nu_split (x a c₀ : ℂ) :
    n39_nu x a c₀ = n39_Phi x (n34_l_s x c₀ 0) * n39_nuE x a c₀ := by
  unfold n39_nu n39_nuE; ring

lemma n73d_K_eq (x c₀ : ℂ) (n : ℂ → ℂ) (a : ℂ) :
    n73e_K x c₀ n a = n39_Phi x (n34_l_s x c₀ 0) * n73d_KE x c₀ n a := by
  unfold n73e_K n73d_KE n73e_i0 n73e_i1 n73e_i0E n73e_i1E
  rw [n73d_nu_split]; ring

lemma n73d_T_sub (x c₀ a : ℂ) : n73e_T x a = n73e_wt x c₀ * n73e_T x (a - c₀) := by
  rw [n73e_T, n73e_T, n73e_wt, ← Complex.exp_add]; congr 1; ring

lemma n73d_z_sub (c₀ a : ℂ) :
    cexp (2 * π * I * a) = n73e_E c₀ * cexp (2 * π * I * (a - c₀)) := by
  rw [n73e_E, ← Complex.exp_add]; congr 1; ring

/-- `j(u/B; B) = −(u/B)·j(u; B)`. -/
lemma n73d_j_div {B u : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hu : u ≠ 0) :
    jTheta B (u / B) = -(u / B) * jTheta B u := by
  have h := jTheta_mul_q hB0 hB (div_ne_zero hu hB0) (z := u / B)
  rw [mul_div_cancel₀ _ hB0] at h
  rw [h]; field_simp

lemma n73d_exp_cancel (hx0 : x ≠ 0) (a c₀ : ℂ) :
    n39_nuE x a c₀ * cexp (-(π * I * (a - c₀ - 1 + x / 2) ^ 2 / x)) * n73e_wt x c₀ =
      n39_nuE x (a - c₀) 0 * cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) := by
  have key : cexp (-(π * I * a)) * cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) *
      cexp (-(π * I * (a - c₀ - 1 + x / 2) ^ 2 / x)) * cexp (2 * π * I * c₀ / x) =
      cexp (-(π * I * (a - c₀))) * cexp (π * I * 0 ^ 2 / x - 2 * π * I * (a - c₀) * 0 / x) *
      cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) := by
    simp only [← Complex.exp_add]; congr 1; field_simp; ring
  unfold n39_nuE n73e_wt
  linear_combination I / (z9_b x * cexp (2 * π * I * x / 8)) * key

/-- **The transfer** (the reduction in the proof of Lemma P59 of v88): `𝒦ᴱ_0[n⁰_P] = κ₀·n⁰_Q` at
`a − c₀` gives `𝒦ᴱ_y[n_P] = κ₀·n_Q` at `a`, for `a ∉ ½ + ℤ + xℤ`, `a ∉ c₀ + ½ + ℤ + xℤ`. -/
theorem n73d_KE_transfer (hx : x.im < 0) (κ₀ : ℂ) {a : ℂ} (ha0 : a ∉ n73d_L x (1 / 2))
    (ha1 : a ∉ n73d_L x (c₀ + 1 / 2))
    (h : n73d_KE x 0 (n73d_nP x 0) (a - c₀) =
      κ₀ * n73d_nQ x 0 (cexp (2 * π * I * (a - c₀)))) :
    n73d_KE x c₀ (n73d_nP x c₀) a = κ₀ * n73d_nQ x c₀ (cexp (2 * π * I * a)) := by
  have hx0 := n27_x_ne_zero hx
  have hb := n33_b_ne (n33_lower_slit hx)
  have hP0 := n73e_P_ne (x := x)
  have hP2 := n73d_P2_ne x
  have hnP2 := n73d_norm_P2 hx
  have hE := n73d_exp_cancel hx0 a c₀
  have hT := n73d_T_sub x c₀ a
  have hz := n73d_z_sub c₀ a
  set a₁ := a - c₀ with ha₁
  have ha1' : a₁ ∉ n73d_L x (1 / 2) := by
    rintro ⟨m, n, hm⟩; exact ha1 ⟨m, n, by rw [ha₁] at hm; linear_combination hm⟩
  have hJA : jTheta (n73e_Q x) (-cexp (2 * π * I * a)) ≠ 0 := by
    have := n73d_jQ_ne hx (β := 0) (a := a) (by simpa using ha0); simpa using this
  have hJ1 : jTheta (n73e_Q x) (-cexp (2 * π * I * a₁)) ≠ 0 := by
    have := n73d_jQ_ne hx (β := 0) (a := a₁) (by simpa using ha1'); simpa using this
  have hTa := n73e_T_ne (x := x) a
  have hT1 := n73e_T_ne (x := x) a₁
  have hr : (I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ mul_ne_zero I_ne_zero hx0 h.1
  have hjA := n73d_h_eq hx a
  have hj1 := n73d_h_eq hx a₁
  have hdA := n73d_j_div hP2 hnP2 hTa
  have hd1 := n73d_j_div hP2 hnP2 hT1
  have hw0 : n73e_wt x 0 = 1 := n73d_wt_zero x
  have hE0 : n73e_E 0 = 1 := n73d_E_zero
  have hwt : n73e_wt x c₀ ≠ 0 := Complex.exp_ne_zero _
  have hEc : n73e_E c₀ ≠ 0 := Complex.exp_ne_zero _
  have r0 : n73e_wt x c₀ * n73e_P x / -n73e_T x a =
      n73e_wt x 0 * n73e_P x / -n73e_T x a₁ := by
    rw [hw0, hT]; field_simp
  have r1 : n73e_wt x c₀ * n73e_P x / (-n73e_T x a / n73e_P x ^ 2) =
      n73e_wt x 0 * n73e_P x / (-n73e_T x a₁ / n73e_P x ^ 2) := by
    rw [hw0, hT]; field_simp
  have rq : -n73e_E c₀ / cexp (2 * π * I * a) = -n73e_E 0 / cexp (2 * π * I * a₁) := by
    rw [hE0, hz]; field_simp
  unfold n73d_KE n73d_nP n73d_nQ at h ⊢
  rw [r0, r1, rq]
  simp only [n73e_i0E, n73e_i1E, sub_zero, neg_div, neg_neg, hw0, mul_one] at h ⊢
  rw [hdA, hjA] at ⊢
  rw [hd1, hj1] at h
  set I0 := n33_FI x ((a₁ - 1) / z9_b x)
  set I1 := n33_FI x (a₁ / z9_b x)
  set JA := jTheta (n73e_Q x) (-cexp (2 * π * I * a))
  set J1 := jTheta (n73e_Q x) (-cexp (2 * π * I * a₁))
  set GA := cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x))
  set G1 := cexp (-(π * I * (a₁ - 1 + x / 2) ^ 2 / x))
  have hG1 : G1 ≠ 0 := Complex.exp_ne_zero _
  have hGA : GA ≠ 0 := Complex.exp_ne_zero _
  field_simp at h ⊢
  apply mul_right_cancel₀ hG1
  linear_combination (-(I0 * n20_rho (n73e_P x ^ 2) (-(n73e_P x / n73e_T x a₁))) +
    -(n73e_P x * I1 * n20_rho (n73e_P x ^ 2) (-(n73e_P x ^ 3 / n73e_T x a₁)))) * hE + GA * h

/-- Lemma P50 of v83 in the normalisation `𝒦ᴱ` (`c₀ = 0`): `𝒦ᴱ_0[n⁰_P] = κ₀·n⁰_Q` off
`½ + ℤ + xℤ`. Since `ν_{−q}(a) = Φ_b(ix/(2b))·ν°(a)` and `ν°(a)` is `c_a` up to a constant
factor `≠ 0`, this is the statement `𝒦[n_P] = κ·n_Q` of v83 whenever `Φ_b(ix/(2b)) ≠ 0`. -/
def n73d_P50 (x : ℂ) : Prop :=
  ∃ κ₀ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) →
    n73d_KE x 0 (n73d_nP x 0) a = κ₀ * n73d_nQ x 0 (cexp (2 * π * I * a))

/-- **Lemma P59** (v88), the proportionality, given Lemma P50 of v83 (`n73d_P50`): for every `c₀`
and `Im x < 0`, `𝒦_y[n_P] = κ_y·n_Q` off `½ + ℤ + xℤ` and `c₀ + ½ + ℤ + xℤ`, with
`κ_y = Φ_b(s₀)·κ₀`. Scope: the value of `κ_y` in the form of v88 (through `κ₀` of v83) and the
first two clauses (`n_Q`, `n_P` solve the homogeneous equations) are not stated here. The tagged
form, with Lemma P50 proved, is `n73d_lemmaP59_full` (`MockTheta.N73DP50`). -/
theorem n73d_lemmaP59 (hx : x.im < 0) (h50 : n73d_P50 x) :
    ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)) := by
  obtain ⟨κ₀, h⟩ := h50
  refine ⟨n39_Phi x (n34_l_s x c₀ 0) * κ₀, fun a ha0 ha1 ↦ ?_⟩
  have ha1' : a - c₀ ∉ n73d_L x (1 / 2) := by
    rintro ⟨m, n, hm⟩; exact ha1 ⟨m, n, by linear_combination hm⟩
  rw [n73d_K_eq, n73d_KE_transfer hx κ₀ ha0 ha1 (h _ ha1')]; ring

/-- **Theorem 89** (v88), given Lemma P50 of v83 (`n73d_P50`). Let `Im x < 0`, `κ̂ > −½`,
`y ∉ q^ℕ` (`y = −E·q`, `q = e^{2πix}`: the condition is `−E ∉ q^ℕ₀`), and a line admissible for
the strip `0` (one exists by `n73e_adm_of_kh`). For every direction `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`, and every `a ∉ ½ − α + ℤ + xℤ`:

  `f_μ(e^{2πia}) = ν_y(a)·[J₀ − w̃·I((a₁−1)/b)·g_ν(−T) + w̃P⁻¹T·I(a₁/b)·g_ν(−T/P²)]`.

Scope: the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are left out; the sums are
`n20_g` (`n73d_f`, `n73d_g`), the right side is `n73e_Phi`. The tagged form, with Lemma P50
proved, is `n73d_theorem89_full` (`MockTheta.N73DP50`). -/
theorem n73d_theorem89_of_P50 (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ 0 δ h₀) (h50 : n73d_P50 x) {α : ℂ} (hα : α ∉ n73d_L x 0) (a : ℂ)
    (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73d_f x c₀ (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a :=
  n73d_theorem89 hx hk hy ha (n73d_lemmaP59 hx h50) hα a haα

end MockTheta.N73
