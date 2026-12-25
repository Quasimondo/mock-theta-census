module

public import MockTheta.N37T26
import Mathlib.Tactic

/-!
# v35 Proposition M (i) and (ii)

Notation of `MockTheta.N37Defs`. `𝐒_y` is `n37_Sy` (first row `1, 𝒥(a), 𝒥(a + x)` with the
continued `𝒥 = n34_mc_cJ` of `MockTheta.N34LMCont`), `W = R·𝐒_y`.

* `n37_Mer x f`: `f : ℂ² → ℂ` is holomorphic off `κ ∈ P` and `D·f` extends to an entire function,
  `D(c₀) = (pw̃; p²)_∞` (entire in `c₀`, isolated zeros): "meromorphic with poles at most on `P`".
* `n37_propM_i_row`: every entry of `𝐒_y` and of `W` is `n37_Mer`.
* `n37_propM_ii`: (S) for all `(a, κ)`, `κ ∉ P`.
* `n37_propM_i_ii`: Proposition M (i) and (ii).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  QSeries.Analytic QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-- `D(c₀) = (pw̃; p²)_∞`, `p = e^{−πi/x}`, `w̃ = e^{2πic₀/x}`. -/
def n37_D (x c₀ : ℂ) : ℂ :=
  qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x)

/-- `f` is holomorphic on `{κ ∉ P}` and `D·f` extends to an entire function of `(a, c₀)`. -/
def n37_Mer (x : ℂ) (f : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {p | p.2 + x / 2 ∉ n34_mc_P x} ∧
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧
      ∀ p : ℂ × ℂ, p.2 + x / 2 ∉ n34_mc_P x → H p = n37_D x p.2 * f p

lemma n37_D_diff (hx : 0 < x.im) : Differentiable ℂ fun p : ℂ × ℂ ↦ n37_D x p.2 :=
  (n34_mc_propM_i hx).2.2.2.2.1.comp differentiable_snd

lemma n37_mer_of_diff (hx : 0 < x.im) {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f) :
    n37_Mer x f :=
  ⟨hf.differentiableOn, fun p ↦ n37_D x p.2 * f p, (n37_D_diff hx).mul hf, fun _ _ ↦ rfl⟩

lemma n37_mer_add {f g : ℂ × ℂ → ℂ} (hf : n37_Mer x f) (hg : n37_Mer x g) :
    n37_Mer x fun p ↦ f p + g p := by
  obtain ⟨hf1, Hf, hHf, ef⟩ := hf
  obtain ⟨hg1, Hg, hHg, eg⟩ := hg
  exact ⟨hf1.add hg1, fun p ↦ Hf p + Hg p, hHf.add hHg,
    fun p hp ↦ by beta_reduce; rw [ef p hp, eg p hp]; ring⟩

lemma n37_mer_mul {f g : ℂ × ℂ → ℂ} (hg : Differentiable ℂ g) (hf : n37_Mer x f) :
    n37_Mer x fun p ↦ g p * f p := by
  obtain ⟨hf1, Hf, hHf, ef⟩ := hf
  exact ⟨hg.differentiableOn.mul hf1, fun p ↦ g p * Hf p, hg.mul hHf,
    fun p hp ↦ by beta_reduce; rw [ef p hp]; ring⟩

lemma n37_mer_mul_right {f g : ℂ × ℂ → ℂ} (hf : n37_Mer x f) (hg : Differentiable ℂ g) :
    n37_Mer x fun p ↦ f p * g p := by
  simpa only [mul_comm] using n37_mer_mul hg hf

lemma n37_mer_shift {f : ℂ × ℂ → ℂ} (hf : n37_Mer x f) : n37_Mer x fun p ↦ f (p.1 + x, p.2) := by
  obtain ⟨hf1, Hf, hHf, ef⟩ := hf
  have hs : Differentiable ℂ fun p : ℂ × ℂ ↦ (p.1 + x, p.2) := by fun_prop
  refine ⟨hf1.comp hs.differentiableOn fun p hp ↦ hp, fun p ↦ Hf (p.1 + x, p.2), hHf.comp hs,
    fun p hp ↦ ef (p.1 + x, p.2) hp⟩

lemma n37_mer_cJ (hx : 0 < x.im) : n37_Mer x fun p ↦ n34_mc_cJ x p.1 p.2 := by
  obtain ⟨-, -, hc, ⟨H, hH, eH⟩, -, -⟩ := n34_mc_propM_i hx
  exact ⟨hc, H, hH, fun p hp ↦ eH p.1 p.2 hp⟩

lemma n37_mer_nu (hx : 0 < x.im) : n37_Mer x fun p ↦ n34_l_nu x p.1 p.2 := by
  refine ⟨fun p hp ↦ (n34_mc_nu_diff hx p (n34_mc_good_of hx hp)).differentiableWithinAt,
    fun p ↦ n34_mc_nuD x p.1 p.2, n34_mc_nuD_diff hx, fun p hp ↦ ?_⟩
  beta_reduce
  rw [n34_mc_nuD_eq hx (n34_mc_good_of hx hp), n34_l_D_s0 hx, n37_D]

/-- **Proposition M (i), the rest of the matrix**: every entry of `𝐒_y` and of `W = R·𝐒_y` is
holomorphic off `P` in `(a, c₀)`, and `D` times it is entire. -/
theorem n37_propM_i_row (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (i j : Fin 3) :
    n37_Mer x (fun p ↦ n37_Sy x δ p.1 p.2 i j) ∧
    n37_Mer x (fun p ↦ (n37_R x p.1 p.2 * n37_Sy x δ p.1 p.2) i j) := by
  have hI := n37_I_diff hx hδ hδ'
  have hI0 : Differentiable ℂ fun p : ℂ × ℂ ↦ n21_I x δ ((p.1 - p.2) / z9_b x) :=
    hI.comp (by fun_prop)
  have hI1 : Differentiable ℂ fun p : ℂ × ℂ ↦ n21_I x δ ((p.1 - p.2 - 1) / z9_b x) :=
    hI.comp (by fun_prop)
  have hI0x : Differentiable ℂ fun p : ℂ × ℂ ↦ n21_I x δ ((p.1 + x - p.2) / z9_b x) :=
    hI.comp (by fun_prop)
  have hI1x : Differentiable ℂ fun p : ℂ × ℂ ↦ n21_I x δ ((p.1 + x - p.2 - 1) / z9_b x) :=
    hI.comp (by fun_prop)
  have hν := n37_mer_nu hx
  have hνx := n37_mer_shift hν
  have hS : ∀ k j : Fin 3, n37_Mer x (fun p ↦ n37_Sy x δ p.1 p.2 k j) := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      simp only [n37_Sy, n37_SyG, n37_i0, n37_i1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · exact n37_mer_of_diff hx (differentiable_const _)
    · exact n37_mer_cJ hx
    · exact n37_mer_shift (n37_mer_cJ hx)
    · exact n37_mer_of_diff hx (differentiable_const _)
    · exact n37_mer_mul_right hν hI0
    · exact n37_mer_mul_right hνx hI0x
    · exact n37_mer_of_diff hx (differentiable_const _)
    · exact n37_mer_mul_right hν hI1
    · exact n37_mer_mul_right hνx hI1x
  have hR : ∀ i k : Fin 3, Differentiable ℂ fun p : ℂ × ℂ ↦ n37_R x p.1 p.2 i k := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp only [n37_R, n37_wt, n37_T, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> fun_prop
  refine ⟨hS i j, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact n37_mer_add (n37_mer_add (n37_mer_mul (hR i 0) (hS 0 j)) (n37_mer_mul (hR i 1) (hS 1 j)))
    (n37_mer_mul (hR i 2) (hS 2 j))

/-- **Proposition M (ii)**: (S) `K·𝐉(S·P)·W(P) = Δ_y(P)·𝐉(P)` for all `(a, κ)`, `κ ∉ P`. -/
theorem n37_propM_ii (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a c₀ : ℂ)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
        (n37_R x a c₀ * n37_Sy x δ a c₀) = n37_Del x a c₀ * n37_frame x a c₀ := by
  have hg := n34_mc_good_of hx hP
  rw [← Matrix.mul_assoc]
  exact n37_S_of_Y hx hδ hδ' _ a c₀ (n37_Y_all hx hδ hδ' a hg) (n37_Y_all hx hδ hδ' (a + x) hg)

/-- **Proposition M (i) and (ii)** of v35. Let `Im x > 0`, `κ = c₀ + x/2`,
`P = {(m + ½)x + n + ½ : m, n ≥ 0}`.
(i) The first row `(1, 𝒥(a), 𝒥(a + x))` of `𝐒_y` continues from `𝒜₀` to a meromorphic function of
`(a, κ) ∈ ℂ²`: on `𝒜_k`, `k ≥ 0`, `𝒥(a) = ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n`; its poles are at most
those of `ν`, on `P`. The same holds for `W = R·𝐒_y`.
(ii) (S) `K·𝐉(S·P)·W(P) = Δ_y(P)·𝐉(P)` holds for all `(a, κ)`.

Scope: (i) is `n34_mc_propM_i` (for `𝒥`: independence of `k` and of the line, agreement with
`ν·J₀` on `𝒜₀`, holomorphy off `P`, `D·𝒥` entire) together with `n37_Mer` for every entry of
`𝐒_y` (`n37_Sy`) and of `W` (`n37_Mer`: holomorphic in `(a, c₀)` off `P`, and `D·f` entire for
`D = (pw̃; p²)_∞`, entire with isolated zeros); that the points of `P` are actual poles is not
claimed. (ii) is for `κ ∉ P`, where both sides are defined; `I` is `n21_I x δ` on a line
`e^{−iδ}ℝ`, `0 < δ < π/2 − arg b`. `κ` enters as `c₀ = κ − x/2`.
[formalises: v35 Proposition M (i and ii)] -/
theorem n37_propM_i_ii (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    ((∀ (a c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ), n34_l_adm x c₀ k δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) +
        n34_mc_tsum x a c₀ k) ∧
    (∀ (a c₀ : ℂ) (δ h₀ : ℝ), n28_adm x c₀ δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x)) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_mc_cJ x p.1 p.2) {p | p.2 + x / 2 ∉ n34_mc_P x} ∧
    (∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ a c₀ : ℂ, c₀ + x / 2 ∉ n34_mc_P x →
      H (a, c₀) = qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) *
        n34_mc_cJ x a c₀) ∧
    Differentiable ℂ (fun c₀ ↦
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x)) ∧
    (∀ c₀ : ℂ, ∀ᶠ c in 𝓝[≠] c₀,
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c / x)) (z9_Qt x) ≠ 0)) ∧
    (∀ i j : Fin 3, n37_Mer x (fun p ↦ n37_Sy x δ p.1 p.2 i j) ∧
      n37_Mer x (fun p ↦ (n37_R x p.1 p.2 * n37_Sy x δ p.1 p.2) i j)) ∧
    (∀ a c₀ : ℂ, c₀ + x / 2 ∉ n34_mc_P x →
      n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
        (n37_R x a c₀ * n37_Sy x δ a c₀) = n37_Del x a c₀ * n37_frame x a c₀) :=
  ⟨n34_mc_propM_i hx, n37_propM_i_row hx hδ hδ', fun a c₀ hP ↦ n37_propM_ii hx hδ hδ' a c₀ hP⟩

end MockTheta.N37
