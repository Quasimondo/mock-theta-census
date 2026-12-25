module

public import QSeries.Analytic.QDifferenceVanish
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# v91 Lemma P67: the lemma in two variables for the family

Let `Im x < 0`, `Q = e^{−2πix}`, `z = e^{2πia}` and
`L_E·u = u(a) − (z/Q)·u(a + x) − E·(z/Q²)·u(a + 2x)` (notation of v88). Let `D(α, a)` be
holomorphic off the set `α + a ∈ ½ + ℤ + xℤ`, elliptic in `α` for `ℤ + xℤ`, of period `1` in
`a`, with `L_E·D = 0` in `a`. Then `D = 0`.

The proof is that of the text: on the line `a = c − α` the function `D̃(α) = D(α, c − α)` is
entire and `1`-periodic, so `D̃(α) = G(e^{2πiα})` with `G` holomorphic on `ℂ ∖ {0}`
(`n55e_periodic_factor`, via Mathlib's `Function.Periodic.cuspFunction`), and
`μ·G(μ) = (C/Q)·G(Qμ) + (EC/Q²)·G(Q²μ)`. With `H(d) = G(d²)` this is an equation
`d²·H(d) = α·H(rd) + β·H(r²d)`, `β ≠ 0`, of `QSeries.Analytic.eq_zero_of_sq_mul_eq_qDilations`
(for `E = 0` with `r⁴ = Q` in place of `r² = Q`), whose only holomorphic solution on
`ℂ ∖ {0}` is `0`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N55

open Complex Filter Topology Set Function QSeries.Analytic
open scoped Real

/-- A `1`-periodic entire function is `G(e^{2πiα})` with `G` holomorphic on `ℂ ∖ {0}`. -/
theorem n55e_periodic_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ∀ α, f (α + 1) = f α) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {0}ᶜ ∧ ∀ α, G (cexp (2 * π * I * α)) = f α := by
  have hper : Periodic f ((1 : ℝ) : ℂ) := fun α ↦ by simpa using hp α
  have hq : ∀ α : ℂ, Periodic.qParam 1 α = cexp (2 * π * I * α) := fun α ↦ by
    simp [Periodic.qParam]
  refine ⟨Periodic.cuspFunction 1 f, fun μ hμ ↦ ?_, fun α ↦ ?_⟩
  · have hμ0 : μ ≠ 0 := hμ
    have e := Periodic.qParam_right_inv (h := 1) one_ne_zero hμ0
    rw [← e]
    exact (Periodic.differentiableAt_cuspFunction one_ne_zero hper
      (hf _)).differentiableWithinAt
  · rw [← hq]; exact Periodic.eq_cuspFunction one_ne_zero hper α

/-- The polar set of Lemma P67 (v91): all `(α, a)` with `α + a ∈ ½ + ℤ + xℤ`. -/
def n55e_P67_poles (x : ℂ) : Set (ℂ × ℂ) :=
  {p | ∃ m n : ℤ, p.1 + p.2 = 1 / 2 + m + n * x}

theorem n55e_P67_notMem {x α a α' a' : ℂ} (h : (α, a) ∉ n55e_P67_poles x) (m n : ℤ)
    (he : α' + a' = α + a + m + n * x) : (α', a') ∉ n55e_P67_poles x := by
  rintro ⟨m', n', h'⟩
  apply h
  refine ⟨m' - m, n' - n, ?_⟩
  simp only at h' ⊢
  push_cast
  linear_combination h' - he

/-- The core of Lemma P67: a function `G` holomorphic on `ℂ ∖ {0}` with
`μ·G(μ) = A·G(Qμ) + B·G(Q²μ)` for `μ ≠ 0`, where `0 < |Q| < 1` and `A ≠ 0`, vanishes on
`ℂ ∖ {0}` (`B` is arbitrary). -/
theorem n55e_P67_core {Q A B : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hA : A ≠ 0) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {0}ᶜ)
    (hfe : ∀ μ : ℂ, μ ≠ 0 → μ * G μ = A * G (Q * μ) + B * G (Q ^ 2 * μ)) :
    ∀ μ : ℂ, μ ≠ 0 → G μ = 0 := by
  have hsq : ∀ μ : ℂ, μ ≠ 0 → ∃ d : ℂ, d ≠ 0 ∧ d ^ 2 = μ := by
    intro μ hμ
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    exact ⟨d, by rintro rfl; simp at hd; exact hμ hd.symm, hd⟩
  have hH : DifferentiableOn ℂ (fun d ↦ G (d ^ 2)) {0}ᶜ := by
    refine hG.comp (differentiableOn_pow 2) fun d hd ↦ ?_
    exact pow_ne_zero 2 hd
  have hd2 : ∀ d : ℂ, d ≠ 0 → d ^ 2 ≠ 0 := fun d hd ↦ pow_ne_zero 2 hd
  intro μ hμ
  obtain ⟨d₀, hd₀, rfl⟩ := hsq μ hμ
  rcases eq_or_ne B 0 with rfl | hB
  · -- `r⁴ = Q`: `d²·H(d) = 0·H(rd) + A·H(r²d)`
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq Q (by norm_num : 0 < 4)
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hQ0 hr.symm
    have hr1 : ‖r‖ < 1 := by
      have : ‖r‖ ^ 4 < 1 := by rw [← norm_pow, hr]; exact hQ
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg r) (by norm_num)).mp this
    refine eq_zero_of_sq_mul_eq_qDilations (α := 0) hr0 hr1 hA hH (fun d hd ↦ ?_) d₀ hd₀
    have h := hfe (d ^ 2) (hd2 d hd)
    have e : (r ^ 2 * d) ^ 2 = Q * d ^ 2 := by rw [← hr]; ring
    simp only [e, zero_mul, add_zero, zero_mul] at h ⊢
    linear_combination h
  · -- `r² = Q`
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq Q two_pos
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hQ0 hr.symm
    have hr1 : ‖r‖ < 1 := by
      have : ‖r‖ ^ 2 < 1 := by rw [← norm_pow, hr]; exact hQ
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg r) (by norm_num)).mp this
    refine eq_zero_of_sq_mul_eq_qDilations (α := A) hr0 hr1 hB hH (fun d hd ↦ ?_) d₀ hd₀
    have h := hfe (d ^ 2) (hd2 d hd)
    have e1 : (r * d) ^ 2 = Q * d ^ 2 := by rw [← hr]; ring
    have e2 : (r ^ 2 * d) ^ 2 = Q ^ 2 * d ^ 2 := by rw [← hr]; ring
    simp only [e1, e2]
    linear_combination h

/-- **Lemma P67** (v91, two variables, for the family): let `Im x < 0`, `Q = e^{−2πix}`, and
let `D(α, a)` be holomorphic off the set `α + a ∈ ½ + ℤ + xℤ`, elliptic in `α` for the lattice
`ℤ + xℤ`, of period `1` in `a`, with `L_E·D = 0` in `a`, where
`L_E·u = u(a) − (z/Q)·u(a + x) − E·(z/Q²)·u(a + 2x)`, `z = e^{2πia}`. Then `D = 0`.

Scope: "meromorphic on `ℂ²` with poles only on the set" is `DifferentiableOn ℂ` of the function
of the pair `(α, a)` on the complement of `n55e_P67_poles x`; the periods and the equation are
assumed at the points of this complement and the conclusion `D(α, a) = 0` is stated there. The
hypothesis `−E ∉ Q^ℤ` of the text is not needed (every `E ∈ ℂ`). The proof is the reduction of
the text to the line `a = c − α`; the last step is a growth argument with Liouville's theorem
(`QSeries.Analytic.eq_zero_of_sq_mul_eq_qDilations`) in place of the comparison of Laurent
coefficients.
[formalises: v91 Lemma P67] -/
theorem n55e_lemmaP67 {x E : ℂ} (hx : x.im < 0) {D : ℂ → ℂ → ℂ}
    (hD : ∀ p : ℂ × ℂ, p ∉ n55e_P67_poles x →
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ D p.1 p.2) p)
    (h1 : ∀ α a, (α, a) ∉ n55e_P67_poles x → D (α + 1) a = D α a)
    (hxp : ∀ α a, (α, a) ∉ n55e_P67_poles x → D (α + x) a = D α a)
    (ha : ∀ α a, (α, a) ∉ n55e_P67_poles x → D α (a + 1) = D α a)
    (hL : ∀ α a, (α, a) ∉ n55e_P67_poles x →
      D α a - cexp (2 * π * I * a) / cexp (-2 * π * I * x) * D α (a + x)
        - E * (cexp (2 * π * I * a) / cexp (-2 * π * I * x) ^ 2) * D α (a + 2 * x) = 0) :
    ∀ α a, (α, a) ∉ n55e_P67_poles x → D α a = 0 := by
  intro α₀ a₀ h₀
  set c := α₀ + a₀ with hc
  set Q := cexp (-2 * π * I * x) with hQ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hQ1 : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have : (-2 * π * I * x).re = 2 * π * x.im := by simp
    rw [this]
    nlinarith [Real.pi_pos]
  have hDc : ∀ {β β' b b' : ℂ}, β = β' → b = b' → D β b = D β' b' := by
    intro β β' b b' h h'; rw [h, h']
  have hS : ∀ (α' a' : ℂ) (m n : ℤ), α' + a' = c + m + n * x → (α', a') ∉ n55e_P67_poles x :=
    fun α' a' m n he ↦ n55e_P67_notMem h₀ m n he
  have hS0 : ∀ α : ℂ, (α, c - α) ∉ n55e_P67_poles x := fun α ↦ hS _ _ 0 0 (by simp)
  set Dt : ℂ → ℂ := fun α ↦ D α (c - α) with hDt
  have hDtd : Differentiable ℂ Dt := by
    intro α
    have hmap : DifferentiableAt ℂ (fun β : ℂ ↦ (β, c - β)) α :=
      differentiableAt_id.prodMk ((differentiableAt_const c).sub differentiableAt_id)
    exact (hD _ (hS0 α)).comp α hmap
  have hDtp : ∀ α, Dt (α + 1) = Dt α := by
    intro α
    simp only [hDt]
    rw [← ha (α + 1) (c - (α + 1)) (hS _ _ 0 0 (by ring)), ← h1 α (c - α) (hS0 α)]
    exact hDc rfl (by ring)
  obtain ⟨G, hG, hGe⟩ := n55e_periodic_factor hDtd hDtp
  set C := cexp (2 * π * I * c) with hC
  have hC0 : C ≠ 0 := Complex.exp_ne_zero _
  have hexp : ∀ α : ℂ, cexp (2 * π * I * α) ≠ 0 := fun α ↦ Complex.exp_ne_zero _
  have hmu1 : ∀ α : ℂ, cexp (2 * π * I * (α - x)) = Q * cexp (2 * π * I * α) := by
    intro α; rw [hQ, ← Complex.exp_add]; congr 1; ring
  have hmu2 : ∀ α : ℂ, cexp (2 * π * I * (α - 2 * x)) = Q ^ 2 * cexp (2 * π * I * α) := by
    intro α; rw [hQ, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hz : ∀ α : ℂ, cexp (2 * π * I * (c - α)) * cexp (2 * π * I * α) = C := by
    intro α; rw [hC, ← Complex.exp_add]; congr 1; ring
  have hfe : ∀ μ : ℂ, μ ≠ 0 → μ * G μ = C / Q * G (Q * μ) + E * C / Q ^ 2 * G (Q ^ 2 * μ) := by
    intro μ hμ
    obtain ⟨α, rfl⟩ : ∃ α : ℂ, cexp (2 * π * I * α) = μ := by
      refine ⟨Periodic.invQParam 1 μ, ?_⟩
      have := Periodic.qParam_right_inv (h := 1) one_ne_zero hμ
      simpa [Periodic.qParam] using this
    have hL0 := hL α (c - α) (hS0 α)
    have e1 : D α (c - α + x) = Dt (α - x) := by
      calc D α (c - α + x) = D (α - x + x) (c - α + x) := hDc (by ring) rfl
        _ = D (α - x) (c - α + x) := hxp (α - x) (c - α + x) (hS _ _ 0 0 (by ring))
        _ = _ := hDc rfl (by ring)
    have e2 : D α (c - α + 2 * x) = Dt (α - 2 * x) := by
      calc D α (c - α + 2 * x) = D (α - x + x) (c - α + 2 * x) := hDc (by ring) rfl
        _ = D (α - x) (c - α + 2 * x) := hxp _ _ (hS _ _ 0 1 (by push_cast; ring))
        _ = D (α - 2 * x + x) (c - α + 2 * x) := hDc (by ring) rfl
        _ = D (α - 2 * x) (c - α + 2 * x) := hxp _ _ (hS _ _ 0 0 (by ring))
        _ = _ := hDc rfl (by ring)
    rw [e1, e2] at hL0
    rw [← hmu1, ← hmu2, hGe, hGe, hGe]
    have hz' := hz α
    set w := cexp (2 * π * I * α)
    set zz := cexp (2 * π * I * (c - α))
    rw [← hz']
    linear_combination w * hL0
  have hA : C / Q ≠ 0 := div_ne_zero hC0 hQ0
  have h0 := n55e_P67_core hQ0 hQ1 hA hG hfe _ (hexp α₀)
  rw [hGe] at h0
  simpa [hDt, hc] using h0

end MockTheta.N55
