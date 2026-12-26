module

public import MockTheta.N77D9M77c
public import MockTheta.N77CBall
import Mathlib.Tactic

/-!
# v188 Observation M77 (c): the decimal value `Im λ_σ = 4.9318945723`

For the saddles of volume `0` of d3711 (`N77D9M77c`), `λ_σ = i·4.93189457225…`: a ball of `x₁`
from the bounds of the real root `s` of `s³ + s² + 2s + 1`, a ball of `Log x₁` (`logB`), the
dilogarithm `Li₂(−x₁)` by the inversion formula (`li2InvB`, `|1/x₁| = 0.8688…`), and
`Li₂(−x̄₁) = conj Li₂(−x₁)`; the kernel checks `|λ_σ − 4.931894572251464i| ≤ 10⁻¹²`
(`n77_b9_lam_bounds`). The combining theorem `n77_b9_obsM77c` adds this to
`n77_d9_obsM77c`.
-/

@[expose] public section

open Complex ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The ball of `x₁`. -/
def n77_b9_xB : CBall := ⟨-5255849005464632718, 20570712511375710002, 40000⟩

/-- The ball of `Log x₁`. -/
def n77_b9_LB : Option CBall :=
  logB n77_b9_xB (2593608290585872521, 33590528201530380310)

/-- The bracket `3ℓ₁²/2 − ℓ₁ℓ₂ + 3ℓ₂²/2 + D + D̄ + π²/6 + 4πiℓ₁` on balls (`ℓ₁ = L − 2πi`,
`ℓ₂ = L̄`, `D = Li₂(−x₁)`). -/
def n77_b9_brB (L D : CBall) : CBall :=
  let l1 := add L (neg (mulI (add piB piB)))
  let l2 := conjB L
  add (add (add (add (add (add (divInt (mul (ofRat 3 1) (mul l1 l1)) 2) (neg (mul l1 l2)))
    (divInt (mul (ofRat 3 1) (mul l2 l2)) 2)) D) (conjB D)) pi26B)
    (mul (mulI (mul (ofRat 4 1) piB)) l1)

/-- The ball of `λ_σ`. -/
def n77_b9_lamB : Option CBall :=
  n77_b9_LB.bind fun L ↦ (li2InvB (neg n77_b9_xB) L (88 * S / 100) 260).bind fun D ↦
    (invB (add piB piB)).map fun P ↦ mul (mulI P) (n77_b9_brB L D)

/-- The kernel check: `|λ_σ − 4.931894572251464i| ≤ 10⁻¹²` on the ball. -/
def n77_b9_chk : Bool :=
  match n77_b9_lamB with
  | some y => absLe (add y (neg ⟨0, 90977396972840000492, 0⟩)) 18446744
  | none => false

lemma n77_b9_chk_true : n77_b9_chk = true := by decide +kernel

lemma n77_b9_mem_x {s : ℝ} (hs : n77_d9_cub s = 0) : Mem (n77_d9_x s) n77_b9_xB := by
  obtain ⟨h1, h2⟩ := n77_d9_s_bounds hs
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  refine n77_c_mem_of_coord (e1 := 20000) (e2 := 20000) ?_ ?_ (by norm_num [n77_b9_xB])
  · simp only [n77_d9_x, n77_b9_xB, hS]
    rw [abs_le]; constructor <;> push_cast <;> linarith
  · simp only [n77_d9_x, n77_b9_xB, hS]
    have hr := n77_d9_r_sq s
    have hr0 := n77_d9_r_pos s
    have hlo : (20570712511375710002 - 20000) / 18446744073709551616 ≤ n77_d9_r s := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (20570712511375710002 - 20000) / 18446744073709551616
        by norm_num), n77_d9_r]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hhi : n77_d9_r s ≤ (20570712511375710002 + 20000) / 18446744073709551616 := by
      rw [n77_d9_r, Real.sqrt_le_left (by norm_num)]
      nlinarith
    rw [abs_le]; constructor <;> push_cast <;> linarith

/-- `Im λ_σ = 4.9318945722…`: `|λ_σ − 4.931894572251464i| ≤ 10⁻¹²`. -/
theorem n77_b9_lam_bounds {s : ℝ} (hs : n77_d9_cub s = 0) :
    let x := n77_d9_x s
    let lam := n77_d9_lam x (conj x) (Complex.log x - 2 * π * I) (Complex.log (conj x)) (-2) 0
    4.93189457225 < lam.im ∧ lam.im < 4.93189457226 := by
  intro x lam
  have hx := n77_b9_mem_x hs
  have hxim : 0 < x.im := n77_d9_r_pos s
  have hchk := n77_b9_chk_true
  unfold n77_b9_chk at hchk
  cases hB : n77_b9_lamB with
  | none => rw [hB] at hchk; exact absurd hchk (by decide)
  | some y =>
    rw [hB] at hchk
    unfold n77_b9_lamB at hB
    obtain ⟨L, hL, hB⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨D, hD, hB⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hB
    have hLm := (mem_logB hx hL).1
    have hslit : -(-x) ∈ slitPlane := by
      rw [neg_neg]; exact Or.inr hxim.ne'
    have hDm : Mem (Li2c (-x)) D := by
      refine n76_gd_mem_Li2c_inv (mem_neg hx) ?_ hslit hD
      rw [neg_neg]; exact hLm
    have hPm := (mem_invB (mem_add mem_pi mem_pi) hP).1
    have hli : Li2c (-conj x) = conj (Li2c (-x)) := by
      rw [← n53_l_Li2c_conj (by simp [hxim.ne']), map_neg]
    have hlc : Complex.log (conj x) = conj (Complex.log x) :=
      Complex.log_conj _ (n77_d9_arg_ne_pi hs)
    have h3 : Mem ((3 : ℤ) / (1 : ℤ) : ℂ) (ofRat 3 1) := mem_ofRat 3 (by norm_num)
    have h4 : Mem ((4 : ℤ) / (1 : ℤ) : ℂ) (ofRat 4 1) := mem_ofRat 4 (by norm_num)
    have hl1 : Mem (Complex.log x + -(I * (π + π))) (add L (neg (mulI (add piB piB)))) :=
      mem_add hLm (mem_neg (mem_mulI (mem_add mem_pi mem_pi)))
    have hl2 := mem_conj hLm
    have hbr := mem_add (mem_add (mem_add (mem_add (mem_add (mem_add
      (mem_divInt (mem_mul h3 (mem_mul hl1 hl1)) (d := 2) (by norm_num))
      (mem_neg (mem_mul hl1 hl2)))
      (mem_divInt (mem_mul h3 (mem_mul hl2 hl2)) (d := 2) (by norm_num))) hDm)
      (mem_conj hDm)) mem_pi26) (mem_mul (mem_mulI (mem_mul h4 mem_pi)) hl1)
    have hlam := mem_mul (mem_mulI hPm) hbr
    have e : lam = I * ((π : ℂ) + π)⁻¹ * (((3 : ℤ) / (1 : ℤ) : ℂ) *
        ((Complex.log x + -(I * (π + π))) * (Complex.log x + -(I * (π + π)))) / ((2 : ℤ) : ℂ) +
        -((Complex.log x + -(I * (π + π))) * conj (Complex.log x)) +
        ((3 : ℤ) / (1 : ℤ) : ℂ) * (conj (Complex.log x) * conj (Complex.log x)) / ((2 : ℤ) : ℂ) +
        Li2c (-x) + conj (Li2c (-x)) + (π : ℂ) ^ 2 / 6 +
        I * (((4 : ℤ) / (1 : ℤ) : ℂ) * π) * (Complex.log x + -(I * (π + π)))) := by
      simp only [lam, n77_d9_lam, hli, hlc]
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring_nf
    rw [← e] at hlam
    have hn := absLe_spec (mem_add hlam (mem_neg (x := ⟨0, 90977396972840000492, 0⟩)
      (z := ⟨0, (90977396972840000492 : ℝ) / S⟩) (by simp [Mem, c]))) hchk
    have him := (Complex.abs_im_le_norm _).trans hn
    have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
    simp only [add_im, neg_im, hS] at him
    rw [abs_le] at him
    push_cast at him
    constructor <;> linarith [him.1, him.2]

/-- **v188 Observation M77 (c)** with the decimal value of `Im λ_σ`: everything of
`n77_d9_obsM77c`, and `4.93189457225 < Im λ_σ < 4.93189457226` (`n77_b9_lam_bounds`), so
`λ_σ = 4.9318945723i` to the printed digits (with `Re λ_σ = 0`).

Scope: as `n77_d9_obsM77c` (d3711, the formulas of Observation M63 of v184, principal `Li₂` and
square roots). Not formalised: the fit of `T₃` over `90 ≤ N ≤ 230` (numerical; the presence of
the term `4G_σNe^{λ_σN}` in `T₃` at odd `N` and its absence at even `N` are read from the fit).
[formalises: v188 Observation M77 (c except the fit)] -/
theorem n77_b9_obsM77c :
    (∃ s : ℝ, n77_d9_cub s = 0) ∧ (∀ s t : ℝ, n77_d9_cub s = 0 → n77_d9_cub t = 0 → s = t) ∧
    ∀ s : ℝ, n77_d9_cub s = 0 →
    let x := n77_d9_x s
    let ℓ₁ := Complex.log x - 2 * π * I
    let ℓ₂ := Complex.log (conj x)
    let lam := n77_d9_lam x (conj x) ℓ₁ ℓ₂ (-2) 0
    let G := n77_d9_G x (conj x) ℓ₁ ℓ₂ (I * n77_d9_A s) (I * n77_d9_B s)
    ((-0.569840290998054 < s ∧ s < -0.569840290998053) ∧
      (-0.28493 < x.re ∧ x.re < -0.28491 ∧ 1.11513 < x.im ∧ x.im < 1.11515)) ∧
    (x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1 = 0 ∧
      conj x ^ 6 + conj x ^ 5 + 2 * conj x ^ 4 + 2 * conj x ^ 3 + 2 * conj x ^ 2 +
        2 * conj x + 1 = 0 ∧
      x ^ 3 = conj x * (1 + x) ∧ conj x ^ 3 = x * (1 + conj x)) ∧
    (3 * ℓ₁ + (-1) * ℓ₂ - Complex.log (1 + x) = 2 * π * I * (-2) ∧
      (-1) * ℓ₁ + 3 * ℓ₂ - Complex.log (1 + conj x) = 2 * π * I * 0 ∧
      -(2 * π) < ℓ₁.im ∧ ℓ₁.im < -π ∧ -π < ℓ₂.im ∧ ℓ₂.im < 0) ∧
    (lam.re = 0 ∧ n77_d9_lam (conj x) x ℓ₂ ℓ₁ 0 (-2) = lam ∧
      n77_d9_G (conj x) x ℓ₂ ℓ₁ (I * n77_d9_A s) (I * n77_d9_B s) = G) ∧
    (0 < n77_d9_A s ∧ 0 < n77_d9_B s ∧
      (∀ μ : ℂ, (3 - x / (1 + x) - μ) * (3 - conj x / (1 + conj x) - μ) - (-1) * (-1) =
        ((n77_d9_A s : ℂ) - μ) * ((n77_d9_B s : ℂ) - μ)) ∧
      5.199765 < n77_d9_A s * n77_d9_B s ∧ n77_d9_A s * n77_d9_B s < 5.199766) ∧
    (G = 2 * I / ((√(6 * s ^ 2 - 2 * s + 9) : ℝ) : ℂ) ∧
      0.57524516851 < G.im ∧ G.im < 0.57524516852 ∧ G.re = 0 ∧
      2.30098 < (4 * G).im ∧ (4 * G).im < 2.30099) ∧
    (n77_d9_Om 1 0 (-2) 0 (-1) = 2 ∧ n77_d9_Om 0 1 0 (-2) (-1) = 2 ∧
      n77_d9_Omb 1 0 (-2) 0 1 = 0 ∧ n77_d9_Omb 0 1 0 (-2) 1 = 0 ∧
      (∀ N : ℕ, (N : ℂ) * cexp (lam * N) * G * n77_d9_Om 1 0 (-2) 0 (-1) +
        (N : ℂ) * cexp (n77_d9_lam (conj x) x ℓ₂ ℓ₁ 0 (-2) * N) *
          n77_d9_G (conj x) x ℓ₂ ℓ₁ (I * n77_d9_A s) (I * n77_d9_B s) *
          n77_d9_Om 0 1 0 (-2) (-1) = 4 * G * N * cexp (lam * N)) ∧
      (∀ (N : ℕ) (lb Gb lb' Gb' : ℂ), 4 * N * cexp (lb * N) * Gb * n77_d9_Omb 1 0 (-2) 0 1 +
        4 * N * cexp (lb' * N) * Gb' * n77_d9_Omb 0 1 0 (-2) 1 = 0) ∧
      ∀ N : ℕ, 2 * G * N * cexp (lam * N) - 2 * G * N * cexp ((lam + π * I) * N) =
        (1 - (-1) ^ N) * (2 * G * N * cexp (lam * N))) ∧
    (4.93189457225 < lam.im ∧ lam.im < 4.93189457226) := by
  obtain ⟨h1, h2, h3⟩ := n77_d9_obsM77c
  refine ⟨h1, h2, fun s hs ↦ ?_⟩
  obtain ⟨a, b, c, d, e, f, g⟩ := h3 s hs
  exact ⟨a, b, c, d, e, f, g, n77_b9_lam_bounds hs⟩

end MockTheta.N77
