module

public import QSeries.Arithmetic.BinQuadForm
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Genus theory of binary quadratic forms: genus characters and the operation `Ψ`

Elementary tools for genus theory of positive definite forms of discriminant `−D`, `D`
squarefree and `D ≡ 3 (mod 4)`, without composition of forms.

* `chi q f`: the genus character at a prime `q ∣ D`, `(a/q)` if `q ∤ a`, else `(c/q)`. It is the
  Legendre symbol of every value of `f` prime to `q` (`chi_val`), takes the values `±1`
  (`chi_pm`), and is an `SL₂(ℤ)`-invariant (`chi_act`).
* `Ψ D ℓ r f`: for an odd prime `ℓ ∤ D` and `ℓ ∣ r² + D` (`Good D ℓ r`), the reduced form
  equivalent to `(f ∘ M)/ℓ`, where `M` is an integer matrix of determinant `ℓ` whose columns lie
  in the left kernel of `Gram f + rJ` mod `ℓ` (`Adm`, `Rel`). Such `M` exist (`exists_adm`), are
  unique up to `SL₂(ℤ)` (`adm_unique`), and the adjugate inverts the operation (`rel_symm`). So
  `Ψ_{ℓ,−r} ∘ Ψ_{ℓ,r} = id` on reduced forms (`Ψ_inv`), and `Ψ` multiplies every genus character
  by `(ℓ/q)` (`chi_Ψ`): it is the multiplication by the class of a prime ideal above `ℓ`.
* `exists_good`: by Dirichlet's theorem, the Chinese remainder theorem and quadratic reciprocity,
  for distinct primes `p, s ∣ D` there is such an `ℓ` with `(ℓ/p) = (ℓ/s) = −1` and `(ℓ/t) = 1`
  for all other primes `t ∣ D`.
-/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace QSeries.Arithmetic.BQF


/-- The form `k f = [ka, kb, kc]`. -/
def sc (k : ℤ) (f : Form) : Form := (k * f.1, k * f.2.1, k * f.2.2)

lemma act_sc (k : ℤ) (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    act (sc k f) M = sc k (act f M) := by
  simp only [act, sc, val, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma val_sc (k : ℤ) (f : Form) (x y : ℤ) : val (sc k f) x y = k * val f x y := by
  simp only [sc, val]; ring

lemma sc_inj {k : ℤ} (hk : k ≠ 0) {f g : Form} (h : sc k f = sc k g) : f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [sc, Prod.mk.injEq] at h ⊢
  exact ⟨mul_left_cancel₀ hk h.1, mul_left_cancel₀ hk h.2.1, mul_left_cancel₀ hk h.2.2⟩

/-- `(x, y)` lies in the left kernel of `Gram f + rJ = [[2a, b + r], [b − r, 2c]]` mod `ℓ`. -/
def Kv (ℓ r : ℤ) (f : Form) (x y : ℤ) : Prop :=
  ℓ ∣ 2 * f.1 * x + (f.2.1 - r) * y ∧ ℓ ∣ (f.2.1 + r) * x + 2 * f.2.2 * y

/-- `M` is admissible for `f`: `det M = ℓ` and both columns satisfy `Kv`. -/
def Adm (ℓ r : ℤ) (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = ℓ ∧ Kv ℓ r f (M 0 0) (M 1 0) ∧ Kv ℓ r f (M 0 1) (M 1 1)

/-- `g = (f ∘ M) / ℓ` for an admissible `M`. -/
def Rel (ℓ r : ℤ) (f g : Form) : Prop := ∃ M, Adm ℓ r f M ∧ act f M = sc ℓ g

/-- For admissible `M` (and `ℓ` odd), `ℓ` divides all coefficients of `f ∘ M`. -/
lemma adm_dvd {ℓ r : ℤ} (h2 : IsCoprime ℓ 2) {f : Form} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : Adm ℓ r f M) : ∃ g, act f M = sc ℓ g := by
  obtain ⟨hdet, ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩, ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩⟩ := hM
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨a, b, c⟩ := f
  simp only at hu1 hu2 hv1 hv2
  have ha : ℓ ∣ (act (a, b, c) M).1 * 2 := ⟨M 0 0 * u1 + M 1 0 * u2, by
    simp only [act, val]; linear_combination M 0 0 * hu1 + M 1 0 * hu2⟩
  have hc : ℓ ∣ (act (a, b, c) M).2.2 * 2 := ⟨M 0 1 * v1 + M 1 1 * v2, by
    simp only [act, val]; linear_combination M 0 1 * hv1 + M 1 1 * hv2⟩
  have hb : ℓ ∣ (act (a, b, c) M).2.1 := ⟨M 0 1 * u1 + M 1 1 * u2 - r, by
    simp only [act, val]; linear_combination M 0 1 * hu1 + M 1 1 * hu2 - r * hdet⟩
  obtain ⟨α, hα⟩ := h2.dvd_of_dvd_mul_right ha
  obtain ⟨γ, hγ⟩ := h2.dvd_of_dvd_mul_right hc
  obtain ⟨β, hβ⟩ := hb
  exact ⟨(α, β, γ), Prod.ext hα (Prod.ext hβ hγ)⟩


lemma lin_solve {ℓ : ℤ} (hℓ : Prime ℓ) {α : ℤ} (h : ¬ ℓ ∣ α) (β : ℤ) : ∃ t, ℓ ∣ α * t + β := by
  obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hℓ.irreducible).2 h
  exact ⟨-β * v, ⟨β * u, by linear_combination -β * huv⟩⟩

lemma not_dvd_two_mul {ℓ : ℤ} (hℓ : Prime ℓ) (h2 : IsCoprime ℓ 2) {a : ℤ} (ha : ¬ ℓ ∣ a) :
    ¬ ℓ ∣ 2 * a := by
  intro h
  rcases hℓ.dvd_or_dvd h with h | h
  · exact hℓ.not_isUnit (h2.isUnit_of_dvd' dvd_rfl h)
  · exact ha h

/-- An admissible matrix exists. -/
lemma exists_adm {D : ℕ} {ℓ r : ℤ} (hℓ : Prime ℓ) (h2 : IsCoprime ℓ 2)
    (hr : ℓ ∣ r ^ 2 + D) {f : Form} (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) :
    ∃ M, Adm ℓ r f M := by
  obtain ⟨a, b, c⟩ := f
  simp only at hf
  by_cases ha : ℓ ∣ a
  · by_cases hbr : ℓ ∣ b + r
    · refine ⟨!![1, 0; 0, ℓ], by simp [Matrix.det_fin_two_of], ?_, ?_⟩ <;>
        simp only [Kv, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one]
      · exact ⟨by simpa using ha.mul_left 2, by simpa using hbr⟩
      · exact ⟨⟨b - r, by ring⟩, ⟨2 * c, by ring⟩⟩
    · obtain ⟨t, ht⟩ := lin_solve hℓ hbr (2 * c)
      have hbr' : ℓ ∣ b - r := by
        have : ℓ ∣ (b + r) * (b - r) := by
          have e : (b + r) * (b - r) = 4 * a * c - (r ^ 2 + D) := by linear_combination hf
          rw [e]
          exact dvd_sub (by simpa [mul_assoc, mul_comm, mul_left_comm] using ha.mul_left (4 * c))
            hr
        exact (hℓ.dvd_or_dvd this).resolve_left hbr
      refine ⟨!![ℓ, t; 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_⟩ <;>
        simp only [Kv, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one]
      · exact ⟨⟨2 * a, by ring⟩, ⟨b + r, by ring⟩⟩
      · refine ⟨?_, by simpa using ht⟩
        simpa using dvd_add ((ha.mul_left 2).mul_right t) hbr'
  · obtain ⟨t, ht⟩ := lin_solve hℓ (not_dvd_two_mul hℓ h2 ha) (b - r)
    have h4 : ℓ ∣ 2 * a * ((b + r) * t + 2 * c) := by
      have e : 2 * a * ((b + r) * t + 2 * c) = (b + r) * (2 * a * t + (b - r)) + (r ^ 2 + D) := by
        linear_combination (-1 : ℤ) * hf
      rw [e]
      exact dvd_add (ht.mul_left _) hr
    have h3 := (hℓ.dvd_or_dvd h4).resolve_left (not_dvd_two_mul hℓ h2 ha)
    refine ⟨!![ℓ, t; 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_⟩ <;>
      simp only [Kv, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one]
    · exact ⟨⟨2 * a, by ring⟩, ⟨b + r, by ring⟩⟩
    · exact ⟨by simpa using ht, by simpa using h3⟩

/-- Two vectors in the kernel are proportional mod `ℓ`. -/
lemma Kv_det {D : ℕ} {ℓ r : ℤ} (hℓ : Prime ℓ) (h2 : IsCoprime ℓ 2) (hD : ¬ ℓ ∣ D)
    {f : Form} (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) {u0 u1 v0 v1 : ℤ}
    (hu : Kv ℓ r f u0 u1) (hv : Kv ℓ r f v0 v1) : ℓ ∣ u0 * v1 - u1 * v0 := by
  obtain ⟨a, b, c⟩ := f
  simp only [Kv] at hf hu hv
  by_contra hd
  have k1 : ℓ ∣ (u0 * v1 - u1 * v0) * (2 * a) := by
    have e : (u0 * v1 - u1 * v0) * (2 * a) =
        v1 * (2 * a * u0 + (b - r) * u1) - u1 * (2 * a * v0 + (b - r) * v1) := by ring
    rw [e]; exact dvd_sub (hu.1.mul_left _) (hv.1.mul_left _)
  have k2 : ℓ ∣ (u0 * v1 - u1 * v0) * (b - r) := by
    have e : (u0 * v1 - u1 * v0) * (b - r) =
        u0 * (2 * a * v0 + (b - r) * v1) - v0 * (2 * a * u0 + (b - r) * u1) := by ring
    rw [e]; exact dvd_sub (hv.1.mul_left _) (hu.1.mul_left _)
  have k3 : ℓ ∣ (u0 * v1 - u1 * v0) * (b + r) := by
    have e : (u0 * v1 - u1 * v0) * (b + r) =
        v1 * ((b + r) * u0 + 2 * c * u1) - u1 * ((b + r) * v0 + 2 * c * v1) := by ring
    rw [e]; exact dvd_sub (hu.2.mul_left _) (hv.2.mul_left _)
  have k4 : ℓ ∣ (u0 * v1 - u1 * v0) * (2 * c) := by
    have e : (u0 * v1 - u1 * v0) * (2 * c) =
        u0 * ((b + r) * v0 + 2 * c * v1) - v0 * ((b + r) * u0 + 2 * c * u1) := by ring
    rw [e]; exact dvd_sub (hv.2.mul_left _) (hu.2.mul_left _)
  replace k1 := (hℓ.dvd_or_dvd k1).resolve_left hd
  replace k2 := (hℓ.dvd_or_dvd k2).resolve_left hd
  replace k3 := (hℓ.dvd_or_dvd k3).resolve_left hd
  replace k4 := (hℓ.dvd_or_dvd k4).resolve_left hd
  have ha : ℓ ∣ a := h2.dvd_of_dvd_mul_left (by simpa [mul_comm] using k1)
  have hc : ℓ ∣ c := h2.dvd_of_dvd_mul_left (by simpa [mul_comm] using k4)
  have hb : ℓ ∣ b := h2.dvd_of_dvd_mul_left (by
    have := dvd_add k2 k3
    rwa [show b - r + (b + r) = 2 * b by ring] at this)
  apply hD
  have e : (D : ℤ) = 4 * a * c - b * b := by linear_combination hf
  rw [e]
  exact dvd_sub ((ha.mul_left 4).mul_right c) (hb.mul_right b)

/-- Two admissible matrices differ by an element of `SL₂(ℤ)`. -/
lemma adm_unique {D : ℕ} {ℓ r : ℤ} (hℓ : Prime ℓ) (h2 : IsCoprime ℓ 2) (hD : ¬ ℓ ∣ D)
    {f : Form} (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : Adm ℓ r f M) (hN : Adm ℓ r f N) : ∃ δ : SL(2, ℤ), N = M * δ := by
  obtain ⟨dM, kM0, kM1⟩ := hM
  obtain ⟨dN, kN0, kN1⟩ := hN
  rw [Matrix.det_fin_two] at dM dN
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  obtain ⟨d00, e00⟩ : ℓ ∣ M 1 1 * N 0 0 - M 0 1 * N 1 0 := by
    have := Kv_det hℓ h2 hD hf kN0 kM1
    convert this using 1; ring
  obtain ⟨d01, e01⟩ : ℓ ∣ M 1 1 * N 0 1 - M 0 1 * N 1 1 := by
    have := Kv_det hℓ h2 hD hf kN1 kM1
    convert this using 1; ring
  obtain ⟨d10, e10⟩ : ℓ ∣ M 0 0 * N 1 0 - M 1 0 * N 0 0 := by
    have := Kv_det hℓ h2 hD hf kM0 kN0
    convert this using 1
  obtain ⟨d11, e11⟩ : ℓ ∣ M 0 0 * N 1 1 - M 1 0 * N 0 1 := by
    have := Kv_det hℓ h2 hD hf kM0 kN1
    convert this using 1
  have hdet : d00 * d11 - d01 * d10 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hℓ0)
    linear_combination -((ℓ * d11) * e00 + (M 1 1 * N 0 0 - M 0 1 * N 1 0) * e11
      - (ℓ * d10) * e01 - (M 1 1 * N 0 1 - M 0 1 * N 1 1) * e10
      - (N 0 0 * N 1 1 - N 0 1 * N 1 0) * dM - ℓ * dN)
  refine ⟨⟨!![d00, d01; d10, d11], by simp [Matrix.det_fin_two_of, hdet]⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one] <;> apply mul_left_cancel₀ hℓ0
  · linear_combination M 0 0 * e00 + M 0 1 * e10 - N 0 0 * dM
  · linear_combination M 0 0 * e01 + M 0 1 * e11 - N 0 1 * dM
  · linear_combination M 1 0 * e00 + M 1 1 * e10 - N 1 0 * dM
  · linear_combination M 1 0 * e01 + M 1 1 * e11 - N 1 1 * dM


/-- The kernel condition is `SL₂(ℤ)`-equivariant. -/
lemma Kv_act {ℓ r : ℤ} {f : Form} (γ : SL(2, ℤ)) {x y : ℤ}
    (h : Kv ℓ r f (γ 0 0 * x + γ 0 1 * y) (γ 1 0 * x + γ 1 1 * y)) : Kv ℓ r (act f γ) x y := by
  have hd := SL_det γ
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2⟩ := h
  simp only [Kv, act, val] at h1 h2 ⊢
  constructor
  · have e : 2 * (a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c * γ 1 0 ^ 2) * x +
        (2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 1 0 * γ 0 1) +
          2 * c * γ 1 0 * γ 1 1 - r) * y =
        γ 0 0 * (2 * a * (γ 0 0 * x + γ 0 1 * y) + (b - r) * (γ 1 0 * x + γ 1 1 * y)) +
        γ 1 0 * ((b + r) * (γ 0 0 * x + γ 0 1 * y) + 2 * c * (γ 1 0 * x + γ 1 1 * y)) := by
      linear_combination (r * y) * hd
    rw [e]; exact dvd_add (h1.mul_left _) (h2.mul_left _)
  · have e : (2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 1 0 * γ 0 1) +
          2 * c * γ 1 0 * γ 1 1 + r) * x +
        2 * (a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c * γ 1 1 ^ 2) * y =
        γ 0 1 * (2 * a * (γ 0 0 * x + γ 0 1 * y) + (b - r) * (γ 1 0 * x + γ 1 1 * y)) +
        γ 1 1 * ((b + r) * (γ 0 0 * x + γ 0 1 * y) + 2 * c * (γ 1 0 * x + γ 1 1 * y)) := by
      linear_combination (-(r * x)) * hd
    rw [e]; exact dvd_add (h1.mul_left _) (h2.mul_left _)

/-- `Rel` is compatible with `SL₂(ℤ)`-equivalence in the first argument. -/
lemma rel_act {ℓ r : ℤ} {f g : Form} (hR : Rel ℓ r f g) (γ : SL(2, ℤ)) :
    Rel ℓ r (act f γ) g := by
  obtain ⟨M, ⟨hdet, k0, k1⟩, he⟩ := hR
  set N : Matrix (Fin 2) (Fin 2) ℤ := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M
  have hN : (γ : Matrix (Fin 2) (Fin 2) ℤ) * N = M := by
    simp only [N, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hij : ∀ i j, γ i 0 * N 0 j + γ i 1 * N 1 j = M i j := by
    intro i j
    rw [← hN]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨N, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul, hdet]
  · apply Kv_act; rw [hij, hij]; exact k0
  · apply Kv_act; rw [hij, hij]; exact k1
  · rw [act_mul, hN, he]

/-- The adjugate matrix `[[t, −q], [−s, p]]` of `[[p, q], [s, t]]`. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- If `g = (f ∘ M)/ℓ`, then `f = (g ∘ adj M)/ℓ`, with `r` replaced by `−r`. -/
lemma rel_symm {ℓ r : ℤ} (hℓ : ℓ ≠ 0) {f g : Form} (hR : Rel ℓ r f g) : Rel ℓ (-r) g f := by
  obtain ⟨M, ⟨hdet, ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩, ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩⟩, he⟩ := hR
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [act, val, sc, Prod.mk.injEq] at he hu1 hu2 hv1 hv2
  obtain ⟨ea, eb, ec⟩ := he
  refine ⟨adj2 M, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [adj2, Matrix.det_fin_two_of]; linear_combination hdet
  · simp only [Kv, adj2, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    constructor
    · refine ⟨u1, mul_left_cancel₀ hℓ ?_⟩
      linear_combination -(2 * M 1 1) * ea + M 1 0 * eb + (2 * a * M 0 0 + b * M 1 0) * hdet +
        ℓ * hu1
    · refine ⟨v1, mul_left_cancel₀ hℓ ?_⟩
      linear_combination -(M 1 1) * eb + (2 * M 1 0) * ec + (2 * a * M 0 1 + b * M 1 1) * hdet +
        ℓ * hv1
  · simp only [Kv, adj2, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    constructor
    · refine ⟨u2, mul_left_cancel₀ hℓ ?_⟩
      linear_combination (2 * M 0 1) * ea - M 0 0 * eb + (b * M 0 0 + 2 * c * M 1 0) * hdet +
        ℓ * hu2
    · refine ⟨v2, mul_left_cancel₀ hℓ ?_⟩
      linear_combination M 0 1 * eb - (2 * M 0 0) * ec + (b * M 0 1 + 2 * c * M 1 1) * hdet +
        ℓ * hv2
  · simp only [act, val, sc, adj2, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Prod.mk.injEq]
    refine ⟨mul_left_cancel₀ hℓ ?_, mul_left_cancel₀ hℓ ?_, mul_left_cancel₀ hℓ ?_⟩
    · linear_combination -(M 1 1 ^ 2) * ea + M 1 1 * M 1 0 * eb - M 1 0 ^ 2 * ec +
        a * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + ℓ) * hdet
    · linear_combination 2 * M 1 1 * M 0 1 * ea - (M 1 1 * M 0 0 + M 1 0 * M 0 1) * eb +
        2 * M 1 0 * M 0 0 * ec + b * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + ℓ) * hdet
    · linear_combination -(M 0 1 ^ 2) * ea + M 0 1 * M 0 0 * eb - M 0 0 ^ 2 * ec +
        c * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + ℓ) * hdet


/-- The hypotheses on `(ℓ, r)` for the operation `Ψ`: `ℓ` is an odd prime not dividing `D`
and `ℓ ∣ r² + D`. -/
structure Good (D : ℕ) (ℓ r : ℤ) : Prop where
  prime : Prime ℓ
  pos : 0 < ℓ
  cop2 : IsCoprime ℓ 2
  ndvd : ¬ ℓ ∣ D
  dvd : ℓ ∣ r ^ 2 + D

lemma Good.neg {D : ℕ} {ℓ r : ℤ} (h : Good D ℓ r) : Good D ℓ (-r) :=
  ⟨h.prime, h.pos, h.cop2, h.ndvd, by rw [neg_sq]; exact h.dvd⟩

lemma PD_of_sc {D : ℕ} {ℓ : ℤ} (hℓ : 0 < ℓ) {g : Form} (h : PD (D * ℓ.natAbs ^ 2) (sc ℓ g)) :
    PD D g := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨h1, h2⟩ := h
  have e : ((ℓ.natAbs ^ 2 : ℕ) : ℤ) = ℓ ^ 2 := by push_cast; exact sq_abs ℓ
  simp only [sc] at h1 h2
  push_cast at h1 e
  rw [e] at h1
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hℓ.ne') ?_, pos_of_mul_pos_right h2 hℓ.le⟩
  linear_combination h1

/-- Some `g = (f ∘ M)/ℓ` exists. -/
lemma rel_exists {D : ℕ} {ℓ r : ℤ} (hG : Good D ℓ r) {f : Form} (hf : PD D f) :
    ∃ g, Rel ℓ r f g := by
  obtain ⟨M, hM⟩ := exists_adm hG.prime hG.cop2 hG.dvd hf.1
  obtain ⟨g, hg⟩ := adm_dvd hG.cop2 hM
  exact ⟨g, M, hM, hg⟩

/-- `(f ∘ M)/ℓ` is positive definite of discriminant `−D`. -/
lemma rel_PD {D : ℕ} (hD : 0 < D) {ℓ r : ℤ} (hG : Good D ℓ r) {f g : Form} (hf : PD D f)
    (hR : Rel ℓ r f g) : PD D g := by
  obtain ⟨M, ⟨hdet, -⟩, he⟩ := hR
  have := PD_act hD hf M (by rw [hdet]; exact hG.pos.ne')
  rw [he, hdet] at this
  exact PD_of_sc hG.pos this

/-- `(f ∘ M)/ℓ` is unique up to `SL₂(ℤ)`-equivalence. -/
lemma rel_unique {D : ℕ} {ℓ r : ℤ} (hG : Good D ℓ r) {f g g' : Form} (hf : PD D f)
    (hR : Rel ℓ r f g) (hR' : Rel ℓ r f g') : ∃ δ : SL(2, ℤ), g' = act g δ := by
  obtain ⟨M, hM, he⟩ := hR
  obtain ⟨N, hN, he'⟩ := hR'
  obtain ⟨δ, hδ⟩ := adm_unique hG.prime hG.cop2 hG.ndvd hf.1 hM hN
  refine ⟨δ, sc_inj hG.pos.ne' ?_⟩
  rw [← he', hδ, ← act_mul, he, act_sc]

open Classical in
/-- The operation `Ψ_{ℓ,r}`: `f ↦` the reduced form equivalent to `(f ∘ M)/ℓ`, `M` admissible. -/
noncomputable def Ψ (D : ℕ) (ℓ r : ℤ) (f : Form) : Form :=
  if h : ∃ g, Rel ℓ r f g then rd D h.choose else f

/-- `Ψ f` is the reduced form of `(f ∘ M)/ℓ` for every admissible `M`. -/
lemma Ψ_eq {D : ℕ} (hD : 0 < D) {ℓ r : ℤ} (hG : Good D ℓ r) {f g : Form} (hf : PD D f)
    (hR : Rel ℓ r f g) : Ψ D ℓ r f = rd D g := by
  have h : ∃ g, Rel ℓ r f g := ⟨g, hR⟩
  rw [Ψ, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨δ, hδ⟩ := rel_unique hG hf h.choose_spec hR
  exact (rd_eq_of_act hD (rel_PD hD hG hf h.choose_spec) δ hδ).symm

/-- `Ψ` maps positive definite forms to reduced forms. -/
lemma Ψ_mem {D : ℕ} (hD : 0 < D) {ℓ r : ℤ} (hG : Good D ℓ r) {f : Form} (hf : PD D f) :
    Ψ D ℓ r f ∈ red D := by
  obtain ⟨g, hR⟩ := rel_exists hG hf
  rw [Ψ_eq hD hG hf hR]
  exact rd_mem hD (rel_PD hD hG hf hR)

/-- **`Ψ_{ℓ,−r}` inverts `Ψ_{ℓ,r}`** on reduced forms. -/
lemma Ψ_inv {D : ℕ} (hD : 0 < D) {ℓ r : ℤ} (hG : Good D ℓ r) {f : Form} (hf : IsRed D f) :
    Ψ D ℓ (-r) (Ψ D ℓ r f) = f := by
  obtain ⟨g, hR⟩ := rel_exists hG (hf.PD hD)
  have hg := rel_PD hD hG (hf.PD hD) hR
  obtain ⟨-, γ, hγ⟩ := rd_spec hD hg
  rw [Ψ_eq hD hG (hf.PD hD) hR, hγ,
    Ψ_eq hD hG.neg (PD_act_SL hD hg γ) (rel_act (rel_symm hG.pos.ne' hR) γ), rd_of_red hD hf]


/-! ## Genus characters -/

/-- The genus character at `q ∣ D`: `χ_q [a, b, c] = (a/q)` if `q ∤ a`, else `(c/q)`. -/
def chi (q : ℕ) [Fact q.Prime] (f : Form) : ℤ :=
  legendreSym q (if (q : ℤ) ∣ f.1 then f.2.2 else f.1)

lemma leg_congr {q : ℕ} [Fact q.Prime] {X Y : ℤ} (h : (q : ℤ) ∣ X - Y) :
    legendreSym q X = legendreSym q Y := by
  rw [legendreSym.mod q X, legendreSym.mod q Y]
  congr 1
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)

lemma leg_ne_zero {q : ℕ} [Fact q.Prime] {X : ℤ} (h : ¬ (q : ℤ) ∣ X) : (X : ZMod q) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma leg_pm {q : ℕ} [Fact q.Prime] {X : ℤ} (h : ¬ (q : ℤ) ∣ X) :
    legendreSym q X = 1 ∨ legendreSym q X = -1 :=
  legendreSym.eq_one_or_neg_one q (leg_ne_zero h)

lemma prime_int (q : ℕ) [hq : Fact q.Prime] : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq.out

/-- If `4sv ≡ w² (mod q)` with `q ∤ sv`, then `(v/q) = (s/q)`. -/
lemma leg_eq_of_four_mul {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {s v w : ℤ} (hs : ¬ (q : ℤ) ∣ s)
    (hv : ¬ (q : ℤ) ∣ v) (h : (q : ℤ) ∣ 4 * s * v - w ^ 2) : legendreSym q v = legendreSym q s := by
  have hp := prime_int q
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro h2
    have := Int.le_of_dvd (by norm_num) h2
    have := (Fact.out : q.Prime).two_le
    omega
  have h4 : ¬ (q : ℤ) ∣ 4 * s * v := by
    intro h4
    rcases hp.dvd_or_dvd h4 with h4 | h4
    · rcases hp.dvd_or_dvd h4 with h4 | h4
      · exact h2 (hp.dvd_of_dvd_pow (n := 2) (by norm_num [h4]))
      · exact hs h4
    · exact hv h4
  have hw : ¬ (q : ℤ) ∣ w := fun hw ↦ h4 (by
    have := dvd_add h (dvd_pow hw two_ne_zero)
    simpa using this)
  have e1 : legendreSym q (4 * s * v) = 1 := by
    rw [leg_congr h, legendreSym.sq_one' q (leg_ne_zero hw)]
  rw [legendreSym.mul, legendreSym.mul, show (4 : ℤ) = 2 ^ 2 by norm_num,
    legendreSym.sq_one' q (leg_ne_zero h2), one_mul] at e1
  rcases leg_pm hs with e | e <;> rw [e] at e1 ⊢ <;> linarith

variable {D q : ℕ} [Fact q.Prime]

lemma not_dvd_sel (hqD : q ∣ D) (hsq : Squarefree D) {f : Form}
    (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) :
    ¬ (q : ℤ) ∣ (if (q : ℤ) ∣ f.1 then f.2.2 else f.1) := by
  have hp := prime_int q
  split_ifs with ha
  · intro hc
    have hb : (q : ℤ) ∣ f.2.1 := by
      apply hp.dvd_of_dvd_pow (n := 2)
      have : f.2.1 ^ 2 = 4 * f.1 * f.2.2 - D := by linear_combination hf
      rw [this]
      exact dvd_sub ((ha.mul_left 4).mul_right _) (Int.natCast_dvd_natCast.2 hqD)
    have hD : ((q * q : ℕ) : ℤ) ∣ D := by
      have : (D : ℤ) = 4 * f.1 * f.2.2 - f.2.1 * f.2.1 := by linear_combination hf
      rw [this]
      push_cast
      exact dvd_sub (by simpa [mul_assoc] using mul_dvd_mul (ha.mul_left 4) hc)
        (mul_dvd_mul hb hb)
    have := hsq q (Int.natCast_dvd_natCast.1 hD)
    exact (Fact.out : q.Prime).one_lt.ne' (Nat.isUnit_iff.1 this)
  · exact ha

/-- **The genus character is the Legendre symbol of every value prime to `q`**. -/
lemma chi_val (hq2 : q ≠ 2) (hqD : q ∣ D) (hsq : Squarefree D) {f : Form}
    (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) {x y : ℤ} (hv : ¬ (q : ℤ) ∣ val f x y) :
    legendreSym q (val f x y) = chi q f := by
  have hsel := not_dvd_sel hqD hsq hf
  have hqD' : (q : ℤ) ∣ D := Int.natCast_dvd_natCast.2 hqD
  rw [chi]
  split_ifs at hsel ⊢ with ha
  · refine leg_eq_of_four_mul hq2 hsel hv (w := 2 * f.2.2 * y + f.2.1 * x) ?_
    have : 4 * f.2.2 * val f x y - (2 * f.2.2 * y + f.2.1 * x) ^ 2 = D * x ^ 2 := by
      simp only [val]; linear_combination -x ^ 2 * hf
    rw [this]; exact hqD'.mul_right _
  · refine leg_eq_of_four_mul hq2 hsel hv (w := 2 * f.1 * x + f.2.1 * y) ?_
    have : 4 * f.1 * val f x y - (2 * f.1 * x + f.2.1 * y) ^ 2 = D * y ^ 2 := by
      simp only [val]; linear_combination -y ^ 2 * hf
    rw [this]; exact hqD'.mul_right _

/-- `χ_q f` is the Legendre symbol of `a` or of `c`, whichever is prime to `q`. -/
lemma chi_spec (hqD : q ∣ D) (hsq : Squarefree D) {f : Form}
    (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) :
    ∃ x y, ¬ (q : ℤ) ∣ val f x y ∧ chi q f = legendreSym q (val f x y) := by
  have hsel := not_dvd_sel hqD hsq hf
  rw [chi]
  split_ifs at hsel ⊢ with ha
  · exact ⟨0, 1, by simpa [val] using hsel, by simp [val]⟩
  · exact ⟨1, 0, by simpa [val] using hsel, by simp [val]⟩

lemma chi_pm (hqD : q ∣ D) (hsq : Squarefree D) {f : Form}
    (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) : chi q f = 1 ∨ chi q f = -1 :=
  leg_pm (not_dvd_sel hqD hsq hf)

/-- The genus character is an invariant of `SL₂(ℤ)`-equivalence. -/
lemma chi_act (hq2 : q ≠ 2) (hqD : q ∣ D) (hsq : Squarefree D) {f : Form}
    (hf : f.2.1 ^ 2 + D = 4 * f.1 * f.2.2) (γ : SL(2, ℤ)) : chi q (act f γ) = chi q f := by
  have hf' : (act f γ).2.1 ^ 2 + D = 4 * (act f γ).1 * (act f γ).2.2 := by
    have := disc_act f γ
    rw [Matrix.SpecialLinearGroup.det_coe] at this
    linear_combination this + hf
  obtain ⟨x, y, hv, e⟩ := chi_spec hqD hsq hf'
  rw [val_act] at hv
  rw [e, val_act]
  exact chi_val hq2 hqD hsq hf hv

/-- `χ_q((f ∘ M)/ℓ) = (ℓ/q) χ_q(f)`. -/
lemma chi_rel (hD : 0 < D) (hq2 : q ≠ 2) (hqD : q ∣ D) (hsq : Squarefree D) {ℓ r : ℤ}
    (hG : Good D ℓ r) {f g : Form} (hf : PD D f) (hR : Rel ℓ r f g) :
    chi q g = legendreSym q ℓ * chi q f := by
  have hg := rel_PD hD hG hf hR
  obtain ⟨M, -, he⟩ := hR
  obtain ⟨x, y, hv, e⟩ := chi_spec hqD hsq hg.1
  have hℓq : ¬ (q : ℤ) ∣ ℓ := by
    intro h
    obtain ⟨u, hu⟩ := h
    rcases hG.prime.irreducible.isUnit_or_isUnit hu with h1 | h1
    · exact (prime_int q).not_isUnit h1
    · rcases Int.isUnit_iff.1 h1 with h1 | h1 <;> subst h1
      · exact hG.ndvd (dvd_trans ⟨1, by rw [hu]; ring⟩ (Int.natCast_dvd_natCast.2 hqD))
      · exact hG.ndvd (dvd_trans ⟨-1, by rw [hu]; ring⟩ (Int.natCast_dvd_natCast.2 hqD))
  have hv' : ¬ (q : ℤ) ∣ val (act f M) x y := by
    rw [he, val_sc]
    intro h
    rcases (prime_int q).dvd_or_dvd h with h | h
    · exact hℓq h
    · exact hv h
  have e2 := chi_val hq2 hqD hsq hf.1 (by rwa [val_act] at hv')
  rw [← val_act, he, val_sc, legendreSym.mul] at e2
  rw [← e2, e, ← mul_assoc, ← sq, legendreSym.sq_one q (leg_ne_zero hℓq), one_mul]

/-- **`Ψ` multiplies the genus character by `(ℓ/q)`**. -/
lemma chi_Ψ (hD : 0 < D) (hq2 : q ≠ 2) (hqD : q ∣ D) (hsq : Squarefree D) {ℓ r : ℤ}
    (hG : Good D ℓ r) {f : Form} (hf : PD D f) :
    chi q (Ψ D ℓ r f) = legendreSym q ℓ * chi q f := by
  obtain ⟨g, hR⟩ := rel_exists hG hf
  have hg := rel_PD hD hG hf hR
  obtain ⟨-, γ, hγ⟩ := rd_spec hD hg
  rw [Ψ_eq hD hG hf hR, hγ, chi_act hq2 hqD hsq hg.1, chi_rel hD hq2 hqD hsq hG hf hR]


/-! ## Existence of suitable primes `ℓ` (Dirichlet + quadratic reciprocity) -/

lemma exists_nonres (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : ∃ ν : ℕ, legendreSym p ν = -1 := by
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨x.val, ?_⟩
  rw [legendreSym.eq_neg_one_iff]
  simpa using hx

lemma leg_of_modEq {s D ℓ u : ℕ} [Fact s.Prime] (hs : s ∣ D) (h : ℓ ≡ u [MOD D]) :
    legendreSym s ℓ = legendreSym s u := by
  apply leg_congr
  have := (Nat.modEq_iff_dvd.1 h)
  rw [← dvd_neg, neg_sub]
  exact (Int.natCast_dvd_natCast.2 hs).trans this

lemma crt3 {m₁ m₂ m₃ : ℕ} (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (a₁ a₂ a₃ : ℕ) : ∃ u, u ≡ a₁ [MOD m₁] ∧ u ≡ a₂ [MOD m₂] ∧ u ≡ a₃ [MOD m₃] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h12 a₁ a₂
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_left.2 ⟨h13, h23⟩) k a₃
  exact ⟨u, (hu1.of_mul_right _).trans hk1, (hu1.of_mul_left _).trans hk2, hu2⟩

/-- **A prime `ℓ ≡ u (mod D)` with `(−D/ℓ) = 1`**, for `u ≡ 1 (mod 4)` with `(u/D) = 1`. -/
lemma exists_ell {D : ℕ} (hD : D % 4 = 3) {u : ℕ} (hu : u % 4 = 1) (hJ : jacobiSym u D = 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ D < ℓ ∧ ℓ % 4 = 1 ∧ ℓ ≡ u [MOD D] ∧ ∃ r : ℤ, (ℓ : ℤ) ∣ r ^ 2 + D := by
  have hD0 : D ≠ 0 := by omega
  have hcopD : u.Coprime D := by
    have : NeZero D := ⟨hD0⟩
    by_contra hc
    have h := (jacobiSym.eq_zero_iff_not_coprime (a := u) (b := D)).2
      (by rwa [Int.gcd_natCast_natCast])
    rw [hJ] at h
    exact one_ne_zero h
  have hcop4 : u.Coprime 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.2 (by omega)
  obtain ⟨ℓ, hℓD, hℓ, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq D (q := 4 * D) (by omega) (hcop4.mul_right hcopD)
  have h4 : ℓ % 4 = 1 := by
    have := hmod.of_mul_right D
    rw [Nat.ModEq] at this
    omega
  have hmodD : ℓ ≡ u [MOD D] := hmod.of_mul_left 4
  refine ⟨ℓ, hℓ, hℓD, h4, hmodD, ?_⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hJℓ : jacobiSym ℓ D = 1 := by
    rw [← hJ]
    apply jacobiSym.mod_left'
    have := congrArg (Nat.cast : ℕ → ℤ) hmodD
    push_cast at this
    exact this
  have hJ2 : jacobiSym (-(D : ℤ)) ℓ = 1 := by
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)),
      ZMod.χ₄_nat_one_mod_four h4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h4 (Nat.odd_iff.2 (by omega)), hJℓ]
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ2
  refine ⟨(x.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 ?_⟩
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hx]
  ring


lemma coprime_four_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p.Coprime 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact ((Nat.coprime_primes hp Nat.prime_two).2 hp2).pow_right 2

/-- **Choice of `ℓ`**: for distinct primes `p, s ∣ D` there are an odd prime `ℓ ∤ D` and `r` with
`ℓ ∣ r² + D`, `(ℓ/p) = (ℓ/s) = −1` and `(ℓ/t) = 1` for the other primes `t ∣ D`. -/
lemma exists_good {D : ℕ} (hD : D % 4 = 3) (hsq : Squarefree D) {p s : ℕ} [hp : Fact p.Prime]
    [hs : Fact s.Prime] (hps : p ≠ s) (hpD : p ∣ D) (hsD : s ∣ D) :
    ∃ ℓ : ℕ, ∃ r : ℤ, Good D ℓ r ∧ legendreSym p ℓ = -1 ∧ legendreSym s ℓ = -1 ∧
      ∀ t [Fact t.Prime], t ∣ D → t ≠ p → t ≠ s → legendreSym t ℓ = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hs2 : s ≠ 2 := by rintro rfl; omega
  have cps : p.Coprime s := (Nat.coprime_primes hp.out hs.out).2 hps
  obtain ⟨n, hn⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd cps hpD hsD
  have hn0 : n ≠ 0 := by rintro rfl; omega
  have hpn : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have := hsq p ⟨s * k, by rw [hn]; ring⟩
    exact hp.out.one_lt.ne' (Nat.isUnit_iff.1 this)
  have hsn : ¬ s ∣ n := by
    rintro ⟨k, rfl⟩
    have := hsq s ⟨p * k, by rw [hn]; ring⟩
    exact hs.out.one_lt.ne' (Nat.isUnit_iff.1 this)
  have cp : p.Coprime (4 * n) :=
    Nat.Coprime.mul_right (coprime_four_of_prime hp.out hp2)
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpn)
  have cs : s.Coprime (4 * n) :=
    Nat.Coprime.mul_right (coprime_four_of_prime hs.out hs2)
      ((Nat.Prime.coprime_iff_not_dvd hs.out).2 hsn)
  obtain ⟨νp, hνp⟩ := exists_nonres p hp2
  obtain ⟨νs, hνs⟩ := exists_nonres s hs2
  obtain ⟨u, hu1, hu2, hu3⟩ := crt3 cps cp cs νp νs 1
  have hu4 : u % 4 = 1 := by
    have := hu3.of_mul_right n
    rw [Nat.ModEq] at this
    omega
  have hup : legendreSym p u = -1 := by rw [← hνp]; exact leg_of_modEq dvd_rfl hu1
  have hus : legendreSym s u = -1 := by rw [← hνs]; exact leg_of_modEq dvd_rfl hu2
  have hun : jacobiSym u n = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1), jacobiSym.one_left]
    have := congrArg (Nat.cast : ℕ → ℤ) (hu3.of_mul_left 4)
    push_cast at this
    exact this
  have hJ : jacobiSym u D = 1 := by
    rw [hn, jacobiSym.mul_right' _ (Nat.mul_ne_zero hp.out.ne_zero hs.out.ne_zero) hn0,
      jacobiSym.mul_right' _ hp.out.ne_zero hs.out.ne_zero, ← jacobiSym.legendreSym.to_jacobiSym,
      ← jacobiSym.legendreSym.to_jacobiSym, hup, hus, hun]
    norm_num
  obtain ⟨ℓ, hℓ, hℓD, hℓ4, hmod, r, hr⟩ := exists_ell hD hu4 hJ
  refine ⟨ℓ, r, ⟨Nat.prime_iff_prime_int.1 hℓ, by exact_mod_cast hℓ.pos, ?_, ?_, hr⟩, ?_, ?_, ?_⟩
  · have : ℓ.Coprime 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
    exact_mod_cast this.isCoprime
  · intro h
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h)
    omega
  · rw [leg_of_modEq hpD hmod, hup]
  · rw [leg_of_modEq hsD hmod, hus]
  · intro t _ htD htp hts
    rw [leg_of_modEq htD hmod]
    have htn : t ∣ n := by
      rw [hn] at htD
      rcases (Nat.Prime.dvd_mul Fact.out).1 htD with h | h
      · rcases (Nat.Prime.dvd_mul Fact.out).1 h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq Fact.out hp.out).1 h) htp
        · exact absurd ((Nat.prime_dvd_prime_iff_eq Fact.out hs.out).1 h) hts
      · exact h
    rw [leg_of_modEq htn (hu3.of_mul_left 4), Nat.cast_one, legendreSym.at_one]

end QSeries.Arithmetic.BQF
