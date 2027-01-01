module

public import MockTheta.N77AI3Phi
public import MockTheta.N77AI3Hecke
public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# The holomorphic part of the order-7 theta vector

Notation of `MockTheta.N77AI3Phi`. With `κ(x, y) = sgn(x − 7y) + sgn(x + 7y)` and
`ψ(r, s) = (7(r + s) + a, r − s)` (`n77_ai3_psiH`):
`X⁰_a(ψ(r, s)) = (−1)^{r+s}`, `κ(ψ(r, s)) = 2sg(r, s)` and
`Q(r(ψ(r, s))) = (3r² + 8rs + 3s² + a(r + s))/2 + a²/28`, so that by the Hecke identities of
`MockTheta.N77AI3Hecke` the holomorphic part of `Φ_i` is

  `Σ_x X_i(x)·[holomorphic term](r(x)) = −4η(τ)V^{(7)}_i(τ)` (`n77_ai3_hol_eq`).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-- `κ(x, y) = sgn(x − 7y) − sgn(−x − 7y)`. -/
def n77_ai3_kap (x : ℤ × ℤ) : ℝ :=
  Real.sign ((x.1 : ℝ) - 7 * x.2) - Real.sign (-(x.1 : ℝ) - 7 * x.2)

/-- `q^{(x² − 7y²)/28}`. -/
def n77_ai3_E (τ : ℂ) (x : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * τ * ((((x.1 : ℝ) ^ 2 - 7 * (x.2 : ℝ) ^ 2) / 28 : ℝ) : ℂ))

/-- `X⁰_a(x)κ(x)q^{Q(x)}`. -/
def n77_ai3_H (a : ℤ) (τ : ℂ) (x : ℤ × ℤ) : ℂ :=
  (n77_ai3_X0 a x.1 x.2 : ℂ) * (n77_ai3_kap x : ℂ) * n77_ai3_E τ x

/-- `ψ(r, s) = (7(r + s) + a, r − s)`. -/
def n77_ai3_psiH (a : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (7 * (x.1 + x.2) + a, x.1 - x.2)

lemma n77_ai3_psiH_inj (a : ℤ) : Function.Injective (n77_ai3_psiH a) := fun p q h ↦ by
  simp only [n77_ai3_psiH, Prod.mk.injEq] at h
  ext <;> omega

lemma n77_ai3_hol_split (i : Fin ((7 - 1) / 2)) (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai3_X i x * n77_ai3_hol τ (n77_ai3_r x) =
      n77_ai3_H (n77_ai3_aOf i) τ x + n77_ai3_H (n77_ai3_aOf i) τ (-x.1, x.2) := by
  simp only [n77_ai3_H, n77_ai3_X, n77_ai3_XZ, n77_ai3_hol, n77_ai3_Bc1, n77_ai3_Bc2,
    n77_ai3_Qr, n77_ai3_B0, n77_ai3_kap, n77_ai3_E]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

lemma n77_ai3_X0_psi (a : ℤ) (hodd : a % 2 = 1) (x : ℤ × ℤ) :
    ((n77_ai3_X0 a (n77_ai3_psiH a x).1 (n77_ai3_psiH a x).2 : ℤ) : ℂ) = (-1) ^ (x.1 + x.2) := by
  have h1 : (7 * (x.1 + x.2) + a) % 7 = a % 7 := by omega
  have h2 : (7 * (x.1 + x.2) + a + (x.1 - x.2)) % 2 = 1 := by omega
  rcases Int.even_or_odd (x.1 + x.2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h3 : (7 * (x.1 + x.2) + a) % 14 = a % 14 := by omega
    simp only [n77_ai3_X0, n77_ai3_psiH, h1, h2, h3, and_self, ↓reduceIte]
    rw [Even.neg_one_zpow ⟨k, hk⟩]; norm_num
  · have h3 : ¬ (7 * (x.1 + x.2) + a) % 14 = a % 14 := by omega
    simp only [n77_ai3_X0, n77_ai3_psiH, h1, h2, h3, and_self, ↓reduceIte]
    rw [Odd.neg_one_zpow ⟨k, hk⟩]; norm_num

lemma n77_ai3_sign_lin (a n : ℤ) (ha0 : 0 < a) (ha : a < 14) :
    Real.sign ((14 * n + a : ℤ) : ℝ) = if 0 ≤ n then 1 else -1 := by
  split_ifs with h
  · exact Real.sign_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < 14 * n + a))
  · exact Real.sign_of_neg (by exact_mod_cast (by omega : 14 * n + a < (0 : ℤ)))

lemma n77_ai3_kap_psi (a : ℤ) (ha0 : 0 < a) (ha : a < 14) (x : ℤ × ℤ) :
    ((n77_ai3_kap (n77_ai3_psiH a x) : ℝ) : ℂ) = 2 * (n77_ai3_sg x : ℂ) := by
  have e1 : ((7 * (x.1 + x.2) + a : ℤ) : ℝ) - 7 * ((x.1 - x.2 : ℤ) : ℝ) =
      ((14 * x.2 + a : ℤ) : ℝ) := by push_cast; ring
  have e2 : -((7 * (x.1 + x.2) + a : ℤ) : ℝ) - 7 * ((x.1 - x.2 : ℤ) : ℝ) =
      -((14 * x.1 + a : ℤ) : ℝ) := by push_cast; ring
  simp only [n77_ai3_kap, n77_ai3_psiH, e1, e2, Real.sign_neg, n77_ai3_sign_lin a _ ha0 ha,
    n77_ai3_sg]
  split_ifs <;> first | omega | (push_cast; ring)

lemma n77_ai3_ex_two (a c : ℤ) (hodd : a % 2 = 1) (x : ℤ × ℤ) :
    2 * (n77_ai3_ex a c x - c) = 3 * x.1 ^ 2 + 8 * x.1 * x.2 + 3 * x.2 ^ 2 + a * (x.1 + x.2) := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self x.1
  obtain ⟨l, hl⟩ := Int.even_mul_succ_self x.2
  obtain ⟨b, hb⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  have e : 3 * x.1 ^ 2 + 8 * x.1 * x.2 + 3 * x.2 ^ 2 + a * (x.1 + x.2) =
      2 * (x.1 ^ 2 + 4 * x.1 * x.2 + x.2 ^ 2 + k + l + b * (x.1 + x.2)) := by
    rw [hb]; linear_combination hk + hl
  simp only [n77_ai3_ex, add_sub_cancel_right]
  rw [e, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma n77_ai3_E_psi (a c : ℤ) (hodd : a % 2 = 1) (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai3_E τ (n77_ai3_psiH a x) =
      cexp (2 * π * I * τ * (((a : ℝ) ^ 2 / 28 - c : ℝ) : ℂ)) * qOf τ ^ n77_ai3_ex a c x := by
  have h2 := n77_ai3_ex_two a c hodd x
  have hc : (n77_ai3_ex a c x : ℂ) =
      ((3 * x.1 ^ 2 + 8 * x.1 * x.2 + 3 * x.2 ^ 2 + a * (x.1 + x.2) : ℤ) : ℂ) / 2 + c := by
    rw [← h2]; push_cast; ring
  rw [qOf, ← Complex.exp_int_mul, ← Complex.exp_add, n77_ai3_E, hc]
  congr 1
  simp only [n77_ai3_psiH]
  push_cast
  ring

/-- The holomorphic part for general `a`, given the Hecke identity `Σ hk_{a,c} = S`. -/
lemma n77_ai3_hol_gen (a c : ℤ) (ha0 : 0 < a) (ha : a < 14) (hodd : a % 2 = 1) (τ : ℂ) {S : ℂ}
    (hS : HasSum (n77_ai3_hk a c (qOf τ)) S) :
    HasSum (fun x ↦ n77_ai3_H a τ x + n77_ai3_H a τ (-x.1, x.2))
      (4 * cexp (2 * π * I * τ * (((a : ℝ) ^ 2 / 28 - c : ℝ) : ℂ)) * S) := by
  set C := cexp (2 * π * I * τ * (((a : ℝ) ^ 2 / 28 - c : ℝ) : ℂ))
  have h1 : HasSum (n77_ai3_H a τ ∘ n77_ai3_psiH a) (2 * C * S) := by
    refine (hS.mul_left (2 * C)).congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, n77_ai3_H, n77_ai3_X0_psi a hodd,
      n77_ai3_kap_psi a ha0 ha, n77_ai3_E_psi a c hodd, n77_ai3_hk]
    ring
  have h2 : HasSum (n77_ai3_H a τ) (2 * C * S) := by
    refine ((n77_ai3_psiH_inj a).hasSum_iff fun x hx ↦ ?_).1 h1
    by_contra hne
    have h0 : n77_ai3_X0 a x.1 x.2 ≠ 0 := fun h ↦ hne (by simp [n77_ai3_H, h])
    simp only [n77_ai3_X0] at h0
    split_ifs at h0 with h
    · refine hx ⟨(((x.1 - a) / 7 + x.2) / 2, ((x.1 - a) / 7 - x.2) / 2), ?_⟩
      simp only [n77_ai3_psiH]
      ext <;> simp only <;> omega
    · refine hx ⟨(((x.1 - a) / 7 + x.2) / 2, ((x.1 - a) / 7 - x.2) / 2), ?_⟩
      simp only [n77_ai3_psiH]
      ext <;> simp only <;> omega
    · exact h0 rfl
  have h3 : HasSum (fun x : ℤ × ℤ ↦ n77_ai3_H a τ (-x.1, x.2)) (2 * C * S) :=
    ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).hasSum_iff.2 h2
  convert h2.add h3 using 1
  ring

lemma n77_ai3_hol_eq0 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' x, (n77_ai3_H 1 τ x + n77_ai3_H 1 τ (-x.1, x.2)) =
      -4 * ModularForm.eta τ * n77_ai1_V7 τ 0 := by
  rw [(n77_ai3_hol_gen 1 0 (by norm_num) (by norm_num) (by norm_num) τ
    (n77_ai3_hecke_F0 (qOf_ne_zero τ) (norm_qOf_lt_one hτ))).tsum_eq, eta_eq_qPochhammerInf hτ]
  simp only [n77_ai1_V7, Matrix.cons_val_zero, qOf]
  rw [show cexp (2 * π * I * τ * ((((1 : ℤ) : ℝ) ^ 2 / 28 - ((0 : ℤ) : ℝ) : ℝ) : ℂ)) =
    cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (-1 / 168)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

lemma n77_ai3_hol_eq1 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' x, (n77_ai3_H 5 τ x + n77_ai3_H 5 τ (-x.1, x.2)) =
      -4 * ModularForm.eta τ * n77_ai1_V7 τ 1 := by
  rw [(n77_ai3_hol_gen 5 1 (by norm_num) (by norm_num) (by norm_num) τ
    (n77_ai3_hecke_F1 (qOf_ne_zero τ) (norm_qOf_lt_one hτ))).tsum_eq, eta_eq_qPochhammerInf hτ]
  simp only [n77_ai1_V7, Matrix.cons_val_one, Matrix.cons_val_zero, qOf]
  rw [show cexp (2 * π * I * τ * ((((5 : ℤ) : ℝ) ^ 2 / 28 - ((1 : ℤ) : ℝ) : ℝ) : ℂ)) =
    cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (-25 / 168)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

lemma n77_ai3_hol_eq2 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' x, (n77_ai3_H 3 τ x + n77_ai3_H 3 τ (-x.1, x.2)) =
      -4 * ModularForm.eta τ * n77_ai1_V7 τ 2 := by
  rw [(n77_ai3_hol_gen 3 0 (by norm_num) (by norm_num) (by norm_num) τ
    (n77_ai3_hecke_F2 (qOf_ne_zero τ) (norm_qOf_lt_one hτ))).tsum_eq, eta_eq_qPochhammerInf hτ]
  simp only [n77_ai1_V7, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead,
    Matrix.cons_val_zero, qOf]
  rw [show cexp (2 * π * I * τ * ((((3 : ℤ) : ℝ) ^ 2 / 28 - ((0 : ℤ) : ℝ) : ℝ) : ℂ)) =
    cexp (2 * π * I * τ / 24) * cexp (2 * π * I * τ * (-121 / 168)) * cexp (2 * π * I * τ) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- **The holomorphic part**: `Σ_x X_i(x)·[holomorphic term](r(x)) = −4η(τ)V^{(7)}_i(τ)`. -/
theorem n77_ai3_hol_eq {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((7 - 1) / 2)) :
    ∑' x, n77_ai3_X i x * n77_ai3_hol τ (n77_ai3_r x) =
      -4 * ModularForm.eta τ * n77_ai1_V7 τ i := by
  rw [tsum_congr (n77_ai3_hol_split i τ)]
  fin_cases i
  · exact n77_ai3_hol_eq0 hτ
  · exact n77_ai3_hol_eq1 hτ
  · exact n77_ai3_hol_eq2 hτ

end MockTheta.N77
