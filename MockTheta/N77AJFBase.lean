module

public import MockTheta.N77AJCHecke
public import QSeries.AppellLerch.HeckeThm03EvenY
import Mathlib.Tactic

/-!
# Theorem 0.3 of Hickerson–Mortenson at the sixteen points of `χ₀`, `χ₁`

Over `ℂ`, `0 < ‖q‖ < 1`, with `M(e) = m(−qᵉ, q⁶⁰, −1)` (`n77_ajf_M`) and
`J(s) = j(−qˢ; q¹²)` (`n77_ajf_Jt`):

* `n77_ajf_F`: for `A, B ∈ ℕ` with `−q^A` no pole of type I or II
  (`30 ∤ 3A − 2B + 24`, `30 ∤ 2A − 3B − 24`),
  `f_{2,3,2}(−q^A, −q^B, q⁶) = J(A)M(36 + 2B − 3A) + q^B J(A + 18)M(6 + 2B − 3A)
    + J(B)M(36 + 2A − 3B) + q^A J(B + 18)M(6 + 2A − 3B) + θ(A, B)/j(−1; q⁶⁰)` with
  `θ(A, B) = q^{12+2B}J₃₀³ j(−q^{2A−2B}; q¹²) j(q^{48+A+B}; q³⁰)
    /(j(q^{24+3B−2A}; q³⁰) j(q^{24+3A−2B}; q³⁰))` (`n77_ajf_th`);
* the reductions `n77_ajf_M_refl` (`M(e) = 1 − M(60 − e)`), `n77_ajf_M_neg`
  (`M(−e) = −qᵉM(e)`), `n77_ajf_Jt_shift`, `n77_ajf_Jt_refl`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `M(e) = m(−qᵉ, q⁶⁰, −1)`. -/
def n77_ajf_M (q : ℂ) (e : ℤ) : ℂ := appellLerch (-q ^ e) (q ^ 60) (-1)

/-- `J(s) = j(−qˢ; q¹²)`. -/
def n77_ajf_Jt (q : ℂ) (s : ℤ) : ℂ := jTheta (q ^ 12) (-q ^ s)

/-- `θ(A, B) = q^{12+2B}J₃₀³ j(−q^{2A−2B}; q¹²) j(q^{48+A+B}; q³⁰)/(j(q^{24+3B−2A}; q³⁰)
j(q^{24+3A−2B}; q³⁰))`. -/
def n77_ajf_th (q : ℂ) (A B : ℤ) : ℂ :=
  q ^ (12 + 2 * B) * qPochhammerInf (q ^ 30) (q ^ 30) ^ 3 * jTheta (q ^ 12) (-q ^ (2 * A - 2 * B)) *
    jTheta (q ^ 30) (q ^ (48 + A + B)) /
    (jTheta (q ^ 30) (q ^ (24 + 3 * B - 2 * A)) * jTheta (q ^ 30) (q ^ (24 + 3 * A - 2 * B)))

lemma n77_ajf_norm_pow (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn

lemma n77_ajf_exp_inj (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m n : ℤ} (h : ‖q‖ ^ m = ‖q‖ ^ n) :
    m = n :=
  zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne h

/-- `±qᵉ ∉ (q^N)^ℤ` for `N ∤ e`. -/
lemma n77_ajf_zpow_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} {e : ℤ} (he : ¬ (N : ℤ) ∣ e)
    (c : ℂ) (hc : ‖c‖ = 1) (k : ℤ) : c * q ^ e ≠ (q ^ N) ^ k := by
  intro h
  have h2 := congrArg norm h
  rw [norm_mul, hc, one_mul, norm_zpow, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_mul] at h2
  exact he ⟨k, n77_ajf_exp_inj hq0 hq h2⟩

lemma n77_ajf_neg_zpow_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} {e : ℤ} (he : ¬ (N : ℤ) ∣ e)
    (k : ℤ) : -q ^ e ≠ (q ^ N) ^ k := by
  have := n77_ajf_zpow_ne hq0 hq he (-1) (by simp) k
  rwa [neg_one_mul] at this

lemma n77_ajf_pos_zpow_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} {e : ℤ} (he : ¬ (N : ℤ) ∣ e)
    (k : ℤ) : q ^ e ≠ (q ^ N) ^ k := by
  have := n77_ajf_zpow_ne hq0 hq he 1 (by simp) k
  rwa [one_mul] at this

/-! ### Reductions of `M` and `J` -/

/-- `M(e + 60) = 1 + qᵉM(e)` for `60 ∤ e`. -/
lemma n77_ajf_M_up (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {e : ℤ} (he : ¬ (60 : ℤ) ∣ e) :
    n77_ajf_M q (e + 60) = 1 + q ^ e * n77_ajf_M q e := by
  have hQ0 : q ^ 60 ≠ 0 := pow_ne_zero _ hq0
  have hQ := n77_ajf_norm_pow hq 60 (by norm_num)
  have h := appellLerch_q_mul hQ0 hQ (x := -q ^ e) (z := -1) (neg_ne_zero.mpr (zpow_ne_zero _ hq0))
    (by norm_num) (neg_one_ne_zpow (by norm_num) hQ)
    (fun k ↦ by rw [neg_mul_neg, mul_one]; exact n77_ajf_pos_zpow_ne hq0 hq he k)
  unfold n77_ajf_M
  rw [zpow_add₀ hq0, show q ^ (60 : ℤ) = q ^ 60 from zpow_ofNat q 60,
    show -(q ^ e * q ^ 60) = q ^ 60 * -q ^ e by ring, h]
  ring

/-- `M(−e) = −qᵉM(e)`. -/
lemma n77_ajf_M_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (e : ℤ) :
    n77_ajf_M q (-e) = -q ^ e * n77_ajf_M q e := by
  have hQ0 : q ^ 60 ≠ 0 := pow_ne_zero _ hq0
  have hQ := n77_ajf_norm_pow hq 60 (by norm_num)
  have h := appellLerch_inv hQ0 hQ (x := -q ^ e) (z := -1) (neg_ne_zero.mpr (zpow_ne_zero _ hq0))
    (by norm_num)
  unfold n77_ajf_M
  rw [show (-1 : ℂ)⁻¹ = -1 by norm_num, inv_neg, ← zpow_neg] at h
  rw [h]

/-- `M(e) = 1 − M(r)` for `e + r = 60`, `60 ∤ r`. -/
lemma n77_ajf_M_refl (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (e r : ℤ) (h : e + r = 60)
    (hr : ¬ (60 : ℤ) ∣ r) : n77_ajf_M q e = 1 - n77_ajf_M q r := by
  have hr' : ¬ (60 : ℤ) ∣ -r := fun h' ↦ hr (by simpa using h')
  have h1 := n77_ajf_M_up hq0 hq hr'
  rw [show -r + 60 = e by omega, n77_ajf_M_neg hq0 hq] at h1
  have hh : q ^ (-r) * q ^ r = 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  rw [h1]
  linear_combination -(n77_ajf_M q r) * hh

/-- `M(e) = −q^{−e}M(r)` for `e + r = 0`. -/
lemma n77_ajf_M_neg_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (e r : ℤ) (h : e + r = 0) :
    n77_ajf_M q e = -q ^ r * n77_ajf_M q r := by
  rw [show e = -r by omega, n77_ajf_M_neg hq0 hq]

/-- `M(e) = −q^{−e}(1 − M(r))` for `r = e + 60`, `60 ∤ r`. -/
lemma n77_ajf_M_neg_refl (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (e r : ℤ) (h : r = e + 60)
    (hr : ¬ (60 : ℤ) ∣ r) : n77_ajf_M q e = -q ^ (-e) * (1 - n77_ajf_M q r) := by
  rw [n77_ajf_M_neg_eq hq0 hq e (-e) (by ring), n77_ajf_M_refl hq0 hq (-e) r (by omega) hr]

/-- `J(s + 12k) = q^{−6k(k−1) − sk}J(s)`. -/
lemma n77_ajf_Jt_shift (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (s k α c : ℤ) (hα : α = s + 12 * k)
    (hc : c = -(6 * k * (k - 1)) - s * k) : n77_ajf_Jt q α = q ^ c * n77_ajf_Jt q s := by
  have hQ0 : q ^ 12 ≠ 0 := pow_ne_zero _ hq0
  have hQ := n77_ajf_norm_pow hq 12 (by norm_num)
  have hz : -q ^ s ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq0)
  have h := jTheta_zpow_mul hQ0 hQ hz k
  have hk2 := zChoose2_mul_two k
  have e1 : (q ^ 12) ^ k * -q ^ s = -q ^ α := by
    rw [hα, zpow_add₀ hq0, zpow_mul, zpow_ofNat]; ring
  have e2 : (-1 : ℂ) ^ k * (q ^ 12) ^ (-zChoose2 k) * (-q ^ s) ^ (-k) = q ^ c := by
    rw [show -q ^ s = (-1) * q ^ s by ring, mul_zpow, ← zpow_natCast q 12, ← zpow_mul,
      ← zpow_mul, zpow_neg (-1 : ℂ)]
    have hm : (-1 : ℂ) ^ k * ((-1) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))
    have hab : q ^ (((12 : ℕ) : ℤ) * -zChoose2 k) * q ^ (s * -k) = q ^ c := by
      rw [← zpow_add₀ hq0]
      congr 1
      rw [hc]; push_cast; linear_combination (-6 : ℤ) * hk2
    linear_combination q ^ (((12 : ℕ) : ℤ) * -zChoose2 k) * q ^ (s * -k) * hm + hab
  unfold n77_ajf_Jt
  rw [← e1, h, e2]

/-- `J(12 − s) = J(s)`. -/
lemma n77_ajf_Jt_refl (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (s r : ℤ) (h : s + r = 12) :
    n77_ajf_Jt q r = n77_ajf_Jt q s := by
  have hQ0 : q ^ 12 ≠ 0 := pow_ne_zero _ hq0
  have hQ := n77_ajf_norm_pow hq 12 (by norm_num)
  have hz : -q ^ s ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq0)
  unfold n77_ajf_Jt
  rw [← jTheta_q_div hQ hQ0 hz]
  congr 1
  rw [show r = 12 - s by omega, zpow_sub₀ hq0, zpow_ofNat]
  field_simp

/-! ### The terms of `g_{2,3,2}` and `θ_{2,1}` at `(−q^A, −q^B, q⁶)` -/

lemma n77_ajf_q6 (n : ℤ) : (q ^ 6) ^ n = q ^ (6 * n) := by
  rw [← zpow_natCast q 6, ← zpow_mul]; rfl

lemma n77_ajf_negpow (A : ℕ) (n : ℤ) : (-(-q ^ A)) ^ n = q ^ ((A : ℤ) * n) := by
  rw [neg_neg, ← zpow_natCast, ← zpow_mul]

/-- The arguments of the Appell–Lerch sums of `g_{2,3,2}(−q^A, −q^B, q⁶)`. -/
lemma n77_ajf_garg (hq0 : q ≠ 0) (A B : ℕ) (t E : ℤ) (hE : E = 36 - 30 * t + 2 * B - 3 * A) :
    heckeGArg 2 3 2 (-q ^ A) (-q ^ B) (q ^ 6) t = -q ^ E := by
  have c4 : zChoose2 (3 + 1) = 6 := by decide
  have c3 : zChoose2 (2 + 1) = 3 := by decide
  simp only [heckeGArg]
  rw [c4, c3, n77_ajf_q6, n77_ajf_negpow, n77_ajf_negpow, neg_mul, neg_div, mul_div_assoc,
    ← zpow_sub₀ hq0, ← zpow_add₀ hq0, hE]
  congr 2; ring

/-- `G_t(2, 3, 2; −q^A, −q^B, −1) = q^{Bt + 12·t(t−1)/2} J(A + 18t) M(36 − 30t + 2B − 3A)`. -/
lemma n77_ajf_GT (hq0 : q ≠ 0) (A B : ℕ) (t α E c : ℤ) (hα : α = A + 18 * t)
    (hE : E = 36 - 30 * t + 2 * B - 3 * A) (hc : c = B * t + 12 * zChoose2 t) :
    heckeGT 2 3 2 (-q ^ A) (-q ^ B) (q ^ 6) (-1) t =
      q ^ c * n77_ajf_Jt q α * n77_ajf_M q E := by
  simp only [heckeGT]
  rw [n77_ajf_garg hq0 A B t E hE, n77_ajf_negpow]
  simp only [n77_ajf_q6]
  rw [show (6 * (2 * (3 ^ 2 - 2 * 2)) : ℤ) = 60 by norm_num, zpow_ofNat,
    show (6 * 2 : ℤ) = 12 by norm_num, zpow_ofNat, mul_neg, ← zpow_natCast q A,
    ← zpow_add₀ hq0, ← zpow_add₀ hq0, show 6 * (3 * t) + (A : ℤ) = α by rw [hα]; ring, hc]
  unfold n77_ajf_Jt n77_ajf_M
  ring_nf

/-- `g_{2,3,2}(x, y, Q, −1, −1)` as four terms. -/
lemma n77_ajf_heckeG_expand (x y Q : ℂ) :
    heckeG 2 3 2 x y Q (-1) (-1) = heckeGT 2 3 2 x y Q (-1) 0 + heckeGT 2 3 2 x y Q (-1) 1 +
      (heckeGT 2 3 2 y x Q (-1) 0 + heckeGT 2 3 2 y x Q (-1) 1) := by
  simp [heckeG, Finset.sum_range_succ]

/-- `θ_{2,1}(−q^A, −q^B, q⁶) = θ(A, B)`. -/
lemma n77_ajf_theta (hq0 : q ≠ 0) (A B : ℕ) :
    heckeEvTheta 1 1 (-q ^ A) (-q ^ B) (q ^ 6) = n77_ajf_th q A B := by
  have hD : heckeEvThD 1 1 = 5 := by decide
  have hE : heckeEvThE 1 1 = 4 := by decide
  have c0 : zChoose2 ((0 : ℕ) - 1 + 1) = 0 := by decide
  have c2 : zChoose2 ((0 : ℕ) + 1 + 1) = 1 := by decide
  have hA : (q ^ A : ℂ) ≠ 0 := pow_ne_zero _ hq0
  have hB : (q ^ B : ℂ) ≠ 0 := pow_ne_zero _ hq0
  simp only [heckeEvTheta, heckeEvThetaT, hD, hE, show (1 : ℤ).toNat = 1 from rfl,
    Finset.sum_range_one, c0, c2, n77_ajf_q6, neg_neg]
  unfold n77_ajf_th
  simp only [← zpow_natCast q A, ← zpow_natCast q B, ← zpow_mul, ← zpow_add₀ hq0,
    div_eq_mul_inv, ← zpow_neg, mul_assoc]
  rw [show (6 : ℤ) * (2 * (1 * 1 ^ 2)) = 12 by norm_num, zpow_ofNat]
  push_cast
  ring_nf
  simp only [zpow_zero, one_mul]
  congr 1

/-! ### Theorem 0.3 at `(−q^A, −q^B, q⁶)` -/

lemma n77_ajf_poleI (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (A B : ℕ)
    (h : ¬ (30 : ℤ) ∣ 3 * A - 2 * B + 24) : -q ^ A ∉ heckeEvPoleI 1 1 (-q ^ B) (q ^ 6) := by
  have hD : heckeEvThD 1 1 = 5 := by decide
  have hE : heckeEvThE 1 1 = 4 := by decide
  rintro ⟨v, hv⟩
  rw [hD, hE, n77_ajf_negpow, n77_ajf_negpow, n77_ajf_q6, ← zpow_add₀ hq0] at hv
  have h2 : (A : ℤ) * (2 * 1 + 1) = B * (2 * 1) + 6 * (-4 - 5 * v) :=
    n77_ajf_exp_inj hq0 hq (by rw [← norm_zpow, ← norm_zpow, hv])
  exact h ⟨-v, by linarith⟩

lemma n77_ajf_poleII (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (A B : ℕ)
    (h : ¬ (30 : ℤ) ∣ 2 * A - 3 * B - 24) : -q ^ A ∉ heckeEvPoleII 1 1 (-q ^ B) (q ^ 6) := by
  have hD : heckeEvThD 1 1 = 5 := by decide
  have hE : heckeEvThE 1 1 = 4 := by decide
  rintro ⟨v, hv⟩
  rw [hD, hE, n77_ajf_negpow, n77_ajf_negpow, n77_ajf_q6, ← zpow_add₀ hq0] at hv
  have h2 : (A : ℤ) * (2 * 1) = B * (2 * 1 + 1) + 6 * (4 + 5 * v) :=
    n77_ajf_exp_inj hq0 hq (by rw [← norm_zpow, ← norm_zpow, hv])
  exact h ⟨v, by linarith⟩

/-- **Theorem 0.3 at `(−q^A, −q^B, q⁶)`**: `f_{2,3,2}(−q^A, −q^B, q⁶) = J(A)M(e₀) + q^B J(a)M(e₁)
+ J(B)M(e₂) + q^A J(b)M(e₃) + θ(A, B)/j(−1; q⁶⁰)` with `a = A + 18`, `b = B + 18`,
`e₀ = 36 + 2B − 3A`, `e₁ = e₀ − 30`, `e₂ = 36 + 2A − 3B`, `e₃ = e₂ − 30`, if `30 ∤ 3A − 2B + 24`
and `30 ∤ 2A − 3B − 24`. -/
theorem n77_ajf_F (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (A B : ℕ) (A' B' a b e0 e1 e2 e3 : ℤ)
    (hA : A' = A) (hB : B' = B) (ha : a = A + 18) (hb : b = B + 18)
    (h0 : e0 = 36 + 2 * B - 3 * A) (h1 : e1 = 6 + 2 * B - 3 * A)
    (h2 : e2 = 36 + 2 * A - 3 * B) (h3 : e3 = 6 + 2 * A - 3 * B)
    (hI : ¬ (30 : ℤ) ∣ 3 * A - 2 * B + 24) (hII : ¬ (30 : ℤ) ∣ 2 * A - 3 * B - 24) :
    heckeF 2 3 2 (-q ^ A) (-q ^ B) (q ^ 6) =
      n77_ajf_Jt q A' * n77_ajf_M q e0 + q ^ B * n77_ajf_Jt q a * n77_ajf_M q e1 +
        (n77_ajf_Jt q B' * n77_ajf_M q e2 + q ^ A * n77_ajf_Jt q b * n77_ajf_M q e3) +
        n77_ajf_th q A' B' / jTheta (q ^ 60) (-1) := by
  have hq6 : q ^ 6 ≠ 0 := pow_ne_zero _ hq0
  have hp : ∀ n : ℕ, (-q ^ n : ℂ) ≠ 0 := fun n ↦ neg_ne_zero.mpr (pow_ne_zero n hq0)
  have h := heckeF_two_eq_heckeG_add_theta (p := 1) hq6 (n77_ajf_norm_pow hq 6 (by norm_num))
    le_rfl (hp A) (hp B) (n77_ajf_poleI hq0 hq A B hI) (n77_ajf_poleII hq0 hq A B hII)
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) * (1 * (4 + 1)) = 10 by norm_num,
    n77_ajf_q6, show (6 : ℤ) * 10 = 60 by norm_num, zpow_ofNat, n77_ajf_theta hq0,
    n77_ajf_heckeG_expand] at h
  rw [h, n77_ajf_GT hq0 A B 0 A' e0 0 (by rw [hA]; ring) (by rw [h0]; ring) (by simp [zChoose2]),
    n77_ajf_GT hq0 A B 1 a e1 B (by rw [ha]; ring) (by rw [h1]; ring) (by simp [zChoose2]),
    n77_ajf_GT hq0 B A 0 B' e2 0 (by rw [hB]; ring) (by rw [h2]; ring) (by simp [zChoose2]),
    n77_ajf_GT hq0 B A 1 b e3 A (by rw [hb]; ring) (by rw [h3]; ring) (by simp [zChoose2]), hA, hB]
  simp only [zpow_zero, zpow_natCast]
  ring

end MockTheta.N77

end
