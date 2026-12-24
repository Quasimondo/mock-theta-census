module

public import MockTheta.N76BT259a
public import MockTheta.N15T244
public import MockTheta.N11Radial
public import MockTheta.N9P314
public import MockTheta.Theorem242
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): the radial size of `ψ₀` in the four classes modulo `5`

For odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)` and `B(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}`:

* `|ψ₀(ζe^{−t})| = κ·B(t)·(1 + O(t))` with `κ = (φ/√5)^{1/2}/φ` (`m ≡ ±1`), `(φ/√5)^{1/2}`
  (`m ≡ ±2`), `1` (`5 ∣ m`, `h ≡ ±2 (mod 5)`), from Theorem 244 of v233 (`N15.n15_t244`:
  `ψ₀(ζe^{−t}) = E₀(t)ϱ(γ)₂₁ + O(1)`, `|E₀| = e^{−t/60}B`, the table of `|ϱ(γ)₂₁|`) and
  `(2/√5)sin(π/5) = (φ/√5)^{1/2}/φ`, `(2/√5)sin(2π/5) = (φ/√5)^{1/2}`; the `O(1)` is absorbed since
  `tB(t) → ∞`;
* `ψ₀(ζe^{−t}) = −½f₀(ζ) + O(t) = −(ψ₀)_{[m]}(ζ) + O(t)` for `5 ∣ m`, `h ≡ ±1 (mod 5)`, from
  Theorem 248 (a) of v236 (`N11.n11_t248_a`) and Lemma P314 (b) (`N9.n9_p314_b`).

`n76_thm259_a_table` combines this with the amplitudes `|𝔤(y)V₁|` of `N76BT259a.lean`.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N76

open MockTheta.Z2 MockTheta.T4 MockTheta.N6 MockTheta.N9 MockTheta.N11 MockTheta.N15
  QSeries.Modular

/-- `B(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}`. -/
def n76_B (m : ℕ) (t : ℝ) : ℝ := √(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))

/-- `md + hc = 1` with `c` even. -/
lemma n76_bezout {m h : ℕ} (hodd : Odd m) (hcop : h.Coprime m) :
    ∃ c d : ℤ, (m : ℤ) * d + h * c = 1 ∧ Even c := by
  obtain ⟨u, v, huv⟩ : IsCoprime (h : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  rcases Int.even_or_odd u with hu | hu
  · exact ⟨u, v, by linarith, hu⟩
  · refine ⟨u + m, v - h, by linear_combination huv, hu.add_odd ?_⟩
    exact_mod_cast hodd

lemma n76_sin1 : 2 / √5 * Real.sin (π / 5) = √(t4_φ / √5) / t4_φ := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have h55 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hφ := t4_φ_pos
  have hs : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (π / 5) ^ 2 = (10 - 2 * √5) / 16 := by
    rw [Real.sin_sq, Real.cos_pi_div_five]; ring_nf; rw [h55]; ring
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hsq, div_pow, div_pow, Real.sq_sqrt (x := t4_φ / √5) (by positivity), t4_φ]
  field_simp
  ring_nf
  rw [h55]
  ring

lemma n76_sin2 : 2 / √5 * Real.sin (2 * π / 5) = √(t4_φ / √5) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have h55 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hφ := t4_φ_pos
  have hs : 0 < Real.sin (2 * π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h54 : √5 ^ 4 = 25 := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, h55]; norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h55]
  have hsq : Real.sin (2 * π / 5) ^ 2 = (5 + √5) / 8 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul, mul_pow, mul_pow,
      Real.sin_sq, Real.cos_pi_div_five]
    ring_nf; rw [h55, h54, h53]; ring
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hsq, div_pow, Real.sq_sqrt (x := t4_φ / √5) (by positivity), t4_φ]
  field_simp
  ring_nf
  rw [h55]
  ring

/-- `t·B(t) ≥ 1` for small `t`. -/
lemma n76_tB {m : ℕ} (hm : 0 < m) : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
    1 ≤ t * n76_B m t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  refine ⟨π ^ 5 / (1800 * m ^ 5), by positivity, fun t ht htt ↦ ?_⟩
  set u := π ^ 2 / (60 * m ^ 2 * t)
  have hu : 0 ≤ u := by positivity
  have hpos : 0 ≤ t * n76_B m t := by unfold n76_B; positivity
  have hsq : (t * n76_B m t) ^ 2 = π * t / m * Real.exp (2 * u) := by
    unfold n76_B
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
      show u + u = 2 * u by ring]
    field_simp
  have he : (2 * u) ^ 2 / 2 ≤ Real.exp (2 * u) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * u); nlinarith
  have hkey : 1 ≤ π * t / m * ((2 * u) ^ 2 / 2) := by
    have e : π * t / m * ((2 * u) ^ 2 / 2) = π ^ 5 / (1800 * m ^ 5 * t) := by
      simp only [u]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ (by positivity)] at htt
    linarith
  have h1 : 1 ≤ (t * n76_B m t) ^ 2 := by
    rw [hsq]
    exact hkey.trans (mul_le_mul_of_nonneg_left he (by positivity))
  nlinarith

/-- From `|ψ − a| ≤ C`, `|a| = e^{−t/60}κB`, `tB ≥ 1`: `| |ψ| − κB | ≤ (C + κ)tB`. -/
lemma n76_abs_est {ψ a : ℂ} {C κ B t : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h1 : ‖ψ - a‖ ≤ C) (ha : ‖a‖ = Real.exp (-t / 60) * B * κ) (htB : 1 ≤ t * B) :
    |‖ψ‖ - κ * B| ≤ (C + κ) * t * B := by
  have e1 : |‖ψ‖ - ‖a‖| ≤ C := (abs_norm_sub_norm_le ψ a).trans h1
  have hx : 1 - Real.exp (-(t / 60)) ≤ t / 60 := MockTheta.V231.one_sub_exp_le _
  have hx0 : Real.exp (-(t / 60)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e2 : |‖a‖ - κ * B| ≤ κ * B * (t / 60) := by
    rw [ha, neg_div, abs_sub_comm, abs_of_nonneg (by nlinarith [mul_nonneg hκ hB])]
    nlinarith [mul_nonneg hκ hB]
  calc |‖ψ‖ - κ * B| ≤ |‖ψ‖ - ‖a‖| + |‖a‖ - κ * B| := abs_sub_le _ _ _
    _ ≤ C * (t * B) + κ * B * t := by nlinarith [mul_nonneg hκ hB]
    _ ≤ (C + κ) * t * B := by nlinarith [mul_nonneg hκ (mul_nonneg ht hB)]

/-- The radial size of `ψ₀(ζe^{−t})` in the three growing classes. -/
theorem n76_t259_radial {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ((m % 5 = 1 ∨ m % 5 = 4) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) / t4_φ * n76_B m t| ≤ C * t * n76_B m t) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) * n76_B m t| ≤ C * t * n76_B m t) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
        |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ - 1 * n76_B m t| ≤ C * t * n76_B m t) := by
  obtain ⟨c, d, hdet, hc⟩ := n76_bezout hodd hcop
  let γ : SL(2, ℤ) := ⟨!![-(h : ℤ), -d; m, -c], by
    rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  obtain ⟨⟨E, C, t₀, ht₀, hE, hb⟩, htab, -, -⟩ := n15_t244 hodd hdet hc (γ := γ) rfl hζd
  obtain ⟨t₁, ht₁, htB⟩ := n76_tB hodd.pos
  have hm0 := hodd.pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hb (t₀ / 2) (by positivity) (by linarith)).2.2)
  refine ⟨C + ‖rrRho γ 1 0‖, min t₀ t₁, lt_min ht₀ ht₁, fun t ht htt ↦ ?_⟩
  have htt₀ := htt.trans (min_le_left _ _)
  have htt₁ := htt.trans (min_le_right _ _)
  obtain ⟨-, -, hE0⟩ := hE t ht
  have hB0 : 0 ≤ n76_B m t := by unfold n76_B; positivity
  have key : |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ - ‖rrRho γ 1 0‖ * n76_B m t| ≤
      (C + ‖rrRho γ 1 0‖) * t * n76_B m t := by
    refine n76_abs_est hC0 (norm_nonneg _) hB0 ht.le (hb t ht htt₀).2.2 ?_ (htB t ht htt₁)
    rw [norm_mul, hE0]; rfl
  obtain ⟨t1, t2, t3⟩ := htab
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h5 hh ↦ ?_⟩
  · rw [(t1 h1).2, n76_sin1] at key ⊢; exact key
  · rw [(t2 h1).2, n76_sin2] at key ⊢; exact key
  · have := ((t3 (Nat.dvd_of_mod_eq_zero h5)).2 hh).2
    rw [this] at key ⊢; exact key

/-- The fourth class: `ψ₀(ζe^{−t}) = −½f₀(ζ) + O(t)` and `−½f₀(ζ) = −(ψ₀)_{[m]}(ζ)`. -/
theorem n76_t259_bdd {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5 : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 1 ∨ h % 5 = 4) :
    -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ ∧
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) - -(1 / 2) * n6_c101_f0 ζ‖ ≤ C * t := by
  obtain ⟨-, h248⟩ := n11_t248_a hodd h5 hcop hζd
  obtain ⟨-, heq, -, hN⟩ := h248 hh
  obtain ⟨C₁, t₁, ht₁, h1⟩ := hN 1
  obtain ⟨-, ⟨C₂, t₂, ht₂, h2⟩, -, hf0, -⟩ := n9_p314_b hodd hcop hζd
  have hm0 := hodd.pos
  have hζ0 : ζ ≠ 0 := by rw [hζd]; exact Complex.exp_ne_zero _
  refine ⟨heq, C₁ + C₂ / 2, min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt ↦ ?_⟩
  have hq0 : ζ * (Real.exp (-t) : ℂ) ≠ 0 :=
    mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')
  have a1 := h1 t ht (htt.trans (min_le_left _ _))
  have a2 := h2 t ht (htt.trans (min_le_right _ _))
  rw [hf0 _ hq0, hf0 _ hζ0, pow_one] at *
  set q := ζ * (Real.exp (-t) : ℂ)
  rw [show n6_c101_psi0 q - -(1 / 2) * n6_c101_f0 ζ =
      (n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q) - 1 / 2 * (n6_c101_f0 q - n6_c101_f0 ζ) by ring]
  calc _ ≤ ‖n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q‖ +
        ‖1 / 2 * (n6_c101_f0 q - n6_c101_f0 ζ)‖ := norm_sub_le _ _
    _ ≤ C₁ * t + 1 / 2 * (C₂ * t) := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr
    _ = (C₁ + C₂ / 2) * t := by ring

/-- **Theorem 259 (a)** of v241, the amplitudes and the radial sizes: let `m` be odd,
`gcd(h, m) = 1`, `ζ = e(h/m)`, `w = 1/φ`, `y > 0` with `y^m = w` (`y = φ^{−1/m}`),
`V₁ = yζA(h/m; ζ)`, `B(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}`. Then `|𝔤(y)V₁|/(m/2)^{1/2}` is
`1/φ`, `1`, `(√5/φ)^{1/2}`, `0` and, as `t → 0⁺`, `|ψ₀(ζe^{−t})| = κB(t)(1 + O(t))` with
`κ = (φ/√5)^{1/2}/φ`, `(φ/√5)^{1/2}`, `1` in the classes `m ≡ ±1`; `m ≡ ±2`; `5 ∣ m`, `h ≡ ±2`;
and `ψ₀(ζe^{−t}) = −½f₀(ζ) + O(t) = −(ψ₀)_{[m]}(ζ) + O(t)` for `5 ∣ m`, `h ≡ ±1 (mod 5)`.

Scope: this is the table of Theorem 259 (a); the first display (the asymptotic expansion
`ψ₀(ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)V₁ + O(t)) + O(1)`) is `n76_thm259_a_exp`. The
radial column is not derived from that expansion, as in the text, but from Theorem 244 of v233
(`N15.n15_t244`, whose proof uses Lemma P315 (b) of v236 in place of the transformation law), so
the agreement of the two columns (`(2π/(m²β))^{1/2}|𝔤V₁| = (π/m)^{1/2}κ`) is a consequence of
both, not used. `O(t)` is a bound `C·t·B(t)` resp. `C·t` for `0 < t ≤ t₀`, with one `C`, `t₀`
for all classes; `(√5/φ)^{1/2}` is written `√(√5 w)`; `φ` is `t4_φ`, `A(h/m; ζ)` is
`zf_Wc m ζ ζ y 0`, `𝔤` is `zf_g`, `V₁` is `zf_Vc m ζ 1 y 1`.

[formalises: v241 Theorem 259 (a, the table)] -/
theorem n76_thm259_a_table {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    (zf_Vc m ζ 1 y 1 = y * ζ * zf_Wc m ζ ζ y 0 ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * zf_wφ) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2)) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
        ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → zf_Vc m ζ 1 y 1 = 0)) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ) ∧
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ((m % 5 = 1 ∨ m % 5 = 4) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) / t4_φ * n76_B m t| ≤ C * t * n76_B m t) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) * n76_B m t| ≤ C * t * n76_B m t) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
        |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ - 1 * n76_B m t| ≤ C * t * n76_B m t) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) - -(1 / 2) * n6_c101_f0 ζ‖ ≤ C * t) := by
  have hamp := n76_t259_amp hodd hcop hζd hy0 hy
  obtain ⟨C, t₀, ht₀, hr⟩ := n76_t259_radial hodd hcop hζd
  by_cases hc : m % 5 = 0 ∧ (h % 5 = 1 ∨ h % 5 = 4)
  · obtain ⟨heq, C', t', ht', hb⟩ :=
      n76_t259_bdd hodd (Nat.dvd_of_mod_eq_zero hc.1) hcop hζd hc.2
    refine ⟨hamp, fun _ _ ↦ heq, C', t', ht', fun t ht htt ↦
      ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun _ h2 ↦ ?_, fun _ _ ↦ hb t ht htt⟩⟩
    · omega
    · omega
    · omega
  · refine ⟨hamp, fun a b ↦ absurd ⟨a, b⟩ hc, C, t₀, ht₀, fun t ht htt ↦
      ⟨(hr t ht htt).1, (hr t ht htt).2.1, (hr t ht htt).2.2, fun a b ↦ absurd ⟨a, b⟩ hc⟩⟩

end MockTheta.N76
