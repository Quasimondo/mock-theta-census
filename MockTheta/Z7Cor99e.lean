module

public import MockTheta.Z2Cor99
public import MockTheta.Theorem242
import Mathlib.Tactic

/-!
# v234 Corollary 99 (e): the size of `ψ₁` at the cusps with `A ≠ 0`, given Theorem 241

`ψ₁(q) = F(1; q) = Σ q^{n(n+1)/2}(−q; q)_n` (`MockTheta.V231.Fz 1`). Theorem 241 (a) of v231 at
`z = 1` (`α = 0`, `w = 1/φ`, `X* = log φ`, `V₀(X*) = π²/60`, `β = (1 + 2w)/(1 + w) = √5·w`) is the
explicit hypothesis `z7_Hyp241`: `F(1; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)A + O(t)) +
O(1)`. With `|𝔤A| = (m/2)^{1/2}c^{1/2}` from Corollary 99 (b) (`c = 1, w², √5w`), the main term has
modulus `(π/(mt))^{1/2}e^{π²/(60m²t)}·(c/β)^{1/2}`, and both error terms are `O(t)` relative to it
(`z7_rel`).
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.Z7

open MockTheta.Z2 MockTheta.V231

/-- `(π/(mt))^{1/2}e^{π²/(60m²t)}`. -/
def z7_Lt (m : ℕ) (t : ℝ) : ℝ := √(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))

/-- **Theorem 241 (a) of v231 at `z = 1`** (a hypothesis; not formalised): for odd `m`,
`ζ = e^{2πih/m}`, `y = φ^{−1/m}`, `w = 1/φ`, `β = (1 + 2w)/(1 + w)`, as `t → 0⁺`:
`F(1; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)A + O(t)) + O(1)`, `A = A(h/m; 1) = W₀`.
The exponent `V₀(X*) = U(log φ) = π²/60` is Lemma P302 (b) of v231. -/
def z7_Hyp241 (m : ℕ) (ζ : ℂ) (y : ℝ) : Prop :=
  ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ‖Fz 1 (ζ * cexp (-(t : ℂ))) -
      ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
        Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * (zf_g m ζ y * zf_Wc m ζ 1 y 0)‖ ≤
      C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1)

lemma z7_wφ_sq : zf_wφ ^ 2 + zf_wφ = 1 := by
  have h := zf_wφ_eq 1
  simp only [one_pow, inv_one] at h
  exact_mod_cast h

lemma z7_beta_eq : (1 + 2 * zf_wφ) / (1 + zf_wφ) = √5 * zf_wφ := by
  have hw := zf_wφ_pos
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_iff (by linarith)]
  have : 1 + 2 * zf_wφ = √5 := by unfold zf_wφ; ring
  rw [this]; nlinarith [z7_wφ_sq]

/-- `1 ≤ √t·e^{E/t}` for `0 < t ≤ E²`. -/
lemma z7_one_le {E t : ℝ} (hE : 0 < E) (ht : 0 < t) (htE : t ≤ E ^ 2) :
    1 ≤ √t * Real.exp (E / t) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hsE : √t ≤ E := by rw [← Real.sqrt_sq hE.le]; exact Real.sqrt_le_sqrt htE
  have hst : √t * √t = t := Real.mul_self_sqrt ht.le
  have h1 : E / t ≤ Real.exp (E / t) := by linarith [Real.add_one_le_exp (E / t)]
  calc (1 : ℝ) ≤ E / √t := by rw [le_div_iff₀ hs]; linarith
    _ = √t * E / (√t * √t) := by field_simp
    _ = √t * (E / t) := by rw [hst]; ring
    _ ≤ _ := by gcongr

/-- From `F = L₀G + O(t^{1/2}e^{E/t}) + O(1)` to `|F| = L·κ·(1 + O(t))`. -/
lemma z7_rel {m : ℕ} (hm : 0 < m) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {G : ℂ}
    (hG : ‖G‖ = √(m / 2) * √c) {F : ℝ → ℂ}
    (hyp : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖F t - ((√(2 * π / (m ^ 2 * t * β)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * G‖ ≤
        C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖F t‖ - z7_Lt m t * √(c / β)| ≤ C * t * (z7_Lt m t * √(c / β)) := by
  obtain ⟨C, t₀, ht₀, hC⟩ := hyp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set E := π ^ 2 / (60 * m ^ 2) with hEdef
  have hE : 0 < E := by positivity
  have hκ : 0 < √(c / β) := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * |C| * √(m / π) / √(c / β), min t₀ (E ^ 2), lt_min ht₀ (by positivity),
    fun t ht htm ↦ ?_⟩
  have hEt : π ^ 2 / (60 * m ^ 2 * t) = E / t := by rw [hEdef]; field_simp
  set e := Real.exp (E / t)
  have he : 0 < e := Real.exp_pos _
  have hL0 : √(2 * π / (m ^ 2 * t * β)) * ‖G‖ = √(π / (m * t)) * √(c / β) := by
    rw [hG, ← mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hval : √(2 * π / (m ^ 2 * t * β)) * e * ‖G‖ = z7_Lt m t * √(c / β) := by
    rw [z7_Lt, hEt]
    calc √(2 * π / (m ^ 2 * t * β)) * e * ‖G‖ = (√(2 * π / (m ^ 2 * t * β)) * ‖G‖) * e := by
          ring
      _ = _ := by rw [hL0]; ring
  have h1 := hC t ht (htm.trans (min_le_left _ _))
  rw [hEt] at h1
  have h2 : |‖F t‖ - √(2 * π / (m ^ 2 * t * β)) * e * ‖G‖| ≤ |C| * (√t * e + 1) := by
    refine (abs_norm_sub_norm_le _ _).trans' ?_ |>.trans (h1.trans ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · gcongr; exact le_abs_self C
  rw [hval] at h2
  have hone : 1 ≤ √t * e := z7_one_le hE ht (htm.trans (min_le_right _ _))
  have hst : √t * e = t * z7_Lt m t * √(m / π) := by
    rw [z7_Lt, hEt]
    change √t * e = t * (√(π / (m * t)) * e) * √(m / π)
    have hs : √t * √t = t := Real.mul_self_sqrt ht.le
    have : √(π / (m * t)) * √(m / π) * √t = 1 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_eq_one]; field_simp
    linear_combination (-√t * e) * this + (√(π / (m * t)) * √(m / π) * e) * hs
  calc |‖F t‖ - z7_Lt m t * √(c / β)| ≤ |C| * (√t * e + 1) := h2
    _ ≤ |C| * (2 * (√t * e)) := by gcongr; linarith
    _ = 2 * |C| * √(m / π) / √(c / β) * t * (z7_Lt m t * √(c / β)) := by
      rw [hst]; field_simp

lemma z7_w_mul_phi : zf_wφ * ((1 + √5) / 2) = 1 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold zf_wφ; nlinarith

lemma z7_kappa1 : √(1 / (√5 * zf_wφ)) = √((1 + √5) / 2 / √5) := by
  have h := z7_w_mul_phi
  have hw := zf_wφ_pos
  have h5 : 0 < √5 := by positivity
  congr 1
  field_simp
  nlinarith

lemma z7_kappa2 : √(zf_wφ ^ 2 / (√5 * zf_wφ)) = √((1 + √5) / 2 / √5) / ((1 + √5) / 2) := by
  have h := z7_w_mul_phi
  have hw := zf_wφ_pos
  have h5 : 0 < √5 := by positivity
  have hφ : 0 < (1 + √5) / 2 := by positivity
  have e : zf_wφ ^ 2 / (√5 * zf_wφ) = ((1 + √5) / 2 / √5) / ((1 + √5) / 2) ^ 2 := by
    field_simp
    nlinarith
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hφ.le]

lemma z7_kappa3 : √(√5 * zf_wφ / (√5 * zf_wφ)) = 1 := by
  have hw := zf_wφ_pos
  rw [div_self (by positivity), Real.sqrt_one]

/-- **Corollary 99 (e)** of v234, given Theorem 241 (a) of v231 at `z = 1`.

[formalises: v234 Corollary 99 (e, given Theorem 241 (a) at z = 1)]

Scope: `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `y > 0` with `y^m = 1/φ`, `φ = (1 + √5)/2`,
`ψ₁(q) = F(1; q)` (`Fz 1`). With `L(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}` (`z7_Lt`):
`|ψ₁(ζe^{−t})| = L(t)·κ·(1 + O(t))`, stated as `||ψ₁(ζe^{−t})| − L(t)κ| ≤ C·t·L(t)κ` for
`0 < t ≤ t₀`, with `κ = (φ/√5)^{1/2}` (`m ≡ ±1 mod 5`), `κ = (φ/√5)^{1/2}/φ` (`m ≡ ±2`),
`κ = 1` (`5 ∣ m`, `h ≡ ±1`). Theorem 241 (a) of v231 at `z = 1` is the explicit hypothesis
`z7_Hyp241` (not formalised; it rests on Lemmas P300–P302 of v231 and Lemmas P185, P188 of v189);
`|𝔤A|` is Corollary 99 (b) (`corollary99_abcd`). -/
theorem corollary99_e {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) (h241 : z7_Hyp241 m ζ y) :
    ((m % 5 = 1 ∨ m % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * √((1 + √5) / 2 / √5)| ≤
        C * t * (z7_Lt m t * √((1 + √5) / 2 / √5))) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2))| ≤
        C * t * (z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2)))) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t| ≤ C * t * z7_Lt m t) := by
  obtain ⟨-, ⟨-, hb1, hb2, hb3, -⟩, -, -⟩ := corollary99_abcd hodd hcop hζd hy0 hy
  have hm := hodd.pos
  have hw := zf_wφ_pos
  have hβ : 0 < √5 * zf_wφ := by positivity
  unfold z7_Hyp241 at h241
  rw [z7_beta_eq] at h241
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have := z7_rel hm hβ one_pos (G := zf_g m ζ y * zf_Wc m ζ 1 y 0)
      (by rw [hb1 h1, Real.sqrt_one, mul_one]) h241
    rwa [z7_kappa1] at this
  · have := z7_rel hm hβ (pow_pos hw 2) (G := zf_g m ζ y * zf_Wc m ζ 1 y 0)
      (by rw [hb2 h1, Real.sqrt_sq hw.le]) h241
    rwa [z7_kappa2] at this
  · have := z7_rel hm hβ hβ (G := zf_g m ζ y * zf_Wc m ζ 1 y 0) (hb3 h1 h2) h241
    simpa only [z7_kappa3, mul_one] using this

end MockTheta.Z7
