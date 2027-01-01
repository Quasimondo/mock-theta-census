module

public import MockTheta.N9P314
import Mathlib.Tactic

/-!
# v236 Theorem 248: antiquantum identities for `ψ₁`, `ψ₀`, `φ₀`, `φ₁` at odd roots with `5 ∣ m`

`m` odd, `gcd(h, m) = 1`, `ζ = ω = e(h/m)`.

(b), unconditional part (`n9_t248_b_root`): at every primitive root `ω` of odd order,
`F₀(−ω) = Σ_n ω^{2n²}/(−ω; ω²)_n` and `F₁(−ω) = Σ_n ω^{2n²+2n}/(−ω; ω²)_{n+1}` converge
absolutely with `m`-block ratio `½`, `F_j(−ωe^{−t}) = F_j(−ω) + O(t)`, and
`F₀(−ω) = 1 + (φ₀)_{[m]}(ω)`, `F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω)`; from `(−ω; ω²)_{n+m} = 2(−ω; ω²)_n`,
the reversal `(−ω; ω²)_{m−n}(−ω; ω²)_n = 2ω^{n²}` and `n9_radial`.

(a) and the rest of (b) take the four decay statements of Lemma P315 (c) of v236 (not
formalised; it rests on Theorem 16 of v24) as hypotheses, in the `O`-form `n9_decay`:
`|g(ζe^{−t})| ≤ C t^{−1/2} e^{−κπ²/(m²t)}` with `κ = 71/60` for `2ψ₁ + f₁`, `2ψ₀ + f₀` and
`κ = 71/120` for `φ₀(q) + F₀(−q) − 1`, `φ₁(q) + qF₁(−q)`. With Lemma P314 (b) (`n9_p314_b`) they
give the radial limits of `ψ₁`, `ψ₀`, `φ₀`, `φ₁`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N9

open MockTheta.N6 QSeries.Analytic

/-! ### `(−ω; ω²)_n` at a root of unity of odd order -/

/-- The reversal `(−ω; ω²)_{m−n}(−ω; ω²)_n = 2ω^{n²}` for `n ≤ m`. -/
lemma n9_poch2_reflect {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    ∀ n, n ≤ m → (-ω; ω ^ 2)_(m - n) * (-ω; ω ^ 2)_n = 2 * ω ^ (n ^ 2) := by
  have hωm := hω.pow_eq_one
  have hη : IsPrimitiveRoot (ω ^ 2) m := hω.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  intro n
  induction n with
  | zero =>
    intro _
    rw [Nat.sub_zero, qPochhammer_zero, n9_poch_neg_m hη hm, hωm]
    norm_num
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, m - n = k + 1 := ⟨m - n - 1, by omega⟩
    have hk' : m - (n + 1) = k := by omega
    rw [hk, qPochhammer_succ'] at ih'
    rw [hk', qPochhammer_succ', show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add]
    have hprod : ω * (ω ^ 2) ^ k * (ω * (ω ^ 2) ^ n) = 1 := by
      rw [← pow_mul, ← pow_mul, show ω * ω ^ (2 * k) * (ω * ω ^ (2 * n)) =
        ω ^ (2 * k + 1 + (2 * n + 1)) by ring, show 2 * k + 1 + (2 * n + 1) = m * 2 by omega,
        pow_mul, hωm, one_pow]
    linear_combination ω * (ω ^ 2) ^ n * ih' - ((-ω; ω ^ 2)_k * (-ω; ω ^ 2)_n) * hprod

/-- `ω^{(m−k)²} = ω^{k²}` for `k ≤ m`, `ω^m = 1`. -/
lemma n9_sq_reflect {ω : ℂ} {m : ℕ} (hω : ω ^ m = 1) {k : ℕ} (hk : k ≤ m) :
    ω ^ ((m - k) ^ 2) = ω ^ (k ^ 2) := by
  have h : (m - k) ^ 2 + m * (2 * k) = k ^ 2 + m * m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]; ring
  have h1 : ω ^ ((m - k) ^ 2 + m * (2 * k)) = ω ^ (k ^ 2 + m * m) := by rw [h]
  rwa [pow_add, pow_add, pow_mul ω m (2 * k), pow_mul ω m m, hω, one_pow, one_pow, mul_one,
    mul_one] at h1

/-! ### The truncations and the series at `−ω` -/

/-- The truncation `(φ₀)_{[m]}(ω) = Σ_{n<m} ω^{n²}(−ω; ω²)_n`. -/
def n9_phi0m (m : ℕ) (ω : ℂ) : ℂ := ∑ n ∈ range m, ω ^ (n ^ 2) * (-ω; ω ^ 2)_n

/-- The truncation `(φ₁)_{[m]}(ω) = Σ_{n<m} ω^{(n+1)²}(−ω; ω²)_n`. -/
def n9_phi1m (m : ℕ) (ω : ℂ) : ℂ := ∑ n ∈ range m, ω ^ ((n + 1) ^ 2) * (-ω; ω ^ 2)_n

lemma n9_F0_term (q : ℂ) (n : ℕ) :
    (-q) ^ (2 * n ^ 2) / (-q; (-q) ^ 2)_n = q ^ (2 * n ^ 2) / (-q; q ^ 2)_n := by
  rw [neg_sq, (even_two_mul _).neg_pow]

lemma n9_F1_term (q : ℂ) (n : ℕ) :
    (-q) ^ (2 * n ^ 2 + 2 * n) / (-q; (-q) ^ 2)_(n + 1) =
      q ^ (2 * n ^ 2 + 2 * n) / (-q; q ^ 2)_(n + 1) := by
  rw [neg_sq, (show Even (2 * n ^ 2 + 2 * n) from ⟨n ^ 2 + n, by ring⟩).neg_pow]

lemma n9_F0_neg (q : ℂ) : n6_c101_F0 (-q) = ∑' n : ℕ, q ^ (2 * n ^ 2) / (-q; q ^ 2)_n :=
  tsum_congr fun n ↦ n9_F0_term q n

lemma n9_F1_neg (q : ℂ) :
    n6_c101_F1 (-q) = ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / (-q; q ^ 2)_(n + 1) :=
  tsum_congr fun n ↦ n9_F1_term q n

section root

variable {ω : ℂ} {m : ℕ}

lemma n9_F0_ratio (hω : IsPrimitiveRoot ω m) (hm : Odd m) (n : ℕ) :
    ω ^ (2 * (n + m) ^ 2) / (-ω; ω ^ 2)_(n + m) =
      1 / 2 * (ω ^ (2 * n ^ 2) / (-ω; ω ^ 2)_n) := by
  have hη : IsPrimitiveRoot (ω ^ 2) m := hω.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  rw [n9_poch_add_m hη hm hω.pow_eq_one,
    show 2 * (n + m) ^ 2 = 2 * n ^ 2 + m * (4 * n + 2 * m) by ring, pow_add,
    pow_mul ω m (4 * n + 2 * m), hω.pow_eq_one, one_pow]
  ring

lemma n9_F1_ratio (hω : IsPrimitiveRoot ω m) (hm : Odd m) (n : ℕ) :
    ω ^ (2 * (n + m) ^ 2 + 2 * (n + m)) / (-ω; ω ^ 2)_(n + m + 1) =
      1 / 2 * (ω ^ (2 * n ^ 2 + 2 * n) / (-ω; ω ^ 2)_(n + 1)) := by
  have hη : IsPrimitiveRoot (ω ^ 2) m := hω.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  rw [show n + m + 1 = n + 1 + m by ring, n9_poch_add_m hη hm hω.pow_eq_one,
    show 2 * (n + m) ^ 2 + 2 * (n + m) = 2 * n ^ 2 + 2 * n + m * (4 * n + 2 * m + 2) by ring,
    pow_add, pow_mul ω m (4 * n + 2 * m + 2), hω.pow_eq_one, one_pow]
  ring

lemma n9_half_lt : ‖(1 / 2 : ℂ)‖ < 1 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- `F₀(−ω) = 1 + (φ₀)_{[m]}(ω)`. -/
lemma n9_F0_root (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    n6_c101_F0 (-ω) = 1 + n9_phi0m m ω := by
  have hm0 := hm.pos
  have hωm := hω.pow_eq_one
  have hη : IsPrimitiveRoot (ω ^ 2) m := hω.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  set t : ℕ → ℂ := fun n ↦ ω ^ (2 * n ^ 2) / (-ω; ω ^ 2)_n with ht
  have hsum := tsum_of_block_ratio (f := t) hm0 n9_half_lt (n9_F0_ratio hω hm)
  have hrefl : n9_phi0m m ω = 2 * ∑ n ∈ range m, t (n + 1) := by
    rw [n9_phi0m, ← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn' := mem_range.1 hn
    have hG : (-ω; ω ^ 2)_(n + 1) ≠ 0 :=
      n9_poch_ne_zero hm hωm (by rw [← pow_mul, mul_comm, pow_mul, hωm, one_pow]) _
    have h1 := n9_poch2_reflect hω hm (n + 1) (by omega)
    have h2 := n9_sq_reflect hωm (k := n + 1) (by omega)
    have h3 : (-ω; ω ^ 2)_(m - (n + 1)) = 2 * ω ^ ((n + 1) ^ 2) / (-ω; ω ^ 2)_(n + 1) := by
      rw [eq_div_iff hG]; exact h1
    rw [show m - 1 - n = m - (n + 1) by omega, h2, h3, ht]
    simp only
    rw [show 2 * (n + 1) ^ 2 = (n + 1) ^ 2 + (n + 1) ^ 2 by ring, pow_add]
    ring
  have hshift : ∑ n ∈ range m, t (n + 1) = ∑ n ∈ range m, t n + t m - t 0 := by
    have h1 := sum_range_succ' t m
    rw [sum_range_succ] at h1
    linear_combination -h1
  have htm : t m = 1 / 2 * t 0 := by
    have := n9_F0_ratio hω hm 0
    rw [zero_add] at this
    exact this
  have ht0 : t 0 = 1 := by simp [ht]
  rw [n9_F0_neg, hsum, hrefl, hshift, htm, ht0]
  ring

/-- `F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω)`. -/
lemma n9_F1_root (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    n6_c101_F1 (-ω) = ω⁻¹ * n9_phi1m m ω := by
  have hm0 := hm.pos
  have hωm := hω.pow_eq_one
  have hω0 : ω ≠ 0 := hω.ne_zero hm0.ne'
  set t : ℕ → ℂ := fun n ↦ ω ^ (2 * n ^ 2 + 2 * n) / (-ω; ω ^ 2)_(n + 1) with ht
  have hsum := tsum_of_block_ratio (f := t) hm0 n9_half_lt (n9_F1_ratio hω hm)
  have hrefl : n9_phi1m m ω = ω * (2 * ∑ n ∈ range m, t n) := by
    rw [n9_phi1m, ← sum_range_reflect, mul_sum, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn' := mem_range.1 hn
    have hG : (-ω; ω ^ 2)_(n + 1) ≠ 0 :=
      n9_poch_ne_zero hm hωm (by rw [← pow_mul, mul_comm, pow_mul, hωm, one_pow]) _
    have h1 := n9_poch2_reflect hω hm (n + 1) (by omega)
    have h2 := n9_sq_reflect hωm (k := n) (by omega)
    have h3 : (-ω; ω ^ 2)_(m - (n + 1)) = 2 * ω ^ ((n + 1) ^ 2) / (-ω; ω ^ 2)_(n + 1) := by
      rw [eq_div_iff hG]; exact h1
    rw [show m - 1 - n + 1 = m - n by omega, show m - 1 - n = m - (n + 1) by omega, h2, h3, ht]
    simp only
    rw [show 2 * n ^ 2 + 2 * n = n ^ 2 + (n ^ 2 + 2 * n) by ring, pow_add,
      show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_succ]
    ring
  rw [n9_F1_neg, hsum, hrefl]
  field_simp
  ring

/-- `(−q; q²)_n` at `q = ρω` is `Π_{j<n}(1 + (ρω)^{2j+1})`. -/
lemma n9_poch21 (ω : ℂ) (ρ : ℝ) (n : ℕ) :
    (-((ρ : ℂ) * ω); ((ρ : ℂ) * ω) ^ 2)_n = oddRootProd ω 2 1 ρ n := by
  unfold qPochhammer oddRootProd oddRootFac
  exact prod_congr rfl fun j _ ↦ by ring

/-- `‖F₀(−ρω) − F₀(−ω)‖ ≤ C(1 − ρ)`. -/
lemma n9_F0_rho (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖(fun q ↦ n6_c101_F0 (-q)) ((ρ : ℂ) * ω) - n6_c101_F0 (-ω)‖ ≤ C * (1 - ρ) := by
  have h := n9_radial hω hm (Nat.coprime_two_left.2 hm) le_rfl 1 0
    (fun q n ↦ (-q; q ^ 2)_n) (n9_poch21 ω) (d := fun _ ↦ 1) (e := fun n ↦ 2 * n ^ 2) (E := 2)
    (fun n ↦ by simp) (fun n ↦ by omega)
    (fun n ↦ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ n) 2))
  simpa only [one_mul, add_zero, ← n9_F0_neg] using h

/-- `‖F₁(−ρω) − F₁(−ω)‖ ≤ C(1 − ρ)`. -/
lemma n9_F1_rho (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖(fun q ↦ n6_c101_F1 (-q)) ((ρ : ℂ) * ω) - n6_c101_F1 (-ω)‖ ≤ C * (1 - ρ) := by
  have h := n9_radial hω hm (Nat.coprime_two_left.2 hm) le_rfl 1 1
    (fun q n ↦ (-q; q ^ 2)_n) (n9_poch21 ω) (d := fun _ ↦ 1)
    (e := fun n ↦ 2 * n ^ 2 + 2 * n) (E := 2)
    (fun n ↦ by simp) (fun n ↦ by omega)
    (fun n ↦ by have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
                omega)
  simpa only [one_mul, ← n9_F1_neg] using h

end root

/-! ### The decay statements of Lemma P315 (c) -/

/-- `|g(ζe^{−t})| ≤ C t^{−1/2} e^{−κπ²/(m²t)}` for `0 < t ≤ t₀`: the `O`-form of the decay
statements of Lemma P315 (c) of v236 (`κ = 71/60` or `71/120`). -/
def n9_decay (m : ℕ) (κ : ℝ) (ζ : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ‖g (ζ * (Real.exp (-t) : ℂ))‖ ≤
      C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t)))

lemma n9_decay_half {m : ℕ} {κ : ℝ} {ζ : ℂ} {g : ℂ → ℂ} (h : n9_decay m κ ζ g) :
    n9_decay m κ ζ (fun q ↦ 1 / 2 * g q) := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  refine ⟨1 / 2 * C, t₀, ht₀, fun t ht ht0 ↦ ?_⟩
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hb t ht ht0) (by norm_num)

/-- A function with the decay `n9_decay` tends to `0` along the radius. -/
lemma n9_decay_tendsto {m : ℕ} (hm0 : 0 < m) {κ : ℝ} (hκ : 0 < κ) {ζ : ℂ} {g : ℂ → ℂ}
    (h : n9_decay m κ ζ g) : Tendsto (fun r : ℝ ↦ g (r * ζ)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set b : ℝ := κ * π ^ 2 / m ^ 2 with hbdef
  have hb0 : 0 < b := by positivity
  have hx : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-b * t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) b hb0).comp tendsto_inv_nhdsGT_zero
  have hg : Tendsto (fun t : ℝ ↦ g (ζ * (Real.exp (-t) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hlim := hx.const_mul |C|
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have ht0 : 0 < t := ht.1
    have hT : t ^ (-(1 / 2 : ℝ)) = t⁻¹ ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.inv_rpow ht0.le]
    have hE : -(κ * π ^ 2 / (m ^ 2 * t)) = -b * t⁻¹ := by rw [hbdef]; field_simp
    refine (hb t ht0 ht.2.le).trans ?_
    rw [hT, hE, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hlog : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝 1) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.neg
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
      exact neg_pos.2 (Real.log_neg hr.1 hr.2)
  refine (hg.comp hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
  simp only [Function.comp, neg_neg, Real.exp_log hr.1, mul_comm ζ]

/-! ### Theorem 248 (a) -/

lemma n9_t248_a_aux {m : ℕ} (hm0 : 0 < m) {ζ : ℂ} {ψ f : ℂ → ℂ} {L : ℂ}
    (hlim : Tendsto (fun r : ℝ ↦ f (r * ζ)) (𝓝[<] 1) (𝓝 L))
    (hd : n9_decay m (71 / 60) ζ (fun q ↦ 2 * ψ q + f q)) :
    Tendsto (fun r : ℝ ↦ ψ (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * L)) ∧
      n9_decay m (71 / 60) ζ (fun q ↦ ψ q + 1 / 2 * f q) := by
  constructor
  · have h := ((n9_decay_tendsto hm0 (by norm_num) hd).sub hlim).div_const 2
    rw [show (0 - L) / 2 = -(1 / 2) * L by ring] at h
    exact h.congr' (Eventually.of_forall fun r ↦ by ring)
  · have h := n9_decay_half hd
    have e : (fun q ↦ 1 / 2 * (2 * ψ q + f q)) = fun q ↦ ψ q + 1 / 2 * f q := by
      funext q; ring
    rwa [e] at h

/-- **Theorem 248 (a)** (v236), given Lemma P315 (c). Let `m` be odd with `5 ∣ m`,
`gcd(h, m) = 1`, `ζ = e(h/m)`. If `h ≡ ±2 (mod 5)`: `lim_{r→1⁻} ψ₁(rζ) = −½f₁(ζ) =
−(ψ₁)_{[m]}(ζ)` and `ψ₁(ζe^{−t}) + ½f₁(ζe^{−t}) = O(t^{−1/2}e^{−71π²/(60m²t)})`. If
`h ≡ ±1 (mod 5)`: the same for `ψ₀`, `f₀`.

Scope: Lemma P315 (c) of v236 is not formalised; its first two statements enter as the
hypotheses `hP1`, `hP0` in the `O`-form `n9_decay m (71/60) ζ (2ψ_j + f_j)`:
`|2ψ_j(ζe^{−t}) + f_j(ζe^{−t})| ≤ C t^{−1/2}e^{−71π²/(60m²t)}` for `0 < t ≤ t₀` (implied by the
asymptotic equality of the lemma); with these hypotheses the `O`-statements of (a) are
immediate, and the limits use Lemma P314 (b) (`n9_p314_b`). `ψ_j`, `f_j`, `(ψ_j)_{[m]}` are
`n6_c101_psi0`, …, `n6_c101_psi1m` of `MockTheta/N6C101.lean`. The remark on the agreement of the
perturbative expansions to all orders is not stated separately. The hypothesis `5 ∣ m` is only
needed for Lemma P315 itself.

[formalises: v236 Theorem 248 (a, given Lemma P315)] -/
theorem n9_t248_a {m h : ℕ} (hm : Odd m) (_hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hP1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi1 q + n6_c101_f1 q))
    (hP0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q)) :
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f1 ζ)) ∧
      -(1 / 2) * n6_c101_f1 ζ = -n6_c101_psi1m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi1 q + 1 / 2 * n6_c101_f1 q)) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f0 ζ)) ∧
      -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q)) := by
  obtain ⟨-, -, -, -, ⟨hl1, hv1⟩, hl0, hv0⟩ := n9_p314_b hm hh hζ
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := n9_t248_a_aux hm.pos hl1 (hP1 hc)
    exact ⟨h1, by rw [hv1]; ring, h2⟩
  · obtain ⟨h1, h2⟩ := n9_t248_a_aux hm.pos hl0 (hP0 hc)
    exact ⟨h1, by rw [hv0]; ring, h2⟩

/-! ### Theorem 248 (b) -/

/-- **Theorem 248 (b)** (v236), the part at every primitive root of odd order: for odd `m`,
`gcd(h, m) = 1`, `ω = e(h/m)` (whether `5 ∣ m` or not), `F₀(−ω)` and `F₁(−ω)` converge
absolutely with `m`-block ratio `½`, are radially continuous with
`F_j(−ωe^{−t}) = F_j(−ω) + O(t)`, and `F₀(−ω) = 1 + (φ₀)_{[m]}(ω)`,
`F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω)`.

Scope: the unconditional part of (b) only (not the two radial limits at `5 ∣ m`, which are in
`n9_t248_b`). `F₀`, `F₁` are the `tsum`s `n6_c101_F0`, `n6_c101_F1`, whose terms at `−ω` are
`(−ω)^{2n²}/(−ω; (−ω)²)_n` and `(−ω)^{2n²+2n}/(−ω; (−ω)²)_{n+1}`; absolute convergence is
summability of the norms; `O(t)` means `≤ Ct` for `0 < t ≤ t₀`; `(φ₀)_{[m]}`, `(φ₁)_{[m]}` are
`n9_phi0m`, `n9_phi1m`.

[formalises: v236 Theorem 248 (b, reversal identities and radial continuity)] -/
theorem n9_t248_b_root {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ω : ℂ}
    (hω : ω = cexp (2 * π * I * (h / m))) :
    Summable (fun n : ℕ ↦ ‖(-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n‖) ∧
    Summable (fun n : ℕ ↦ ‖(-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1)‖) ∧
    (∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2) / (-ω; (-ω) ^ 2)_(n + m) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n)) ∧
    (∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2 + 2 * (n + m)) / (-ω; (-ω) ^ 2)_(n + m + 1) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1))) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F0 (-(ω * (Real.exp (-t) : ℂ))) - n6_c101_F0 (-ω)‖ ≤ C * t) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F1 (-(ω * (Real.exp (-t) : ℂ))) - n6_c101_F1 (-ω)‖ ≤ C * t) ∧
    n6_c101_F0 (-ω) = 1 + n9_phi0m m ω ∧ n6_c101_F1 (-ω) = ω⁻¹ * n9_phi1m m ω := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ω m :=
    hω ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hr0 : ∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2) / (-ω; (-ω) ^ 2)_(n + m) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n) := fun n ↦ by
    rw [n9_F0_term, n9_F0_term]; exact n9_F0_ratio hprim hm n
  have hr1 : ∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2 + 2 * (n + m)) / (-ω; (-ω) ^ 2)_(n + m + 1) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1)) := fun n ↦ by
    rw [n9_F1_term, n9_F1_term]; exact n9_F1_ratio hprim hm n
  exact ⟨summable_norm_of_block_ratio
      (f := fun n ↦ (-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n) hm0 n9_half_lt hr0,
    summable_norm_of_block_ratio
      (f := fun n ↦ (-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1)) hm0 n9_half_lt hr1,
    hr0, hr1, (n9_rho_to_t (G := fun q ↦ n6_c101_F0 (-q)) (n9_F0_rho hprim hm)).1,
    (n9_rho_to_t (G := fun q ↦ n6_c101_F1 (-q)) (n9_F1_rho hprim hm)).1,
    n9_F0_root hprim hm, n9_F1_root hprim hm⟩

/-- The two radial limits of (b) at `5 ∣ m`, given the decay statements. -/
lemma n9_t248_b_limits {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ω : ℂ}
    (hω : ω = cexp (2 * π * I * (h / m)))
    (hQ0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1))
    (hQ1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q))) :
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi0 (r * ω)) (𝓝[<] 1) (𝓝 (1 - n6_c101_F0 (-ω))) ∧
      1 - n6_c101_F0 (-ω) = -n9_phi0m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi1 (r * ω)) (𝓝[<] 1) (𝓝 (-ω * n6_c101_F1 (-ω))) ∧
      -ω * n6_c101_F1 (-ω) = -n9_phi1m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q))) := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ω m :=
    hω ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hω0 : ω ≠ 0 := hprim.ne_zero hm0.ne'
  have hF0 := (n9_rho_to_t (G := fun q ↦ n6_c101_F0 (-q)) (n9_F0_rho hprim hm)).2
  have hF1 := (n9_rho_to_t (G := fun q ↦ n6_c101_F1 (-q)) (n9_F1_rho hprim hm)).2
  refine ⟨fun hc ↦ ⟨?_, by rw [n9_F0_root hprim hm]; ring, hQ0 hc⟩,
    fun hc ↦ ⟨?_, by rw [n9_F1_root hprim hm]; field_simp, hQ1 hc⟩⟩
  · have h := ((n9_decay_tendsto hm0 (by norm_num) (hQ0 hc)).add_const 1).sub hF0
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun r ↦ by ring)
  · have h := (n9_decay_tendsto hm0 (by norm_num) (hQ1 hc)).sub
      ((n6_c101_ofReal_tendsto ω).mul hF1)
    rw [show (0 : ℂ) - ω * n6_c101_F1 (-ω) = -ω * n6_c101_F1 (-ω) by ring] at h
    exact h.congr' (Eventually.of_forall fun r ↦ by ring)

/-- **Theorem 248 (b)** (v236), given Lemma P315 (c). For odd `m`, `gcd(h, m) = 1`,
`ω = e(h/m)`: `F₀(−ω)`, `F₁(−ω)` converge absolutely with `m`-block ratio `½`,
`F_j(−ωe^{−t}) = F_j(−ω) + O(t)`, `F₀(−ω) = 1 + (φ₀)_{[m]}(ω)`, `F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω)`
(for every odd `m`); and when `5 ∣ m`: if `h ≡ ±1 (mod 5)`, `lim_{r→1⁻} φ₀(rω) = 1 − F₀(−ω) =
−(φ₀)_{[m]}(ω)` with `φ₀(ωe^{−t}) + F₀(−ωe^{−t}) − 1 = O(t^{−1/2}e^{−71π²/(120m²t)})`; if
`h ≡ ±2 (mod 5)`, `lim_{r→1⁻} φ₁(rω) = −ωF₁(−ω) = −(φ₁)_{[m]}(ω)` with
`φ₁(ωe^{−t}) + ωe^{−t}F₁(−ωe^{−t}) = O(t^{−1/2}e^{−71π²/(120m²t)})`.

Scope: the first part is `n9_t248_b_root` (no hypotheses). Lemma P315 (c) of v236 is not
formalised; its third and fourth statements enter as the hypotheses `hQ0`, `hQ1` in the `O`-form
`n9_decay m (71/120) ω (·)` (`≤ C t^{−1/2}e^{−71π²/(120m²t)}` for `0 < t ≤ t₀`), which are the
`O`-statements of (b); the limits are deduced from them and the radial continuity. `φ_j`, `F_j`
are `n6_c101_phi0`, …, `n6_c101_F1`. `5 ∣ m` is only needed for Lemma P315 itself.

[formalises: v236 Theorem 248 (b, given Lemma P315)] -/
theorem n9_t248_b {m h : ℕ} (hm : Odd m) (_hm5 : 5 ∣ m) (hh : h.Coprime m) {ω : ℂ}
    (hω : ω = cexp (2 * π * I * (h / m)))
    (hQ0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1))
    (hQ1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q))) :
    (Summable (fun n : ℕ ↦ ‖(-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n‖) ∧
    Summable (fun n : ℕ ↦ ‖(-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1)‖) ∧
    (∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2) / (-ω; (-ω) ^ 2)_(n + m) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2) / (-ω; (-ω) ^ 2)_n)) ∧
    (∀ n : ℕ, (-ω) ^ (2 * (n + m) ^ 2 + 2 * (n + m)) / (-ω; (-ω) ^ 2)_(n + m + 1) =
      1 / 2 * ((-ω) ^ (2 * n ^ 2 + 2 * n) / (-ω; (-ω) ^ 2)_(n + 1))) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F0 (-(ω * (Real.exp (-t) : ℂ))) - n6_c101_F0 (-ω)‖ ≤ C * t) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F1 (-(ω * (Real.exp (-t) : ℂ))) - n6_c101_F1 (-ω)‖ ≤ C * t) ∧
    n6_c101_F0 (-ω) = 1 + n9_phi0m m ω ∧ n6_c101_F1 (-ω) = ω⁻¹ * n9_phi1m m ω) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi0 (r * ω)) (𝓝[<] 1) (𝓝 (1 - n6_c101_F0 (-ω))) ∧
      1 - n6_c101_F0 (-ω) = -n9_phi0m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi1 (r * ω)) (𝓝[<] 1) (𝓝 (-ω * n6_c101_F1 (-ω))) ∧
      -ω * n6_c101_F1 (-ω) = -n9_phi1m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q))) :=
  ⟨n9_t248_b_root hm hh hω, n9_t248_b_limits hm hh hω hQ0 hQ1⟩

/-- **Theorem 248** (v236), (a) and (b), given Lemma P315 (c): the statements of `n9_t248_a`
and `n9_t248_b` at `ζ = ω = e(h/m)`.

Scope: as in `n9_t248_a` and `n9_t248_b`. The four decay statements of Lemma P315 (c) of v236
(not formalised) are the hypotheses `hP1`, `hP0`, `hQ0`, `hQ1`, in the `O`-form `n9_decay`;
everything else (Lemma P314, the reversal identities, the block ratio `½`, the radial
continuity with `O(t)`) is proved.

[formalises: v236 Theorem 248 (a and b, given Lemma P315)] -/
theorem n9_t248 {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hP1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi1 q + n6_c101_f1 q))
    (hP0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q))
    (hQ0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1))
    (hQ1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q))) :
    ((h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f1 ζ)) ∧
      -(1 / 2) * n6_c101_f1 ζ = -n6_c101_psi1m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi1 q + 1 / 2 * n6_c101_f1 q)) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f0 ζ)) ∧
      -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q))) ∧
    ((Summable (fun n : ℕ ↦ ‖(-ζ) ^ (2 * n ^ 2) / (-ζ; (-ζ) ^ 2)_n‖) ∧
    Summable (fun n : ℕ ↦ ‖(-ζ) ^ (2 * n ^ 2 + 2 * n) / (-ζ; (-ζ) ^ 2)_(n + 1)‖) ∧
    (∀ n : ℕ, (-ζ) ^ (2 * (n + m) ^ 2) / (-ζ; (-ζ) ^ 2)_(n + m) =
      1 / 2 * ((-ζ) ^ (2 * n ^ 2) / (-ζ; (-ζ) ^ 2)_n)) ∧
    (∀ n : ℕ, (-ζ) ^ (2 * (n + m) ^ 2 + 2 * (n + m)) / (-ζ; (-ζ) ^ 2)_(n + m + 1) =
      1 / 2 * ((-ζ) ^ (2 * n ^ 2 + 2 * n) / (-ζ; (-ζ) ^ 2)_(n + 1))) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - n6_c101_F0 (-ζ)‖ ≤ C * t) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ))) - n6_c101_F1 (-ζ)‖ ≤ C * t) ∧
    n6_c101_F0 (-ζ) = 1 + n9_phi0m m ζ ∧ n6_c101_F1 (-ζ) = ζ⁻¹ * n9_phi1m m ζ) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi0 (r * ζ)) (𝓝[<] 1) (𝓝 (1 - n6_c101_F0 (-ζ))) ∧
      1 - n6_c101_F0 (-ζ) = -n9_phi0m m ζ ∧
      n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-ζ * n6_c101_F1 (-ζ))) ∧
      -ζ * n6_c101_F1 (-ζ) = -n9_phi1m m ζ ∧
      n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q)))) :=
  ⟨n9_t248_a hm hm5 hh hζ hP1 hP0, n9_t248_b hm hm5 hh hζ hQ0 hQ1⟩

end MockTheta.N9

end
