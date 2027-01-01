module

public import MockTheta.N11P315
public import MockTheta.N9T258
public import MockTheta.N12C101
import Mathlib.Tactic

/-!
# v236 Theorem 248 and Corollary 101, v233 Theorem 244 (bounded cases), without hypotheses

`N9.n9_t248` and `N12.n12_c101` take the decay statements of Lemma P315 (c) of v236 as
hypotheses. They are proved in `MockTheta/N11P315.lean` (`n11_decay_psi1`, `n11_decay_psi0`,
`n11_decay_phi0`, `n11_decay_phi1`), so here:

* `n11_t248_a`, `n11_t248_b`, `n11_t248`: Theorem 248 of v236;
* `n11_c101_b`, `n11_c101`: Corollary 101 of v236;
* `n11_t244_bdd`: `ψ₁` resp. `ψ₀` is bounded on the radius at `ζ = e(h/m)` when `5 ∣ m` and
  `h ≡ ±2` resp. `±1 (mod 5)` (from Theorem 244 of v233; `n11_psi0_bdd` is the hypothesis
  `N9.n9_t249_psi0_bdd` of Theorem 249 of v237).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N11

open MockTheta.N6 MockTheta.N9 MockTheta.N12

/-- A function with the decay `n9_decay` (`κ > 0`) is `O(t^N)` on the radius for every `N`. -/
lemma n11_all_orders {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) {ζ : ℂ} {g : ℂ → ℂ}
    (h : n9_decay m κ ζ g) (N : ℕ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ N := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = κ * π ^ 2 / m ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨|C| * ((N + 1).factorial / a ^ (N + 1)), min t₀ 1, lt_min ht₀ one_pos,
    fun t ht htt ↦ ?_⟩
  have h1 := hb t ht (htt.trans (min_le_left _ _))
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have hx : κ * π ^ 2 / (m ^ 2 * t) = a / t := by rw [ha]; field_simp
  rw [hx] at h1
  have he : Real.exp (-(a / t)) ≤ (N + 1).factorial / a ^ (N + 1) * t ^ (N + 1) := by
    have h2 := Real.pow_div_factorial_le_exp (x := a / t) (by positivity) (N + 1)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow]; field_simp
  have hs : t ^ (-(1 / 2 : ℝ)) * t ≤ 1 := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have h3 : √t * √t = t := Real.mul_self_sqrt ht.le
    have h4 : 0 < √t := Real.sqrt_pos.2 ht
    have h5 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
    rw [inv_mul_le_iff₀ h4]; nlinarith
  have hK : 0 ≤ |C| * ((N + 1).factorial / a ^ (N + 1)) * t ^ N := by positivity
  calc ‖g (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a / t)) := h1
    _ ≤ |C| * t ^ (-(1 / 2 : ℝ)) * ((N + 1).factorial / a ^ (N + 1) * t ^ (N + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) he
        (Real.exp_nonneg _) (by positivity)
    _ = |C| * ((N + 1).factorial / a ^ (N + 1)) * t ^ N * (t ^ (-(1 / 2 : ℝ)) * t) := by ring
    _ ≤ |C| * ((N + 1).factorial / a ^ (N + 1)) * t ^ N * 1 := by gcongr
    _ = _ := by ring

/-- A radial limit gives boundedness on the radius. -/
lemma n11_bdd_of_tendsto {g : ℂ → ℂ} {ζ L : ℂ}
    (hL : Tendsto (fun r : ℝ ↦ g (r * ζ)) (𝓝[<] 1) (𝓝 L)) :
    ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖g (ζ * cexp (-(t : ℂ)))‖ ≤ C := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
        (Real.continuous_exp.comp continuous_neg).tendsto 0
      rw [neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have h2 := (hL.comp h1).norm
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖g ((Real.exp (-t) : ℝ) * ζ)‖ < ‖L‖ + 1 :=
    h2.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨t₁, ht₁, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  refine ⟨‖L‖ + 1, t₁ / 2, half_pos ht₁, fun t ht htt ↦ ?_⟩
  have h5 : ‖g ((Real.exp (-t) : ℝ) * ζ)‖ < ‖L‖ + 1 :=
    h4 ⟨ht, by have : (0 : ℝ) < t₁ := ht₁; linarith⟩
  have e : ζ * cexp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) * ζ := by push_cast; ring
  rw [e]; exact h5.le

/-! ### Theorem 248 -/

/-- **Theorem 248 (a)** (v236). Let `m` be odd with `5 ∣ m`, `gcd(h, m) = 1`, `ζ = e(h/m)`. If
`h ≡ ±2 (mod 5)`: `lim_{r→1⁻} ψ₁(rζ) = −½f₁(ζ) = −(ψ₁)_{[m]}(ζ)` and
`ψ₁(ζe^{−t}) + ½f₁(ζe^{−t}) = O(t^{−1/2}e^{−71π²/(60m²t)})`; in particular the two terms agree
to all orders in `t`. If `h ≡ ±1 (mod 5)`: the same for `ψ₀`, `f₀`.

Scope: no hypotheses beyond those of the text: Lemma P315 (c) of v236 is `n11_p315_c`
(`n11_decay_psi1`, `n11_decay_psi0`). `O(·)` is `N9.n9_decay`: a bound
`≤ C t^{−1/2}e^{−71π²/(60m²t)}` for `0 < t ≤ t₀`. "Agrees to all orders in `t`" is stated as:
for every `N` the sum `ψ_j(ζe^{−t}) + ½f_j(ζe^{−t})` is `O(t^N)`. `ψ_j`, `f_j`, `(ψ_j)_{[m]}` are
`n6_c101_psi0`, …, `n6_c101_psi1m` of `MockTheta/N6C101.lean`.

[formalises: v236 Theorem 248 (a)] -/
theorem n11_t248_a {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f1 ζ)) ∧
      -(1 / 2) * n6_c101_f1 ζ = -n6_c101_psi1m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi1 q + 1 / 2 * n6_c101_f1 q) ∧
      ∀ N : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) +
          1 / 2 * n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ N) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f0 ζ)) ∧
      -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q) ∧
      ∀ N : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) +
          1 / 2 * n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ N) := by
  obtain ⟨h1, h0⟩ := n9_t248_a hm hm5 hh hζ (n11_decay_psi1 hm hm5 hh hζ)
    (n11_decay_psi0 hm hm5 hh hζ)
  exact ⟨fun hc ↦ ⟨(h1 hc).1, (h1 hc).2.1, (h1 hc).2.2,
      n11_all_orders hm.pos (by norm_num) (h1 hc).2.2⟩,
    fun hc ↦ ⟨(h0 hc).1, (h0 hc).2.1, (h0 hc).2.2,
      n11_all_orders hm.pos (by norm_num) (h0 hc).2.2⟩⟩

/-- **Theorem 248 (b)** (v236). For odd `m`, `gcd(h, m) = 1`, `ω = e(h/m)`: `F₀(−ω)`, `F₁(−ω)`
converge absolutely with `m`-block ratio `½`, `F_j(−ωe^{−t}) = F_j(−ω) + O(t)`,
`F₀(−ω) = 1 + (φ₀)_{[m]}(ω)`, `F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω)`; and when `5 ∣ m`: if `h ≡ ±1 (mod 5)`,
`lim_{r→1⁻} φ₀(rω) = 1 − F₀(−ω) = −(φ₀)_{[m]}(ω)` with
`φ₀(ωe^{−t}) + F₀(−ωe^{−t}) − 1 = O(t^{−1/2}e^{−71π²/(120m²t)})`; if `h ≡ ±2 (mod 5)`,
`lim_{r→1⁻} φ₁(rω) = −ωF₁(−ω) = −(φ₁)_{[m]}(ω)` with
`φ₁(ωe^{−t}) + ωe^{−t}F₁(−ωe^{−t}) = O(t^{−1/2}e^{−71π²/(120m²t)})`.

Scope: no hypotheses beyond those of the text: Lemma P315 (c) of v236 is `n11_p315_c`
(`n11_decay_phi0`, `n11_decay_phi1`). The first part (every odd `m`) is `N9.n9_t248_b_root` and
is stated first; the second part is under `5 ∣ m`. `O(·)` is `N9.n9_decay` resp. `≤ C t` for
`0 < t ≤ t₀`; absolute convergence is summability of the norms of the terms of `F_j(−ω)`;
`(φ_j)_{[m]}` are `n9_phi0m`, `n9_phi1m`.

[formalises: v236 Theorem 248 (b)] -/
theorem n11_t248_b {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ω : ℂ}
    (hω : ω = cexp (2 * π * I * (h / m))) :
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
    (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi0 (r * ω)) (𝓝[<] 1) (𝓝 (1 - n6_c101_F0 (-ω))) ∧
      1 - n6_c101_F0 (-ω) = -n9_phi0m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_phi1 (r * ω)) (𝓝[<] 1) (𝓝 (-ω * n6_c101_F1 (-ω))) ∧
      -ω * n6_c101_F1 (-ω) = -n9_phi1m m ω ∧
      n9_decay m (71 / 120) ω (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q)))) :=
  ⟨n9_t248_b_root hm hh hω, fun hm5 ↦ (n9_t248_b hm hm5 hh hω
    (n11_decay_phi0 hm hm5 hh hω) (n11_decay_phi1 hm hm5 hh hω)).2⟩

/-- **Theorem 248** (v236), (a) and (b): the statements of `n11_t248_a` and `n11_t248_b` at
`ζ = ω = e(h/m)`, `m` odd, `5 ∣ m`, `gcd(h, m) = 1`.

Scope: as in `n11_t248_a` and `n11_t248_b`; no hypotheses beyond those of the text (Lemma P314
is `N9.n9_p314_b`, Lemma P315 (c) is `n11_p315_c`). The part of (b) that the text states for
every odd `m` is `n11_t248_b`, which does not assume `5 ∣ m`.

[formalises: v236 Theorem 248] -/
theorem n11_t248 {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ((h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f1 ζ)) ∧
      -(1 / 2) * n6_c101_f1 ζ = -n6_c101_psi1m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi1 q + 1 / 2 * n6_c101_f1 q) ∧
      ∀ N : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) +
          1 / 2 * n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ N) ∧
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-(1 / 2) * n6_c101_f0 ζ)) ∧
      -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ ∧
      n9_decay m (71 / 60) ζ (fun q ↦ n6_c101_psi0 q + 1 / 2 * n6_c101_f0 q) ∧
      ∀ N : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) +
          1 / 2 * n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * t ^ N)) ∧
    (    (Summable (fun n : ℕ ↦ ‖(-ζ) ^ (2 * n ^ 2) / (-ζ; (-ζ) ^ 2)_n‖) ∧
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
  ⟨n11_t248_a hm hm5 hh hζ, n9_t248_b hm hm5 hh hζ
    (n11_decay_phi0 hm hm5 hh hζ) (n11_decay_phi1 hm hm5 hh hζ)⟩

/-! ### Corollary 101 -/

/-- **Corollary 101 (b)** (v236): for `5 | m`, `ζ = e(h/m)`, `ω = ζ²`: if `h ≡ ±1 (mod 5)`,
`F₀(rω) → 1 − (ψ₀)_{[m]}(ζ) = 1 − φ₀(−ω)` and `χ₀(rω) → 2 − 3(ψ₀)_{[m]}(ζ) = 2 − 3φ₀(−ω)`; if
`h ≡ ±2 (mod 5)`, `F₁(rω) → −ζ⁻¹(ψ₁)_{[m]}(ζ) = ω⁻¹φ₁(−ω)` and
`χ₁(rω) → −3ζ⁻¹(ψ₁)_{[m]}(ζ) = 3ω⁻¹φ₁(−ω)`, as `r → 1⁻`.

Scope: no hypotheses beyond those of the text: Watson's relations are `N12.n12_watson_W0`, …
and Lemma P315 (c) of v236 is `n11_p315_c`. The classes are stated through `h` (the text's
`k ≡ ±2` resp. `k ≡ ±1 (mod 5)` for `ω = e(k/m)`, `k ≡ 2h`). `χ₀`, `χ₁` are `n6_c101_chi0`,
`n6_c101_chi1`.

[formalises: v236 Corollary 101 (b)] -/
theorem n11_c101_b {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_F0 (r * ζ ^ 2)) (𝓝[<] 1) (𝓝 (1 - n6_c101_psi0m m ζ)) ∧
      1 - n6_c101_psi0m m ζ = 1 - n6_c101_phi0 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi0 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * n6_c101_psi0m m ζ)) ∧
      2 - 3 * n6_c101_psi0m m ζ = 2 - 3 * n6_c101_phi0 (-ζ ^ 2)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_F1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -ζ⁻¹ * n6_c101_psi1m m ζ = (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2)) :=
  n12_c101_b hm hm5 hh hζ (n11_decay_psi0 hm hm5 hh hζ) (n11_decay_psi1 hm hm5 hh hζ)

/-- **Corollary 101** (v236), (a) and (b): at every primitive root of unity `ζ = e(h/m)` of odd
order `m`, `φ₀(−ζ²)` and `φ₁(−ζ²)` terminate at `n = (m − 1)/2`, `φ₀(−ζ²) = ½f₀(ζ) =
(ψ₀)_{[m]}(ζ)`, `φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ)`; and for `5 ∣ m` the four radial limits
of `F₀`, `χ₀` (`h ≡ ±1 (mod 5)`) and `F₁`, `χ₁` (`h ≡ ±2 (mod 5)`) at `ω = ζ²` of `n11_c101_b`.

Scope: as in `N12.n12_c101_a` and `n11_c101_b`; no hypotheses beyond those of the text. The
termination is stated as `φ_j(−ζ²) = zf_phi_j m (ζ²)`, the finite sums over `n ≤ (m − 1)/2`. The
bound `|G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(60m²t)}` in the proof of the text is false
(`N9.n9_rr_hG_false`) and is replaced by `Ce^{π²/(5m²t)}` in the proof; the statement is
not affected.

[formalises: v236 Corollary 101] -/
theorem n11_c101 {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ) ∧
    (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_F0 (r * ζ ^ 2)) (𝓝[<] 1) (𝓝 (1 - n6_c101_psi0m m ζ)) ∧
      1 - n6_c101_psi0m m ζ = 1 - n6_c101_phi0 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi0 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * n6_c101_psi0m m ζ)) ∧
      2 - 3 * n6_c101_psi0m m ζ = 2 - 3 * n6_c101_phi0 (-ζ ^ 2)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_F1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -ζ⁻¹ * n6_c101_psi1m m ζ = (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2))) :=
  ⟨n12_c101_a hm hh hζ, fun hm5 ↦ n11_c101_b hm hm5 hh hζ⟩

/-! ### Theorem 244 of v233: the bounded cases -/

/-- `ψ₀` is bounded on the radius at `ζ = e(h/m)`, `5 ∣ m`, `h ≡ ±1 (mod 5)`: the hypothesis
`N9.n9_t249_psi0_bdd` of Theorem 249 of v237. -/
theorem n11_psi0_bdd {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) (h1 : h % 5 = 1 ∨ h % 5 = 4) :
    n9_t249_psi0_bdd ζ :=
  n9_t249_psi0_bdd_of_decay hm hm5 hh hζ h1 (n11_decay_psi0 hm hm5 hh hζ h1)

/-- **Theorem 244** (v233), the bounded cases: for odd `m` with `5 ∣ m`, `gcd(h, m) = 1`,
`ζ = e(h/m)`, `ψ₁` is bounded on the radius at `ζ` if `h ≡ ±2 (mod 5)`, and `ψ₀` is bounded on
the radius at `ζ` if `h ≡ ±1 (mod 5)`.

Scope: only the two "if" directions of the last sentence of the theorem. The asymptotic
`Ψ̃(x) = E(t)ϱ(γ)(1, 0)ᵀ + O(1)`, the table of §0 and the "only if" directions (growth in all
other cases) are not formalised. Bounded on the radius means `|ψ_j(ζe^{−t})| ≤ C` for
`0 < t ≤ t₁`. The proof is not the one of v233 (Lemmas P306, P307, Theorems 16, 17 of v24): it
goes through Lemma P315 (c) of v236 (`n11_p315_c`) and Theorem 248 (a), which give the limits
`ψ_j(rζ) → −(ψ_j)_{[m]}(ζ)`.

The whole theorem (asymptotic, table and both equivalences) is `MockTheta.N15.n15_t244`
(`MockTheta/N15T244.lean`), which carries the tag. -/
theorem n11_t244_bdd {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖n6_c101_psi1 (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
    (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖n6_c101_psi0 (ζ * cexp (-(t : ℂ)))‖ ≤ C) :=
  ⟨fun hc ↦ n11_bdd_of_tendsto ((n11_t248_a hm hm5 hh hζ).1 hc).1,
    fun hc ↦ n11_bdd_of_tendsto ((n11_t248_a hm hm5 hh hζ).2 hc).1⟩

end MockTheta.N11
