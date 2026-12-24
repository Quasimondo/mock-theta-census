module

public import MockTheta.N74BT165
import Mathlib.Tactic

/-!
# v171 Corollary 38: the exponent `1/24` and the constants at `q = −1`

(i) From the two bounds of Theorem 165 and the non-zero limit: where `Ξ_{d,e}(ζ) ≠ 0`,
`t·log|𝔉(d, e)| → π²/(6N²)`. (ii) At `ζ = −1`: `Ξ_{d,e}(−1) = 1 − (ε_d + ε_e)r − ε_dε_e r²`
(`n74_b_Xi_neg_one`), which is `−4r, 2 + 2r, −4r, 0, 2 + 2r, −4r` for
`(d, e) = (0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (4, 4)` (d1151, d1176, d1201, d1243, d1268,
d1328), and the ratios to `𝔉(0, 0)` tend to `−1/2, 1/2, 0, −1/4, 1/4`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- `𝔉(d, e)` at `q = ζe^{−t}`, `d = 2k`, `e = 2l`. -/
def n74_b_Fde (ζ : ℂ) (t : ℝ) (k l : ℕ) : ℂ := n74_b_f ζ t 1 1 2 (-1) 2 (2 * k) (2 * l) 1 1

/-- Corollary 38 (i). -/
lemma n74_b_C38i {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k l : ℕ)
    (hΞ : n74_b_Xi (2 * M) ζ k l ≠ 0) :
    Tendsto (fun t ↦ t * Real.log ‖n74_b_Fde ζ t k l‖) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 6 / ((2 * M : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨⟨c₀, hc₀, hlow⟩, ⟨C, hC, hup⟩, hlim⟩ := n74_b_theorem165 hζ hM k l
  set L := (n74_b_xo (2 * M) : ℂ) ^ (k + l) * n74_b_Xi (2 * M) ζ k l
  have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Real.exp_pos _).ne')) hΞ
  have hLp : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hev1 := (tendsto_order.1 hlim.norm).1 (‖L‖ / 2) (by linarith)
  have hK : ∀ t : ℝ, π ^ 2 / 6 / (((2 * M : ℕ) : ℝ) ^ 2 * t) =
      π ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2 * t) := fun t ↦ by rw [div_div, mul_assoc]
  refine n74_b_tlog (c₁ := ‖L‖ / 2 * c₀) (C₂ := C) (by positivity) hC
    (by have : 0 < 2 * M := by omega
        positivity) ?_ ?_
  · filter_upwards [hev1, hlow, self_mem_nhdsWithin] with t h hl ht
    have ht' : (0 : ℝ) < t := ht
    have hE : 0 < ‖n74_b_E2 M ζ t 2 (-1) 2‖ := lt_of_lt_of_le (by positivity) hl
    rw [norm_div, lt_div_iff₀ hE] at h
    rw [hK]
    have := mul_le_mul_of_nonneg_left hl (show 0 ≤ ‖L‖ / 2 by positivity)
    simp only [n74_b_Fde]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
    rw [hK]; exact hup t ht ht'.2.le

lemma n74_b_sqrt2_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The six constants at `ζ = −1`, `r = 1 + √2`. -/
lemma n74_b_Xi_six :
    n74_b_Xi 2 (-1) 0 0 = -4 * ((1 + √2 : ℝ) : ℂ) ∧
    n74_b_Xi 2 (-1) 0 1 = 2 + 2 * ((1 + √2 : ℝ) : ℂ) ∧
    n74_b_Xi 2 (-1) 0 2 = -4 * ((1 + √2 : ℝ) : ℂ) ∧
    n74_b_Xi 2 (-1) 1 1 = 0 ∧
    n74_b_Xi 2 (-1) 1 2 = 2 + 2 * ((1 + √2 : ℝ) : ℂ) ∧
    n74_b_Xi 2 (-1) 2 2 = -4 * ((1 + √2 : ℝ) : ℂ) := by
  have h := n74_b_sqrt2_sq
  simp only [n74_b_Xi_neg_one]
  push_cast
  have h3 : ((√2 : ℝ) : ℂ) ^ 3 = 2 * ((√2 : ℝ) : ℂ) := by
    rw [pow_succ, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ring_nf; try simp only [h, h3]; try ring)

/-- The ratio of the limits `L_{k,l}/L_{0,0}` at `ζ = −1`. -/
lemma n74_b_ratio (k l : ℕ) :
    ((n74_b_xo 2 : ℂ) ^ (k + l) * n74_b_Xi 2 (-1) k l) /
      ((n74_b_xo 2 : ℂ) ^ (0 + 0) * n74_b_Xi 2 (-1) 0 0) =
      ((√2 : ℝ) : ℂ)⁻¹ ^ (k + l) * n74_b_Xi 2 (-1) k l / (-4 * ((1 + √2 : ℝ) : ℂ)) := by
  rw [n74_b_Xi_six.1, n74_b_xo_two]; push_cast; ring

/-- The five real ratios, `s = √2`. -/
lemma n74_b_real_ratios :
    (√2)⁻¹ ^ (0 + 1) * (2 + 2 * (1 + √2)) / ((√2)⁻¹ ^ (0 + 0) * (-4 * (1 + √2))) = -1 / 2 ∧
    (√2)⁻¹ ^ (0 + 2) * (-4 * (1 + √2)) / ((√2)⁻¹ ^ (0 + 0) * (-4 * (1 + √2))) = 1 / 2 ∧
    (√2)⁻¹ ^ (1 + 2) * (2 + 2 * (1 + √2)) / ((√2)⁻¹ ^ (0 + 0) * (-4 * (1 + √2))) = -1 / 4 ∧
    (√2)⁻¹ ^ (2 + 2) * (-4 * (1 + √2)) / ((√2)⁻¹ ^ (0 + 0) * (-4 * (1 + √2))) = 1 / 4 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  have h4 : √2 ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have hr : 0 < 1 + √2 := by positivity
  have hs0 : √2 ≠ 0 := hs.ne'
  have hr0 : 1 + √2 ≠ 0 := hr.ne'
  have h5 : √2 ^ 5 = 4 * √2 := by rw [pow_succ, h4]
  have hinv : (√2)⁻¹ = √2 / 2 := by
    field_simp; nlinarith [h2]
  rw [hinv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [div_eq_iff (by positivity)] <;> ring_nf <;>
    simp only [h2, h3, h4, h5] <;> ring_nf

/-- **v171 Corollary 38.** (i) Where `Ξ_{d,e}(ζ) ≠ 0` (`ζ` a primitive root of unity of even
order `N`), `t·log|𝔉(d, e)| → π²/(6N²)`. (ii) At `ζ = −1`, with `r = 1 + √2` and
`ε_d = (−1)^{d/2}`: `Ξ_{d,e} = 1 − (ε_d + ε_e)r − ε_dε_e r²`, which is
`−4r, 2 + 2r, −4r, 0, 2 + 2r, −4r` for `𝔉(d, e)` = d1151, d1176, d1201, d1243, d1268, d1328
(`(d, e) = (0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (4, 4)`); so at `q = −1`
`d1176/d1151 → −1/2`, `d1201/d1151 → 1/2`, `d1243/d1151 → 0`, `d1268/d1151 → −1/4`,
`d1328/d1151 → 1/4`, and the exponent `1/24` (`t·log|f| → π²/24`) holds for the five functions
other than d1243.

Scope: `𝔉(d, e)` is `n74_b_Fde ζ t (d/2) (e/2)` (Theorem 165 file), `Ξ_{d,e}` is `n74_b_Xi`;
the census names are those of the text (`d1151 = 𝔉(0, 0)`, ...); "the exponent `1/24`" is
stated as the limit `π²/24` of `t·log|f|` at `q = −e^{−t}`.
[formalises: v171 Corollary 38] -/
theorem n74_b_corollary38 :
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ k l : ℕ,
      n74_b_Xi (2 * M) ζ k l ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n74_b_Fde ζ t k l‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / 6 / ((2 * M : ℕ) : ℝ) ^ 2))) ∧
    (∀ k l : ℕ, n74_b_Xi 2 (-1) k l = 1 - (((-1) ^ k + (-1) ^ l : ℂ)) * ((1 + √2 : ℝ) : ℂ) -
      (-1) ^ k * (-1) ^ l * ((1 + √2 : ℝ) : ℂ) ^ 2) ∧
    (n74_b_Xi 2 (-1) 0 0 = -4 * ((1 + √2 : ℝ) : ℂ) ∧
      n74_b_Xi 2 (-1) 0 1 = 2 + 2 * ((1 + √2 : ℝ) : ℂ) ∧
      n74_b_Xi 2 (-1) 0 2 = -4 * ((1 + √2 : ℝ) : ℂ) ∧ n74_b_Xi 2 (-1) 1 1 = 0 ∧
      n74_b_Xi 2 (-1) 1 2 = 2 + 2 * ((1 + √2 : ℝ) : ℂ) ∧
      n74_b_Xi 2 (-1) 2 2 = -4 * ((1 + √2 : ℝ) : ℂ)) ∧
    Tendsto (fun t ↦ n74_b_Fde (-1) t 0 1 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
    Tendsto (fun t ↦ n74_b_Fde (-1) t 0 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun t ↦ n74_b_Fde (-1) t 1 1 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ n74_b_Fde (-1) t 1 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 4)) ∧
    Tendsto (fun t ↦ n74_b_Fde (-1) t 2 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    (∀ kl ∈ ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} : Finset (ℕ × ℕ)),
      Tendsto (fun t ↦ t * Real.log ‖n74_b_Fde (-1) t kl.1 kl.2‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / 24))) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
    simpa using IsPrimitiveRoot.neg_one 0 (by norm_num)
  obtain ⟨x00, x01, x02, x11, x12, x22⟩ := n74_b_Xi_six
  have h := n74_b_sqrt2_sq
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hr : (((1 + √2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + √2 by positivity).ne'
  have h00 : n74_b_Xi 2 (-1) 0 0 ≠ 0 := by rw [x00]; exact mul_ne_zero (by norm_num) hr
  -- the limits of the ratios
  have hrat : ∀ k l : ℕ, Tendsto (fun t ↦ n74_b_Fde (-1) t k l / n74_b_Fde (-1) t 0 0) (𝓝[>] 0)
      (𝓝 (((n74_b_xo 2 : ℂ) ^ (k + l) * n74_b_Xi 2 (-1) k l) /
        ((n74_b_xo 2 : ℂ) ^ (0 + 0) * n74_b_Xi 2 (-1) 0 0))) := by
    intro k l
    have hk := (n74_b_theorem165 hζ one_pos k l).2.2
    have h0 := (n74_b_theorem165 hζ one_pos 0 0).2.2
    have hne : ((n74_b_xo 2 : ℂ) ^ (0 + 0) * n74_b_Xi 2 (-1) 0 0) ≠ 0 := by simpa using h00
    have := hk.div h0 hne
    have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), n74_b_E2 1 (-1) t 2 (-1) 2 ≠ 0 := by
      obtain ⟨c₀, hc₀, hlow⟩ := (n74_b_theorem165 hζ one_pos 0 0).1
      filter_upwards [hlow, self_mem_nhdsWithin] with t hl ht
      have ht' : (0 : ℝ) < t := ht
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hl)
    refine this.congr' ?_
    filter_upwards [hE] with t ht
    simp only [Pi.div_apply, n74_b_Fde]
    field_simp
  have hsx : (n74_b_xo 2 : ℂ) = ((√2 : ℝ) : ℂ)⁻¹ := by rw [n74_b_xo_two]; push_cast; rfl
  refine ⟨fun hζ' hM k l hΞ ↦ n74_b_C38i hζ' hM k l hΞ, fun k l ↦ n74_b_Xi_neg_one k l,
    ⟨x00, x01, x02, x11, x12, x22⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hrat 0 1 using 2
    rw [x01, x00, n74_b_xo_two]
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← n74_b_real_ratios.1]
    push_cast; ring
  · convert hrat 0 2 using 2
    rw [x02, x00, n74_b_xo_two]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← n74_b_real_ratios.2.1]
    push_cast; ring
  · convert hrat 1 1 using 2
    rw [x11]; simp
  · convert hrat 1 2 using 2
    rw [x12, x00, n74_b_xo_two]
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, ← n74_b_real_ratios.2.2.1]
    push_cast; ring
  · convert hrat 2 2 using 2
    rw [x22, x00, n74_b_xo_two]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← n74_b_real_ratios.2.2.2]
    push_cast; ring
  · intro kl hkl
    have h24 : π ^ 2 / 6 / ((2 * 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 24 := by norm_num; ring
    rw [← h24]
    refine n74_b_C38i hζ one_pos kl.1 kl.2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkl
    rcases hkl with rfl | rfl | rfl | rfl | rfl
    · exact h00
    · rw [x01]; intro h'
      have : (0 : ℝ) < 2 + 2 * (1 + √2) := by positivity
      exact this.ne' (by exact_mod_cast h')
    · rw [x02]; exact mul_ne_zero (by norm_num) hr
    · rw [x12]; intro h'
      have : (0 : ℝ) < 2 + 2 * (1 + √2) := by positivity
      exact this.ne' (by exact_mod_cast h')
    · rw [x22]; exact mul_ne_zero (by norm_num) hr

end MockTheta.N74
