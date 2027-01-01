module

public import MockTheta.N36Defs
public import QSeries.Indefinite.ShadowModesEight
public import QSeries.Indefinite.ThetaHolDiff
public import QSeries.Indefinite.ThetaLaws
import Mathlib.Tactic

/-!
# The eight shift constants of `n36_W` agree

`docs/addendum-v245.md` §3 (valence step of v245 Theorem 265). Suppose that
`W_u((gτ + j)/8) = K_j·S(τ)·W_u((τ + j)/8)` for `j < 8`, and that every dissection component
`V_s = n36_V u ε s` is a holomorphic function plus `θ₄(τ)⁸` times the part of the shadow series
`Σ_n H5Term w₀ (τ/8) n` with `40 ∣ 5s + ε + (5n + w₀)²`. Then all `K_j` agree, and
`V_r(gτ) = K_0·S(τ)·V_r(τ)` for every `r < 8`.

* `n36_W_dissect`: the inverse dissection `W_u((τ + j)/8) = Σ_{s<8} e(jα_s)·V_s(τ)`;
* `n36_V_shift`: `V_r(gτ) = S(τ)·Σ_{s<8} K̂(s − r)·V_s(τ)` with
  `K̂(t) = (1/8)·Σ_{j<8} K_j e(jt/8)` (`n36_Khat`);
* `n36_modes_vanish`: for a component `r'` without shadow, `H5_modes_eight` forces
  `Σ_s K̂(s − r')·[40 ∣ 5s + ε + (5n + w₀)²] = 0` for all `n`;
* **`n36_modes`**: in the two cases `(u, ε, w₀) = (2, 1, 3)` (`φ₁₀`) and `(4, −1, 1)` (`ψ₁₀`)
  the shadow-free components (`{0, 1, 2, 4, 5}`, resp. `{2, 3, 4, 6, 7}`) and the shadowed
  classes (`{3, 6, 7}`, resp. `{0, 1, 5}`) give `K̂(t) = 0` for `8 ∤ t`,
  hence the claim (`K_0 = Σ_t K̂(t)`).
-/

@[expose] public section

noncomputable section

open Complex QSeries.Indefinite QSeries.Modular
open scoped Real

namespace MockTheta.N36

/-- `K̂(t) = (1/8)·Σ_{j<8} K_j·e(jt/8)`. -/
def n36_Khat (K : ℕ → ℂ) (t : ℤ) : ℂ :=
  (1 / 8) * ∑ j ∈ Finset.range 8, K j * cexp (2 * π * I * j * t / 8)

/-- `Σ_{s<8} e(ds/8) = 8·[8 ∣ d]`. -/
theorem n36_orth (d : ℤ) :
    ∑ s ∈ Finset.range 8, cexp (2 * π * I * d * s / 8) = if (8 : ℤ) ∣ d then 8 else 0 := by
  have hpow : ∀ s : ℕ, cexp (2 * π * I * d * s / 8) = cexp (2 * π * I * d / 8) ^ s := by
    intro s
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : cexp (2 * π * I * (8 * (m : ℂ)) / 8) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by ring⟩
    push_cast
    simp [this]
  · have hz : cexp (2 * π * I * d / 8) ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      apply h
      refine ⟨m, ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have : (d : ℂ) = 8 * m := by
        apply mul_left_cancel₀ h2
        linear_combination 8 * hm
      exact_mod_cast this
    rw [geom_sum_eq hz]
    have : cexp (2 * π * I * d / 8) ^ 8 = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨d, by push_cast; ring⟩
    simp [this]

/-- The inverse dissection: `W_u((τ + j)/8) = Σ_{s<8} e(jα_s)·V_s(τ)` for `j < 8`. -/
theorem n36_W_dissect (u ε : ℤ) (τ : ℂ) {j : ℕ} (hj : j < 8) :
    n36_W u ((τ + j) / 8) =
      ∑ s ∈ Finset.range 8, cexp (2 * π * I * j * n36_α ε s) * n36_V u ε s τ := by
  simp only [n36_V, n36_avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ j' ∈ Finset.range 8, ∑ s ∈ Finset.range 8, cexp (2 * π * I * j * n36_α ε s) *
      (1 / 8 * (cexp (-(2 * π * I * j' * n36_α ε s)) * n36_W u ((τ + j') / 8))) =
      if j = j' then n36_W u ((τ + j') / 8) else 0 := by
    intro j' hj'
    have hj'8 := Finset.mem_range.1 hj'
    have e : ∀ s : ℕ, cexp (2 * π * I * j * n36_α ε s) *
        (1 / 8 * (cexp (-(2 * π * I * j' * n36_α ε s)) * n36_W u ((τ + j') / 8))) =
        (1 / 8 * n36_W u ((τ + j') / 8) * cexp (2 * π * I * ((j : ℂ) - j') * ε / 40)) *
          cexp (2 * π * I * (((j : ℤ) - j' : ℤ) : ℂ) * s / 8) := by
      intro s
      calc _ = 1 / 8 * n36_W u ((τ + j') / 8) *
            (cexp (2 * π * I * j * n36_α ε s) * cexp (-(2 * π * I * j' * n36_α ε s))) := by
            ring
        _ = 1 / 8 * n36_W u ((τ + j') / 8) *
            (cexp (2 * π * I * ((j : ℂ) - j') * ε / 40) *
              cexp (2 * π * I * (((j : ℤ) - j' : ℤ) : ℂ) * s / 8)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            simp only [n36_α]
            push_cast
            ring
        _ = _ := by ring
    simp_rw [e]
    rw [← Finset.mul_sum, n36_orth]
    split_ifs with h1 h2 h2
    · subst h2; simp; ring
    · exact absurd (by omega) h2
    · exact absurd (by omega) h1
    · simp
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
  simp [Finset.mem_range.2 hj]

/-- `e(−jα_r)·e(jα_s) = e(j(s − r)/8)`. -/
theorem n36_exp_diff (ε : ℤ) (j r s : ℕ) :
    cexp (-(2 * π * I * j * n36_α ε r)) * cexp (2 * π * I * j * n36_α ε s) =
      cexp (2 * π * I * j * (((s : ℤ) - r : ℤ) : ℂ) / 8) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [n36_α]
  push_cast
  ring

/-- `V_r(gτ) = S(τ)·Σ_{s<8} K̂(s − r)·V_s(τ)` if `W_u((gτ + j)/8) = K_j S(τ) W_u((τ + j)/8)`. -/
theorem n36_V_shift (u ε : ℤ) (g S : ℂ → ℂ) (K : ℕ → ℂ)
    (hK : ∀ j : ℕ, j < 8 → ∀ τ : ℂ, 0 < τ.im →
      n36_W u ((g τ + j) / 8) = K j * S τ * n36_W u ((τ + j) / 8))
    (r : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V u ε r (g τ) =
      S τ * ∑ s ∈ Finset.range 8, n36_Khat K ((s : ℤ) - r) * n36_V u ε s τ := by
  calc n36_V u ε r (g τ) = ∑ j ∈ Finset.range 8, ∑ s ∈ Finset.range 8, 1 / 8 * S τ * K j *
        (cexp (-(2 * π * I * j * n36_α ε r)) * cexp (2 * π * I * j * n36_α ε s)) *
          n36_V u ε s τ := by
        rw [n36_V, n36_avg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hK j (Finset.mem_range.1 hj) τ hτ, n36_W_dissect u ε τ (Finset.mem_range.1 hj)]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ = ∑ s ∈ Finset.range 8, ∑ j ∈ Finset.range 8, 1 / 8 * S τ * K j *
        (cexp (-(2 * π * I * j * n36_α ε r)) * cexp (2 * π * I * j * n36_α ε s)) *
          n36_V u ε s τ := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [n36_Khat, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [n36_exp_diff]
        ring

/-- `K̂` has period `8`. -/
theorem n36_Khat_emod (K : ℕ → ℂ) (t : ℤ) : n36_Khat K t = n36_Khat K (t % 8) := by
  rw [n36_Khat, n36_Khat]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (t : ℂ) = ((t % 8 : ℤ) : ℂ) + 8 * ((t / 8 : ℤ) : ℂ) := by
    have : t = t % 8 + 8 * (t / 8) := by omega
    exact_mod_cast this
  rw [show 2 * π * I * j * (t : ℂ) / 8 =
      2 * π * I * j * ((t % 8 : ℤ) : ℂ) / 8 + 2 * π * I * (((j : ℤ) * (t / 8) : ℤ) : ℂ) by
    rw [h]; push_cast; ring, cexp_add_int]

/-- The inverse transform at `0`: `Σ_{t<8} K̂(t) = K_0`. -/
theorem n36_Khat_sum (K : ℕ → ℂ) : ∑ t ∈ Finset.range 8, n36_Khat K t = K 0 := by
  have e : ∀ t ∈ Finset.range 8, n36_Khat K t =
      ∑ j ∈ Finset.range 8, 1 / 8 * K j * cexp (2 * π * I * ((j : ℤ) : ℂ) * t / 8) := by
    intro t _
    rw [n36_Khat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, n36_orth]
  rw [Finset.sum_eq_single 0]
  · simp; ring
  · intro j hj h0
    have := Finset.mem_range.1 hj
    simp only [show ¬ (8 : ℤ) ∣ (j : ℤ) by omega, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h

/-- The `n`-th mode of `Σ_s c_s·[40 ∣ 5s + ε + (5n + w₀)²]` is `c_{s₀}` if `s₀ < 8` is the
class of `n`. -/
theorem n36_sum_single (c : ℕ → ℂ) (ε w0 n0 : ℤ) (s0 : ℕ) (hs0 : s0 < 8)
    (hd : (40 : ℤ) ∣ 5 * s0 + ε + (5 * n0 + w0) ^ 2) :
    ∑ s ∈ Finset.range 8, c s * (if (40 : ℤ) ∣ 5 * s + ε + (5 * n0 + w0) ^ 2 then 1 else 0) =
      c s0 := by
  rw [Finset.sum_eq_single s0]
  · simp only [hd, ↓reduceIte, mul_one]
  · intro s hs hne
    simp only [mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    right
    intro h
    apply hne
    have hs8 := Finset.mem_range.1 hs
    generalize (5 * n0 + w0) ^ 2 = T at h hd
    omega
  · intro h; exact absurd (Finset.mem_range.2 hs0) h

/-- A residue class `r'` without shadow: `40 ∤ a + (5n + w₀)²` for all `n` follows from the
check `n ∈ {0, …, 7}`. -/
theorem n36_good_of {a w0 : ℤ} (h : ∀ k : ℕ, k < 8 → ¬ (40 : ℤ) ∣ a + (5 * (k : ℤ) + w0) ^ 2) :
    ∀ n : ℤ, ¬ (40 : ℤ) ∣ a + (5 * n + w0) ^ 2 := by
  intro n hn
  obtain ⟨q, k, hk0, hk8, rfl⟩ : ∃ q k : ℤ, 0 ≤ k ∧ k < 8 ∧ n = k + 8 * q :=
    ⟨n / 8, n % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num),
      by omega⟩
  refine h k.toNat (by omega) ?_
  rw [Int.toNat_of_nonneg hk0]
  have key : a + (5 * (k + 8 * q) + w0) ^ 2 =
      (a + (5 * k + w0) ^ 2) + 40 * (40 * q ^ 2 + 2 * q * (5 * k + w0)) := by ring
  rw [key] at hn
  exact (dvd_add_left (dvd_mul_right 40 _)).mp hn

/-- **The modes of a shadow-free component vanish**: if `V_{r'}` has no shadow part, then
`Σ_{s<8} K̂(s − r')·[40 ∣ 5s + ε + (5n + w₀)²] = 0` for every `n`. -/
theorem n36_modes_vanish {u ε w0 : ℤ} (hw : ¬ (5 : ℤ) ∣ 2 * w0)
    (g : ℂ → ℂ) (hg : ∀ τ : ℂ, 0 < τ.im → 0 < (g τ).im)
    (hgd : DifferentiableOn ℂ g {τ : ℂ | 0 < τ.im})
    (S : ℂ → ℂ) (hS : DifferentiableOn ℂ S {τ : ℂ | 0 < τ.im})
    (hS0 : ∀ τ : ℂ, 0 < τ.im → S τ ≠ 0)
    (K : ℕ → ℂ) (hK : ∀ j : ℕ, j < 8 → ∀ τ : ℂ, 0 < τ.im →
      n36_W u ((g τ + j) / 8) = K j * S τ * n36_W u ((τ + j) / 8))
    (hol : ℕ → ℂ → ℂ) (hhol : ∀ s, DifferentiableOn ℂ (hol s) {τ : ℂ | 0 < τ.im})
    (hexp : ∀ s : ℕ, s < 8 → ∀ τ : ℂ, 0 < τ.im → n36_V u ε s τ = hol s τ + th4 τ ^ 8 *
      ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) * H5Term w0 (τ / 8) n)
    (r' : ℕ) (hr' : r' < 8) (hgood : ∀ n : ℤ, ¬ (40 : ℤ) ∣ 5 * r' + ε + (5 * n + w0) ^ 2) :
    ∀ n : ℤ, ∑ s ∈ Finset.range 8, n36_Khat K ((s : ℤ) - r') *
      (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) = 0 := by
  set c : ℕ → ℂ := fun s ↦ n36_Khat K ((s : ℤ) - r') with hc
  set H : Set ℂ := {τ : ℂ | 0 < τ.im} with hH
  set ind : ℕ → ℤ → ℂ := fun s n ↦
    if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0 with hind
  set X : ℤ → ℂ := fun n ↦ ∑ s ∈ Finset.range 8, c s * ind s n with hX
  have hV : ∀ τ : ℂ, 0 < τ.im → n36_V u ε r' τ = hol r' τ := by
    intro τ hτ
    rw [hexp r' hr' τ hτ]
    simp [hgood]
  have hsumm : ∀ τ : ℂ, 0 < τ.im → ∀ s : ℕ,
      Summable (fun n : ℤ ↦ c s * (ind s n * H5Term w0 (τ / 8) n)) := by
    intro τ hτ s
    have h8 : 0 < (τ / 8).im := by simp; linarith
    have e : (fun n : ℤ ↦ ind s n * H5Term w0 (τ / 8) n) =
        Set.indicator {n : ℤ | (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2}
          (fun n ↦ H5Term w0 (τ / 8) n) := by
      ext n
      simp only [hind, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    have := ((summable_H5Term w0 _ h8).indicator
      {n : ℤ | (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2}).mul_left (c s)
    rw [← e] at this
    exact this
  have hsum : ∀ τ : ℂ, 0 < τ.im → ∑' n : ℤ, X n * H5Term w0 (τ / 8) n =
      ∑ s ∈ Finset.range 8, c s * ∑' n : ℤ, ind s n * H5Term w0 (τ / 8) n := by
    intro τ hτ
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun s _ ↦ hsumm τ hτ s)]
    refine tsum_congr fun n ↦ ?_
    simp only [hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hF : DifferentiableOn ℂ
      (fun τ ↦ hol r' (g τ) / S τ - ∑ s ∈ Finset.range 8, c s * hol s τ) H := by
    refine ((hhol r').comp hgd (fun τ hτ ↦ hg τ hτ)).div hS hS0 |>.sub ?_
    exact DifferentiableOn.fun_sum fun s _ ↦ (hhol s).const_mul (c s)
  have heq : ∀ τ ∈ H, ∑' n : ℤ, X n * H5Term w0 (τ / 8) n =
      (hol r' (g τ) / S τ - ∑ s ∈ Finset.range 8, c s * hol s τ) / th4 τ ^ 8 := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have h1 : hol r' (g τ) = S τ * (∑ s ∈ Finset.range 8, c s * hol s τ + th4 τ ^ 8 *
        ∑ s ∈ Finset.range 8, c s * ∑' n : ℤ, ind s n * H5Term w0 (τ / 8) n) := by
      rw [← hV _ (hg τ hτ'), n36_V_shift u ε g S K hK r' hτ']
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hexp s (Finset.mem_range.1 hs) τ hτ']
      ring
    rw [hsum τ hτ', eq_div_iff (pow_ne_zero _ (th4_ne_zero hτ')), h1,
      mul_div_cancel_left₀ _ (hS0 τ hτ')]
    ring
  have hdiff : DifferentiableOn ℂ (fun τ ↦ ∑' n : ℤ, X n * H5Term w0 (τ / 8) n) H :=
    (hF.div (th4_differentiableOn.pow 8)
      (fun τ hτ ↦ pow_ne_zero _ (th4_ne_zero hτ))).congr heq
  have hbd : ∀ n, ‖X n‖ ≤ ∑ s ∈ Finset.range 8, ‖c s‖ := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [norm_mul]
    have : ‖ind s n‖ ≤ 1 := by
      simp only [hind]
      split_ifs <;> simp
    calc ‖c s‖ * ‖ind s n‖ ≤ ‖c s‖ * 1 := by gcongr
      _ = ‖c s‖ := mul_one _
  exact H5_modes_eight hw hbd hdiff

/-- If `K̂(t) = 0` for `8 ∤ t`, then `V_r(gτ) = K_0·S(τ)·V_r(τ)`. -/
theorem n36_modes_of_zero (u ε : ℤ) (g S : ℂ → ℂ) (K : ℕ → ℂ)
    (hK : ∀ j : ℕ, j < 8 → ∀ τ : ℂ, 0 < τ.im →
      n36_W u ((g τ + j) / 8) = K j * S τ * n36_W u ((τ + j) / 8))
    (hz : ∀ t : ℤ, ¬ (8 : ℤ) ∣ t → n36_Khat K t = 0) (r : ℕ) (hr : r < 8)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V u ε r (g τ) = K 0 * S τ * n36_V u ε r τ := by
  rw [n36_V_shift u ε g S K hK r hτ, Finset.sum_eq_single r]
  · rw [← n36_Khat_sum K, Finset.sum_eq_single 0]
    · rw [sub_self]; push_cast; ring
    · intro t ht h0
      have := Finset.mem_range.1 ht
      exact hz _ (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h
  · intro s hs hsr
    have := Finset.mem_range.1 hs
    rw [hz _ (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hr) h

/-- **The eight shift constants of `n36_W` agree** (`docs/addendum-v245.md` §3): for
`(u, ε, w₀) = (2, 1, 3)` (`φ₁₀`) or `(4, −1, 1)` (`ψ₁₀`), if `W_u((gτ + j)/8) =
K_j·S(τ)·W_u((τ + j)/8)` for `j < 8` and each component `V_s` is holomorphic up to
`θ₄⁸·Σ_n [40 ∣ 5s + ε + (5n + w₀)²]·H5Term w₀ (τ/8) n`, then `V_r(gτ) = K_0·S(τ)·V_r(τ)` for
every `r < 8` (no condition on `r` is needed). -/
theorem n36_modes {u ε w0 : ℤ} (huw : (u = 2 ∧ ε = 1 ∧ w0 = 3) ∨ (u = 4 ∧ ε = -1 ∧ w0 = 1))
    (g : ℂ → ℂ) (hg : ∀ τ : ℂ, 0 < τ.im → 0 < (g τ).im)
    (hgd : DifferentiableOn ℂ g {τ : ℂ | 0 < τ.im})
    (S : ℂ → ℂ) (hS : DifferentiableOn ℂ S {τ : ℂ | 0 < τ.im})
    (hS0 : ∀ τ : ℂ, 0 < τ.im → S τ ≠ 0)
    (K : ℕ → ℂ) (hK : ∀ j : ℕ, j < 8 → ∀ τ : ℂ, 0 < τ.im →
      n36_W u ((g τ + j) / 8) = K j * S τ * n36_W u ((τ + j) / 8))
    (hol : ℕ → ℂ → ℂ) (hhol : ∀ s, DifferentiableOn ℂ (hol s) {τ : ℂ | 0 < τ.im})
    (hexp : ∀ s : ℕ, s < 8 → ∀ τ : ℂ, 0 < τ.im → n36_V u ε s τ = hol s τ + th4 τ ^ 8 *
      ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) * H5Term w0 (τ / 8) n)
    (r : ℕ) (hr : r < 8) :
    ∀ τ : ℂ, 0 < τ.im → n36_V u ε r (g τ) = K 0 * S τ * n36_V u ε r τ := by
  intro τ hτ
  refine n36_modes_of_zero u ε g S K hK ?_ r hr hτ
  have hw : ¬ (5 : ℤ) ∣ 2 * w0 := by
    rcases huw with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have bad : ∀ r' : ℕ, r' < 8 →
      (∀ k : ℕ, k < 8 → ¬ (40 : ℤ) ∣ 5 * r' + ε + (5 * (k : ℤ) + w0) ^ 2) →
      ∀ n0 : ℤ, ∀ s0 : ℕ, s0 < 8 → (40 : ℤ) ∣ 5 * s0 + ε + (5 * n0 + w0) ^ 2 →
      n36_Khat K (((s0 : ℤ) - r') % 8) = 0 := by
    intro r' hr' hk n0 s0 hs0 hd
    rw [← n36_Khat_emod]
    exact (n36_sum_single (fun s : ℕ ↦ n36_Khat K ((s : ℤ) - r')) ε w0 n0 s0 hs0 hd).symm.trans
      (n36_modes_vanish hw g hg hgd S hS hS0 K hK hol hhol hexp r' hr' (n36_good_of hk) n0)
  have key : ∀ t : ℕ, 1 ≤ t → t < 8 → n36_Khat K t = 0 := by
    intro t h1 h8
    rcases huw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · interval_cases t
      · simpa using bad 2 (by norm_num) (by decide) 1 3 (by norm_num) (by decide)
      · simpa using bad 1 (by norm_num) (by decide) 1 3 (by norm_num) (by decide)
      · simpa using bad 0 (by norm_num) (by decide) 1 3 (by norm_num) (by decide)
      · simpa using bad 2 (by norm_num) (by decide) 0 6 (by norm_num) (by decide)
      · simpa using bad 1 (by norm_num) (by decide) 0 6 (by norm_num) (by decide)
      · simpa using bad 5 (by norm_num) (by decide) 1 3 (by norm_num) (by decide)
      · simpa using bad 4 (by norm_num) (by decide) 1 3 (by norm_num) (by decide)
    · interval_cases t
      · simpa using bad 7 (by norm_num) (by decide) 0 0 (by norm_num) (by decide)
      · simpa using bad 6 (by norm_num) (by decide) 0 0 (by norm_num) (by decide)
      · simpa using bad 6 (by norm_num) (by decide) 1 1 (by norm_num) (by decide)
      · simpa using bad 4 (by norm_num) (by decide) 0 0 (by norm_num) (by decide)
      · simpa using bad 3 (by norm_num) (by decide) 0 0 (by norm_num) (by decide)
      · simpa using bad 2 (by norm_num) (by decide) 0 0 (by norm_num) (by decide)
      · simpa using bad 2 (by norm_num) (by decide) 1 1 (by norm_num) (by decide)
  intro t ht
  rw [n36_Khat_emod]
  obtain ⟨m, hm1, hm8, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ m < 8 ∧ t % 8 = m :=
    ⟨(t % 8).toNat, by omega, by omega, by omega⟩
  rw [hm]
  exact key m hm1 hm8

end MockTheta.N36
