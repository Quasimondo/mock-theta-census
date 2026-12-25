module

public import MockTheta.N37Defs
import Mathlib.Tactic

/-!
# v34 Theorem Y: the dual sum `G(w)` as two series `𝔉` at the dual point

Notation of `MockTheta.N37Defs`. For `‖w‖ ≤ 1`, `I` the state integral on `L = e^{−iδ}ℝ` and
`T₁ = p·e^{2πiu/b}` (the step "The sum G" of the proof of Theorem Y in v34):

  `−G(w) = Σ_{m≥0} (−1)ᵐw^{m+1}I(u − (m+1)/b)
    = w·I(u − 1/b)·𝔉(−wT₁, wp; p²) − w²pT₁·I(u)·𝔉(−wT₁p², wp; p²)` (`n37_dual_sum`).

The proof is (B1) of v12 (`n21_B1`) and `tsum_alt_w_of_rec_up`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 QSeries.Analytic QSeries.Modular

variable {x : ℂ} {δ : ℝ}

lemma n37_pow_tri (p : ℂ) (k : ℕ) : (p ^ 2) ^ (k * (k + 1) / 2) = p ^ (k * (k + 1)) := by
  rw [← pow_mul, n37_two_mul_tri]

lemma n37_pow_km (p : ℂ) (k : ℕ) : p ^ (k * (k - 1)) * p ^ (2 * k) = p ^ (k * (k + 1)) := by
  rw [← pow_add]
  congr 1
  cases k with
  | zero => rfl
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **The dual sum of Theorem Y** (v34). For `‖w‖ ≤ 1` and `T₁ = p·e^{2πiu/b}`:
`Σ_{m≥0} (−1)ᵐw^{m+1}I(u − (m+1)/b) =
w·I(u − 1/b)·𝔉(−wT₁, wp; p²) − w²pT₁·I(u)·𝔉(−wT₁p², wp; p²)`. -/
theorem n37_dual_sum (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (u : ℂ) :
    ∑' m : ℕ, (-1) ^ m * w ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
      w * n21_I x δ (u - 1 / z9_b x) *
          n37_F (-(w * (n21_p x * cexp (2 * π * I * u / z9_b x)))) (w * n21_p x)
            (n21_p x ^ 2) -
        w ^ 2 * n21_p x * (n21_p x * cexp (2 * π * I * u / z9_b x)) * n21_I x δ u *
          n37_F (-(w * (n21_p x * cexp (2 * π * I * u / z9_b x)) * n21_p x ^ 2)) (w * n21_p x)
            (n21_p x ^ 2) := by
  have hp0 := n21_p_ne x
  have hpn := n21_p_norm_lt hx
  have hB1 := fun u ↦ (n21_B1 hx hδ hδ' u).1
  set p := n21_p x with hp
  set E := cexp (2 * π * I * u / z9_b x) with hE
  set c : ℕ → ℂ := fun m ↦ n21_I x δ (u - m / z9_b x) with hc
  have hrec : ∀ m : ℕ, c (m + 2) = p * E * p ^ (2 * m + 1) * (c m + p * c (m + 1)) := by
    intro m
    have h := hB1 (u - (m + 2 : ℕ) / z9_b x)
    rw [n21_exp_sub hx, ← hp, ← hE,
      show u - ((m + 2 : ℕ) : ℂ) / z9_b x + 1 / z9_b x = u - ((m + 1 : ℕ) : ℂ) / z9_b x by
        push_cast; ring,
      show u - ((m + 2 : ℕ) : ℂ) / z9_b x + 2 / z9_b x = u - (m : ℂ) / z9_b x by
        push_cast; ring] at h
    simp only [hc]
    rw [h]
    field_simp
    ring
  set b : ℕ → ℂ := fun m ↦ c (m + 1) with hb
  have hbs : Summable fun m ↦ ‖b m‖ := by
    have := (n21_thmA_up hx hδ hδ' u).1
    refine this.congr fun m ↦ ?_
    simp only [hb, hc]; push_cast; ring_nf
  have hrecb : ∀ m : ℕ, b (m + 2) = p * E * p ^ 2 * p ^ (2 * m + 1) * (b m + p * b (m + 1)) := by
    intro m
    simp only [hb]
    rw [hrec (m + 1)]
    ring
  obtain ⟨hEs, key⟩ := tsum_alt_w_of_rec_up hpn hw hbs hrecb
  set t := p * E * p ^ 2 with ht
  set Ek : ℕ → ℂ := fun k ↦ (-(t * w)) ^ k * p ^ (k * (k - 1)) * (w * p; p ^ 2)_k with hEk
  have hEs' : Summable Ek := Summable.of_norm hEs
  have hp2k : ∀ k : ℕ, ‖p ^ (2 * k)‖ ≤ 1 := fun k ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hpn.le
  have hEs2 : Summable fun k ↦ Ek k * p ^ (2 * k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hEs)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp2k k)
  have hA : ∑' k, Ek k * (1 + t * w * p ^ (2 * k)) =
      ∑' k, Ek k + t * w * ∑' k, Ek k * p ^ (2 * k) := by
    rw [← tsum_mul_left, ← hEs'.tsum_add (hEs2.mul_left _)]
    exact tsum_congr fun k ↦ by ring
  have hF1 : n37_F (-(w * (p * E))) (w * p) (p ^ 2) = ∑' k, Ek k := by
    unfold n37_F
    refine tsum_congr fun k ↦ ?_
    simp only [hEk, ht, n37_pow_tri]
    rw [← n37_pow_km, ← neg_one_mul (w * (p * E)), ← neg_one_mul (p * E * p ^ 2 * w),
      mul_pow, mul_pow (-1 : ℂ) (p * E * p ^ 2 * w), mul_pow (p * E * p ^ 2) w,
      mul_pow (p * E) (p ^ 2), mul_pow w (p * E), ← pow_mul]
    ring
  have hF2 : n37_F (-(w * (p * E) * p ^ 2)) (w * p) (p ^ 2) = ∑' k, Ek k * p ^ (2 * k) := by
    unfold n37_F
    refine tsum_congr fun k ↦ ?_
    simp only [hEk, ht, n37_pow_tri]
    rw [← n37_pow_km, ← neg_one_mul (w * (p * E) * p ^ 2), ← neg_one_mul (p * E * p ^ 2 * w),
      mul_pow, mul_pow (-1 : ℂ) (p * E * p ^ 2 * w), mul_pow (p * E * p ^ 2) w,
      mul_pow (w * (p * E)) (p ^ 2), mul_pow (p * E) (p ^ 2), mul_pow w (p * E), ← pow_mul]
    ring
  have hL : ∑' m : ℕ, (-1) ^ m * w ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) =
      w * ∑' m, (-1) ^ m * w ^ m * b m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [hb, hc]; push_cast; ring
  have hb0 : b 0 = n21_I x δ (u - 1 / z9_b x) := by simp [hb, hc]
  have hb1 : b 1 = p * E * p * (n21_I x δ u + p * n21_I x δ (u - 1 / z9_b x)) := by
    simp only [hb]
    rw [hrec 0]
    simp [hc]
  rw [hL, key, hA, hF1, hF2, hb0, hb1]
  ring

end MockTheta.N37
