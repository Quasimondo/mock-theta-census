module

public import MockTheta.N60FLemmaP79
import Mathlib.Tactic

/-!
# v99: the law of `û_a` under `τ ↦ −1/τ` in the cosine form

Notation of `MockTheta.N60FLemmaP79` (v99): `p = 2k + 3`, `p′ = 2k + 1`, `b = (1/(2p), 1/(2p′))`,
`a = (α/(2p), β/(2p′))` (`n60f_ev`), `û_a = e(−B(a, b))·Φ̂_{a,b}` along any path (`n60f_Uh`).
For `α`, `β` odd (`n73f_Uh_S_cos`):

  `û_a(−1/τ) = (4/√(pp′))·Σ_{i ≤ k} Σ_{t < k} cos(πα(2i + 1)/(2p))·cos(πβ(2t + 1)/(2p′))·
      û_{((2i+1)/(2p), (2t+1)/(2p′))}(τ)`.

From formula (S) (`MockTheta.ZwegersS.Phihat_S`): `û_a(−1/τ) = (pp′)^{−1/2}·Σ e(B(y, a))·û_y(τ)`
over the `pp′` classes `y = −b + (j/p, l/p′)` (`n73f_Uh_S`), then the classes are folded into
pairs `±(2i + 1)`, `±(2t + 1)` (`n73f_fold_odd`, `n73f_fold2`); the classes `p`, `p′` contribute `0`
because `û` vanishes on `a₁ ∈ ½ + ℤ` and on `a₂ ∈ ½ + ℤ`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N60

instance n73f_neZeroS1 (k : ℕ) : NeZero (n60f_N1 k) := ⟨by simp [n60f_N1]⟩
instance n73f_neZeroS2 (k : ℕ) : NeZero (n60f_N2 k) := ⟨by simp [n60f_N2]⟩

/-- Folding a sum over the odd residues `2j − 1` (`j < 2h + 1`) modulo `2(2h + 1)` into pairs
`±(2i + 1)`, `i < h`, and the self-paired class `2h + 1`. -/
lemma n73f_fold_odd (h : ℕ) (F : ℤ → ℂ) (hF : ∀ n, F (n + 2 * (2 * h + 1)) = F n) :
    ∑ j : Fin (2 * h + 1), F (2 * (j : ℕ) - 1) =
      ∑ i : Fin h, (F (2 * (i : ℕ) + 1) + F (-(2 * (i : ℕ) + 1))) + F (2 * h + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (2 * (j : ℤ) - 1)),
    Fin.sum_univ_eq_sum_range (fun i ↦ F (2 * (i : ℤ) + 1) + F (-(2 * (i : ℤ) + 1)))]
  have e1 : ∑ j ∈ Finset.range (2 * h + 1), F (2 * (j : ℤ) - 1) =
      ∑ j ∈ Finset.range (2 * h + 1), F (2 * (j : ℤ) + 1) := by
    have a := Finset.sum_range_succ (fun j : ℕ ↦ F (2 * (j : ℤ) - 1)) (2 * h + 1)
    have b := Finset.sum_range_succ' (fun j : ℕ ↦ F (2 * (j : ℤ) - 1)) (2 * h + 1)
    have c : F (2 * ((2 * h + 1 : ℕ) : ℤ) - 1) = F (2 * ((0 : ℕ) : ℤ) - 1) := by
      have e : (2 * ((2 * h + 1 : ℕ) : ℤ) - 1) = 2 * ((0 : ℕ) : ℤ) - 1 + 2 * (2 * h + 1) := by
        push_cast; ring
      rw [e, hF]
    rw [c] at a
    have := a.symm.trans b
    simp only [add_left_inj] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; push_cast; ring
  rw [e1, show 2 * h + 1 = h + (h + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    Finset.sum_add_distrib]
  have e2 : ∑ j ∈ Finset.range h, F (2 * ((h + (j + 1) : ℕ) : ℤ) + 1) =
      ∑ i ∈ Finset.range h, F (-(2 * (i : ℤ) + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have : ((h - 1 - i : ℕ) : ℤ) = h - 1 - i := by omega
    rw [← hF (-(2 * (i : ℤ) + 1))]
    congr 1; push_cast [this]; ring
  rw [e2]
  simp only [Nat.add_zero]
  push_cast
  ring

lemma n73f_fold2 (h1 h2 : ℕ) (F : ℤ → ℤ → ℂ)
    (hF1 : ∀ m n, F (m + 2 * (2 * h1 + 1)) n = F m n)
    (hF2 : ∀ m n, F m (n + 2 * (2 * h2 + 1)) = F m n)
    (hz1 : ∀ n, F (2 * h1 + 1) n = 0) (hz2 : ∀ m, F m (2 * h2 + 1) = 0) :
    ∑ j : Fin (2 * h1 + 1), ∑ l : Fin (2 * h2 + 1), F (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) =
      ∑ i : Fin h1, ∑ t : Fin h2,
        (F (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1) + F (-(2 * (i : ℕ) + 1)) (2 * (t : ℕ) + 1) +
          F (2 * (i : ℕ) + 1) (-(2 * (t : ℕ) + 1)) +
          F (-(2 * (i : ℕ) + 1)) (-(2 * (t : ℕ) + 1))) := by
  simp_rw [n73f_fold_odd h2 (F _) (hF2 _), hz2, add_zero]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (γ := Fin h1)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [n73f_fold_odd h1 (fun m ↦ F m (2 * (t : ℕ) + 1) + F m (-(2 * (t : ℕ) + 1)))
    (fun m ↦ by simp only [hF1]), hz1, hz1, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

variable {k : ℕ} (γ : n60f_ZPath k)

/-- The classes `−b + (j/p, l/p′) = ((2j − 1)/(2p), (2l − 1)/(2p′))`. -/
def n73f_yc (k : ℕ) (j : Fin (n60f_N1 k)) (l : Fin (n60f_N2 k)) : ℝ × ℝ :=
  -n60f_b k + (((j : ℕ) : ℝ) / n60f_N1 k, ((l : ℕ) : ℝ) / n60f_N2 k)

lemma n73f_yc_eq (j : Fin (n60f_N1 k)) (l : Fin (n60f_N2 k)) :
    n73f_yc k j l = n60f_ev k (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) := by
  simp only [n73f_yc, n60f_ev, n60f_b]
  ext <;> simp <;> field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne'] <;> ring

/-- Formula (S) for `û`: `û_a(−1/τ) = (pp′)^{−1/2}·Σ_y e(B(y, a))·û_y(τ)` for
`a = (α/(2p), β/(2p′))`
with `α`, `β` odd. -/
lemma n73f_Uh_S (α β : ℤ) (hα : Odd α) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    n60f_Uh γ (n60f_ev k α β) (-1 / τ) = 1 / (√((n60f_N1 k : ℝ) * n60f_N2 k) : ℂ) *
      ∑ j : Fin (n60f_N1 k), ∑ l : Fin (n60f_N2 k),
        cexp (2 * π * I * n60f_B k (n73f_yc k j l) (n60f_ev k α β)) *
          n60f_Uh γ (n73f_yc k j l) τ := by
  obtain ⟨α₀, rfl⟩ := hα
  obtain ⟨β₀, rfl⟩ := hβ
  have hμ : n60f_ev k (2 * α₀ + 1) (2 * β₀ + 1) =
      n60f_b k + ((α₀ : ℝ) / n60f_N1 k, (β₀ : ℝ) / n60f_N2 k) := by
    simp only [n60f_ev, n60f_b]
    ext <;> simp <;> field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne'] <;> ring
  simp only [n60f_Uh]
  rw [Phihat_S (n60f_N1 k) (n60f_N2 k) γ.cont γ.onQ _ (n60f_b k) τ hτ]
  have h : ∀ (j : Fin (n60f_N1 k)) (l : Fin (n60f_N2 k)),
      Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (n73f_yc k j l)
        (n60f_ev k (2 * α₀ + 1) (2 * β₀ + 1)) τ =
        cexp (2 * π * I * n60f_B k (n73f_yc k j l) (n60f_ev k (2 * α₀ + 1) (2 * β₀ + 1))) *
          (cexp (-(2 * π * I * n60f_B k (n73f_yc k j l) (n60f_b k))) *
            Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (n73f_yc k j l) (n60f_b k) τ) := by
    intro j l
    rw [hμ, Phihat_shift_snd (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (n73f_yc k j l) (n60f_b k)
      _ (n60f_B_int_dual α₀ β₀) τ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Bf, Prod.fst_add, Prod.snd_add]
    push_cast; ring
  simp only [n73f_yc] at h ⊢
  simp_rw [h]
  rw [← mul_assoc, mul_div_assoc', ← Complex.exp_add]
  simp

lemma n73f_B_ev_ev (α β m n : ℤ) : n60f_B k (n60f_ev k m n) (n60f_ev k α β) =
    (m * α / (4 * n60f_N1 k) - n * β / (4 * n60f_N2 k) : ℝ) := by
  simp only [Bf, n60f_ev]; field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne']; ring

/-- The summand `e(B(y, a))·û_y(τ)` at `y = (m/(2p), n/(2p′))`. -/
def n73f_Fs (α β : ℤ) (τ : ℂ) (m n : ℤ) : ℂ :=
  cexp (2 * π * I * n60f_B k (n60f_ev k m n) (n60f_ev k α β)) * n60f_Uh γ (n60f_ev k m n) τ

lemma n73f_ev_add_fst (m n : ℤ) :
    n60f_ev k (m + 2 * (2 * (k + 1 : ℕ) + 1)) n =
      n60f_ev k m n + (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
  simp only [n60f_ev]; ext
  · simp [n60f_N1_eq]; field_simp; ring
  · simp

lemma n73f_ev_add_snd (m n : ℤ) :
    n60f_ev k m (n + 2 * (2 * (k : ℕ) + 1)) =
      n60f_ev k m n + (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) := by
  simp only [n60f_ev]; ext
  · simp
  · simp [n60f_N2_eq]; field_simp

lemma n73f_negpow_odd {j : ℤ} (hj : Odd j) : ((-1 : ℂ) ^ j) = -1 := by
  obtain ⟨a, rfl⟩ := hj
  rw [zpow_add₀ (by norm_num), zpow_mul]; simp

lemma n73f_cexp_half_odd {j : ℤ} (hj : Odd j) : cexp (2 * π * I * ((j / 2 : ℝ) : ℂ)) = -1 := by
  rw [← n73f_negpow_odd hj, ← n60f_cexp_pi_int]; congr 1; push_cast; ring

lemma n73f_Fs_add_fst (α β : ℤ) (hα : Odd α) (τ : ℂ) (m n : ℤ) :
    n73f_Fs γ α β τ (m + 2 * (2 * (k + 1 : ℕ) + 1)) n = n73f_Fs γ α β τ m n := by
  rw [n73f_Fs, n73f_Fs, n73f_B_ev_ev, n73f_B_ev_ev, n73f_ev_add_fst, n60f_Uh_add_int γ _ (1, 0)]
  rw [show ((m + 2 * (2 * (k + 1 : ℕ) + 1) : ℤ) : ℝ) * α / (4 * n60f_N1 k) -
      n * β / (4 * n60f_N2 k) = (m * α / (4 * n60f_N1 k) - n * β / (4 * n60f_N2 k) : ℝ) +
        α / 2 by rw [n60f_N1_eq]; push_cast; field_simp; ring]
  rw [ofReal_add, mul_add, Complex.exp_add, n73f_cexp_half_odd hα,
    show ((1 : ℤ) + (0 : ℤ)) = 1 by norm_num, zpow_one]
  ring

lemma n73f_Fs_add_snd (α β : ℤ) (hβ : Odd β) (τ : ℂ) (m n : ℤ) :
    n73f_Fs γ α β τ m (n + 2 * (2 * (k : ℕ) + 1)) = n73f_Fs γ α β τ m n := by
  rw [n73f_Fs, n73f_Fs, n73f_B_ev_ev, n73f_B_ev_ev, n73f_ev_add_snd, n60f_Uh_add_int γ _ (0, 1)]
  rw [show (m : ℝ) * α / (4 * n60f_N1 k) - ((n + 2 * (2 * (k : ℕ) + 1) : ℤ) : ℝ) * β /
      (4 * n60f_N2 k) = (m * α / (4 * n60f_N1 k) - n * β / (4 * n60f_N2 k) : ℝ) +
        ((-β : ℤ) : ℝ) / 2 by rw [n60f_N2_eq]; push_cast; field_simp; ring]
  rw [ofReal_add, mul_add, Complex.exp_add, n73f_cexp_half_odd hβ.neg,
    show ((0 : ℤ) + (1 : ℤ)) = 1 by norm_num, zpow_one]
  ring

lemma n73f_Fs_zero_fst (α β : ℤ) (τ : ℂ) (n : ℤ) :
    n73f_Fs γ α β τ (2 * (k + 1 : ℕ) + 1) n = 0 := by
  rw [n73f_Fs, n60f_Uh_half_fst γ _ 0 (by simp [n60f_ev, n60f_N1_eq]; field_simp; ring),
    mul_zero]

lemma n73f_Fs_zero_snd (α β : ℤ) (τ : ℂ) (m : ℤ) :
    n73f_Fs γ α β τ m (2 * (k : ℕ) + 1) = 0 := by
  rw [n73f_Fs, n60f_Uh_half_snd γ _ 0 (by simp [n60f_ev, n60f_N2_eq]; field_simp),
    mul_zero]

lemma n73f_ev_neg_fst (m n : ℤ) : n60f_ev k (-m) n = star' (n60f_ev k m n) := by
  simp [n60f_ev, star', neg_div]
lemma n73f_ev_neg_snd (m n : ℤ) : n60f_ev k m (-n) = -star' (n60f_ev k m n) := by
  simp [n60f_ev, star', neg_div]
lemma n73f_ev_neg (m n : ℤ) : n60f_ev k (-m) (-n) = -n60f_ev k m n := by
  ext <;> simp [n60f_ev, neg_div]

/-- The law of `û_a` under `τ ↦ −1/τ` in the cosine form, for `α`, `β` odd and any path. -/
theorem n73f_Uh_S_cos (α β : ℤ) (hα : Odd α) (hβ : Odd β) (τ : ℂ) (hτ : 0 < τ.im) :
    n60f_Uh γ (n60f_ev k α β) (-1 / τ) = 4 / (√((2 * k + 3) * (2 * k + 1) : ℝ) : ℂ) *
      ∑ i : Fin (k + 1), ∑ t : Fin k,
        (Real.cos (π * α * (2 * (i : ℕ) + 1) / (2 * (2 * k + 3))) : ℂ) *
          Real.cos (π * β * (2 * (t : ℕ) + 1) / (2 * (2 * k + 1))) *
          n60f_Uh γ (n60f_ev k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ := by
  have hS : n60f_Uh γ (n60f_ev k α β) (-1 / τ) = 1 / (√((n60f_N1 k : ℝ) * n60f_N2 k) : ℂ) *
      ∑ j : Fin (2 * (k + 1) + 1), ∑ l : Fin (2 * k + 1),
        n73f_Fs γ α β τ (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) := by
    rw [n73f_Uh_S γ α β hα hβ τ hτ]; simp_rw [n73f_yc_eq]; rfl
  rw [hS, n73f_fold2 (k + 1) k (n73f_Fs γ α β τ) (n73f_Fs_add_fst γ α β hα τ)
    (n73f_Fs_add_snd γ α β hβ τ) (n73f_Fs_zero_fst γ α β τ) (n73f_Fs_zero_snd γ α β τ)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set m : ℤ := 2 * (i : ℕ) + 1
  set n : ℤ := 2 * (t : ℕ) + 1
  have hU1 : n60f_Uh γ (n60f_ev k (-m) n) τ = n60f_Uh γ (n60f_ev k m n) τ := by
    rw [n73f_ev_neg_fst, n60f_Uh_star]
  have hU2 : n60f_Uh γ (n60f_ev k m (-n)) τ = n60f_Uh γ (n60f_ev k m n) τ := by
    rw [n73f_ev_neg_snd, n60f_Uh_neg, n60f_Uh_star]
  have hU3 : n60f_Uh γ (n60f_ev k (-m) (-n)) τ = n60f_Uh γ (n60f_ev k m n) τ := by
    rw [n73f_ev_neg, n60f_Uh_neg]
  simp only [n73f_Fs, hU1, hU2, hU3, n73f_B_ev_ev]
  have h4 := four_phase (m * α / (4 * n60f_N1 k)) (n * β / (4 * n60f_N2 k))
  push_cast at h4 ⊢
  rw [← add_mul, ← add_mul, ← add_mul]
  rw [show (-(m : ℂ)) * α / (4 * n60f_N1 k) - n * β / (4 * n60f_N2 k) =
      -(m * α / (4 * n60f_N1 k)) - n * β / (4 * n60f_N2 k) by ring,
    show (m : ℂ) * α / (4 * n60f_N1 k) - -(n : ℂ) * β / (4 * n60f_N2 k) =
      m * α / (4 * n60f_N1 k) + n * β / (4 * n60f_N2 k) by ring,
    show (-(m : ℂ)) * α / (4 * n60f_N1 k) - -(n : ℂ) * β / (4 * n60f_N2 k) =
      -(m * α / (4 * n60f_N1 k)) + n * β / (4 * n60f_N2 k) by ring, h4]
  have c1' : (2 * π * ((m : ℂ) * α / (4 * n60f_N1 k)) : ℂ) =
      π * α * (2 * ((i : ℕ) : ℂ) + 1) / (2 * (2 * k + 3)) := by
    have : ((n60f_N1 k : ℕ) : ℂ) = 2 * k + 3 := by simp [n60f_N1]
    simp only [m]; push_cast; rw [this]; field_simp; ring
  have c2' : (2 * π * ((n : ℂ) * β / (4 * n60f_N2 k)) : ℂ) =
      π * β * (2 * ((t : ℕ) : ℂ) + 1) / (2 * (2 * k + 1)) := by
    have : ((n60f_N2 k : ℕ) : ℂ) = 2 * k + 1 := by simp [n60f_N2]
    have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    simp only [n]; push_cast; rw [this]; field_simp; ring
  rw [c1', c2']
  have hN : ((n60f_N1 k : ℝ) * n60f_N2 k) = (2 * k + 3) * (2 * k + 1) := by
    rw [n60f_N1_eq, n60f_N2_eq]
  rw [hN]
  have : (√((2 * k + 3) * (2 * k + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  field_simp

end MockTheta.N73

end
