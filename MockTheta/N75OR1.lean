module

public import MockTheta.N75OAlg
public import MockTheta.N74BT165
public import MockTheta.N74AT161
public import MockTheta.R175T
import Mathlib.Tactic

/-!
# (R1) and the symmetry for the analytic double sums of the class of d1151

At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order, `0 < t ≤ 1`, the double sum
`𝔉(2i, 2j) = Σ_{m,n≥0} q^{m²−mn+n²+im+jn}/((−q)_m(−q)_n)` is
`n74_b_f ζ t 1 1 2 (−1) 2 (2i) (2j) 1 1` (absolutely convergent by Lemma P167 of v174),
and `Φ(2k) = n74_a_Phi ζ t k`. Here (R1)
`𝔉(2i, 2j) + 𝔉(2i + 2, 2j) = 2Φ(2j) + q^{1+i}𝔉(2i + 4, 2j − 2)` and the symmetry are proved for
these analytic functions, termwise, as in Lemma P156 of v161. With the relation of `Φ`
(`n74_a_lemmaP156`) and Lemma P169 (a) this gives the hypotheses `n75_o_Rel` at every such `q`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N74 MockTheta.RK MockTheta.K159

/-- `𝔉(2i, 2j)` at `q = ζe^{−t}`. -/
abbrev n75_o_F (ζ : ℂ) (t : ℝ) (i j : ℤ) : ℂ := n74_b_f ζ t 1 1 2 (-1) 2 (2 * i) (2 * j) 1 1

/-- The exponent `m² − mn + n² + im + jn`. -/
def n75_o_E (i j : ℤ) (m n : ℕ) : ℤ := (m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2 + i * m + j * n

lemma n75_o_kfE (i j : ℤ) (m n : ℕ) : kf_E 2 (-1) 2 (2 * i) (2 * j) m n = n75_o_E i j m n := by
  unfold kf_E n75_o_E
  rw [show 2 * (m : ℤ) ^ 2 + 2 * -1 * m * n + 2 * (n : ℤ) ^ 2 + 2 * i * m + 2 * j * n =
    2 * ((m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2 + i * m + j * n) by ring]
  omega

/-- `(−q; q)_n` at `q = ζe^{−t}`. -/
abbrev n75_o_P (ζ : ℂ) (t : ℝ) (n : ℕ) : ℂ := qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n

lemma n75_o_term (ζ : ℂ) (t : ℝ) (i j : ℤ) (p : ℕ × ℕ) :
    n74_b_term ζ t 1 1 2 (-1) 2 (2 * i) (2 * j) 1 1 p =
      (ζ * cexp (-t)) ^ n75_o_E i j p.1 p.2 / (n75_o_P ζ t p.1 * n75_o_P ζ t p.2) := by
  unfold n74_b_term n74_b_F
  rw [n75_o_kfE]
  simp only [one_pow, one_mul, zpow_neg, zpow_one]
  field_simp

variable {M : ℕ} {ζ : ℂ}

lemma n75_o_summable (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (d e : ℤ) : Summable (n74_b_term ζ t 1 1 2 (-1) 2 d e 1 1) := by
  obtain ⟨C, -, h⟩ := n74_b_P167 (N := 2 * M) (by omega) hζ (Or.inl rfl) (Or.inl rfl) d e
    (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (Or.inl rfl) (K := 1) one_pos
  exact (h ∅ 0 (by simp) t ht ht1).1.of_norm

/-- Splitting off the row `m = 0` of a summable double series. -/
lemma n75_o_tsum_split {g : ℕ × ℕ → ℂ} (hg : Summable g) :
    ∑' p, g p = ∑' n, g (0, n) + ∑' p : ℕ × ℕ, g (p.1 + 1, p.2) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hg' : Summable (fun p : ℕ × ℕ ↦ g (p.1 + 1, p.2)) := hg.comp_injective hinj
  rw [hg.tsum_prod, hg.prod.tsum_eq_zero_add, hg'.tsum_prod]

lemma n75_o_q_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) : ζ * cexp (-t) ≠ 0 :=
  n74_a_q_ne hζ hM t

/-- (R1) at `q = ζe^{−t}`: `𝔉(2i, 2j) + 𝔉(2i + 2, 2j) = 2Φ(2j) + q^{1+i}𝔉(2i + 4, 2j − 2)`. -/
lemma n75_o_R1 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (i j : ℤ) : n75_o_F ζ t i j + n75_o_F ζ t (i + 1) j =
      2 * n74_a_Phi ζ t j + (ζ * cexp (-t)) ^ (1 + i) * n75_o_F ζ t (i + 2) (j - 1) := by
  have hs := n75_o_summable hζ hM ht ht1
  set q := ζ * cexp (-t) with hq
  have hq0 : q ≠ 0 := n75_o_q_ne hζ hM t
  unfold n75_o_F n74_b_f
  rw [← (hs _ _).tsum_add (hs _ _), n75_o_tsum_split ((hs _ _).add (hs _ _)), ← tsum_mul_left,
    n74_a_Phi, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    simp only [n75_o_term, n74_a_T, n75_o_E]
    simp only [CharP.cast_eq_zero, n75_o_P, qPochhammer, range_zero, prod_empty, one_mul]
    rw [← hq]
    ring_nf
  · refine tsum_congr fun p ↦ ?_
    obtain ⟨m, n⟩ := p
    simp only [n75_o_term]
    rw [← hq]
    have hP := n74_a_negPoch_ne hζ hM ht m
    have hPn := n74_a_negPoch_ne hζ hM ht n
    have h1 : 1 + q ^ (m + 1) ≠ 0 :=
      n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht m.succ_pos)
    have e2 : n75_o_E (i + 1) j (m + 1) n = n75_o_E i j (m + 1) n + ((m + 1 : ℕ) : ℤ) := by
      unfold n75_o_E; push_cast; ring
    have e3 : (1 + i) + n75_o_E (i + 2) (j - 1) m n = n75_o_E i j (m + 1) n := by
      unfold n75_o_E; push_cast; ring
    simp only [n75_o_P]
    rw [← hq, n74_a_negPoch_succ, e2, zpow_add₀ hq0, zpow_natCast, ← e3, zpow_add₀ hq0]
    field_simp

/-- The symmetry `𝔉(2i, 2j) = 𝔉(2j, 2i)`. -/
lemma n75_o_symm (ζ : ℂ) (t : ℝ) (i j : ℤ) : n75_o_F ζ t i j = n75_o_F ζ t j i := by
  unfold n75_o_F n74_b_f
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [n75_o_term, n75_o_term]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [show n75_o_E i j p.2 p.1 = n75_o_E j i p.1 p.2 by unfold n75_o_E; ring,
    mul_comm (n75_o_P ζ t p.2)]

/-- `T_s(k; 1/q)` at `q = ζe^{−t}`. -/
abbrev n75_o_tau (ζ : ℂ) (t : ℝ) (s : ℕ) (k : ℤ) : ℂ := rk_Ts (ζ * cexp (-t))⁻¹ s k

/-- The unit `q` of `ℂ`. -/
def n75_o_u (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) : ℂˣ :=
  Units.mk0 _ (n75_o_q_ne hζ hM t)

lemma n75_o_Q_u (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (z : ℤ) :
    n75_o_Q (n75_o_u hζ hM t) z = (ζ * cexp (-t)) ^ z := by
  simp [n75_o_Q, n75_o_u, Units.val_zpow_eq_zpow_val]

/-- The recurrences of `T_s(k; 1/q)` in the form of `n75_o_Rel`. -/
lemma n75_o_tau_rel {q : ℂ} (hq : q ≠ 0) :
    rk_Ts q⁻¹ 0 0 = 1 ∧ rk_Ts q⁻¹ 0 1 = 0 ∧
    (∀ k : ℤ, rk_Ts q⁻¹ 0 (k + 2) = -q ^ (-(k + 1)) * rk_Ts q⁻¹ 0 k) ∧
    ∀ (s : ℕ) (k : ℤ), rk_Ts q⁻¹ (s + 1) k = rk_Ts q⁻¹ s (k - 1) - q ^ (-(k - 1)) *
      rk_Ts q⁻¹ s (k - 2) := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  refine ⟨by simp [rk_T_zero], ?_, fun k ↦ ?_, fun s k ↦ ?_⟩
  · rw [rk_T_zero]; simp
  · rw [rk_T0_step hq', inv_zpow', neg_add]
  · rw [rk_T_succ hq', inv_zpow']

/-- The hypotheses of `n75_o_Rel` at `q = ζe^{−t}`, `0 < t ≤ 1`. -/
lemma n75_o_rel_at (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    n75_o_Rel (n75_o_u hζ hM t) (n75_o_F ζ t) (n74_a_Phi ζ t) (n75_o_tau ζ t) := by
  obtain ⟨h00, h01, h0, hs⟩ := n75_o_tau_rel (n75_o_q_ne hζ hM t)
  refine ⟨fun i j ↦ ?_, n75_o_symm ζ t, fun k ↦ ?_, h00, h01, fun k ↦ ?_, fun s k ↦ ?_⟩
  · rw [n75_o_Q_u]; exact n75_o_R1 hζ hM ht ht1 i j
  · rw [n75_o_Q_u]; exact n74_a_lemmaP156 hζ hM ht ht1 k
  · rw [n75_o_Q_u]; exact h0 k
  · rw [n75_o_Q_u]; exact hs s k

end MockTheta.N75
