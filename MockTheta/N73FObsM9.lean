module

public import MockTheta.N73FLatCone
public import MockTheta.N73FObs
import Mathlib.Tactic

/-!
# v93 Observation M9: the coefficients of `2P₃` and the positions of its odd coefficients

`P₃ = 𝒩⁻_{(1,1)}` is the cone sum `Σ_{|X|≤|Y|} w·(−1)^{ν+n′}Q^{(5Y²−3X²−2)/120}`, `X = 10n′ + 1`,
`Y = 6ν + 1`, `w = ½` on the edge `|X| = |Y|` and `1` inside (`MockTheta.ZS.Nminus 1 1` in
`ℂ[[s]]`, `Q = s²`). So the coefficient of `Qⁿ` in `2P₃` is the integer `Σ 2w(−1)^{ν+n′}` over the
cone points with exponent `n`, a finite sum (`n73f_coeff_c2`). Inside the cone the terms are `±2`,
on the edge `±1`, and an edge point `|X| = |Y| = t` has the exponent `(t² − 1)/60`; for each `t`
there is exactly one such point. Hence the coefficient of `Qⁿ` is odd if and only if
`60n + 1 = t²`, and then `t ≡ ±1, ±11 mod 30` (`n73f_obsM9_odd`).
-/

@[expose] public section

open Finset PowerSeries
open scoped PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N73

open MockTheta.ZS

/-- `2w(−1)^{ν+n′}` at the point `q = (ν, n′)` of `𝒩⁻_{(1,1)}` (and `0` outside the cone). -/
def n73f_d (q : ℤ × ℤ) : ℤ :=
  if |10 * q.2 + 1| ≤ |6 * q.1 + 1| then
    (if |10 * q.2 + 1| < |6 * q.1 + 1| then 2 else 1) * (if (q.1 + q.2) % 2 = 0 then 1 else -1)
  else 0

/-- The coefficient of `s^m` in `2P₃`, summed over the box `|ν| ≤ R₁`, `|n′| ≤ R₂`. -/
def n73f_c2 (m R₁ R₂ : ℕ) : ℤ :=
  ∑ q ∈ Icc (-(R₁ : ℤ)) R₁ ×ˢ Icc (-(R₂ : ℤ)) R₂,
    if (coneE 1 1 q.1 q.2).toNat = m then n73f_d q else 0

lemma n73f_two_cc (q : ℤ × ℤ) : 2 * n73f_cc 1 q = (n73f_d q : ℂ) := by
  unfold n73f_cc n73f_d
  have hs : ((q.1 + q.2).negOnePow : ℂ) =
      ((if (q.1 + q.2) % 2 = 0 then 1 else -1 : ℤ) : ℂ) := by
    split_ifs with h
    · rw [Int.negOnePow_even _ (Int.even_iff.2 h)]; simp
    · rw [Int.negOnePow_odd _ (Int.odd_iff.2 (by omega))]; simp
  rw [hs]
  split_ifs <;> push_cast <;> ring

/-- The cone points of exponent `m` lie in the box. -/
lemma n73f_box_mem {m R₁ R₂ : ℕ} (h₁ : 60 * m + 2 < (6 * R₁ + 5) ^ 2)
    (h₂ : 60 * m + 2 < (10 * R₂ + 9) ^ 2) {q : ℤ × ℤ}
    (hc : |10 * q.2 + 1| ≤ |6 * q.1 + 1|) (he : (coneE 1 1 q.1 q.2).toNat = m) :
    q ∈ Icc (-(R₁ : ℤ)) R₁ ×ˢ Icc (-(R₂ : ℤ)) R₂ := by
  have hge := n73f_coneE_ge (Or.inl rfl) q hc
  have he0 : 0 ≤ coneE 1 1 q.1 q.2 := by nlinarith [sq_nonneg (10 * q.2 + 1)]
  have hm : coneE 1 1 q.1 q.2 = m := by omega
  rw [hm] at hge
  have h₁' : (60 * m + 2 : ℤ) < (6 * R₁ + 5) ^ 2 := by exact_mod_cast h₁
  have h₂' : (60 * m + 2 : ℤ) < (10 * R₂ + 9) ^ 2 := by exact_mod_cast h₂
  have hY : (6 * q.1 + 1) ^ 2 < (6 * (R₁ : ℤ) + 5) ^ 2 := by nlinarith [sq_nonneg (10 * q.2 + 1)]
  have hX : (10 * q.2 + 1) ^ 2 < (10 * (R₂ : ℤ) + 9) ^ 2 := by nlinarith [sq_nonneg (6 * q.1 + 1)]
  have aY := abs_lt_of_sq_lt_sq' hY (by positivity)
  have aX := abs_lt_of_sq_lt_sq' hX (by positivity)
  simp only [mem_product, mem_Icc]
  omega

/-- The coefficient of `s^m` in `2P₃` is the integer `n73f_c2 m R₁ R₂` for every box that contains
the points of exponent `m`. -/
lemma n73f_coeff_c2 {m R₁ R₂ : ℕ} (h₁ : 60 * m + 2 < (6 * R₁ + 5) ^ 2)
    (h₂ : 60 * m + 2 < (10 * R₂ + 9) ^ 2) :
    coeff m (2 * Nminus 1 1 : ℂ⟦X⟧) = (n73f_c2 m R₁ R₂ : ℂ) := by
  set B := Icc (-(R₁ : ℤ)) R₁ ×ˢ Icc (-(R₂ : ℤ)) R₂
  have hsum : HasSum (fun q : ℤ × ℤ ↦ coeff m (coneT (K := ℂ) 1 1 q))
      (∑ q ∈ B, coeff m (coneT (K := ℂ) 1 1 q)) := by
    refine hasSum_sum_of_ne_finset_zero fun q hq ↦ ?_
    rw [n73f_coeff_coneT]
    split_ifs with he
    · by_cases hc : |10 * q.2 + 1| ≤ |6 * q.1 + 1|
      · exact absurd (n73f_box_mem h₁ h₂ hc he) hq
      · simp [n73f_cc, hc]
    · rfl
  have hc := (n73f_hasSum_coeff_Nminus (Or.inl rfl) m).unique hsum
  rw [show (2 : ℂ⟦X⟧) = C (2 : ℂ) from (map_ofNat _ 2).symm, coeff_C_mul, hc, mul_sum, n73f_c2]
  push_cast
  refine sum_congr rfl fun q _ ↦ ?_
  rw [n73f_coeff_coneT]
  split_ifs
  · exact n73f_two_cc q
  · simp

lemma n73f_coneE_even (a b : ℤ) : Even (coneE 1 1 a b) := by
  have e : coneE 1 1 a b = a * (a + 1) - b * (b + 1) + 2 * (a ^ 2 - 2 * b ^ 2) := by
    rw [coneE]; ring
  rw [e]
  exact ((Int.even_mul_succ_self a).sub (Int.even_mul_succ_self b)).add (even_two_mul _)

/-- `2P₃` is a series in `Q = s²`. -/
lemma n73f_coeff_odd (n : ℕ) : coeff (2 * n + 1) (2 * Nminus 1 1 : ℂ⟦X⟧) = 0 := by
  rw [n73f_coeff_c2 (R₁ := 2 * n + 1) (R₂ := 2 * n + 1) (by nlinarith) (by nlinarith)]
  rw [n73f_c2, Int.cast_eq_zero]
  refine sum_eq_zero fun q _ ↦ ?_
  split_ifs with he
  · by_cases hc : |10 * q.2 + 1| ≤ |6 * q.1 + 1|
    · exfalso
      have hge := n73f_coneE_ge (Or.inl rfl) q hc
      have he0 : 0 ≤ coneE 1 1 q.1 q.2 := by nlinarith [sq_nonneg (10 * q.2 + 1)]
      obtain ⟨k, hk⟩ := n73f_coneE_even q.1 q.2
      omega
    · simp [n73f_d, hc]
  · rfl

/-- The first ten coefficients of `2P₃` (in `Q`). -/
lemma n73f_c2_list : (List.range 10).map (fun i ↦ n73f_c2 (2 * i) 5 3) =
    [1, -2, -3, -2, -2, 0, -1, 2, 0, 2] := by
  decide +kernel

/-- The coefficients mod `2`: the edge points count. -/
lemma n73f_d_mod (q : ℤ × ℤ) :
    n73f_d q % 2 = if |10 * q.2 + 1| = |6 * q.1 + 1| then 1 else 0 := by
  unfold n73f_d
  split_ifs <;> omega

lemma n73f_edge_sq {n : ℕ} {q : ℤ × ℤ} (he : (coneE 1 1 q.1 q.2).toNat = 2 * n)
    (hX : |10 * q.2 + 1| = |6 * q.1 + 1|) : (6 * q.1 + 1) ^ 2 = 60 * n + 1 := by
  have e := coneE_eq 1 1 q.1 q.2
  have hsq : (10 * q.2 + 1) ^ 2 = (6 * q.1 + 1) ^ 2 := by rw [← sq_abs, hX, sq_abs]
  have hY1 : 1 ≤ (6 * q.1 + 1) ^ 2 := by
    have : 1 ≤ |6 * q.1 + 1| := Int.one_le_abs (by omega)
    nlinarith [sq_abs (6 * q.1 + 1)]
  have he0 : 0 ≤ coneE 1 1 q.1 q.2 := by nlinarith
  have hm : coneE 1 1 q.1 q.2 = 2 * n := by omega
  rw [hm] at e
  nlinarith

lemma n73f_t_mod {t n : ℕ} (ht : t ^ 2 = 60 * n + 1) :
    t % 30 = 1 ∨ t % 30 = 11 ∨ t % 30 = 19 ∨ t % 30 = 29 := by
  have h : t ^ 2 % 60 = 1 := by omega
  have h60 : t % 60 < 60 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod] at h
  have : t % 30 = t % 60 % 30 := (Nat.mod_mod_of_dvd t (by norm_num)).symm
  interval_cases hr : t % 60 <;> simp_all

/-- **Parity.** For a box that contains the points of exponent `2n`, `n73f_c2 (2n)` is odd if and
only if `60n + 1 = t²` for some `t`. -/
lemma n73f_c2_odd {n R₁ R₂ : ℕ} (h₁ : 60 * (2 * n) + 2 < (6 * R₁ + 5) ^ 2)
    (h₂ : 60 * (2 * n) + 2 < (10 * R₂ + 9) ^ 2) :
    Odd (n73f_c2 (2 * n) R₁ R₂) ↔ ∃ t : ℕ, t ^ 2 = 60 * n + 1 := by
  set B := Icc (-(R₁ : ℤ)) R₁ ×ˢ Icc (-(R₂ : ℤ)) R₂
  set S := B.filter fun q ↦ (coneE 1 1 q.1 q.2).toNat = 2 * n ∧ |10 * q.2 + 1| = |6 * q.1 + 1|
  have hmod : n73f_c2 (2 * n) R₁ R₂ % 2 = (S.card : ℤ) % 2 := by
    rw [n73f_c2, Finset.sum_int_mod, Finset.card_filter]
    push_cast
    congr 1
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs with h1 h2 h2
    · simp only [n73f_d_mod, h2.2, ↓reduceIte]
    · have h3 : ¬ |10 * q.2 + 1| = |6 * q.1 + 1| := fun h ↦ h2 ⟨h1, h⟩
      simp only [n73f_d_mod, h3, ↓reduceIte]
    · exact absurd h2.1 h1
    · rfl
  rw [Int.odd_iff, hmod]
  -- the edge points of exponent `2n`
  have huniq : ∀ q ∈ S, ∀ q' ∈ S, q = q' := by
    intro q hq q' hq'
    simp only [S, mem_filter] at hq hq'
    have s1 := n73f_edge_sq hq.2.1 hq.2.2
    have s2 := n73f_edge_sq hq'.2.1 hq'.2.2
    have hY : |6 * q.1 + 1| = |6 * q'.1 + 1| := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, s1, s2]
    have hX : |10 * q.2 + 1| = |10 * q'.2 + 1| := by rw [hq.2.2, hq'.2.2, hY]
    rcases abs_eq_abs.1 hY with h | h <;> rcases abs_eq_abs.1 hX with h' | h' <;>
      first | (exfalso; omega) | exact Prod.ext (by omega) (by omega)
  constructor
  · intro h
    have hc : S.card ≠ 0 := fun h0 ↦ by rw [h0] at h; norm_num at h
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
    simp only [S, mem_filter] at hq
    refine ⟨(6 * q.1 + 1).natAbs, ?_⟩
    have := n73f_edge_sq hq.2.1 hq.2.2
    zify; rw [sq_abs]; exact this
  · rintro ⟨t, ht⟩
    have hm := n73f_t_mod ht
    set ν : ℤ := if t % 6 = 1 then ((t : ℤ) - 1) / 6 else (-(t : ℤ) - 1) / 6
    set n' : ℤ := if t % 10 = 1 then ((t : ℤ) - 1) / 10 else (-(t : ℤ) - 1) / 10
    have hY : |6 * ν + 1| = t := by
      simp only [ν]; split_ifs <;> rw [abs_eq (by positivity)] <;> omega
    have hX : |10 * n' + 1| = t := by
      simp only [n']; split_ifs <;> rw [abs_eq (by positivity)] <;> omega
    have hmem : (ν, n') ∈ S := by
      have hsY : (6 * ν + 1) ^ 2 = t ^ 2 := by rw [← sq_abs, hY]
      have hsX : (10 * n' + 1) ^ 2 = t ^ 2 := by rw [← sq_abs, hX]
      have e := coneE_eq 1 1 ν n'
      have ht' : ((t : ℤ)) ^ 2 = 60 * n + 1 := by exact_mod_cast ht
      have hE : coneE 1 1 ν n' = 2 * n := by nlinarith
      simp only [S, mem_filter]
      refine ⟨?_, by rw [hE]; omega, by rw [hX, hY]⟩
      refine n73f_box_mem h₁ h₂ (by rw [hX, hY]) (by rw [hE]; omega)
    have h1 : S.card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun q hq ↦ huniq q hq _ hmem⟩⟩
    rw [h1]; norm_num

/-- **v93 Observation M9**, the coefficients: the coefficients of `2P₃` are integers, `2P₃` is a
series in `Q = s²`,
`2P₃ = 1 − 2Q − 3Q² − 2Q³ − 2Q⁴ − Q⁶ + 2Q⁷ + 2Q⁹ + …`, and for every `n ≥ 0` the coefficient of
`Qⁿ` is odd if and only if `n = (t² − 1)/60` for some `t ≥ 0`, and then `t ≡ ±1, ±11 mod 30`.

Scope: in `ℂ[[s]]`, `Q = s²`, `P₃ = Nminus 1 1`; the odd positions are proved for all `n` (the
text states them up to `Q³⁰⁰⁰`), the coefficients up to `Q⁹`. Not formalised: the bound `8` on the
absolute values of the coefficients up to `Q³⁰⁰⁰` (a finite computation, not carried out here).
[formalises: v93 Observation M9 (the coefficients and the odd positions)] -/
theorem n73f_obsM9_odd :
    (∀ m : ℕ, ∃ c : ℤ, coeff m (2 * Nminus 1 1 : ℂ⟦X⟧) = c) ∧
    (∀ n : ℕ, coeff (2 * n + 1) (2 * Nminus 1 1 : ℂ⟦X⟧) = 0) ∧
    (∀ i < 10, coeff (2 * i) (2 * Nminus 1 1 : ℂ⟦X⟧) =
      (([1, -2, -3, -2, -2, 0, -1, 2, 0, 2] : List ℤ).getD i 0 : ℂ)) ∧
    ∀ n : ℕ, ∃ c : ℤ, coeff (2 * n) (2 * Nminus 1 1 : ℂ⟦X⟧) = c ∧
      (Odd c ↔ ∃ t : ℕ, t ^ 2 = 60 * n + 1) ∧
      ∀ t : ℕ, t ^ 2 = 60 * n + 1 → t % 30 = 1 ∨ t % 30 = 11 ∨ t % 30 = 19 ∨ t % 30 = 29 := by
  refine ⟨fun m ↦ ⟨_, n73f_coeff_c2 (R₁ := m + 1) (R₂ := m + 1) (by nlinarith)
      (by nlinarith)⟩, n73f_coeff_odd, fun i hi ↦ ?_, fun n ↦ ?_⟩
  · rw [n73f_coeff_c2 (R₁ := 5) (R₂ := 3) (by omega) (by omega)]
    congr 1
    have h : ((List.range 10).map (fun i ↦ n73f_c2 (2 * i) 5 3)).getD i 0 =
        ([1, -2, -3, -2, -2, 0, -1, 2, 0, 2] : List ℤ).getD i 0 := by rw [n73f_c2_list]
    rw [← h, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · refine ⟨_, n73f_coeff_c2 (R₁ := 2 * n + 1) (R₂ := 2 * n + 1) (by nlinarith) (by nlinarith),
      n73f_c2_odd (by nlinarith) (by nlinarith), fun t ht ↦ n73f_t_mod ht⟩

end MockTheta.N73
