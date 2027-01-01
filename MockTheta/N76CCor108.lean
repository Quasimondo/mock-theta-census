module

public import MockTheta.N36T265
import Mathlib.Tactic

/-!
# v245 Corollary 108: congruences modulo 8 for the components of `φ₁₀`, `ψ₁₀`

From the ten identities of v245 Theorem 265 (`N36.n36_theorem265`, cleared of `θ₄²`) and
`θ₃ = θ₄ + 4E`, `θ₄ = 1 + 2F` (so `θ₃² ≡ θ₄² (mod 8)`, `θ₄² ≡ 1 (mod 4)`) and
`ψ(q²)² ≡ ψ(q⁴) (mod 2)` (squaring in characteristic `2`), with `θ₄` invertible in
`(ℤ/8)⟦q⟧`:

* `n76_c108_one_cong`: `Φ₀ ≡ R₁`, `Ψ₂ ≡ R₂ (mod 8)`, and the vanishing classes
  (`40k + 1`, resp. `40k + 9` not a square; `24n + 8`, `24n + 18`; the nonresidue progressions);
* `n76_c108_two`: `Φ₂ ≡ 2θ₃ψ(q²)R₁`, `Ψ₄ ≡ 2θ₃ψ(q²)R₂`;
* `n76_c108_three`: `Φ₄ ≡ 4ψ(q⁴)R₁`, `Ψ₆ ≡ 4ψ(q⁴)R₂`, the representation counts and their
  vanishing at primes `p ≡ 11, 13, 17, 19 (mod 20)` to an odd power;
* `n76_c108_four`: `Φ₅ ≡ 4ψ(q)ψ(q⁴)R₁`, `Ψ₇ ≡ 4ψ(q)ψ(q⁴)R₂`;
* `n76_corollary108`: all of it.
-/

@[expose] public section

open Finset PowerSeries MockTheta.N25

noncomputable section

namespace MockTheta.N76

/-! ### Congruences of power series -/

/-- `F ≡ G (mod n)` coefficientwise. -/
def n76_PCong (n : ℤ) (F G : ℤ⟦X⟧) : Prop := ∀ k : ℕ, coeff k F ≡ coeff k G [ZMOD n]

/-- A series whose coefficient differences are divisible by `d`. -/
lemma n76_split (d : ℤ) (A B : ℤ⟦X⟧) (h : ∀ n, d ∣ coeff n A - coeff n B) :
    A = B + C d * PowerSeries.mk fun n ↦ (coeff n A - coeff n B) / d := by
  ext n
  rw [map_add, coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (h n)]
  ring

/-- `θ₃ = θ₄ + 4E`. -/
lemma n76_c108_th3 : ∃ E : ℤ⟦X⟧, n25_hθ3 = n25_hθ4 + 4 * E := by
  refine ⟨_, (n76_split 4 n25_hθ3 n25_hθ4 fun n ↦ ?_).trans (by rw [map_ofNat C 4])⟩
  simp only [n25_hθ3, n25_hθ4, coeff_mk, n25_θ3c, n25_θ4c]
  split_ifs
  · simp
  · rcases neg_one_pow_eq_or ℤ n.sqrt with h | h <;> rw [h] <;> norm_num
  · simp

/-- `θ₄ = 1 + 2F`. -/
lemma n76_c108_th4 : ∃ F : ℤ⟦X⟧, n25_hθ4 = 1 + 2 * F := by
  refine ⟨_, (n76_split 2 n25_hθ4 1 fun n ↦ ?_).trans (by rw [map_ofNat C 2])⟩
  simp only [n25_hθ4, coeff_mk, n25_θ4c, coeff_one]
  split_ifs <;> simp_all

/-- The constant coefficient of `θ₄` is `1`. -/
lemma n76_c108_th4_const : constantCoeff n25_hθ4 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [n25_hθ4, n25_θ4c]

lemma n76_c108_eight : (8 : (ZMod 8)⟦X⟧) = 0 := by
  rw [show (8 : (ZMod 8)⟦X⟧) = C (8 : ZMod 8) from (map_ofNat C 8).symm]
  rw [show (8 : ZMod 8) = 0 from rfl, map_zero]

/-- If `θ₄²·D = 8S` then `D ≡ 0 (mod 8)`. -/
lemma n76_c108_cancel {D S : ℤ⟦X⟧} (h : n25_hθ4 ^ 2 * D = 8 * S) (k : ℕ) :
    (8 : ℤ) ∣ coeff k D := by
  set f := PowerSeries.map (Int.castRingHom (ZMod 8))
  have hu : IsUnit (f n25_hθ4) := by
    rw [isUnit_iff_constantCoeff]
    have : constantCoeff (f n25_hθ4) = 1 := by
      simp only [f, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
      rw [coeff_zero_eq_constantCoeff_apply, n76_c108_th4_const, map_one]
    rw [this]; exact isUnit_one
  have h2 := congrArg f h
  rw [map_mul, map_mul, map_pow, map_ofNat, n76_c108_eight, zero_mul] at h2
  have h3 := (hu.pow 2).mul_right_eq_zero.1 h2
  have h4 := congrArg (coeff k) h3
  rw [coeff_map, map_zero] at h4
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 (by simpa using h4)

lemma n76_c108_of_dvd {A B : ℤ⟦X⟧} (h : ∀ k, (8 : ℤ) ∣ coeff k (A - B)) : n76_PCong 8 A B :=
  fun k ↦ by
    have := h k
    rw [map_sub] at this
    exact (Int.modEq_iff_dvd.2 (by simpa [dvd_sub_comm] using this))

/-! ### Squares in characteristic `2` -/

lemma n76_c108_zmod2_sq (y : ZMod 2) : y * y = y := by fin_cases y <;> rfl

/-- In `(ℤ/2)⟦X⟧`, `[qⁿ]g² = [q^{n/2}]g` for even `n` and `0` for odd `n`. -/
lemma n76_c108_sq_coeff (g : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (g ^ 2) = if 2 ∣ n then coeff (n / 2) g else 0 := by
  rw [sq, coeff_mul, ← Finset.sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ ↦ x.1 = x.2)]
  have hoff : ∑ x ∈ (antidiagonal n).filter (fun x : ℕ × ℕ ↦ ¬ x.1 = x.2),
      coeff x.1 g * coeff x.2 g = 0 := by
    refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x hx _ ↦ ?_)
      (fun x hx ↦ ?_) (fun x _ ↦ Prod.swap_swap x)
    · simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (coeff x.2 g)]
      exact CharTwo.add_self_eq_zero _
    · rw [Finset.mem_filter] at hx
      intro e; exact hx.2 (congrArg Prod.snd e)
    · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      exact ⟨by simp only [Prod.fst_swap, Prod.snd_swap]; omega, fun e ↦ hx.2 e.symm⟩
  rw [hoff, add_zero]
  split_ifs with h2
  · obtain ⟨t, rfl⟩ := h2
    rw [Finset.sum_eq_single (t, t)]
    · rw [Nat.mul_div_cancel_left t two_pos, n76_c108_zmod2_sq]
    · intro x hx hne
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨h1, h2⟩ := hx
      exact absurd (Prod.ext (by simp only at h2 ⊢; omega) (by simp only at h2 ⊢; omega)) hne
    · intro h; exfalso; apply h
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; exact ⟨by omega, rfl⟩
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact absurd ⟨x.1, by omega⟩ h2

/-- `ψ(q²)² ≡ ψ(q⁴) (mod 2)`. -/
lemma n76_c108_psi_frob : ∃ Y : ℤ⟦X⟧, n25_hψd 2 ^ 2 = n25_hψd 4 + 2 * Y := by
  refine ⟨_, (n76_split 2 (n25_hψd 2 ^ 2) (n25_hψd 4) fun n ↦ ?_).trans
    (by rw [map_ofNat C 2])⟩
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 ?_
  symm
  have e1 : ((coeff n (n25_hψd 2 ^ 2) : ℤ) : ZMod 2) =
      coeff n ((PowerSeries.map (Int.castRingHom (ZMod 2)) (n25_hψd 2)) ^ 2) := by
    rw [← map_pow, coeff_map]; rfl
  rw [e1, n76_c108_sq_coeff, coeff_map]
  simp only [n25_hψd, coeff_mk, n25_hdil, eq_intCast]
  by_cases h2 : 2 ∣ n
  · obtain ⟨t, rfl⟩ := h2
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left t two_pos]
    by_cases h4 : 2 ∣ t
    · obtain ⟨s, rfl⟩ := h4
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left s two_pos,
        show 2 * (2 * s) = 4 * s by ring, Nat.mul_div_cancel_left s (by norm_num : 0 < 4)]
    · rw [ite_eq_right h4, ite_eq_right (fun h ↦ h4 (by omega)), Int.cast_zero]
  · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (by omega)), Int.cast_zero]

/-! ### The four shapes -/

lemma n76_c108_A {Φ R : ℤ⟦X⟧} (h : n25_hθ4 ^ 2 * Φ = n25_hθ3 ^ 2 * R) : n76_PCong 8 Φ R := by
  obtain ⟨E, hE⟩ := n76_c108_th3
  refine n76_c108_of_dvd fun k ↦ n76_c108_cancel (S := (E * n25_hθ4 + 2 * E ^ 2) * R) ?_ k
  linear_combination h + R * (n25_hθ3 + n25_hθ4 + 4 * E) * hE

lemma n76_c108_B {Φ R : ℤ⟦X⟧} (h : n25_hθ4 ^ 2 * Φ = 2 * n25_hψd 2 * n25_hθ3 * R) :
    n76_PCong 8 Φ (2 * n25_hθ3 * n25_hψd 2 * R) := by
  obtain ⟨F, hF⟩ := n76_c108_th4
  refine n76_c108_of_dvd fun k ↦ n76_c108_cancel
    (S := -(n25_hψd 2 * n25_hθ3 * R * (F + F ^ 2))) ?_ k
  linear_combination h - 2 * n25_hψd 2 * n25_hθ3 * R * (n25_hθ4 + 1 + 2 * F) * hF

lemma n76_c108_C {Φ R : ℤ⟦X⟧} (h : n25_hθ4 ^ 2 * Φ = 4 * n25_hψd 2 ^ 2 * R) :
    n76_PCong 8 Φ (4 * n25_hψd 4 * R) := by
  obtain ⟨F, hF⟩ := n76_c108_th4
  obtain ⟨Y, hY⟩ := n76_c108_psi_frob
  refine n76_c108_of_dvd fun k ↦ n76_c108_cancel
    (S := R * (Y - 2 * (F + F ^ 2) * n25_hψd 4)) ?_ k
  linear_combination h + 4 * R * hY - 4 * n25_hψd 4 * R * (n25_hθ4 + 1 + 2 * F) * hF

lemma n76_c108_D {Φ R : ℤ⟦X⟧} (h : n25_hθ4 ^ 2 * Φ = 4 * n25_hψ * n25_hψd 4 * R) :
    n76_PCong 8 Φ (4 * n25_hψ * n25_hψd 4 * R) := by
  obtain ⟨F, hF⟩ := n76_c108_th4
  refine n76_c108_of_dvd fun k ↦ n76_c108_cancel
    (S := -(2 * n25_hψ * n25_hψd 4 * R * (F + F ^ 2))) ?_ k
  linear_combination h - 4 * n25_hψ * n25_hψd 4 * R * (n25_hθ4 + 1 + 2 * F) * hF

/-! ### Part (1): the vanishing classes -/

lemma n76_c108_R1_zero {k : ℕ} (h : ¬ IsSquare (40 * k + 1)) : n25_hR1c k = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with he
  · exfalso; apply h
    refine ⟨(10 * r - 1).natAbs, ?_⟩
    have : ((40 * k + 1 : ℕ) : ℤ) = (((10 * r - 1).natAbs * (10 * r - 1).natAbs : ℕ) : ℤ) := by
      push_cast; rw [abs_mul_abs_self]; linear_combination -20 * he
    exact_mod_cast this
  · rfl

lemma n76_c108_R2_zero {k : ℕ} (h : ¬ IsSquare (40 * k + 9)) : n25_hR2c k = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with he
  · exfalso; apply h
    refine ⟨(10 * r - 3).natAbs, ?_⟩
    have : ((40 * k + 9 : ℕ) : ℤ) = (((10 * r - 3).natAbs * (10 * r - 3).natAbs : ℕ) : ℤ) := by
      push_cast; rw [abs_mul_abs_self]; linear_combination -20 * he
    exact_mod_cast this
  · rfl

/-- A number `≡ 2 (mod 3)` is not a square. -/
lemma n76_c108_not_sq3 {N : ℕ} (h : N % 3 = 2) : ¬ IsSquare N := by
  rintro ⟨x, rfl⟩
  have := Nat.mul_mod x x 3
  have h3 : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : x % 3 <;> omega

/-- A number whose class modulo `p` is a nonsquare is not a square. -/
lemma n76_c108_not_sqp {N p : ℕ} {r : ℤ} (hr : ¬ IsSquare ((r : ℤ) : ZMod p))
    (h : ((N : ℤ) : ZMod p) = (r : ZMod p)) : ¬ IsSquare N := by
  rintro ⟨x, rfl⟩
  exact hr ⟨x, by rw [← h]; push_cast; ring⟩

/-! ### Part (3): the representation counts -/

/-- The pairs `(j, r)`, `j ≥ 0`, with `2j(j + 1) + r(5r − c)/2 = k`. -/
def n76_T (c : ℤ) (k : ℕ) : Finset (ℕ × ℤ) :=
  (range (k + 1) ×ˢ Icc (-(k : ℤ)) k).filter
    fun x ↦ 4 * (x.1 : ℤ) * (x.1 + 1) + x.2 * (5 * x.2 - c) = 2 * k

/-- The pairs `(a, b)` of positive integers, `a` odd, `b` even, with `a² + 5b² = M`. -/
def n76_U (M : ℤ) : Finset (ℤ × ℤ) :=
  (Icc 1 M ×ˢ Icc 1 M).filter fun x ↦ x.1 % 2 = 1 ∧ x.2 % 2 = 0 ∧ x.1 ^ 2 + 5 * x.2 ^ 2 = M

lemma n76_c108_rc_nonneg {c r : ℤ} (hc : c = 1 ∨ c = 3) : 0 ≤ r * (5 * r - c) := by
  rcases le_or_gt r 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by rcases hc with rfl | rfl <;> linarith)
  · exact mul_nonneg h.le (by rcases hc with rfl | rfl <;> linarith)

/-- `[q^i]ψ(q⁴) = #{j ≤ k : i = 2j(j + 1)}` for `i ≤ k`. -/
lemma n76_c108_psi4 {i k : ℕ} (hik : i ≤ k) :
    n25_hdil 4 n25_hpsic i = ∑ j ∈ range (k + 1), if i = 2 * (j * (j + 1)) then 1 else 0 := by
  unfold n25_hdil
  split_ifs with h4
  · obtain ⟨t, rfl⟩ := h4
    rw [Nat.mul_div_cancel_left t (by norm_num), n25_hpsic]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj' ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rw [Finset.mem_range] at hj'
      rw [ite_eq_right]
      intro e
      have : (t + 1) * (t + 2) ≤ j * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    · congr 1
      apply propext
      generalize j * (j + 1) = u
      omega
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun e ↦ h4 ?_
    obtain ⟨w, hw⟩ := Nat.even_mul_succ_self j
    exact ⟨w, by rw [e, hw]; ring⟩

/-- `[q^k](ψ(q⁴)·Σ_r (−1)^r q^{r(5r−c)/2}) = Σ_{(j, r) ∈ T} (−1)^r`. -/
lemma n76_c108_coeff (c : ℤ) (hc : c = 1 ∨ c = 3) (Rc : ℕ → ℤ)
    (hbox : ∀ n B : ℕ, n ≤ B → ∑ r ∈ Icc (-(B : ℤ)) B,
      (if r * (5 * r - c) = 2 * n then (-1 : ℤ) ^ r.natAbs else 0) = Rc n) (k : ℕ) :
    coeff k (n25_hψd 4 * PowerSeries.mk Rc) = ∑ x ∈ n76_T c k, (-1 : ℤ) ^ x.2.natAbs := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [n25_hψd, coeff_mk]
  have e1 : ∀ i ∈ range k.succ, n25_hdil 4 n25_hpsic i * Rc (k - i) =
      ∑ j ∈ range (k + 1), ∑ r ∈ Icc (-(k : ℤ)) k,
        if i = 2 * (j * (j + 1)) ∧ r * (5 * r - c) = 2 * ((k - i : ℕ) : ℤ) then
          (-1 : ℤ) ^ r.natAbs else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [n76_c108_psi4 (i := i) (k := k) (by omega), ← hbox (k - i) k (by omega),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : i = 2 * (j * (j + 1)) <;> by_cases h2 : r * (5 * r - c) = 2 * ((k - i : ℕ) : ℤ)
      <;> simp [h1, h2]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  rw [n76_T, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnn := n76_c108_rc_nonneg (r := r) hc
  by_cases hk : 2 * (j * (j + 1)) ≤ k
  · rw [Finset.sum_eq_single (2 * (j * (j + 1)))]
    · simp only [true_and]
      congr 1
      apply propext
      push_cast [hk]
      constructor <;> intro h <;> linarith
    · intro i _ hi; rw [ite_eq_right (fun h ↦ hi h.1)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ by
      rw [Finset.mem_range] at hi; omega, ite_eq_right]
    intro h
    have : ((2 * (j * (j + 1)) : ℕ) : ℤ) > k := by exact_mod_cast (not_le.1 hk)
    push_cast at this
    nlinarith

/-- The sum of signs over `T` is `#T` modulo `2`. -/
lemma n76_c108_sign_mod (c : ℤ) (k : ℕ) :
    ∑ x ∈ n76_T c k, (-1 : ℤ) ^ x.2.natAbs ≡ ((n76_T c k).card : ℤ) [ZMOD 2] := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ x.2.natAbs with h | h <;> rw [h] <;> norm_num

/-- Squares of odd numbers modulo `8` and residues modulo `5`. -/
lemma n76_c108_sq_mod8 {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [sq, Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

lemma n76_c108_sq_mod5 (a : ℤ) : a ^ 2 % 5 = (a % 5) ^ 2 % 5 := by
  rw [sq, sq, Int.mul_emod]

/-- `#T = #U` by `(j, r) ↦ (|10r − c|, 4j + 2)`. -/
lemma n76_c108_card (c : ℤ) (hc : c = 1 ∨ c = 3) (k : ℕ) :
    (n76_T c k).card = (n76_U (40 * k + 20 + c ^ 2)).card := by
  have hcpos : 0 < c := by rcases hc with rfl | rfl <;> norm_num
  refine Finset.card_bij (fun x _ ↦ ((10 * x.2 - c).natAbs, 4 * (x.1 : ℤ) + 2))
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun y hy ↦ ?_)
  · rw [n76_T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
    obtain ⟨⟨hj, hr⟩, he⟩ := hx
    have hsq : ((10 * x.2 - c).natAbs : ℤ) ^ 2 = (10 * x.2 - c) ^ 2 := Int.natAbs_sq _
    have hval : ((10 * x.2 - c).natAbs : ℤ) ^ 2 + 5 * (4 * (x.1 : ℤ) + 2) ^ 2 =
        40 * k + 20 + c ^ 2 := by rw [hsq]; linear_combination 20 * he
    have hpos : 1 ≤ ((10 * x.2 - c).natAbs : ℤ) := by
      have : 10 * x.2 - c ≠ 0 := by rcases hc with rfl | rfl <;> omega
      have := Int.natAbs_pos.2 this; omega
    have hodd : ((10 * x.2 - c).natAbs : ℤ) % 2 = 1 := by
      have : (10 * x.2 - c) % 2 = 1 := by rcases hc with rfl | rfl <;> omega
      rcases Int.natAbs_eq (10 * x.2 - c) with h | h
      · rw [← h]; exact this
      · have : ((10 * x.2 - c).natAbs : ℤ) = -(10 * x.2 - c) := by linarith
        rw [this]; omega
    rw [n76_U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hpos, ?_⟩, by omega, ?_⟩, hodd, by omega, hval⟩
    · nlinarith
    · nlinarith
  · simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hj : x.1 = y.1 := by omega
    have hr : x.2 = y.2 := by
      rcases Int.natAbs_eq_natAbs_iff.1 (by exact_mod_cast h1) with h | h
      · omega
      · rcases hc with rfl | rfl <;> omega
    exact Prod.ext hj hr
  · rw [n76_U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hy
    obtain ⟨⟨⟨ha1, -⟩, hb1, -⟩, hao, hbe, he⟩ := hy
    obtain ⟨d, hd⟩ : ∃ d, y.2 = 2 * d := ⟨y.2 / 2, by omega⟩
    have h8 := n76_c108_sq_mod8 hao
    have hc8 : c ^ 2 % 8 = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hdodd : d % 2 = 1 := by
      by_contra hd2
      obtain ⟨e, he'⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
      rw [hd, he'] at he
      have : (y.1 ^ 2 + 5 * (2 * (2 * e)) ^ 2) % 8 = (40 * k + 20 + c ^ 2) % 8 := by rw [he]
      have e1 : (y.1 ^ 2 + 5 * (2 * (2 * e)) ^ 2) = y.1 ^ 2 + 8 * (10 * e ^ 2) := by ring
      have e2 : (40 * (k : ℤ) + 20 + c ^ 2) = c ^ 2 + 8 * (5 * k + 2) + 4 := by ring
      rw [e1, e2] at this
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, d = 2 * j + 1 := ⟨(d / 2).toNat, by omega⟩
    have h5 : y.1 ^ 2 % 5 = c ^ 2 % 5 := by
      have : y.1 ^ 2 = c ^ 2 + 5 * (8 * k + 4 - 4 * d ^ 2) := by rw [hd] at he; linarith
      rw [this]; omega
    rw [n76_c108_sq_mod5] at h5
    have h50 : 0 ≤ y.1 % 5 := Int.emod_nonneg _ (by norm_num)
    have h55 : y.1 % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
    obtain ⟨r, hr⟩ : ∃ r : ℤ, y.1 = (10 * r - c).natAbs := by
      rcases hc with rfl | rfl
      · interval_cases hm : y.1 % 5 <;> norm_num at h5
        · exact ⟨(1 - y.1) / 10, by omega⟩
        · exact ⟨(y.1 + 1) / 10, by omega⟩
      · interval_cases hm : y.1 % 5 <;> norm_num at h5
        · exact ⟨(y.1 + 3) / 10, by omega⟩
        · exact ⟨(3 - y.1) / 10, by omega⟩
    have hsq : ((10 * r - c).natAbs : ℤ) ^ 2 = (10 * r - c) ^ 2 := Int.natAbs_sq _
    have he2 : 4 * (j : ℤ) * (j + 1) + r * (5 * r - c) = 2 * k := by
      rw [hr, hsq, hd, hj] at he; linarith
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have hnn := n76_c108_rc_nonneg (r := r) hc
    refine ⟨(j, r), ?_, ?_⟩
    · rw [n76_T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨⟨?_, ?_, ?_⟩, he2⟩
      · have : (j : ℤ) < k + 1 := by nlinarith
        omega
      · rcases hc with rfl | rfl <;> nlinarith
      · rcases hc with rfl | rfl <;> nlinarith
    · refine Prod.ext hr.symm ?_
      simp only
      rw [hd, hj]; ring

/-! ### Primes inert in `ℚ(√−5)` -/

/-- `5` is prime (a local instance for the Legendre symbols below). -/
theorem n76_fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

attribute [local instance] n76_fact5

lemma n76_c108_leg5 : legendreSym 5 ((1 : ℕ) : ℤ) = 1 ∧ legendreSym 5 ((2 : ℕ) : ℤ) = -1 ∧
    legendreSym 5 ((3 : ℕ) : ℤ) = -1 ∧ legendreSym 5 ((4 : ℕ) : ℤ) = 1 :=
  ⟨(legendreSym.eq_one_iff 5 (by decide)).2 (by decide), (legendreSym.eq_neg_one_iff 5).2
    (by decide), (legendreSym.eq_neg_one_iff 5).2 (by decide),
    (legendreSym.eq_one_iff 5 (by decide)).2 (by decide)⟩

/-- `−5` is not a square modulo a prime `p ≡ 11, 13, 17, 19 (mod 20)`. -/
lemma n76_c108_inert {p : ℕ} (hp : p.Prime)
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    ¬ IsSquare (((-5 : ℤ) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  rw [← legendreSym.eq_neg_one_iff, show (-5 : ℤ) = (-1) * 5 by norm_num, legendreSym.mul,
    legendreSym.at_neg_one hp2,
    show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num,
    legendreSym.quadratic_reciprocity_one_mod_four (by norm_num) hp2, legendreSym.mod]
  have hq : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  rw [hq]
  rcases h20 with h | h | h | h
  · rw [ZMod.χ₄_nat_three_mod_four (by omega), show p % 5 = 1 by omega, n76_c108_leg5.1]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega), show p % 5 = 3 by omega, n76_c108_leg5.2.2.1]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega), show p % 5 = 2 by omega, n76_c108_leg5.2.1]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four (by omega), show p % 5 = 4 by omega, n76_c108_leg5.2.2.2]
    norm_num

/-- If `p ∣ a² + 5b²` and `−5` is not a square modulo `p`, then `p ∣ a` and `p ∣ b`. -/
lemma n76_c108_dvd_both {p : ℕ} (hp : p.Prime) (h5 : ¬ IsSquare (((-5 : ℤ) : ℤ) : ZMod p))
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + 5 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have := Fact.mk hp
  have h0 : ((a ^ 2 + 5 * b ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at h0
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    apply h5
    refine ⟨(a : ZMod p) / b, ?_⟩
    field_simp
    push_cast
    linear_combination -h0
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at h0; simpa using h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hb⟩

/-- `a² + 5b² = N` has no solution when `−5` is not a square modulo `p` and `p` divides `N` to
an odd power. -/
lemma n76_c108_descent {p : ℕ} (hp : p.Prime) (h5 : ¬ IsSquare (((-5 : ℤ) : ℤ) : ZMod p)) :
    ∀ e : ℕ, ∀ (N : ℕ) (a b : ℤ), N ≠ 0 → a ^ 2 + 5 * b ^ 2 = N →
      multiplicity p N = 2 * e + 1 → False := by
  have := Fact.mk hp
  intro e
  induction e with
  | zero =>
    intro N a b hN he hv
    have hd : p ∣ N := dvd_of_one_le_multiplicity (by omega)
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := n76_c108_dvd_both hp h5 (he ▸ Int.natCast_dvd_natCast.2 hd)
    obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (N' : ℤ) = a' ^ 2 + 5 * b' ^ 2 :=
      ⟨(a' ^ 2 + 5 * b' ^ 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
    have hNN : N = p ^ 2 * N' := by
      have : (N : ℤ) = p ^ 2 * N' := by rw [hN', ← he]; ring
      exact_mod_cast this
    have hN0 : N' ≠ 0 := by rintro rfl; rw [mul_zero] at hNN; exact hN hNN
    rw [hNN, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hN0, Nat.multiplicity_prime_pow]
      at hv
    omega
  | succ e ih =>
    intro N a b hN he hv
    have hd : p ∣ N := dvd_of_one_le_multiplicity (by omega)
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := n76_c108_dvd_both hp h5 (he ▸ Int.natCast_dvd_natCast.2 hd)
    obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (N' : ℤ) = a' ^ 2 + 5 * b' ^ 2 :=
      ⟨(a' ^ 2 + 5 * b' ^ 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
    have hNN : N = p ^ 2 * N' := by
      have : (N : ℤ) = p ^ 2 * N' := by rw [hN', ← he]; ring
      exact_mod_cast this
    have hN0 : N' ≠ 0 := by rintro rfl; rw [mul_zero] at hNN; exact hN hNN
    rw [hNN, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hN0, Nat.multiplicity_prime_pow]
      at hv
    exact ih N' a' b' hN0 hN'.symm (by omega)

lemma n76_c108_U_empty {p : ℕ} (hp : p.Prime)
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) {N : ℕ} (hN : N ≠ 0)
    (hv : multiplicity p N % 2 = 1) : n76_U N = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [n76_U, Finset.mem_filter] at hx
  exact n76_c108_descent hp (n76_c108_inert hp h20) (multiplicity p N / 2) N x.1 x.2 hN
    hx.2.2.2 (by omega)

/-! ### The four parts -/

lemma n76_c108_cPhi (r k : ℕ) : coeff k (n25_hΦ r) = n25_cφ (8 * k + r) := by
  simp [n25_hΦ]

lemma n76_c108_cPsi (r k : ℕ) : coeff k (n25_hΨ r) = n25_cψ (8 * k + r) := by
  simp [n25_hΨ]

/-- Part (1). -/
theorem n76_c108_one :
    n76_PCong 8 (n25_hΦ 0) n25_hR1 ∧ n76_PCong 8 (n25_hΨ 2) n25_hR2 ∧
    (∀ k : ℕ, ¬ IsSquare (40 * k + 1) → n25_cφ (8 * k) ≡ 0 [ZMOD 8]) ∧
    (∀ k : ℕ, ¬ IsSquare (40 * k + 9) → n25_cψ (8 * k + 2) ≡ 0 [ZMOD 8]) ∧
    (∀ n : ℕ, n25_cφ (24 * n + 8) ≡ 0 [ZMOD 8]) ∧ (∀ n : ℕ, n25_cψ (24 * n + 18) ≡ 0 [ZMOD 8]) ∧
    (∀ (p : ℕ) (r : ℤ), ¬ IsSquare ((r : ℤ) : ZMod p) → ∀ a : ℕ, 8 ∣ a →
      (5 * a + 1 : ℤ) ≡ r [ZMOD p] → ∀ n : ℕ, n25_cφ (8 * p * n + a) ≡ 0 [ZMOD 8]) ∧
    (∀ (p : ℕ) (r : ℤ), ¬ IsSquare ((r : ℤ) : ZMod p) → ∀ b : ℕ, b % 8 = 2 →
      (5 * b - 1 : ℤ) ≡ r [ZMOD p] → ∀ n : ℕ, n25_cψ (8 * p * n + b) ≡ 0 [ZMOD 8]) := by
  obtain ⟨⟨h0, -, -, -, -⟩, h2, -, -, -, -⟩ := MockTheta.N36.n36_theorem265
  have hA := n76_c108_A h0
  have hB := n76_c108_A h2
  have v1 : ∀ k : ℕ, ¬ IsSquare (40 * k + 1) → n25_cφ (8 * k) ≡ 0 [ZMOD 8] := fun k hk ↦ by
    have := hA k
    rw [n76_c108_cPhi, add_zero, n25_hR1, coeff_mk, n76_c108_R1_zero hk] at this
    exact this
  have v2 : ∀ k : ℕ, ¬ IsSquare (40 * k + 9) → n25_cψ (8 * k + 2) ≡ 0 [ZMOD 8] := fun k hk ↦ by
    have := hB k
    rw [n76_c108_cPsi, n25_hR2, coeff_mk, n76_c108_R2_zero hk] at this
    exact this
  refine ⟨hA, hB, v1, v2, fun n ↦ ?_, fun n ↦ ?_, fun p r hr a ha hc n ↦ ?_,
    fun p r hr b hb hc n ↦ ?_⟩
  · rw [show 24 * n + 8 = 8 * (3 * n + 1) by ring]
    exact v1 _ (n76_c108_not_sq3 (by omega))
  · rw [show 24 * n + 18 = 8 * (3 * n + 2) + 2 by ring]
    exact v2 _ (n76_c108_not_sq3 (by omega))
  · obtain ⟨a', rfl⟩ := ha
    rw [show 8 * p * n + 8 * a' = 8 * (p * n + a') by ring]
    refine v1 _ (n76_c108_not_sqp hr ?_)
    rw [← (ZMod.intCast_eq_intCast_iff _ _ p).2 hc]
    push_cast
    rw [ZMod.natCast_self]; ring
  · obtain ⟨b', rfl⟩ : ∃ b', b = 8 * b' + 2 := ⟨b / 8, by omega⟩
    rw [show 8 * p * n + (8 * b' + 2) = 8 * (p * n + b') + 2 by ring]
    refine v2 _ (n76_c108_not_sqp hr ?_)
    rw [← (ZMod.intCast_eq_intCast_iff _ _ p).2 hc]
    push_cast
    rw [ZMod.natCast_self]; ring

/-- Part (2). -/
theorem n76_c108_two :
    n76_PCong 8 (n25_hΦ 2) (2 * n25_hθ3 * n25_hψd 2 * n25_hR1) ∧
    n76_PCong 8 (n25_hΨ 4) (2 * n25_hθ3 * n25_hψd 2 * n25_hR2) := by
  obtain ⟨⟨-, h0, -, -, -⟩, -, h2, -, -, -⟩ := MockTheta.N36.n36_theorem265
  exact ⟨n76_c108_B h0, n76_c108_B h2⟩

lemma n76_c108_count {c : ℤ} (hc : c = 1 ∨ c = 3) {Rc : ℕ → ℤ}
    (hbox : ∀ n B : ℕ, n ≤ B → ∑ r ∈ Icc (-(B : ℤ)) B,
      (if r * (5 * r - c) = 2 * n then (-1 : ℤ) ^ r.natAbs else 0) = Rc n) {A : ℤ⟦X⟧}
    (hA : n76_PCong 8 A (4 * n25_hψd 4 * PowerSeries.mk Rc)) (k : ℕ) :
    coeff k A ≡ 4 * ((n76_U (40 * k + 20 + c ^ 2)).card : ℤ) [ZMOD 8] := by
  refine (hA k).trans ?_
  rw [mul_assoc, show (4 : ℤ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul,
    n76_c108_coeff c hc Rc hbox k, ← n76_c108_card c hc k]
  exact Int.ModEq.mul_left' (n76_c108_sign_mod c k)

/-- Part (3). -/
theorem n76_c108_three :
    n76_PCong 8 (n25_hΦ 4) (4 * n25_hψd 4 * n25_hR1) ∧
    n76_PCong 8 (n25_hΨ 6) (4 * n25_hψd 4 * n25_hR2) ∧
    (∀ k : ℕ, n25_cφ (8 * k + 4) ≡ 4 * ((n76_U (40 * k + 21)).card : ℤ) [ZMOD 8]) ∧
    (∀ k : ℕ, n25_cψ (8 * k + 6) ≡ 4 * ((n76_U (40 * k + 29)).card : ℤ) [ZMOD 8]) ∧
    (∀ k p : ℕ, p.Prime → (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
      multiplicity p (40 * k + 21) % 2 = 1 → n25_cφ (8 * k + 4) ≡ 0 [ZMOD 8]) ∧
    (∀ k p : ℕ, p.Prime → (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
      multiplicity p (40 * k + 29) % 2 = 1 → n25_cψ (8 * k + 6) ≡ 0 [ZMOD 8]) := by
  obtain ⟨⟨-, -, h0, -, -⟩, -, -, h2, -, -⟩ := MockTheta.N36.n36_theorem265
  have hA := n76_c108_C h0
  have hB := n76_c108_C h2
  have c1 : ∀ k : ℕ, n25_cφ (8 * k + 4) ≡ 4 * ((n76_U (40 * k + 21)).card : ℤ) [ZMOD 8] := by
    intro k
    have := n76_c108_count (Or.inl rfl) (fun n B hB ↦ n25_hR1c_box hB) hA k
    rw [n76_c108_cPhi, show (40 * (k : ℤ) + 20 + 1 ^ 2) = 40 * k + 21 by ring] at this
    exact this
  have c2 : ∀ k : ℕ, n25_cψ (8 * k + 6) ≡ 4 * ((n76_U (40 * k + 29)).card : ℤ) [ZMOD 8] := by
    intro k
    have := n76_c108_count (Or.inr rfl) (fun n B hB ↦ n25_hR2c_box hB) hB k
    rw [n76_c108_cPsi, show (40 * (k : ℤ) + 20 + 3 ^ 2) = 40 * k + 29 by ring] at this
    exact this
  refine ⟨hA, hB, c1, c2, fun k p hp h20 hv ↦ ?_, fun k p hp h20 hv ↦ ?_⟩
  · have := c1 k
    have he := n76_c108_U_empty hp h20 (N := 40 * k + 21) (by omega) hv
    push_cast at he
    rwa [he, Finset.card_empty, Nat.cast_zero, mul_zero] at this
  · have := c2 k
    have he := n76_c108_U_empty hp h20 (N := 40 * k + 29) (by omega) hv
    push_cast at he
    rwa [he, Finset.card_empty, Nat.cast_zero, mul_zero] at this

/-- Part (4). -/
theorem n76_c108_four :
    n76_PCong 8 (n25_hΦ 5) (4 * n25_hψ * n25_hψd 4 * n25_hR1) ∧
    n76_PCong 8 (n25_hΨ 7) (4 * n25_hψ * n25_hψd 4 * n25_hR2) := by
  obtain ⟨⟨-, -, -, -, h0⟩, -, -, -, -, h2⟩ := MockTheta.N36.n36_theorem265
  exact ⟨n76_c108_D h0, n76_c108_D h2⟩

/-- **v245 Corollary 108.** In `ℤ[[q]]`, coefficientwise modulo `8`
(`Φ_r = Σ_k c(φ₁₀; 8k + r)q^k`, `Ψ_r = Σ_k c(ψ₁₀; 8k + r)q^k`, `R₁ = (q², q³, q⁵; q⁵)_∞`,
`R₂ = (q, q⁴, q⁵; q⁵)_∞`):
1. `Φ₀ ≡ R₁`, `Ψ₂ ≡ R₂`; so `c(φ₁₀; 8k) ≡ 0` if `40k + 1` is not a square, `c(ψ₁₀; 8k + 2) ≡ 0`
   if `40k + 9` is not a square; `c(φ₁₀; 24n + 8) ≡ c(ψ₁₀; 24n + 18) ≡ 0`; and
   `c(φ₁₀; 8pn + a) ≡ 0` for `8 ∣ a`, `5a + 1 ≡ r (mod p)`, `c(ψ₁₀; 8pn + b) ≡ 0` for
   `b ≡ 2 (mod 8)`, `5b − 1 ≡ r (mod p)`, `r` a nonresidue modulo `p`;
2. `Φ₂ ≡ 2θ₃ψ(q²)R₁`, `Ψ₄ ≡ 2θ₃ψ(q²)R₂`;
3. `Φ₄ ≡ 4ψ(q⁴)R₁`, `Ψ₆ ≡ 4ψ(q⁴)R₂`; `c(φ₁₀; 8k + 4) ≡ 4·#{(a, b) ∈ ℤ²_{>0} : a odd, b even,
   a² + 5b² = 40k + 21}` and `c(ψ₁₀; 8k + 6) ≡ 4·#{…, a² + 5b² = 40k + 29}`, so both are
   `≡ 0` when `40k + 21`, resp. `40k + 29`, is divisible to an odd power by a prime
   `p ≡ 11, 13, 17, 19 (mod 20)`;
4. `Φ₅ ≡ 4ψ(q)ψ(q⁴)R₁`, `Ψ₇ ≡ 4ψ(q)ψ(q⁴)R₂`.

Scope: the series are those of `N36.n36_theorem265` (`R₁ = Σ_r (−1)^r q^{r(5r−1)/2}`,
`R₂ = Σ_r (−1)^r q^{r(5r−3)/2}`, the products by Jacobi's triple product), `θ₃ = n25_hθ3`,
`ψ(q^d) = n25_hψd d`; "`≡ (mod 8)` in `ℤ[[q]]`" is `n76_PCong 8` (all coefficients). In the
nonresidue progressions `p` is any modulus and "`r` a nonresidue" is `¬ IsSquare (r : ℤ/p)` (the
text: `p ≠ 5` an odd prime); the counts are over `1 ≤ a, b ≤ M` (no loss, `a² + 5b² = M`).
[formalises: v245 Corollary 108] -/
theorem n76_corollary108 :
    (n76_PCong 8 (n25_hΦ 0) n25_hR1 ∧ n76_PCong 8 (n25_hΨ 2) n25_hR2 ∧
      (∀ k : ℕ, ¬ IsSquare (40 * k + 1) → n25_cφ (8 * k) ≡ 0 [ZMOD 8]) ∧
      (∀ k : ℕ, ¬ IsSquare (40 * k + 9) → n25_cψ (8 * k + 2) ≡ 0 [ZMOD 8]) ∧
      (∀ n : ℕ, n25_cφ (24 * n + 8) ≡ 0 [ZMOD 8]) ∧
      (∀ n : ℕ, n25_cψ (24 * n + 18) ≡ 0 [ZMOD 8]) ∧
      (∀ (p : ℕ) (r : ℤ), ¬ IsSquare ((r : ℤ) : ZMod p) → ∀ a : ℕ, 8 ∣ a →
        (5 * a + 1 : ℤ) ≡ r [ZMOD p] → ∀ n : ℕ, n25_cφ (8 * p * n + a) ≡ 0 [ZMOD 8]) ∧
      (∀ (p : ℕ) (r : ℤ), ¬ IsSquare ((r : ℤ) : ZMod p) → ∀ b : ℕ, b % 8 = 2 →
        (5 * b - 1 : ℤ) ≡ r [ZMOD p] → ∀ n : ℕ, n25_cψ (8 * p * n + b) ≡ 0 [ZMOD 8])) ∧
    (n76_PCong 8 (n25_hΦ 2) (2 * n25_hθ3 * n25_hψd 2 * n25_hR1) ∧
      n76_PCong 8 (n25_hΨ 4) (2 * n25_hθ3 * n25_hψd 2 * n25_hR2)) ∧
    (n76_PCong 8 (n25_hΦ 4) (4 * n25_hψd 4 * n25_hR1) ∧
      n76_PCong 8 (n25_hΨ 6) (4 * n25_hψd 4 * n25_hR2) ∧
      (∀ k : ℕ, n25_cφ (8 * k + 4) ≡ 4 * ((n76_U (40 * k + 21)).card : ℤ) [ZMOD 8]) ∧
      (∀ k : ℕ, n25_cψ (8 * k + 6) ≡ 4 * ((n76_U (40 * k + 29)).card : ℤ) [ZMOD 8]) ∧
      (∀ k p : ℕ, p.Prime → (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
        multiplicity p (40 * k + 21) % 2 = 1 → n25_cφ (8 * k + 4) ≡ 0 [ZMOD 8]) ∧
      (∀ k p : ℕ, p.Prime → (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
        multiplicity p (40 * k + 29) % 2 = 1 → n25_cψ (8 * k + 6) ≡ 0 [ZMOD 8])) ∧
    (n76_PCong 8 (n25_hΦ 5) (4 * n25_hψ * n25_hψd 4 * n25_hR1) ∧
      n76_PCong 8 (n25_hΨ 7) (4 * n25_hψ * n25_hψd 4 * n25_hR2)) :=
  ⟨n76_c108_one, n76_c108_two, n76_c108_three, n76_c108_four⟩

end MockTheta.N76
