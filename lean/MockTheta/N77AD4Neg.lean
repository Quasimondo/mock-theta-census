module

public import MockTheta.N77AD3Cor157a
import Mathlib.Tactic

/-!
# v288 Corollary 157 (2): `𝒞₁(−e^{∓t}) → 1` and `𝒞₂(−e^{∓t}) → 1`

With `q = −a`, `0 < a < 1`, the `n`-th terms of the defining series are products:

* inside, `qᵏ·u(q^{k+1})` for `𝒞₁` and `qᵏ·r(q^{k+1})` for `𝒞₂`;
* outside (at `1/q`), `q·u(q^{k+1})` for `𝒞₁` and `q·r(q^{k+1})` for `𝒞₂`,

where `u(z) = (1 + z)/(1 − z + z²) = (1 + z)²/(1 + z³)` and `r(z) = (1 + z)/(1 + z + z²)`
(`n77_ad2_r`). At `a = 1` the factor `k = 0` vanishes (`u(−1) = r(−1) = 0`), so every term with
`n ≥ 1` tends to `0`. Domination: the factors with odd index `2j + 1` are small, so we pair
them with the next one (`n77_ad4_abs_prod_le`). Inside, every pair is at most `1/2` in absolute
value (`6x(1 − x) ≤ 1 + x + x²`, `1 + y ≤ 3(1 − y + y²)`); outside, every pair is at most `a²`
and at most `6/7` while `a^{2j+1} ≥ 1/2`, which gives the majorant `(6/7)^{⌊√⌊n/2⌋⌋}` as in
`N77AD3Cor157a`. Tannery's theorem gives the limit `1` (the `n = 0` term).
-/

@[expose] public section

open Finset Filter Topology Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `u(z) = (1 + z)/(1 − z + z²)`. -/
def n77_ad4_u (z : ℝ) : ℝ := (1 + z) / (1 - z + z ^ 2)

/-- Inside factor `(−a)ᵏ·w((−a)^{k+1})`. -/
def n77_ad4_fi (w : ℝ → ℝ) (a : ℝ) (k : ℕ) : ℝ := (-a) ^ k * w ((-a) ^ (k + 1))

/-- Outside factor `(−a)·w((−a)^{k+1})`. -/
def n77_ad4_fo (w : ℝ → ℝ) (a : ℝ) (k : ℕ) : ℝ := (-a) * w ((-a) ^ (k + 1))

/-! ### Products of pairs -/

lemma n77_ad4_prod_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ range (2 * m), f k = ∏ j ∈ range m, (f (2 * j) * f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ, mul_assoc]

lemma n77_ad4_abs_prod_le (f : ℕ → ℝ) (B : ℕ → ℝ) (h1 : ∀ j, |f (2 * j)| ≤ 1)
    (h2 : ∀ j, |f (2 * j) * f (2 * j + 1)| ≤ B j) (n : ℕ) :
    |∏ k ∈ range n, f k| ≤ ∏ j ∈ range (n / 2), B j := by
  have hP : ∀ m, |∏ k ∈ range (2 * m), f k| ≤ ∏ j ∈ range m, B j := by
    intro m
    rw [n77_ad4_prod_two_mul, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ h2 j
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * m / 2 = m by omega]; exact hP m
  · rw [show (2 * m + 1) / 2 = m by omega, prod_range_succ, abs_mul]
    calc |∏ k ∈ range (2 * m), f k| * |f (2 * m)| ≤ (∏ j ∈ range m, B j) * 1 :=
          mul_le_mul (hP m) (h1 m) (abs_nonneg _) ((abs_nonneg _).trans (hP m))
      _ = _ := mul_one _

lemma n77_ad4_summable_half {g : ℕ → ℝ} (hg : Summable g) : Summable fun n : ℕ ↦ g (n / 2) := by
  refine Summable.even_add_odd ?_ ?_
  · simpa [show ∀ k : ℕ, 2 * k / 2 = k by intro k; omega] using hg
  · simpa [show ∀ k : ℕ, (2 * k + 1) / 2 = k by intro k; omega] using hg

/-- A product of pair bounds `B j ≤ a²`, `B j ≤ 6/7` while `a^{2j+1} ≥ 1/2`. -/
lemma n77_ad4_prod_B_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    (hBa : ∀ j, B j ≤ a ^ 2) (hB6 : ∀ j, 1 / 2 ≤ a ^ (2 * j + 1) → B j ≤ 6 / 7) (p : ℕ) :
    ∏ j ∈ range p, B j ≤ (6 / 7) ^ Nat.sqrt p := by
  set m := Nat.sqrt p
  have hmp : m ≤ p := Nat.sqrt_le_self p
  have hm2 : m * m ≤ p := Nat.sqrt_le p
  have hB1 : ∀ j, B j ≤ 1 := fun j ↦ (hBa j).trans (pow_le_one₀ ha0.le ha1.le)
  rcases le_or_gt (1 / 2) (a ^ (2 * m)) with h | h
  · rw [← Finset.prod_range_mul_prod_Ico _ hmp]
    have e1 : ∏ j ∈ range m, B j ≤ ∏ j ∈ range m, (6 / 7 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ hB0 j) fun j hj ↦ hB6 j ?_
      have hj' : 2 * j + 1 ≤ 2 * m := by have := Finset.mem_range.1 hj; omega
      exact h.trans (pow_le_pow_of_le_one ha0.le ha1.le hj')
    have e2 : ∏ j ∈ Ico m p, B j ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ hB0 j) fun j _ ↦ hB1 j
    rw [Finset.prod_const, Finset.card_range] at e1
    calc _ ≤ (6 / 7 : ℝ) ^ m * 1 :=
          mul_le_mul e1 e2 (Finset.prod_nonneg fun j _ ↦ hB0 j) (by positivity)
      _ = _ := mul_one _
  · calc ∏ j ∈ range p, B j ≤ ∏ j ∈ range p, a ^ 2 :=
          Finset.prod_le_prod₀ (fun j _ ↦ hB0 j) fun j _ ↦ hBa j
      _ = a ^ (2 * p) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      _ ≤ a ^ (2 * m * m) := pow_le_pow_of_le_one ha0.le ha1.le (by nlinarith)
      _ = (a ^ (2 * m)) ^ m := by rw [← pow_mul]
      _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (pow_pos ha0 _).le h.le m
      _ ≤ (6 / 7) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-! ### Elementary bounds -/

lemma n77_ad4_u_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ n77_ad4_u (-x) ∧ n77_ad4_u (-x) ≤ 1 ∧ 6 * x * n77_ad4_u (-x) ≤ 1 ∧
      (1 / 2 ≤ x → n77_ad4_u (-x) ≤ 2 / 7) := by
  have hd : 0 < 1 - -x + (-x) ^ 2 := by nlinarith
  unfold n77_ad4_u
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by nlinarith), ?_, fun h ↦ ?_⟩
  · rw [← mul_div_assoc, div_le_one hd]; nlinarith [sq_nonneg (x - 5 / 14)]
  · rw [div_le_iff₀ hd]; nlinarith

lemma n77_ad4_u_pos {y : ℝ} (hy0 : 0 ≤ y) : 0 ≤ n77_ad4_u y ∧ n77_ad4_u y ≤ 3 := by
  have hd : 0 < 1 - y + y ^ 2 := by nlinarith
  unfold n77_ad4_u
  exact ⟨div_nonneg (by linarith) hd.le, by rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (y - 2 / 3)]⟩

lemma n77_ad4_uu {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    n77_ad4_u (-x) * n77_ad4_u y ≤ 1 := by
  have hd1 : 0 < 1 - -x + (-x) ^ 2 := by nlinarith
  have hd2 : 0 < 1 - y + y ^ 2 := by nlinarith
  unfold n77_ad4_u
  rw [div_mul_div_comm, div_le_one (mul_pos hd1 hd2)]
  nlinarith [mul_nonneg hy0 (sub_nonneg.2 hyx), mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx1),
    mul_nonneg (sq_nonneg x) (sq_nonneg y), mul_nonneg (sq_nonneg y) (hy0.trans hyx)]

lemma n77_ad4_r_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ n77_ad2_r (-x) ∧ n77_ad2_r (-x) ≤ 1 ∧ 3 * x * n77_ad2_r (-x) ≤ 1 ∧
      (1 / 2 ≤ x → n77_ad2_r (-x) ≤ 2 / 3) := by
  have hd : 0 < 1 + -x + (-x) ^ 2 := by nlinarith
  unfold n77_ad2_r
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by nlinarith), ?_, fun h ↦ ?_⟩
  · rw [← mul_div_assoc, div_le_one hd]; nlinarith [sq_nonneg (2 * x - 1)]
  · rw [div_le_iff₀ hd]; nlinarith

/-! ### Pair bounds for `q = −a` -/

lemma n77_ad4_pow_facts {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    (-a) ^ (2 * j) = a ^ (2 * j) ∧ (-a) ^ (2 * j + 1) = -a ^ (2 * j + 1) ∧
      (-a) ^ (2 * j + 1 + 1) = a * a ^ (2 * j + 1) ∧ 0 ≤ a ^ (2 * j) ∧ a ^ (2 * j) ≤ 1 ∧
      0 ≤ a ^ (2 * j + 1) ∧ a ^ (2 * j + 1) ≤ 1 ∧ 0 ≤ a * a ^ (2 * j + 1) ∧
      a * a ^ (2 * j + 1) ≤ a ^ (2 * j + 1) := by
  have h1 : (-a) ^ (2 * j) = a ^ (2 * j) := (even_two_mul j).neg_pow a
  have h2 : (-a) ^ (2 * j + 1) = -a ^ (2 * j + 1) := (odd_two_mul_add_one j).neg_pow a
  refine ⟨h1, h2, ?_, (pow_pos ha0 _).le, pow_le_one₀ ha0.le ha1.le, (pow_pos ha0 _).le,
    pow_le_one₀ ha0.le ha1.le, (mul_pos ha0 (pow_pos ha0 _)).le,
    mul_le_of_le_one_left (pow_pos ha0 _).le ha1.le⟩
  rw [pow_succ, h2]; ring

lemma n77_ad4_pairs_C1i {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    |n77_ad4_fi n77_ad4_u a (2 * j)| ≤ 1 ∧
      |n77_ad4_fi n77_ad4_u a (2 * j) * n77_ad4_fi n77_ad4_u a (2 * j + 1)| ≤ 1 / 2 := by
  obtain ⟨e0, e1, e2, p0, p1, x0, x1, y0, yx⟩ := n77_ad4_pow_facts ha0 ha1 j
  obtain ⟨u0, u1, u6, -⟩ := n77_ad4_u_neg x0 x1
  obtain ⟨v0, v3⟩ := n77_ad4_u_pos y0
  unfold n77_ad4_fi
  rw [e0, e1, e2]
  set x := a ^ (2 * j + 1)
  set p := a ^ (2 * j)
  constructor
  · rw [abs_of_nonneg (mul_nonneg p0 u0)]; nlinarith
  · rw [show p * n77_ad4_u (-x) * (-x * n77_ad4_u (a * x)) =
      -(p * (x * n77_ad4_u (-x)) * n77_ad4_u (a * x)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    have hx : x * n77_ad4_u (-x) ≤ 1 / 6 := by linarith
    calc p * (x * n77_ad4_u (-x)) * n77_ad4_u (a * x) ≤ 1 * (1 / 6) * 3 := by gcongr
      _ = 1 / 2 := by norm_num

lemma n77_ad4_pairs_C2i {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    |n77_ad4_fi n77_ad2_r a (2 * j)| ≤ 1 ∧
      |n77_ad4_fi n77_ad2_r a (2 * j) * n77_ad4_fi n77_ad2_r a (2 * j + 1)| ≤ 1 / 2 := by
  obtain ⟨e0, e1, e2, p0, p1, x0, x1, y0, yx⟩ := n77_ad4_pow_facts ha0 ha1 j
  obtain ⟨u0, u1, u3, -⟩ := n77_ad4_r_neg x0 x1
  have v0 := n77_ad2_r_nonneg y0
  have v1 := n77_ad2_r_le_one y0
  unfold n77_ad4_fi
  rw [e0, e1, e2]
  set x := a ^ (2 * j + 1)
  set p := a ^ (2 * j)
  constructor
  · rw [abs_of_nonneg (mul_nonneg p0 u0)]; nlinarith
  · rw [show p * n77_ad2_r (-x) * (-x * n77_ad2_r (a * x)) =
      -(p * (x * n77_ad2_r (-x)) * n77_ad2_r (a * x)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    have hx : x * n77_ad2_r (-x) ≤ 1 / 3 := by linarith
    calc p * (x * n77_ad2_r (-x)) * n77_ad2_r (a * x) ≤ 1 * (1 / 3) * 1 := by gcongr
      _ ≤ 1 / 2 := by norm_num

/-- Outside pair bound for `𝒞₁`. -/
def n77_ad4_B (a : ℝ) (j : ℕ) : ℝ := if 1 / 2 ≤ a ^ (2 * j + 1) then min (6 / 7) (a ^ 2) else a ^ 2

lemma n77_ad4_B_props {a : ℝ} (ha0 : 0 < a) :
    (∀ j, 0 ≤ n77_ad4_B a j) ∧ (∀ j, n77_ad4_B a j ≤ a ^ 2) ∧
      ∀ j, 1 / 2 ≤ a ^ (2 * j + 1) → n77_ad4_B a j ≤ 6 / 7 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j h ↦ ?_⟩
  · unfold n77_ad4_B; split_ifs <;> positivity
  · unfold n77_ad4_B; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  · unfold n77_ad4_B; split_ifs <;> exact min_le_left _ _

lemma n77_ad4_pairs_C1o {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    |n77_ad4_fo n77_ad4_u a (2 * j)| ≤ 1 ∧
      |n77_ad4_fo n77_ad4_u a (2 * j) * n77_ad4_fo n77_ad4_u a (2 * j + 1)| ≤
        n77_ad4_B a j := by
  obtain ⟨-, e1, e2, -, -, x0, x1, y0, yx⟩ := n77_ad4_pow_facts ha0 ha1 j
  obtain ⟨u0, u1, -, u27⟩ := n77_ad4_u_neg x0 x1
  obtain ⟨v0, v3⟩ := n77_ad4_u_pos y0
  have huu := n77_ad4_uu y0 yx x1
  unfold n77_ad4_fo
  rw [e1, e2]
  set x := a ^ (2 * j + 1)
  constructor
  · rw [abs_mul, abs_neg, abs_of_pos ha0, abs_of_nonneg u0]; nlinarith
  · rw [show -a * n77_ad4_u (-x) * (-a * n77_ad4_u (a * x)) =
      a ^ 2 * (n77_ad4_u (-x) * n77_ad4_u (a * x)) by ring, abs_of_nonneg (by positivity)]
    have hA : a ^ 2 * (n77_ad4_u (-x) * n77_ad4_u (a * x)) ≤ a ^ 2 := by
      calc _ ≤ a ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    unfold n77_ad4_B
    split_ifs with h
    · refine le_min ?_ hA
      have := u27 h
      calc a ^ 2 * (n77_ad4_u (-x) * n77_ad4_u (a * x)) ≤ 1 * (2 / 7 * 3) := by
            gcongr
            · exact pow_le_one₀ ha0.le ha1.le
        _ = 6 / 7 := by norm_num
    · exact hA

lemma n77_ad4_pairs_C2o {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    |n77_ad4_fo n77_ad2_r a (2 * j)| ≤ 1 ∧
      |n77_ad4_fo n77_ad2_r a (2 * j) * n77_ad4_fo n77_ad2_r a (2 * j + 1)| ≤
        n77_ad4_B a j := by
  obtain ⟨-, e1, e2, -, -, x0, x1, y0, yx⟩ := n77_ad4_pow_facts ha0 ha1 j
  obtain ⟨u0, u1, -, u23⟩ := n77_ad4_r_neg x0 x1
  have v0 := n77_ad2_r_nonneg y0
  have v1 := n77_ad2_r_le_one y0
  unfold n77_ad4_fo
  rw [e1, e2]
  set x := a ^ (2 * j + 1)
  constructor
  · rw [abs_mul, abs_neg, abs_of_pos ha0, abs_of_nonneg u0]; nlinarith
  · rw [show -a * n77_ad2_r (-x) * (-a * n77_ad2_r (a * x)) =
      a ^ 2 * (n77_ad2_r (-x) * n77_ad2_r (a * x)) by ring, abs_of_nonneg (by positivity)]
    have hA : a ^ 2 * (n77_ad2_r (-x) * n77_ad2_r (a * x)) ≤ a ^ 2 := by
      calc _ ≤ a ^ 2 * (1 * 1) := by gcongr
        _ = _ := by ring
    unfold n77_ad4_B
    split_ifs with h
    · refine le_min ?_ hA
      have := u23 h
      calc a ^ 2 * (n77_ad2_r (-x) * n77_ad2_r (a * x)) ≤ 1 * (2 / 3 * 1) := by
            gcongr
            · exact pow_le_one₀ ha0.le ha1.le
        _ ≤ 6 / 7 := by norm_num
    · exact hA

/-! ### Majorants -/

lemma n77_ad4_dom_in {f : ℝ → ℕ → ℝ} {a : ℝ}
    (hp : ∀ j, |f a (2 * j)| ≤ 1 ∧ |f a (2 * j) * f a (2 * j + 1)| ≤ 1 / 2) (n : ℕ) :
    |∏ k ∈ range n, f a k| ≤ (1 / 2) ^ (n / 2) := by
  have := n77_ad4_abs_prod_le (f a) (fun _ ↦ 1 / 2) (fun j ↦ (hp j).1) (fun j ↦ (hp j).2) n
  simpa [Finset.prod_const] using this

lemma n77_ad4_dom_out {f : ℝ → ℕ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp : ∀ j, |f a (2 * j)| ≤ 1 ∧ |f a (2 * j) * f a (2 * j + 1)| ≤ n77_ad4_B a j) (n : ℕ) :
    |∏ k ∈ range n, f a k| ≤ (6 / 7) ^ Nat.sqrt (n / 2) := by
  obtain ⟨b0, ba, b6⟩ := n77_ad4_B_props ha0
  exact (n77_ad4_abs_prod_le (f a) _ (fun j ↦ (hp j).1) (fun j ↦ (hp j).2) n).trans
    (n77_ad4_prod_B_le ha0 ha1 _ b0 ba b6 _)

/-! ### Limits of the factors at `a = 1` -/

lemma n77_ad4_den_pos (k : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    1 - (-1 : ℝ) ^ (k + 1) + s * ((-1 : ℝ) ^ (k + 1)) ^ 2 ≠ 0 ∧
      1 + (-1 : ℝ) ^ (k + 1) + ((-1 : ℝ) ^ (k + 1)) ^ 2 ≠ 0 := by
  rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> rw [h] <;> rcases hs with rfl | rfl <;>
    norm_num

lemma n77_ad4_cont_u (k : ℕ) : ContinuousAt (fun a : ℝ ↦ n77_ad4_u ((-a) ^ (k + 1))) 1 := by
  unfold n77_ad4_u
  refine (continuousAt_const.add (continuousAt_id.neg.pow _)).div
    ((continuousAt_const.sub (continuousAt_id.neg.pow _)).add
      ((continuousAt_id.neg.pow _).pow 2)) ?_
  simpa using (n77_ad4_den_pos k 1 (Or.inl rfl)).1

lemma n77_ad4_cont_r (k : ℕ) : ContinuousAt (fun a : ℝ ↦ n77_ad2_r ((-a) ^ (k + 1))) 1 := by
  unfold n77_ad2_r
  refine (continuousAt_const.add (continuousAt_id.neg.pow _)).div
    ((continuousAt_const.add (continuousAt_id.neg.pow _)).add
      ((continuousAt_id.neg.pow _).pow 2)) ?_
  simpa using (n77_ad4_den_pos k 1 (Or.inl rfl)).2

lemma n77_ad4_prod_tendsto {f : ℝ → ℕ → ℝ} (hc : ∀ k, ContinuousAt (fun a ↦ f a k) 1)
    (h0 : f 1 0 = 0) (n : ℕ) :
    Tendsto (fun a : ℝ ↦ ((∏ k ∈ range n, f a k : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (if n = 0 then 1 else 0)) := by
  have hT : Tendsto (fun a : ℝ ↦ ∏ k ∈ range n, f a k) (𝓝 1) (𝓝 (∏ k ∈ range n, f 1 k)) :=
    tendsto_finsetProd _ fun k _ ↦ (hc k).tendsto
  have hv : ((∏ k ∈ range n, f 1 k : ℝ) : ℂ) = if n = 0 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.prod_eq_zero (Finset.mem_range.2 hn) h0, ofReal_zero]; simp [hn.ne']
  rw [← hv]
  exact ((continuous_ofReal.tendsto _).comp hT).mono_left nhdsWithin_le_nhds

/-- Tannery's theorem for the products: the sum tends to `1`. -/
lemma n77_ad4_tsum_tendsto {f : ℝ → ℕ → ℝ} {D : ℕ → ℝ} (hD : Summable D)
    (hc : ∀ k, ContinuousAt (fun a ↦ f a k) 1) (h0 : f 1 0 = 0)
    (hdom : ∀ a, 0 < a → a < 1 → ∀ n, |∏ k ∈ range n, f a k| ≤ D n) :
    Tendsto (fun a : ℝ ↦ ∑' n : ℕ, ((∏ k ∈ range n, f a k : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha using ha
  have hg : ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  rw [← hg]
  exact tendsto_tsum_of_dominated_convergence (bound := D) hD
    (fun n ↦ n77_ad4_prod_tendsto hc h0 n)
    (hev.mono fun a ha n ↦ by rw [norm_real, Real.norm_eq_abs]; exact hdom a ha.1 ha.2 n)

/-! ### The terms as products -/

lemma n77_ad4_pow_choose (z : ℂ) (n : ℕ) : z ^ n.choose 2 = ∏ k ∈ range n, z ^ k := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

lemma n77_ad4_term_C1i {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (-(a : ℂ)) ^ n.choose 2 * (-(-(a : ℂ)); -(a : ℂ))_n ^ 2 /
      (-(-(a : ℂ)) ^ 3; (-(a : ℂ)) ^ 3)_n =
        ((∏ k ∈ range n, n77_ad4_fi n77_ad4_u a k : ℝ) : ℂ) := by
  rw [n77_ad4_pow_choose, qPochhammer, qPochhammer, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set x : ℝ := (-a) ^ (k + 1) with hx
  have hxa : |x| < 1 := by
    rw [hx, abs_pow, abs_neg, abs_of_pos ha0]; exact pow_lt_one₀ ha0.le ha1 (by omega)
  have h1 : (1 : ℝ) + x ≠ 0 := by intro h; rw [abs_lt] at hxa; linarith
  have h2 : (1 : ℝ) - x + x ^ 2 ≠ 0 := by nlinarith [abs_lt.1 hxa]
  have h3 : (1 : ℝ) + x ^ 3 ≠ 0 := by
    rw [show (1 : ℝ) + x ^ 3 = (1 + x) * (1 - x + x ^ 2) by ring]; exact mul_ne_zero h1 h2
  have ex : (-(a : ℂ)) ^ (k + 1) = (x : ℂ) := by rw [hx]; push_cast; rfl
  have e1 : 1 - -(-(a : ℂ)) * (-(a : ℂ)) ^ k = 1 + (x : ℂ) := by
    rw [← ex]; generalize (-(a : ℂ)) = z; ring
  have e2 : 1 - -(-(a : ℂ)) ^ 3 * ((-(a : ℂ)) ^ 3) ^ k = 1 + (x : ℂ) ^ 3 := by
    rw [← ex]; generalize (-(a : ℂ)) = z; ring
  rw [e1, e2, n77_ad4_fi, n77_ad4_u, ← hx]
  push_cast
  have h1' : (1 : ℂ) + x ≠ 0 := by exact_mod_cast h1
  have h2' : (1 : ℂ) - x + x ^ 2 ≠ 0 := by exact_mod_cast h2
  have h3' : (1 : ℂ) + x ^ 3 ≠ 0 := by exact_mod_cast h3
  rw [show (1 : ℂ) + (x : ℂ) ^ 3 = (1 + x) * (1 - x + x ^ 2) by ring]
  field_simp

lemma n77_ad4_term_C2i {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (-(a : ℂ)) ^ n.choose 2 * ((-(a : ℂ)) ^ 2; (-(a : ℂ)) ^ 2)_n /
      ((-(a : ℂ)) ^ 3; (-(a : ℂ)) ^ 3)_n =
        ((∏ k ∈ range n, n77_ad4_fi n77_ad2_r a k : ℝ) : ℂ) := by
  rw [n77_ad4_pow_choose, qPochhammer, qPochhammer, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set x : ℝ := (-a) ^ (k + 1) with hx
  have hxa : |x| < 1 := by
    rw [hx, abs_pow, abs_neg, abs_of_pos ha0]; exact pow_lt_one₀ ha0.le ha1 (by omega)
  have h1 : (1 : ℝ) - x ≠ 0 := by intro h; rw [abs_lt] at hxa; linarith
  have h2 : (1 : ℝ) + x + x ^ 2 ≠ 0 := by nlinarith [abs_lt.1 hxa]
  have ex : (-(a : ℂ)) ^ (k + 1) = (x : ℂ) := by rw [hx]; push_cast; rfl
  have e1 : 1 - (-(a : ℂ)) ^ 2 * ((-(a : ℂ)) ^ 2) ^ k = 1 - (x : ℂ) ^ 2 := by
    rw [← ex]; generalize (-(a : ℂ)) = z; ring
  have e2 : 1 - (-(a : ℂ)) ^ 3 * ((-(a : ℂ)) ^ 3) ^ k = 1 - (x : ℂ) ^ 3 := by
    rw [← ex]; generalize (-(a : ℂ)) = z; ring
  rw [e1, e2, n77_ad4_fi, n77_ad2_r, ← hx]
  push_cast
  have h1' : (1 : ℂ) - x ≠ 0 := by exact_mod_cast h1
  have h2' : (1 : ℂ) + x + x ^ 2 ≠ 0 := by exact_mod_cast h2
  rw [show (1 : ℂ) - (x : ℂ) ^ 2 = (1 - x) * (1 + x) by ring,
    show (1 : ℂ) - (x : ℂ) ^ 3 = (1 - x) * (1 + x + x ^ 2) by ring]
  field_simp

lemma n77_ad4_term_C1o {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (-(a : ℂ))⁻¹ ^ n.choose 2 * (-(-(a : ℂ))⁻¹; (-(a : ℂ))⁻¹)_n ^ 2 /
      (-(-(a : ℂ))⁻¹ ^ 3; (-(a : ℂ))⁻¹ ^ 3)_n =
        ((∏ k ∈ range n, n77_ad4_fo n77_ad4_u a k : ℝ) : ℂ) := by
  rw [n77_ad4_pow_choose, qPochhammer, qPochhammer, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set x : ℝ := (-a) ^ (k + 1) with hx
  have hxa : |x| < 1 := by
    rw [hx, abs_pow, abs_neg, abs_of_pos ha0]; exact pow_lt_one₀ ha0.le ha1 (by omega)
  have hx0 : x ≠ 0 := by rw [hx]; exact pow_ne_zero _ (neg_ne_zero.2 ha0.ne')
  have h1 : (1 : ℝ) + x ≠ 0 := by intro h; rw [abs_lt] at hxa; linarith
  have h2 : (1 : ℝ) - x + x ^ 2 ≠ 0 := by nlinarith [abs_lt.1 hxa]
  have ha : (-(a : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast ha0.ne')
  have ex : (-(a : ℂ)) ^ (k + 1) = (x : ℂ) := by rw [hx]; push_cast; rfl
  have ek : (-(a : ℂ))⁻¹ ^ k = (-(a : ℂ)) * (x : ℂ)⁻¹ := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  have e1 : 1 - -(-(a : ℂ))⁻¹ * (-(a : ℂ))⁻¹ ^ k = 1 + (x : ℂ)⁻¹ := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  have e2 : 1 - -(-(a : ℂ))⁻¹ ^ 3 * ((-(a : ℂ))⁻¹ ^ 3) ^ k = 1 + ((x : ℂ)⁻¹) ^ 3 := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  rw [e1, e2, ek, n77_ad4_fo, n77_ad4_u, ← hx]
  push_cast
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have h1' : (1 : ℂ) + x ≠ 0 := by exact_mod_cast h1
  have h2' : (1 : ℂ) - x + x ^ 2 ≠ 0 := by exact_mod_cast h2
  have h3' : (x : ℂ) ^ 3 + 1 ≠ 0 := by
    rw [show (x : ℂ) ^ 3 + 1 = (1 + x) * (1 - x + x ^ 2) by ring]; exact mul_ne_zero h1' h2'
  rw [show (1 : ℂ) + (x : ℂ)⁻¹ = (1 + x) / x by field_simp; ring,
    show (1 : ℂ) + ((x : ℂ)⁻¹) ^ 3 = (1 + x) * (1 - x + x ^ 2) / x ^ 3 by field_simp; ring]
  field_simp

lemma n77_ad4_term_C2o {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (-(a : ℂ))⁻¹ ^ n.choose 2 * ((-(a : ℂ))⁻¹ ^ 2; (-(a : ℂ))⁻¹ ^ 2)_n /
      ((-(a : ℂ))⁻¹ ^ 3; (-(a : ℂ))⁻¹ ^ 3)_n =
        ((∏ k ∈ range n, n77_ad4_fo n77_ad2_r a k : ℝ) : ℂ) := by
  rw [n77_ad4_pow_choose, qPochhammer, qPochhammer, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set x : ℝ := (-a) ^ (k + 1) with hx
  have hxa : |x| < 1 := by
    rw [hx, abs_pow, abs_neg, abs_of_pos ha0]; exact pow_lt_one₀ ha0.le ha1 (by omega)
  have hx0 : x ≠ 0 := by rw [hx]; exact pow_ne_zero _ (neg_ne_zero.2 ha0.ne')
  have h1 : (1 : ℝ) - x ≠ 0 := by intro h; rw [abs_lt] at hxa; linarith
  have h2 : (1 : ℝ) + x + x ^ 2 ≠ 0 := by nlinarith [abs_lt.1 hxa]
  have ha : (-(a : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast ha0.ne')
  have ex : (-(a : ℂ)) ^ (k + 1) = (x : ℂ) := by rw [hx]; push_cast; rfl
  have ek : (-(a : ℂ))⁻¹ ^ k = (-(a : ℂ)) * (x : ℂ)⁻¹ := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  have e1 : 1 - (-(a : ℂ))⁻¹ ^ 2 * ((-(a : ℂ))⁻¹ ^ 2) ^ k = 1 - ((x : ℂ)⁻¹) ^ 2 := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  have e2 : 1 - (-(a : ℂ))⁻¹ ^ 3 * ((-(a : ℂ))⁻¹ ^ 3) ^ k = 1 - ((x : ℂ)⁻¹) ^ 3 := by
    rw [← ex]; generalize (-(a : ℂ)) = z at ha; simp only [inv_pow]; field_simp; ring
  rw [e1, e2, ek, n77_ad4_fo, n77_ad2_r, ← hx]
  push_cast
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have h1' : (1 : ℂ) - x ≠ 0 := by exact_mod_cast h1
  have h2' : (1 : ℂ) + x + x ^ 2 ≠ 0 := by exact_mod_cast h2
  rw [show (1 : ℂ) - ((x : ℂ)⁻¹) ^ 2 = -((1 - x) * (1 + x)) / x ^ 2 by field_simp; ring,
    show (1 : ℂ) - ((x : ℂ)⁻¹) ^ 3 = -((1 - x) * (1 + x + x ^ 2)) / x ^ 3 by field_simp; ring]
  field_simp

/-! ### The four limits -/

lemma n77_ad4_tendsto_comp {g : ℝ → ℂ} (h : Tendsto g (𝓝[<] 1) (𝓝 1)) :
    Tendsto (fun t : ℝ ↦ g (rexp (-t))) (𝓝[>] 0) (𝓝 1) := by
  refine h.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Function.comp_def, neg_zero, Real.exp_zero] at this
    exact this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < t := ht; linarith)

lemma n77_ad4_ev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha using ha

lemma n77_ad4_C1_in_one :
    Tendsto (fun a : ℝ ↦ n77_ad1_C1 (-(a : ℂ))) (𝓝[<] 1) (𝓝 1) := by
  have h := n77_ad4_tsum_tendsto (f := n77_ad4_fi n77_ad4_u)
    (n77_ad4_summable_half (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    (fun k ↦ (continuousAt_id.neg.pow k).mul (n77_ad4_cont_u k)) (by simp [n77_ad4_fi, n77_ad4_u])
    (fun a ha0 ha1 n ↦ n77_ad4_dom_in (n77_ad4_pairs_C1i ha0 ha1) n)
  refine h.congr' (n77_ad4_ev.mono fun a ha ↦ ?_)
  simp only [n77_ad1_C1]
  exact tsum_congr fun n ↦ (n77_ad4_term_C1i ha.1 ha.2 n).symm

lemma n77_ad4_C2_in_one :
    Tendsto (fun a : ℝ ↦ n77_ad1_C2 (-(a : ℂ))) (𝓝[<] 1) (𝓝 1) := by
  have h := n77_ad4_tsum_tendsto (f := n77_ad4_fi n77_ad2_r)
    (n77_ad4_summable_half (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    (fun k ↦ (continuousAt_id.neg.pow k).mul (n77_ad4_cont_r k)) (by simp [n77_ad4_fi, n77_ad2_r])
    (fun a ha0 ha1 n ↦ n77_ad4_dom_in (n77_ad4_pairs_C2i ha0 ha1) n)
  refine h.congr' (n77_ad4_ev.mono fun a ha ↦ ?_)
  simp only [n77_ad1_C2]
  exact tsum_congr fun n ↦ (n77_ad4_term_C2i ha.1 ha.2 n).symm

lemma n77_ad4_C1_out_one :
    Tendsto (fun a : ℝ ↦ n77_ad1_C1 (-(a : ℂ))⁻¹) (𝓝[<] 1) (𝓝 1) := by
  have h := n77_ad4_tsum_tendsto (f := n77_ad4_fo n77_ad4_u)
    (n77_ad4_summable_half n77_ad3_summable_sqrt)
    (fun k ↦ continuousAt_id.neg.mul (n77_ad4_cont_u k)) (by simp [n77_ad4_fo, n77_ad4_u])
    (fun a ha0 ha1 n ↦ n77_ad4_dom_out ha0 ha1 (n77_ad4_pairs_C1o ha0 ha1) n)
  refine h.congr' (n77_ad4_ev.mono fun a ha ↦ ?_)
  simp only [n77_ad1_C1]
  exact tsum_congr fun n ↦ (n77_ad4_term_C1o ha.1 ha.2 n).symm

lemma n77_ad4_C2_out_one :
    Tendsto (fun a : ℝ ↦ n77_ad1_C2 (-(a : ℂ))⁻¹) (𝓝[<] 1) (𝓝 1) := by
  have h := n77_ad4_tsum_tendsto (f := n77_ad4_fo n77_ad2_r)
    (n77_ad4_summable_half n77_ad3_summable_sqrt)
    (fun k ↦ continuousAt_id.neg.mul (n77_ad4_cont_r k)) (by simp [n77_ad4_fo, n77_ad2_r])
    (fun a ha0 ha1 n ↦ n77_ad4_dom_out ha0 ha1 (n77_ad4_pairs_C2o ha0 ha1) n)
  refine h.congr' (n77_ad4_ev.mono fun a ha ↦ ?_)
  simp only [n77_ad1_C2]
  exact tsum_congr fun n ↦ (n77_ad4_term_C2o ha.1 ha.2 n).symm

/-- **v288 Corollary 157 (2)**, the radial limits at `q → −1`: as `t → 0⁺`,
`𝒞₁(−e^{−t}) → 1`, `𝒞₁(−e^{+t}) → 1`, `𝒞₂(−e^{−t}) → 1`, `𝒞₂(−e^{+t}) → 1`
(`−e^{+t}` is `(−e^{−t})⁻¹`; `𝒞ⱼ` are the defining series, which converge for `|q| ≠ 1`).

Scope: of (2), the four radial limits, by Tannery's theorem with the majorants `(1/2)^{⌊n/2⌋}`
inside and `(6/7)^{⌊√⌊n/2⌋⌋}` outside; not covered: the obstructions, the estimate of the
completions at the cusp `1/2` and the all-orders expansions.
[formalises: v288 Corollary 157 (part 2, radial limits)] -/
theorem n77_ad4_cor157_neg :
    Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1) :=
  ⟨n77_ad4_tendsto_comp n77_ad4_C1_in_one, n77_ad4_tendsto_comp n77_ad4_C1_out_one,
    n77_ad4_tendsto_comp n77_ad4_C2_in_one, n77_ad4_tendsto_comp n77_ad4_C2_out_one⟩

end MockTheta.N77
