module

public import MockTheta.N6C101
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# Watson's relations between the fifth-order mock theta functions

For `|q| < 1` and the series `f₀, φ₀, ψ₀, F₀, f₁, φ₁, ψ₁, F₁, θ₄, G, H` of `MockTheta/N6C101.lean`
(Ramanujan's last letter; G. N. Watson, *The mock theta functions (2)*, Proc. London Math. Soc.
42 (1937) 274–304; quoted in `docs/addendum-v30.md` §1):

* `n12_watson_W0`: `2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)`;
* `n12_watson_W1`: `f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)`;
* `n12_watson_A0`: `f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q)`;
* `n12_watson_A1`: `f₁(q) + 2qF₁(q²) = ψ₁(q) − φ₁(−q²)/q`.

They follow from

* `n12_f0_eq`, `n12_theta4_G`: `f₀(q) = φ₀(−q²) − ψ₀(−q)`, `θ₄(0, q)G(q) = φ₀(−q²) + ψ₀(−q)`;
* `n12_f1_eq`, `n12_theta4_H`: `f₁(q) = ψ₁(−q) − φ₁(−q²)/q`,
  `θ₄(0, q)H(q) = ψ₁(−q) + φ₁(−q²)/q`;
* `n12_psi0_even`, `n12_psi1_odd`: `ψ₀(q) + ψ₀(−q) = 2F₀(q²) − 2`, `ψ₁(q) − ψ₁(−q) = 2qF₁(q²)`.

## Proof

The method is Watson's (as in Andrews–Berndt, *Ramanujan's Lost Notebook, Part V*, Chapter 3):
expand one `q`-Pochhammer symbol of each term by Euler, interchange the two summations and sum
the inner series by Euler's other expansion (`QSeries.Analytic.exists_hasSum_euler_swap`). With
`a_j = q^j (q^{j+1}; q)_∞ (−zq^{j+1}; q²)_∞` (`n12_a`):

  `Σ_j x^j a_j = Σ_M q^{M²}z^M (q; q)_∞/((q²; q²)_M (xq^{M+1}; q)_∞)`,

which is `Σ_M q^{M²}z^M/(−q; q)_M` at `x = 1` (`f₀` for `z = 1`, `f₁` for `z = q`) and
`θ₄(0, q)Σ_M q^{M²}z^M/(q; q)_M` at `x = −1`, by `θ₄(0, q) = (q; q)_∞/(−q; q)_∞`. So `f` and
`θ₄G` (resp. `θ₄H`) are the sum and the difference of `Σ_i a_{2i}` and `Σ_i a_{2i+1}`
(`n12_split`). The same interchange evaluates these: with `Q = q²`,

  `Σ_i Q^i (Q^{i+1}; Q)_∞ (wQ^{2i+1}; Q²)_∞ = Σ_k (−1)^k Q^{k²} w^k (Q; Q²)_k` (`n12_PhiS`),

which is `φ₀(−Q)` at `w = 1` and `−φ₁(−Q)/Q` at `w = Q²`, and

  `Σ_n b^{n(n+1)/2}(−b; b)_n = Ψ(b², −b)`, `Σ_n b^{n(n+1)/2+n}(−b; b)_n = Ψ(b², −b³)`,
  `Ψ(Q, u) = Σ_j Q^j (Q^{2j+2}; Q²)_∞ (uQ^j; Q)_∞` (`n12_PsiS`),

so `ψ₁(±q) = Ψ(q², ∓q)`, `ψ₀(±q) = ±qΨ(q², ∓q³)`. Finally
`Ψ(Q, u) = Σ_k (−1)^k Q^{k(k−1)/2} u^k (Q²; Q²)_∞/((Q; Q)_k (Q^{k+1}; Q²)_∞)`, whose odd part in
`u` is `−Σ_l Q^{l(2l+1)} u^{2l+1}/(Q; Q²)_{l+1}` (`n12_hasSum_PsiS_odd`): the series `F₀`, `F₁`.
No Rogers–Ramanujan identity is used.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N12

open MockTheta.N6 QSeries.Analytic QSeries.Identities

variable {q : ℂ}

/-! ### Arithmetic -/

lemma n12_two_mul_choose (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choose_two_succ']; linarith [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]

lemma n12_choose_odd (l : ℕ) : (2 * l + 1).choose 2 = 2 * l ^ 2 + l := by
  linarith [n12_two_mul_choose (2 * l + 1),
    show (2 * l + 1) ^ 2 = 4 * l ^ 2 + 4 * l + 1 by ring]

lemma n12_neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ (n ^ 2) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (Nat.even_pow.2 ⟨h, two_ne_zero⟩).neg_one_pow]
  · rw [h.neg_one_pow, h.pow.neg_one_pow]

lemma n12_poch_succ (a b : ℂ) (n : ℕ) : (a; b)_(n + 1) = (a; b)_n * (1 - a * b ^ n) := by
  rw [qPochhammer, prod_range_succ]; rfl

lemma n12_poch_neg_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : (-q; q)_n ≠ 0 := by
  have h := qPochhammer_self_ne_zero (norm_sq_lt_one hq) n
  rw [← qPochhammer_mul_neg q q n] at h
  exact right_ne_zero_of_mul h

lemma n12_eulerCoeff_neg (r y : ℂ) (k : ℕ) :
    eulerCoeff r k * (-y) ^ k = r ^ k.choose 2 * y ^ k / (r; r)_k := by
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [eulerCoeff, neg_pow, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (r ^ k.choose 2 * ((r; r)_k)⁻¹ * y ^ k) * hs

/-- `(d; q)_∞ (−d; q²)_∞ = (dq; q²)_∞ (d²; q⁴)_∞`. -/
lemma n12_prodA (hq : ‖q‖ < 1) (d : ℂ) :
    (d; q)_∞ * (-d; q ^ 2)_∞ = (d * q; q ^ 2)_∞ * (d ^ 2; (q ^ 2) ^ 2)_∞ := by
  rw [qPochhammerInf_split_sq d hq, ← qPochhammerInf_mul_neg_sq d (norm_sq_lt_one hq)]
  ring

/-- `(c; q)_∞ (−cq; q²)_∞ = (c; q²)_∞ ((cq)²; q⁴)_∞`. -/
lemma n12_prodB (hq : ‖q‖ < 1) (c : ℂ) :
    (c; q)_∞ * (-(c * q); q ^ 2)_∞ = (c; q ^ 2)_∞ * ((c * q) ^ 2; (q ^ 2) ^ 2)_∞ := by
  rw [qPochhammerInf_split_sq c hq, ← qPochhammerInf_mul_neg_sq (c * q) (norm_sq_lt_one hq)]
  ring

/-! ### The series `Σ_j x^j a_j` -/

/-- `a_j = q^j (q^{j+1}; q)_∞ (−zq^{j+1}; q²)_∞`. -/
def n12_a (z q : ℂ) (j : ℕ) : ℂ := q ^ j * (q * q ^ j; q)_∞ * (-(z * q) * q ^ j; q ^ 2)_∞

/-- `Σ_j x^j a_j = Σ_M q^{M²}z^M (q; q)_∞/((q²; q²)_M (xq^{M+1}; q)_∞)` for `|x| ≤ 1`. -/
lemma n12_split_aux (hq : ‖q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) (z : ℂ) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦ x ^ j * n12_a z q j) S ∧
      HasSum (fun M : ℕ ↦ q ^ (M ^ 2) * z ^ M *
        ((q; q)_∞ / ((q ^ 2; q ^ 2)_M * (x * q * q ^ M; q)_∞))) S := by
  have hq2 := norm_sq_lt_one hq
  have hxq : ‖x * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg q) hx).trans_lt hq
  obtain ⟨S, h1, h2⟩ := exists_hasSum_euler_swap hq hq2 hxq hq.le (-(z * q))
  refine ⟨(q; q)_∞ * S, (h1.mul_left _).congr_fun fun j ↦ ?_,
    (h2.mul_left _).congr_fun fun M ↦ ?_⟩
  · have hP := qPochhammer_self_ne_zero hq j
    rw [n12_a, qPochhammerInf_eq_qPochhammer_mul q hq j, mul_pow]
    field_simp
  · rw [n12_eulerCoeff_neg, ← n12_two_mul_choose M, pow_add, pow_mul, mul_pow]
    ring

/-- `Σ_j a_j = Σ_M q^{M²}z^M/(−q; q)_M`. -/
lemma n12_hasSum_a (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun j : ℕ ↦ n12_a z q j) (∑' M : ℕ, q ^ (M ^ 2) * z ^ M / (-q; q)_M) := by
  obtain ⟨S, h1, h2⟩ := n12_split_aux hq (x := 1) (by simp) z
  have h2' : HasSum (fun M : ℕ ↦ q ^ (M ^ 2) * z ^ M / (-q; q)_M) S := by
    refine h2.congr_fun fun M ↦ ?_
    have hP := qPochhammer_self_ne_zero hq M
    have hN := n12_poch_neg_ne_zero hq M
    have hX := qPochhammerInf_mul_pow_ne_zero hq (qPochhammerInf_self_ne_zero hq) M
    rw [one_mul, qPochhammerInf_eq_qPochhammer_mul q hq M, ← qPochhammer_mul_neg q q M]
    field_simp
  rw [h2'.tsum_eq]
  exact h1.congr_fun fun j ↦ by rw [one_pow, one_mul]

/-- `Σ_j (−1)^j a_j = θ₄(0, q) Σ_M q^{M²}z^M/(q; q)_M`. -/
lemma n12_hasSum_neg_a (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * n12_a z q j)
      (n6_c101_theta4 q * ∑' M : ℕ, q ^ (M ^ 2) * z ^ M / (q; q)_M) := by
  obtain ⟨S, h1, h2⟩ := n12_split_aux hq (x := -1) (by simp) z
  have h2' : HasSum (fun M : ℕ ↦ (q; q)_∞ / (-q; q)_∞ * (q ^ (M ^ 2) * z ^ M / (q; q)_M)) S := by
    refine h2.congr_fun fun M ↦ ?_
    have hP := qPochhammer_self_ne_zero hq M
    have hN := n12_poch_neg_ne_zero hq M
    have hX := qPochhammerInf_mul_pow_ne_zero hq (qPochhammerInf_neg_self_ne_zero hq) M
    rw [neg_one_mul, qPochhammerInf_eq_qPochhammer_mul (-q) hq M, ← qPochhammer_mul_neg q q M]
    field_simp
  rw [n6_c101_theta4, theta4_eq_qPochhammerInf_div hq, ← tsum_mul_left, h2'.tsum_eq]
  exact h1

/-- `Σ_M q^{M²}z^M/(−q; q)_M` and `θ₄(0, q) Σ_M q^{M²}z^M/(q; q)_M` are the sum and the difference
of `Σ_i a_{2i}` and `Σ_i a_{2i+1}`. -/
theorem n12_split (hq : ‖q‖ < 1) (z : ℂ) :
    ∑' M : ℕ, q ^ (M ^ 2) * z ^ M / (-q; q)_M =
      ∑' i : ℕ, n12_a z q (2 * i) + ∑' i : ℕ, n12_a z q (2 * i + 1) ∧
    n6_c101_theta4 q * ∑' M : ℕ, q ^ (M ^ 2) * z ^ M / (q; q)_M =
      ∑' i : ℕ, n12_a z q (2 * i) - ∑' i : ℕ, n12_a z q (2 * i + 1) := by
  have h1 := n12_hasSum_a hq z
  have h2 := n12_hasSum_neg_a hq z
  have he : Summable fun i : ℕ ↦ n12_a z q (2 * i) :=
    h1.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun i : ℕ ↦ n12_a z q (2 * i + 1) :=
    h1.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  refine ⟨by rw [← h1.tsum_eq, tsum_even_add_odd he ho], ?_⟩
  have he' : HasSum (fun i : ℕ ↦ (-1 : ℂ) ^ (2 * i) * n12_a z q (2 * i))
      (∑' i : ℕ, n12_a z q (2 * i)) :=
    he.hasSum.congr_fun fun i ↦ by rw [(even_two_mul i).neg_one_pow, one_mul]
  have ho' : HasSum (fun i : ℕ ↦ (-1 : ℂ) ^ (2 * i + 1) * n12_a z q (2 * i + 1))
      (-∑' i : ℕ, n12_a z q (2 * i + 1)) :=
    ho.hasSum.neg.congr_fun fun i ↦ by rw [(odd_two_mul_add_one i).neg_one_pow, neg_one_mul]
  rw [h2.unique (he'.even_add_odd ho'), sub_eq_add_neg]

/-! ### The series `Σ_i Q^i (Q^{i+1}; Q)_∞ (wQ^{2i+1}; Q²)_∞` -/

/-- `Φ(Q, w) = Σ_i Q^i (Q^{i+1}; Q)_∞ (wQ^{2i+1}; Q²)_∞`. -/
def n12_PhiS (Q w : ℂ) : ℂ := ∑' i : ℕ, Q ^ i * (Q * Q ^ i; Q)_∞ * (w * Q * (Q ^ 2) ^ i; Q ^ 2)_∞

/-- `Φ(Q, w) = Σ_k (−1)^k Q^{k²} w^k (Q; Q²)_k`. -/
lemma n12_hasSum_PhiS {Q : ℂ} (hQ : ‖Q‖ < 1) (w : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * Q ^ (k ^ 2) * w ^ k * (Q; Q ^ 2)_k) (n12_PhiS Q w) := by
  have hQ2 := norm_sq_lt_one hQ
  obtain ⟨S, h1, h2⟩ := exists_hasSum_euler_swap hQ hQ2 hQ hQ2.le (w * Q)
  have h1' : HasSum (fun i : ℕ ↦ Q ^ i * (Q * Q ^ i; Q)_∞ * (w * Q * (Q ^ 2) ^ i; Q ^ 2)_∞)
      ((Q; Q)_∞ * S) := by
    refine (h1.mul_left _).congr_fun fun i ↦ ?_
    have hP := qPochhammer_self_ne_zero hQ i
    rw [qPochhammerInf_eq_qPochhammer_mul Q hQ i]
    field_simp
  rw [n12_PhiS, h1'.tsum_eq]
  refine (h2.mul_left _).congr_fun fun k ↦ ?_
  have hP := qPochhammer_self_ne_zero hQ2 k
  have hX := qPochhammerInf_mul_pow_ne_zero hQ (qPochhammerInf_self_ne_zero hQ) (2 * k)
  rw [pow_mul] at hX
  have e := qPochhammer_two_mul Q Q k
  rw [← pow_two] at e
  rw [qPochhammerInf_eq_qPochhammer_mul Q hQ (2 * k), pow_mul, e, eulerCoeff,
    ← n12_two_mul_choose k, pow_add, pow_mul, mul_pow]
  field_simp

/-! ### The series `Σ_j Q^j (Q^{2j+2}; Q²)_∞ (uQ^j; Q)_∞` -/

/-- `Ψ(Q, u) = Σ_j Q^j (Q^{2j+2}; Q²)_∞ (uQ^j; Q)_∞`. -/
def n12_PsiS (Q u : ℂ) : ℂ := ∑' j : ℕ, Q ^ j * (Q ^ 2 * (Q ^ 2) ^ j; Q ^ 2)_∞ * (u * Q ^ j; Q)_∞

/-- `Ψ(Q, u) = Σ_k (−1)^k Q^{k(k−1)/2} u^k (Q²; Q²)_∞/((Q; Q)_k (Q^{k+1}; Q²)_∞)`. -/
lemma n12_hasSum_PsiS {Q : ℂ} (hQ : ‖Q‖ < 1) (u : ℂ) :
    HasSum (fun k : ℕ ↦ eulerCoeff Q k * u ^ k * ((Q ^ 2; Q ^ 2)_∞ / (Q * Q ^ k; Q ^ 2)_∞))
      (n12_PsiS Q u) := by
  have hQ2 := norm_sq_lt_one hQ
  obtain ⟨S, h1, h2⟩ := exists_hasSum_euler_swap hQ2 hQ hQ hQ.le u
  have h1' : HasSum (fun j : ℕ ↦ Q ^ j * (Q ^ 2 * (Q ^ 2) ^ j; Q ^ 2)_∞ * (u * Q ^ j; Q)_∞)
      ((Q ^ 2; Q ^ 2)_∞ * S) := by
    refine (h1.mul_left _).congr_fun fun j ↦ ?_
    have hP := qPochhammer_self_ne_zero hQ2 j
    rw [qPochhammerInf_eq_qPochhammer_mul (Q ^ 2) hQ2 j]
    field_simp
  rw [n12_PsiS, h1'.tsum_eq]
  exact (h2.mul_left _).congr_fun fun k ↦ by ring

/-- The odd part of `Ψ(Q, ·)`:
`Ψ(Q, −u) − Ψ(Q, u) = 2 Σ_l Q^{l(2l+1)} u^{2l+1}/(Q; Q²)_{l+1}`. -/
lemma n12_hasSum_PsiS_odd {Q : ℂ} (hQ : ‖Q‖ < 1) (u : ℂ) :
    HasSum (fun l : ℕ ↦ 2 * Q ^ (2 * l ^ 2 + l) * u ^ (2 * l + 1) / (Q; Q ^ 2)_(l + 1))
      (n12_PsiS Q (-u) - n12_PsiS Q u) := by
  have hQ2 := norm_sq_lt_one hQ
  set g : ℕ → ℂ := fun k ↦ eulerCoeff Q k * ((-u) ^ k - u ^ k) *
    ((Q ^ 2; Q ^ 2)_∞ / (Q * Q ^ k; Q ^ 2)_∞) with hg
  have h : HasSum g (n12_PsiS Q (-u) - n12_PsiS Q u) :=
    ((n12_hasSum_PsiS hQ (-u)).sub (n12_hasSum_PsiS hQ u)).congr_fun fun k ↦ by
      rw [hg]; ring
  have he : HasSum (fun l : ℕ ↦ g (2 * l)) 0 :=
    hasSum_zero.congr_fun fun l ↦ by
      rw [hg]
      simp only [(even_two_mul l).neg_pow, sub_self, mul_zero, zero_mul]
  have ho : Summable fun l : ℕ ↦ g (2 * l + 1) :=
    h.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have e := h.unique (he.even_add_odd ho.hasSum)
  rw [zero_add] at e
  rw [e]
  refine ho.hasSum.congr_fun fun l ↦ ?_
  have hP := qPochhammer_self_ne_zero hQ (2 * l + 1)
  have e1 := qPochhammer_two_mul Q Q l
  rw [← pow_two] at e1
  rw [n12_poch_succ, e1, pow_mul] at hP
  have hP2 := qPochhammer_self_ne_zero hQ2 l
  have hX := qPochhammerInf_mul_pow_ne_zero hQ2 (qPochhammerInf_self_ne_zero hQ2) l
  have hP1 : (Q; Q ^ 2)_l ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hP)
  have hP3 : 1 - Q * (Q ^ 2) ^ l ≠ 0 := right_ne_zero_of_mul hP
  rw [hg]
  simp only
  rw [(odd_two_mul_add_one l).neg_pow, eulerCoeff, (odd_two_mul_add_one l).neg_one_pow,
    n12_choose_odd, n12_poch_succ Q Q, e1, n12_poch_succ Q (Q ^ 2),
    show Q * Q ^ (2 * l + 1) = Q ^ 2 * (Q ^ 2) ^ l by ring,
    qPochhammerInf_eq_qPochhammer_mul (Q ^ 2) hQ2 l, pow_mul]
  field_simp
  ring

/-- `Σ_n b^{n(n+1)/2} z^n (−b; b)_n = Σ_j b^{2j} (b^{2j+2}; b²)_∞ (−zb^{2j+1}; b)_∞`. -/
lemma n12_hasSum_psi_gen {b : ℂ} (hb : ‖b‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ b ^ (n + 1).choose 2 * z ^ n * (-b; b)_n)
      (∑' j : ℕ, (b ^ 2) ^ j * (b ^ 2 * (b ^ 2) ^ j; b ^ 2)_∞ * (-(z * b) * (b ^ 2) ^ j; b)_∞) := by
  have hb2 := norm_sq_lt_one hb
  obtain ⟨S, h1, h2⟩ := exists_hasSum_euler_swap hb2 hb hb2 hb2.le (-(z * b))
  have h1' : HasSum (fun j : ℕ ↦ (b ^ 2) ^ j * (b ^ 2 * (b ^ 2) ^ j; b ^ 2)_∞ *
      (-(z * b) * (b ^ 2) ^ j; b)_∞) ((b ^ 2; b ^ 2)_∞ * S) := by
    refine (h1.mul_left _).congr_fun fun j ↦ ?_
    have hP := qPochhammer_self_ne_zero hb2 j
    rw [qPochhammerInf_eq_qPochhammer_mul (b ^ 2) hb2 j]
    field_simp
  rw [h1'.tsum_eq]
  refine (h2.mul_left _).congr_fun fun n ↦ ?_
  have hP := qPochhammer_self_ne_zero hb n
  have hX := qPochhammerInf_mul_pow_ne_zero hb2 (qPochhammerInf_self_ne_zero hb2) n
  rw [n12_eulerCoeff_neg, qPochhammerInf_eq_qPochhammer_mul (b ^ 2) hb2 n,
    ← qPochhammer_mul_neg b b n, choose_two_succ', pow_add, mul_pow]
  field_simp

/-- `ψ₁(b) = Ψ(b², −b)`. -/
lemma n12_psi1_eq {b : ℂ} (hb : ‖b‖ < 1) : n6_c101_psi1 b = n12_PsiS (b ^ 2) (-b) := by
  have h := (n12_hasSum_psi_gen hb 1).tsum_eq
  rw [n6_c101_psi1, n12_PsiS]
  refine (tsum_congr fun n ↦ ?_).trans (h.trans (tsum_congr fun j ↦ ?_))
  · rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n, one_pow, mul_one]
  · rw [mul_assoc, mul_assoc, show b ^ 2 * (b ^ 2) ^ j = -(-(1 * b) * (b ^ 2) ^ j * b) by ring,
      mul_comm ((-(-(1 * b) * (b ^ 2) ^ j * b)); b ^ 2)_∞, n12_prodB hb,
      show (-(1 * b) * (b ^ 2) ^ j * b) ^ 2 = (b ^ 2) ^ 2 * ((b ^ 2) ^ 2) ^ j by ring,
      show -(1 * b) * (b ^ 2) ^ j = -b * (b ^ 2) ^ j by ring, mul_comm (-b * (b ^ 2) ^ j; b ^ 2)_∞]

/-- `ψ₀(b) = bΨ(b², −b³)`. -/
lemma n12_psi0_eq {b : ℂ} (hb : ‖b‖ < 1) : n6_c101_psi0 b = b * n12_PsiS (b ^ 2) (-b ^ 3) := by
  have h := (n12_hasSum_psi_gen hb b).tsum_eq
  rw [n6_c101_psi0, n12_PsiS, ← tsum_mul_left]
  have e : ∑' n : ℕ, b ^ ((n + 1) * (n + 2) / 2) * (-b; b)_n =
      b * ∑' n : ℕ, b ^ (n + 1).choose 2 * b ^ n * (-b; b)_n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show (n + 1) * (n + 2) / 2 = (n + 1 + 1).choose 2 by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm], choose_two_succ']
    ring
  rw [e, h, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [mul_assoc, mul_assoc ((b ^ 2) ^ j),
    show b ^ 2 * (b ^ 2) ^ j = -(-(b * b) * (b ^ 2) ^ j) by ring,
    mul_comm ((-(-(b * b) * (b ^ 2) ^ j)); b ^ 2)_∞, n12_prodA hb,
    show (-(b * b) * (b ^ 2) ^ j) ^ 2 = (b ^ 2) ^ 2 * ((b ^ 2) ^ 2) ^ j by ring,
    show -(b * b) * (b ^ 2) ^ j * b = -b ^ 3 * (b ^ 2) ^ j by ring,
    mul_comm (-b ^ 3 * (b ^ 2) ^ j; b ^ 2)_∞]

/-! ### The terms `a_{2i}`, `a_{2i+1}` -/

lemma n12_a_one_even (hq : ‖q‖ < 1) (i : ℕ) :
    n12_a 1 q (2 * i) = (q ^ 2) ^ i * (q ^ 2 * (q ^ 2) ^ i; q ^ 2)_∞ *
      (1 * q ^ 2 * ((q ^ 2) ^ 2) ^ i; (q ^ 2) ^ 2)_∞ := by
  rw [n12_a, mul_assoc, show -(1 * q) * q ^ (2 * i) = -(q * q ^ (2 * i)) by ring, n12_prodA hq,
    show q * q ^ (2 * i) * q = q ^ 2 * (q ^ 2) ^ i by ring,
    show (q * q ^ (2 * i)) ^ 2 = 1 * q ^ 2 * ((q ^ 2) ^ 2) ^ i by ring, pow_mul]
  ring

lemma n12_a_one_odd (hq : ‖q‖ < 1) (i : ℕ) :
    n12_a 1 q (2 * i + 1) = q * ((q ^ 2) ^ i *
      ((q ^ 2) ^ 2 * ((q ^ 2) ^ 2) ^ i; (q ^ 2) ^ 2)_∞ * (q ^ 3 * (q ^ 2) ^ i; q ^ 2)_∞) := by
  rw [n12_a, mul_assoc, show -(1 * q) * q ^ (2 * i + 1) = -(q * q ^ (2 * i + 1)) by ring,
    n12_prodA hq, show q * q ^ (2 * i + 1) * q = q ^ 3 * (q ^ 2) ^ i by ring,
    show (q * q ^ (2 * i + 1)) ^ 2 = (q ^ 2) ^ 2 * ((q ^ 2) ^ 2) ^ i by ring]
  ring

lemma n12_a_q_even (hq : ‖q‖ < 1) (i : ℕ) :
    n12_a q q (2 * i) = (q ^ 2) ^ i *
      ((q ^ 2) ^ 2 * ((q ^ 2) ^ 2) ^ i; (q ^ 2) ^ 2)_∞ * (q * (q ^ 2) ^ i; q ^ 2)_∞ := by
  rw [n12_a, mul_assoc, show -(q * q) * q ^ (2 * i) = -(q * q ^ (2 * i) * q) by ring,
    n12_prodB hq, show (q * q ^ (2 * i) * q) ^ 2 = (q ^ 2) ^ 2 * ((q ^ 2) ^ 2) ^ i by ring,
    show q * q ^ (2 * i) = q * (q ^ 2) ^ i by ring]
  ring

lemma n12_a_q_odd (hq : ‖q‖ < 1) (i : ℕ) :
    n12_a q q (2 * i + 1) = q * ((q ^ 2) ^ i * (q ^ 2 * (q ^ 2) ^ i; q ^ 2)_∞ *
      ((q ^ 2) ^ 2 * q ^ 2 * ((q ^ 2) ^ 2) ^ i; (q ^ 2) ^ 2)_∞) := by
  rw [n12_a, mul_assoc, show -(q * q) * q ^ (2 * i + 1) = -(q * q ^ (2 * i + 1) * q) by ring,
    n12_prodB hq,
    show (q * q ^ (2 * i + 1) * q) ^ 2 = (q ^ 2) ^ 2 * q ^ 2 * ((q ^ 2) ^ 2) ^ i by ring,
    show q * q ^ (2 * i + 1) = q ^ 2 * (q ^ 2) ^ i by ring]
  ring

/-! ### `f₀`, `θ₄G`, `f₁`, `θ₄H` -/

lemma n12_phi0_eq (hq : ‖q‖ < 1) : n6_c101_phi0 (-q ^ 2) = n12_PhiS (q ^ 2) 1 := by
  rw [← (n12_hasSum_PhiS (norm_sq_lt_one hq) 1).tsum_eq, n6_c101_phi0]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, neg_sq, neg_pow, n12_neg_one_pow_sq, one_pow, mul_one]

lemma n12_phi1_eq (hq : ‖q‖ < 1) :
    n6_c101_phi1 (-q ^ 2) = -q ^ 2 * n12_PhiS (q ^ 2) ((q ^ 2) ^ 2) := by
  rw [← (n12_hasSum_PhiS (norm_sq_lt_one hq) ((q ^ 2) ^ 2)).tsum_eq, n6_c101_phi1,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, neg_sq, neg_pow, n12_neg_one_pow_sq, pow_succ (-1 : ℂ)]
  ring

lemma n12_sum_a_one_even (hq : ‖q‖ < 1) :
    ∑' i : ℕ, n12_a 1 q (2 * i) = n6_c101_phi0 (-q ^ 2) := by
  rw [n12_phi0_eq hq, n12_PhiS]
  exact tsum_congr fun i ↦ n12_a_one_even hq i

lemma n12_sum_a_one_odd (hq : ‖q‖ < 1) :
    ∑' i : ℕ, n12_a 1 q (2 * i + 1) = -n6_c101_psi0 (-q) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  rw [n12_psi0_eq hq', neg_sq, (by decide : Odd 3).neg_pow, neg_neg, neg_mul, neg_neg, n12_PsiS,
    ← tsum_mul_left]
  exact tsum_congr fun i ↦ n12_a_one_odd hq i

lemma n12_sum_a_q_even (hq : ‖q‖ < 1) :
    ∑' i : ℕ, n12_a q q (2 * i) = n6_c101_psi1 (-q) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  rw [n12_psi1_eq hq', neg_sq, neg_neg, n12_PsiS]
  exact tsum_congr fun i ↦ n12_a_q_even hq i

lemma n12_sum_a_q_odd (hq : ‖q‖ < 1) :
    ∑' i : ℕ, n12_a q q (2 * i + 1) = -(n6_c101_phi1 (-q ^ 2) / q) := by
  have e : ∑' i : ℕ, n12_a q q (2 * i + 1) = q * n12_PhiS (q ^ 2) ((q ^ 2) ^ 2) := by
    rw [n12_PhiS, ← tsum_mul_left]
    exact tsum_congr fun i ↦ n12_a_q_odd hq i
  rw [e, n12_phi1_eq hq]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · field_simp

/-- `f₀(q) = φ₀(−q²) − ψ₀(−q)` for `|q| < 1`. -/
theorem n12_f0_eq (hq : ‖q‖ < 1) :
    n6_c101_f0 q = n6_c101_phi0 (-q ^ 2) - n6_c101_psi0 (-q) := by
  have h := (n12_split hq 1).1
  rw [n12_sum_a_one_even hq, n12_sum_a_one_odd hq] at h
  rw [sub_eq_add_neg, ← h, n6_c101_f0]
  exact tsum_congr fun n ↦ by rw [one_pow, mul_one]

/-- `θ₄(0, q)G(q) = φ₀(−q²) + ψ₀(−q)` for `|q| < 1`. -/
theorem n12_theta4_G (hq : ‖q‖ < 1) :
    n6_c101_theta4 q * n6_c101_G q = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 (-q) := by
  have h := (n12_split hq 1).2
  rw [n12_sum_a_one_even hq, n12_sum_a_one_odd hq, sub_neg_eq_add] at h
  rw [← h, n6_c101_G]
  congr 1
  exact tsum_congr fun n ↦ by rw [one_pow, mul_one]

/-- `f₁(q) = ψ₁(−q) − φ₁(−q²)/q` for `|q| < 1`. -/
theorem n12_f1_eq (hq : ‖q‖ < 1) :
    n6_c101_f1 q = n6_c101_psi1 (-q) - n6_c101_phi1 (-q ^ 2) / q := by
  have h := (n12_split hq q).1
  rw [n12_sum_a_q_even hq, n12_sum_a_q_odd hq] at h
  rw [sub_eq_add_neg, ← h, n6_c101_f1]
  exact tsum_congr fun n ↦ by rw [pow_add]

/-- `θ₄(0, q)H(q) = ψ₁(−q) + φ₁(−q²)/q` for `|q| < 1`. -/
theorem n12_theta4_H (hq : ‖q‖ < 1) :
    n6_c101_theta4 q * n6_c101_H q = n6_c101_psi1 (-q) + n6_c101_phi1 (-q ^ 2) / q := by
  have h := (n12_split hq q).2
  rw [n12_sum_a_q_even hq, n12_sum_a_q_odd hq, sub_neg_eq_add] at h
  rw [← h, n6_c101_H]
  congr 1
  exact tsum_congr fun n ↦ by rw [pow_add]

/-! ### The even part of `ψ₀` and the odd part of `ψ₁` -/

/-- `ψ₀(q) + ψ₀(−q) = 2F₀(q²) − 2` for `|q| < 1`. -/
theorem n12_psi0_even (hq : ‖q‖ < 1) :
    n6_c101_psi0 q + n6_c101_psi0 (-q) = 2 * n6_c101_F0 (q ^ 2) - 2 := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := (n12_hasSum_PsiS_odd (norm_sq_lt_one hq) (q ^ 3)).mul_left (q / 2)
  have h' : HasSum (fun l : ℕ ↦ (q ^ 2) ^ (2 * (l + 1) ^ 2) / (q ^ 2; (q ^ 2) ^ 2)_(l + 1))
      ((n6_c101_psi0 q + n6_c101_psi0 (-q)) / 2) := by
    rw [n12_psi0_eq hq, n12_psi0_eq hq', neg_sq, (by decide : Odd 3).neg_pow, neg_neg,
      show (q * n12_PsiS (q ^ 2) (-q ^ 3) + -q * n12_PsiS (q ^ 2) (q ^ 3)) / 2 =
        q / 2 * (n12_PsiS (q ^ 2) (-q ^ 3) - n12_PsiS (q ^ 2) (q ^ 3)) by ring]
    exact h.congr_fun fun l ↦ by ring
  have h2 := ((hasSum_nat_add_iff
    (f := fun n : ℕ ↦ (q ^ 2) ^ (2 * n ^ 2) / (q ^ 2; (q ^ 2) ^ 2)_n) 1).1 h').tsum_eq
  rw [range_one, sum_singleton] at h2
  rw [n6_c101_F0, h2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, pow_zero,
    qPochhammer, range_zero, prod_empty, div_one]
  ring

/-- `ψ₁(q) − ψ₁(−q) = 2qF₁(q²)` for `|q| < 1`. -/
theorem n12_psi1_odd (hq : ‖q‖ < 1) :
    n6_c101_psi1 q - n6_c101_psi1 (-q) = 2 * q * n6_c101_F1 (q ^ 2) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := n12_hasSum_PsiS_odd (norm_sq_lt_one hq) q
  rw [n12_psi1_eq hq, n12_psi1_eq hq', neg_sq, neg_neg, n6_c101_F1, ← tsum_mul_left, ← h.tsum_eq]
  exact tsum_congr fun l ↦ by ring

/-! ### Watson's relations -/

/-- **Watson's relation** `2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)` for `|q| < 1` (Ramanujan's last
letter; Watson 1937; `docs/addendum-v30.md` §1). -/
theorem n12_watson_W0 (hq : ‖q‖ < 1) :
    2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q := by
  rw [n12_f0_eq hq, n12_theta4_G hq]
  ring

/-- **Watson's relation** `f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)` for `|q| < 1` (Ramanujan's last
letter; Watson 1937; `docs/addendum-v30.md` §1). -/
theorem n12_watson_W1 (hq : ‖q‖ < 1) :
    n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q := by
  rw [n12_f1_eq hq, n12_theta4_H hq]
  ring

/-- **Watson's relation (A0)** of `docs/addendum-v30.md` §1:
`f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q)` for `|q| < 1`. -/
theorem n12_watson_A0 (hq : ‖q‖ < 1) :
    n6_c101_f0 q + 2 * n6_c101_F0 (q ^ 2) - 2 = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 q := by
  linear_combination n12_f0_eq hq - n12_psi0_even hq

/-- **Watson's relation (A1)** of `docs/addendum-v30.md` §1:
`f₁(q) + 2qF₁(q²) = ψ₁(q) − φ₁(−q²)/q` for `|q| < 1`. -/
theorem n12_watson_A1 (hq : ‖q‖ < 1) :
    n6_c101_f1 q + 2 * q * n6_c101_F1 (q ^ 2) = n6_c101_psi1 q - n6_c101_phi1 (-q ^ 2) / q := by
  linear_combination n12_f1_eq hq - n12_psi1_odd hq

/-! ### The bilateral series -/

/-- `f₀(q) + 2ψ₀(q) = 2θ₄(0, −q)G(−q) − θ₄(0, q)G(q)` for `|q| < 1` (the bilateral series
`Σ_{n∈ℤ} q^{n²}/(−q; q)_n` of Watson 1937, §7). -/
theorem n12_bilateral0 (hq : ‖q‖ < 1) :
    2 * n6_c101_psi0 q + n6_c101_f0 q =
      2 * (n6_c101_theta4 (-q) * n6_c101_G (-q)) - n6_c101_theta4 q * n6_c101_G q := by
  have h := n12_theta4_G (q := -q) (by rwa [norm_neg])
  rw [neg_sq, neg_neg] at h
  rw [h, n12_theta4_G hq, n12_f0_eq hq]
  ring

/-- `f₁(q) + 2ψ₁(q) = 2θ₄(0, −q)H(−q) + θ₄(0, q)H(q)` for `|q| < 1` (the bilateral series
`Σ_{n∈ℤ} q^{n²+n}/(−q; q)_n` of Watson 1937, §7). -/
theorem n12_bilateral1 (hq : ‖q‖ < 1) :
    2 * n6_c101_psi1 q + n6_c101_f1 q =
      2 * (n6_c101_theta4 (-q) * n6_c101_H (-q)) + n6_c101_theta4 q * n6_c101_H q := by
  have h := n12_theta4_H (q := -q) (by rwa [norm_neg])
  rw [neg_sq, neg_neg, div_neg] at h
  rw [h, n12_theta4_H hq, n12_f1_eq hq]
  ring

end MockTheta.N12
