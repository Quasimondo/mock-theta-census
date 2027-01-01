module

public import MockTheta.T325b
public import MockTheta.S241
import Mathlib.Tactic

/-!
# v241 Lemma P325 (c): all powers `5^a r`

Induction on `a`, starting from (b). For `L = 5^a r` the block product
`N_{5L}(x) = Π_{j=4}^{0} N_L(x q^{jL})` is evaluated at `x = 1 + εX` over the dual numbers
`R[X][ε]`, which records `N_{5L}(1) + εX N′_{5L}(1)` at once. Each block is expanded to second
order around `x = 1` (`q^{jL} = (1 + X^{5^a})^{jr}` in characteristic `5`); modulo `X^{d+1}`,
`d = 2·5^a`, the block is `3 + W + jY + j²Z`, the terms linear in `Y`, `Z` cancel by the vanishing
sums of (a), and `(3 + W)⁵ = 3 + W⁵` in characteristic `5`.

All congruences are of `2 × 2` matrices over a commutative ring modulo a power of one element
(`t3_Cg`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace MockTheta.T3

attribute [local instance] t3_fact5

/-! ## Congruences of matrices modulo `tⁿ` -/

section Cong

variable {D : Type*} [CommRing D]

/-- `M ≡ N` modulo `tⁿ` (entrywise). -/
def t3_Cg (t : D) (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) D) : Prop :=
  ∃ E : Matrix (Fin 2) (Fin 2) D, M - N = t ^ n • E

variable {t : D} {a b m n : ℕ} {M N P M' N' : Matrix (Fin 2) (Fin 2) D}

lemma t3_Cg_of_eq (h : M = N) : t3_Cg t n M N := ⟨0, by rw [h, sub_self, smul_zero]⟩

lemma t3_Cg_zero_left : t3_Cg t 0 M N := ⟨M - N, by rw [pow_zero, one_smul]⟩

lemma t3_Cg.symm (h : t3_Cg t n M N) : t3_Cg t n N M := by
  obtain ⟨E, hE⟩ := h
  exact ⟨-E, by rw [smul_neg, ← hE, neg_sub]⟩

lemma t3_Cg.trans (h1 : t3_Cg t n M N) (h2 : t3_Cg t n N P) : t3_Cg t n M P := by
  obtain ⟨E, hE⟩ := h1
  obtain ⟨F, hF⟩ := h2
  exact ⟨E + F, by rw [smul_add, ← hE, ← hF, sub_add_sub_cancel]⟩

lemma t3_Cg.add (h1 : t3_Cg t n M N) (h2 : t3_Cg t n M' N') :
    t3_Cg t n (M + M') (N + N') := by
  obtain ⟨E, hE⟩ := h1
  obtain ⟨F, hF⟩ := h2
  exact ⟨E + F, by rw [smul_add, ← hE, ← hF]; abel⟩

lemma t3_Cg.sub (h1 : t3_Cg t n M N) (h2 : t3_Cg t n M' N') :
    t3_Cg t n (M - M') (N - N') := by
  obtain ⟨E, hE⟩ := h1
  obtain ⟨F, hF⟩ := h2
  exact ⟨E - F, by rw [smul_sub, ← hE, ← hF]; abel⟩

lemma t3_Cg.mono (hmn : m ≤ n) (h : t3_Cg t n M N) : t3_Cg t m M N := by
  obtain ⟨E, hE⟩ := h
  refine ⟨t ^ (n - m) • E, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn, hE]

lemma t3_Cg.smul (c : D) (h : t3_Cg t n M N) : t3_Cg t n (c • M) (c • N) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨c • E, by rw [← smul_sub, hE, smul_comm]⟩

lemma t3_Cg.mul_left (P : Matrix (Fin 2) (Fin 2) D) (h : t3_Cg t n M N) :
    t3_Cg t n (P * M) (P * N) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨P * E, by rw [← mul_sub, hE, Matrix.mul_smul]⟩

lemma t3_Cg.mul_right (P : Matrix (Fin 2) (Fin 2) D) (h : t3_Cg t n M N) :
    t3_Cg t n (M * P) (N * P) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E * P, by rw [← sub_mul, hE, Matrix.smul_mul]⟩

lemma t3_Cg.mul (h1 : t3_Cg t n M N) (h2 : t3_Cg t n M' N') :
    t3_Cg t n (M * M') (N * N') :=
  (h1.mul_right M').trans (h2.mul_left N)

lemma t3_Cg.pow (h : t3_Cg t n M N) : ∀ k : ℕ, t3_Cg t n (M ^ k) (N ^ k)
  | 0 => t3_Cg_of_eq rfl
  | k + 1 => by rw [pow_succ, pow_succ]; exact (h.pow k).mul h

lemma t3_Cg_tsmul (n : ℕ) (M : Matrix (Fin 2) (Fin 2) D) : t3_Cg t n (t ^ n • M) 0 :=
  ⟨M, by rw [sub_zero]⟩

lemma t3_Cg.tsmul (k : ℕ) (h : t3_Cg t n M N) : t3_Cg t (k + n) (t ^ k • M) (t ^ k • N) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, by rw [← smul_sub, hE, smul_smul, ← pow_add]⟩

lemma t3_Cg.dvd_smul {c : D} (hc : t ^ a ∣ c) (h : t3_Cg t b M 0) : t3_Cg t (a + b) (c • M) 0 := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨c', rfl⟩ := hc
  refine ⟨c' • E, ?_⟩
  rw [sub_zero] at hE ⊢
  rw [hE, smul_smul, smul_smul, pow_add]; ring_nf

lemma t3_Cg.mul_zero (h1 : t3_Cg t a M 0) (h2 : t3_Cg t b N 0) : t3_Cg t (a + b) (M * N) 0 := by
  obtain ⟨E, hE⟩ := h1
  obtain ⟨F, hF⟩ := h2
  rw [sub_zero] at hE hF
  exact ⟨E * F, by rw [sub_zero, hE, hF, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]⟩

lemma t3_Cg.pow_zero (h : t3_Cg t a M 0) : ∀ k : ℕ, t3_Cg t (k * a) (M ^ k) 0
  | 0 => t3_Cg_zero_left.mono (by simp)
  | k + 1 => by
    rw [pow_succ, add_mul, one_mul]; exact (h.pow_zero k).mul_zero h

/-- Products of five blocks `G + H_j` with `H_j ≡ 0 (mod t^m)`: modulo `t^{2m}` only the terms
linear in the `H_j` survive. -/
lemma t3_prod_lin (G : Matrix (Fin 2) (Fin 2) D) (H : ℕ → Matrix (Fin 2) (Fin 2) D)
    (hH : ∀ j, t3_Cg t m (H j) 0) :
    ∀ k : ℕ, ∃ S : Matrix (Fin 2) (Fin 2) D, t3_Cg t (2 * m) S 0 ∧
      (List.map (fun j ↦ G + H j) (List.range k).reverse).prod =
        G ^ k + (∑ j ∈ Finset.range k, G ^ (k - 1 - j) * H j * G ^ j) + S
  | 0 => ⟨0, t3_Cg_of_eq rfl, by simp⟩
  | k + 1 => by
    obtain ⟨S, hS, e⟩ := t3_prod_lin G H hH k
    have hsum : t3_Cg t m (∑ j ∈ Finset.range k, G ^ (k - 1 - j) * H j * G ^ j) 0 := by
      refine Finset.sum_induction _ (fun M ↦ t3_Cg t m M 0) (fun A B hA hB ↦ ?_)
        (t3_Cg_of_eq rfl) fun j _ ↦ ?_
      · simpa using hA.add hB
      · have := ((hH j).mul_left (G ^ (k - 1 - j))).mul_right (G ^ j)
        simpa using this
    refine ⟨G * S + H k * (∑ j ∈ Finset.range k, G ^ (k - 1 - j) * H j * G ^ j) + H k * S,
      ?_, ?_⟩
    · have h1 : t3_Cg t (2 * m) (G * S) 0 := by simpa using hS.mul_left G
      have h2 := (hH k).mul_zero hsum
      have h3 := ((hH k).mul_zero hS).mono (by omega : 2 * m ≤ m + 2 * m)
      rw [← two_mul] at h2
      simpa using (h1.add h2).add h3
    · rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append, e]
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_mul]
      have hG : G * ∑ j ∈ Finset.range k, G ^ (k - 1 - j) * H j * G ^ j =
          ∑ j ∈ Finset.range k, G ^ (k - j) * H j * G ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ', ← mul_assoc, ← mul_assoc]
      rw [← hG, pow_succ']
      noncomm_ring

lemma t3_Cg.nsmul (k : ℕ) (h : t3_Cg t n M N) : t3_Cg t n (k • M) (k • N) := by
  rw [← Nat.cast_smul_eq_nsmul D, ← Nat.cast_smul_eq_nsmul D]; exact h.smul _

lemma t3_Cg_of_sub (Q : Matrix (Fin 2) (Fin 2) D) (h : M - N = Q) (hQ : t3_Cg t n Q 0) :
    t3_Cg t n M N := by
  obtain ⟨E, hE⟩ := hQ
  exact ⟨E, by rw [h, ← hE, sub_zero]⟩

lemma t3_Cg.mul_V (h1 : t3_Cg t a M M') (h2 : t3_Cg t b N 0) :
    t3_Cg t (a + b) (M * N) (M' * N) := by
  have h1' : t3_Cg t a (M - M') 0 := by
    obtain ⟨E, hE⟩ := h1; exact ⟨E, by rw [sub_zero, hE]⟩
  exact t3_Cg_of_sub _ (by rw [sub_mul]) (h1'.mul_zero h2)

lemma t3_Cg.V_mul (h2 : t3_Cg t b N 0) (h1 : t3_Cg t a M M') :
    t3_Cg t (b + a) (N * M) (N * M') := by
  have h1' : t3_Cg t a (M - M') 0 := by
    obtain ⟨E, hE⟩ := h1; exact ⟨E, by rw [sub_zero, hE]⟩
  exact t3_Cg_of_sub _ (by rw [mul_sub]) (h2.mul_zero h1')

lemma t3_V_add (h1 : t3_Cg t n M 0) (h2 : t3_Cg t n N 0) : t3_Cg t n (M + N) 0 := by
  simpa using h1.add h2

lemma t3_V_mul_left (P : Matrix (Fin 2) (Fin 2) D) (h : t3_Cg t n M 0) : t3_Cg t n (P * M) 0 := by
  simpa using h.mul_left P

lemma t3_V_nsmul (k : ℕ) (h : t3_Cg t n M 0) : t3_Cg t n (k • M) 0 := by
  obtain ⟨E, hE⟩ := h
  rw [sub_zero] at hE
  exact ⟨k • E, by rw [sub_zero, hE, smul_comm]⟩

lemma t3_mat_five (h5 : (5 : D) = 0) : (5 : Matrix (Fin 2) (Fin 2) D) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply, h5]

/-- The identity behind `t3_five_blocks` (P325 (a) for the words of length `≤ 1` in `Y`, `Z`). -/
lemma t3_nc_id {A : Type*} [Ring A] (W Y Z S : A) :
    (3 + W) ^ 5 +
      (∑ j ∈ Finset.range 5, (3 + W) ^ (5 - 1 - j) * (j • Y + (j ^ 2) • Z) * (3 + W) ^ j) + S -
      (3 * 1 + W ^ 5) = S + (
      57 * (W ^ 0 * Y * W ^ 3) + 4 * (W ^ 0 * Y * W ^ 4) + 39 * (W ^ 1 * Y * W ^ 2)
        + 3 * (W ^ 1 * Y * W ^ 3) + 21 * (W ^ 2 * Y * W ^ 1) + 2 * (W ^ 2 * Y * W ^ 2)
        + 3 * (W ^ 3 * Y * W ^ 0) + 1 * (W ^ 3 * Y * W ^ 1) + 2700 * (W ^ 0 * Z * W ^ 1)
        + 1143 * (W ^ 0 * Z * W ^ 2) + 219 * (W ^ 0 * Z * W ^ 3) + 16 * (W ^ 0 * Z * W ^ 4)
        + 540 * (W ^ 1 * Z * W ^ 0) + 414 * (W ^ 1 * Z * W ^ 1) + 105 * (W ^ 1 * Z * W ^ 2)
        + 9 * (W ^ 1 * Z * W ^ 3) + 63 * (W ^ 2 * Z * W ^ 0) + 33 * (W ^ 2 * Z * W ^ 1)
        + 4 * (W ^ 2 * Z * W ^ 2) + 3 * (W ^ 3 * Z * W ^ 0) + 1 * (W ^ 3 * Z * W ^ 1)) + 5 * (
      48 * 1 + 81 * W + 54 * W ^ 2 + 18 * W ^ 3 + 3 * W ^ 4 + 162 * (W ^ 0 * Y * W ^ 0)
        + 162 * (W ^ 0 * Y * W ^ 1) + 63 * (W ^ 0 * Y * W ^ 2) + 54 * (W ^ 1 * Y * W ^ 0)
        + 36 * (W ^ 1 * Y * W ^ 1) + 9 * (W ^ 2 * Y * W ^ 0) + 486 * (W ^ 0 * Z * W ^ 0)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reducePow, Nat.reduceSub]
  noncomm_ring
  simp only [zero_smul, zero_add]

/-- Five blocks `F_j ≡ 3 + W + jY + j²Z`: modulo `tⁿ` their product is `3 + W⁵`, given
`(5 : D) = 0` and enough divisibility of `W`, `Y`, `Z` (`P325 (a)` in the form of the explicit
identities below). -/
lemma t3_five_blocks {c : ℕ} (h5 : (5 : D) = 0) {W Y Z : Matrix (Fin 2) (Fin 2) D}
    {F : ℕ → Matrix (Fin 2) (Fin 2) D}
    (hW : t3_Cg t a W 0) (hY : t3_Cg t b Y 0) (hZ : t3_Cg t c Z 0)
    (h1 : n ≤ 2 * b) (h2 : b ≤ c) (h3 : n ≤ 3 * a + b) (h4 : n ≤ a + c)
    (hF : ∀ j : ℕ, t3_Cg t n (F j) (3 + W + j • Y + (j ^ 2) • Z)) :
    t3_Cg t n (F 4 * F 3 * F 2 * F 1 * F 0) (3 + W ^ 5) := by
  set H : ℕ → Matrix (Fin 2) (Fin 2) D := fun j ↦ j • Y + (j ^ 2) • Z with hHdef
  have hH : ∀ j, t3_Cg t b (H j) 0 := fun j ↦
    t3_V_add (t3_V_nsmul j hY) (t3_V_nsmul (j ^ 2) (hZ.mono h2))
  obtain ⟨S, hS, e⟩ := t3_prod_lin (3 + W) H hH 5
  have hP : t3_Cg t n (F 4 * F 3 * F 2 * F 1 * F 0)
      ((List.map (fun j ↦ 3 + W + H j) (List.range 5).reverse).prod) := by
    have hl : (List.map (fun j ↦ 3 + W + H j) (List.range 5).reverse).prod =
        (3 + W + H 4) * (3 + W + H 3) * (3 + W + H 2) * (3 + W + H 1) * (3 + W + H 0) := by
      simp [List.range_succ, mul_assoc]
    rw [hl]
    simp only [hHdef, ← add_assoc]
    exact (((((hF 4).mul (hF 3)).mul (hF 2)).mul (hF 1)).mul (hF 0))
  rw [e] at hP
  have hvY : ∀ k l : ℕ, 3 ≤ k + l → t3_Cg t n (W ^ k * Y * W ^ l) 0 := fun k l hkl ↦
    (((hW.pow_zero k).mul_zero hY).mul_zero (hW.pow_zero l)).mono (by nlinarith)
  have hvZ : ∀ k l : ℕ, 1 ≤ k + l → t3_Cg t n (W ^ k * Z * W ^ l) 0 := fun k l hkl ↦
    (((hW.pow_zero k).mul_zero hZ).mul_zero (hW.pow_zero l)).mono (by nlinarith)
  have hHigh : t3_Cg t n (
      57 * (W ^ 0 * Y * W ^ 3) + 4 * (W ^ 0 * Y * W ^ 4) + 39 * (W ^ 1 * Y * W ^ 2)
        + 3 * (W ^ 1 * Y * W ^ 3) + 21 * (W ^ 2 * Y * W ^ 1) + 2 * (W ^ 2 * Y * W ^ 2)
        + 3 * (W ^ 3 * Y * W ^ 0) + 1 * (W ^ 3 * Y * W ^ 1) + 2700 * (W ^ 0 * Z * W ^ 1)
        + 1143 * (W ^ 0 * Z * W ^ 2) + 219 * (W ^ 0 * Z * W ^ 3) + 16 * (W ^ 0 * Z * W ^ 4)
        + 540 * (W ^ 1 * Z * W ^ 0) + 414 * (W ^ 1 * Z * W ^ 1) + 105 * (W ^ 1 * Z * W ^ 2)
        + 9 * (W ^ 1 * Z * W ^ 3) + 63 * (W ^ 2 * Z * W ^ 0) + 33 * (W ^ 2 * Z * W ^ 1)
        + 4 * (W ^ 2 * Z * W ^ 2) + 3 * (W ^ 3 * Z * W ^ 0) + 1 * (W ^ 3 * Z * W ^ 1)) 0 := by
    repeat' with_reducible refine t3_V_add ?_ ?_
    all_goals with_reducible refine t3_V_mul_left _ ?_
    all_goals first
      | with_reducible exact hvY _ _ (by norm_num)
      | with_reducible exact hvZ _ _ (by norm_num)
  have hId := t3_nc_id W Y Z S
  rw [t3_mat_five h5, zero_mul, add_zero, mul_one] at hId
  exact hP.trans (t3_Cg_of_sub _ hId (t3_V_add (hS.mono h1) hHigh))


end Cong

/-! ## Second-order Taylor expansion of `N_k(x)` at `x = 1` -/

section Taylor

variable {D : Type*} [CommRing D]

lemma t3_poly_taylor2 (p : D[X]) : ∃ c : D, ∀ y : D, ∃ g : D,
    p.eval (1 + y) = p.eval 1 + y * p.derivative.eval 1 + y ^ 2 * c + y ^ 3 * g := by
  set f := taylor 1 p with hf
  have hdiv : (X : D[X]) ^ 3 ∣ f - (C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2) := by
    rw [X_pow_dvd_iff]; intro d hd
    interval_cases d <;> simp [coeff_X, coeff_C, coeff_X_pow]
  obtain ⟨h, hh⟩ := hdiv
  refine ⟨f.coeff 2, fun y ↦ ⟨h.eval y, ?_⟩⟩
  have e1 : p.eval (1 + y) = f.eval y := by rw [hf, taylor_eval, add_comm]
  have e2 := congrArg (eval y) (sub_eq_iff_eq_add.1 hh)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at e2
  rw [e1, e2, hf, taylor_coeff_zero, taylor_coeff_one]
  ring

lemma t3_N_taylor2 (q : D) (k : ℕ) : ∃ T₂ : Matrix (Fin 2) (Fin 2) D, ∀ y : D, ∃ Rm,
    t3_N q (1 + y) k = t3_N q 1 k + y • t3_dN q 1 k + y ^ 2 • T₂ + y ^ 3 • Rm := by
  choose c hc using fun (a b : D) (n : ℕ) ↦ t3_poly_taylor2 (t3_Pp q a b n)
  refine ⟨!![c 0 1 (k + 1), c 1 0 (k + 1); c 0 1 k, c 1 0 k], fun y ↦ ?_⟩
  choose g hg using fun (a b : D) (n : ℕ) ↦ hc a b n y
  refine ⟨!![g 0 1 (k + 1), g 1 0 (k + 1); g 0 1 k, g 1 0 k], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N, t3_dN, t3_P_eq_eval, t3_dP, hg]

end Taylor

/-! ## The induction step -/

section Step

lemma t3_block5x {A : Type*} [CommRing A] (q x : A) (L : ℕ) :
    t3_N q x (5 * L) = t3_N q (x * q ^ (4 * L)) L * t3_N q (x * q ^ (3 * L)) L *
      t3_N q (x * q ^ (2 * L)) L * t3_N q (x * q ^ (1 * L)) L * t3_N q (x * q ^ (0 * L)) L := by
  have e : ∀ j : ℕ, (j + 1) * L = j * L + L := fun j ↦ by ring
  have hN : ∀ j : ℕ, t3_N q x ((j + 1) * L) = t3_N q (x * q ^ (j * L)) L * t3_N q x (j * L) :=
    fun j ↦ by rw [e, t3_N_add]
  have e5 : 5 * L = (4 + 1) * L := by ring
  rw [e5, hN, hN, hN, hN, hN, zero_mul, t3_N_zero, mul_one]
  simp only [mul_assoc]

lemma t3_smul_pow {A : Type*} [CommRing A] (c : A) (M : Matrix (Fin 2) (Fin 2) A) :
    ∀ k : ℕ, (c • M) ^ k = c ^ k • M ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, t3_smul_pow c M k, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ,
      ← pow_succ]

lemma t3_G_pow5 {A : Type*} [CommRing A] (ε : A) (hε : ε * ε = 0)
    (D K : Matrix (Fin 2) (Fin 2) A) (hD : D * D = 1) (hDK : D * K = -(K * D)) :
    (D + ε • K) ^ 5 = D + ε • K := by
  have hGG : (D + ε • K) * (D + ε • K) = 1 := by
    have : (D + ε • K) * (D + ε • K) = D * D + ε • (D * K + K * D) + (ε * ε) • (K * K) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      abel
    rw [this, hD, hDK, hε, zero_smul, neg_add_cancel, smul_zero, add_zero, add_zero]
  have : (D + ε • K) ^ 5 = ((D + ε • K) * (D + ε • K)) * (((D + ε • K) * (D + ε • K)) *
      (D + ε • K)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this, hGG, one_mul, one_mul]

lemma t3_fst_three {A : Type*} [CommRing A] : TrivSqZeroExt.fst (3 : DualNumber A) = 3 := by
  have := TrivSqZeroExt.fst_natCast (R := A) (M := A) 3
  exact_mod_cast this

lemma t3_snd_three {A : Type*} [CommRing A] : TrivSqZeroExt.snd (3 : DualNumber A) = 0 := by
  have := TrivSqZeroExt.snd_natCast (R := A) (M := A) 3
  exact_mod_cast this

lemma t3_map_three {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (3 : Matrix (Fin 2) (Fin 2) A).map f = 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply, map_ofNat]


/-- The scalar estimates for one block: `y = (1 + εt)(1 + Ju + u²w) − 1`, `u = tP`, `ε² = 0`. -/
lemma t3_scal {S : Type*} [CommRing S] (ε t P J w : S) (hε : ε * ε = 0) :
    (1 + ε * t) * (1 + J * (t * P) + (t * P) ^ 2 * w) - 1 - ε * t - J * (t * P) * (1 + ε * t) =
      (t * P) ^ 2 * ((1 + ε * t) * w) ∧
    t ^ 3 * P ^ 2 ∣ ((1 + ε * t) * (1 + J * (t * P) + (t * P) ^ 2 * w) - 1) ^ 2 -
      2 * (ε * t) * (J * (t * P)) - J ^ 2 * (t * P) ^ 2 ∧
    t ^ 3 * P ^ 2 ∣ ((1 + ε * t) * (1 + J * (t * P) + (t * P) ^ 2 * w) - 1) ^ 3 := by
  refine ⟨by ring, ⟨2 * ε * J ^ 2 + 4 * ε * J * P * t * w + 2 * ε * P ^ 2 * t ^ 2 * w ^ 2 +
    2 * ε * w + 2 * J * P * w + P ^ 2 * t * w ^ 2, ?_⟩,
    ⟨(J + P * t * w) ^ 2 * (3 * ε * J * P * t + 3 * ε * P ^ 2 * t ^ 2 * w + 3 * ε + J * P +
      P ^ 2 * t * w), ?_⟩⟩
  · linear_combination t ^ 2 * (J * P * t + P ^ 2 * t ^ 2 * w + 1) ^ 2 * hε
  · linear_combination t ^ 3 * (J * P * t + P ^ 2 * t ^ 2 * w + 1) ^ 2 *
      (ε * J * P * t + ε * P ^ 2 * t ^ 2 * w + ε + 3 * J * P + 3 * P ^ 2 * t * w) * hε

variable {R : Type*} [CommRing R]

/-- The induction step of P325 (c), for any `q` with `q^{jL} = 1 + jr u + u² w_j`,
`u = X^{5(e+1)}`, any `D` with `D² = 1` and any `K` with `DK = −KD`. -/
lemma t3_c_step (h5 : (5 : R) = 0) (q : R[X]) (L r e : ℕ)
    (Dm Km E1 E2 : Matrix (Fin 2) (Fin 2) R[X]) (hD : Dm * Dm = 1) (hDK : Dm * Km = -(Km * Dm))
    (hq : ∀ j : ℕ, ∃ w : R[X], q ^ (j * L) =
      1 + ((j * r : ℕ) : R[X]) * X ^ (5 * e + 5) + X ^ (10 * e + 10) * w)
    (hA : t3_N q 1 L = 3 + (X : R[X]) ^ (2 * e + 2) • Dm + (X : R[X]) ^ (2 * e + 3) • E1)
    (hB : t3_dN q 1 L = (X : R[X]) ^ (2 * e + 1) • Km + (X : R[X]) ^ (2 * e + 2) • E2) :
    (∃ E, t3_N q 1 (5 * L) = 3 + (X : R[X]) ^ (10 * e + 10) • Dm + (X : R[X]) ^ (10 * e + 11) • E) ∧
    ∃ E, t3_dN q 1 (5 * L) = (X : R[X]) ^ (10 * e + 9) • Km + (X : R[X]) ^ (10 * e + 10) • E := by
  set ι : R[X] →+* DualNumber R[X] := TrivSqZeroExt.inlHom R[X] R[X] with hι
  set t : DualNumber R[X] := ι X with ht
  set ε : DualNumber R[X] := DualNumber.eps with hεdef
  have hε : ε * ε = 0 := DualNumber.eps_mul_eps
  have h5D : (5 : DualNumber R[X]) = 0 := by
    have : (5 : R[X]) = 0 := by rw [← map_ofNat C 5, h5, C_0]
    rw [← map_ofNat ι 5, this, map_zero]
  set n := 10 * e + 11 with hn
  -- the blocks
  obtain ⟨T₂, hT₂⟩ := t3_N_taylor2 (ι q) L
  set A' := t3_N (ι q) 1 L with hA'
  set B' := t3_dN (ι q) 1 L with hB'
  set Dm' := Dm.map ι
  set Km' := Km.map ι
  have hA2 : A' = 3 + t ^ (2 * e + 2) • Dm' + t ^ (2 * e + 3) • E1.map ι := by
    rw [hA', ← map_one ι, ← t3_N_map, hA]
    simp only [Matrix.map_add _ (map_add ι), t3_map_smul, t3_map_three, map_pow, t, Dm']
  have hB2 : B' = t ^ (2 * e + 1) • Km' + t ^ (2 * e + 2) • E2.map ι := by
    rw [hB', ← map_one ι, ← t3_dN_map, hB]
    simp only [Matrix.map_add _ (map_add ι), t3_map_smul, map_pow, t, Km']
  -- notation for one block
  set P : DualNumber R[X] := t ^ (5 * e + 4) with hP
  have htP1 : t ^ (5 * e + 5) = t * P := by rw [hP, ← pow_succ']
  have htP2 : t ^ (10 * e + 10) = (t * P) ^ 2 := by rw [← htP1, ← pow_mul]; ring_nf
  have htPn : t ^ n = t ^ 3 * P ^ 2 := by rw [hn, hP, ← pow_mul, ← pow_add]; ring_nf
  set xh : DualNumber R[X] := 1 + ε * t with hxh
  set W := t ^ (2 * e + 2) • Dm' + t ^ (2 * e + 3) • E1.map ι + (ε * t) • B' with hW
  set Y := ((r : DualNumber R[X]) * (t * P)) • (B' + (ε * t) • B' + (2 * ε * t) • T₂) with hY
  set Z := ((r : DualNumber R[X]) ^ 2 * (t * P) ^ 2) • T₂ with hZ
  set F : ℕ → Matrix (Fin 2) (Fin 2) (DualNumber R[X]) :=
    fun j ↦ t3_N (ι q) (xh * ι q ^ (j * L)) L with hF
  -- divisibility of the pieces
  have hBv : t3_Cg t (2 * e + 1) B' 0 := by
    rw [hB2]
    exact t3_V_add (t3_Cg_tsmul _ _) ((t3_Cg_tsmul _ _).mono (by omega))
  have hεt : t ^ 1 ∣ ε * t := Dvd.intro_left _ (by rw [pow_one])
  have hFj : ∀ j : ℕ, t3_Cg t n (F j) (3 + W + j • Y + (j ^ 2) • Z) := by
    intro j
    obtain ⟨w, hw⟩ := hq j
    have hqj : ι q ^ (j * L) =
        1 + ((j : DualNumber R[X]) * r) * (t * P) + (t * P) ^ 2 * ι w := by
      rw [← map_pow, hw, ← htP2, ← htP1]
      simp [t]
    obtain ⟨hs1, hs2, hs3⟩ := t3_scal ε t P ((j : DualNumber R[X]) * r) (ι w) hε
    set y := (1 + ε * t) * (1 + (j * r : DualNumber R[X]) * (t * P) + (t * P) ^ 2 * ι w) - 1
      with hy
    obtain ⟨Rm, hRm⟩ := hT₂ y
    have e1 : F j = t3_N (ι q) (1 + y) L := by
      simp only [hF, hqj, hxh, hy, add_sub_cancel]
    rw [e1, hRm, ← htPn] at *
    refine t3_Cg_of_sub (((t * P) ^ 2 * ((1 + ε * t) * ι w)) • B' +
      (y ^ 2 - 2 * (ε * t) * ((j * r : DualNumber R[X]) * (t * P)) -
        (j * r : DualNumber R[X]) ^ 2 * (t * P) ^ 2) • T₂ + y ^ 3 • Rm) ?_ ?_
    · rw [hA2, ← Nat.cast_smul_eq_nsmul (DualNumber R[X]) j Y,
        ← Nat.cast_smul_eq_nsmul (DualNumber R[X]) (j ^ 2) Z, ← hs1]
      simp only [hW, hY, hZ, Nat.cast_pow]
      module
    · refine t3_V_add (t3_V_add ?_ ?_) ?_
      · exact (t3_Cg.dvd_smul (a := 10 * e + 10) ⟨_, by rw [htP2]⟩ hBv).mono (by omega)
      · exact (t3_Cg.dvd_smul hs2 (t3_Cg_zero_left (t := t))).mono (by omega)
      · exact (t3_Cg.dvd_smul hs3 (t3_Cg_zero_left (t := t))).mono (by omega)
  have hWv : t3_Cg t (2 * e + 2) W 0 := by
    refine t3_V_add (t3_V_add (t3_Cg_tsmul _ _) ((t3_Cg_tsmul _ _).mono (by omega))) ?_
    exact (t3_Cg.dvd_smul hεt hBv).mono (by omega)
  have hYv : t3_Cg t (5 * e + 6) Y 0 := by
    have hin : t3_Cg t 1 (B' + (ε * t) • B' + (2 * ε * t) • T₂) 0 := by
      refine t3_V_add (t3_V_add (hBv.mono (by omega)) ?_) ?_
      · exact (t3_Cg.dvd_smul hεt (t3_Cg_zero_left (t := t))).mono (by omega)
      · exact (t3_Cg.dvd_smul (show t ^ 1 ∣ 2 * ε * t from ⟨2 * ε, by ring⟩)
          (t3_Cg_zero_left (t := t))).mono (by omega)
    exact (t3_Cg.dvd_smul (a := 5 * e + 5)
      (show t ^ (5 * e + 5) ∣ (r : DualNumber R[X]) * (t * P) from ⟨r, by rw [htP1]; ring⟩)
      hin).mono (by omega)
  have hZv : t3_Cg t (10 * e + 10) Z 0 :=
    (t3_Cg.dvd_smul (show t ^ (10 * e + 10) ∣ (r : DualNumber R[X]) ^ 2 * (t * P) ^ 2 from
      ⟨(r : DualNumber R[X]) ^ 2, by rw [htP2]; ring⟩) (t3_Cg_zero_left (t := t))).mono (by omega)
  have hfive := t3_five_blocks (n := n) h5D hWv hYv hZv (by omega) (by omega) (by omega)
    (by omega) hFj
  -- `W⁵`
  have hD' : Dm' * Dm' = 1 := by
    rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hDK' : Dm' * Km' = -(Km' * Dm') := by
    rw [← Matrix.map_mul, hDK, ← Matrix.map_mul, Matrix.map_neg _ (map_neg ι)]
  set G := Dm' + ε • Km' with hG
  have hG5 : G ^ 5 = G := t3_G_pow5 ε hε Dm' Km' hD' hDK'
  have hW0 : W = t ^ (2 * e + 2) • (G + t • (E1.map ι + ε • E2.map ι)) := by
    rw [hW, hB2, hG]
    module
  have hW5 : t3_Cg t n (W ^ 5) (t ^ (10 * e + 10) • G) := by
    rw [hW0, t3_smul_pow, ← pow_mul, show (2 * e + 2) * 5 = 10 * e + 10 by ring, hn]
    have h1 : t3_Cg t 1 (G + t • (E1.map ι + ε • E2.map ι)) G :=
      ⟨E1.map ι + ε • E2.map ι, by rw [pow_one, add_sub_cancel_left]⟩
    have h2 := t3_Cg.tsmul (10 * e + 10) (h1.pow 5)
    rwa [hG5] at h2
  -- the block product at `x = 1 + εt`
  have hblock := t3_block5x (ι q) xh L
  have hsq : (ε * t) ^ 2 = 0 := by rw [mul_pow, sq, hε, zero_mul]
  rw [hxh, t3_N_add_sq _ _ _ hsq] at hblock
  have hfin : t3_Cg t n (t3_N (ι q) 1 (5 * L) + (ε * t) • t3_dN (ι q) 1 (5 * L))
      (3 + t ^ (10 * e + 10) • G) := by
    rw [hblock]
    refine hfive.trans ?_
    simpa using (t3_Cg_of_eq (rfl : (3 : Matrix (Fin 2) (Fin 2) (DualNumber R[X])) = 3)).add hW5
  obtain ⟨E, hE⟩ := hfin
  rw [← map_one ι, ← t3_N_map, ← t3_dN_map] at hE
  have hX : ∀ k : ℕ, t ^ k = ι (X ^ k) := fun k ↦ by rw [map_pow]
  rw [hX, hX, hG, hn] at hE
  refine ⟨⟨E.map TrivSqZeroExt.fst, ?_⟩, ⟨E.map TrivSqZeroExt.snd, ?_⟩⟩
  · refine Matrix.ext fun i j ↦ ?_
    have h := congrArg (fun M ↦ (M i j).fst) hE
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.ofNat_apply, ι, ε, t, Dm', Km', TrivSqZeroExt.fst_mul, t3_fst_three] at h ⊢ <;>
    linear_combination h
  · refine Matrix.ext fun i j ↦ ?_
    have h := congrArg (fun M ↦ (M i j).snd) hE
    refine isRegular_X.left ?_
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.ofNat_apply, ι, ε, t, Dm', Km', TrivSqZeroExt.snd_mul, t3_snd_three] at h ⊢ <;>
    linear_combination h


end Step

/-! ## Lemma P325 (c) -/

section Main

variable {R : Type*} [CommRing R] [CharP R 5] {r : ℕ} {z : R}

lemma t3_q_pow (hz : (cyclotomic r R).IsRoot z) {a e : ℕ} (he : 5 ^ a = e + 1) (j : ℕ) :
    ∃ w : R[X], t3_q z ^ (j * (5 ^ (a + 1) * r)) =
      1 + ((j * r : ℕ) : R[X]) * X ^ (5 * e + 5) + X ^ (10 * e + 10) * w := by
  obtain ⟨w, hw⟩ := t3_one_add_pow ((X : R[X]) ^ (5 * e + 5)) (j * r)
  refine ⟨(((j * r).choose 2 : ℕ) : R[X]) + X ^ (5 * e + 5) * w, ?_⟩
  have hz' : z ^ (j * (5 ^ (a + 1) * r)) = 1 := by
    rw [show j * (5 ^ (a + 1) * r) = r * (j * 5 ^ (a + 1)) by ring, pow_mul, t3_z_pow hz,
      one_pow]
  have h5a : 5 ^ (a + 1) = 5 * e + 5 := by rw [pow_succ, he]; ring
  have hfr : ((1 : R[X]) + X) ^ (5 ^ (a + 1)) = 1 + X ^ (5 * e + 5) := by
    rw [add_pow_char_pow (p := 5), one_pow, h5a]
  unfold t3_q
  rw [mul_pow, ← map_pow, hz', map_one, one_mul,
    show j * (5 ^ (a + 1) * r) = 5 ^ (a + 1) * (j * r) by ring, pow_mul, hfr, hw]
  ring

omit [CharP R 5] in
lemma t3_DK (h5 : ¬ 5 ∣ r) :
    (t3_Dmat R r).map C * (t3_Dmat R r).map C = 1 ∧
    (t3_Dmat R r).map C * (t3_Kmat z r).map C = -((t3_Kmat z r).map C * (t3_Dmat R r).map C) := by
  have hL := t3_legendre_sq (R := R) h5
  refine ⟨?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_one C (map_zero C) (map_one C)]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [t3_Dmat, Matrix.mul_apply] <;>
      linear_combination hL
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_neg _ (map_neg C)]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [t3_Dmat, t3_Kmat, Matrix.mul_apply] <;> ring

/-- P325 (c) in the form `a + 1`: with `d = 2·5^a`, `N_{5^{a+1} r}(1; q) = 3 + X^d D_r + O(X^{d+1})`
and `N′_{5^{a+1} r}(1; q) = X^{d−1} K_r + O(X^d)`. -/
theorem t3_c (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) : ∀ a : ℕ,
    (∃ E, t3_N (t3_q z) 1 (5 ^ (a + 1) * r) = 3 + (X : R[X]) ^ (2 * 5 ^ a) • (t3_Dmat R r).map C +
      (X : R[X]) ^ (2 * 5 ^ a + 1) • E) ∧
    ∃ E, t3_dN (t3_q z) 1 (5 ^ (a + 1) * r) = (X : R[X]) ^ (2 * 5 ^ a - 1) • (t3_Kmat z r).map C +
      (X : R[X]) ^ (2 * 5 ^ a) • E
  | 0 => by
    obtain ⟨h1, h2⟩ := lemmaP325_b hr h5 hz
    simpa using And.intro h1 h2
  | a + 1 => by
    obtain ⟨⟨E1, hA⟩, ⟨E2, hB⟩⟩ := t3_c hr h5 hz a
    obtain ⟨e, he⟩ : ∃ e, 5 ^ a = e + 1 :=
      ⟨5 ^ a - 1, by have := Nat.one_le_pow a 5 (by norm_num); omega⟩
    rw [he, show 2 * (e + 1) = 2 * e + 2 by ring, show 2 * e + 2 + 1 = 2 * e + 3 by ring] at hA
    rw [he, show 2 * (e + 1) - 1 = 2 * e + 1 by omega, show 2 * (e + 1) = 2 * e + 2 by ring] at hB
    have h5R : (5 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 5
    obtain ⟨hD, hDK⟩ := t3_DK (z := z) h5
    have := t3_c_step h5R (t3_q z) (5 ^ (a + 1) * r) r e _ _ E1 E2 hD hDK (t3_q_pow hz he) hA hB
    have e1 : 5 ^ (a + 1 + 1) * r = 5 * (5 ^ (a + 1) * r) := by ring
    have e2 : 2 * 5 ^ (a + 1) = 10 * e + 10 := by rw [pow_succ, he]; ring
    rw [e1, e2, show 10 * e + 10 - 1 = 10 * e + 9 by omega]
    exact this

end Main

section Tagged

variable {R : Type*} [CommRing R] [CharP R 5] {r : ℕ} {z : R}

/-- **Lemma P325 (c)** (v241, all powers `5^a r`). Let `R` have characteristic `5`, `r ≥ 1` odd
with `5 ∤ r`, `z` a root of `Φ_r` in `R`, and `q = z(1 + π)` with `π = X`. For every `a ≥ 1`,
with `d_a = 2·5^{a−1}`, in `M₂(R[π])`:
`N_{5^a r}(1; q) = 3I + π^{d_a} D_r + O(π^{d_a+1})` and
`N′_{5^a r}(1; q) = π^{d_a−1} K_r + O(π^{d_a})`, with `D_r = (r/5) diag(1, −1)` and
`K_r = (0, r T_r(1; z); −r S_{r−1}(1; z), 0)`; `O(πⁿ)` means `πⁿ • E` for some matrix `E`.

Scope: stated for any commutative ring of characteristic `5` with a root `z` of `Φ_r`; the
paper's `R_r = 𝔽₅[z]/(Φ_r)` is the case `R = AdjoinRoot Φ_r`. Proof by induction from (b): the
block product `N_{5L}(x) = Π_j N_L(x q^{jL})` at `x = 1 + επ` over the dual numbers, each block
expanded to second order, the terms linear in the perturbation cancelling by the vanishing sums
of (a) (as explicit identities), and `(3 + W)⁵ = 3 + W⁵` in characteristic `5`.

[formalises: v241 Lemma P325 (c)] -/
theorem lemmaP325_c (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) (a : ℕ)
    (ha : 1 ≤ a) :
    (∃ E, t3_N (t3_q z) 1 (5 ^ a * r) = 3 + (X : R[X]) ^ (2 * 5 ^ (a - 1)) • (t3_Dmat R r).map C +
      (X : R[X]) ^ (2 * 5 ^ (a - 1) + 1) • E) ∧
    ∃ E, t3_dN (t3_q z) 1 (5 ^ a * r) =
      (X : R[X]) ^ (2 * 5 ^ (a - 1) - 1) • (t3_Kmat z r).map C +
      (X : R[X]) ^ (2 * 5 ^ (a - 1)) • E := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simpa using t3_c hr h5 hz b

/-- **Lemma P325** (v241): (a) the ordered sums `Σ_{4 ≥ j₁ > ⋯ > j_k ≥ 0} Π jᵢ^{aᵢ}` vanish in
`𝔽₅` when `k + Σ aᵢ ≤ 4`; (b) `N_{5r}(1; q) = 3I + π² D_r + O(π³)`,
`N′_{5r}(1; q) = π K_r + O(π²)`; (c) for every `a ≥ 1`, with `d_a = 2·5^{a−1}`,
`N_{5^a r}(1; q) = 3I + π^{d_a} D_r + O(π^{d_a+1})`,
`N′_{5^a r}(1; q) = π^{d_a−1} K_r + O(π^{d_a})`.
Notation as in `lemmaP325_b` and `lemmaP325_c`; (a) is `V241.lemmaP325_a`.

Scope: (b) and (c) are stated for any commutative ring `R` of characteristic `5` with a root `z`
of `Φ_r` (the paper's `R_r = 𝔽₅[z]/(Φ_r)` is one); (a) for `k = 1, …, 4` as nested sums.

[formalises: v241 Lemma P325] -/
theorem lemmaP325 (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    ((∀ a₁ : ℕ, 1 + a₁ ≤ 4 → ∑ j₁ ∈ Finset.range 5, ((j₁ : ZMod 5) ^ a₁) = 0) ∧
      (∀ a₁ a₂ : ℕ, 2 + a₁ + a₂ ≤ 4 →
        ∑ j₁ ∈ Finset.range 5, ∑ j₂ ∈ Finset.range j₁,
          ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂) = 0) ∧
      (∀ a₁ a₂ a₃ : ℕ, 3 + a₁ + a₂ + a₃ ≤ 4 →
        ∑ j₁ ∈ Finset.range 5, ∑ j₂ ∈ Finset.range j₁, ∑ j₃ ∈ Finset.range j₂,
          ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂ * (j₃ : ZMod 5) ^ a₃) = 0) ∧
      (∀ a₁ a₂ a₃ a₄ : ℕ, 4 + a₁ + a₂ + a₃ + a₄ ≤ 4 →
        ∑ j₁ ∈ Finset.range 5, ∑ j₂ ∈ Finset.range j₁, ∑ j₃ ∈ Finset.range j₂,
          ∑ j₄ ∈ Finset.range j₃,
            ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂ * (j₃ : ZMod 5) ^ a₃ *
              (j₄ : ZMod 5) ^ a₄) = 0)) ∧
    ((∃ E, t3_N (t3_q z) 1 (5 * r) =
        3 + (X : R[X]) ^ 2 • (t3_Dmat R r).map C + (X : R[X]) ^ 3 • E) ∧
      ∃ E, t3_dN (t3_q z) 1 (5 * r) = (X : R[X]) • (t3_Kmat z r).map C + (X : R[X]) ^ 2 • E) ∧
    ∀ a : ℕ, 1 ≤ a →
      (∃ E, t3_N (t3_q z) 1 (5 ^ a * r) =
        3 + (X : R[X]) ^ (2 * 5 ^ (a - 1)) • (t3_Dmat R r).map C +
          (X : R[X]) ^ (2 * 5 ^ (a - 1) + 1) • E) ∧
      ∃ E, t3_dN (t3_q z) 1 (5 ^ a * r) =
        (X : R[X]) ^ (2 * 5 ^ (a - 1) - 1) • (t3_Kmat z r).map C +
        (X : R[X]) ^ (2 * 5 ^ (a - 1)) • E :=
  ⟨V241.lemmaP325_a, lemmaP325_b hr h5 hz, lemmaP325_c hr h5 hz⟩

end Tagged

end MockTheta.T3
