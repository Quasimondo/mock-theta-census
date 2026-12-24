module

public import MockTheta.IrrMaassSharp
public import MockTheta.IrrMaassSharpDeg
public import MockTheta.IrrMaassDegree
public import MockTheta.IrrPadeA
public import MockTheta.IrrSigmaReal
import Mathlib.Tactic

/-!
# v243 Theorem 261 (e): divisors and degrees of `A_{M,k}`, `B_{M,k}` at general `k`

The construction of v239 Theorem 254 / v240 Theorem 257 (`Q = q²`, `a = −qˢ`, `s ∈ {3, 4}`) at
a general iteration depth `k` in place of `k = M`:

* the common divisor `g_{M,k} = g_M^{(0,♯)} g_{M,k}^{(1)}` (`mk243_g`): the sharp window divisor of
  v240 Lemma P324 (independent of `k`) times the odd divisor of v239 Lemma P321 (a) at depth `k`;
  they are coprime, so the product divides `A_{M,k}` and `B_{M,k}`;
* `deg B_{M,k}, deg A_{M,k} ≤ D_s(M, k) = 4M² + 2k² + 2(s−1)M + (4−s)k + (s−3)` (v243 Theorem 261
  (e), from the `k`-independent bounds on `deg e_j`, `deg p_m` of v239 Lemma P322 (a)).
-/

@[expose] public section

open Finset Polynomial Real

namespace MockTheta.V243

open MockTheta.V239

/-! ### The common divisor at depth `k` -/

/-- The sharp window divisor and the odd divisor at any depth `k` are coprime over `ℚ`. -/
theorem mk243_isCoprime (s M k : ℕ) :
    IsCoprime ((g0s s M).map (Int.castRingHom ℚ)) ((gM2 M k).map (Int.castRingHom ℚ)) := by
  rw [g0s, gM2, Polynomial.map_prod, Polynomial.map_prod]
  refine IsCoprime.prod_left fun p _ ↦ IsCoprime.prod_right fun d hd ↦ ?_
  simp only [Polynomial.map_pow, map_cyclotomic]
  refine (cyclotomic.isCoprime_rat ?_).pow
  intro h
  have hodd := (mem_filter.1 hd).2
  rw [← h] at hodd
  exact Nat.not_even_iff_odd.2 hodd (even_two_mul p)

/-- `g_M^{(0,♯)}` divides `A_{M,k}` and `B_{M,k}` for every `k` (v240 Lemma P324: it divides
every coefficient `e_j`, `p_m`). -/
theorem mk243_g0s_dvd {s M : ℕ} (hs : s = 3 ∨ s = 4) (k : ℕ) :
    g0s s M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k ∧
      g0s s M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k := by
  have ha : (X : ℤ[X]) ^ 2 * -(X ^ (s - 2)) = -(X ^ s) := by
    rcases hs with rfl | rfl <;> ring
  have hQ : ∀ z, g0s s M ∣ QA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun j hj ↦ dvd_mul_of_dvd_left
      (g0s_dvd_eA hs (Nat.lt_succ_iff.1 (mem_range.1 hj))) _
  have hP : ∀ z, g0s s M ∣ PA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun m hm ↦ dvd_mul_of_dvd_left
      (g0s_dvd_pA hs (Nat.lt_succ_iff.1 (mem_range.1 hm))) _
  rw [AA, BA, ha]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right (hP _) _) (dvd_mul_of_dvd_left (hQ _) _),
    dvd_mul_of_dvd_left (hQ _) _⟩

/-- `g_{M,k}^{(1)} = ∏_{d ≤ M odd} Φ_d^{min(ν_d(k), 2⌊M/d⌋)}` divides `A_{M,k}` and `B_{M,k}` at
`a = −qˢ` (v239 Lemma P321 (a) at depth `k`). -/
theorem mk243_gM2_dvd {s : ℕ} (hs : 2 ≤ s) (M k : ℕ) :
    gM2 M k ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k ∧
      gM2 M k ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k := by
  have hcop : (↑((Icc 1 M).filter Odd) : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun d ↦ (cyclotomic d ℤ ^ nd2 M k d).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat hde).pow
  have hmap : ∀ p : ℤ[X], (∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M k d ∣ p) →
      gM2 M k ∣ p := by
    intro p hp
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gM2_monic M k), gM2,
      Polynomial.map_prod]
    exact prod_dvd_of_coprime hcop fun d hd ↦ Polynomial.map_dvd _ (hp d hd)
  have hdiv : ∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M k d ∣
      AA (X ^ 2) X (-(X ^ (s - 2))) M k ∧
      cyclotomic d ℤ ^ nd2 M k d ∣ BA (X ^ 2) X (-(X ^ (s - 2))) M k := fun d hd ↦ by
    have hodd := (mem_filter.1 hd).2
    have h2 : M / d ≤ (M + 1) / d := Nat.div_le_div_right (by omega)
    exact cyc_pow_dvd_AA_BA hodd hs (min_le_left _ _) ((min_le_right _ _).trans (by omega))
  exact ⟨hmap _ fun d hd ↦ (hdiv d hd).1, hmap _ fun d hd ↦ (hdiv d hd).2⟩

/-- The divisor `g_{M,k} = g_M^{(0,♯)} g_{M,k}^{(1)}`. -/
noncomputable def mk243_g (s M k : ℕ) : ℤ[X] := g0s s M * gM2 M k

lemma mk243_g_monic (s M k : ℕ) : (mk243_g s M k).Monic := (g0s_monic s M).mul (gM2_monic M k)

lemma mk243_natDegree_g (s M k : ℕ) :
    (mk243_g s M k).natDegree = (g0s s M).natDegree + (gM2 M k).natDegree :=
  (g0s_monic s M).natDegree_mul (gM2_monic M k)

/-- `g_{M,k}` divides `A_{M,k}` and `B_{M,k}`.
[formalises: v243 Theorem 261 (e, divisors)] -/
theorem mk243_g_dvd {s M : ℕ} (hs : s = 3 ∨ s = 4) (k : ℕ) :
    mk243_g s M k ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k ∧
      mk243_g s M k ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k := by
  obtain ⟨h0A, h0B⟩ := mk243_g0s_dvd hs (M := M) k
  obtain ⟨h1A, h1B⟩ := mk243_gM2_dvd (show 2 ≤ s by omega) M k
  have key : ∀ p : ℤ[X], g0s s M ∣ p → gM2 M k ∣ p → mk243_g s M k ∣ p := fun p h0 h1 ↦ by
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (mk243_g_monic s M k),
      mk243_g, Polynomial.map_mul]
    exact (mk243_isCoprime s M k).mul_dvd (Polynomial.map_dvd _ h0) (Polynomial.map_dvd _ h1)
  exact ⟨key _ h0A h1A, key _ h0B h1B⟩

/-- `|log |g_{M,k}(x)|| ≤ 8M(1 + log M)` for `|x| ≤ 1/2`. -/
lemma mk243_abs_log_g_le {x : ℝ} (hx : |x| ≤ 1 / 2) (s M k : ℕ) :
    (mk243_g s M k).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((mk243_g s M k).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + log M) := by
  obtain ⟨h0, l0⟩ := abs_log_g0s_le hx s M
  obtain ⟨h1, l1⟩ := abs_log_gM2_le hx M k
  rw [mk243_g, eval₂_mul]
  refine ⟨mul_ne_zero h0 h1, ?_⟩
  rw [abs_mul, log_mul (abs_ne_zero.2 h0) (abs_ne_zero.2 h1)]
  linarith [abs_add_le (log |(g0s s M).eval₂ (Int.castRingHom ℝ) x|)
    (log |(gM2 M k).eval₂ (Int.castRingHom ℝ) x|)]

/-! ### Degrees at depth `k` -/

lemma mk243_aux1 (j k : ℕ) : 2 * j * k + j ≤ j * j + k * k + k := by
  rcases le_total j k with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.le_mul_self t]

lemma mk243_aux2 (j k : ℕ) : 2 * j * k ≤ j * j + k * k := by
  rcases le_total j k with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

/-- `D_s(M, k) = 4M² + 2k² + 2(s−1)M + (4−s)k + (s−3)`. -/
def mk243_D (s M k : ℕ) : ℕ := 4 * M ^ 2 + 2 * k ^ 2 + 2 * (s - 1) * M + (4 - s) * k + (s - 3)

/-- `deg Q_M(z_k) ≤ 4M² + 2(s−1)M + k² + (4−s)k` (`deg(e_j z_k^j)` is maximal at `j = k`). -/
lemma mk243_natDegree_QA {s : ℕ} (hs : s = 3 ∨ s = 4) (M k : ℕ) :
    (QA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M (X * (X ^ 2) ^ k)).natDegree ≤
      4 * M ^ 2 + 2 * (s - 1) * M + k ^ 2 + (4 - s) * k := by
  rw [z2_eq]
  unfold QA eA
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  refine (add_le_add natDegree_mul_le le_rfl).trans ?_
  have h1 := natDegree_eP2_le hj'
  have h2 := deg_natDegree_apochX s 0 (2 * M - j)
  obtain ⟨u, rfl⟩ : ∃ u, M = j + u := ⟨M - j, by omega⟩
  rw [show 2 * (j + u) + 1 - j = j + 2 * u + 1 by omega] at h1
  rw [show 2 * (j + u) - j = j + 2 * u by omega] at h2 ⊢
  have := V239.choose_two_mul_two (j + 2 * u)
  have a1 := mk243_aux1 j k
  have a2 := mk243_aux2 j k
  rcases hs with rfl | rfl
  · norm_num at h2 ⊢; nlinarith
  · norm_num at h2 ⊢; nlinarith

/-- `deg P_M(z_k) ≤ 4M² + 2(s−1)M + k² + (s−3) − (s−2)k` (`deg(p_m z_k^m)` is maximal at
`m ∈ {k−1, k}`). -/
lemma mk243_natDegree_PA {s : ℕ} (hs : s = 3 ∨ s = 4) (M k : ℕ) :
    (PA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M (X * (X ^ 2) ^ k)).natDegree ≤
      4 * M ^ 2 + 2 * (s - 1) * M + k ^ 2 + (s - 3) - (s - 2) * k := by
  rw [z2_eq]
  unfold PA
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have h1 := natDegree_pA_le (show 3 ≤ s by omega) hm'
  obtain ⟨u, rfl⟩ : ∃ u, M = m + u := ⟨M - m, by omega⟩
  rcases hs with rfl | rfl
  · norm_num at h1 ⊢
    have e : m * (m + 2) ≤ 4 * (m + u) ^ 2 + 4 * (m + u) := by nlinarith
    have := (Nat.le_sub_iff_add_le e).1 h1
    have := mk243_aux1 k m
    refine Nat.le_sub_of_add_le ?_
    nlinarith
  · norm_num at h1 ⊢
    have e : m * (m + 3) ≤ 4 * (m + u) ^ 2 + 6 * (m + u) := by nlinarith
    have := (Nat.le_sub_iff_add_le e).1 h1
    have := mk243_aux2 (m + 1) k
    refine Nat.le_sub_of_add_le ?_
    nlinarith

/-- `deg B_{M,k} ≤ D_s(M, k)`.
[formalises: v243 Theorem 261 (e, degrees)] -/
theorem mk243_natDegree_BA_le {s : ℕ} (hs : s = 3 ∨ s = 4) (M k : ℕ) :
    (BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k).natDegree ≤ mk243_D s M k := by
  unfold BA
  rw [deg_ab (by omega)]
  refine natDegree_mul_le.trans ?_
  have h1 := mk243_natDegree_QA hs M k
  have h2 := deg_natDegree_VA (s := s) k
  unfold mk243_D
  rcases hs with rfl | rfl <;> norm_num at h1 h2 ⊢ <;> nlinarith

/-- `deg A_{M,k} ≤ D_s(M, k)`.
[formalises: v243 Theorem 261 (e, degrees)] -/
theorem mk243_natDegree_AA_le {s : ℕ} (hs : s = 3 ∨ s = 4) (M k : ℕ) :
    (AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k).natDegree ≤ mk243_D s M k := by
  have h3 : 3 ≤ s := by omega
  have h4 : s ≤ 4 := by omega
  unfold AA
  rw [deg_ab (by omega)]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have h1 := deg_natDegree_WA h4 k
    have h2 := mk243_natDegree_PA hs M k
    unfold mk243_D
    rcases hs with rfl | rfl
    · norm_num at h1 h2 ⊢
      have : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
      generalize k ^ 2 = K2 at *
      generalize M ^ 2 = M2 at *
      omega
    · norm_num at h1 h2 ⊢
      have : 2 * k ≤ 1 + k ^ 2 := by nlinarith [mk243_aux2 1 k]
      generalize k ^ 2 = K2 at *
      generalize M ^ 2 = M2 at *
      omega
  · refine natDegree_mul_le.trans ?_
    have h1 := mk243_natDegree_QA hs M k
    have h2 := deg_natDegree_UA h3 h4 k
    unfold mk243_D
    rcases hs with rfl | rfl <;> norm_num at h1 h2 ⊢ <;> nlinarith

end MockTheta.V243
