module

public import MockTheta.IrrV243Defs
public import MockTheta.IrrV243Win
import Mathlib.Tactic

/-!
# v243 Lemma P328 (b1): the degrees of `B_{M,k}` and `A_{M,k}`, and the window divisors

Over any commutative ring `S`, with `Q = X^δ`, `deg a + 1 ≤ δ` (so `c = aQ` has
`deg c ≤ 2δ − 1`) and `deg z ≤ 1` (the paper's `a = ε_a X^{δ−1}`, `z = ε_z X`):

* `deg e_j (Q^k z)^j ≤ δ(2M² − jM − M) + δjk + 4δM ≤ δ(2M² + M(k − M)⁺) + 4δM`;
* `deg p_m (Q^k z)^m ≤ δ(2M² − m²/2 + mk) + 4δM ≤ δ(2M² + C(k,2) + k) + 4δM`;
* `deg V_k, deg U_k ≤ δ(k + C(k,2))`, `deg W_k ≤ δk`;
* hence `deg B_{M,k}, deg A_{M,k} ≤ D(M, k) = δ(2M² + M(k − M)⁺ + C(k,2) + 4M + 2k)`, which is
  the paper's `D(κ)M² + O(M)`: `δ(2 + κ²/2)` for `κ ≤ 1`, `δ(1 + κ + κ²/2)` for `κ ≥ 1`.
  At `k = M`, `D(M, M)/M² → 5δ/2`.

The window divisors: every `e_j` contains `(c; Q)_{2M−j}` and every summand of `p_m` contains
`(cQ^{m−j}; Q)_{2M−m}`, blocks of at least `M` factors, so a polynomial dividing all such blocks
divides `B_{M,k}` and `A_{M,k}` for every `k` and `z`. This gives `g_M^{(f)} ∣ B, A` for `f`
(`Q = q`, `c = −q`) and `g_M^{(ω)} = gZp M ∣ B, A` for `ω` (`Q = q²`, `c = q³`).
-/

@[expose] public section

open Finset Polynomial Filter Topology

namespace MockTheta.V243

open MockTheta.V239

/-- The degree bound `D(M, k) = δ(2M² + M(k − M)⁺ + C(k,2) + 4M + 2k)` of Lemma P328 (b1). -/
def DegF (δ M k : ℕ) : ℕ := δ * (2 * M * M + M * (k - M) + k.choose 2 + 4 * M + 2 * k)

lemma fd243_two_choose : ∀ n : ℕ, 2 * n.choose 2 + n = n * n
  | 0 => by simp
  | n + 1 => by
    have := fd243_two_choose n
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

lemma fd243_choose_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring

section deg

variable {S : Type*} [CommRing S]

lemma fd243_deg_pow (δ i : ℕ) : (((X : S[X]) ^ δ) ^ i).natDegree ≤ δ * i := by
  refine natDegree_pow_le.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (natDegree_X_pow_le δ)

lemma fd243_deg_neg_one_pow (j : ℕ) : ((-1 : S[X]) ^ j).natDegree = 0 := by
  rcases neg_one_pow_eq_or S[X] j with h | h <;> rw [h] <;> simp

lemma fd243_deg_qbin (δ : ℕ) : ∀ n k : ℕ,
    (qbin ((X : S[X]) ^ δ) n k).natDegree ≤ δ * (k * (n - k))
  | n, 0 => by simp
  | 0, k + 1 => by simp [qbin]
  | n + 1, k + 1 => by
    rw [qbin_succ_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (fd243_deg_qbin δ n k).trans ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    · rcases Nat.lt_or_ge n (k + 1) with h | h
      · rw [qbin_eq_zero_of_lt _ h, mul_zero, natDegree_zero]; exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        obtain ⟨t, rfl⟩ : ∃ t, n = k + 1 + t := ⟨n - (k + 1), by omega⟩
        have h1 := fd243_deg_qbin δ (k + 1 + t) (k + 1)
        have h2 := fd243_deg_pow (S := S) δ (k + 1)
        rw [show k + 1 + t - (k + 1) = t by omega] at h1
        rw [show k + 1 + t + 1 - (k + 1) = t + 1 by omega]
        nlinarith

/-- `deg (c Q^s; Q)_n ≤ n (deg c + δ s) + δ C(n,2)`. -/
lemma fd243_deg_apoch {δ dc : ℕ} {c : S[X]} (hc : c.natDegree ≤ dc) (s : ℕ) : ∀ n,
    (apoch c ((X : S[X]) ^ δ) s n).natDegree ≤ n * (dc + δ * s) + δ * n.choose 2
  | 0 => by simp [apoch]
  | n + 1 => by
    have ih := fd243_deg_apoch (δ := δ) hc s n
    have e : apoch c ((X : S[X]) ^ δ) s (n + 1) =
        apoch c ((X : S[X]) ^ δ) s n * (1 - c * ((X : S[X]) ^ δ) ^ (s + n)) := by
      simp [apoch, prod_range_succ]
    have hf : (1 - c * ((X : S[X]) ^ δ) ^ (s + n)).natDegree ≤ dc + δ * (s + n) := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (add_le_add hc (fd243_deg_pow δ (s + n)))
    rw [e, fd243_choose_succ]
    refine natDegree_mul_le.trans ((add_le_add ih hf).trans ?_)
    nlinarith

/-- `deg e_j ≤ δ C(j,2) + δ j t + (j + 2t) deg c + δ C(j + 2t, 2)` for `M = j + t`. -/
lemma fd243_deg_eF {δ dc : ℕ} {c : S[X]} (hc : c.natDegree ≤ dc) (j t : ℕ) :
    (eF ((X : S[X]) ^ δ) c (j + t) j).natDegree ≤
      δ * j.choose 2 + δ * (j * t) + ((j + 2 * t) * dc + δ * (j + 2 * t).choose 2) := by
  unfold eF
  have h2 := fd243_deg_pow (S := S) δ (j.choose 2)
  have h3 := fd243_deg_qbin (S := S) δ (j + t) j
  have h4 := fd243_deg_apoch (δ := δ) hc 0 (2 * (j + t) - j)
  rw [show j + t - j = t by omega] at h3
  rw [show 2 * (j + t) - j = j + 2 * t by omega] at h4 ⊢
  simp only [mul_zero, add_zero] at h4
  refine natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add
    (natDegree_mul_le.trans (add_le_add (fd243_deg_neg_one_pow j).le h2)) h3)) h4).trans ?_)
  omega

lemma fd243_ineqQ {δ dc dw j t k : ℕ} (hdc : dc + 1 ≤ 2 * δ) (hdw : dw ≤ δ * k + 1) :
    δ * j.choose 2 + δ * (j * t) + ((j + 2 * t) * dc + δ * (j + 2 * t).choose 2) + j * dw ≤
      δ * (2 * (j + t) * (j + t) + (j + t) * (k - (j + t))) + 4 * δ * (j + t) := by
  have hj := fd243_two_choose j
  have hj2 := fd243_two_choose (j + 2 * t)
  have E : j.choose 2 + j * t + (j + 2 * t).choose 2 + j * (j + t) + (j + t) =
      2 * (j + t) * (j + t) := by nlinarith
  have hk : j * k ≤ j * (j + t) + (j + t) * (k - (j + t)) := by
    rcases le_total k (j + t) with h | h
    · have := Nat.mul_le_mul_left j h
      nlinarith [Nat.zero_le ((j + t) * (k - (j + t)))]
    · obtain ⟨r, rfl⟩ : ∃ r, k = j + t + r := ⟨k - (j + t), by omega⟩
      rw [show j + t + r - (j + t) = r by omega]
      nlinarith [Nat.zero_le (t * r)]
  have h3 := Nat.mul_le_mul_left (j + 2 * t) hdc
  have h1 := Nat.mul_le_mul_left j hdw
  have Eδ := congrArg (δ * ·) E
  have hkδ := Nat.mul_le_mul_left δ hk
  nlinarith

lemma fd243_deg_QF {δ dc dw M k : ℕ} {c w : S[X]} (hc : c.natDegree ≤ dc)
    (hdc : dc + 1 ≤ 2 * δ) (hw : w.natDegree ≤ dw) (hdw : dw ≤ δ * k + 1) :
    (QF ((X : S[X]) ^ δ) c M w).natDegree ≤ δ * (2 * M * M + M * (k - M)) + 4 * δ * M := by
  unfold QF
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  obtain ⟨t, rfl⟩ : ∃ t, M = j + t := ⟨M - j, by omega⟩
  have hp : (w ^ j).natDegree ≤ j * dw := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw)
  exact natDegree_mul_le.trans ((add_le_add (fd243_deg_eF hc j t) hp).trans
    (fd243_ineqQ hdc hdw))

lemma fd243_sq (m k : ℕ) : 2 * (m * k) ≤ m * m + k * k := by
  have : (2 * (m * k) : ℤ) ≤ m * m + k * k := by nlinarith [sq_nonneg ((m : ℤ) - k)]
  exact_mod_cast this

lemma fd243_ineqP {δ dc dw j d e k : ℕ} (hdc : dc + 1 ≤ 2 * δ) (hdw : dw ≤ δ * k + 1) :
    δ * j.choose 2 + δ * (j * (d + e)) +
      ((j + d + 2 * e) * (dc + δ * d) + δ * (j + d + 2 * e).choose 2) + (j + d) * dw ≤
      δ * (2 * (j + d + e) * (j + d + e) + k.choose 2 + k) + 4 * δ * (j + d + e) := by
  have hj := fd243_two_choose j
  have hn := fd243_two_choose (j + d + 2 * e)
  have hk := fd243_two_choose k
  have hs := fd243_sq (j + d) k
  have P1 : 2 * (j.choose 2 + j * (d + e) + (j + d + 2 * e) * d + (j + d + 2 * e).choose 2 +
      (j + d) * k) ≤ 2 * (2 * (j + d + e) * (j + d + e) + k.choose 2 + k) := by
    nlinarith [Nat.zero_le (j * e), Nat.zero_le (j * j), Nat.zero_le (d * e)]
  have P2 : j.choose 2 + j * (d + e) + (j + d + 2 * e) * d + (j + d + 2 * e).choose 2 +
      (j + d) * k ≤ 2 * (j + d + e) * (j + d + e) + k.choose 2 + k := by omega
  have P3 := Nat.mul_le_mul_left δ P2
  have h3 := Nat.mul_le_mul_left (j + d + 2 * e) hdc
  have h1 := Nat.mul_le_mul_left (j + d) hdw
  nlinarith

lemma fd243_deg_PF {δ dc dw M k : ℕ} {c w : S[X]} (hc : c.natDegree ≤ dc)
    (hdc : dc + 1 ≤ 2 * δ) (hw : w.natDegree ≤ dw) (hdw : dw ≤ δ * k + 1) :
    (PF ((X : S[X]) ^ δ) c M w).natDegree ≤ δ * (2 * M * M + k.choose 2 + k) + 4 * δ * M := by
  unfold PF
  simp_rw [pF, sum_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, M = j + d + e := ⟨M - (j + d), by omega⟩
  have h2 := fd243_deg_pow (S := S) δ (j.choose 2)
  have h3 := fd243_deg_qbin (S := S) δ (j + d + e) j
  have h4 := fd243_deg_apoch (δ := δ) hc (j + d - j) (2 * (j + d + e) - (j + d))
  have hp : (w ^ (j + d)).natDegree ≤ (j + d) * dw :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw)
  rw [show j + d + e - j = d + e by omega] at h3
  rw [show j + d - j = d by omega, show 2 * (j + d + e) - (j + d) = j + d + 2 * e by omega] at h4
  rw [show j + d - j = d by omega, show 2 * (j + d + e) - (j + d) = j + d + 2 * e by omega]
  refine natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add
    (fd243_deg_neg_one_pow j).le h2)) h3)) h4)) hp).trans ?_)
  have := fd243_ineqP (j := j) (d := d) (e := e) hdc hdw
  omega

lemma fd243_deg_VF {δ : ℕ} (hδ : 1 ≤ δ) {z : S[X]} (hz : z.natDegree ≤ 1) (k : ℕ) :
    (VF ((X : S[X]) ^ δ) z k).natDegree ≤ δ * (k + k.choose 2) := by
  have h := fd243_deg_apoch (δ := δ) hz 0 k
  simp only [mul_zero, add_zero, mul_one] at h
  unfold VF
  nlinarith

lemma fd243_deg_WF {δ : ℕ} {a : S[X]} (ha : a.natDegree + 1 ≤ δ) (k : ℕ) :
    (WF a k).natDegree ≤ δ * k := by
  unfold WF
  refine natDegree_pow_le.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

lemma fd243_deg_UF {δ : ℕ} {a z : S[X]} (ha : a.natDegree + 1 ≤ δ) (hz : z.natDegree ≤ 1) :
    ∀ k, (UF ((X : S[X]) ^ δ) a z k).natDegree ≤ δ * (k + k.choose 2)
  | 0 => by simp [UF]
  | k + 1 => by
    have ih := fd243_deg_UF ha hz k
    rw [UF, fd243_choose_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (-(1 - a)).natDegree ≤ a.natDegree := by
        rw [natDegree_neg]
        exact (natDegree_sub_le _ _).trans (max_le (by simp) le_rfl)
      have h2 : (WF a k).natDegree ≤ k * a.natDegree := by
        unfold WF; exact natDegree_pow_le
      nlinarith
    · refine natDegree_mul_le.trans ?_
      have hf : (1 - ((X : S[X]) ^ δ) ^ k * z).natDegree ≤ δ * k + 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact natDegree_mul_le.trans (add_le_add (fd243_deg_pow δ k) hz)
      nlinarith

lemma fd243_deg_c {δ : ℕ} {a : S[X]} : (a * (X : S[X]) ^ δ).natDegree ≤ a.natDegree + δ :=
  natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le δ))

lemma fd243_deg_w {δ k : ℕ} {z : S[X]} (hz : z.natDegree ≤ 1) :
    (((X : S[X]) ^ δ) ^ k * z).natDegree ≤ δ * k + 1 :=
  natDegree_mul_le.trans (add_le_add (fd243_deg_pow δ k) hz)

/-- `deg B_{M,k} ≤ D(M, k)` (v243 Lemma P328 (b1)), for `Q = X^δ`, `deg a + 1 ≤ δ`,
`deg z ≤ 1`. -/
theorem natDegree_BF_le {δ M k : ℕ} {a z : S[X]} (ha : a.natDegree + 1 ≤ δ)
    (hz : z.natDegree ≤ 1) : (BF ((X : S[X]) ^ δ) a z M k).natDegree ≤ DegF δ M k := by
  unfold BF DegF
  have hq := fd243_deg_QF (δ := δ) (dc := a.natDegree + δ) (M := M) (k := k)
    (fd243_deg_c (δ := δ)) (by omega) (fd243_deg_w (δ := δ) (k := k) hz) le_rfl
  have hv := fd243_deg_VF (δ := δ) (by omega) hz k
  exact natDegree_mul_le.trans ((add_le_add hq hv).trans (by nlinarith))

/-- `deg A_{M,k} ≤ D(M, k) = δ(2M² + M(k − M)⁺ + C(k,2) + 4M + 2k)` (v243 Lemma P328 (b1)),
for `Q = X^δ`, `deg a + 1 ≤ δ`, `deg z ≤ 1`.
[formalises: v243 Lemma P328 (b1, degrees)] -/
theorem natDegree_AF_le {δ M k : ℕ} {a z : S[X]} (ha : a.natDegree + 1 ≤ δ)
    (hz : z.natDegree ≤ 1) : (AF ((X : S[X]) ^ δ) a z M k).natDegree ≤ DegF δ M k := by
  unfold AF DegF
  have hq := fd243_deg_QF (δ := δ) (dc := a.natDegree + δ) (M := M) (k := k)
    (fd243_deg_c (δ := δ)) (by omega) (fd243_deg_w (δ := δ) (k := k) hz) le_rfl
  have hp := fd243_deg_PF (δ := δ) (dc := a.natDegree + δ) (M := M) (k := k)
    (fd243_deg_c (δ := δ)) (by omega) (fd243_deg_w (δ := δ) (k := k) hz) le_rfl
  have hw := fd243_deg_WF ha k
  have hu := fd243_deg_UF ha hz k
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans ((add_le_add hw hp).trans (by nlinarith))
  · exact natDegree_mul_le.trans ((add_le_add hq hu).trans (by nlinarith))

/-- The paper's form: `a = ε_a X^{δ−1}`, `z = ε_z X`. -/
theorem natDegree_BF_AF_le (εa εz : S) {δ : ℕ} (hδ : 1 ≤ δ) (M k : ℕ) :
    (BF ((X : S[X]) ^ δ) (C εa * X ^ (δ - 1)) (C εz * X) M k).natDegree ≤ DegF δ M k ∧
    (AF ((X : S[X]) ^ δ) (C εa * X ^ (δ - 1)) (C εz * X) M k).natDegree ≤ DegF δ M k := by
  have ha : (C εa * (X : S[X]) ^ (δ - 1)).natDegree + 1 ≤ δ := by
    have := natDegree_C_mul_X_pow_le εa (δ - 1); omega
  have hz : (C εz * (X : S[X])).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_X_pow_le (R := S) εz 1
  exact ⟨natDegree_BF_le ha hz, natDegree_AF_le ha hz⟩

end deg

/-- `D(M, M)/M² → 5δ/2`. -/
theorem tendsto_DegF (δ : ℕ) :
    Tendsto (fun M : ℕ ↦ (DegF δ M M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (5 * δ / 2)) := by
  have h := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
    (11 * δ / 2 : ℝ)).const_add (5 * δ / 2 : ℝ)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [DegF, Nat.sub_self, mul_zero, add_zero, Function.comp_apply]
  push_cast [Nat.cast_choose_two]
  field_simp
  ring

section dvd

variable {S : Type*} [CommRing S]

lemma fd243_dvd_QF {Q c g : S[X]} {M : ℕ} (hg : ∀ s L, M ≤ L → g ∣ apoch c Q s L) (w : S[X]) :
    g ∣ QF Q c M w := by
  unfold QF
  refine dvd_sum fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  unfold eF
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hg 0 _ (by omega)) _) _

lemma fd243_dvd_PF {Q c g : S[X]} {M : ℕ} (hg : ∀ s L, M ≤ L → g ∣ apoch c Q s L) (w : S[X]) :
    g ∣ PF Q c M w := by
  unfold PF
  refine dvd_sum fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine dvd_mul_of_dvd_left (dvd_sum fun j _ ↦ ?_) _
  exact dvd_mul_of_dvd_right (hg _ _ (by omega)) _

/-- A polynomial dividing every block `(cQ^s; Q)_L` with `L ≥ M` (`c = aQ`) divides `B_{M,k}`
and `A_{M,k}` for every `k` and `z`. -/
lemma fd243_dvd_BF_AF {Q a z g : S[X]} {M : ℕ}
    (hg : ∀ s L, M ≤ L → g ∣ apoch (a * Q) Q s L) (k : ℕ) :
    g ∣ BF Q a z M k ∧ g ∣ AF Q a z M k := by
  have hQ := fd243_dvd_QF hg (Q ^ k * z)
  have hP := fd243_dvd_PF hg (Q ^ k * z)
  exact ⟨dvd_mul_of_dvd_left hQ _,
    dvd_sub (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_left hQ _)⟩

end dvd

/-- The window divisor for `f` (`Q = q`, `a = −1`, `c = −q`): `g_M^{(f)}` divides `B_{M,k}` and
`A_{M,k}` for every `k` and `z`.
[formalises: v243 Theorem 262 (f and ω, window divisors)] -/
theorem gF_dvd_BF_AF (z : ℤ[X]) (M k : ℕ) :
    gF M ∣ BF X (-1) z M k ∧ gF M ∣ AF X (-1) z M k :=
  fd243_dvd_BF_AF (fun s L hL ↦ by rw [neg_one_mul]; exact gF_dvd_apoch hL s) k

/-- The window divisor for `ω` (`Q = q²`, `a = q`, `c = q³`): `g_M^{(ω)} = gZp M` divides
`B_{M,k}` and `A_{M,k}` for every `k` and `z`.
[formalises: v243 Theorem 262 (f and ω, window divisors)] -/
theorem gZp_dvd_BF_AF (z : ℤ[X]) (M k : ℕ) :
    gZp M ∣ BF (X ^ 2) X z M k ∧ gZp M ∣ AF (X ^ 2) X z M k :=
  fd243_dvd_BF_AF (fun s L hL ↦ by
    rw [show (X : ℤ[X]) * X ^ 2 = X ^ 3 by ring]; exact gZp_dvd_apoch_w hL s) k

/-- The degrees for `f` (`δ = 1`, `a = −1`, `z = −q`). -/
theorem natDegree_BF_AF_f (M k : ℕ) :
    (BF (X : ℤ[X]) (-1) (-X) M k).natDegree ≤ DegF 1 M k ∧
    (AF (X : ℤ[X]) (-1) (-X) M k).natDegree ≤ DegF 1 M k := by
  have ha : (-1 : ℤ[X]).natDegree + 1 ≤ 1 := by simp
  have hz : (-X : ℤ[X]).natDegree ≤ 1 := by rw [natDegree_neg]; exact natDegree_X_le
  have h1 := natDegree_BF_le (M := M) (k := k) ha hz
  have h2 := natDegree_AF_le (M := M) (k := k) ha hz
  rw [pow_one] at h1 h2
  exact ⟨h1, h2⟩

/-- The degrees for `ω` (`δ = 2`, `a = q`, `z = q`). -/
theorem natDegree_BF_AF_w (M k : ℕ) :
    (BF ((X : ℤ[X]) ^ 2) X X M k).natDegree ≤ DegF 2 M k ∧
    (AF ((X : ℤ[X]) ^ 2) X X M k).natDegree ≤ DegF 2 M k := by
  have ha : (X : ℤ[X]).natDegree + 1 ≤ 2 := by have := natDegree_X_le (R := ℤ); omega
  exact ⟨natDegree_BF_le ha natDegree_X_le, natDegree_AF_le ha natDegree_X_le⟩

end MockTheta.V243
