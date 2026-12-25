module

public import MockTheta.N75LPairQ
import Mathlib.Tactic

/-!
# BLR Lemma 3.1, the pair relative to `1`: the `β` side

Over a field `F` with `q ≠ 0` not a root of unity (`Lovejoy.Gen q`), for `1 ≤ ℓ ≤ k`, `r = k − ℓ`
and `n ≥ 1`:
`H_n(k, ℓ; 1; q) = C₁^{k−1}C_q D Y_k − C₁^{r−1} D Y_{r−1}`, with `C_a` the chain relative to `a`
(`chainβ a q`), `D Z_n = Z_n/q^{n²+n}` and `Y_t` the inner sequences of `N75LPairQ`
(`βR q⁻¹ (r − 1) = Y_{r−1}`).

Proof: the kernel peeling of `N75LPairQ` with the outer chains relative to `1` (factors
`q^{n_i²}`, `c_{i+1} = c_i + 2n_{i+1} + χ_{i+1} − 1`), i.e. the computation of Hikami–Lovejoy,
*Torus knots and quantum modular forms*, proof of Propositions 3.2, 5.3. Each step is the
q-binomial theorem; the one step that leaves the valid chains (all entries `0` at the first
Bressoud–Ismail–Stanton step) gives a `δ`, which carries the rest of the inner sequence through
the remaining chains: that is the subtracted term (the second pair of Hikami–Lovejoy).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N75

open MockTheta.Lovejoy MockTheta.N6

variable {F : Type*} [Field F]

/-- The kernel for chains relative to `1`: chains `n₁ ≤ ⋯ ≤ n_j ≤ n − i` with the factors of
`H_n(k, ℓ; 1; q)` and the last factor `q^{i(c+1)}[n − i − n_j + c; n − i − n_j]`. -/
def n75_n_K1 (q : F) (ℓ j n i : ℕ) : F :=
  if i ≤ n then n6_t278_cs (n6_t278_facH q 1) 1 ℓ (n - i)
    (fun m c ↦ q ^ (i * (c + 1)) * qChoose q (n - i - m + c) (n - i - m)) j 0 0 0 else 0

/-! ### The degenerate q-binomial theorem (`T = 0`) -/

lemma n75_n_core0 {q : F} (hq : Gen q) (i n : ℕ) (h : i ≤ n) :
    ∑ m ∈ Icc i n, q ^ (m ^ 2) * bInv (q; q)_(n - m) * n75_l_dual q 1 m i * q ^ m =
      if n = i then 1 else 0 := by
  have hp : ∀ k, (q; q)_k ≠ 0 := hq.poch_q
  have hq0 := hq.ne_zero
  have hs := QSeries.Identities.QBinomialDual.sum_div_poch hp 1 (n - i)
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show n + 1 - i = n - i + 1 by omega]
  have e : ∀ d ∈ range (n - i + 1), q ^ ((i + d) ^ 2) * bInv (q; q)_(n - (i + d)) *
      n75_l_dual q 1 (i + d) i * q ^ (i + d) =
      (-1) ^ d * q ^ d.choose 2 / ((q; q)_d * (q; q)_(n - i - d)) := by
    intro d hd
    rw [bInv_of_ne (hp _), n75_l_dual, show i + d - i = d by omega,
      show n - (i + d) = n - i - d by omega, show (d + 1).choose 2 = d.choose 2 + d by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring]
    have := hp d
    have := hp (n - i - d)
    field_simp
    ring
  rw [sum_congr rfl e, hs]
  rcases Nat.eq_zero_or_pos (n - i) with h0 | h0
  · rw [h0, ite_eq_left (by omega)]; simp
  · obtain ⟨M, hM⟩ : ∃ M, n - i = M + 1 := ⟨n - i - 1, by omega⟩
    rw [ite_eq_right (by omega), hM, qPochhammer_succ]
    simp

/-! ### One point of the chain -/

lemma n75_n_term {q : F} (hq : Gen q) (e n i p c χ p' : ℕ) (he : e ≤ 1) (hχ : χ = 1 - e)
    (hp' : p ≤ p') (h : i + p' ≤ n) :
    ∑ m ∈ Icc i (n - p'), q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        n75_l_dual q e m i * (q ^ (m * (c + 1)) * qChoose q (p' - p + c) (p' - p)) =
      (if 1 ≤ c + 2 * p' + χ then n6_t278_facH q 1 p p' c *
        (q ^ (i * (c + 2 * p' + χ - 1 + 1)) *
          qChoose q (n - i - p' + (c + 2 * p' + χ - 1)) (n - i - p')) else 0) +
      (if c + 2 * p' + χ = 0 ∧ n = i then 1 else 0) := by
  have hq0 := hq.ne_zero
  by_cases hT : 1 ≤ c + 2 * p' + χ
  · rw [ite_eq_left hT, ite_eq_right (by omega), add_zero]
    have hc := n75_l_core hq e c p' i n he (by omega) h
    have key : ∑ m ∈ Icc i (n - p'), q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        q ^ (m * (c + 1)) * n75_l_dual q e m i =
        q ^ (p' ^ 2 + p') * q ^ (i * (2 * p' + c + (1 - e))) *
          qChoose q (n - p' - i + (2 * p' + c + (1 - e)) - 1) (n - p' - i) / q ^ p' := by
      rw [← hc, eq_div_iff (pow_ne_zero _ hq0), sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      ring
    have e2 : ∑ m ∈ Icc i (n - p'), q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        n75_l_dual q e m i * (q ^ (m * (c + 1)) * qChoose q (p' - p + c) (p' - p)) =
        qChoose q (p' - p + c) (p' - p) * ∑ m ∈ Icc i (n - p'), q ^ ((p' + m) ^ 2) *
          bInv (q; q)_(n - (p' + m)) * q ^ (m * (c + 1)) * n75_l_dual q e m i := by
      rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
    rw [e2, key, n6_t278_facH, show c + 2 * p' + χ - 1 + 1 = 2 * p' + c + (1 - e) by omega,
      show n - i - p' + (c + 2 * p' + χ - 1) = n - p' - i + (2 * p' + c + (1 - e)) - 1 by omega,
      show n - i - p' = n - p' - i by omega, show (1 - 1) * p' = 0 by ring, add_zero]
    field_simp
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : c = 0 ∧ p' = 0 ∧ χ = 0 := by omega
    obtain rfl : p = 0 := by omega
    obtain rfl : e = 1 := by omega
    rw [ite_eq_right hT, zero_add]
    simp only [zero_add, Nat.sub_zero, mul_one, Nat.sub_self, mul_zero, true_and]
    rw [← n75_n_core0 hq i n (by omega)]
    refine sum_congr rfl fun m _ ↦ ?_
    simp [qChoose]

lemma n75_n_point {q : F} (hq : Gen q) (e n i p c χ : ℕ) (he : e ≤ 1) (hχ : χ = 1 - e)
    (hi : i ≤ n) :
    ∑ n' ∈ Icc i n, ∑ m ∈ Icc i n', q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        n75_l_dual q e m i * (if p ≤ n' - m then
          q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p) else 0) =
      ∑ p' ∈ Icc p (n - i), (if 1 ≤ c + 2 * p' + χ then n6_t278_facH q 1 p p' c *
        (q ^ (i * (c + 2 * p' + χ - 1 + 1)) *
          qChoose q (n - i - p' + (c + 2 * p' + χ - 1)) (n - i - p')) else 0) +
      (if c + 2 * p + χ = 0 ∧ n = i then 1 else 0) := by
  rw [sum_comm' (t' := Icc i n) (s' := fun m ↦ Icc m n) (fun n' m ↦ by
    simp only [mem_Icc]; omega)]
  have e1 : ∀ m ∈ Icc i n, ∑ n' ∈ Icc m n, q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        n75_l_dual q e m i * (if p ≤ n' - m then
          q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p) else 0) =
      ∑ p' ∈ Icc p (n - m), q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        n75_l_dual q e m i * (q ^ (m * (c + 1)) * qChoose q (p' - p + c) (p' - p)) := by
    intro m hm
    have hm' := mem_Icc.1 hm
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    have hf : (range (n + 1 - m)).filter (fun x ↦ p ≤ m + x - m) = Icc p (n - m) := by
      ext x; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hf]
    refine sum_congr rfl fun p' _ ↦ ?_
    rw [show m + p' - m = p' by omega, add_comm m p']
  rw [sum_congr rfl e1, sum_comm' (t' := Icc p (n - i)) (s' := fun p' ↦ Icc i (n - p'))
    (fun m p' ↦ by simp only [mem_Icc]; omega)]
  rw [sum_congr rfl fun p' hp' ↦ n75_n_term hq e n i p c χ p' he hχ (mem_Icc.1 hp').1
    (by have := (mem_Icc.1 hp').2; omega), sum_add_distrib]
  congr 1
  by_cases hz : c + 2 * p + χ = 0 ∧ n = i
  · rw [ite_eq_left hz, sum_eq_single p]
    · rw [ite_eq_left hz]
    · intro b hb hbp
      have := (mem_Icc.1 hb).1
      rw [ite_eq_right (by omega)]
    · intro hp; exact absurd (mem_Icc.2 ⟨le_rfl, by omega⟩) hp
  · rw [ite_eq_right hz]
    refine sum_eq_zero fun p' hp' ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hz ⟨?_, h2⟩
    have := (mem_Icc.1 hp').1
    omega

/-! ### Chains of zeros -/

lemma n75_n_zeros1 (q : F) (ℓ N : ℕ) (s j i : ℕ) (h : i + j < ℓ) :
    n6_t278_cs (n6_t278_facH q 1) 1 ℓ N (fun p c ↦ if p = 0 ∧ c = 0 then (1 : F) else 0)
      (j + s) i 0 0 =
    n6_t278_cs (n6_t278_facH q 1) 1 ℓ N (fun p c ↦ if p = 0 ∧ c = 0 then (1 : F) else 0)
      s (i + j) 0 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + s = (j + s) + 1 by ring, n6_t278_cs, sum_eq_single 0]
    · have hχ : n6_t278_chi ℓ (i + 1) = 1 := by simp [n6_t278_chi]; omega
      rw [hχ, ite_eq_left (by norm_num), show 0 + 2 * 0 + 1 - 1 = 0 by norm_num,
        ih (i + 1) (by omega), show i + 1 + j = i + (j + 1) by ring]
      simp [n6_t278_facH]
    · intro b _ hb
      split_ifs
      · rw [n6_t278_cs_vanish (n6_t278_facH q 1) 1 ℓ N 0 (fun m c hm ↦ by
          simp only [ite_eq_right_iff]; omega) _ _ _ _ (by omega), mul_zero]
      · rfl
    · intro h0; exact absurd (mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩) h0

lemma n75_n_zeros2 (q : F) (ℓ N : ℕ) (s i : ℕ) (h : ℓ ≤ i + 1) :
    n6_t278_cs (n6_t278_facH q 1) 1 ℓ N (fun p c ↦ if p = 0 ∧ c = 0 then (1 : F) else 0)
      (s + 1) i 0 0 = 0 := by
  rw [n6_t278_cs]
  have hχ : n6_t278_chi ℓ (i + 1) = 0 := by simp [n6_t278_chi]; omega
  refine sum_eq_zero fun b _ ↦ ?_
  rw [hχ]
  split_ifs with hb
  · rw [n6_t278_cs_vanish (n6_t278_facH q 1) 1 ℓ N 0 (fun m c hm ↦ by
      simp only [ite_eq_right_iff]; omega) _ _ _ _ (by omega), mul_zero]
  · rfl

lemma n75_n_bdry (q : F) (ℓ N j n i : ℕ) (hℓ : 1 ≤ ℓ) :
    n6_t278_cs (n6_t278_facH q 1) 1 ℓ N
      (fun p c ↦ if c + 2 * p + n6_t278_chi ℓ (j + 1) = 0 ∧ n = i then (1 : F) else 0) j 0 0 0 =
      if n = i ∧ j + 1 = ℓ then 1 else 0 := by
  by_cases hj : j + 1 < ℓ
  · have hχ : n6_t278_chi ℓ (j + 1) = 1 := by simp [n6_t278_chi, hj]
    have e : (fun p c ↦ if c + 2 * p + n6_t278_chi ℓ (j + 1) = 0 ∧ n = i then (1 : F) else 0) =
        fun p c ↦ (0 : F) * (fun _ _ ↦ (1 : F)) p c := by
      funext p c; rw [hχ]; simp
    rw [e, n6_t278_cs_mul, zero_mul, ite_eq_right (by omega)]
  · have hχ : n6_t278_chi ℓ (j + 1) = 0 := by simp [n6_t278_chi]; omega
    have e : (fun p c ↦ if c + 2 * p + n6_t278_chi ℓ (j + 1) = 0 ∧ n = i then (1 : F) else 0) =
        fun p c ↦ (if n = i then (1 : F) else 0) * (if p = 0 ∧ c = 0 then (1 : F) else 0) := by
      funext p c; rw [hχ]
      by_cases h1 : n = i <;> by_cases h2 : p = 0 ∧ c = 0 <;> simp [h1, h2]; omega
    rw [e, n6_t278_cs_mul]
    obtain ⟨s, rfl⟩ : ∃ s, j = (ℓ - 1) + s := ⟨j - (ℓ - 1), by omega⟩
    rw [n75_n_zeros1 q ℓ N s (ℓ - 1) 0 (by omega), zero_add]
    rcases s with _ | s
    · simp [show ℓ - 1 + 0 + 1 = ℓ by omega, n6_t278_cs]
    · rw [n75_n_zeros2 q ℓ N s (ℓ - 1) (by omega), mul_zero, ite_eq_right (by omega)]

/-! ### One outer chain relative to `1` -/

lemma n75_n_step {q : F} (hq : Gen q) (ℓ j e n i : ℕ) (hℓ : 1 ≤ ℓ) (he : e ≤ 1)
    (hχ : n6_t278_chi ℓ (j + 1) = 1 - e) (hi : i ≤ n) :
    ∑ n' ∈ Icc i n, q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        ∑ m ∈ Icc i n', n75_n_K1 q ℓ j n' m * n75_l_dual q e m i =
      n75_n_K1 q ℓ (j + 1) n i + (if n = i ∧ j + 1 = ℓ then 1 else 0) := by
  have e1 : ∀ n' ∈ Icc i n, q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
      ∑ m ∈ Icc i n', n75_n_K1 q ℓ j n' m * n75_l_dual q e m i =
      ∑ m ∈ Icc i n', n6_t278_cs (n6_t278_facH q 1) 1 ℓ (n - i) (fun p c ↦
        q ^ (n' ^ 2) * bInv (q; q)_(n - n') * n75_l_dual q e m i *
          (if p ≤ n' - m then q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p)
            else 0)) j 0 0 0 := by
    intro n' hn'
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' := mem_Icc.1 hm
    have hn'' := mem_Icc.1 hn'
    rw [n6_t278_cs_mul, n75_n_K1, ite_eq_left hm'.2,
      ← n6_t278_cs_bound (n6_t278_facH q 1) 1 ℓ (n - i) _ (n' - m) (by omega) j 0 0 0
        (Nat.zero_le _)]
    ring
  rw [sum_congr rfl e1]
  simp_rw [← n6_t278_cs_sum]
  have hpt : (fun p c ↦ ∑ n' ∈ Icc i n, ∑ m ∈ Icc i n', q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
      n75_l_dual q e m i * (if p ≤ n' - m then q ^ (m * (c + 1)) *
        qChoose q (n' - m - p + c) (n' - m - p) else 0)) =
      fun p c ↦ (∑ p' ∈ Icc p (n - i), (if 1 ≤ c + 2 * p' + n6_t278_chi ℓ (j + 1) then
        n6_t278_facH q 1 p p' c * (q ^ (i * (c + 2 * p' + n6_t278_chi ℓ (j + 1) - 1 + 1)) *
          qChoose q (n - i - p' + (c + 2 * p' + n6_t278_chi ℓ (j + 1) - 1)) (n - i - p'))
        else 0)) +
      (if c + 2 * p + n6_t278_chi ℓ (j + 1) = 0 ∧ n = i then 1 else 0) := by
    funext p c
    exact n75_n_point hq e n i p c _ he hχ hi
  rw [hpt, n6_t278_cs_add, n75_n_bdry q ℓ (n - i) j n i hℓ, n75_n_K1, ite_eq_left hi,
    n75_l_cs_snoc, zero_add]

/-! ### Peeling off the chains -/

lemma n75_n_main {q : F} (hq : Gen q) (r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : ℕ) (hj : j + 1 ≤ r + ℓ)
    (n : ℕ) :
    (chainβ 1 q)^[j] (chainβ q q (n75_l_D q (n75_l_Y q r (r + ℓ)))) n =
      ∑ i ∈ range (n + 1), n75_n_K1 q ℓ j n i * n75_l_D q (n75_l_Y q r (r + ℓ - (j + 1))) i +
      (if ℓ ≤ j then (chainβ 1 q)^[j - ℓ] (n75_l_D q (n75_l_Y q r (r - 1))) n else 0) := by
  induction j generalizing n with
  | zero =>
    have h0 := n75_l_main hq r ℓ hℓ 0 (by omega) n
    rw [Function.iterate_one] at h0
    rw [Function.iterate_zero_apply, h0, ite_eq_right (by omega), add_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [n75_l_K, n75_n_K1, n6_t278_cs]
  | succ j ih =>
    rw [Function.iterate_succ_apply', chainβ]
    simp_rw [ih (by omega), mul_add]
    rw [sum_add_distrib]
    have ht : r + ℓ - (j + 1) = (r + ℓ - (j + 1 + 1)) + 1 := by omega
    have hA : ∑ x ∈ range (n + 1), (1 : F) ^ x * q ^ (x ^ 2) * bInv (q; q)_(n - x) *
        ∑ i ∈ range (x + 1), n75_n_K1 q ℓ j x i * n75_l_D q (n75_l_Y q r (r + ℓ - (j + 1))) i =
        ∑ i ∈ range (n + 1), n75_n_K1 q ℓ (j + 1) n i *
          n75_l_D q (n75_l_Y q r (r + ℓ - (j + 1 + 1))) i +
        (if j + 1 = ℓ then n75_l_D q (n75_l_Y q r (r + ℓ - (j + 1 + 1))) n else 0) := by
      simp_rw [ht, n75_l_D_Y_succ hq r (r + ℓ - (j + 1 + 1))]
      rw [n75_l_rearr]
      have hs : ∀ i ∈ range (n + 1), (∑ n' ∈ Icc i n, (1 : F) ^ n' * q ^ (n' ^ 2) *
          bInv (q; q)_(n - n') * ∑ m ∈ Icc i n', n75_n_K1 q ℓ j n' m *
            n75_l_dual q (if r + ℓ - (j + 1 + 1) < r then 1 else 0) m i) =
          n75_n_K1 q ℓ (j + 1) n i + (if n = i ∧ j + 1 = ℓ then 1 else 0) := by
        intro i hi
        simp only [one_pow, one_mul]
        refine n75_n_step hq ℓ j _ n i hℓ (by split_ifs <;> omega) ?_
          (by simpa [Nat.lt_succ_iff] using hi)
        simp only [n6_t278_chi]
        split_ifs <;> omega
      rw [sum_congr rfl fun i hi ↦ by rw [hs i hi], ]
      simp_rw [add_mul, sum_add_distrib]
      congr 1
      by_cases hjl : j + 1 = ℓ
      · simp only [hjl, and_true, ite_mul, one_mul, zero_mul, ite_true]
        rw [sum_ite_eq]
        simp
      · simp [hjl]
    rw [hA]
    rw [add_assoc]
    congr 1
    rcases lt_trichotomy (j + 1) ℓ with h | h | h
    · simp [show ¬ j + 1 = ℓ by omega, show ¬ ℓ ≤ j by omega, show ¬ ℓ ≤ j + 1 by omega]
    · obtain rfl := h
      simp only [↓reduceIte, show ¬ j + 1 ≤ j by omega, le_refl, mul_zero, sum_const_zero,
        add_zero, Nat.sub_self, Function.iterate_zero_apply,
        show r + (j + 1) - (j + 1 + 1) = r - 1 by omega]
    · simp only [show ¬ j + 1 = ℓ by omega, show ℓ ≤ j by omega, show ℓ ≤ j + 1 by omega,
        ↓reduceIte, zero_add]
      rw [show j + 1 - ℓ = (j - ℓ) + 1 by omega, Function.iterate_succ_apply', chainβ]

/-- **The `β` of BLR Lemma 3.1 (3.2)**: for `n ≥ 1`, `H_n(k, ℓ; 1; q)` is the difference of the
`β` of Lovejoy's pair after one chain relative to `q` and `k − 1` chains relative to `1`, and the
`β` of the dual of the stage-`(r − 1)` pair after `r − 1` chains relative to `1`, `r = k − ℓ`. -/
theorem n75_n_beta {q : F} (hq : Gen q) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n : ℕ)
    (hn : 1 ≤ n) :
    n6_t278_H q k ℓ 1 n =
      (chainβ 1 q)^[k - 1] (βL q (k - ℓ) ℓ 1) n -
        (chainβ 1 q)^[k - ℓ - 1]
          (fun m : ℕ ↦ q ^ (-((m : ℤ) ^ 2 + m)) * βR q⁻¹ (k - ℓ - 1) m) n := by
  have e1 : (fun n : ℕ ↦ q ^ (-((n : ℤ) ^ 2 + n)) * (chainβ 1 q⁻¹)^[ℓ] (βR q⁻¹ (k - ℓ)) n) =
      n75_l_D q (n75_l_Y q (k - ℓ) (k - ℓ + ℓ)) := by
    funext m
    rw [n75_l_Y_add, n75_l_D, div_eq_inv_mul, zpow_neg, ← zpow_natCast]
    push_cast; rfl
  have e2 : (fun m : ℕ ↦ q ^ (-((m : ℤ) ^ 2 + m)) * βR q⁻¹ (k - ℓ - 1) m) =
      n75_l_D q (n75_l_Y q (k - ℓ) (k - ℓ - 1)) := by
    funext m
    rw [n75_l_Y_le q (k - ℓ) (k - ℓ - 1) (by omega), n75_l_D, div_eq_inv_mul, zpow_neg,
      ← zpow_natCast]
    push_cast; rfl
  have hmain := n75_n_main hq (k - ℓ) ℓ hℓ1 (k - 1) (by omega) n
  rw [show k - ℓ + ℓ - (k - 1 + 1) = 0 by omega] at hmain
  rw [βL, Function.iterate_one, e1, hmain, e2, sum_eq_single 0]
  · have hH : n75_n_K1 q ℓ (k - 1) n 0 * n75_l_D q (n75_l_Y q (k - ℓ) 0) 0 =
        n6_t278_H q k ℓ 1 n := by
      simp only [n75_l_D, n75_l_Y, ite_true, pow_zero, add_zero, n75_n_K1,
        ite_eq_left (Nat.zero_le n), Nat.sub_zero, zero_mul, one_mul, n6_t278_H]
      simp
    rw [hH]
    by_cases hk : ℓ ≤ k - 1
    · rw [ite_eq_left hk, show k - 1 - ℓ = k - ℓ - 1 by omega]
      ring
    · rw [ite_eq_right hk, add_zero, show k - ℓ - 1 = 0 by omega, Function.iterate_zero_apply]
      simp [n75_l_D, n75_l_Y, show n ≠ 0 by omega]
  · intro i _ hi
    simp [n75_l_D, n75_l_Y, hi]
  · simp

end MockTheta.N75
