module

public import MockTheta.Schur
import Mathlib.Tactic

/-!
# Lemma P84 (v105) and Lemma P82 (v104): other forms of Schur's sums

With `e_κ`, `D_κ` from `y_{κ+2} = y_{κ+1} + q^κ y_κ` (`e₀ = 1, e₁ = 0`, `D₀ = 0, D₁ = 1`) and
`a_κ = q^κ e_κ`, `b_κ = q^{κ−1}D_κ`:

* Lemma P84 (v105): `e_{2i}`, `D_{2i}`, `e_{2i+1}`, `D_{2i+1}` as sums over `n ∈ ℤ` of Gaussian
  binomials with upper index `2i`, `2i+1` (instead of `2i−1`, `2i` in Schur's identities);
* Lemma P82 (v104): `a_{2i}`, `b_{2i}`, `a_{2i+1}`, `b_{2i+1}` as sums of differences
  `[L; m] − [L; m−1]`.

Both are proved from Schur's identities (Lemma P88 of v107, `MockTheta.V107.lemmaP88`) by
splitting the sum over `n` by parity and Pascal's rules, as in v104, v105: termwise for (E1′),
(E2′), (E1), (E2); with a telescoping shift for (O1′), (O2′); with the reflection `[L; c] =
[L; L−c]` and the reindexing `n ↦ −n`, `n ↦ −n − 1` for (O1), (O2).
-/

open Function

@[expose] public section

namespace MockTheta.V107

variable {K : Type*} [Field K] (q : K)

/-! ## Helpers -/

lemma finsum_split2 (f : ℤ → K) (hf : (support f).Finite) :
    ∑ᶠ l, f l = ∑ᶠ n, (f (2 * n) + f (2 * n + 1)) := by
  have hE : Injective fun n : ℤ ↦ 2 * n := fun a b h ↦ by simp only at h; omega
  have hO : Injective fun n : ℤ ↦ 2 * n + 1 := fun a b h ↦ by simp only at h; omega
  have hU : Set.range (fun n : ℤ ↦ 2 * n) ∪ Set.range (fun n : ℤ ↦ 2 * n + 1) = Set.univ := by
    ext l
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' l
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr ⟨m, rfl⟩
  have hD : Disjoint (Set.range fun n : ℤ ↦ 2 * n) (Set.range fun n : ℤ ↦ 2 * n + 1) :=
    Set.disjoint_left.mpr fun l ⟨a, ha⟩ ⟨b, hb⟩ ↦ by simp only at ha hb; omega
  rw [← finsum_mem_univ, ← hU, finsum_mem_union' hD (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range hE, finsum_mem_range hO,
    finsum_add_distrib (hf.preimage hE.injOn) (hf.preimage hO.injOn)]

lemma pair_support (s L : ℕ) (hs : s ≤ 1) :
    (support fun m : ℤ ↦ T q s L (2 * m) + T q s L (2 * m + 1)).Finite := by
  have hT := T_support q s L hs
  have hE : Injective fun n : ℤ ↦ 2 * n := fun a b h ↦ by simp only at h; omega
  have hO : Injective fun n : ℤ ↦ 2 * n + 1 := fun a b h ↦ by simp only at h; omega
  exact ((hT.preimage hE.injOn).union (hT.preimage hO.injOn)).subset (support_add _ _)

lemma XS_pair (s L : ℕ) (hs : s ≤ 1) :
    XS q s L = ∑ᶠ m : ℤ, (T q s L (2 * m) + T q s L (2 * m + 1)) := by
  rw [XS, finsum_split2 _ (T_support q s L hs)]

lemma supp_gb2 (L : ℕ) (c : ℤ → K) (i₁ i₂ : ℤ → ℤ) (B : ℤ)
    (h₁ : ∀ n, 0 ≤ i₁ n → i₁ n ≤ L → -B ≤ n ∧ n ≤ B)
    (h₂ : ∀ n, 0 ≤ i₂ n → i₂ n ≤ L → -B ≤ n ∧ n ≤ B) :
    (support fun n ↦ c n * (gb q L (i₁ n) - gb q L (i₂ n))).Finite := by
  refine ((supp_gb q L c i₁ B h₁).union (supp_gb q L c i₂ B h₂)).subset fun n hn ↦ ?_
  simp only [mem_support, mul_sub] at hn
  exact support_sub _ _ hn

lemma supp_shift (v : ℤ → K) (hv : (support v).Finite) (k : ℤ) :
    (support fun m ↦ v (m + k)).Finite :=
  (hv.image (· - k)).subset fun n hn ↦ ⟨n + k, hn, by ring⟩

/-- `Σ_n (a(n) − b(n)) = Σ_n (a(−n) − b(−n−1))`. -/
lemma fs_reflect (a b : ℤ → K) (ha : (support a).Finite) (hb : (support b).Finite) :
    ∑ᶠ n, (a n - b n) = ∑ᶠ n, (a (-n) - b (-n - 1)) := by
  have ha' : (support fun n ↦ a (-n)).Finite :=
    (ha.image Neg.neg).subset fun n hn ↦ ⟨-n, hn, by ring⟩
  have hb' : (support fun n ↦ b (-n - 1)).Finite :=
    (hb.image fun n ↦ -n - 1).subset fun n hn ↦ ⟨-n - 1, hn, by ring⟩
  rw [finsum_sub_distrib ha hb, finsum_sub_distrib ha' hb']
  congr 1
  · exact (finsum_comp_equiv (Equiv.neg ℤ) (f := a)).symm
  · exact (finsum_comp_equiv ((Equiv.neg ℤ).trans (Equiv.subRight 1)) (f := b)).symm

/-- A telescoping sum `Σ_m (v(m−1) − v(m))` vanishes. -/
lemma fs_tele (v : ℤ → K) (hv : (support v).Finite) : ∑ᶠ m, (v (m + -1) - v m) = 0 := by
  rw [← fs_shift v v hv hv (-1)]
  simp

lemma cS0_even (m : ℤ) : cS 0 (2 * m) = 10 * m ^ 2 + m := by
  have := cS_two 0 (2 * m); push_cast at this; linarith

lemma cS0_odd (m : ℤ) : cS 0 (2 * m + 1) = 10 * m ^ 2 + 11 * m + 3 := by
  have := cS_two 0 (2 * m + 1); push_cast at this; linarith

lemma cS1_even (m : ℤ) : cS 1 (2 * m) = 10 * m ^ 2 - 3 * m := by
  have := cS_two 1 (2 * m); push_cast at this; linarith

lemma cS1_odd (m : ℤ) : cS 1 (2 * m + 1) = 10 * m ^ 2 + 7 * m + 1 := by
  have := cS_two 1 (2 * m + 1); push_cast at this; linarith

lemma e_eq (hq : q ≠ 0) (κ : ℕ) : ySeq q 1 0 (κ + 1) = XS q 1 κ := (lemmaP88 q hq κ).2

lemma D_eq (hq : q ≠ 0) (κ : ℕ) : ySeq q 0 1 (κ + 1) = XS q 0 κ := (lemmaP88 q hq κ).1

/-! ## Lemma P84 (v105) -/

/-- (E1′) for `2i + 2`. -/
lemma p84_E1_succ (hq : q ≠ 0) (i : ℕ) :
    ySeq q 1 0 (2 * i + 2) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 - 3 * n) *
      gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * n) - q ^ (10 * n ^ 2 + 7 * n + 1) *
        gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * n - 1)) := by
  rw [e_eq q hq (2 * i + 1), XS_pair q 1 _ le_rfl]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq q 1 _ (2 * m) ((i : ℤ) + 1 - 5 * m) (by unfold idx; push_cast; omega),
    T_eq q 1 _ (2 * m + 1) ((i : ℤ) + 1 - 5 * m - 1 - 1) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd]
  have h1 : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * m) = gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m) +
      q ^ (((2 * i + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1 - 5 * m)) *
        gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1) := gb_P1 q (2 * i + 1) _
  have h2 : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * m - 1) =
      gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1 - 1) +
        q ^ ((i : ℤ) + 1 - 5 * m - 1) * gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1) :=
    gb_P2 q (2 * i + 1) _
  have F : q ^ (10 * m ^ 2 - 3 * m) * q ^ (((2 * i + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1 - 5 * m)) =
      q ^ (10 * m ^ 2 + 7 * m + 1) * q ^ ((i : ℤ) + 1 - 5 * m - 1) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination (-q ^ (10 * m ^ 2 - 3 * m)) * h1 + q ^ (10 * m ^ 2 + 7 * m + 1) * h2 -
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1) * F

/-- (E2′) for `2i + 2`. -/
lemma p84_E2_succ (hq : q ≠ 0) (i : ℕ) :
    ySeq q 0 1 (2 * i + 2) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 + n) *
      gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * n - 1) - q ^ (10 * n ^ 2 + 11 * n + 3) *
        gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * n - 2)) := by
  rw [D_eq q hq (2 * i + 1), XS_pair q 0 _ (by norm_num)]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq q 0 _ (2 * m) ((i : ℤ) + 1 - 5 * m - 1) (by unfold idx; push_cast; omega),
    T_eq q 0 _ (2 * m + 1) ((i : ℤ) + 1 - 5 * m - 2 - 1) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd]
  have h1 : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * m - 1) =
      gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1) +
      q ^ (((2 * i + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1 - 5 * m - 1)) *
        gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 2) := by
    have := gb_P1 q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 1)
    rwa [show (i : ℤ) + 1 - 5 * m - 1 - 1 = (i : ℤ) + 1 - 5 * m - 2 by ring] at this
  have h2 : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * m - 2) =
      gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 2 - 1) +
        q ^ ((i : ℤ) + 1 - 5 * m - 2) * gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 2) :=
    gb_P2 q (2 * i + 1) _
  have F : q ^ (10 * m ^ 2 + m) *
      q ^ (((2 * i + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1 - 5 * m - 1)) =
      q ^ (10 * m ^ 2 + 11 * m + 3) * q ^ ((i : ℤ) + 1 - 5 * m - 2) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination (-q ^ (10 * m ^ 2 + m)) * h1 + q ^ (10 * m ^ 2 + 11 * m + 3) * h2 -
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * m - 2) * F

/-- (O1′). -/
lemma p84_O1 (hq : q ≠ 0) (i : ℕ) :
    ySeq q 1 0 (2 * i + 1) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 - 3 * n) *
      gb q (2 * i + 1) ((i : ℤ) - 5 * n + 2) - q ^ (10 * n ^ 2 + 7 * n + 1) *
        gb q (2 * i + 1) ((i : ℤ) - 5 * n - 2)) := by
  set v : ℤ → K := fun m ↦ q ^ (10 * m ^ 2 + 12 * m + 4 + i) * gb q (2 * i) ((i : ℤ) - 5 * m - 3)
    with hv
  have hvs : (support v).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have hvt : (support fun m ↦ v (m + -1) - v m).Finite :=
    ((supp_shift v hvs (-1)).union hvs).subset (support_sub _ _)
  rw [e_eq q hq (2 * i), ← add_zero (XS q 1 (2 * i)), ← fs_tele v hvs, XS_pair q 1 _ le_rfl,
    ← finsum_add_distrib (pair_support q 1 _ le_rfl) hvt]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq q 1 _ (2 * m) ((i : ℤ) - 5 * m + 2 - 1) (by unfold idx; push_cast; omega),
    T_eq q 1 _ (2 * m + 1) ((i : ℤ) - 5 * m - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd]
  simp only [hv]
  rw [show (i : ℤ) - 5 * (m + -1) - 3 = (i : ℤ) - 5 * m + 2 by ring,
    show (i : ℤ) - 5 * m - 3 = (i : ℤ) - 5 * m - 2 - 1 by ring]
  have h2 : gb q (2 * i + 1) ((i : ℤ) - 5 * m + 2) =
      gb q (2 * i) ((i : ℤ) - 5 * m + 2 - 1) +
        q ^ ((i : ℤ) - 5 * m + 2) * gb q (2 * i) ((i : ℤ) - 5 * m + 2) := gb_P2 q (2 * i) _
  have h1 : gb q (2 * i + 1) ((i : ℤ) - 5 * m - 2) = gb q (2 * i) ((i : ℤ) - 5 * m - 2) +
      q ^ (((2 * i : ℕ) : ℤ) + 1 - ((i : ℤ) - 5 * m - 2)) *
        gb q (2 * i) ((i : ℤ) - 5 * m - 2 - 1) := gb_P1 q (2 * i) _
  have F1 : q ^ (10 * m ^ 2 - 3 * m) * q ^ ((i : ℤ) - 5 * m + 2) =
      q ^ (10 * (m + -1) ^ 2 + 12 * (m + -1) + 4 + (i : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (10 * m ^ 2 + 7 * m + 1) * q ^ (((2 * i : ℕ) : ℤ) + 1 - ((i : ℤ) - 5 * m - 2)) =
      q ^ (10 * m ^ 2 + 12 * m + 4 + (i : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination (-q ^ (10 * m ^ 2 - 3 * m)) * h2 + q ^ (10 * m ^ 2 + 7 * m + 1) * h1 -
    gb q (2 * i) ((i : ℤ) - 5 * m + 2) * F1 + gb q (2 * i) ((i : ℤ) - 5 * m - 2 - 1) * F2

/-- (O2′). -/
lemma p84_O2 (hq : q ≠ 0) (i : ℕ) :
    ySeq q 0 1 (2 * i + 1) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 + n) *
      gb q (2 * i + 1) ((i : ℤ) - 5 * n + 1) - q ^ (10 * n ^ 2 + 11 * n + 3) *
        gb q (2 * i + 1) ((i : ℤ) - 5 * n - 3)) := by
  set v : ℤ → K := fun m ↦ q ^ (10 * m ^ 2 + 16 * m + 7 + i) * gb q (2 * i) ((i : ℤ) - 5 * m - 4)
    with hv
  have hvs : (support v).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 4) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have hvt : (support fun m ↦ v (m + -1) - v m).Finite :=
    ((supp_shift v hvs (-1)).union hvs).subset (support_sub _ _)
  rw [D_eq q hq (2 * i), ← add_zero (XS q 0 (2 * i)), ← fs_tele v hvs,
    XS_pair q 0 _ (by norm_num), ← finsum_add_distrib (pair_support q 0 _ (by norm_num)) hvt]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq q 0 _ (2 * m) ((i : ℤ) - 5 * m + 1 - 1) (by unfold idx; push_cast; omega),
    T_eq q 0 _ (2 * m + 1) ((i : ℤ) - 5 * m - 3) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd]
  simp only [hv]
  rw [show (i : ℤ) - 5 * (m + -1) - 4 = (i : ℤ) - 5 * m + 1 by ring,
    show (i : ℤ) - 5 * m - 4 = (i : ℤ) - 5 * m - 3 - 1 by ring]
  have h2 : gb q (2 * i + 1) ((i : ℤ) - 5 * m + 1) =
      gb q (2 * i) ((i : ℤ) - 5 * m + 1 - 1) +
        q ^ ((i : ℤ) - 5 * m + 1) * gb q (2 * i) ((i : ℤ) - 5 * m + 1) := gb_P2 q (2 * i) _
  have h1 : gb q (2 * i + 1) ((i : ℤ) - 5 * m - 3) = gb q (2 * i) ((i : ℤ) - 5 * m - 3) +
      q ^ (((2 * i : ℕ) : ℤ) + 1 - ((i : ℤ) - 5 * m - 3)) *
        gb q (2 * i) ((i : ℤ) - 5 * m - 3 - 1) := gb_P1 q (2 * i) _
  have F1 : q ^ (10 * m ^ 2 + m) * q ^ ((i : ℤ) - 5 * m + 1) =
      q ^ (10 * (m + -1) ^ 2 + 16 * (m + -1) + 7 + (i : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (10 * m ^ 2 + 11 * m + 3) * q ^ (((2 * i : ℕ) : ℤ) + 1 - ((i : ℤ) - 5 * m - 3)) =
      q ^ (10 * m ^ 2 + 16 * m + 7 + (i : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination (-q ^ (10 * m ^ 2 + m)) * h2 + q ^ (10 * m ^ 2 + 11 * m + 3) * h1 -
    gb q (2 * i) ((i : ℤ) - 5 * m + 1) * F1 + gb q (2 * i) ((i : ℤ) - 5 * m - 3 - 1) * F2

/-- **Lemma P84** (v105): for `i ≥ 0`, sums over `n ∈ ℤ`,
(E1′) `e_{2i} = Σ_n (q^{10n²−3n}[2i; i−5n] − q^{10n²+7n+1}[2i; i−5n−1])`,
(E2′) `D_{2i} = Σ_n (q^{10n²+n}[2i; i−5n−1] − q^{10n²+11n+3}[2i; i−5n−2])`,
(O1′) `e_{2i+1} = Σ_n (q^{10n²−3n}[2i+1; i−5n+2] − q^{10n²+7n+1}[2i+1; i−5n−2])`,
(O2′) `D_{2i+1} = Σ_n (q^{10n²+n}[2i+1; i−5n+1] − q^{10n²+11n+3}[2i+1; i−5n−3])`.

Scope: in a field `K` with `q ≠ 0` (polynomial identities in `q`; the version in `ℤ[q]` follows
by taking `K = ℚ(q)`, which is not formalised); `e_κ = ySeq q 1 0 κ`, `D_κ = ySeq q 0 1 κ`;
sums over `ℤ` are finite sums (`finsum`), exponents integer powers; `[L; c]` is `gb`; for
`i = 0` (E1′), (E2′) are checked directly (`e₀ = 1`, `D₀ = 0`).

[formalises: v105 Lemma P84] -/
theorem lemmaP84 (hq : q ≠ 0) (i : ℕ) :
    ySeq q 1 0 (2 * i) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 - 3 * n) * gb q (2 * i) (i - 5 * n) -
      q ^ (10 * n ^ 2 + 7 * n + 1) * gb q (2 * i) (i - 5 * n - 1)) ∧
    ySeq q 0 1 (2 * i) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 + n) * gb q (2 * i) (i - 5 * n - 1) -
      q ^ (10 * n ^ 2 + 11 * n + 3) * gb q (2 * i) (i - 5 * n - 2)) ∧
    ySeq q 1 0 (2 * i + 1) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 - 3 * n) *
      gb q (2 * i + 1) (i - 5 * n + 2) - q ^ (10 * n ^ 2 + 7 * n + 1) *
        gb q (2 * i + 1) (i - 5 * n - 2)) ∧
    ySeq q 0 1 (2 * i + 1) = ∑ᶠ n : ℤ, (q ^ (10 * n ^ 2 + n) * gb q (2 * i + 1) (i - 5 * n + 1) -
      q ^ (10 * n ^ 2 + 11 * n + 3) * gb q (2 * i + 1) (i - 5 * n - 3)) := by
  refine ⟨?_, ?_, p84_O1 q hq i, p84_O2 q hq i⟩
  · rcases i with _ | i
    · rw [finsum_eq_single _ 0 fun n hn ↦ by
        rw [gb_of_lt q _ (by push_cast; omega), gb_of_lt q _ (by push_cast; omega)]; ring]
      simp [ySeq, gb_zero, gb_of_lt q 0 (Or.inl (by norm_num : (-1 : ℤ) < 0))]
    · push_cast
      exact p84_E1_succ q hq i
  · rcases i with _ | i
    · rw [finsum_eq_single _ 0 fun n hn ↦ by
        rw [gb_of_lt q _ (by push_cast; omega), gb_of_lt q _ (by push_cast; omega)]; ring]
      simp [ySeq, gb_of_lt q 0 (Or.inl (by norm_num : (-1 : ℤ) < 0)),
        gb_of_lt q 0 (Or.inl (by norm_num : (-2 : ℤ) < 0))]
    · push_cast
      convert p84_E2_succ q hq i using 4

/-! ## Lemma P82 (v104) -/

/-- `a_κ = q^κ e_κ`. -/
noncomputable def aSeq (κ : ℕ) : K := q ^ κ * ySeq q 1 0 κ

/-- `b_κ = q^{κ−1} D_κ`. -/
noncomputable def bSeq (κ : ℕ) : K := q ^ ((κ : ℤ) - 1) * ySeq q 0 1 κ

lemma p82_E1_sum (hq : q ≠ 0) (i : ℕ) :
    ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 2 * j) * (gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j) -
      gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 1)) = q ^ (i + 1) * XS q 1 (2 * i + 1) := by
  rw [XS_pair q 1 _ le_rfl, mul_finsum' _ _ (pair_support q 1 _ le_rfl)]
  refine finsum_congr fun j ↦ ?_
  rw [T_eq q 1 _ (2 * j) ((i : ℤ) + 1 - 5 * j) (by unfold idx; push_cast; omega),
    T_eq q 1 _ (2 * j + 1) ((i : ℤ) + 1 - 5 * j - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd]
  have hP : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j) - gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 1) =
      q ^ ((i : ℤ) + 1 - 5 * j) * gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j) -
        q ^ (((2 * i + 1 : ℕ) : ℤ) + 2 - ((i : ℤ) + 1 - 5 * j)) *
          gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 2) := gb_P3 q (2 * i + 1) _
  have F1 : q ^ (10 * j ^ 2 + 2 * j) * q ^ ((i : ℤ) + 1 - 5 * j) =
      q ^ (i + 1) * q ^ (10 * j ^ 2 - 3 * j) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  have F2 : q ^ (10 * j ^ 2 + 2 * j) * q ^ (((2 * i + 1 : ℕ) : ℤ) + 2 - ((i : ℤ) + 1 - 5 * j)) =
      q ^ (i + 1) * q ^ (10 * j ^ 2 + 7 * j + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination q ^ (10 * j ^ 2 + 2 * j) * hP +
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j) * F1 -
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 2) * F2

lemma p82_E2_sum (hq : q ≠ 0) (i : ℕ) :
    ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 6 * j) * (gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 1) -
      gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 2)) = q ^ i * XS q 0 (2 * i + 1) := by
  rw [XS_pair q 0 _ (by norm_num), mul_finsum' _ _ (pair_support q 0 _ (by norm_num))]
  refine finsum_congr fun j ↦ ?_
  rw [T_eq q 0 _ (2 * j) ((i : ℤ) + 1 - 5 * j - 1) (by unfold idx; push_cast; omega),
    T_eq q 0 _ (2 * j + 1) ((i : ℤ) + 1 - 5 * j - 1 - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd]
  have hP : gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 1) -
      gb q (2 * i + 2) ((i : ℤ) + 1 - 5 * j - 2) =
      q ^ ((i : ℤ) + 1 - 5 * j - 1) * gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 1) -
        q ^ (((2 * i + 1 : ℕ) : ℤ) + 2 - ((i : ℤ) + 1 - 5 * j - 1)) *
          gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 1 - 2) := by
    have := gb_P3 q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 1)
    rwa [show (i : ℤ) + 1 - 5 * j - 1 - 1 = (i : ℤ) + 1 - 5 * j - 2 by ring] at this
  have F1 : q ^ (10 * j ^ 2 + 6 * j) * q ^ ((i : ℤ) + 1 - 5 * j - 1) =
      q ^ i * q ^ (10 * j ^ 2 + j) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (10 * j ^ 2 + 6 * j) *
      q ^ (((2 * i + 1 : ℕ) : ℤ) + 2 - ((i : ℤ) + 1 - 5 * j - 1)) =
      q ^ i * q ^ (10 * j ^ 2 + 11 * j + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination q ^ (10 * j ^ 2 + 6 * j) * hP +
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 1) * F1 -
    gb q (2 * i + 1) ((i : ℤ) + 1 - 5 * j - 1 - 2) * F2

lemma p82_O1_sum (hq : q ≠ 0) (i : ℕ) :
    ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 8 * j) * (gb q (2 * i + 1) ((i : ℤ) - 5 * j - 1) -
      gb q (2 * i + 1) ((i : ℤ) - 5 * j - 2)) = q ^ ((i : ℤ) - 1) * XS q 1 (2 * i) := by
  set A : ℤ → K := fun j ↦ (q ^ (10 * j ^ 2 + 8 * j) * q ^ ((i : ℤ) - 5 * j - 1)) *
    gb q (2 * i) ((i : ℤ) - 5 * j - 1) with hA
  set B : ℤ → K := fun j ↦ (q ^ (10 * j ^ 2 + 8 * j) *
    q ^ (((2 * i : ℕ) : ℤ) + 2 - ((i : ℤ) - 5 * j - 1))) * gb q (2 * i) ((i : ℤ) - 5 * j - 1 - 2)
    with hB
  have hAs : (support A).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have hBs : (support B).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have e1 : ∀ j : ℤ, q ^ (10 * j ^ 2 + 8 * j) * (gb q (2 * i + 1) ((i : ℤ) - 5 * j - 1) -
      gb q (2 * i + 1) ((i : ℤ) - 5 * j - 2)) = A j - B j := by
    intro j
    have hP := gb_P3 q (2 * i) ((i : ℤ) - 5 * j - 1)
    rw [show (i : ℤ) - 5 * j - 1 - 1 = (i : ℤ) - 5 * j - 2 by ring] at hP
    simp only [hA, hB]
    rw [hP]
    ring
  rw [finsum_congr e1, fs_reflect A B hAs hBs, XS_pair q 1 _ le_rfl,
    mul_finsum' _ _ (pair_support q 1 _ le_rfl)]
  refine finsum_congr fun n ↦ ?_
  simp only [hA, hB]
  rw [T_eq q 1 _ (2 * n) ((i : ℤ) - 5 * n + 1) (by unfold idx; push_cast; omega),
    T_eq q 1 _ (2 * n + 1) ((i : ℤ) - 5 * n - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd,
    gb_symm q (2 * i) ((i : ℤ) - 5 * -n - 1) ((i : ℤ) - 5 * n + 1) (by push_cast; ring),
    gb_symm q (2 * i) ((i : ℤ) - 5 * (-n - 1) - 1 - 2) ((i : ℤ) - 5 * n - 2) (by push_cast; ring)]
  have F1 : q ^ (10 * (-n) ^ 2 + 8 * -n) * q ^ ((i : ℤ) - 5 * -n - 1) =
      q ^ ((i : ℤ) - 1) * q ^ (10 * n ^ 2 - 3 * n) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (10 * (-n - 1) ^ 2 + 8 * (-n - 1)) *
      q ^ (((2 * i : ℕ) : ℤ) + 2 - ((i : ℤ) - 5 * (-n - 1) - 1)) =
      q ^ ((i : ℤ) - 1) * q ^ (10 * n ^ 2 + 7 * n + 1) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination gb q (2 * i) ((i : ℤ) - 5 * n + 1) * F1 -
    gb q (2 * i) ((i : ℤ) - 5 * n - 2) * F2

lemma p82_O2_sum (hq : q ≠ 0) (i : ℕ) :
    ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 4 * j) * (gb q (2 * i + 1) ((i : ℤ) - 5 * j) -
      gb q (2 * i + 1) ((i : ℤ) - 5 * j - 1)) = q ^ i * XS q 0 (2 * i) := by
  set A : ℤ → K := fun j ↦ (q ^ (10 * j ^ 2 + 4 * j) * q ^ ((i : ℤ) - 5 * j)) *
    gb q (2 * i) ((i : ℤ) - 5 * j) with hA
  set B : ℤ → K := fun j ↦ (q ^ (10 * j ^ 2 + 4 * j) *
    q ^ (((2 * i : ℕ) : ℤ) + 2 - ((i : ℤ) - 5 * j))) * gb q (2 * i) ((i : ℤ) - 5 * j - 2) with hB
  have hAs : (support A).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have hBs : (support B).Finite :=
    supp_gb q _ _ _ ((2 * i : ℕ) + i + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega
  have e1 : ∀ j : ℤ, q ^ (10 * j ^ 2 + 4 * j) * (gb q (2 * i + 1) ((i : ℤ) - 5 * j) -
      gb q (2 * i + 1) ((i : ℤ) - 5 * j - 1)) = A j - B j := by
    intro j
    have hP := gb_P3 q (2 * i) ((i : ℤ) - 5 * j)
    simp only [hA, hB]
    rw [hP]
    ring
  rw [finsum_congr e1, fs_reflect A B hAs hBs, XS_pair q 0 _ (by norm_num),
    mul_finsum' _ _ (pair_support q 0 _ (by norm_num))]
  refine finsum_congr fun n ↦ ?_
  simp only [hA, hB]
  rw [T_eq q 0 _ (2 * n) ((i : ℤ) - 5 * n) (by unfold idx; push_cast; omega),
    T_eq q 0 _ (2 * n + 1) ((i : ℤ) - 5 * n - 3) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd,
    gb_symm q (2 * i) ((i : ℤ) - 5 * -n) ((i : ℤ) - 5 * n) (by push_cast; ring),
    gb_symm q (2 * i) ((i : ℤ) - 5 * (-n - 1) - 2) ((i : ℤ) - 5 * n - 3) (by push_cast; ring)]
  have F1 : q ^ (10 * (-n) ^ 2 + 4 * -n) * q ^ ((i : ℤ) - 5 * -n) =
      q ^ i * q ^ (10 * n ^ 2 + n) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (10 * (-n - 1) ^ 2 + 4 * (-n - 1)) *
      q ^ (((2 * i : ℕ) : ℤ) + 2 - ((i : ℤ) - 5 * (-n - 1))) =
      q ^ i * q ^ (10 * n ^ 2 + 11 * n + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination gb q (2 * i) ((i : ℤ) - 5 * n) * F1 -
    gb q (2 * i) ((i : ℤ) - 5 * n - 3) * F2

/-- **Lemma P82** (v104): for `i ≥ 0`,
(E1) `a_{2i} = qⁱ·Σ_j q^{10j²+2j}([2i; i−5j] − [2i; i−5j−1])`,
(E2) `b_{2i} = qⁱ·Σ_j q^{10j²+6j}([2i; i−5j−1] − [2i; i−5j−2])`,
(O1) `a_{2i+1} = q^{i+2}·Σ_j q^{10j²+8j}([2i+1; i−5j−1] − [2i+1; i−5j−2])`,
(O2) `b_{2i+1} = qⁱ·Σ_j q^{10j²+4j}([2i+1; i−5j] − [2i+1; i−5j−1])`.

Scope: in a field `K` with `q ≠ 0` (polynomial identities in `q`; the version in `ℤ[q]` follows
by taking `K = ℚ(q)`, which is not formalised); `a_κ = q^κ e_κ` (`aSeq`), `b_κ = q^{κ−1}D_κ`
(`bSeq`, with `b₀ = 0`); sums over `ℤ` are finite sums (`finsum`); `[L; c]` is `gb`; the cases
`i = 0` of (E1), (E2) are checked directly. The proof uses Lemma P88 (Schur's identities),
proved in `MockTheta/Schur.lean`.

[formalises: v104 Lemma P82] -/
theorem lemmaP82 (hq : q ≠ 0) (i : ℕ) :
    aSeq q (2 * i) = q ^ i * ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 2 * j) *
      (gb q (2 * i) (i - 5 * j) - gb q (2 * i) (i - 5 * j - 1)) ∧
    bSeq q (2 * i) = q ^ i * ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 6 * j) *
      (gb q (2 * i) (i - 5 * j - 1) - gb q (2 * i) (i - 5 * j - 2)) ∧
    aSeq q (2 * i + 1) = q ^ (i + 2) * ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 8 * j) *
      (gb q (2 * i + 1) (i - 5 * j - 1) - gb q (2 * i + 1) (i - 5 * j - 2)) ∧
    bSeq q (2 * i + 1) = q ^ i * ∑ᶠ j : ℤ, q ^ (10 * j ^ 2 + 4 * j) *
      (gb q (2 * i + 1) (i - 5 * j) - gb q (2 * i + 1) (i - 5 * j - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases i with _ | i
    · rw [finsum_eq_single _ 0 fun n hn ↦ by
        rw [gb_of_lt q _ (by push_cast; omega), gb_of_lt q _ (by push_cast; omega)]; ring]
      simp [aSeq, ySeq, gb_zero, gb_of_lt q 0 (Or.inl (by norm_num : (-1 : ℤ) < 0))]
    · push_cast
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, p82_E1_sum q hq i, aSeq,
        show 2 * i + 2 = 2 * i + 1 + 1 by ring, e_eq q hq]
      ring
  · rcases i with _ | i
    · rw [finsum_eq_single _ 0 fun n hn ↦ by
        rw [gb_of_lt q _ (by push_cast; omega), gb_of_lt q _ (by push_cast; omega)]; ring]
      simp [bSeq, ySeq, gb_of_lt q 0 (Or.inl (by norm_num : (-1 : ℤ) < 0)),
        gb_of_lt q 0 (Or.inl (by norm_num : (-2 : ℤ) < 0))]
    · push_cast
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, p82_E2_sum q hq i, bSeq,
        show 2 * i + 2 = 2 * i + 1 + 1 by ring, D_eq q hq,
        show ((2 * i + 1 + 1 : ℕ) : ℤ) - 1 = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      ring
  · rw [p82_O1_sum q hq i, aSeq, e_eq q hq, ← zpow_natCast, ← zpow_natCast, ← mul_assoc,
      ← zpow_add₀ hq]
    congr 2
    push_cast
    ring
  · rw [p82_O2_sum q hq i, bSeq, D_eq q hq,
      show ((2 * i + 1 : ℕ) : ℤ) - 1 = ((2 * i : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    ring

end MockTheta.V107
