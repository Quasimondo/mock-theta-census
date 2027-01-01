module

public import MockTheta.LemmaP284
public import MockTheta.OddEven
import Mathlib.Tactic

/-!
# v224: Lemma P284 (b), the odd-even partitions with signs

A partition into parts that alternate in parity, with the smallest part odd, has distinct parts,
so it is a finite set `s ⊆ ℕ`; the alternation says that the `i`-th smallest part has the parity
of `i`: `#{y ∈ s | y ≤ x} ≡ x (mod 2)` for every `x ∈ s` (`zf_alt`). `zf_A k n` is the set of
those with `k` parts and sum `n`.

The count: removing the smallest part `2t + 1` and subtracting `2t + 1` from the others is a
bijection onto the alternating sets with `k − 1` parts and sum `n − k(2t + 1)`, which is the
recursion of `p_k` behind `oeK`. So `#zf_A k n = oeK k n`, and `g(n) = Σ_k (−1)^k oeK k n`,
the coefficient of `qⁿ` in `G(−1; q)`, is `E(n) − O(n)`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.V224

open V189 V215

/-! ### Alternating sets -/

/-- The `i`-th smallest element of `s` has the parity of `i`. -/
def zf_alt (s : Finset ℕ) : Prop := ∀ x ∈ s, (s.filter (· ≤ x)).card % 2 = x % 2

instance : DecidablePred zf_alt := fun s ↦ by unfold zf_alt; infer_instance

/-- The odd-even partitions of `n` with `k` parts. -/
def zf_A (k n : ℕ) : Finset (Finset ℕ) :=
  (range (n + 1)).powerset.filter fun s ↦ zf_alt s ∧ s.card = k ∧ ∑ x ∈ s, x = n

/-- Put back the smallest part `c` and add `c` to the other parts. -/
def zf_phi (c : ℕ) (s : Finset ℕ) : Finset ℕ := insert c (s.image (· + c))

lemma zf_alt_pos {s : Finset ℕ} (h : zf_alt s) {x : ℕ} (hx : x ∈ s) : 0 < x := by
  by_contra h0
  obtain rfl : x = 0 := by omega
  have h1 := h 0 hx
  have : s.filter (· ≤ 0) = {0} := by
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; omega
    · rintro rfl; exact ⟨hx, le_rfl⟩
  rw [this] at h1
  simp at h1

lemma zf_le_sum {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ ∑ y ∈ s, y :=
  single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx

lemma zf_not_mem_image {c : ℕ} {s : Finset ℕ} (hs : ∀ y ∈ s, 0 < y) : c ∉ s.image (· + c) := by
  simp only [mem_image, not_exists, not_and]
  intro y hy h
  have := hs y hy
  omega

lemma zf_phi_filter_c {c : ℕ} {s : Finset ℕ} (hs : ∀ y ∈ s, 0 < y) :
    (zf_phi c s).filter (· ≤ c) = {c} := by
  ext z
  simp only [zf_phi, mem_filter, mem_insert, mem_image, mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨y, hy, rfl⟩, h⟩
    · rfl
    · have := hs y hy; omega
  · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩

lemma zf_phi_filter {c : ℕ} {s : Finset ℕ} (hs : ∀ y ∈ s, 0 < y) (y : ℕ) :
    ((zf_phi c s).filter (· ≤ y + c)).card = (s.filter (· ≤ y)).card + 1 := by
  have e : (zf_phi c s).filter (· ≤ y + c) = insert c ((s.filter (· ≤ y)).image (· + c)) := by
    ext z
    simp only [zf_phi, mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨rfl | ⟨w, hw, rfl⟩, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, ⟨hw, by omega⟩, rfl⟩
    · rintro (rfl | ⟨w, ⟨hw, h⟩, rfl⟩)
      · exact ⟨Or.inl rfl, by omega⟩
      · exact ⟨Or.inr ⟨w, hw, rfl⟩, by omega⟩
  rw [e, card_insert_of_notMem (zf_not_mem_image fun w hw ↦ hs w (mem_filter.1 hw).1),
    card_image_of_injective _ (add_left_injective c)]

lemma zf_phi_card_sum {c : ℕ} {s : Finset ℕ} (hs : ∀ y ∈ s, 0 < y) :
    (zf_phi c s).card = s.card + 1 ∧
      ∑ x ∈ zf_phi c s, x = c + ∑ x ∈ s, x + s.card * c := by
  have hn := zf_not_mem_image (c := c) hs
  refine ⟨by rw [zf_phi, card_insert_of_notMem hn, card_image_of_injective _
    (add_left_injective c)], ?_⟩
  rw [zf_phi, sum_insert hn, sum_image fun a _ b _ h ↦ add_right_cancel h, sum_add_distrib,
    sum_const, smul_eq_mul]
  ring

lemma zf_phi_mem {k n' t : ℕ} {s : Finset ℕ} (hs : s ∈ zf_A k n') :
    zf_phi (2 * t + 1) s ∈ zf_A (k + 1) (n' + (k + 1) * (2 * t + 1)) := by
  simp only [zf_A, mem_filter, mem_powerset] at hs ⊢
  obtain ⟨-, ha, hk, hn⟩ := hs
  have hpos : ∀ y ∈ s, 0 < y := fun y hy ↦ zf_alt_pos ha hy
  obtain ⟨hc, hsum⟩ := zf_phi_card_sum (c := 2 * t + 1) hpos
  have hsum' : ∑ x ∈ zf_phi (2 * t + 1) s, x = n' + (k + 1) * (2 * t + 1) := by
    rw [hsum, hn, hk]; ring
  refine ⟨fun x hx ↦ mem_range.2 (Nat.lt_succ_of_le (hsum' ▸ zf_le_sum hx)), ?_, by
    rw [hc, hk], hsum'⟩
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · rw [zf_phi_filter_c hpos]; simp
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [zf_phi_filter hpos]
    have := ha y hy
    omega

lemma zf_phi_inj {c : ℕ} {a b : Finset ℕ} (ha : ∀ y ∈ a, 0 < y) (hb : ∀ y ∈ b, 0 < y)
    (h : zf_phi c a = zf_phi c b) : a = b := by
  have key : ∀ {a b : Finset ℕ}, (∀ y ∈ a, 0 < y) → zf_phi c a = zf_phi c b → a ⊆ b := by
    intro a b ha h y hy
    have : y + c ∈ zf_phi c b := h ▸ mem_insert_of_mem (mem_image_of_mem _ hy)
    rcases mem_insert.1 this with h1 | h1
    · have := ha y hy; omega
    · obtain ⟨w, hw, hw'⟩ := mem_image.1 h1
      rwa [show y = w by omega]
  exact (key ha h).antisymm (key hb h.symm)

lemma zf_mem_A_pos {k n : ℕ} {s : Finset ℕ} (hs : s ∈ zf_A k n) : ∀ y ∈ s, 0 < y :=
  fun _ hy ↦ zf_alt_pos (mem_filter.1 hs).2.1 hy

lemma zf_A_decomp {k n : ℕ} {s : Finset ℕ} (hs : s ∈ zf_A (k + 1) n) :
    ∃ t, (k + 1) * (2 * t + 1) ≤ n ∧ ∃ s' ∈ zf_A k (n - (k + 1) * (2 * t + 1)),
      zf_phi (2 * t + 1) s' = s := by
  simp only [zf_A, mem_filter, mem_powerset] at hs
  obtain ⟨-, ha, hk, hn⟩ := hs
  have hne : s.Nonempty := card_pos.1 (by omega)
  set m := s.min' hne
  have hm : m ∈ s := min'_mem s hne
  have hmin : ∀ x ∈ s, m ≤ x := fun x hx ↦ min'_le s x hx
  have hfm : s.filter (· ≤ m) = {m} := by
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hy, h⟩; exact le_antisymm h (hmin y hy)
    · rintro rfl; exact ⟨hm, le_rfl⟩
  have hodd := ha m hm
  rw [hfm, card_singleton] at hodd
  set s' := (s.erase m).image (· - m)
  have hpos : ∀ y ∈ s', 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have := hmin x (mem_of_mem_erase hx)
    have := ne_of_mem_erase hx
    omega
  have hphi : zf_phi m s' = s := by
    ext x
    simp only [zf_phi, mem_insert, mem_image, s', mem_erase]
    constructor
    · rintro (rfl | ⟨y, ⟨x', ⟨-, hx'⟩, rfl⟩, rfl⟩)
      · exact hm
      · rwa [Nat.sub_add_cancel (hmin x' hx')]
    · intro hx
      by_cases h : x = m
      · exact Or.inl h
      · exact Or.inr ⟨x - m, ⟨x, ⟨h, hx⟩, rfl⟩, Nat.sub_add_cancel (hmin x hx)⟩
  obtain ⟨hc, hsum⟩ := zf_phi_card_sum (c := m) hpos
  rw [hphi] at hc hsum
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hk' : s'.card = k := by omega
  have e : (k + 1) * (2 * t + 1) = m + k * m := by rw [ht]; ring
  rw [hk'] at hsum
  have hn' : ∑ x ∈ s', x = n - (k + 1) * (2 * t + 1) := by omega
  refine ⟨t, by omega, s', ?_, by rw [← ht, hphi]⟩
  simp only [zf_A, mem_filter, mem_powerset]
  refine ⟨fun x hx ↦ mem_range.2 (Nat.lt_succ_of_le (hn' ▸ zf_le_sum hx)), ?_, hk', hn'⟩
  intro y hy
  have h1 := ha (y + m) (hphi ▸ mem_insert_of_mem (mem_image_of_mem _ hy))
  rw [← hphi, zf_phi_filter hpos] at h1
  omega

/-- `#A(k + 1, n) = Σ_t #A(k, n − (k + 1)(2t + 1))`. -/
lemma zf_A_succ (k n : ℕ) : (zf_A (k + 1) n).card = ∑ t ∈ range (n + 1),
    if (k + 1) * (2 * t + 1) ≤ n then (zf_A k (n - (k + 1) * (2 * t + 1))).card else 0 := by
  have e : zf_A (k + 1) n = ((range (n + 1)).filter fun t ↦ (k + 1) * (2 * t + 1) ≤ n).biUnion
      fun t ↦ (zf_A k (n - (k + 1) * (2 * t + 1))).image (zf_phi (2 * t + 1)) := by
    ext s
    simp only [mem_biUnion, mem_filter, mem_range, mem_image]
    constructor
    · intro hs
      obtain ⟨t, ht, s', hs', rfl⟩ := zf_A_decomp hs
      refine ⟨t, ⟨by nlinarith, ht⟩, s', hs', rfl⟩
    · rintro ⟨t, ⟨-, ht⟩, s', hs', rfl⟩
      have := zf_phi_mem (t := t) hs'
      rwa [Nat.sub_add_cancel ht] at this
  rw [e, card_biUnion, sum_filter]
  · refine sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · exact card_image_of_injOn fun a ha b hb h ↦
        zf_phi_inj (zf_mem_A_pos ha) (zf_mem_A_pos hb) h
    · rfl
  · intro t _ u _ htu
    simp only [Function.onFun]
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
    obtain ⟨b, hb, hab⟩ := mem_image.1 hs'
    have h1 : 2 * t + 1 ∈ zf_phi (2 * u + 1) b := hab ▸ mem_insert_self _ _
    have h2 : 2 * u + 1 ∈ zf_phi (2 * t + 1) a := hab.symm ▸ mem_insert_self _ _
    rcases mem_insert.1 h1 with h1 | h1
    · exact htu (by omega)
    rcases mem_insert.1 h2 with h2 | h2
    · exact htu (by omega)
    obtain ⟨w, hw, hw'⟩ := mem_image.1 h1
    obtain ⟨w', hw2, hw2'⟩ := mem_image.1 h2
    have := zf_mem_A_pos hb w hw
    have := zf_mem_A_pos ha w' hw2
    omega

lemma zf_A_zero (n : ℕ) : (zf_A 0 n).card = if n = 0 then 1 else 0 := by
  have : zf_A 0 n = if n = 0 then {∅} else ∅ := by
    ext s
    simp only [zf_A, mem_filter, mem_powerset, card_eq_zero]
    split_ifs with h
    · subst h
      simp only [mem_singleton]
      constructor
      · rintro ⟨-, -, h, -⟩; exact h
      · rintro rfl; simp [zf_alt]
    · simp only [notMem_empty, iff_false]
      rintro ⟨-, -, rfl, h'⟩
      simp at h'; omega
  rw [this]; split_ifs <;> simp

/-! ### The same recursion for `oeK` -/

lemma zf_tri_succ (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _
    (by norm_num)]

lemma zf_oeK_zero (n : ℕ) : oeK 0 n = if n = 0 then 1 else 0 := by
  rw [oeK]
  split_ifs with h
  · subst h; simp [pLe]
  · refine sum_eq_zero fun m _ ↦ ?_
    split_ifs with h'
    · simp only [zero_add] at h'
      simp [pLe]; omega
    · rfl

lemma zf_oeK_succ (k n : ℕ) : oeK (k + 1) n = ∑ t ∈ range (n + 1),
    if (k + 1) * (2 * t + 1) ≤ n then oeK k (n - (k + 1) * (2 * t + 1)) else 0 := by
  have hT := zf_tri_succ k
  set T := k * (k + 1) / 2
  by_cases h : ∃ m, (k + 1) * (k + 1 + 1) / 2 + 2 * m = n
  · obtain ⟨m, rfl⟩ := h
    rw [oeK_eq, pLe, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ if k + 1 ∣ a then pLe k b else 0)]
    have hr : ∀ t ∈ range ((k + 1) * (k + 1 + 1) / 2 + 2 * m + 1),
        (if (k + 1) * (2 * t + 1) ≤ (k + 1) * (k + 1 + 1) / 2 + 2 * m then
          oeK k ((k + 1) * (k + 1 + 1) / 2 + 2 * m - (k + 1) * (2 * t + 1)) else 0) =
        if (k + 1) * t ≤ m then pLe k (m - (k + 1) * t) else 0 := by
      intro t _
      have e1 : (k + 1) * (2 * t + 1) = 2 * ((k + 1) * t) + (k + 1) := by ring
      rw [e1, hT]
      by_cases h1 : (k + 1) * t ≤ m
      · have h2 : 2 * ((k + 1) * t) + (k + 1) ≤ T + (k + 1) + 2 * m := by omega
        simp only [h2, h1, ite_true]
        rw [show T + (k + 1) + 2 * m - (2 * ((k + 1) * t) + (k + 1))
          = T + 2 * (m - (k + 1) * t) by omega, oeK_eq]
      · simp only [h1, ite_false]
        split_ifs
        · exact oeK_eq_zero fun m' hm' ↦ by omega
        · rfl
    rw [sum_congr rfl hr, ← sum_filter, ← sum_filter]
    have himg : (range (m + 1)).filter (fun a ↦ k + 1 ∣ a) =
        ((range ((k + 1) * (k + 1 + 1) / 2 + 2 * m + 1)).filter fun t ↦ (k + 1) * t ≤ m).image
          fun t ↦ (k + 1) * t := by
      ext a
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨ha, t, rfl⟩
        refine ⟨t, ⟨?_, by omega⟩, rfl⟩
        have : t ≤ (k + 1) * t := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rintro ⟨t, ⟨-, ht⟩, rfl⟩
        exact ⟨by omega, dvd_mul_right _ _⟩
    rw [himg, sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h]
  · rw [oeK_eq_zero fun m hm ↦ h ⟨m, hm⟩]
    refine (sum_eq_zero fun t _ ↦ ?_).symm
    split_ifs with h1
    · refine oeK_eq_zero fun m' hm' ↦ h ⟨m' + (k + 1) * t, ?_⟩
      have e1 : (k + 1) * (2 * t + 1) = 2 * ((k + 1) * t) + (k + 1) := by ring
      rw [hT]; omega
    · rfl

/-- `#A(k, n) = oeK k n`. -/
theorem zf_card_A (k n : ℕ) : (zf_A k n).card = oeK k n := by
  induction k generalizing n with
  | zero => rw [zf_A_zero, zf_oeK_zero]
  | succ k ih =>
    rw [zf_A_succ, zf_oeK_succ]
    exact sum_congr rfl fun t _ ↦ by rw [ih]

/-! ### The signed count and `G(−1; q)` -/

/-- Absolute summability of `oeK(k, n)xⁿ` over `(k, n)` (as in `V189.hasSum_OE`). -/
lemma zf_summable_norm {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖(oeK p.1 p.2 : ℂ) * x ^ p.2‖ := by
  set r : ℝ := ‖x‖
  have hr : ‖(r : ℂ)‖ < 1 := by simpa [r] using hx
  have hrow : ∀ k, ∑' n : ℕ, ‖(oeK k n : ℂ) * x ^ n‖ =
      r ^ (k * (k + 1) / 2) * ‖(pochQ ((r : ℂ) ^ 2) k)⁻¹‖ := by
    intro k
    have h := (hasSum_oeK hr k).1
    have e : (fun n : ℕ ↦ ‖(oeK k n : ℂ) * x ^ n‖) = fun n ↦ ((oeK k n : ℂ) * (r : ℂ) ^ n).re := by
      funext n; simp [r, ← Complex.ofReal_pow]
    rw [e, ← Complex.re_tsum (hasSum_oeK hr k).1.summable, h.tsum_eq]
    have hp : ∀ j, (pochQ ((r : ℂ) ^ 2) j) = ((∏ i ∈ range j, (1 - (r ^ 2) ^ (i + 1)) : ℝ) : ℂ) :=
      fun j ↦ by simp [pochQ]
    rw [hp, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs]
    congr 1
    refine (abs_of_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun i _ ↦ ?_))).symm
    have : (r ^ 2) ^ (i + 1) ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (norm_nonneg _) hx.le)
    linarith
  refine summable_prod_of_nonneg (fun _ ↦ norm_nonneg _) |>.2 ⟨fun k ↦ (hasSum_oeK hx k).2, ?_⟩
  simp only [hrow]
  have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right
      (Real.exp (‖(r : ℂ) ^ 2‖ / (1 - ‖(r : ℂ) ^ 2‖) ^ 2)))
  refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hx.le ?_)
    (norm_inv_pochQ_le hr2 k) (norm_nonneg _) (by positivity)
  exact le_tri k

/-- `g(n) = Σ_k (−1)^k oeK(k, n)`. -/
def zf_g (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (-1) ^ k * (oeK k n : ℤ)

/-- `Σ_n g(n)xⁿ = G(−1; x)` for `|x| < 1`: the `g(n)` are the coefficients of `G(−1; q)`. -/
theorem zf_hasSum_g {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (zf_g n : ℂ) * x ^ n) (Gs (-1) x) := by
  set F : ℕ × ℕ → ℂ := fun p ↦ (-1) ^ p.1 * ((oeK p.1 p.2 : ℂ) * x ^ p.2)
  have hsum : Summable F := by
    refine Summable.of_norm ((zf_summable_norm hx).congr fun p ↦ ?_)
    simp [F]
  have hF := hsum.hasSum
  have h1 := hF.prod_fiberwise fun k ↦ ((hasSum_oeK hx k).1.mul_left ((-1) ^ k))
  have hF' : HasSum (F ∘ Prod.swap) (∑' p, F p) := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF
  have h2 := hF'.prod_fiberwise fun n ↦ (show HasSum (fun k ↦ F (k, n)) ((zf_g n : ℂ) * x ^ n) by
    have hs : HasSum (fun k ↦ F (k, n)) (∑ k ∈ range (n + 1), F (k, n)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [F]; rw [oeK_eq_zero_of_lt (by simp at hk; omega)]; simp
    convert hs using 1
    rw [zf_g, Int.cast_sum, Finset.sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [F]; push_cast; ring)
  rw [h1.tsum_eq.symm] at h2
  convert h2 using 1
  rw [Gs]
  exact tsum_congr fun k ↦ by ring

/-- `E(n)`: odd-even partitions of `n` (parts alternating in parity, smallest odd) with an even
number of parts. -/
def zf_E (n : ℕ) : ℕ :=
  ((range (n + 1)).powerset.filter fun s ↦ zf_alt s ∧ ∑ x ∈ s, x = n ∧ Even s.card).card

/-- `O(n)`: the same with an odd number of parts. -/
def zf_O (n : ℕ) : ℕ :=
  ((range (n + 1)).powerset.filter fun s ↦ zf_alt s ∧ ∑ x ∈ s, x = n ∧ Odd s.card).card

lemma zf_card_le {s : Finset ℕ} (hs : zf_alt s) : s.card ≤ ∑ x ∈ s, x := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun x hx ↦ zf_alt_pos hs hx

lemma zf_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (n + 1)).powerset.filter fun s ↦ zf_alt s ∧ ∑ x ∈ s, x = n ∧ P s.card).card =
      ∑ k ∈ range (n + 1), if P k then oeK k n else 0 := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (n + 1))]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← zf_card_A]
    split_ifs with hk
    · congr 1
      ext s
      simp only [zf_A, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2, h3, -⟩, h4⟩; exact ⟨h1, h2, h4, h3⟩
      · rintro ⟨h1, h2, h4, h3⟩; exact ⟨⟨h1, h2, h3, h4 ▸ hk⟩, h4⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs h
      exact hk (h ▸ (mem_filter.1 hs).2.2.2)
  · intro s hs
    obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hs
    exact mem_range.2 (Nat.lt_succ_of_le (h2 ▸ zf_card_le h1))

/-- **Lemma P284 (b)** (v224): `g(n) = E(n) − O(n)`, where `g(n)` is the coefficient of `qⁿ` in
`G(−1; q) = Σ_m (−1)^m q^{m(m+1)/2}/(q²; q²)_m` (`zf_hasSum_g`), and `E(n)`, `O(n)` count the
partitions of `n` into parts that alternate in parity, with the smallest part odd, with an even
and an odd number of parts.

Scope: such a partition has distinct parts and is represented by its set of parts `s ⊆ ℕ`; the
alternation is `#{y ∈ s | y ≤ x} ≡ x (mod 2)` for `x ∈ s` (`zf_alt`). `g(n)` is
`Σ_k (−1)^k oeK(k, n)` (`V189.oeK`), and `Σ g(n)xⁿ = G(−1; x)` is proved for complex `|x| < 1`.

[formalises: v224 Lemma P284 (b)] -/
theorem lemmaP284_b (n : ℕ) :
    (∀ {x : ℂ}, ‖x‖ < 1 → HasSum (fun n : ℕ ↦ (zf_g n : ℂ) * x ^ n) (Gs (-1) x)) ∧
    zf_g n = (zf_E n : ℤ) - zf_O n := by
  refine ⟨zf_hasSum_g, ?_⟩
  rw [zf_E, zf_O, zf_count n Even, zf_count n Odd, zf_g]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with h | h
  · simp only [h, Nat.not_odd_iff_even.2 h, ite_true, ite_false, h.neg_one_pow]; ring
  · simp only [h, Nat.not_even_iff_odd.2 h, ite_true, ite_false, h.neg_one_pow]; ring

/-- **Lemma P284** (v224): (a), (b) and (c).

Scope: (a), (c) as `lemmaP284_a`, `lemmaP284_c` (complex `q`; (a) termwise, (c) for `|q| < 1`);
(b) as `lemmaP284_b` (odd-even partitions as sets of parts).

[formalises: v224 Lemma P284] -/
theorem lemmaP284 :
    (∀ {q : ℂ} {m : ℕ}, q ≠ 0 → pochQ (q ^ 2) m ≠ 0 →
      q⁻¹ ^ (m * (m + 1) / 2) * (pochQ (q⁻¹ ^ 2) m)⁻¹ =
        (-1) ^ m * q ^ (m * (m + 1) / 2) * (pochQ (q ^ 2) m)⁻¹) ∧
    ((∀ {x : ℂ}, ‖x‖ < 1 → HasSum (fun n : ℕ ↦ (zf_g n : ℂ) * x ^ n) (Gs (-1) x)) ∧
      ∀ n : ℕ, zf_g n = (zf_E n : ℤ) - zf_O n) ∧
    (∀ {q : ℂ}, ‖q‖ < 1 →
      Gs (-1) (-q) = (1 - I) / 2 * Gs I q + (1 + I) / 2 * Gs (-I) q ∧
      oeF (-q) = (1 + I) / 2 * Gs I q + (1 - I) / 2 * Gs (-I) q) :=
  ⟨fun hq hp ↦ lemmaP284_a hq hp, ⟨zf_hasSum_g, fun n ↦ (lemmaP284_b n).2⟩,
    fun hq ↦ lemmaP284_c hq⟩

end MockTheta.V224
