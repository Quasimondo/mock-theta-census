module

public import QSeries.Modular.ThetaCount
import Mathlib.Tactic

/-!
# Kernel-checked coefficient comparison by Kronecker substitution

For lists `Lp`, `Ln` of binary terms (products of two unary theta series, see
`QSeries.Modular.ThetaCount`) the coefficients `Σ_{t∈L} cnt t e` of `Q^e`, `e < T`, are compared
by one equation between natural numbers, `kron T (allL Lp) = kron T (allL Ln)`, where
`kron T l = Σ_{x∈l, 0≤x<T} 2^{16x}` and `allL L` lists the exponents `be t (n, m)` over the
boxes `|n| ≤ M₁`, `|m| ≤ M₂` of the terms. The equation can be decided by the kernel
(`decide +kernel`, with GMP arithmetic for the big numbers).

* `kron_sound`: if every piece passes `upOK T` (its exponents are `≥ 0`, and `≥ T` outside the
  box) and both lists have fewer than `2^16` entries (so the base-`2^16` digits do not carry),
  equal Kronecker numbers give equal coefficients below `Q^T`;
* `counts_eq_of_kron`: with `counts_eq_840`, equal Kronecker numbers for `T = 18500` and the
  cheap checks `chk840` give equal coefficients everywhere.
-/

@[expose] public section

noncomputable section

namespace QSeries.Modular

/-- The integers `−M, …, M`. -/
def boxL (M : ℕ) : List ℤ := (List.range (2 * M + 1)).map fun i : ℕ ↦ (i : ℤ) - M

/-- The exponents of a binary term over its box (the unary exponents are computed first). -/
def expL (t : BT) : List ℤ :=
  ((boxL t.1.2.2.2).map (ue t.1)).flatMap fun a ↦ ((boxL t.2.2.2.2).map (ue t.2)).map (a + ·)

lemma expL_eq (t : BT) : expL t = (boxL t.1.2.2.2 ×ˢ boxL t.2.2.2.2).map (be t) := by
  rw [expL, List.flatMap_map, SProd.sprod, List.instSProd]
  simp only [List.product, List.map_flatMap, List.map_map]
  rfl

/-- The exponents of all terms of a list. -/
def allL (L : List BT) : List ℤ := L.flatMap expL

/-- `Σ_{x∈l, 0≤x<T} 2^{16x}`. -/
def kron (T : ℕ) : List ℤ → ℕ
  | [] => 0
  | x :: l => (if 0 ≤ x ∧ x < T then 2 ^ (16 * x.toNat) else 0) + kron T l

/-- A piece `(A, B, c, M)` has exponents `≥ 0`, and `≥ T` for `|n| > M`. -/
def upOK (T : ℕ) (u : UP) : Bool :=
  decide (0 < u.1 ∧ 0 ≤ u.2.2.1 ∧ |u.2.1| ≤ u.1 + u.2.2.1 ∧ |u.2.1| ≤ 2 * u.1 ∧
    |u.2.1| ≤ 2 * u.1 * u.2.2.2 ∧
    (T : ℤ) ≤ u.1 * (u.2.2.2 + 1) ^ 2 - |u.2.1| * (u.2.2.2 + 1) + u.2.2.1)

/-! ## Bounds for the exponents -/

lemma ue_nonneg {T : ℕ} {u : UP} (h : upOK T u = true) (n : ℤ) : 0 ≤ ue u n := by
  simp only [upOK, decide_eq_true_eq] at h
  obtain ⟨hA, hk, h1, h2, -, -⟩ := h
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨c1, c2⟩ := abs_le.mp h2
  unfold ue
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h'
    · nlinarith
    · nlinarith [mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℤ) ≤ -n)
        (by linarith : (0 : ℤ) ≤ -n - 2)), mul_nonneg (by linarith : 0 ≤ 2 * u.1 - u.2.1)
        (by linarith : (0 : ℤ) ≤ -n)]
  · simpa using hk
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h'
    · nlinarith
    · nlinarith [mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℤ) ≤ n)
        (by linarith : (0 : ℤ) ≤ n - 2)), mul_nonneg (by linarith : 0 ≤ 2 * u.1 + u.2.1)
        (by linarith : (0 : ℤ) ≤ n)]

lemma ue_tail {T : ℕ} {u : UP} (h : upOK T u = true) {n : ℤ} (hn : (u.2.2.2 : ℤ) < |n|) :
    (T : ℤ) ≤ ue u n := by
  simp only [upOK, decide_eq_true_eq] at h
  obtain ⟨hA, -, -, -, h3, h4⟩ := h
  set M : ℤ := (u.2.2.2 : ℤ)
  have hb : -|u.2.1| * |n| ≤ u.2.1 * n := by
    have := neg_abs_le (u.2.1 * n); rw [abs_mul] at this; linarith
  have hsq : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
  have key : u.1 * (M + 1) ^ 2 - |u.2.1| * (M + 1) ≤ u.1 * |n| ^ 2 - |u.2.1| * |n| := by
    have h5 : M + 1 ≤ |n| := by omega
    have h6 : (0 : ℤ) ≤ u.1 * (|n| + M + 1) - |u.2.1| := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h5) h6]
  unfold ue
  rw [hsq]
  nlinarith

/-- For `e < T`, the fibre of `be t` at `e` lies in the box. -/
lemma mem_box_of_be {T : ℕ} {t : BT} (h1 : upOK T t.1 = true) (h2 : upOK T t.2 = true)
    {p : ℤ × ℤ} {e : ℤ} (hp : be t p = e) (he : e < T) :
    |p.1| ≤ t.1.2.2.2 ∧ |p.2| ≤ t.2.2.2.2 := by
  have a1 := ue_nonneg h1 p.1
  have a2 := ue_nonneg h2 p.2
  unfold be at hp
  constructor
  · by_contra h; have := ue_tail h1 (not_le.1 h); omega
  · by_contra h; have := ue_tail h2 (not_le.1 h); omega

lemma mem_boxL {M : ℕ} {n : ℤ} : n ∈ boxL M ↔ |n| ≤ M := by
  simp only [boxL, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(n + M).toNat, by omega, by omega⟩

lemma nodup_boxL (M : ℕ) : (boxL M).Nodup :=
  (List.nodup_range).map fun a b h ↦ by simpa using h

/-- The multiplicity of `e < T` in `expL t` is the coefficient `cnt t e`. -/
lemma count_expL {T : ℕ} {t : BT} (h1 : upOK T t.1 = true) (h2 : upOK T t.2 = true) {e : ℤ}
    (he : e < T) : (expL t).count e = cnt t e := by
  set F := (boxL t.1.2.2.2 ×ˢ boxL t.2.2.2.2).filter fun p ↦ be t p = e
  have hF : F.Nodup := ((nodup_boxL _).product (nodup_boxL _)).filter _
  have hmem : ∀ p, p ∈ F ↔ be t p = e := fun p ↦ by
    obtain ⟨a, b⟩ := p
    simp only [F, List.mem_filter, List.mem_product, mem_boxL, decide_eq_true_eq]
    constructor
    · exact fun h ↦ h.2
    · intro h; exact ⟨mem_box_of_be h1 h2 h he, h⟩
  have hc : (expL t).count e = F.length := by
    rw [expL_eq, List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
  rw [hc, cnt, ← List.toFinset_card_of_nodup hF]
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ by
    rw [List.mem_toFinset, hmem])

lemma count_allL {T : ℕ} {L : List BT} (hL : ∀ t ∈ L, upOK T t.1 = true ∧ upOK T t.2 = true)
    {e : ℤ} (he : e < T) : (allL L).count e = (L.map (cnt · e)).sum := by
  rw [allL, List.count_flatMap]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  exact count_expL (hL t ht).1 (hL t ht).2 he

/-! ## Kronecker numbers -/

lemma kron_eq (T : ℕ) (l : List ℤ) :
    kron T l = ∑ e ∈ Finset.range T, l.count (e : ℤ) * (2 ^ 16) ^ e := by
  induction l with
  | nil => simp [kron]
  | cons x l ih =>
    rw [kron, ih]
    simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    split_ifs with hx
    · rw [Finset.sum_eq_single_of_mem x.toNat (Finset.mem_range.2 (by omega))]
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h), one_mul, ← pow_mul]
      · intro b _ hb; rw [ite_eq_right_iff.2 (fun h ↦ absurd (by omega) hb), zero_mul]
    · refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
      rw [Finset.mem_range] at hb
      rw [ite_eq_right_iff.2 (fun h ↦ absurd (by omega) hx), zero_mul]

/-- Base-`X` digits are unique. -/
lemma digits_eq {X : ℕ} (hX : 0 < X) : ∀ (T : ℕ) (a b : ℕ → ℕ), (∀ e < T, a e < X) →
    (∀ e < T, b e < X) → ∑ e ∈ Finset.range T, a e * X ^ e = ∑ e ∈ Finset.range T, b e * X ^ e →
    ∀ e < T, a e = b e := by
  intro T
  induction T with
  | zero => intro a b _ _ _ e he; omega
  | succ T ih =>
    intro a b ha hb h e he
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero, mul_one] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % X) h
      simp only [Nat.add_comm _ (a 0), Nat.add_comm _ (b 0),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha 0 (by omega)),
        Nat.mod_eq_of_lt (hb 0 (by omega))] at this
      exact this
    rw [h0, add_left_inj, mul_left_inj' hX.ne'] at h
    rcases e with _ | e
    · exact h0
    · exact ih (fun e ↦ a (e + 1)) (fun e ↦ b (e + 1)) (fun e he ↦ ha _ (by omega))
        (fun e he ↦ hb _ (by omega)) h e (by omega)

/-- **Soundness of the Kronecker comparison.** -/
theorem kron_sound {T : ℕ} {Lp Ln : List BT}
    (hp : ∀ t ∈ Lp, upOK T t.1 = true ∧ upOK T t.2 = true)
    (hn : ∀ t ∈ Ln, upOK T t.1 = true ∧ upOK T t.2 = true)
    (hlp : (allL Lp).length < 2 ^ 16) (hln : (allL Ln).length < 2 ^ 16)
    (hk : kron T (allL Lp) = kron T (allL Ln)) (e : ℤ) (he : e < T) :
    (Lp.map (cnt · e)).sum = (Ln.map (cnt · e)).sum := by
  by_cases h0 : 0 ≤ e
  · rw [← count_allL hp he, ← count_allL hn he]
    rw [kron_eq, kron_eq] at hk
    have := digits_eq (by norm_num) T (fun e ↦ (allL Lp).count (e : ℤ))
      (fun e ↦ (allL Ln).count (e : ℤ)) (fun e _ ↦ (List.count_le_length).trans_lt hlp)
      (fun e _ ↦ (List.count_le_length).trans_lt hln) hk e.toNat (by omega)
    simpa [Int.toNat_of_nonneg h0] using this
  · have hz : ∀ L : List BT, (∀ t ∈ L, upOK T t.1 = true ∧ upOK T t.2 = true) →
        (L.map (cnt · e)).sum = 0 := fun L hL ↦ List.sum_eq_zero fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have : IsEmpty {p : ℤ × ℤ // be t p = e} := ⟨fun p ↦ by
        have := ue_nonneg (hL t ht).1 p.1.1
        have := ue_nonneg (hL t ht).2 p.1.2
        have := p.2; unfold be at this; omega⟩
      exact Nat.card_of_isEmpty
    rw [hz Lp hp, hz Ln hn]

/-- The cheap checks for `Γ(840)` and `T = 18500`: the pieces pass `upOK`, the terms are
admissible at level `840` with the common shift `S ≥ −50400`, and the lists are short. -/
def chk840 (Lp Ln : List BT) (S : ℤ) : Bool :=
  (Lp ++ Ln).all (fun t ↦ upOK 18500 t.1 && upOK 18500 t.2 && decide (bOK 840 t) &&
    decide (sh 840 t = S)) && decide (-50400 ≤ S) &&
    decide ((allL Lp).length < 2 ^ 16) && decide ((allL Ln).length < 2 ^ 16)

/-- **Equal Kronecker numbers below `Q^{18500}` give equal coefficients everywhere**, for
products of theta series that are modular forms on `Γ(840)` with a common shift. -/
theorem counts_eq_of_kron {Lp Ln : List BT} {S : ℤ} (hc : chk840 Lp Ln S = true)
    (hk : kron 18500 (allL Lp) = kron 18500 (allL Ln)) (e : ℤ) :
    (Lp.map (cnt · e)).sum = (Ln.map (cnt · e)).sum := by
  simp only [chk840, Bool.and_eq_true, List.all_eq_true, List.mem_append, decide_eq_true_eq]
    at hc
  obtain ⟨⟨⟨hall, hS⟩, hlp⟩, hln⟩ := hc
  have hp : ∀ t ∈ Lp, upOK 18500 t.1 = true ∧ upOK 18500 t.2 = true := fun t ht ↦
    ⟨(hall t (Or.inl ht)).1.1.1, (hall t (Or.inl ht)).1.1.2⟩
  have hn : ∀ t ∈ Ln, upOK 18500 t.1 = true ∧ upOK 18500 t.2 = true := fun t ht ↦
    ⟨(hall t (Or.inr ht)).1.1.1, (hall t (Or.inr ht)).1.1.2⟩
  exact counts_eq_840 (fun t ht ↦ (hall t (Or.inl ht)).1.2) (fun t ht ↦ (hall t (Or.inr ht)).1.2)
    (fun t ht ↦ (hall t (Or.inl ht)).2) (fun t ht ↦ (hall t (Or.inr ht)).2) hS
    (kron_sound hp hn hlp hln hk) e

/-! ## Identities between sums of products -/

/-- A signed sum of unary pieces: `Σ_{u∈P.1} Σ_n Q^{ue u n} − Σ_{u∈P.2} Σ_n Q^{ue u n}`. -/
abbrev US := List UP × List UP

/-- `Q^k` times a piece. -/
def shU (k : ℤ) (u : UP) : UP := (u.1, u.2.1, u.2.2.1 + k, u.2.2.2)

/-- `Q^k` times a signed sum. -/
def shS (k : ℤ) (P : US) : US := (P.1.map (shU k), P.2.map (shU k))

/-- The positive terms of the product of two signed sums. -/
def mulP (P R : US) : List BT := P.1 ×ˢ R.1 ++ P.2 ×ˢ R.2

/-- The negative terms of the product of two signed sums. -/
def mulN (P R : US) : List BT := P.1 ×ˢ R.2 ++ P.2 ×ˢ R.1

/-- A term `± Q^k P R` of an identity `Σ ± Q^k P R = 0`. -/
abbrev ET := Bool × ℤ × US × US

/-- The positive binary terms of `Σ ± Q^k P R`. -/
def posL (E : List ET) : List BT :=
  E.flatMap fun x ↦
    if x.1 then mulP (shS x.2.1 x.2.2.1) x.2.2.2 else mulN (shS x.2.1 x.2.2.1) x.2.2.2

/-- The negative binary terms of `Σ ± Q^k P R`. -/
def negL (E : List ET) : List BT :=
  E.flatMap fun x ↦
    if x.1 then mulN (shS x.2.1 x.2.2.1) x.2.2.2 else mulP (shS x.2.1 x.2.2.1) x.2.2.2

end QSeries.Modular
