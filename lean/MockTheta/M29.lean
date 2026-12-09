module

public import MockTheta.Theorem143b
public import MockTheta.Theorem141cA
import Mathlib.Tactic

/-!
# Observation M29 of v143 from Theorem 143 of v146

The coefficients `T[s + κ, κ]` of the grouped rules (`Tgen`) are sums over the tuples of the rule.
Written as iterated sums over the increments (`tupS`), the partial sums `LamT_i(n, C)` satisfy the
recursion `(R)` of v146 at `q = 1/Q` and are `Q^{−nC}·Φ_i(n, C)` (`LamT_eq`); with the coefficients
of the polynomial of a tuple (`coeff_nPoly`) this is `(T)` of v146 (`Tgen_eq`). Theorem 143 (a)
(`phiR_paths0`, `phiR_paths1`), the cut at the step `s` (`cut_sum`) and Lemma P120
(`lemmaP120_paths`) then give Observation M29 (a), (b) (`m29a`, `m29b`).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.Paths

open MockTheta.RS

variable {F : Type*} [Field F]

/-- `X_L(r, ρ) = 0` unless `L + ρ − r` is even. -/
lemma XX_odd (q : F) (k L : ℕ) (r ρ : ℤ) (h : ¬ (2 : ℤ) ∣ (L + ρ - r)) : XX q k L r ρ = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  have h1 : ((L : ℤ) + (ρ - r - 2 * (k + 1) * j)) % 2 = 1 := by
    rw [show (L : ℤ) + (ρ - r - 2 * (k + 1) * j) = (L + ρ - r) + 2 * (-((k + 1) * j)) by ring]
    generalize -((k + 1) * j) = z; omega
  have h2 : ((L : ℤ) + (-ρ - r - 2 * (k + 1) * j)) % 2 = 1 := by
    rw [show (L : ℤ) + (-ρ - r - 2 * (k + 1) * j) = (L + ρ - r) + 2 * (-ρ - (k + 1) * j) by ring]
    generalize -ρ - (k + 1) * j = z; omega
  rw [xxA, xxB, gbq_odd _ _ _ h1, gbq_odd _ _ _ h2]; ring

/-- The paths to the bottom (`b = 0`): `Σ_m Q^{−ms}·p(m, s + κ)` by the cut at `s` and (B). -/
theorem pathSum0 (t : F) (ht : t ≠ 0) (k : ℕ) (ℓ : ℤ) (s κ : ℕ) :
    ∑ m ∈ range (s + κ + 1), t ^ (-(2 * m * s : ℤ)) * pS t k ℓ 1 m (s + κ) =
      t ^ (-((s + 1).choose 2 : ℤ)) * ∑ ρ ∈ Icc 1 (k : ℤ),
        Ypath t k s ℓ ρ * (t ^ κ.choose 2 * Ypath t⁻¹ k κ 1 ρ) := by
  rw [sum_pS t ht]
  refine (wsum_congr _ fun g _ ↦ ?_).trans ((cut_sum t ht k ℓ 1 s κ).trans ?_)
  · split_ifs with h
    · rw [tE_bot h]; congr 1; push_cast; ring
    · rfl
  · congr 1
    exact sum_congr rfl fun ρ _ ↦ by rw [formB t ht]

/-- The paths to the top (`b = 1`): `Σ_m Q^{−ms}·p(m, s + κ)` by the cut at `s` and (B′). -/
theorem pathSum1 (t : F) (ht : t ≠ 0) (k : ℕ) (ℓ : ℤ) (s κ : ℕ) :
    ∑ m ∈ range (s + κ + 1), t ^ (-(2 * m * s : ℤ)) * pS t k ℓ k m (s + κ) =
      t ^ (-(s : ℤ) - ((s + 1).choose 2 : ℤ)) * ∑ ρ ∈ Icc 1 (k : ℤ),
        Ypath t k s ℓ ρ * (t ^ κ.choose 2 * Ypath t⁻¹ k κ 1 ((k : ℤ) + 1 - ρ)) := by
  rw [sum_pS t ht]
  have e : ∀ g : List Bool, g.length = s + κ → (if isP k ℓ k g then
      t ^ ((tW false 0 g : ℤ) - 2 * s * nU false g) else 0) =
      t ^ (-(s : ℤ)) * (if isP k ℓ k g then t ^ ((tW false 0 g : ℤ) - s * tE false g) else 0) := by
    intro g hg
    split_ifs with h
    · rw [← zpow_add₀ ht]
      rcases eq_or_ne g [] with rfl | hne
      · obtain rfl : s = 0 := by simp at hg; omega
        simp
      · have := tE_top h hne
        congr 1
        have h2 : (tE false g : ℤ) + 1 = 2 * nU false g := by exact_mod_cast this
        linear_combination (s : ℤ) * h2
    · rw [mul_zero]
  rw [wsum_congr _ e, wsum_mul_left, cut_sum t ht k ℓ k s κ, ← mul_assoc, ← zpow_add₀ ht]
  congr 1
  exact sum_congr rfl fun ρ _ ↦ by rw [formB' t ht]

lemma choose2_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, choose2_succ, ih, choose2_succ]; ring

lemma poch_inv (Q : F) (hQ : Q ≠ 0) (n : ℕ) :
    ((Q⁻¹ : F); Q⁻¹)_n = (-1) ^ n * Q ^ (-((n + 1).choose 2 : ℤ)) * (Q; Q)_n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ih, choose2_succ (n + 1), Nat.cast_add, neg_add,
      zpow_add₀ hQ, zpow_neg Q ((n + 1 : ℕ) : ℤ), zpow_natCast, inv_pow]
    field_simp
    ring

/-- The scalar of `(T)`: `(−1)ˢ(Q)_s(Q)_κ·[x^κ]·Q^{−m(s+κ)} = Q^{s(s+1)/2 − ms}`. -/
lemma T_scalar (Q : F) (hQ : Q ≠ 0) (s κ m : ℕ) (hP : (Q; Q)_(s + κ) ≠ 0) :
    (-1) ^ s * (Q; Q)_s * (Q; Q)_κ * ((((Q⁻¹ : F); Q⁻¹)_(s + κ))⁻¹ *
      (qChoose Q⁻¹ (s + κ) κ * (-Q⁻¹ ^ ((1 : ℤ) - m)) ^ κ * Q⁻¹ ^ κ.choose 2)) *
      Q ^ (-((m : ℤ) * ((s + κ : ℕ) : ℤ))) = Q ^ (s + 1).choose 2 * (Q ^ (m * s))⁻¹ := by
  have h3 := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) (show κ ≤ s + κ by omega)
  have h2 := qChoose_inv hQ (s + κ) κ (by omega)
  rw [show s + κ - κ = s by omega] at h2 h3
  rw [← h3] at hP
  have hC : qChoose Q (s + κ) κ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hP)
  have hk : (Q; Q)_κ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hP)
  have hs : (Q; Q)_s ≠ 0 := right_ne_zero_of_mul hP
  have h2' : qChoose Q⁻¹ (s + κ) κ = qChoose Q (s + κ) κ / Q ^ (κ * s) := by
    rw [← h2]; field_simp
  have hz : (Q⁻¹ : F) ^ ((1 : ℤ) - m) = Q ^ m * Q⁻¹ := by
    rw [inv_zpow', neg_sub, zpow_sub₀ hQ, zpow_natCast, zpow_one, div_eq_mul_inv]
  have hm : Q ^ (-((m : ℤ) * ((s + κ : ℕ) : ℤ))) = (Q ^ (m * (s + κ)))⁻¹ := by
    rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
  rw [poch_inv Q hQ, h2', ← h3, hz, hm, Nat.add_right_comm s κ 1, choose2_add, zpow_neg,
    zpow_natCast]
  field_simp
  rw [neg_pow (Q ^ m / Q), div_pow (Q ^ m) Q, div_pow (1 : F) Q, one_pow, ← pow_mul]
  field_simp
  ring
lemma ch2 (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose2_succ]; push_cast; linear_combination ih

lemma pS_big (t : F) (w a E : ℤ) (m N : ℕ) (h : N < m) : pS t w a E m N = 0 := by
  refine (wsum_congr N fun g hg ↦ ?_).trans (wsum_zero N)
  refine ite_eq_right_iff.2 fun h' ↦ ?_
  have := nU_le_length false g
  omega

end MockTheta.Paths

namespace MockTheta.V152


open MockTheta.ZS MockTheta.RS MockTheta.Paths

variable {K : Type*} [Field K]

/-! ## Iterated sums over the increments -/

/-- The sum of `f e` over the `e : ℕ → ℕ` with `e r < B` for `r < i` and `e r = 0` for `r ≥ i`,
as an iterated sum (the last increment outermost). -/
def tupS {M : Type*} [AddCommMonoid M] (B : ℕ) : ℕ → ((ℕ → ℕ) → M) → M
  | 0, f => f (fun _ ↦ 0)
  | i + 1, f => ∑ x ∈ range B, tupS B i (fun e ↦ f (Function.update e i x))

lemma tupS_mul_left (B i : ℕ) (c : K⸨X⸩) (f : (ℕ → ℕ) → K⸨X⸩) :
    tupS B i (fun e ↦ c * f e) = c * tupS B i f := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => simp only [tupS, ih, mul_sum]

lemma tupS_zero (B i : ℕ) : tupS B i (fun _ ↦ (0 : K⸨X⸩)) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tupS, ih]

lemma tupS_add (B i : ℕ) (f f' : (ℕ → ℕ) → K⸨X⸩) :
    tupS B i (fun e ↦ f e + f' e) = tupS B i f + tupS B i f' := by
  induction i generalizing f f' with
  | zero => rfl
  | succ i ih => simp only [tupS, ih, sum_add_distrib]

lemma tupS_sum {ι : Type*} (s : Finset ι) (B i : ℕ) (f : ι → (ℕ → ℕ) → K⸨X⸩) :
    tupS B i (fun e ↦ ∑ j ∈ s, f j e) = ∑ j ∈ s, tupS B i (f j) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [tupS]
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ ih _

lemma tupS_congr (B i : ℕ) {f f' : (ℕ → ℕ) → K⸨X⸩} (h : ∀ e, f e = f' e) :
    tupS B i f = tupS B i f' := by
  rw [show f = f' from funext h]

/-- `extD` for tuples of any length. -/
def extDn {n : ℕ} (d : Fin n → ℕ) (r : ℕ) : ℕ := if h : r < n then d ⟨r, h⟩ else 0

lemma extDn_snoc {n : ℕ} (d : Fin n → ℕ) (x : ℕ) :
    extDn (Fin.snoc d x : Fin (n + 1) → ℕ) = Function.update (extDn d) n x := by
  funext r
  rcases lt_trichotomy r n with h | rfl | h
  · rw [Function.update_of_ne (by omega), extDn, extDn, dite_eq_left (by omega), dite_eq_left h]
    simp [Fin.snoc, h]
  · simp [extDn, Fin.snoc]
  · rw [Function.update_of_ne (by omega), extDn, extDn, dite_eq_right (by omega),
      dite_eq_right (by omega)]

lemma sum_piFinset_tupS (B n : ℕ) (f : (ℕ → ℕ) → K⸨X⸩) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n ↦ range B), f (extDn d) = tupS B n f := by
  induction n generalizing f with
  | zero =>
    rw [tupS, Fintype.piFinset_of_isEmpty, sum_unique_nonempty _ _ univ_nonempty]
    congr 1
  | succ n ih =>
    have e : ∑ d ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ range B), f (extDn d) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ range B) ×ˢ range B,
          f (Function.update (extDn p.1) n p.2) := by
      refine (sum_nbij' (fun d ↦ (Fin.init d, d (Fin.last n))) (fun p ↦ Fin.snoc p.1 p.2)
        ?_ ?_ ?_ ?_ ?_)
      · intro d hd
        simp only [Fintype.mem_piFinset, mem_product] at hd ⊢
        exact ⟨fun i ↦ hd _, hd _⟩
      · intro p hp
        simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hp.2
        · simpa using hp.1 j
      · intro d _; simp
      · intro p _; simp
      · intro d _
        rw [← extDn_snoc]; simp
    rw [e, sum_product, sum_comm]
    simp only [tupS]
    exact sum_congr rfl fun x _ ↦ ih (fun e ↦ f (Function.update e n x))

/-! ## The partial sums of the tuples -/

/-- `n_i = d₀ + ⋯ + d_{i−1}`; `nN e i = nS e (i + 1)`. -/
def nS (e : ℕ → ℕ) (i : ℕ) : ℕ := ∑ r ∈ range i, e r

/-- `c_i = Σ_{r<i} (2n_{r+1} + χ_{r+1}) − b·i`; `cN ℓ b e i = cS ℓ b e (i + 1)`. -/
def cS (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ r ∈ range i, (2 * (nS e (r + 1) : ℤ) + chiR ℓ r) - b * (i : ℤ)

/-- The factors of the first `i` increments of a tuple (at `q = 1/Q`); `constH = wt (K + 1)`. -/
noncomputable def wt (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) : K⸨X⸩ :=
  ∏ r ∈ range i, (qi ^ (nS e (r + 1) ^ 2 + (1 - b) * nS e (r + 1)) *
    gaussQi ((e r : ℤ) + cS ℓ b e r) (e r))

lemma nN_eq (e : ℕ → ℕ) (i : ℕ) : nN e i = nS e (i + 1) := rfl

lemma cN_eq (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) : cN ℓ b e i = cS ℓ b e (i + 1) := by
  rw [cN, cS]; push_cast; rfl

lemma gaussQi_self (a : ℕ) : gaussQi (K := K) (a : ℤ) a = 1 := by
  rw [gaussQi, ite_eq_left (by positivity), Int.toNat_natCast, qChoose_self]

lemma constH_eq (ℓ b K' : ℕ) (e : ℕ → ℕ) : constH (K := K) ℓ b K' e = wt ℓ b e (K' + 1) := by
  rw [constH, wt, prod_mul_distrib, prod_range_succ' (fun r ↦ gaussQi _ _)]
  simp only [cS, range_zero, sum_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero,
    gaussQi_self, mul_one, nN_eq, cN_eq]

lemma nS_update (e : ℕ → ℕ) (i x r : ℕ) (hr : r ≤ i) : nS (Function.update e i x) r = nS e r :=
  sum_congr rfl fun j hj ↦ Function.update_of_ne (by rw [mem_range] at hj; omega) _ _

lemma nS_update_succ (e : ℕ → ℕ) (i x : ℕ) : nS (Function.update e i x) (i + 1) = nS e i + x := by
  rw [nS, sum_range_succ, ← nS, nS_update _ _ _ _ le_rfl, Function.update_self]

lemma cS_update (ℓ b : ℕ) (e : ℕ → ℕ) (i x r : ℕ) (hr : r ≤ i) :
    cS ℓ b (Function.update e i x) r = cS ℓ b e r := by
  rw [cS, cS]; congr 1
  exact sum_congr rfl fun j hj ↦ by rw [nS_update _ _ _ _ (by rw [mem_range] at hj; omega)]

lemma cS_succ (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) :
    cS ℓ b e (i + 1) = cS ℓ b e i + 2 * nS e (i + 1) + chiR ℓ i - b := by
  rw [cS, cS, sum_range_succ]; push_cast; ring

lemma wt_update (ℓ b : ℕ) (e : ℕ → ℕ) (i x r : ℕ) (hr : r ≤ i) :
    wt (K := K) ℓ b (Function.update e i x) r = wt ℓ b e r := by
  rw [wt, wt]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [nS_update _ _ _ _ (by omega), cS_update _ _ _ _ _ _ (by omega),
    Function.update_of_ne (by omega)]

lemma wt_succ (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) :
    wt (K := K) ℓ b e (i + 1) = wt ℓ b e i * (qi ^ (nS e (i + 1) ^ 2 + (1 - b) * nS e (i + 1)) *
      gaussQi ((e i : ℤ) + cS ℓ b e i) (e i)) := by
  rw [wt, prod_range_succ, ← wt]

/-- The partial sums `Σ_{tuples with n_i = n, c_i = C}` of the factors (at `q = 1/Q`). -/
noncomputable def LamT (B ℓ b i n : ℕ) (C : ℤ) : K⸨X⸩ :=
  tupS B i (fun e ↦ if nS e i = n ∧ cS ℓ b e i = C then wt ℓ b e i else 0)

lemma chiR_eq (ℓ i : ℕ) : chiR ℓ i = (chi ℓ i : ℤ) := by
  unfold chiR chi; split_ifs <;> simp

lemma qi_eq : (qi : K⸨X⸩) = ((sL : K⸨X⸩) ^ 2)⁻¹ := rfl

lemma sL2_ne_zero : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero _ sL_ne_zero

/-- `[a + C; a]` at `1/Q` is `Q^{−aC}[a + C; a]` at `Q`. -/
lemma gaussQi_eq (C : ℤ) (a : ℕ) (hC : 0 ≤ C) :
    gaussQi (K := K) ((a : ℤ) + C) a =
      ((sL : K⸨X⸩) ^ 2) ^ (-(a * C)) * gG ((sL : K⸨X⸩) ^ 2) C.toNat a := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, C = c := ⟨C.toNat, by omega⟩
  rw [gaussQi, ite_eq_left (by positivity), gG, ite_eq_right (by omega), Int.toNat_natCast,
    Int.toNat_natCast,
    show ((a : ℤ) + c).toNat = c + a by omega, qi_eq,
    ← qChoose_inv sL2_ne_zero (c + a) a (by omega), show c + a - a = c by omega]
  rw [mul_left_comm, ← zpow_natCast ((sL : K⸨X⸩) ^ 2) (a * c), ← zpow_add₀ sL2_ne_zero]
  push_cast; simp

lemma gaussQi_neg (C : ℤ) (a : ℕ) (hC : C < 0) : gaussQi (K := K) ((a : ℤ) + C) a = 0 := by
  rw [gaussQi]
  split_ifs with h
  · exact qChoose_eq_zero_of_lt (by omega)
  · rfl

/-- **The tuples satisfy `(R)`**: `LamT_i(n, C) = Q^{−nC}·Φ_i(n, C)` for `n < B`. -/
theorem LamT_eq (B ℓ b : ℕ) (hb : b ≤ 1) (i : ℕ) : ∀ (n : ℕ), n < B → ∀ C : ℤ,
    LamT (K := K) B ℓ b i n C =
      ((sL : K⸨X⸩) ^ 2) ^ (-(n * C)) * PhiR ((sL : K⸨X⸩) ^ 2) ℓ b i n C := by
  induction i with
  | zero =>
    intro n _ C
    simp only [LamT, tupS, nS, cS, range_zero, sum_empty, CharP.cast_eq_zero, mul_zero,
      sub_zero, wt, prod_empty, PhiR]
    by_cases h : n = 0 ∧ C = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right_iff.2 fun h' ↦ absurd ⟨h'.1.symm, h'.2.symm⟩ h,
        ite_eq_right_iff.2 fun h' ↦ absurd h' h, mul_zero]
  | succ i ih =>
    intro n' hn' C'
    set C : ℤ := C' - 2 * n' - chi ℓ i + b with hCdef
    have step : ∀ x : ℕ, tupS B i (fun e ↦ if nS (Function.update e i x) (i + 1) = n' ∧
        cS ℓ b (Function.update e i x) (i + 1) = C' then
          wt (K := K) ℓ b (Function.update e i x) (i + 1) else 0) =
        if x ≤ n' then (qi ^ (n' ^ 2 + (1 - b) * n') * gaussQi ((x : ℤ) + C) x) *
          LamT B ℓ b i (n' - x) C else 0 := by
      intro x
      split_ifs with hx
      · rw [LamT, ← tupS_mul_left]
        refine tupS_congr B i fun e ↦ ?_
        rw [nS_update_succ, cS_succ, nS_update_succ, cS_update _ _ _ _ _ _ le_rfl, wt_succ,
          wt_update _ _ _ _ _ _ le_rfl, nS_update_succ, Function.update_self,
          cS_update _ _ _ _ _ _ le_rfl, chiR_eq]
        by_cases h : nS e i = n' - x ∧ cS ℓ b e i = C
        · rw [ite_eq_left (by constructor <;> omega), ite_eq_left h,
            show nS e i + x = n' by omega, h.2]
          ring
        · rw [ite_eq_right (by intro h'; exact h ⟨by omega, by omega⟩), ite_eq_right h, mul_zero]
      · refine (tupS_congr B i fun e ↦ ?_).trans (tupS_zero B i)
        rw [nS_update_succ, ite_eq_right (by omega)]
    rw [LamT, tupS]
    simp only [step]
    rw [← sum_range_add_sum_Ico _ (show n' + 1 ≤ B by omega),
      sum_eq_zero (s := Ico (n' + 1) B) fun x hx ↦ by
        rw [mem_Ico] at hx; rw [ite_eq_right (by omega)],
      add_zero, sum_congr rfl fun x hx ↦ ite_eq_left (by rw [mem_range] at hx; omega),
      ← sum_range_reflect, PhiR]
    rw [← hCdef]
    split_ifs with hC
    · rw [mul_zero]
      refine sum_eq_zero fun n hn ↦ ?_
      rw [gaussQi_neg _ _ hC, mul_zero, zero_mul]
    · push Not at hC
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_
      rw [mem_range] at hn
      rw [show n' + 1 - 1 - n = n' - n by omega, show n' - (n' - n) = n by omega, ih n (by omega),
        gaussQi_eq C (n' - n) hC, Nat.cast_sub (by omega : n ≤ n')]
      have hQ := sL2_ne_zero (K := K)
      have hN2 : ((n' ^ 2 - n' + chi ℓ i * n' : ℕ) : ℤ) = (n' : ℤ) ^ 2 - n' + chi ℓ i * n' := by
        have : n' ≤ n' ^ 2 := by nlinarith
        push_cast [Nat.cast_sub this]; ring
      have hN1 : ((n' ^ 2 + (1 - b) * n' : ℕ) : ℤ) = (n' : ℤ) ^ 2 + n' - b * n' := by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> push_cast <;> ring
      have key : (qi : K⸨X⸩) ^ (n' ^ 2 + (1 - b) * n') *
          ((sL : K⸨X⸩) ^ 2) ^ (-(((n' : ℤ) - n) * C)) *
          ((sL : K⸨X⸩) ^ 2) ^ (-(n * C)) = ((sL : K⸨X⸩) ^ 2) ^ (-(n' * C')) *
          ((sL : K⸨X⸩) ^ 2) ^ (n' ^ 2 - n' + chi ℓ i * n') := by
        rw [qi_eq, inv_pow, ← zpow_natCast, ← zpow_natCast _ (n' ^ 2 - n' + _), ← zpow_neg,
          ← zpow_add₀ hQ, ← zpow_add₀ hQ, ← zpow_add₀ hQ, hN1, hN2, hCdef]
        congr 1; ring
      linear_combination (gG ((sL : K⸨X⸩) ^ 2) C.toNat ((n' : ℤ) - n) *
        PhiR ((sL : K⸨X⸩) ^ 2) ℓ b i n C) * key

/-! ## The coefficients of the polynomial of a tuple -/

lemma qi_ne_zero : (qi : K⸨X⸩) ≠ 0 := inv_ne_zero sL2_ne_zero

lemma Qt_eq2 : (Qt : K⸨X⸩) = (sL : K⸨X⸩) ^ 2 := by rw [Qt, sL, map_pow]

/-- The q-binomial theorem for `Π_{t<c}(1 − q^{t+1−m}x)` at `q = 1/Q`. -/
lemma prod_qi_eq (c m : ℕ) :
    ∏ t ∈ range c, (1 - LaurentPolynomial.C (qi (K := K) ^ ((t : ℤ) + 1 - m)) *
      LaurentPolynomial.T 1) =
      ∑ j ∈ range (c + 1), LaurentPolynomial.C (qChoose qi c j * (-qi ^ ((1 : ℤ) - m)) ^ j *
        qi ^ j.choose 2) * LaurentPolynomial.T (j : ℤ) := by
  have h := qPochhammer_eq_sum_qChoose (a := LaurentPolynomial.C (qi (K := K) ^ ((1 : ℤ) - m)) *
    LaurentPolynomial.T 1) (q := LaurentPolynomial.C qi) (n := c)
  rw [qPochhammer] at h
  refine ((prod_congr rfl fun t _ ↦ ?_).trans h).trans (sum_congr rfl fun j _ ↦ ?_)
  · rw [mul_right_comm, ← map_pow, ← map_mul, ← zpow_natCast, ← zpow_add₀ qi_ne_zero]
    congr 4; ring
  · rw [show ∀ x : K⸨X⸩, -(LaurentPolynomial.C x * LaurentPolynomial.T 1) =
        LaurentPolynomial.C (-x) * LaurentPolynomial.T 1 from
        fun x ↦ by
          rw [map_neg]; exact (neg_mul (LaurentPolynomial.C x) (LaurentPolynomial.T 1)).symm,
      mul_pow, ← map_pow, LaurentPolynomial.T_pow, ← map_pow,
      ← map_qChoose, map_mul, map_mul, mul_one]
    ring

lemma coeff_sum_CT (c : ℕ) (b : ℕ → K⸨X⸩) (κ : ℕ) :
    (∑ j ∈ range (c + 1), LaurentPolynomial.C (b j) * LaurentPolynomial.T (j : ℤ)).coeff κ =
      if κ ≤ c then b κ else 0 := by
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.cast_inj]
  rw [sum_ite_eq']; simp only [mem_range, Nat.lt_succ_iff]

/-- The coefficient of `x^κ` in `[n − m + c; n − m]_q` at `q = 1/Q`. -/
lemma coeff_nPoly (c m κ : ℕ) : (nPoly (K := K) (c : ℤ) m).coeff (κ : ℤ) =
    ((qi (K := K); qi)_c)⁻¹ * (qChoose qi c κ * (-qi ^ ((1 : ℤ) - m)) ^ κ * qi ^ κ.choose 2) := by
  rw [nPoly, ite_eq_left (by positivity), Int.toNat_natCast, prod_qi_eq, coeff_C_mul',
    coeff_sum_CT]
  split_ifs with h
  · rfl
  · rw [qChoose_eq_zero_of_lt (by omega)]; simp

/-! ## `Tgen` as a finite sum -/

lemma cS_ge (ℓ b : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (i : ℕ) : 2 * (nS e i : ℤ) - i ≤ cS ℓ b e i := by
  induction i with
  | zero => simp [nS, cS]
  | succ i ih =>
    rw [cS_succ]
    have h1 : 0 ≤ chiR ℓ i := by unfold chiR; split_ifs <;> norm_num
    have h2 : nS e (i + 1) = nS e i + e i := by rw [nS, sum_range_succ, ← nS]
    have h3 : (b : ℤ) ≤ 1 := by exact_mod_cast hb
    push_cast [h2] at ih ⊢
    omega

/-- `T[c, κ] = Σ_m [x^κ](polynomial)·Λ_{k−1}(m, c)`. -/
theorem Tgen_eq (ℓ b K' : ℕ) (hb : b ≤ 1) (c κ : ℕ) :
    Tgen (K := K) ℓ b K' c κ = ∑ m ∈ range (c + K' + 2),
      (nPoly (K := K) (c : ℤ) m).coeff (κ : ℤ) * LamT (c + K' + 2) ℓ b (K' + 1) m c := by
  set B := c + K' + 2 with hB
  have hbound : ∀ e : ℕ → ℕ, cS ℓ b e (K' + 1) = c → nS e (K' + 1) < B := by
    intro e he; have := cS_ge ℓ b hb e (K' + 1); omega
  rw [Tgen]
  refine (tsum_subtype {d : Fin (K' + 1) → ℕ | cN ℓ b (extD d) K' = c}
    (fun d ↦ (polF (K := K) ℓ b K' (extD d)).coeff κ)).trans ?_
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ ↦ range B) ?_]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    refine (sum_piFinset_tupS B (K' + 1) (fun e ↦ if cN ℓ b e K' = c then
      (polF (K := K) ℓ b K' e).coeff κ else 0)).trans ?_
    simp only [LamT, ← tupS_mul_left, ← tupS_sum]
    refine tupS_congr B (K' + 1) fun e ↦ ?_
    rw [cN_eq]
    by_cases h : cS ℓ b e (K' + 1) = c
    · simp only [h, and_true, ↓reduceIte, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_range.2 (hbound e h)), polF, coeff_C_mul', cN_eq, h,
        nN_eq, constH_eq, mul_comm]
    · simp only [h, and_false, ↓reduceIte, mul_zero, sum_const_zero]
  · intro d hd
    rw [Set.indicator_of_notMem]
    intro hmem
    apply hd
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have h1 := le_nN d i
    have h2 := hbound (extD d) (by rw [← cN_eq]; exact hmem)
    rw [← nN_eq] at h2
    omega

/-! ## `(T)` of v146 and Observation M29 -/

/-- **`(T)` of v146**:
`(−1)ˢ(Q)_s(Q)_κ·T[s + κ, κ] = Q^{s(s+1)/2}·Σ_m Q^{−ms}·Φ_{k−1}(m, s + κ)`. -/
theorem T_eq (ℓ b K' : ℕ) (hb : b ≤ 1) (s κ : ℕ) :
    (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
      HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ b K' ((s : ℤ) + κ) κ =
    ((sL : K⸨X⸩) ^ 2) ^ (s + 1).choose 2 * ∑ m ∈ range (s + κ + K' + 2),
      (((sL : K⸨X⸩) ^ 2) ^ (m * s))⁻¹ *
        PhiR ((sL : K⸨X⸩) ^ 2) ℓ b (K' + 1) m ((s + κ : ℕ) : ℤ) := by
  have hT := Tgen_eq (K := K) ℓ b K' hb (s + κ) κ
  rw [show ((s : ℤ) + κ) = ((s + κ : ℕ) : ℤ) by push_cast; rfl, hT, map_poch, map_poch, Qt_eq2,
    mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [LamT_eq _ _ _ hb _ m (mem_range.1 hm), coeff_nPoly, qi_eq]
  have hP : ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_(s + κ) ≠ 0 := by
    rw [← Qt_eq2]; exact (isBase_Qt (K := K)).poch_ne_zero _
  linear_combination (PhiR ((sL : K⸨X⸩) ^ 2) ℓ b (K' + 1) m ((s + κ : ℕ) : ℤ)) *
    T_scalar _ sL2_ne_zero s κ m hP

lemma inv_sq_pow (m s : ℕ) :
    (((sL : K⸨X⸩) ^ 2) ^ (m * s))⁻¹ = (sL : K⸨X⸩) ^ (-(2 * m * s : ℤ)) := by
  rw [← pow_mul, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring

lemma Xq_eq (k L : ℕ) (r ρ : ℤ) : Xq (K := K) k L r ρ = XX ((sL : K⸨X⸩) ^ 2) k L r ρ := by
  rw [← Qt_eq2]; rfl

lemma Xt_eq (k L : ℕ) (r ρ : ℤ) : Xt (K := K) k L r ρ = XX ((sL : K⸨X⸩)⁻¹ ^ 2) k L r ρ := by
  rw [inv_pow, ← Qt_eq2]; rfl

/-- **Theorem 143 (b) of v146 for `F₁`, that is Observation M29 (a) of v143**:
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ)`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`, all `s, κ ≥ 0`.
`T_ℓ[s, κ]` is the grouped coefficient `Tgen ℓ 0 K' (s + κ) κ` of the tuples of the rule (the
statement `M29a` of `Theorem141c.lean`); the sum over all `ρ` in `[1, k]` (the terms of the other
parity are `0`). Proof as in the text: `(T)` (`T_eq`), Theorem 143 (a) (`phiR_paths0`), the cut
(`cut_sum`) and the forms (F), (B) of Lemma P120.

[formalises: v146 Theorem 143 (b, F₁)]
[formalises: v143 Observation M29 (a)] -/
theorem m29a (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) : M29a K K' ℓ := by
  intro s κ
  have hs := sL_ne_zero (K := K)
  have haI : aI ℓ (K' + 1) = ℓ := by unfold aI; omega
  rw [T_eq ℓ 0 K' (by norm_num) s κ]
  have hsum : ∑ m ∈ range (s + κ + K' + 2), (((sL : K⸨X⸩) ^ 2) ^ (m * s))⁻¹ *
      PhiR ((sL : K⸨X⸩) ^ 2) ℓ 0 (K' + 1) m ((s + κ : ℕ) : ℤ) =
      sL ^ (((ℓ : ℤ) - 1 - ((s + κ : ℕ) : ℤ)) / 2) * ∑ m ∈ range (s + κ + 1),
        sL ^ (-(2 * m * s : ℤ)) * pS sL ((K' + 1 + 1 : ℕ) : ℤ) ℓ 1 m (s + κ) := by
    rw [mul_sum, ← sum_subset (range_subset_range.2 (by omega : s + κ + 1 ≤ s + κ + K' + 2))
      (fun m _ hm' ↦ ?_)]
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [phiR_paths0 sL hs ℓ hℓ (K' + 1) m (s + κ), haI, inv_sq_pow]
      push_cast; ring
    · rw [mem_range] at hm'
      rw [phiR_paths0 sL hs ℓ hℓ (K' + 1) m (s + κ), pS_big _ _ _ _ _ _ (by omega), mul_zero,
        mul_zero]
  rw [hsum, pathSum0 sL hs (K' + 1 + 1) ℓ s κ,
    show Icc (1 : ℤ) ((K' + 1 + 1 : ℕ) : ℤ) = Icc 1 ((K' : ℤ) + 2) by push_cast; ring_nf,
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [mem_Icc] at hρ
  rw [lemmaP120_paths sL hs (K' + 1 + 1) s ℓ ρ (by positivity) (by push_cast; omega) hρ.1
      (by push_cast; omega),
    lemmaP120_paths sL⁻¹ (inv_ne_zero hs) (K' + 1 + 1) κ 1 ρ (by norm_num) (by push_cast; omega)
      hρ.1 (by push_cast; omega), Xq_eq, Xt_eq]
  by_cases h1 : (2 : ℤ) ∣ (s : ℤ) + ρ - ℓ
  · by_cases h2 : (2 : ℤ) ∣ (κ : ℤ) + ρ - 1
    · obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      obtain ⟨p1, hp1⟩ := Int.even_mul_succ_self (s : ℤ)
      obtain ⟨p2, hp2⟩ := Int.even_mul_succ_self (κ : ℤ)
      obtain ⟨p3, hp3⟩ := Int.even_mul_succ_self ((ℓ : ℤ) - 1)
      have hdvd : (2 : ℤ) ∣ (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) :=
        ⟨p1 + p2 + p3 - u - 3 * v + 3 * ρ + ℓ - ℓ * ρ - 3, by
          linear_combination hp1 + hp2 + hp3 - hu - 3 * hv⟩
      have hE := Int.mul_ediv_cancel' hdvd
      have ha := Int.mul_ediv_cancel' (Int.even_mul_succ_self ((ℓ : ℤ) - ρ)).two_dvd
      have hb := Int.mul_ediv_cancel' (Int.even_mul_succ_self (1 - ρ)).two_dvd
      have he : 2 * (((ℓ : ℤ) - 1 - ((s : ℤ) + κ)) / 2) = (ℓ : ℤ) - 1 - ((s : ℤ) + κ) := by omega
      have hCs := ch2 (s + 1)
      have hCk := ch2 κ
      have key : ((sL : K⸨X⸩) ^ 2) ^ (s + 1).choose 2 *
          sL ^ (((ℓ : ℤ) - 1 - ((s + κ : ℕ) : ℤ)) / 2) * sL ^ (-((s + 1).choose 2 : ℤ)) *
          sL ^ (((ℓ : ℤ) - ρ) * ((ℓ : ℤ) - ρ + 1) / 2) * sL ^ κ.choose 2 *
          sL⁻¹ ^ ((1 - ρ) * (1 - ρ + 1) / 2) =
          sL ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) := by
        rw [inv_zpow', ← pow_mul, ← zpow_natCast, ← zpow_natCast sL (κ.choose 2),
          ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs]
        congr 1
        apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
        push_cast at hCs ⊢
        linear_combination hCs + he + ha + hCk - hb - hE
      linear_combination (XX ((sL : K⸨X⸩) ^ 2) (K' + 1 + 1) s ℓ ρ *
        XX (sL⁻¹ ^ 2) (K' + 1 + 1) κ 1 ρ) * key
    · rw [XX_odd _ _ _ _ _ h2]; ring
  · rw [XX_odd _ _ _ _ _ h1]; ring

/-- **Theorem 143 (b) of v146 for `F₃`, that is Observation M29 (b) of v143**, for the grouped
coefficients `Tgen ℓ 1`: `(−1)ˢ(Q)_s(Q)_κ·Tgen(s + κ, κ) = Σ_ρ Q^{E}·X_s(ℓ, ρ)·X̃_κ(1, k + 1 − ρ)`,
`E = (s² + κ² + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k²)/4`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`, all `s, κ ≥ 0`.
The statement `M29b` of `Theorem141cA.lean`, for `Tgen ℓ 1 K' (s + κ) κ`, which is
`−Q^{κ+1}T³_ℓ[s, κ + 1]` (checked numerically, not proved): so this is the text's statement at
`κ + 1`, multiplied by `Q^{κ+1}`, with `T³` replaced by the grouped coefficients of the tuples.
Proof as in the text: `(T)` (`T_eq`), Theorem 143 (a) (`phiR_paths1`), the cut (`cut_sum`) and the
forms (F), (B′) of Lemma P120.

[formalises: v146 Theorem 143 (b, F₃ for the grouped coefficients Tgen ℓ 1)]
[formalises: v143 Observation M29 (b, for the grouped coefficients Tgen ℓ 1)] -/
theorem m29b (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) : M29b K K' ℓ := by
  intro s κ
  have hs := sL_ne_zero (K := K)
  have haI : aI ℓ (K' + 1) = ℓ := by unfold aI; omega
  rw [T_eq ℓ 1 K' le_rfl s κ]
  have hsum : ∑ m ∈ range (s + κ + K' + 2), (((sL : K⸨X⸩) ^ 2) ^ (m * s))⁻¹ *
      PhiR ((sL : K⸨X⸩) ^ 2) ℓ 1 (K' + 1) m ((s + κ : ℕ) : ℤ) =
      sL ^ (((s : ℤ) + κ - ((K' : ℤ) + 1 + 1 - ℓ)) / 2) * ∑ m ∈ range (s + κ + 1),
        sL ^ (-(2 * m * s : ℤ)) *
          pS sL ((K' + 1 + 1 : ℕ) : ℤ) ℓ ((K' + 1 + 1 : ℕ) : ℤ) m (s + κ) := by
    rw [mul_sum, ← sum_subset (range_subset_range.2 (by omega : s + κ + 1 ≤ s + κ + K' + 2))
      (fun m _ hm' ↦ ?_)]
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [phiR_paths1 sL hs ℓ hℓ (K' + 1) m (s + κ), haI, inv_sq_pow]
      push_cast; ring
    · rw [mem_range] at hm'
      rw [phiR_paths1 sL hs ℓ hℓ (K' + 1) m (s + κ), pS_big _ _ _ _ _ _ (by omega), mul_zero,
        mul_zero]
  rw [hsum, pathSum1 sL hs (K' + 1 + 1) ℓ s κ,
    show Icc (1 : ℤ) ((K' + 1 + 1 : ℕ) : ℤ) = Icc 1 ((K' : ℤ) + 2) by push_cast; ring_nf,
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [mem_Icc] at hρ
  rw [lemmaP120_paths sL hs (K' + 1 + 1) s ℓ ρ (by positivity) (by push_cast; omega) hρ.1
      (by push_cast; omega),
    lemmaP120_paths sL⁻¹ (inv_ne_zero hs) (K' + 1 + 1) κ 1 _ (by norm_num) (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega), Xq_eq, Xt_eq,
    show ((K' + 1 + 1 : ℕ) : ℤ) + 1 - ρ = (K' : ℤ) + 2 + 1 - ρ by push_cast; ring]
  by_cases h1 : (2 : ℤ) ∣ (s : ℤ) + ρ - ℓ
  · by_cases h2 : (2 : ℤ) ∣ (κ : ℤ) + ((K' : ℤ) + 2 + 1 - ρ) - 1
    · obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      obtain ⟨p1, hp1⟩ := Int.even_mul_succ_self (s : ℤ)
      obtain ⟨p2, hp2⟩ := Int.even_mul_succ_self (κ : ℤ)
      obtain ⟨p3, hp3⟩ := Int.even_mul_succ_self (ℓ : ℤ)
      obtain ⟨p4, hp4⟩ := Int.even_mul_succ_self ((K' : ℤ) + 2)
      have hdvd : (2 : ℤ) ∣ (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + (ℓ : ℤ) ^ 2 + 2 * ℓ - 2 * ℓ * ρ +
          2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 :=
        ⟨p1 + p2 + p3 - p4 - u - v + (K' + 2) - ℓ * ρ + (K' + 1) * ρ, by
          linear_combination hp1 + hp2 + hp3 - hp4 - hu - hv⟩
      have hE := Int.mul_ediv_cancel' hdvd
      have ha := Int.mul_ediv_cancel' (Int.even_mul_succ_self ((ℓ : ℤ) - ρ)).two_dvd
      have hb := Int.mul_ediv_cancel'
        (Int.even_mul_succ_self (1 - ((K' : ℤ) + 2 + 1 - ρ))).two_dvd
      have he : 2 * (((s : ℤ) + κ - ((K' : ℤ) + 1 + 1 - ℓ)) / 2) =
          (s : ℤ) + κ - ((K' : ℤ) + 1 + 1 - ℓ) := by omega
      have hCs := ch2 (s + 1)
      have hCk := ch2 κ
      have key : ((sL : K⸨X⸩) ^ 2) ^ (s + 1).choose 2 *
          sL ^ (((s : ℤ) + κ - ((K' : ℤ) + 1 + 1 - ℓ)) / 2) *
          sL ^ (-(s : ℤ) - ((s + 1).choose 2 : ℤ)) *
          sL ^ (((ℓ : ℤ) - ρ) * ((ℓ : ℤ) - ρ + 1) / 2) * sL ^ κ.choose 2 *
          sL⁻¹ ^ ((1 - ((K' : ℤ) + 2 + 1 - ρ)) * (1 - ((K' : ℤ) + 2 + 1 - ρ) + 1) / 2) =
          sL ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + (ℓ : ℤ) ^ 2 + 2 * ℓ - 2 * ℓ * ρ +
            2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2) / 2) := by
        rw [inv_zpow', ← pow_mul, ← zpow_natCast, ← zpow_natCast sL (κ.choose 2),
          ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs]
        congr 1
        apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
        push_cast at hCs ⊢
        linear_combination hCs + he + ha + hCk - hb - hE
      linear_combination (XX ((sL : K⸨X⸩) ^ 2) (K' + 1 + 1) s ℓ ρ *
        XX (sL⁻¹ ^ 2) (K' + 1 + 1) κ 1 ((K' : ℤ) + 2 + 1 - ρ)) * key
    · rw [XX_odd _ _ _ _ _ h2]; ring
  · rw [XX_odd _ _ _ _ _ h1]; ring

/-- **Theorem 143 (a)** (v146): `Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2}` over the paths `g` of
`N` steps in `[1, k]` from `ℓ` to `1` with `n(g) = m`, and `Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2}`
over those from `ℓ` to `k`.

Scope: over any field, `Q = t²` with `t ≠ 0`; `k = K' + 2`, `1 ≤ ℓ ≤ k`, all `m, N`. `Φ_{k−1}` is
`PhiR`, defined by the recursion `(R)` of the text; that the tuple sums of the rule satisfy `(R)` is
`LamT_eq` (for the factors at `q = 1/Q`: `LamT = Q^{−nC}·Φ`). `W(g)` is `tW false 0 g`, `n(g)` is
`nU false g`, the path sum is `pS`; `Q^{x/4}` is `t^{x/2}` with the division of `ℤ` (exact
where the path sum is not `0`). The general step `(P_i)` is `phiR_paths0`, `phiR_paths1`.

[formalises: v146 Theorem 143 (a)] -/
theorem theorem143_a {F : Type*} [Field F] (t : F) (ht : t ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ K' + 2) (m N : ℕ) :
    PhiR (t ^ 2) ℓ 0 (K' + 1) m N =
      t ^ (((ℓ : ℤ) - 1 - N) / 2) * pS t ((K' + 2 : ℕ) : ℤ) ℓ 1 m N ∧
    PhiR (t ^ 2) ℓ 1 (K' + 1) m N =
      t ^ (((N : ℤ) - ((K' + 2 : ℕ) - ℓ)) / 2) *
        pS t ((K' + 2 : ℕ) : ℤ) ℓ ((K' + 2 : ℕ) : ℤ) m N := by
  have haI : aI ℓ (K' + 1) = ℓ := by unfold aI; omega
  refine ⟨?_, ?_⟩
  · rw [phiR_paths0 t ht ℓ hℓ1 (K' + 1) m N, haI]; push_cast; ring_nf
  · rw [phiR_paths1 t ht ℓ hℓ1 (K' + 1) m N, haI]; push_cast; ring_nf

/-- The rules of `B_α` collapse, over any field (Corollary 21 (a) of v144, the half for `B_α`). -/
theorem corollary21_a_B (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (r : ℕ) :
    ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ :=
  (theorem141_c_B K' ℓ hℓ1 hℓ (m29a K' ℓ hℓ1 hℓ)).2.1 r

/-- **Corollary 21 (a)** (v144): for every component the rule collapses with the matrix `C`:
`rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r]` and `rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]`.

Scope: in `K((s))`, `Q = s²`, over a field `K` with `2 ≠ 0` (used only for `A_α`, for the
convergence of `𝔐³_ρ[φ_α]`; `corollary21_a_B` is the half for `B_α` over any field); `k = K' + 2`,
`1 ≤ ℓ ≤ k`, every `r` and every `α = 2n + 1`. Theorem 141 (c) of v145 (`theorem141_c_B`,
`theorem141_c_A`) with Theorem 143 (b) of v146 (`m29a`, `m29b`); `𝔐³_ρ[φ_α]` in the form `frakM3`
of Theorem 148, so Lemma P118 of v144 is not used. The weights are the `ψ_r`, `φ_α` at `q = 1/Q`.

[formalises: v144 Corollary 21 (a)] -/
theorem corollary21_a (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ :=
  ⟨corollary21_a_B K' ℓ hℓ1 hℓ, theorem141_c_A h2 K' ℓ hℓ1 hℓ (m29b K' ℓ hℓ1 hℓ)⟩

/-- **Corollary 23 (a)** (v146), the parts for `R_{k,ℓ}` and the rules of `B_α` and `A_α`:
`R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ`, `rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r]`,
`rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]`.

Scope: as `corollary21_a` (`K` a field with `2 ≠ 0`, used for `A_α`; `k = K' + 2`, `1 ≤ ℓ ≤ k`);
`R_{k,ℓ}` is `ruleB` with weight `1` and `𝔐_ρ = frakN k 1 ρ`. Not formalised: `R^{(3)}_{k,ℓ}`
(the rule of `F₃` without weight) and the three rows `rule(B_{2k+1})`, `rule(A₃)`, `rule(A₁)`
(Lemma P118 of v144).

[formalises: v146 Corollary 23 (a, R_k,ℓ and the rules of B_α and A_α)] -/
theorem corollary23_a (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ :=
  ⟨(theorem141_c_B K' ℓ hℓ1 hℓ (m29a K' ℓ hℓ1 hℓ)).1, corollary21_a h2 K' ℓ hℓ1 hℓ⟩

end MockTheta.V152
