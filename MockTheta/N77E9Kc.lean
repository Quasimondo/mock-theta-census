module

public import MockTheta.N76CCor109Z
import Mathlib.Tactic

/-!
# `(★)` for `m = pᵃ r` from a certificate for `Q_r` over `ℤ[ζ_r]`

v246 Theorem 268 (4) (`theorem268`, last component) lifts `(★)` from `r` to `m = pᵃ r`
(`p ≥ 7` prime, `p ∤ r`) once, in characteristic `p`, `Q_r ⟂ Q*_r` and `Q_r ⟂ u^r + 4` (for
`5 ∤ r`). Both follow for all `p` outside the prime divisors of two integers `D₁`, `D₂` from
Bézout identities over `ℤ[ζ_r]`:
`s₁ Q_r + t₁ Q*_r = D₁` and `s₂ Q_r + t₂ (u^r + 4) = D₂` with `s_i, t_i ∈ ℤ[ζ_r][u]`.

Here the identities are checked by the kernel (`decide +kernel`) on coefficient lists:
an element of `ℤ[ζ_r]` is a list of integers (`Σ lᵢ ζ_r^i`), a polynomial in `u` a list of
those. `n77_e9_Qu r` computes `Q_r(u; x)` from the `q`-Pascal triangle; the residual
`s Q + t B − D` is folded modulo `x^r − 1` (`ζ_r^r = 1`) and must then be periodic with period
`r₀ = r/ℓ` for a divisor `ℓ > 1` of `r` (`n77_e9_per`), which makes it vanish at every primitive
`r`-th root of unity (`Σ_{j<ℓ} ζ_r^{r₀ j} = 0`); for `r = ℓᵇ` this is exactly the kernel of
`x ↦ ζ_r` on `ℤ[x]/(x^r − 1)`. Soundness: `n77_e9_sound`; the lift: `n77_e9_star`.
-/

@[expose] public section

open Polynomial Finset MockTheta.Z2

namespace MockTheta.N77

/-! ### Integer polynomial arithmetic on lists (lowest degree first) -/

/-- Sum of coefficient lists. -/
def n77_e9_va : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l, b :: k => (a + b) :: n77_e9_va l k

/-- Product of coefficient lists. -/
def n77_e9_vm : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, b => n77_e9_va (b.map (a * ·)) (0 :: n77_e9_vm l b)

/-- Multiplication by `x^k`. -/
def n77_e9_sh (k : ℕ) (l : List ℤ) : List ℤ := List.replicate k 0 ++ l

/-- Sum of polynomials in `u` with list coefficients. -/
def n77_e9_pa : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l, b :: k => n77_e9_va a b :: n77_e9_pa l k

/-- Product of polynomials in `u` with list coefficients. -/
def n77_e9_pm : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: l, b => n77_e9_pa (b.map (n77_e9_vm a)) ([] :: n77_e9_pm l b)

/-- One step of the `q`-Pascal rule: entries `a_k + x^{j+k} b_k`. -/
def n77_e9_stp : List (List ℤ) → List (List ℤ) → ℕ → List (List ℤ)
  | a :: l, b :: k, j => n77_e9_va a (n77_e9_sh j b) :: n77_e9_stp l k (j + 1)
  | _, _, _ => []

/-- Row `n` of the `q`-Pascal triangle over `ℤ[x]`, entries `k < L`. -/
def n77_e9_row (L : ℕ) (n : ℕ) : List (List ℤ) :=
  @Nat.rec (fun _ ↦ List (List ℤ)) ([1] :: List.replicate (L - 1) [])
    (fun _ r ↦ [1] :: n77_e9_stp r r.tail 1) n

/-- The coefficients `c_0, …, c_d` of `Q_r(u; x)`, `d = (r − 1)/2`, exponents of `x` reduced
mod `r`. -/
def n77_e9_Qu (r : ℕ) : List (List ℤ) :=
  (List.range ((r - 1) / 2 + 1)).map fun i ↦
    n77_e9_sh ((i ^ 2 + i + (r - 1) / 2 * i) % r)
      ((n77_e9_row ((r - 1) / 2 + 1) (r - 1 - i)).getD i [])

/-- `u^r + 4`. -/
def n77_e9_Bu (r : ℕ) : List (List ℤ) := [4] :: (List.replicate (r - 1) [] ++ [[1]])

/-- Folding modulo `x^r − 1` (`f` rounds). -/
def n77_e9_fold (r : ℕ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | f + 1, l => n77_e9_va (l.take r) (n77_e9_fold r f (l.drop r))

/-- Length at most `r` and period `r₀`. -/
def n77_e9_per (r r₀ : ℕ) (l : List ℤ) : Bool :=
  decide (l.length ≤ r) && (List.range (r - r₀)).all fun i ↦ l.getD i 0 == l.getD (i + r₀) 0

/-- The residual `s Q + t B − D`. -/
def n77_e9_E (s Q t B : List (List ℤ)) (D : ℤ) : List (List ℤ) :=
  n77_e9_pa (n77_e9_pa (n77_e9_pm s Q) (n77_e9_pm t B)) [[-D]]

/-- The checker: both residuals vanish at the primitive `r`-th roots of unity. -/
def n77_e9_chk (r r₀ f : ℕ) (s₁ t₁ s₂ t₂ : List (List ℤ)) (D₁ D₂ : ℤ) : Bool :=
  (decide (0 < r₀) && decide (r₀ < r) && decide (r % r₀ = 0)) &&
  ((n77_e9_E s₁ (n77_e9_Qu r) t₁ (n77_e9_Qu r).reverse D₁).all fun l ↦
    n77_e9_per r r₀ (n77_e9_fold r f l)) &&
  ((n77_e9_E s₂ (n77_e9_Qu r) t₂ (n77_e9_Bu r) D₂).all fun l ↦
    n77_e9_per r r₀ (n77_e9_fold r f l))

/-! ### Soundness -/

section Sound

variable {K : Type*} [CommRing K] (ρ : K)

/-- `Σ lᵢ ρ^i`. -/
def n77_e9_ev : List ℤ → K
  | [] => 0
  | a :: l => a + ρ * n77_e9_ev l

/-- `Σ C(ev lᵢ) Xⁱ`. -/
noncomputable def n77_e9_P : List (List ℤ) → K[X]
  | [] => 0
  | a :: l => C (n77_e9_ev ρ a) + X * n77_e9_P l

lemma n77_e9_ev_va : ∀ a b : List ℤ,
    n77_e9_ev ρ (n77_e9_va a b) = n77_e9_ev ρ a + n77_e9_ev ρ b
  | [], b => by simp [n77_e9_va, n77_e9_ev]
  | a :: l, [] => by simp [n77_e9_va, n77_e9_ev]
  | a :: l, b :: k => by
    simp only [n77_e9_va, n77_e9_ev, n77_e9_ev_va l k]; push_cast; ring

lemma n77_e9_ev_map (c : ℤ) : ∀ b : List ℤ,
    n77_e9_ev ρ (b.map (c * ·)) = c * n77_e9_ev ρ b
  | [] => by simp [n77_e9_ev]
  | b :: k => by
    simp only [List.map_cons, n77_e9_ev, n77_e9_ev_map c k]; push_cast; ring

lemma n77_e9_ev_vm : ∀ a b : List ℤ,
    n77_e9_ev ρ (n77_e9_vm a b) = n77_e9_ev ρ a * n77_e9_ev ρ b
  | [], b => by simp [n77_e9_vm, n77_e9_ev]
  | a :: l, b => by
    rw [n77_e9_vm, n77_e9_ev_va, n77_e9_ev_map, n77_e9_ev, n77_e9_ev_vm l b, n77_e9_ev]
    push_cast; ring

lemma n77_e9_ev_append : ∀ a b : List ℤ,
    n77_e9_ev ρ (a ++ b) = n77_e9_ev ρ a + ρ ^ a.length * n77_e9_ev ρ b
  | [], b => by simp [n77_e9_ev]
  | a :: l, b => by
    simp only [List.cons_append, n77_e9_ev, n77_e9_ev_append l b, List.length_cons]; ring

lemma n77_e9_ev_rep (k : ℕ) : n77_e9_ev ρ (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, n77_e9_ev, ih]

lemma n77_e9_ev_sh (k : ℕ) (l : List ℤ) : n77_e9_ev ρ (n77_e9_sh k l) = ρ ^ k * n77_e9_ev ρ l := by
  rw [n77_e9_sh, n77_e9_ev_append, n77_e9_ev_rep, List.length_replicate, zero_add]

lemma n77_e9_P_pa : ∀ a b : List (List ℤ),
    n77_e9_P ρ (n77_e9_pa a b) = n77_e9_P ρ a + n77_e9_P ρ b
  | [], b => by simp [n77_e9_pa, n77_e9_P]
  | a :: l, [] => by simp [n77_e9_pa, n77_e9_P]
  | a :: l, b :: k => by
    simp only [n77_e9_pa, n77_e9_P, n77_e9_P_pa l k, n77_e9_ev_va, C_add]; ring

lemma n77_e9_P_map (a : List ℤ) : ∀ b : List (List ℤ),
    n77_e9_P ρ (b.map (n77_e9_vm a)) = C (n77_e9_ev ρ a) * n77_e9_P ρ b
  | [] => by simp [n77_e9_P]
  | b :: k => by
    simp only [List.map_cons, n77_e9_P, n77_e9_P_map a k, n77_e9_ev_vm, C_mul]; ring

lemma n77_e9_P_pm : ∀ a b : List (List ℤ),
    n77_e9_P ρ (n77_e9_pm a b) = n77_e9_P ρ a * n77_e9_P ρ b
  | [], b => by simp [n77_e9_pm, n77_e9_P]
  | a :: l, b => by
    rw [n77_e9_pm, n77_e9_P_pa, n77_e9_P_map, n77_e9_P, n77_e9_P_pm l b, n77_e9_P]
    simp only [n77_e9_ev, C_0]; ring

lemma n77_e9_P_append : ∀ a b : List (List ℤ),
    n77_e9_P ρ (a ++ b) = n77_e9_P ρ a + X ^ a.length * n77_e9_P ρ b
  | [], b => by simp [n77_e9_P]
  | a :: l, b => by
    simp only [List.cons_append, n77_e9_P, n77_e9_P_append l b, List.length_cons]; ring

lemma n77_e9_P_rep (k : ℕ) : n77_e9_P ρ (List.replicate k []) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, n77_e9_P, n77_e9_ev, ih]

lemma n77_e9_P_B {r : ℕ} (hr : 1 ≤ r) : n77_e9_P ρ (n77_e9_Bu r) = X ^ r + 4 := by
  rw [n77_e9_Bu, n77_e9_P, n77_e9_P_append, n77_e9_P_rep, List.length_replicate]
  simp only [n77_e9_P, n77_e9_ev, mul_zero, add_zero, zero_add]
  have e : (X : K[X]) * X ^ (r - 1) = X ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [← mul_assoc, e]
  simp only [Int.cast_ofNat, Int.cast_one, C_1, mul_one]
  rw [show (C (4 : K)) = 4 from map_ofNat C 4]; ring

lemma n77_e9_getD_rep {α : Type*} (a : α) : ∀ n k : ℕ, (List.replicate n a).getD k a = a
  | 0, k => by simp
  | n + 1, 0 => by simp [List.replicate_succ]
  | n + 1, k + 1 => by rw [List.replicate_succ, List.getD_cons_succ, n77_e9_getD_rep a n k]

lemma n77_e9_P_sum : ∀ l : List (List ℤ),
    n77_e9_P ρ l = ∑ i ∈ range l.length, C (n77_e9_ev ρ (l.getD i [])) * X ^ i
  | [] => by simp [n77_e9_P]
  | a :: l => by
    rw [n77_e9_P, n77_e9_P_sum l, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

/-- The `q`-Pascal rows. -/
lemma n77_e9_stp_length : ∀ (a b : List (List ℤ)) (j : ℕ),
    (n77_e9_stp a b j).length = min a.length b.length
  | a :: l, b :: k, j => by simp [n77_e9_stp, n77_e9_stp_length l k, Nat.succ_min_succ]
  | [], _, _ => by simp [n77_e9_stp]
  | _ :: _, [], _ => by simp [n77_e9_stp]

lemma n77_e9_stp_getD : ∀ (a b : List (List ℤ)) (j k : ℕ), k < a.length → k < b.length →
    n77_e9_ev ρ ((n77_e9_stp a b j).getD k []) =
      n77_e9_ev ρ (a.getD k []) + ρ ^ (j + k) * n77_e9_ev ρ (b.getD k [])
  | a :: l, b :: m, j, 0, _, _ => by
    simp [n77_e9_stp, n77_e9_ev_va, n77_e9_ev_sh]
  | a :: l, b :: m, j, k + 1, hk1, hk2 => by
    simp only [n77_e9_stp, List.getD_cons_succ]
    rw [n77_e9_stp_getD l m (j + 1) k (by simpa using hk1) (by simpa using hk2)]
    ring_nf
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h

lemma n77_e9_row_length (L : ℕ) (hL : 1 ≤ L) : ∀ n : ℕ, (n77_e9_row L n).length = L
  | 0 => by simp [n77_e9_row]; omega
  | n + 1 => by
    have ih := n77_e9_row_length L hL n
    change ([1] :: n77_e9_stp (n77_e9_row L n) (n77_e9_row L n).tail 1).length = L
    rw [List.length_cons, n77_e9_stp_length, List.length_tail, ih]; omega

lemma n77_e9_row_spec (L : ℕ) (hL : 1 ≤ L) : ∀ (n k : ℕ), k < L →
    n77_e9_ev ρ ((n77_e9_row L n).getD k []) = qChoose ρ n k
  | 0, 0, _ => by simp [n77_e9_row, n77_e9_ev]
  | 0, k + 1, hk => by
    change n77_e9_ev ρ ((List.replicate (L - 1) []).getD k []) = _
    rw [n77_e9_getD_rep]
    simp [n77_e9_ev]
  | n + 1, 0, _ => by
    change n77_e9_ev ρ (([1] :: n77_e9_stp (n77_e9_row L n) (n77_e9_row L n).tail 1).getD 0 []) = _
    simp [n77_e9_ev, qChoose_zero]
  | n + 1, k + 1, hk => by
    change n77_e9_ev ρ (([1] :: n77_e9_stp (n77_e9_row L n) (n77_e9_row L n).tail 1).getD
      (k + 1) []) = _
    have hlen := n77_e9_row_length L hL n
    rw [List.getD_cons_succ, n77_e9_stp_getD ρ _ _ _ _ (by omega) (by simp [hlen]; omega),
      n77_e9_row_spec L hL n k (by omega), qChoose_succ_succ]
    have ht : (n77_e9_row L n).tail.getD k [] = (n77_e9_row L n).getD (k + 1) [] := by
      rcases n77_e9_row L n with _ | ⟨x, l⟩ <;> simp
    rw [ht, n77_e9_row_spec L hL n (k + 1) hk, add_comm 1 k]

lemma n77_e9_Q_length (r : ℕ) : (n77_e9_Qu r).length = (r - 1) / 2 + 1 := by simp [n77_e9_Qu]

lemma n77_e9_Q_getD {r : ℕ} (hρ : ρ ^ r = 1) {i : ℕ} (hi : i < (r - 1) / 2 + 1) :
    n77_e9_ev ρ ((n77_e9_Qu r).getD i []) = zf_cQ r ρ i := by
  simp only [n77_e9_Qu, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [n77_e9_ev_sh, ← List.getD_eq_getElem?_getD,
    n77_e9_row_spec ρ _ (by omega) _ _ hi, zf_cQ, ← pow_add]
  congr 1
  conv_rhs => rw [← Nat.mod_add_div (i ^ 2 + i + (r - 1) / 2 * i) r, pow_add, pow_mul, hρ,
    one_pow, mul_one]

lemma n77_e9_P_Q {r : ℕ} (hρ : ρ ^ r = 1) : n77_e9_P ρ (n77_e9_Qu r) = zf_Q r ρ := by
  rw [n77_e9_P_sum, n77_e9_Q_length, zf_Q]
  exact sum_congr rfl fun i hi ↦ by rw [n77_e9_Q_getD ρ hρ (mem_range.1 hi)]

lemma n77_e9_P_Qs {r : ℕ} (hρ : ρ ^ r = 1) :
    n77_e9_P ρ (n77_e9_Qu r).reverse = zf_Qs r ρ := by
  rw [n77_e9_P_sum, List.length_reverse, n77_e9_Q_length, zf_Qs]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [← n77_e9_Q_getD ρ hρ (i := (r - 1) / 2 - i) (by omega)]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse
    (by rw [n77_e9_Q_length]; omega), n77_e9_Q_length]
  congr 2

/-- Folding modulo `x^r − 1` does not change the value at `ρ` with `ρ^r = 1`. -/
lemma n77_e9_ev_fold {r : ℕ} (hρ : ρ ^ r = 1) : ∀ (f : ℕ) (l : List ℤ),
    n77_e9_ev ρ (n77_e9_fold r f l) = n77_e9_ev ρ l
  | 0, l => rfl
  | f + 1, l => by
    rw [n77_e9_fold, n77_e9_ev_va, n77_e9_ev_fold hρ f]
    conv_rhs => rw [← List.take_append_drop r l, n77_e9_ev_append]
    rcases le_or_gt r l.length with h | h
    · rw [List.length_take, min_eq_left h, hρ, one_mul]
    · rw [List.drop_eq_nil_of_le h.le]; simp [n77_e9_ev]

lemma n77_e9_ev_sum : ∀ (l : List ℤ) (n : ℕ), l.length ≤ n →
    n77_e9_ev ρ l = ∑ i ∈ range n, ((l.getD i 0 : ℤ) : K) * ρ ^ i
  | [], n, _ => by simp [n77_e9_ev]
  | a :: l, 0, h => by simp at h
  | a :: l, n + 1, h => by
    rw [n77_e9_ev, n77_e9_ev_sum l n (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

end Sound

section Field

variable {K : Type*} [Field K] {ρ : K}

/-- A list of length `≤ r` with period `r₀`, `r₀ ∣ r`, vanishes at `ρ` with `ρ^r = 1 ≠ ρ^{r₀}`. -/
lemma n77_e9_ev_per {r r₀ : ℕ} (hd : r % r₀ = 0) (hρ : ρ ^ r = 1)
    (hρ₀ : ρ ^ r₀ ≠ 1) {l : List ℤ} (hl : n77_e9_per r r₀ l = true) : n77_e9_ev ρ l = 0 := by
  simp only [n77_e9_per, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hl
  obtain ⟨hlen, hp⟩ := hl
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd
  set g : ℕ → K := fun i ↦ ((l.getD i 0 : ℤ) : K)
  have hper : ∀ j, j < k → ∀ x, x < r₀ → g (r₀ * j + x) = g x := by
    intro j
    induction j with
    | zero => intro _ x _; simp
    | succ j ih =>
      intro hj x hx
      have h1 : r₀ * j + x < r - r₀ := by
        have : r₀ * (j + 2) ≤ r₀ * k := Nat.mul_le_mul_left _ (by omega)
        have e2 : r₀ * (j + 2) = r₀ * j + 2 * r₀ := by ring
        omega
      have e : r₀ * (j + 1) + x = r₀ * j + x + r₀ := by ring
      rw [e, ← ih (by omega) x hx]
      simp only [g]
      rw [hp _ h1]
  set S₀ := ∑ x ∈ range r₀, g x * ρ ^ x
  have hsum : ∀ j, j ≤ k → ∑ i ∈ range (r₀ * j), g i * ρ ^ i =
      S₀ * ∑ i ∈ range j, (ρ ^ r₀) ^ i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_range_succ, mul_add]
      congr 1
      simp only [S₀, sum_mul]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [hper j (by omega) x (mem_range.1 hx), pow_add, ← pow_mul]
      ring
  rw [n77_e9_ev_sum ρ l r hlen]
  change ∑ i ∈ range r, g i * ρ ^ i = 0
  rw [hk, hsum k le_rfl]
  have hg : (∑ i ∈ range k, (ρ ^ r₀) ^ i) * (ρ ^ r₀ - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, ← hk, hρ, sub_self]
  rw [mul_eq_zero.1 hg |>.resolve_right (sub_ne_zero.2 hρ₀), mul_zero]

lemma n77_e9_P_zero {r r₀ f : ℕ} (hd : r % r₀ = 0) (hρ : ρ ^ r = 1)
    (hρ₀ : ρ ^ r₀ ≠ 1) : ∀ E : List (List ℤ),
    (E.all fun l ↦ n77_e9_per r r₀ (n77_e9_fold r f l)) = true → n77_e9_P ρ E = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [n77_e9_P, n77_e9_P_zero hd hρ hρ₀ l h.2,
      ← n77_e9_ev_fold ρ hρ f a, n77_e9_ev_per hd hρ hρ₀ h.1]
    simp

/-- **Soundness**: a successful check gives the two Bézout identities at every primitive `r`-th
root of unity `ρ`, in any field. -/
theorem n77_e9_sound {r r₀ f : ℕ} {s₁ t₁ s₂ t₂ : List (List ℤ)} {D₁ D₂ : ℤ}
    (hc : n77_e9_chk r r₀ f s₁ t₁ s₂ t₂ D₁ D₂ = true) (hρ : IsPrimitiveRoot ρ r) :
    n77_e9_P ρ s₁ * zf_Q r ρ + n77_e9_P ρ t₁ * zf_Qs r ρ = C (D₁ : K) ∧
    n77_e9_P ρ s₂ * zf_Q r ρ + n77_e9_P ρ t₂ * (X ^ r + 4) = C (D₂ : K) := by
  simp only [n77_e9_chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr₀, hr₀r⟩, hd⟩, h1⟩, h2⟩ := hc
  have hρr := hρ.pow_eq_one
  have hρ₀ : ρ ^ r₀ ≠ 1 := hρ.pow_ne_one_of_pos_of_lt hr₀.ne' hr₀r
  have e1 := n77_e9_P_zero hd hρr hρ₀ _ h1
  have e2 := n77_e9_P_zero hd hρr hρ₀ _ h2
  simp only [n77_e9_E, n77_e9_P_pa, n77_e9_P_pm, n77_e9_P, n77_e9_ev, mul_zero, add_zero] at e1 e2
  rw [n77_e9_P_Q ρ hρr, n77_e9_P_Qs ρ hρr] at e1
  rw [n77_e9_P_Q ρ hρr, n77_e9_P_B ρ (by omega)] at e2
  rw [Int.cast_neg, C_neg] at e1 e2
  constructor
  · linear_combination e1
  · linear_combination e2

lemma n77_e9_coprime {a b s t : K[X]} {D : K} (hD : D ≠ 0) (h : s * a + t * b = C D) :
    IsCoprime a b :=
  ⟨C D⁻¹ * s, C D⁻¹ * t, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hD, C_1]⟩

end Field

/-! ### The lift to `m = pᵃ r` -/

local notation "𝒪" => integralClosure ℤ ℂ

open MockTheta.N76

open Classical in
/-- **`(★)` for `m = pᵃ r`** (`5 ∤ r`) from a certificate for `r`: if
`n77_e9_chk r r₀ f s₁ t₁ s₂ t₂ D₁ D₂ = true`, then `Q_m ⟂ Q*_m` over `ℂ` for every prime
`p ≥ 7` with `p ∤ r D₁ D₂`, `a ≥ 1`, and every primitive `m`-th root of unity `ζ`. -/
theorem n77_e9_star {r r₀ f : ℕ} {s₁ t₁ s₂ t₂ : List (List ℤ)} {D₁ D₂ : ℤ}
    (hc : n77_e9_chk r r₀ f s₁ t₁ s₂ t₂ D₁ D₂ = true) (hrodd : Odd r) (h5 : ¬ 5 ∣ r)
    {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : ¬ p ∣ r) (hD₁ : ¬ (p : ℤ) ∣ D₁)
    (hD₂ : ¬ (p : ℤ) ∣ D₂) (ha : 0 < a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ a * r)) :
    IsCoprime (zf_Q (p ^ a * r) ζ) (zf_Qs (p ^ a * r) ζ) := by
  obtain ⟨ζr, ζp, hζr, hζp, hζe⟩ := zf_decomp hp ha hr hrodd.pos hζ
  obtain ⟨𝔓, h𝔓, hpP⟩ := zf_exists_P hp
  have : Fact p.Prime := ⟨hp⟩
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K p := zf_psi_charP 𝔓 hp hpP
  set ρ := zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos hζr.pow_eq_one))
  have hρ : IsPrimitiveRoot ρ r := zf_psi_prim 𝔓 hp hpP hr hζr _
  obtain ⟨e1, e2⟩ := n77_e9_sound hc hρ
  have hne : ∀ D : ℤ, ¬ (p : ℤ) ∣ D → (D : K) ≠ 0 := fun D hD h ↦
    hD ((CharP.intCast_eq_zero_iff K p D).1 h)
  have h1 : IsCoprime (zf_Q r ρ) (X ^ r + 4) := n77_e9_coprime (hne D₂ hD₂) e2
  have hQQ : IsCoprime (zf_Q r ρ) (zf_Qs r ρ) := n77_e9_coprime (hne D₁ hD₁) e1
  have hg : (EuclideanDomain.gcd (zf_Q r ρ) (zf_Qs r ρ)).natDegree =
      if 5 ∣ r then 2 else 0 := by
    simp only [h5, ↓reduceIte]
    exact natDegree_eq_zero_of_isUnit (hQQ.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _))
  exact (zf_thm268_4 𝔓 hp hp7 hr hrodd hrodd.pos hζ hζr hζp hζe hpP h1 hg).1 h5

/-- The zeros of `A(h/m; z)` on `|z| = 1` lie in `{1, ζ}` for `m = pᵃ r` as in `n77_e9_star`. -/
theorem n77_e9_hA {r r₀ f : ℕ} {s₁ t₁ s₂ t₂ : List (List ℤ)} {D₁ D₂ : ℤ}
    (hc : n77_e9_chk r r₀ f s₁ t₁ s₂ t₂ D₁ D₂ = true) (hrodd : Odd r) (h5 : ¬ 5 ∣ r)
    {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : ¬ p ∣ r) (hD₁ : ¬ (p : ℤ) ∣ D₁)
    (hD₂ : ¬ (p : ℤ) ∣ D₂) (ha : 0 < a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ a * r))
    {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ (p ^ a * r))⁻¹) (hy : y ^ (p ^ a * r) = w)
    (hW : zf_Wc (p ^ a * r) ζ z y 0 = 0) : z = 1 ∨ z = ζ := by
  have hodd : Odd (p ^ a * r) := (hp.odd_of_ne_two (by omega)).pow.mul hrodd
  have h5m : ¬ 5 ∣ p ^ a * r := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1
        ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h)
      omega
    · exact h5 h
  exact n76_c109_hA hζ hodd (fun _ ↦ n77_e9_star hc hrodd h5 hp hp7 hr hD₁ hD₂ ha hζ)
    (fun h ↦ absurd h h5m) hz hw hy hW

end MockTheta.N77
