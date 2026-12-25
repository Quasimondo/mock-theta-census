module

public import MockTheta.N1Cert
import Mathlib.Tactic

/-!
# v261 Observation M106: refuting the certificate of Theorem 293 by a common root

`N1.n1_Cert r ℓ` says that `A_r`, `B_r` have no common root over any commutative ring with `ℓ = 0`
(that is, `ℓ ∤ N_r`, the criterion of Theorem 293 holds). Here: a computable model of a finite
field `𝔽_ℓ[s]/(g)` (`g = X² − n`, or `X³ − m₁X − m₀`), an element `x` of order `r` (`x^r = 1` and
`x^{r/q} − 1` invertible for the primes `q ∣ r`), its inverse `u` and a common root `t` of `A_r`,
`B_r`, checked by `decide +kernel`, give `¬ n1_Cert r ℓ` (`n77_f_notCert`): the criterion fails.
The field is a quotient of `AdjoinRoot g` by a maximal ideal (as in `N17.n17_core`), so `g` need
not be shown irreducible.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N1

/-! ### Operations and their soundness -/

/-- The ring operations of a model. -/
structure N77F106Ops (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  one : α
  zero : α

/-- `ev` respects the operations. -/
structure N77F106Sound {α : Type} (o : N77F106Ops α) {R : Type} [CommRing R] (ev : α → R) :
    Prop where
  add : ∀ a b, ev (o.add a b) = ev a + ev b
  sub : ∀ a b, ev (o.sub a b) = ev a - ev b
  mul : ∀ a b, ev (o.mul a b) = ev a * ev b
  one : ev o.one = 1
  zero : ev o.zero = 0

variable {α : Type} (o : N77F106Ops α)

/-- Powers. -/
def n77_f106_pow (a : α) : ℕ → α
  | 0 => o.one
  | n + 1 => o.mul (n77_f106_pow a n) a

/-- The state `(c_n, x^{2n+1}, t^n, Σ_{i<n} c_i t^i)` for `𝒲_{[r]}(t; x)`. -/
def n77_f106_wst (x t : α) : ℕ → α × α × α × α
  | 0 => (o.one, x, o.one, o.zero)
  | n + 1 =>
    match n77_f106_wst x t n with
    | (c, y, tp, acc) => (o.mul c (o.mul (o.mul y x) (o.sub y o.one)), o.mul (o.mul y x) x,
        o.mul tp t, o.add acc (o.mul c tp))

/-- The state `(c_n(u), u^{2n+1}, Σ_{i<n} c_i(u) t^{n−1−i})` for `B_r(u; t)` (Horner). -/
def n77_f106_bst (u t : α) : ℕ → α × α × α
  | 0 => (o.one, u, o.zero)
  | n + 1 =>
    match n77_f106_bst u t n with
    | (c, y, acc) => (o.mul c (o.mul (o.mul y u) (o.sub y o.one)), o.mul (o.mul y u) u,
        o.add (o.mul acc t) c)

variable {o} {R : Type} [CommRing R] {ev : α → R}

lemma n77_f106_pow_ev (H : N77F106Sound o ev) (a : α) : ∀ n, ev (n77_f106_pow o a n) = ev a ^ n
  | 0 => by rw [n77_f106_pow, H.one, pow_zero]
  | n + 1 => by rw [n77_f106_pow, H.mul, n77_f106_pow_ev H a n, pow_succ]

lemma n77_f106_c_succ (y : R) (n : ℕ) :
    n1_c y (n + 1) = n1_c y n * (y ^ (2 * n + 1) * y * (y ^ (2 * n + 1) - 1)) := by
  rw [n1_c, n1_c, qPochhammer_succ']; ring

lemma n77_f106_wst_ev (H : N77F106Sound o ev) (x t : α) : ∀ n,
    ev (n77_f106_wst o x t n).1 = n1_c (ev x) n ∧
    ev (n77_f106_wst o x t n).2.1 = ev x ^ (2 * n + 1) ∧
    ev (n77_f106_wst o x t n).2.2.1 = ev t ^ n ∧
    ev (n77_f106_wst o x t n).2.2.2 = ∑ i ∈ range n, n1_c (ev x) i * ev t ^ i
  | 0 => by simp [n77_f106_wst, H.one, H.zero, n1_c]
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := n77_f106_wst_ev H x t n
    obtain ⟨c, y, tp, acc⟩ := n77_f106_wst o x t n
    simp only [n77_f106_wst, H.mul, H.sub, H.add, H.one] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, h2, n77_f106_c_succ]
    · rw [h2]; ring
    · rw [h3, pow_succ]
    · rw [h4, h1, h3, sum_range_succ]

lemma n77_f106_bst_ev (H : N77F106Sound o ev) (u t : α) : ∀ n,
    ev (n77_f106_bst o u t n).1 = n1_c (ev u) n ∧
    ev (n77_f106_bst o u t n).2.1 = ev u ^ (2 * n + 1) ∧
    ev (n77_f106_bst o u t n).2.2 = ∑ i ∈ range n, n1_c (ev u) i * ev t ^ (n - 1 - i)
  | 0 => by simp [n77_f106_bst, H.one, H.zero, n1_c]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := n77_f106_bst_ev H u t n
    obtain ⟨c, y, acc⟩ := n77_f106_bst o u t n
    simp only [n77_f106_bst, H.mul, H.sub, H.add, H.one] at *
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2, n77_f106_c_succ]
    · rw [h2]; ring
    · rw [h3, h1, sum_range_succ, sum_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have hi := mem_range.1 hi
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega

/-! ### The check -/

variable [DecidableEq α]

/-- The check: `xu = 1`, `x^r = 1`, `(x^{r/q} − 1) w_q = 1` for the listed `(q, w_q)`,
`𝒲_{[r]}(t; x) = 0` and `B_r(u; t) = 0`, all in the model. -/
def n77_f106_chk (o : N77F106Ops α) (r : ℕ) (x u t : α) (ws : List (ℕ × α)) : Bool :=
  decide (o.mul x u = o.one) && decide (n77_f106_pow o x r = o.one) &&
  ws.all (fun qw ↦ decide (o.mul (o.sub (n77_f106_pow o x (r / qw.1)) o.one) qw.2 = o.one)) &&
  decide ((n77_f106_wst o x t ((r - 1) / 2 + 1)).2.2.2 = o.zero) &&
  decide ((n77_f106_bst o u t ((r - 1) / 2 + 1)).2.2 = o.zero)

/-- Soundness of the check in a field: a common root of `A_r`, `B_r` at an element of order `r`
refutes the certificate. -/
lemma n77_f106_notCert_of_field {K : Type} [Field K] {ℓ r : ℕ} (hℓ : (ℓ : K) = 0) (hr : 0 < r)
    {ev : α → K} (H : N77F106Sound o ev) {x u t : α} {ws : List (ℕ × α)}
    (hws : ∀ q, q.Prime → q ∣ r → q ∈ ws.map Prod.fst) (hc : n77_f106_chk o r x u t ws = true) :
    ¬ n1_Cert r ℓ := by
  intro hC
  simp only [n77_f106_chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hxu, hxr⟩, hw⟩, hW⟩, hB⟩ := hc
  have hxu' : ev x * ev u = 1 := by rw [← H.mul, hxu, H.one]
  have hxr' : ev x ^ r = 1 := by rw [← n77_f106_pow_ev H, hxr, H.one]
  have ho : orderOf (ev x) = r := orderOf_eq_of_pow_and_pow_div_prime hxr' fun q hq hqr he ↦ by
    obtain ⟨qw, hqw, rfl⟩ := List.mem_map.1 (hws q hq hqr)
    have := congrArg ev (hw qw hqw)
    rw [H.mul, H.sub, n77_f106_pow_ev H, he, H.one, sub_self, zero_mul] at this
    exact zero_ne_one this
  have hprim : IsPrimitiveRoot (ev x) r := ho ▸ IsPrimitiveRoot.orderOf (ev x)
  have hΦ : n1_ev r (ev x) = 0 := by
    rw [n1_ev, ← eval_map, map_cyclotomic]
    exact (hprim.isRoot_cyclotomic hr)
  have hW' : n1_W r (ev x) (ev t) = 0 := by
    have := congrArg ev hW
    rw [(n77_f106_wst_ev H x t _).2.2.2, H.zero] at this
    exact this
  have hB' : n1_B r (ev u) (ev t) = 0 := by
    have := congrArg ev hB
    rw [(n77_f106_bst_ev H u t _).2.2, H.zero, Nat.add_sub_cancel] at this
    rw [n1_B, ← this]
  exact one_ne_zero (hC K (ev x) (ev u) (ev t) hℓ hΦ hxu' hW' hB')

end MockTheta.N77
