module

public import MockTheta.N17Crit
public import QSeries.Arithmetic.Kronecker
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# v261 Corollary 125 (4): the kernel checker for the certificates

A certificate for a pair `(r, ℓ)` (`r` odd, `ℓ` prime) consists of a monic `g ∈ 𝔽_ℓ[x]` of
degree `f`, polynomials `U, V ∈ F[t]` of degree `< d = (r − 1)/2` over `F = 𝔽_ℓ[x]/(g)`, and
inverses of `x^{r/q} − 1` in `F` for the primes `q ∣ r`. `n17_chk` checks, with elements of `F`
packed into natural numbers in base `2^K` (Kronecker substitution, `QSeries.Kron`):

* `x^r = 1` and `x^{r/q} − 1` is invertible for every prime `q ∣ r` (so `x` has order exactly
  `r` wherever `g(x) = 0`, and `g` has such a root in a field of characteristic `ℓ`);
* the coefficients `c_n(x)`, `c_n(1/x)` of `A_r`, `B_r`, by the recursion
  `c_{n+1}(y) = c_n(y)·y^{2n+2}·(y^{2n+1} − 1)`;
* the Bezout identity `U·A_r + V·B_r = 1` in `F[t]`, with `t` packed as well (rows of `2f`
  digits), as one identity `U·A + V·B + G·Q = 1 + ℓ·W` between natural numbers.

Every step is an identity `a·b + G·Q = c + ℓ·W` between natural numbers (`G` the packed `g`)
together with `and`-masks that bound the digits, so that no carry occurs and the identity holds
between the digit polynomials (`QSeries.Kron.sig_identity`). The quotients `Q`, `W` are computed
by the checker (Barrett reduction, division of all digits by `ℓ` at once); that part needs no
proof, only the identities are used. `n17_chk_sound` (in `N17Sound`): a certificate that passes
gives, by `n17_noZero`, `𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` for every `h = r·ℓ^a`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace MockTheta.N17

open MockTheta.N1 QSeries.Kron

/-! ### The checker -/

/-- Makes the kernel evaluate `x` before it continues with `k x`. -/
def n17_frc {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun n _ ↦ k (Nat.succ n)) x

lemma n17_frc_eq {α : Type} (x : ℕ) (k : ℕ → α) : n17_frc x k = k x := by cases x <;> rfl

/-- The number with the given base-`2^360` digits (highest first). -/
def n17_comb : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: L, acc => n17_comb L (Nat.add (Nat.shiftLeft acc 360) c)

/-- The largest `j + 1` with `2^j < n` (`j < fuel`), or `0`. -/
def n17_lg (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cond (Nat.blt (Nat.pow 2 j) n) (j + 1) (n17_lg n j)

/-- One round of spreading: blocks of `2b` fields of width `w` are cut in two. -/
def n17_sprR (w K n b x : ℕ) : ℕ :=
  n17_frc (Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul b w)) 1) (rep (Nat.pow 2 (Nat.mul (Nat.mul 2 b) K))
    (Nat.div (Nat.sub (Nat.add n (Nat.mul 2 b)) 1) (Nat.mul 2 b)))) fun Mlo ↦
  Nat.add (Nat.land x Mlo) (Nat.shiftLeft (Nat.land x (Nat.shiftLeft Mlo (Nat.mul b w)))
    (Nat.mul b (Nat.sub K w)))

/-- Spreading rounds for the block sizes `2^{j−1}, …, 1`. -/
def n17_spr (w K n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => n17_frc (n17_sprR w K n (Nat.pow 2 j) x) fun y ↦ n17_spr w K n j y

/-- Moves `n` fields of width `w` from the places `i·w` to the places `i·K`. -/
def n17_spread (w K n x : ℕ) : ℕ := n17_spr w K n (n17_lg n 16) x

/-- A number given by base-`2^360` digits with `n` fields of width `w`, spread to width `K`. -/
def n17_load (w K n : ℕ) (L : List ℕ) : ℕ := n17_frc (n17_comb L 0) fun x ↦ n17_spread w K n x

/-- The numbers the checker works with: `ℓ`, the packed `g`, the Barrett multiplier, the
multiplier and shift for the division of all digits by `ℓ`, masks and shifts. -/
structure N17Ctx where
  /-- the prime `ℓ` -/
  l : ℕ
  /-- the packed monic polynomial `g` -/
  G : ℕ
  /-- the packed Barrett multiplier `−⌊x^{2f−1}/g⌋` -/
  Mn : ℕ
  /-- `⌊2^s/ℓ⌋ + 1` -/
  mu : ℕ
  /-- the shift `s` -/
  s : ℕ
  /-- `f` digits `< 2^k` -/
  mF : ℕ
  /-- digits `< 2^{K−k−1}` -/
  mw : ℕ
  /-- digits `< 2^{K−s}` -/
  mq : ℕ
  /-- `f·K` -/
  fK : ℕ
  /-- `(f − 1)·K` -/
  f1K : ℕ
  /-- `f` full digits -/
  mH : ℕ

/-- All digits divided by `ℓ` (for digits below the bound the certificate was made for). -/
def n17_dd (c : N17Ctx) (N : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.mul N c.mu) c.s) c.mq

/-- Barrett reduction modulo `g` and `ℓ` in every row: calls `kont Q W rem` with
`P + G·Q = rem + ℓ·(W − W0)` (not proved; checked by the caller). -/
def n17_bar {α : Type} (c : N17Ctx) (mHi mQ P W0 : ℕ) (kont : ℕ → ℕ → ℕ → α) : α :=
  n17_frc (Nat.mul (Nat.land (Nat.shiftRight P c.fK) mHi) c.Mn) fun T1 ↦
  n17_frc (Nat.land (Nat.shiftRight (Nat.sub T1 (Nat.mul c.l (n17_dd c T1))) c.f1K) mQ) fun Q ↦
  n17_frc (Nat.add P (Nat.mul c.G Q)) fun T ↦
  n17_frc (n17_dd c T) fun W2 ↦
  n17_frc (Nat.add W0 W2) fun W ↦
  n17_frc (Nat.sub T (Nat.mul c.l W2)) fun rem ↦ kont Q W rem

/-- The check of one product: `P + G·Q = rem + ℓ·W` and the digit bounds. -/
def n17_vok (c : N17Ctx) (P Q W rem : ℕ) : Bool :=
  Nat.beq (Nat.add P (Nat.mul c.G Q)) (Nat.add rem (Nat.mul c.l W)) &&
    (Nat.beq (Nat.land Q c.mF) Q && (Nat.beq (Nat.land W c.mw) W &&
      Nat.beq (Nat.land rem c.mF) rem))

/-- `rem` if the check passes. -/
def n17_vfin (c : N17Ctx) (P Q W rem : ℕ) : Option ℕ := cond (n17_vok c P Q W rem) (some rem) none

/-- The product of two packed elements of `F`, reduced; `none` if the check fails. -/
def n17_vmul (c : N17Ctx) (a b : ℕ) : Option ℕ :=
  n17_frc (Nat.mul a b) fun P ↦ n17_bar c c.mH c.mF P 0 (n17_vfin c P)

/-- The pairs `(y^{2j+1}, c_j(y))`, `j = n₀, …, n₀ + n`, from `p = y^{2n₀+1}`, `cc = c_{n₀}(y)`,
with `Y = y`, `Y2 = y²`. -/
def n17_seq (c : N17Ctx) (Y Y2 : ℕ) : ℕ → ℕ → ℕ → Option (List (ℕ × ℕ))
  | 0, p, cc => some [(p, cc)]
  | n + 1, p, cc =>
    match n17_vmul c p Y with
    | none => none
    | some m1 =>
      match n17_vmul c cc m1 with
      | none => none
      | some m2 =>
        match n17_vmul c m2 (p + (c.l - 1)) with
        | none => none
        | some c' =>
          match n17_vmul c p Y2 with
          | none => none
          | some p' =>
            match n17_seq c Y Y2 n p' c' with
            | none => none
            | some L => some ((p, cc) :: L)

/-- Trial division up to the square root. -/
def n17_prA (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fu + 1, m => if q < m * m then true else if q % m = 0 then false else n17_prA q fu (m + 1)

/-- A primality test for `q < 40000`. -/
def n17_pr (q : ℕ) : Bool := Nat.ble 2 q && n17_prA q 200 2

/-- `q` is a prime divisor of `r` and `w` is the inverse of `x^{r/q} − 1`. -/
def n17_unit1 (c : N17Ctx) (r : ℕ) (LA : List (ℕ × ℕ)) (q w : ℕ) : Bool :=
  n17_pr q && (Nat.beq (r % q) 0 && (Nat.beq (Nat.land w c.mF) w &&
    match n17_vmul c w ((LA.getD ((r / q - 1) / 2) (0, 0)).1 + (c.l - 1)) with
    | some one => Nat.beq one 1
    | none => false))

/-- The units `x^{r/q} − 1` for all prime divisors `q` of `r`. -/
def n17_units (c : N17Ctx) (K k f r : ℕ) (LA : List (ℕ × ℕ)) (inv : List (ℕ × List ℕ)) : Bool :=
  (inv.all fun qw ↦ n17_frc (n17_load k K f qw.2) fun w ↦ n17_unit1 c r LA qw.1 w) &&
    Nat.beq ((inv.map Prod.fst).prod ^ r % r) 0

/-- The check of the Bezout identity `U·A + V·B + G·Q = 1 + ℓ·W` and the digit bounds. -/
def n17_bok (c : N17Ctx) (Ap Bp Up Vp Q W mU mQ : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.mul Up Ap) (Nat.mul Vp Bp)) (Nat.mul c.G Q))
      (Nat.add 1 (Nat.mul c.l W)) &&
    (Nat.beq (Nat.land Up mU) Up && (Nat.beq (Nat.land Vp mU) Vp &&
      (Nat.beq (Nat.land Q mQ) Q && Nat.beq (Nat.land W c.mw) W)))

/-- The Bezout identity for the packed `A_r`, `B_r` and the certificate `U`, `V`. -/
def n17_bez (c : N17Ctx) (K k f d : ℕ) (LA LB : List (ℕ × ℕ)) (U V : List ℕ) : Bool :=
  n17_frc ((2 ^ K) ^ (2 * f)) fun S ↦
  n17_frc (asm S (LA.map Prod.snd)) fun Ap ↦
  n17_frc (asm S (LB.map Prod.snd).reverse) fun Bp ↦
  n17_frc (n17_load k K (d * f) U) fun U1 ↦
  n17_frc (n17_spread (f * K) (2 * f * K) d U1) fun Up ↦
  n17_frc (n17_load k K (d * f) V) fun V1 ↦
  n17_frc (n17_spread (f * K) (2 * f * K) d V1) fun Vp ↦
  n17_frc (c.mF * rep (2 ^ (K * (2 * f))) d) fun mU ↦
  n17_frc (c.mF * rep (2 ^ (K * (2 * f))) (2 * d)) fun mQ ↦
  n17_frc (c.mH * rep (2 ^ (K * (2 * f))) (2 * d)) fun mH2 ↦
  n17_frc (Nat.add (Nat.mul Up Ap) (Nat.mul Vp Bp)) fun P ↦
  n17_frc (n17_dd c P) fun W0 ↦
  n17_bar c mH2 mQ (Nat.sub P (Nat.mul c.l W0)) W0 fun Q W _ ↦
    n17_bok c Ap Bp Up Vp Q W mU mQ

/-- The second half of the check: `u = 1/x`, the coefficients of `B_r`, units, Bezout. -/
def n17_main2 (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ))
    (Y0 : ℕ) (LA : List (ℕ × ℕ)) (U0 : ℕ) : Bool :=
  match n17_vmul c U0 Y0 with
  | none => false
  | some one =>
    match n17_vmul c U0 U0 with
    | none => false
    | some U2 =>
      match n17_seq c U0 U2 d U0 1 with
      | none => false
      | some LB =>
        Nat.beq one 1 && (n17_units c K k f r LA inv && n17_bez c K k f d LA LB U V)

/-- The check with the numbers of `N17Ctx` computed. -/
def n17_main (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ)) : Bool :=
  match n17_vmul c 1 (2 ^ K) with
  | none => false
  | some Y0 =>
    match n17_vmul c Y0 Y0 with
    | none => false
    | some Y2 =>
      match n17_seq c Y0 Y2 d Y0 1 with
      | none => false
      | some LA =>
        match n17_vmul c (LA.getD (d - 1) (0, 0)).1 Y0 with
        | none => false
        | some U0 => n17_main2 c K k f r d U V inv Y0 LA U0

/-- The conditions on the parameters under which no carry occurs. -/
def n17_Cond (r l f K k d G : ℕ) : Prop :=
  r % 2 = 1 ∧ 3 ≤ r ∧ 1 ≤ f ∧ 1 ≤ k ∧ l ≤ 2 ^ k ∧ k + 2 ≤ K ∧
    (4 * d * f + 5 * f + 1) * 4 ^ k < 2 ^ K ∧ G &&& mask K k (f + 1) = G ∧ G / (2 ^ K) ^ f = 1

instance (r l f K k d G : ℕ) : Decidable (n17_Cond r l f K k d G) := by
  unfold n17_Cond; infer_instance

/-- A certificate for the pair `(r, ℓ)`: parameters and the packed `g`, Barrett multiplier,
`U`, `V` (base `2^360` digits of numbers with fields of width `k`), and the inverses of
`x^{r/q} − 1`. -/
structure N17Cert where
  /-- the cofactor `r` -/
  r : ℕ
  /-- the prime `ℓ` -/
  l : ℕ
  /-- the degree of `g` -/
  f : ℕ
  /-- the digit width `K` -/
  K : ℕ
  /-- the width `k` of the reduced digits, `ℓ ≤ 2^k` -/
  k : ℕ
  /-- the shift for the division by `ℓ` -/
  s : ℕ
  /-- `⌊2^s/ℓ⌋ + 1` -/
  mu : ℕ
  /-- the monic `g` -/
  G : List ℕ
  /-- the Barrett multiplier -/
  M : List ℕ
  /-- `U`, `d` rows of `f` digits -/
  U : List ℕ
  /-- `V`, `d` rows of `f` digits -/
  V : List ℕ
  /-- the prime divisors `q` of `r` with the inverses of `x^{r/q} − 1` -/
  inv : List (ℕ × List ℕ)

/-- **The checker.** -/
def n17_chk (C : N17Cert) : Bool :=
  n17_frc C.K fun K ↦ n17_frc C.k fun k ↦ n17_frc C.f fun f ↦ n17_frc C.l fun l ↦
  n17_frc C.r fun r ↦ n17_frc ((r - 1) / 2) fun d ↦
  n17_frc (n17_load k K (f + 1) C.G) fun G ↦
  n17_frc (n17_load k K f C.M) fun Mn ↦
  n17_frc (4 * d * f + 4 * f + 2) fun nt ↦
  n17_frc (mask K k f) fun mk ↦
  n17_frc (mask K (K - k - 1) nt) fun mw ↦
  n17_frc (mask K (K - C.s) nt) fun mq ↦
  n17_frc (2 ^ (f * K) - 1) fun mH ↦
  decide (n17_Cond r l f K k d G) &&
    n17_main ⟨l, G, Mn, C.mu, C.s, mk, mw, mq, f * K, (f - 1) * K, mH⟩ K k f r d C.U C.V C.inv

/-- All certificates of a list pass the check. -/
def n17_AllOk (L : List N17Cert) : Prop := ∀ C ∈ L, n17_chk C = true

lemma n17_allOk_nil : n17_AllOk [] := fun _ h ↦ absurd h List.not_mem_nil

lemma n17_allOk_cons {C : N17Cert} {L : List N17Cert} (h : n17_chk C = true)
    (hL : n17_AllOk L) : n17_AllOk (C :: L) := fun C' h' ↦ by
  rcases List.mem_cons.1 h' with rfl | h'
  · exact h
  · exact hL C' h'

lemma n17_allOk_append {L L' : List N17Cert} (h : n17_AllOk L) (h' : n17_AllOk L') :
    n17_AllOk (L ++ L') := fun C hC ↦ (List.mem_append.1 hC).elim (h C) (h' C)

end MockTheta.N17

end
