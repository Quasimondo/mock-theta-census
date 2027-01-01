module

public import MockTheta.N17Check
import Mathlib.Tactic

/-!
# v261 Observation M106: the checker of Corollary 125 (4) without large `Nat.pow`

The kernel refuses to evaluate `Nat.pow` when the result has more than `2^24` bits. The checker
`N17.n17_chk` computes the masks of the Bezout step as `rep (2^K) n = ((2^K)^n − 1)/(2^K − 1)` and
the spreading masks with `Nat.pow 2 e`; for `(r, ℓ) = (841, 5)`, `(1257, 5)` (one Frobenius orbit
of degree `406`, `418`) these powers exceed that size, while products of numbers of that size
are no problem. `n77_ww_chk` is the same checker with every such power `2^e` computed as
`Nat.shiftLeft 1 e`, and the packing of the rows of `A_r`, `B_r` (`QSeries.Kron.asm`) is done by
rounds of pairs (`n77_ww_asmB`), which keeps the memory of the kernel linear in the size of the
numbers; `n77_ww_chk_eq` shows that it is equal to `N17.n17_chk`, so the soundness
theorems for `n17_chk` apply to it unchanged.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N17 QSeries.Kron

/-- `2^e`, computed by a shift. -/
def n77_ww_p2 (e : ℕ) : ℕ := Nat.shiftLeft 1 e

lemma n77_ww_p2_eq (e : ℕ) : n77_ww_p2 e = Nat.pow 2 e := by
  change 1 <<< e = 2 ^ e
  rw [Nat.shiftLeft_eq, one_mul]

/-- `rep (2^K) n`, computed with shifts. -/
def n77_ww_rep2 (K n : ℕ) : ℕ := (n77_ww_p2 (K * n) - 1) / (n77_ww_p2 K - 1)

lemma n77_ww_rep2_eq (K n : ℕ) : n77_ww_rep2 K n = rep (Nat.pow 2 K) n := by
  rw [n77_ww_rep2, rep, n77_ww_p2_eq, n77_ww_p2_eq]
  change (2 ^ (K * n) - 1) / (2 ^ K - 1) = ((2 ^ K) ^ n - 1) / (2 ^ K - 1)
  rw [pow_mul]

/-- `mask K k n`, computed with shifts. -/
def n77_ww_mask (K k n : ℕ) : ℕ := (2 ^ k - 1) * n77_ww_rep2 K n

lemma n77_ww_mask_eq (K k n : ℕ) : n77_ww_mask K k n = mask K k n := by
  rw [n77_ww_mask, n77_ww_rep2_eq, mask]; rfl

/-- `N17.n17_sprR` with shifts. -/
def n77_ww_sprR (w K n b x : ℕ) : ℕ :=
  n17_frc (Nat.mul (Nat.sub (n77_ww_p2 (Nat.mul b w)) 1) (n77_ww_rep2 (Nat.mul (Nat.mul 2 b) K)
    (Nat.div (Nat.sub (Nat.add n (Nat.mul 2 b)) 1) (Nat.mul 2 b)))) fun Mlo ↦
  Nat.add (Nat.land x Mlo) (Nat.shiftLeft (Nat.land x (Nat.shiftLeft Mlo (Nat.mul b w)))
    (Nat.mul b (Nat.sub K w)))

lemma n77_ww_sprR_eq (w K n b x : ℕ) : n77_ww_sprR w K n b x = n17_sprR w K n b x := by
  rw [n77_ww_sprR, n17_sprR, n77_ww_p2_eq, n77_ww_rep2_eq]

/-- `N17.n17_spr` with shifts. -/
def n77_ww_spr (w K n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => n17_frc (n77_ww_sprR w K n (n77_ww_p2 j) x) fun y ↦ n77_ww_spr w K n j y

lemma n77_ww_spr_eq (w K n : ℕ) : ∀ j x, n77_ww_spr w K n j x = n17_spr w K n j x
  | 0, x => rfl
  | j + 1, x => by
    rw [n77_ww_spr, n17_spr, n17_frc_eq, n17_frc_eq, n77_ww_sprR_eq, n77_ww_p2_eq,
      n77_ww_spr_eq w K n j]

/-- `N17.n17_spread` with shifts. -/
def n77_ww_spread (w K n x : ℕ) : ℕ := n77_ww_spr w K n (n17_lg n 16) x

lemma n77_ww_spread_eq (w K n x : ℕ) : n77_ww_spread w K n x = n17_spread w K n x :=
  n77_ww_spr_eq w K n _ x

/-- `N17.n17_load` with shifts. -/
def n77_ww_load (w K n : ℕ) (L : List ℕ) : ℕ :=
  n17_frc (n17_comb L 0) fun x ↦ n77_ww_spread w K n x

lemma n77_ww_load_eq (w K n : ℕ) (L : List ℕ) : n77_ww_load w K n L = n17_load w K n L := by
  rw [n77_ww_load, n17_load, n17_frc_eq, n17_frc_eq, n77_ww_spread_eq]

/-- One round of balanced packing: adjacent rows `a, b` become `a + S·b`. -/
def n77_ww_pr (S : ℕ) : List ℕ → List ℕ
  | a :: b :: L => Nat.add a (Nat.mul S b) :: n77_ww_pr S L
  | L => L

lemma n77_ww_asm_pr (S : ℕ) : ∀ L : List ℕ, asm (S * S) (n77_ww_pr S L) = asm S L
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    simp only [n77_ww_pr, asm, Nat.add_eq, Nat.mul_eq, n77_ww_asm_pr S L]
    ring

/-- `QSeries.Kron.asm S L` computed by rounds of pairs (the kernel keeps no long chain of partial
sums). -/
def n77_ww_asmB : ℕ → ℕ → List ℕ → ℕ
  | 0, S, L => asm S L
  | _ + 1, _, [] => 0
  | _ + 1, _, [a] => a
  | fuel + 1, S, a :: b :: L => n77_ww_asmB fuel (Nat.mul S S) (n77_ww_pr S (a :: b :: L))

lemma n77_ww_asmB_eq : ∀ (fuel S : ℕ) (L : List ℕ), n77_ww_asmB fuel S L = asm S L
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, S, [a] => by simp [n77_ww_asmB, asm]
  | fuel + 1, S, a :: b :: L => by
    rw [n77_ww_asmB, n77_ww_asmB_eq fuel, Nat.mul_eq, n77_ww_asm_pr]

/-- `N17.n17_bez` with shifts. -/
def n77_ww_bez (c : N17Ctx) (K k f d : ℕ) (LA LB : List (ℕ × ℕ)) (U V : List ℕ) : Bool :=
  n17_frc ((2 ^ K) ^ (2 * f)) fun S ↦
  n17_frc (n77_ww_asmB 20 S (LA.map Prod.snd)) fun Ap ↦
  n17_frc (n77_ww_asmB 20 S (LB.map Prod.snd).reverse) fun Bp ↦
  n17_frc (n77_ww_load k K (d * f) U) fun U1 ↦
  n17_frc (n77_ww_spread (f * K) (2 * f * K) d U1) fun Up ↦
  n17_frc (n77_ww_load k K (d * f) V) fun V1 ↦
  n17_frc (n77_ww_spread (f * K) (2 * f * K) d V1) fun Vp ↦
  n17_frc (c.mF * n77_ww_rep2 (K * (2 * f)) d) fun mU ↦
  n17_frc (c.mF * n77_ww_rep2 (K * (2 * f)) (2 * d)) fun mQ ↦
  n17_frc (c.mH * n77_ww_rep2 (K * (2 * f)) (2 * d)) fun mH2 ↦
  n17_frc (Nat.add (Nat.mul Up Ap) (Nat.mul Vp Bp)) fun P ↦
  n17_frc (n17_dd c P) fun W0 ↦
  n17_bar c mH2 mQ (Nat.sub P (Nat.mul c.l W0)) W0 fun Q W _ ↦
    n17_bok c Ap Bp Up Vp Q W mU mQ

lemma n77_ww_bez_eq (c : N17Ctx) (K k f d : ℕ) (LA LB : List (ℕ × ℕ)) (U V : List ℕ) :
    n77_ww_bez c K k f d LA LB U V = n17_bez c K k f d LA LB U V := by
  simp only [n77_ww_bez, n17_bez, n17_frc_eq, n77_ww_load_eq, n77_ww_spread_eq, n77_ww_rep2_eq,
    n77_ww_asmB_eq]
  rfl

/-- `N17.n17_main2` with shifts. -/
def n77_ww_main2 (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ))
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
        Nat.beq one 1 && (n17_units c K k f r LA inv && n77_ww_bez c K k f d LA LB U V)

lemma n77_ww_main2_eq (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ))
    (Y0 : ℕ) (LA : List (ℕ × ℕ)) (U0 : ℕ) :
    n77_ww_main2 c K k f r d U V inv Y0 LA U0 = n17_main2 c K k f r d U V inv Y0 LA U0 := by
  simp only [n77_ww_main2, n17_main2, n77_ww_bez_eq]
  rfl

/-- `N17.n17_main` with shifts. -/
def n77_ww_main (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ)) : Bool :=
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
        | some U0 => n77_ww_main2 c K k f r d U V inv Y0 LA U0

lemma n77_ww_main_eq (c : N17Ctx) (K k f r d : ℕ) (U V : List ℕ) (inv : List (ℕ × List ℕ)) :
    n77_ww_main c K k f r d U V inv = n17_main c K k f r d U V inv := by
  simp only [n77_ww_main, n17_main, n77_ww_main2_eq]
  rfl

/-- **The checker** `N17.n17_chk`, with shifts in place of large powers. -/
def n77_ww_chk (C : N17Cert) : Bool :=
  n17_frc C.K fun K ↦ n17_frc C.k fun k ↦ n17_frc C.f fun f ↦ n17_frc C.l fun l ↦
  n17_frc C.r fun r ↦ n17_frc ((r - 1) / 2) fun d ↦
  n17_frc (n17_load k K (f + 1) C.G) fun G ↦
  n17_frc (n17_load k K f C.M) fun Mn ↦
  n17_frc (4 * d * f + 4 * f + 2) fun nt ↦
  n17_frc (mask K k f) fun mk ↦
  n17_frc (n77_ww_mask K (K - k - 1) nt) fun mw ↦
  n17_frc (n77_ww_mask K (K - C.s) nt) fun mq ↦
  n17_frc (2 ^ (f * K) - 1) fun mH ↦
  decide (n17_Cond r l f K k d G) &&
    n77_ww_main ⟨l, G, Mn, C.mu, C.s, mk, mw, mq, f * K, (f - 1) * K, mH⟩ K k f r d C.U C.V
      C.inv

/-- The checker with shifts is the checker of `N17`. -/
theorem n77_ww_chk_eq (C : N17Cert) : n77_ww_chk C = n17_chk C := by
  simp only [n77_ww_chk, n17_chk, n17_frc_eq, n77_ww_mask_eq, n77_ww_main_eq]

end MockTheta.N77

end
