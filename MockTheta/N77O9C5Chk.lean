module

public import MockTheta.N77O9C146
public import MockTheta.N17Check
import Mathlib.Tactic

/-!
# v278 Corollary 146 (5): the kernel checker for Theorem 312 (1)

A certificate for `h ≥ 2` is `(h, q, ρ, ρ', ps)`: a prime `q`, `ρ ∈ 𝔽_q` with `ρρ' = 1` of order
`2h` (`ps` the prime divisors of `2h`). The checker `n77_o9_chk` computes the coefficients
`c_n(ρ)`, `c_n(ρ')` (`n < h`) of `Ã_h(T; ρ)`, `B̃_h(T; ρ⁻¹)` modulo `q`, packs them into natural
numbers in base `2^K` (Kronecker substitution, `QSeries.Kron`), runs the extended Euclidean
algorithm on the packed polynomials (all digits reduced modulo `q` at once by a Barrett step;
this part needs no proof) and checks the result: `U·A + V·B = c + q·W` between natural numbers,
with `0 < c < q` and digit bounds, so that `U·Ã_h + V·B̃_h = c` in `𝔽_q[T]`. Soundness is
`n77_o9_chk_sound` in `N77O9C5Sound`.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N17 QSeries.Kron

/-- The digit of `X` at place `d` (base `2^K`, `MK = 2^K − 1`). -/
def n77_o9_top (K MK X d : ℕ) : ℕ := Nat.land (Nat.shiftRight X (Nat.mul d K)) MK

/-- All digits reduced modulo `q` (Barrett; correct for the digits the algorithm produces, not
proved and not needed). -/
def n77_o9_red (q s mu MQ X : ℕ) : ℕ :=
  n17_frc (Nat.land (Nat.shiftRight (Nat.mul X mu) s) MQ) fun Qt ↦ Nat.sub X (Nat.mul q Qt)

/-- The degree of `X`: the largest place `≤ d` with a nonzero digit, or `0`. -/
def n77_o9_nd (K MK X : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | f + 1, d => cond (Nat.beq d 0) 0
      (cond (Nat.beq (n77_o9_top K MK X d) 0)
        (n17_frc (Nat.sub d 1) fun d' ↦ n77_o9_nd K MK X f d') d)

/-- The extended Euclidean algorithm on packed polynomials: `R₀ = U₀A + V₀B`,
`R₁ = U₁A + V₁B`; returns `(U, V, c)` with (if all goes well) `UA + VB = c` a constant. -/
def n77_o9_eu (q K MK s mu MQ : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _, _, _, _ => none
  | f + 1, R0, U0, V0, d0, R1, U1, V1, d1 =>
    n17_frc (n77_o9_nd K MK R1 d1 d1) fun e1 ↦
    cond (Nat.beq e1 0)
      (n17_frc (Nat.land R1 MK) fun c ↦ cond (Nat.beq c 0) none (some (U1, V1, c)))
      (n17_frc (n77_o9_nd K MK R0 d0 d0) fun e0 ↦
        cond (Nat.blt e0 e1)
          (n77_o9_eu q K MK s mu MQ f R1 U1 V1 e1 R0 U0 V0 e0)
          (n17_frc (n77_o9_top K MK R0 e0) fun a ↦
            n17_frc (n77_o9_top K MK R1 e1) fun b ↦
            n17_frc (Nat.sub q a) fun m ↦
            n17_frc (Nat.mul (Nat.sub e0 e1) K) fun sh ↦
            n17_frc (n77_o9_red q s mu MQ
              (Nat.add (Nat.mul b R0) (Nat.shiftLeft (Nat.mul m R1) sh))) fun R0' ↦
            n17_frc (n77_o9_red q s mu MQ
              (Nat.add (Nat.mul b U0) (Nat.shiftLeft (Nat.mul m U1) sh))) fun U0' ↦
            n17_frc (n77_o9_red q s mu MQ
              (Nat.add (Nat.mul b V0) (Nat.shiftLeft (Nat.mul m V1) sh))) fun V0' ↦
            n77_o9_eu q K MK s mu MQ f R0' U0' V0' e0 R1 U1 V1 e1))

/-- The residues `c_j(y) mod q`, `j = 0, …, n − 1`, from `p = y^{2j₀+1}`, `c = c_{j₀}(y)`
(`y2 = y² mod q`), by `c_{j+1}(y) = c_j(y)·y^{2j+2}·(y^{2j+1} − 1)`. -/
def n77_o9_cl (q y y2 : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, p, c =>
    n17_frc (Nat.mod (Nat.mul p y2) q) fun p' ↦
    n17_frc (Nat.mod (Nat.mul (Nat.mod (Nat.mul c (Nat.mod (Nat.mul p y) q)) q)
      (Nat.mod (Nat.add p (Nat.sub q 1)) q)) q) fun c' ↦
    c :: n77_o9_cl q y y2 n p' c'

/-- The final check: `U·A + V·B = c + q·W`, `0 < c < q`, digit bounds. -/
def n77_o9_fin (q h K k Ap Bp U V c : ℕ) : Bool :=
  Nat.blt 0 c && Nat.blt c q && Nat.beq (Nat.land U (mask K k h)) U &&
    Nat.beq (Nat.land V (mask K k h)) V &&
    n17_frc (Nat.add (Nat.mul U Ap) (Nat.mul V Bp)) fun P ↦
    n17_frc (Nat.div (Nat.sub P c) q) fun W ↦
    Nat.beq (Nat.add c (Nat.mul q W)) P &&
      Nat.beq (Nat.land W (mask K (K - k - 1) (2 * h))) W

/-- Trial division up to `1000²`. -/
def n77_o9_pr (q : ℕ) : Bool := Nat.ble 2 q && n17_prA q 1000 2

/-- `ρ` has order exactly `2h` modulo `q`: `ρ^{2h} = 1`, `ρ^{2h/p} ≠ 1` for the primes `p ∈ ps`,
and every prime divisor of `2h` is in `ps`. -/
def n77_o9_ord (q h ρ : ℕ) (ps : List ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.pow ρ (2 * h)) q) 1 &&
    (ps.all fun p ↦ n77_o9_pr p && Nat.beq (Nat.mod (2 * h) p) 0 &&
      !Nat.beq (Nat.mod (Nat.pow ρ (2 * h / p)) q) 1) &&
    Nat.beq (Nat.mod (Nat.pow ps.prod (2 * h)) (2 * h)) 0

/-- The parameters: digit width `K = 4k + 4` for `q ≤ 2^k`, Barrett shift `s = 3k + 2`. -/
def n77_o9_Cond (q h k K : ℕ) : Prop :=
  2 ≤ h ∧ 2 ≤ q ∧ q ≤ 2 ^ k ∧ 1 ≤ k ∧ k + 2 ≤ K ∧ 2 * h * 4 ^ k < 2 ^ K

instance (q h k K : ℕ) : Decidable (n77_o9_Cond q h k K) := by
  unfold n77_o9_Cond; infer_instance

/-- A certificate: `h`, `q`, `ρ`, `ρ'`, the prime divisors of `2h`. -/
abbrev N77O9Cert := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- **The checker.** -/
def n77_o9_chk (C : N77O9Cert) : Bool :=
  n17_frc C.1 fun h ↦ n17_frc C.2.1 fun q ↦ n17_frc C.2.2.1 fun ρ ↦ n17_frc C.2.2.2.1 fun ρ' ↦
  n17_frc (Nat.log2 q + 1) fun k ↦ n17_frc (4 * k + 4) fun K ↦
  n17_frc (3 * k + 2) fun s ↦ n17_frc (2 ^ s / q + 1) fun mu ↦
  n17_frc (2 ^ K - 1) fun MK ↦ n17_frc (mask K (K - s) (2 * h + 2)) fun MQ ↦
  decide (n77_o9_Cond q h k K) && n77_o9_pr q && Nat.beq (Nat.mod (Nat.mul ρ ρ') q) 1 &&
    n77_o9_ord q h ρ C.2.2.2.2 &&
  n17_frc (asm (2 ^ K) (n77_o9_cl q ρ (Nat.mod (Nat.mul ρ ρ) q) h ρ 1)) fun Ap ↦
  n17_frc (asm (2 ^ K) (n77_o9_cl q ρ' (Nat.mod (Nat.mul ρ' ρ') q) h ρ' 1).reverse) fun Bp ↦
  match n77_o9_eu q K MK s mu MQ (4 * h + 4) Ap 1 0 (h - 1) Bp 0 1 (h - 1) with
  | none => false
  | some (U, V, c) => n77_o9_fin q h K k Ap Bp U V c

end MockTheta.N77
