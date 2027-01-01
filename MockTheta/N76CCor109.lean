module

public import MockTheta.Z2Frob
import Mathlib.Tactic

/-!
# v246 Corollary 109: the finite-field certificate for `(★)`

`(★)`: `gcd(Q_m, Q*_m) = 1` for `5 ∤ m` and `(u − η)(u − η^{−1})` for `5 ∣ m`, `m ≥ 5` odd.
The proof of Corollary 109 reduces `Q_m(u; ζ)` along `ζ ↦ q`, `q ∈ 𝔽_p` of exact order `m`,
`p ≡ 1 (mod m)`, and checks one gcd over `𝔽_p`. Here the check is a Bézout identity
`s Q_m + t Q*_m = F_m` in `𝔽_p[u]` (`F_m = 1`, resp. `(u − q^{(m+1)/2})(u − q^{(m−1)/2})`),
evaluated by the kernel (`decide +kernel`) on coefficient lists:

* `n76_c109_Q`: the coefficients of `Q_m(u; q)` mod `p`, from the `q`-Pascal triangle;
* `n76_c109_cert m p q Q s t`: `m < p`, `q` has order `m` mod `p`, and `s Q + t Q* ≡ F_m`
  coefficientwise mod `p`; the products are taken in `ℕ` by Kronecker substitution at
  `B = 2^48` (one big-number product each; no carries, as the coefficient sums are `< B`);
* `n76_c109_chk m p q`: `cert` with `s`, `t` from an extended Euclidean algorithm run by the
  kernel (not verified: only its output enters, through `cert`);
* `n76_c109_sound`: soundness of `cert` in `(ZMod p)[X]`;
* `n76_c109_star`: from a successful check to `(★)` over `ℂ` for every primitive `m`-th root
  `ζ`, through a prime `𝔓` of the algebraic integers above `p` with `ζ ≡ q (mod 𝔓)` and
  `zf_lift_coprime` (`Z2Frob.lean`).

The functions evaluated by the kernel are written with `List.rec`/`Nat.rec` and the raw `Nat`
operations, which the kernel reduces with less time and memory than structural recursion.
-/

@[expose] public section

open Polynomial Finset MockTheta.Z2

namespace MockTheta.N76

/-! ### Kernel arithmetic on coefficient lists (lowest degree first) -/

/-- Entry `i` of a list (default `0`). -/
noncomputable def n76_c109_get (l : List ℕ) : ℕ → ℕ :=
  @List.rec ℕ (fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
    (fun x _ ih i ↦ @Nat.casesOn (fun _ ↦ ℕ) i x fun j ↦ ih j) l

/-- One step of the `q`-Pascal rule: entries `a_k + c_k b_k` mod `p`. -/
noncomputable def n76_c109_stp (p : ℕ) (a : List ℕ) : List ℕ → List ℕ → List ℕ :=
  @List.rec ℕ (fun _ ↦ List ℕ → List ℕ → List ℕ) (fun _ _ ↦ [])
    (fun x _ ih t qs ↦ @List.casesOn ℕ (fun _ ↦ List ℕ) t []
      fun b t' ↦ @List.casesOn ℕ (fun _ ↦ List ℕ) qs []
        fun c qs' ↦ Nat.mod (Nat.add x (Nat.mul c b)) p :: ih t' qs') a

/-- `[q, q², …, q^L]` mod `p`. -/
def n76_c109_pows (p q L : ℕ) : List ℕ :=
  (List.range L).map fun k ↦ Nat.mod (Nat.pow q (k + 1)) p

/-- Row `n` of the `q`-Pascal triangle mod `p`, entries `k < L`. -/
noncomputable def n76_c109_row (p q L n : ℕ) : List ℕ :=
  @Nat.rec (fun _ ↦ List ℕ) (1 :: List.replicate (L - 1) 0)
    (fun _ r ↦ 1 :: n76_c109_stp p r r.tail (n76_c109_pows p q L)) n

/-- The coefficients `c_0, …, c_d` of `Q_m(u; q)` mod `p`, `d = (m − 1)/2`. -/
noncomputable def n76_c109_Q (m p q : ℕ) : List ℕ :=
  (List.range ((m - 1) / 2 + 1)).map fun i ↦
    Nat.mod (Nat.mul (Nat.mod (Nat.pow q (Nat.mod (i ^ 2 + i + (m - 1) / 2 * i) m)) p)
      (n76_c109_get (n76_c109_row p q ((m - 1) / 2 + 1) (m - 1 - i)) i)) p

/-- `q^k ≢ 1 (mod p)` for `1 ≤ k ≤ j`. -/
noncomputable def n76_c109_ord (p q j : ℕ) : Bool :=
  @Nat.rec (fun _ ↦ Bool) true
    (fun j ih ↦ (Nat.beq (Nat.mod (Nat.pow q (j + 1)) p) 1).not.and ih) j

/-- `F_m`: `[ab, −a−b, 1]` with `a = q^{(m+1)/2}`, `b = q^{(m−1)/2}` if `5 ∣ m`, else `[1]`. -/
def n76_c109_F (m p q : ℕ) : List ℕ :=
  if m % 5 = 0 then
    [Nat.mod (Nat.mul (Nat.mod (Nat.pow q ((m + 1) / 2)) p) (Nat.mod (Nat.pow q ((m - 1) / 2)) p))
      p, Nat.mod (Nat.sub (2 * p) (Nat.add (Nat.mod (Nat.pow q ((m + 1) / 2)) p)
        (Nat.mod (Nat.pow q ((m - 1) / 2)) p))) p, 1]
  else [1]

/-- Kronecker substitution `Σ lᵢ Bⁱ` (and the sum of the entries for `B = 1`). -/
noncomputable def n76_c109_enc (B : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ ↦ ℕ) 0 (fun x _ ih ↦ Nat.add x (Nat.mul B ih)) l

/-- All entries vanish mod `p`. -/
noncomputable def n76_c109_zero (p : ℕ) (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ ↦ Bool) true (fun x _ ih ↦ (Nat.beq (Nat.mod x p) 0).and ih) l

/-- The first `K` base-`B` digits of `N` agree with `F` mod `p`, and `N < B^K`. -/
noncomputable def n76_c109_dig (p B K : ℕ) : ℕ → List ℕ → Bool :=
  @Nat.rec (fun _ ↦ ℕ → List ℕ → Bool) (fun N F ↦ (Nat.beq N 0).and (n76_c109_zero p F))
    (fun _ ih N F ↦ (Nat.beq (Nat.mod (Nat.mod N B) p) (Nat.mod (F.headD 0) p)).and
      (ih (Nat.div N B) F.tail)) K

/-- The Kronecker base `2^48`. -/
def n76_c109_B : ℕ := 281474976710656

/-- The verified certificate: `m < p`, `q` of order `m` mod `p`, and `s Q + t Q^rev ≡ F_m`
coefficientwise mod `p` (Kronecker substitution, with the no-carry bound). -/
noncomputable def n76_c109_cert (m p q : ℕ) (Q s t : List ℕ) : Bool :=
  (Nat.blt m p).and ((Nat.beq (Nat.mod (Nat.pow q m) p) 1).and ((n76_c109_ord p q (m - 1)).and
    ((Nat.blt (Nat.add (Nat.mul (n76_c109_enc 1 s) (n76_c109_enc 1 Q))
      (Nat.mul (n76_c109_enc 1 t) (n76_c109_enc 1 Q.reverse))) n76_c109_B).and
    (n76_c109_dig p n76_c109_B (m + 8)
      (Nat.add (Nat.mul (n76_c109_enc n76_c109_B s) (n76_c109_enc n76_c109_B Q))
        (Nat.mul (n76_c109_enc n76_c109_B t) (n76_c109_enc n76_c109_B Q.reverse)))
      (n76_c109_F m p q)))))

/-! ### The unverified extended Euclidean algorithm (only its output is checked) -/

/-- Length. -/
noncomputable def n76_c109_len (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ ↦ ℕ) 0 (fun _ _ ih ↦ Nat.succ ih) l

/-- `b^e · acc mod p` by repeated squaring (`f` steps). -/
noncomputable def n76_c109_pm (p f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ ↦ ℕ → ℕ → ℕ → ℕ) (fun _ _ acc ↦ acc)
    (fun _ ih b e acc ↦ ih (Nat.mod (Nat.mul b b) p) (Nat.div e 2)
      (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) p) acc)) f

/-- `x^{p−2} mod p`. -/
noncomputable def n76_c109_inv (p x : ℕ) : ℕ := n76_c109_pm p 32 x (p - 2) 1

/-- Scalar multiple mod `p`. -/
noncomputable def n76_c109_scale (p c : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ ↦ List ℕ) [] (fun x _ ih ↦ Nat.mod (Nat.mul c x) p :: ih) l

/-- `a − c b` mod `p` (lowest degree first). -/
noncomputable def n76_c109_subAl (p c : ℕ) (b : List ℕ) : List ℕ → List ℕ :=
  @List.rec ℕ (fun _ ↦ List ℕ → List ℕ) (fun a ↦ a)
    (fun y _ ih a ↦ @List.casesOn ℕ (fun _ ↦ List ℕ) a
      (Nat.mod (Nat.sub p (Nat.mod (Nat.mul c y) p)) p :: ih [])
      fun x l ↦ Nat.mod (Nat.sub (Nat.add x p) (Nat.mod (Nat.mul c y) p)) p :: ih l) b

/-- `a − c X^k b` mod `p` (lowest degree first). -/
noncomputable def n76_c109_subSh (p c : ℕ) (b : List ℕ) (k : ℕ) : List ℕ → List ℕ :=
  @Nat.rec (fun _ ↦ List ℕ → List ℕ) (fun a ↦ n76_c109_subAl p c b a)
    (fun _ ih a ↦ @List.casesOn ℕ (fun _ ↦ List ℕ) a (0 :: ih []) fun x l ↦ x :: ih l) k

/-- `a − c b` mod `p` aligned at the leading coefficient (highest degree first). -/
noncomputable def n76_c109_subHi (p c : ℕ) (a : List ℕ) : List ℕ → List ℕ :=
  @List.rec ℕ (fun _ ↦ List ℕ → List ℕ) (fun _ ↦ [])
    (fun x l ih b ↦ @List.casesOn ℕ (fun _ ↦ List ℕ) b (x :: l)
      fun y m ↦ Nat.mod (Nat.sub (Nat.add x p) (Nat.mod (Nat.mul c y) p)) p :: ih m) a

/-- Drop leading zeros (highest degree first). -/
noncomputable def n76_c109_dropZ (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ ↦ List ℕ) [] (fun x l ih ↦ cond (Nat.beq x 0) ih (x :: l)) l

/-- Extended Euclid with fuel `f`: remainders highest degree first, cofactors lowest first. -/
noncomputable def n76_c109_xgcd (p f : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ →
    List ℕ → List ℕ × List ℕ × List ℕ :=
  @Nat.rec (fun _ ↦ List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ →
      List ℕ × List ℕ × List ℕ)
    (fun r0 s0 t0 _ _ _ ↦ (r0, s0, t0))
    (fun _ ih r0 s0 t0 r1 s1 t1 ↦ @List.casesOn ℕ (fun _ ↦ List ℕ × List ℕ × List ℕ) r1
      (r0, s0, t0) fun b0 _ ↦
        cond (Nat.blt (n76_c109_len r0) (n76_c109_len r1)) (ih r1 s1 t1 r0 s0 t0)
          (let c := Nat.mod (Nat.mul (r0.headD 0) (n76_c109_inv p b0)) p
           let k := Nat.sub (n76_c109_len r0) (n76_c109_len r1)
           ih (n76_c109_dropZ (n76_c109_subHi p c r0 r1)) (n76_c109_subSh p c s1 k s0)
             (n76_c109_subSh p c t1 k t0) r1 s1 t1)) f

/-- The checker: `cert` for the normalised cofactors of the extended Euclidean algorithm. -/
noncomputable def n76_c109_chk (m p q : ℕ) : Bool :=
  let Q := n76_c109_Q m p q
  let r := n76_c109_xgcd p (4 * m + 8) Q.reverse [1] [] Q [] [1]
  let c := n76_c109_inv p (r.1.headD 0)
  n76_c109_cert m p q Q (n76_c109_scale p c r.2.1) (n76_c109_scale p c r.2.2)

/-! ### Soundness -/

section Sound

variable {p : ℕ}

/-- `Σ lᵢ Xⁱ` in `(ZMod p)[X]`. -/
noncomputable def n76_c109_ofL (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | a :: l => C (a : ZMod p) + X * n76_c109_ofL p l

/-- `Σ lᵢ Xⁱ` in `ℕ[X]`. -/
noncomputable def n76_c109_ofN : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => C a + X * n76_c109_ofN l

lemma n76_c109_ofL_eq : ∀ l : List ℕ,
    n76_c109_ofL p l = (n76_c109_ofN l).map (Nat.castRingHom (ZMod p))
  | [] => by simp [n76_c109_ofL, n76_c109_ofN]
  | a :: l => by simp [n76_c109_ofL, n76_c109_ofN, n76_c109_ofL_eq l]

lemma n76_c109_enc_eq (B : ℕ) : ∀ l : List ℕ, n76_c109_enc B l = (n76_c109_ofN l).eval B
  | [] => by simp [n76_c109_ofN]; rfl
  | a :: l => by
    rw [n76_c109_ofN, eval_add, eval_mul, eval_X, eval_C, ← n76_c109_enc_eq B l]; rfl

lemma n76_c109_coeff_le (P : ℕ[X]) (x k : ℕ) : P.coeff k * x ^ k ≤ P.eval x := by
  rw [eval_eq_sum_range]
  by_cases hk : k ≤ P.natDegree
  · exact single_le_sum (f := fun i ↦ P.coeff i * x ^ i) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact Nat.zero_le _

lemma n76_c109_ofL_zero : ∀ a : List ℕ, n76_c109_zero p a = true → n76_c109_ofL p a = 0
  | [], _ => rfl
  | a :: l, h => by
    change ((Nat.beq (a % p) 0).and (n76_c109_zero p l)) = true at h
    rw [Bool.and_eq_true] at h
    have ha : (a : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1)
    simp [n76_c109_ofL, ha, n76_c109_ofL_zero l h.2]

lemma n76_c109_dig_spec {B : ℕ} (hB : 0 < B) : ∀ (K : ℕ) (P : ℕ[X]) (F : List ℕ),
    (∀ i, P.coeff i < B) → n76_c109_dig p B K (P.eval B) F = true →
      P.map (Nat.castRingHom (ZMod p)) = n76_c109_ofL p F
  | 0, P, F, _, h => by
    change ((Nat.beq (P.eval B) 0).and (n76_c109_zero p F)) = true at h
    rw [Bool.and_eq_true] at h
    have h0 := Nat.eq_of_beq_eq_true h.1
    have hP : P = 0 := by
      ext i
      have := n76_c109_coeff_le P B i
      rw [h0] at this
      simp only [nonpos_iff_eq_zero, mul_eq_zero, pow_eq_zero_iff', hB.ne', false_and,
        or_false] at this
      simpa using this
    rw [hP, Polynomial.map_zero, n76_c109_ofL_zero F h.2]
  | K + 1, P, F, hc, h => by
    change ((Nat.beq (P.eval B % B % p) (F.headD 0 % p)).and
      (n76_c109_dig p B K (P.eval B / B) F.tail)) = true at h
    rw [Bool.and_eq_true] at h
    have hP := divX_mul_X_add P
    have he : P.eval B = (divX P).eval B * B + P.coeff 0 := by
      conv_lhs => rw [← hP]
      simp
    have hmod : P.eval B % B = P.coeff 0 := by
      rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hc 0)]
    have hdiv : P.eval B / B = (divX P).eval B := by
      rw [he, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hc 0), zero_add]
    rw [hmod, hdiv] at h
    have ih := n76_c109_dig_spec hB K (divX P) F.tail (fun i ↦ by rw [coeff_divX]; exact hc _)
      h.2
    have h1 : ((P.coeff 0 : ℕ) : ZMod p) = ((F.headD 0 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.eq_of_beq_eq_true h.1)
    rw [← hP, Polynomial.map_add, Polynomial.map_mul, ih, map_X, map_C, eq_natCast, h1]
    rcases F with _ | ⟨a, l⟩
    · simp [n76_c109_ofL]
    · simp only [n76_c109_ofL, List.headD_cons, List.tail_cons]; ring

/-- Soundness of the Kronecker step. -/
lemma n76_c109_kron {K : ℕ} {Q Qs s t F : List ℕ}
    (hb : n76_c109_enc 1 s * n76_c109_enc 1 Q + n76_c109_enc 1 t * n76_c109_enc 1 Qs <
      n76_c109_B)
    (hd : n76_c109_dig p n76_c109_B K (n76_c109_enc n76_c109_B s * n76_c109_enc n76_c109_B Q +
      n76_c109_enc n76_c109_B t * n76_c109_enc n76_c109_B Qs) F = true) :
    n76_c109_ofL p s * n76_c109_ofL p Q + n76_c109_ofL p t * n76_c109_ofL p Qs =
      n76_c109_ofL p F := by
  set P := n76_c109_ofN s * n76_c109_ofN Q + n76_c109_ofN t * n76_c109_ofN Qs
  have hc : ∀ i, P.coeff i < n76_c109_B := by
    intro i
    have := n76_c109_coeff_le P 1 i
    rw [one_pow, mul_one] at this
    refine lt_of_le_of_lt this ?_
    simpa [P, n76_c109_enc_eq] using hb
  have := n76_c109_dig_spec (p := p) (by norm_num [n76_c109_B]) K P F hc
    (by simpa [P, n76_c109_enc_eq] using hd)
  rw [← this]
  simp [P, n76_c109_ofL_eq]

lemma n76_c109_ofL_sum : ∀ l : List ℕ,
    n76_c109_ofL p l = ∑ i ∈ range l.length, C ((l.getD i 0 : ℕ) : ZMod p) * X ^ i
  | [] => by simp [n76_c109_ofL]
  | a :: l => by
    rw [n76_c109_ofL, n76_c109_ofL_sum l, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring

/-! #### The `q`-Pascal triangle -/

lemma n76_c109_get_eq : ∀ (l : List ℕ) (i : ℕ), n76_c109_get l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => n76_c109_get_eq l i

lemma n76_c109_stp_cons (a b c : ℕ) (l t qs : List ℕ) : n76_c109_stp p (a :: l) (b :: t) (c :: qs) =
    (a + c * b) % p :: n76_c109_stp p l t qs := rfl

lemma n76_c109_stp_length : ∀ a t qs : List ℕ,
    (n76_c109_stp p a t qs).length = min a.length (min t.length qs.length)
  | a :: l, b :: t, c :: qs => by
    rw [n76_c109_stp_cons]
    simp only [List.length_cons, n76_c109_stp_length l t qs]
    omega
  | [], _, _ => by simp; rfl
  | _ :: _, [], _ => by simp; rfl
  | _ :: _, _ :: _, [] => by simp; rfl

lemma n76_c109_stp_getD : ∀ (a t qs : List ℕ) (k : ℕ), k < a.length → k < t.length →
    k < qs.length → (n76_c109_stp p a t qs).getD k 0 =
      (a.getD k 0 + qs.getD k 0 * t.getD k 0) % p
  | a :: l, b :: t, c :: qs, 0, _, _, _ => by rw [n76_c109_stp_cons]; simp
  | a :: l, b :: t, c :: qs, k + 1, h1, h2, h3 => by
    rw [n76_c109_stp_cons]
    simp only [List.getD_cons_succ]
    exact n76_c109_stp_getD l t qs k (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h

lemma n76_c109_pows_getD (q L : ℕ) {k : ℕ} (hk : k < L) :
    (n76_c109_pows p q L).getD k 0 = q ^ (k + 1) % p := by
  simp [n76_c109_pows, List.getD_eq_getElem?_getD, hk]; rfl

lemma n76_c109_row_spec (q L : ℕ) (hL : 1 ≤ L) : ∀ n : ℕ,
    (n76_c109_row p q L n).length = L ∧ ∀ k < L,
      (((n76_c109_row p q L n).getD k 0 : ℕ) : ZMod p) = qChoose (q : ZMod p) n k
  | 0 => by
    have e : n76_c109_row p q L 0 = 1 :: List.replicate (L - 1) 0 := rfl
    refine ⟨by rw [e]; simp; omega, fun k hk ↦ ?_⟩
    rw [e]
    rcases k with _ | k
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
  | n + 1 => by
    obtain ⟨hl, hv⟩ := n76_c109_row_spec q L hL n
    have e : n76_c109_row p q L (n + 1) = 1 :: n76_c109_stp p (n76_c109_row p q L n)
      (n76_c109_row p q L n).tail (n76_c109_pows p q L) := rfl
    have hpl : (n76_c109_pows p q L).length = L := by simp [n76_c109_pows]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [e, List.length_cons, n76_c109_stp_length, List.length_tail, hl, hpl]
      omega
    rw [e]
    rcases k with _ | k
    · simp [qChoose_zero]
    · rw [List.getD_cons_succ, n76_c109_stp_getD _ _ _ _ (by omega)
        (by rw [List.length_tail, hl]; omega) (by rw [hpl]; omega), n76_c109_pows_getD q L
        (by omega), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
        hv k (by omega), qChoose_succ_succ]
      have ht : (n76_c109_row p q L n).tail.getD k 0 = (n76_c109_row p q L n).getD (k + 1) 0 := by
        rcases n76_c109_row p q L n with _ | ⟨x, l⟩ <;> simp
      rw [ht, hv (k + 1) hk, Nat.cast_pow]

lemma n76_c109_Q_getD {m q : ℕ} (hq : (q : ZMod p) ^ m = 1) {i : ℕ}
    (hi : i < (m - 1) / 2 + 1) :
    (((n76_c109_Q m p q).getD i 0 : ℕ) : ZMod p) = zf_cQ m (q : ZMod p) i := by
  simp only [n76_c109_Q, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  change (((q ^ ((i ^ 2 + i + (m - 1) / 2 * i) % m) % p *
    n76_c109_get (n76_c109_row p q ((m - 1) / 2 + 1) (m - 1 - i)) i) % p : ℕ) : ZMod p) = _
  rw [n76_c109_get_eq]
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    ((n76_c109_row_spec q _ (by omega) (m - 1 - i)).2 i hi), zf_cQ, ← pow_add]
  congr 1
  conv_rhs => rw [← Nat.mod_add_div (i ^ 2 + i + (m - 1) / 2 * i) m, pow_add, pow_mul, hq,
    one_pow, mul_one]

lemma n76_c109_Q_length (m p q : ℕ) : (n76_c109_Q m p q).length = (m - 1) / 2 + 1 := by
  simp [n76_c109_Q]

/-- The list `n76_c109_Q` is `Q_m(u; q)` in `(ZMod p)[X]`. -/
lemma n76_c109_ofL_Q {m q : ℕ} (hq : (q : ZMod p) ^ m = 1) :
    n76_c109_ofL p (n76_c109_Q m p q) = zf_Q m (q : ZMod p) := by
  rw [n76_c109_ofL_sum, n76_c109_Q_length, zf_Q]
  exact sum_congr rfl fun i hi ↦ by rw [n76_c109_Q_getD hq (mem_range.1 hi)]

/-- Its reverse is `Q*_m(u; q)`. -/
lemma n76_c109_ofL_Qs {m q : ℕ} (hq : (q : ZMod p) ^ m = 1) :
    n76_c109_ofL p (n76_c109_Q m p q).reverse = zf_Qs m (q : ZMod p) := by
  rw [n76_c109_ofL_sum, List.length_reverse, n76_c109_Q_length, zf_Qs]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [← n76_c109_Q_getD hq (i := (m - 1) / 2 - i) (by omega)]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse
    (by rw [n76_c109_Q_length]; omega), n76_c109_Q_length, Nat.add_sub_cancel]

lemma n76_c109_ofL_F (hp : 0 < p) {m q : ℕ} : n76_c109_ofL p (n76_c109_F m p q) =
    if 5 ∣ m then (X - C ((q : ZMod p) ^ ((m + 1) / 2))) * (X - C ((q : ZMod p) ^ ((m - 1) / 2)))
    else 1 := by
  by_cases h5 : 5 ∣ m
  · have h0 : m % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    simp only [n76_c109_F, h0, ite_true, h5]
    set a := q ^ ((m + 1) / 2) % p
    set b := q ^ ((m - 1) / 2) % p
    have ha : a < p := Nat.mod_lt _ hp
    have hb : b < p := Nat.mod_lt _ hp
    have e1 : (((a * b) % p : ℕ) : ZMod p) = (q : ZMod p) ^ ((m + 1) / 2) *
        (q : ZMod p) ^ ((m - 1) / 2) := by
      simp [a, b, ZMod.natCast_mod]
    have e2 : (((2 * p - (a + b)) % p : ℕ) : ZMod p) = -((q : ZMod p) ^ ((m + 1) / 2) +
        (q : ZMod p) ^ ((m - 1) / 2)) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, mul_zero,
        zero_sub, Nat.cast_add]
      simp [a, b, ZMod.natCast_mod]
    simp only [n76_c109_ofL]
    change C (((a * b) % p : ℕ) : ZMod p) + X * (C (((2 * p - (a + b)) % p : ℕ) : ZMod p) +
      X * (C ((1 : ℕ) : ZMod p) + X * 0)) = _
    rw [e1, e2, Nat.cast_one]
    simp only [map_mul, map_neg, map_add, map_one]
    ring
  · have h0 : m % 5 ≠ 0 := fun h ↦ h5 (Nat.dvd_of_mod_eq_zero h)
    simp [n76_c109_F, h0, h5, n76_c109_ofL]

lemma n76_c109_ord_spec (q : ℕ) (hp : 1 < p) : ∀ j : ℕ, n76_c109_ord p q j = true →
    ∀ k, 0 < k → k ≤ j → (q : ZMod p) ^ k ≠ 1
  | 0, _, k, hk, hkj => by omega
  | j + 1, h, k, hk, hkj => by
    change ((Nat.beq (q ^ (j + 1) % p) 1).not.and (n76_c109_ord p q j)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_or_ge k (j + 1) with hlt | hge
    · exact n76_c109_ord_spec q hp j h.2 k hk (by omega)
    · intro e
      have hkj' : k = j + 1 := by omega
      subst hkj'
      have h1 : q ^ (j + 1) % p = 1 := by
        have := (ZMod.natCast_eq_natCast_iff' (q ^ (j + 1)) 1 p).1 (by push_cast; exact e)
        rwa [Nat.mod_eq_of_lt hp] at this
      have h2 := h.1
      rw [h1, Nat.beq_refl] at h2
      exact Bool.noConfusion h2

/-- **Soundness** of `n76_c109_cert` in `(ZMod p)[X]`: `m < p`, `q` has order `m`, and
`s Q_m(u; q) + t Q*_m(u; q) = F_m` for some `s`, `t`. -/
theorem n76_c109_sound {m p q : ℕ} {s t : List ℕ} (hm : 0 < m)
    (hc : n76_c109_cert m p q (n76_c109_Q m p q) s t = true) :
    m < p ∧ IsPrimitiveRoot (q : ZMod p) m ∧ ∃ s t : (ZMod p)[X],
      s * zf_Q m (q : ZMod p) + t * zf_Qs m (q : ZMod p) =
        if 5 ∣ m then
          (X - C ((q : ZMod p) ^ ((m + 1) / 2))) * (X - C ((q : ZMod p) ^ ((m - 1) / 2)))
        else 1 := by
  simp only [n76_c109_cert, Bool.and_eq_true] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hmp : m < p := by simpa using h1
  have hp1 : 1 < p := by omega
  have hqm : (q : ZMod p) ^ m = 1 := by
    have e : q ^ m % p = 1 := Nat.eq_of_beq_eq_true h2
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, e, Nat.cast_one]
  refine ⟨hmp, IsPrimitiveRoot.mk_of_lt _ hm hqm fun l hl hlm ↦
    n76_c109_ord_spec q hp1 (m - 1) h3 l hl (by omega), ?_⟩
  have h := n76_c109_kron (by simpa using h4) h5
  rw [n76_c109_ofL_F (by omega), n76_c109_ofL_Q hqm, n76_c109_ofL_Qs hqm] at h
  exact ⟨_, _, h⟩

/-- Soundness of the checker. -/
theorem n76_c109_sound_chk {m p q : ℕ} (hm : 0 < m) (hc : n76_c109_chk m p q = true) :
    m < p ∧ IsPrimitiveRoot (q : ZMod p) m ∧ ∃ s t : (ZMod p)[X],
      s * zf_Q m (q : ZMod p) + t * zf_Qs m (q : ZMod p) =
        if 5 ∣ m then
          (X - C ((q : ZMod p) ^ ((m + 1) / 2))) * (X - C ((q : ZMod p) ^ ((m - 1) / 2)))
        else 1 :=
  n76_c109_sound hm hc

end Sound

section Star

local notation "𝒪" => integralClosure ℤ ℂ

/-- A prime of the algebraic integers above `p` with `ζ ≡ q`, for `q ∈ 𝔽_p` of order `m`. -/
lemma n76_c109_prime_over {m p : ℕ} [hp : Fact p.Prime] (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {q : ZMod p} (hq : IsPrimitiveRoot q m) (hpm : ¬ p ∣ m)
    (hzi : IsIntegral ℤ ζ) :
    ∃ 𝔓 : Ideal 𝒪, 𝔓.IsPrime ∧ zf_inP 𝔓 p ∧ ((zf_lift hzi : 𝒪) - ((q.val : ℤ) : 𝒪)) ∈ 𝔓 := by
  set phi : ℤ[X] →+* 𝒪 := eval₂RingHom (Int.castRingHom 𝒪) (zf_lift hzi)
  set ev : ℤ[X] →+* ZMod p := eval₂RingHom (Int.castRingHom (ZMod p)) q
  let _ : Algebra ℤ[X] 𝒪 := phi.toAlgebra
  have hint : Algebra.IsIntegral ℤ[X] 𝒪 := by
    constructor
    intro x
    have hx : IsIntegral ℤ x := integralClosure.isIntegral x
    exact hx.tower_top
  have hker : Ideal.comap (algebraMap ℤ[X] 𝒪) ⊥ ≤ RingHom.ker ev := by
    intro f hf
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hf
    have h1 : aeval ζ f = 0 := by
      have := congrArg (fun x : 𝒪 ↦ (x : ℂ)) hf
      simp only [ZeroMemClass.coe_zero] at this
      rw [← this]
      change _ = ((phi f : 𝒪) : ℂ)
      simp [phi, eval₂_eq_sum_range, aeval_def, zf_lift]
    have hd : minpoly ℤ ζ ∣ f := minpoly.isIntegrallyClosed_dvd hzi h1
    rw [← cyclotomic_eq_minpoly hζ hm] at hd
    obtain ⟨g, rfl⟩ := hd
    have : NeZero (m : ZMod p) := ⟨by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpm⟩
    have hr := hq.isRoot_cyclotomic hm
    rw [RingHom.mem_ker, map_mul]
    have : ev (cyclotomic m ℤ) = 0 := by
      simp only [ev, coe_eval₂RingHom]
      rw [← eval_map, map_cyclotomic]; exact hr
    rw [this, zero_mul]
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  obtain ⟨𝔓, -, h𝔓, hco⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ev) ⊥ hker
  refine ⟨𝔓, h𝔓, ⟨?_, ?_⟩, ?_⟩
  · exact (algebraMap ℤ 𝒪 p).2
  · have : (C (p : ℤ) : ℤ[X]) ∈ Ideal.comap (algebraMap ℤ[X] 𝒪) 𝔓 := by
      change _ ∈ Ideal.under ℤ[X] 𝔓
      rw [hco, RingHom.mem_ker]; simp [ev]
    rw [Ideal.mem_comap] at this
    convert this using 1
    apply Subtype.ext; simp [RingHom.algebraMap_toAlgebra, phi]
  · have : (X - Polynomial.C ((q.val : ℕ) : ℤ) : ℤ[X]) ∈ Ideal.comap (algebraMap ℤ[X] 𝒪) 𝔓 := by
      change _ ∈ Ideal.under ℤ[X] 𝔓
      rw [hco, RingHom.mem_ker]
      simp only [ev, coe_eval₂RingHom, eval₂_sub, eval₂_X, eq_intCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self, eval₂_natCast]
    rw [Ideal.mem_comap] at this
    convert this using 1
    simp only [RingHom.algebraMap_toAlgebra, phi, coe_eval₂RingHom, eval₂_sub, eval₂_X,
      eq_intCast, eval₂_natCast, Int.cast_natCast]

open Classical in
/-- **From a certificate to `(★)`.** If `n76_c109_chk m p q` holds for a prime `p` and odd `m`,
then for every primitive `m`-th root of unity `ζ ∈ ℂ`: `Q_m ⟂ Q*_m` if `5 ∤ m`, and
`Q_m = (u − η)(u − η^{−1}) G`, `Q*_m = (u − η)(u − η^{−1}) G*` with `G ⟂ G*` if `5 ∣ m`,
`η = ζ^{(m+1)/2}`. -/
theorem n76_c109_star {m p q : ℕ} [hp : Fact p.Prime] (hodd : Odd m)
    (hc : n76_c109_chk m p q = true) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (¬ 5 ∣ m → IsCoprime (zf_Q m ζ) (zf_Qs m ζ)) ∧
    (5 ∣ m → ∃ G Gs : ℂ[X],
      zf_Q m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * G ∧
      zf_Qs m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * Gs ∧
      IsCoprime G Gs) := by
  have hm := hodd.pos
  obtain ⟨hmp, hq, s, t, hst⟩ := n76_c109_sound_chk hm hc
  have hpm : ¬ p ∣ m := fun h ↦ absurd (Nat.le_of_dvd hm h) (by omega)
  have hzi : IsIntegral ℤ ζ := zf_root_int hm hζ.pow_eq_one
  obtain ⟨𝔓, h𝔓, hpP, hmem⟩ := n76_c109_prime_over hm hζ hq hpm hzi
  have := h𝔓
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K p := zf_psi_charP 𝔓 hp.out hpP
  set ψ := zf_psi 𝔓
  set ι : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  set ζ' : 𝒪 := zf_lift hzi
  have hkey : ψ ζ' = ι (q : ZMod p) := by
    have h0 : ψ (ζ' - (((q : ZMod p).val : ℤ) : 𝒪)) = 0 := (zf_psi_eq_zero 𝔓).2 hmem
    rw [map_sub, sub_eq_zero, map_intCast, Int.cast_natCast] at h0
    rw [h0, ← map_natCast ι, ZMod.natCast_zmod_val]
  have hζ'm : ζ' ^ m = 1 := Subtype.ext (by simp [ζ', zf_lift, hζ.pow_eq_one])
  have hQm : (zf_Q m ζ').Monic := zf_Q_monic hζ'm hodd
  have hQψ : (zf_Q m ζ').map ψ = (zf_Q m (q : ZMod p)).map ι := by
    rw [zf_Q_map, zf_Q_map, hkey]
  have hQsψ : (zf_Qs m ζ').map ψ = (zf_Qs m (q : ZMod p)).map ι := by
    rw [zf_Qs_map, zf_Qs_map, hkey]
  have hv : (zf_Q m ζ').map (𝒪).val.toRingHom = zf_Q m ζ := zf_vQ m ζ'
  have hvs : (zf_Qs m ζ').map (𝒪).val.toRingHom = zf_Qs m ζ := zf_vQs m ζ'
  have hst' := congrArg (Polynomial.map ι) hst
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← hQψ, ← hQsψ] at hst'
  refine ⟨fun h5 ↦ ?_, fun h5 ↦ ?_⟩
  · simp only [h5, ↓reduceIte, Polynomial.map_one] at hst'
    have := zf_lift_coprime 𝔓 hQm ⟨_, _, hst'⟩
    rwa [hv, hvs] at this
  · simp only [h5, ↓reduceIte] at hst'
    obtain ⟨hne, e1, e2, e3, e4⟩ := zf_eta_roots hζ hodd h5
    set F : 𝒪[X] := (X - C (ζ' ^ ((m + 1) / 2))) * (X - C (ζ' ^ ((m - 1) / 2)))
    have hF : F.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hFv : F.map (𝒪).val.toRingHom =
        (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m - 1) / 2))) := by
      simp [F, ζ', zf_lift]
    have hFψ : F.map ψ = ((X - C ((q : ZMod p) ^ ((m + 1) / 2))) *
        (X - C ((q : ZMod p) ^ ((m - 1) / 2)))).map ι := by
      simp only [F, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        map_pow, hkey]
    have hinv : ζ ^ ((m - 1) / 2) = (ζ ^ ((m + 1) / 2))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, show (m - 1) / 2 + (m + 1) / 2 = m by obtain ⟨d, hd⟩ := hodd; omega,
        hζ.pow_eq_one]
    obtain ⟨G, hG⟩ := zf_dvd_lift hF (P := zf_Q m ζ') (by rw [hFv, hv]; exact zf_quad_dvd hne e1 e2)
    obtain ⟨Gs, hGs⟩ := zf_dvd_lift hF (P := zf_Qs m ζ')
      (by rw [hFv, hvs]; exact zf_quad_dvd hne e3 e4)
    have hGm : G.Monic := hF.of_mul_monic_left (hG ▸ hQm)
    have hF0 : F.map ψ ≠ 0 := (hF.map ψ).ne_zero
    rw [← hFψ, hG, hGs, (Polynomial.map_mul ψ : (F * G).map ψ = _),
      (Polynomial.map_mul ψ : (F * Gs).map ψ = _)] at hst'
    have hc : IsCoprime (G.map ψ) (Gs.map ψ) := by
      refine ⟨s.map ι, t.map ι, mul_left_cancel₀ hF0 ?_⟩
      linear_combination hst'
    refine ⟨G.map (𝒪).val.toRingHom, Gs.map (𝒪).val.toRingHom, ?_, ?_, zf_lift_coprime 𝔓 hGm hc⟩
    · rw [← hv, hG, Polynomial.map_mul, hFv, hinv]
    · rw [← hvs, hGs, Polynomial.map_mul, hFv, hinv]

end Star

end MockTheta.N76
