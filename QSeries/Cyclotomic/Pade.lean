module

public import QSeries.Identities.Pade
public import QSeries.Cyclotomic.Product
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Cyclotomic factors of the Padé approximants of Fine's series

Let `Q_M(z) = padeDenom Q c M z` and `P_M(z) = padeNum Q c M z` be the `[M/M]` Padé denominator
and numerator of `F_c(z; Q) = Σ zⁿ/(c; Q)_n` (`QSeries.Identities.Pade`), taken with `Q = q^δ`
and polynomial `c, z` in `q`. Let `d ≥ 1`, `δ ≥ 1` and `p = d / gcd(d, δ)` (so that `ζ^δ` is a
primitive `p`-th root of unity for every primitive `d`-th root `ζ`). If
`c(q)ᵖ + z(q)ᵖ ≡ 1 (mod Φ_d)`, then

* `Φ_d^{⌈⌊M/p⌋/2⌉} ∣ Q_M(z)`, and
* `Φ_d^{⌊M/(2p)⌋} ∣ P_M(z)` if `c ≠ 1` (e.g. if `(c; Q)_M` is coprime to `Φ_d`, `M ≥ 1`),

over `ℂ[q]` (`cyclotomic_pow_dvd_padeDenom_padeNum_complex`) and over `S[q]` for every domain `S`
with an injective ring map `S → ℂ`, e.g. `ℤ` or `ℤ[ω]`
(`cyclotomic_pow_dvd_padeDenom_padeNum`, `…_of_isCoprime`).

The proof works with divisibility by `π = q − ζ` in `ℂ[q]` at each primitive root `ζ`:
* `Q_M(z) = (c; Q)_M F_M` with `F_n = Σ_j (−1)ʲ Q^{C(j,2)} [n; j] (x; Q)_{n−j} zʲ`, `x = cQᴹ`,
  and `Σ F_n uⁿ/(Q; Q)_n = (zu; Q)_∞ (xu; Q)_∞/(u; Q)_∞`, so
  `(1 − u)G(u) = (1 − zu)(1 − xu)G(Qu)`. Iterating `p` times and clearing `(Q; Q)_n` gives
  `Σ_i (α_i − β_i Q^{p(n−i)}) (Q^{n−i+1}; Q)_i F_{n−i} = 0` with `α = (u; Q)_p`,
  `β = (zu; Q)_p (xu; Q)_p`. At `ζ`, `α = 1 − uᵖ` and `β = 1 − uᵖ + (xz)ᵖ u^{2p}`, so
  `π ∣ α_i − β_i Q^{p(n−i)}` for `i ≠ 2p`; `1 − Q^{pn}` has `π`-valuation exactly `1`; and
  `(Q^{j+1}; Q)_i` has valuation at least `⌊(j+i)/p⌋ − ⌊j/p⌋`. Induction gives
  `π^{⌊n/p⌋ − ⌊n/(2p)⌋} ∣ F_n`.
* `P_M(z) = Ĥ_M`, where `Σ Ĥ_n uⁿ/((c; Q)_M (Q; Q)_n) = (zu; Q)_∞ L(u)` satisfies the same
  equation with a polynomial inhomogeneous term; the same induction gives `π^{⌊n/(2p)⌋} ∣ Ĥ_n`.
* The roots are combined into `Φ_d = ∏ (q − ζ)`, and the divisibility descends to `S[q]`
  because `Φ_d` is monic (`map_dvd_of_monic_of_injective`).

This is Lemma 5.1 (c) of the mock theta census paper on irrationality exponents (where it gives
the divisors for `χ(1/b)`, `ρ(1/b)` over the Eisenstein integers); the hypothesis `3 ∤ d` used
there is not needed.
-/

@[expose] public section

open Finset Polynomial QSeries.Identities

namespace QSeries.Cyclotomic

/-! ### Local notation: `(x; x)_n`, and `q`-Pochhammer helpers -/

section Helpers

variable {A : Type*} [CommRing A]

/-- `(x; x)_n = ∏_{i<n} (1 − x^{1+i})`. -/
private def pcQc (x : A) (n : ℕ) : A := ∏ i ∈ range n, (1 - x ^ (1 + i))

private lemma pcQc_eq_qPochhammer (x : A) (n : ℕ) : pcQc x n = qPochhammer x x n := by
  unfold pcQc qPochhammer
  exact prod_congr rfl fun i _ ↦ by ring

private lemma pc_qChoose_mul_qc (x : A) (n k : ℕ) (hk : k ≤ n) :
    qChoose x n k * pcQc x k * pcQc x (n - k) = pcQc x n := by
  simp only [pcQc_eq_qPochhammer]
  exact qChoose_mul_qPochhammer_mul_qPochhammer hk

private lemma pc_map_qPochShift {B : Type*} [CommRing B] (f : A →+* B) (a Q : A) (k n : ℕ) :
    f (qPochShift a Q k n) = qPochShift (f a) (f Q) k n := by
  simp [qPochShift]

private lemma pc_map_qc {B : Type*} [CommRing B] (f : A →+* B) (x : A) (n : ℕ) :
    f (pcQc x n) = pcQc (f x) n := by
  simp [pcQc]

/-- The q-binomial theorem for `(uQᵏ; Q)_L`. -/
private lemma pc_rothe_qPochShift (Q u : A) (k L : ℕ) : qPochShift u Q k L =
    ∑ r ∈ range (L + 1), (-1) ^ r * Q ^ (r.choose 2) * qChoose Q L r * (u * Q ^ k) ^ r := by
  rw [qPochShift_eq, qPochhammer_eq_sum_qChoose]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [neg_pow]; ring

private lemma pc_rescale_C (b r : A) :
    PowerSeries.rescale b (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

omit [CommRing A] in
private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

end Helpers


/-! ### The iteration of a first-order `q`-difference equation, over any commutative ring -/

section Iter

variable {A : Type*} [CommRing A]

/-- `(u; Q)_k = ∏_{l < k} (1 − Q^l u)` as a power series in `u`. -/
private noncomputable def pc_α (Q : A) (k : ℕ) : PowerSeries A :=
  ∏ l ∈ range k, (1 - PowerSeries.C (Q ^ l) * PowerSeries.X)

/-- `(zu; Q)_k (xu; Q)_k` as a power series in `u`. -/
private noncomputable def pc_β (Q x z : A) (k : ℕ) : PowerSeries A :=
  ∏ l ∈ range k, ((1 - PowerSeries.C (z * Q ^ l) * PowerSeries.X) *
    (1 - PowerSeries.C (x * Q ^ l) * PowerSeries.X))

/-- The inhomogeneous term after `k` iterations. -/
private noncomputable def pc_Rk (Q x z : A) (R : PowerSeries A) : ℕ → PowerSeries A
  | 0 => 0
  | k + 1 => pc_β Q x z k * PowerSeries.rescale (Q ^ k) R +
      (1 - PowerSeries.C (Q ^ k) * PowerSeries.X) * pc_Rk Q x z R k

private lemma pc_iter (Q x z : A) (G R : PowerSeries A)
    (h : (1 - PowerSeries.X) * G = (1 - PowerSeries.C z * PowerSeries.X) *
      (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.rescale Q G + R) :
    ∀ k, pc_α Q k * G =
      pc_β Q x z k * PowerSeries.rescale (Q ^ k) G + pc_Rk Q x z R k
  | 0 => by simp [pc_α, pc_β, pc_Rk]
  | k + 1 => by
    have ih := pc_iter Q x z G R h k
    have E := congrArg (PowerSeries.rescale (Q ^ k)) h
    simp only [map_mul, map_sub, map_add, map_one, PowerSeries.rescale_X, pc_rescale_C,
      PowerSeries.rescale_rescale] at E
    rw [show Q * Q ^ k = Q ^ (k + 1) by ring] at E
    simp only [pc_α, pc_β, pc_Rk, prod_range_succ, map_mul] at ih ⊢
    linear_combination (1 - PowerSeries.C (Q ^ k) * PowerSeries.X) * ih +
      (∏ l ∈ range k, ((1 - PowerSeries.C z * PowerSeries.C (Q ^ l) * PowerSeries.X) *
        (1 - PowerSeries.C x * PowerSeries.C (Q ^ l) * PowerSeries.X))) * E

private lemma pc_Rk_zero (Q x z : A) : ∀ k, pc_Rk Q x z 0 k = 0
  | 0 => rfl
  | k + 1 => by simp [pc_Rk, pc_Rk_zero Q x z k]

private lemma pc_Rk_C_mul (Q x z d : A) (R : PowerSeries A) :
    ∀ k, pc_Rk Q x z (PowerSeries.C d * R) k = PowerSeries.C d * pc_Rk Q x z R k
  | 0 => by simp [pc_Rk]
  | k + 1 => by
    simp only [pc_Rk, pc_Rk_C_mul Q x z d R k, map_mul, pc_rescale_C]
    ring

private lemma pc_coeff_α_zero (Q : A) (k : ℕ) : PowerSeries.coeff 0 (pc_α Q k) = 1 := by
  simp [pc_α, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]

private lemma pc_coeff_β_zero (Q x z : A) (k : ℕ) : PowerSeries.coeff 0 (pc_β Q x z k) = 1 := by
  simp [pc_β, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]

private lemma pc_coeff_mul_rescale (P G : PowerSeries A) (a : A) (n : ℕ) :
    PowerSeries.coeff n (P * PowerSeries.rescale a G) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k P * (a ^ (n - k) * PowerSeries.coeff (n - k) G) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [PowerSeries.coeff_rescale]

private lemma pc_coeff_mul (P G : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (P * G) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k P * PowerSeries.coeff (n - k) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

variable {B : Type*} [CommRing B] (φ : A →+* B)

private lemma pc_map_α (Q : A) (k : ℕ) : PowerSeries.map φ (pc_α Q k) = pc_α (φ Q) k := by
  simp [pc_α, map_prod, PowerSeries.map_C, PowerSeries.map_X]

private lemma pc_map_β (Q x z : A) (k : ℕ) :
    PowerSeries.map φ (pc_β Q x z k) = pc_β (φ Q) (φ x) (φ z) k := by
  simp [pc_β, map_prod, PowerSeries.map_C, PowerSeries.map_X]

private lemma pc_map_Rk (Q x z : A) (R : PowerSeries A) :
    ∀ k, PowerSeries.map φ (pc_Rk Q x z R k) =
      pc_Rk (φ Q) (φ x) (φ z) (PowerSeries.map φ R) k
  | 0 => by simp [pc_Rk]
  | k + 1 => by
    simp only [pc_Rk, map_add, map_mul, pc_map_β, pc_map_Rk Q x z R k, map_sub,
      map_one, PowerSeries.map_C, PowerSeries.map_X, map_pow, ← PowerSeries.rescale_map]

end Iter

/-! ### `∏_{l < p} (1 − ω^l y) = 1 − y^p` -/

private lemma pc_prod_root {ω : ℂ} {p : ℕ} (hp : 0 < p) (hω : IsPrimitiveRoot ω p) (y : ℂ) :
    ∏ l ∈ range p, (1 - ω ^ l * y) = 1 - y ^ p := by
  have h := hω.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) y hp
  rw [one_pow] at h
  rw [h]
  have himg : (range p).image (fun l ↦ ω ^ l) = nthRootsFinset p (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun η hη ↦ ?_) ?_
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hη
      rw [mem_nthRootsFinset hp, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    · rw [hω.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj hij
      exact hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  rw [← himg, prod_image]
  intro i hi j hj hij
  exact hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij

/-- As power series: `∏_{l < p} (1 − a ω^l u) = 1 − a^p u^p`. -/
private lemma pc_prod_root_ps {ω : ℂ} {p : ℕ} (hp : 0 < p) (hω : IsPrimitiveRoot ω p) (a : ℂ) :
    ∏ l ∈ range p, (1 - PowerSeries.C (a * ω ^ l) * PowerSeries.X) =
      1 - PowerSeries.C (a ^ p) * PowerSeries.X ^ p := by
  have hpoly : ∏ l ∈ range p, (1 - Polynomial.C (a * ω ^ l) * Polynomial.X) =
      1 - Polynomial.C (a ^ p) * (Polynomial.X : ℂ[X]) ^ p := by
    apply Polynomial.funext
    intro t
    simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    have := pc_prod_root hp hω (a * t)
    rw [mul_pow] at this
    rw [← this]
    refine prod_congr rfl fun l _ ↦ ?_
    ring
  have := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
  simpa [map_prod] using this

/-! ### The generating series over a field -/

section Field

variable {K : Type*} [Field K]

private lemma pc_qc_succ (Q : K) (n : ℕ) : pcQc Q (n + 1) = pcQc Q n * (1 - Q ^ (n + 1)) := by
  simp [pcQc, prod_range_succ, add_comm]

private lemma pc_one_sub_ne {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (n : ℕ) : 1 - Q ^ (n + 1) ≠ 0 := by
  intro h
  exact hQ (n + 1) (by rw [pc_qc_succ, h, mul_zero])

/-- Euler's series `(u; Q)_∞ = Σ (−1)^j Q^{C(j,2)} u^j/(Q; Q)_j`. -/
private noncomputable def pc_E (Q : K) : PowerSeries K :=
  PowerSeries.mk fun j ↦ (-1) ^ j * Q ^ (j.choose 2) / pcQc Q j

/-- `1/(u; Q)_∞ = Σ u^k/(Q; Q)_k`. -/
private noncomputable def pc_e (Q : K) : PowerSeries K := PowerSeries.mk fun k ↦ 1 / pcQc Q k

/-- `(xu; Q)_∞/(u; Q)_∞ = Σ (x; Q)_k u^k/(Q; Q)_k`. -/
private noncomputable def pc_B (Q x : K) : PowerSeries K :=
  PowerSeries.mk fun k ↦ qPochShift x Q 0 k / pcQc Q k

private lemma pc_coeff_one_sub_X_mul (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
  simp [sub_mul, PowerSeries.coeff_succ_X_mul]

private lemma pc_coeff_zero_one_sub_X_mul (f : PowerSeries K) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X) * f) = PowerSeries.coeff 0 f := by
  simp [sub_mul]

private lemma pc_coeff_one_sub_CX_mul (a : K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C a * PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - a * PowerSeries.coeff n f := by
  simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]

private lemma pc_E_func {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) :
    pc_E Q = (1 - PowerSeries.X) * PowerSeries.rescale Q (pc_E Q) := by
  ext n
  rcases n with _ | n
  · simp [pc_E, pc_coeff_zero_one_sub_X_mul, pcQc]
  · rw [pc_coeff_one_sub_X_mul]
    simp only [pc_E, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, pc_qc_succ,
      choose_two_succ, pow_add, pow_succ]
    have h1 := hQ n
    have h2 := pc_one_sub_ne hQ n
    rw [pow_succ] at h2
    field_simp
    ring

private lemma pc_e_func {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) :
    (1 - PowerSeries.X) * pc_e Q = PowerSeries.rescale Q (pc_e Q) := by
  ext n
  rcases n with _ | n
  · simp [pc_e, pc_coeff_zero_one_sub_X_mul]
  · rw [pc_coeff_one_sub_X_mul]
    simp only [pc_e, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, pc_qc_succ]
    have h1 := hQ n
    have h2 := pc_one_sub_ne hQ n
    field_simp
    ring

private lemma pc_B_func {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (x : K) :
    (1 - PowerSeries.X) * pc_B Q x =
      (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.rescale Q (pc_B Q x) := by
  ext n
  rcases n with _ | n
  · rw [pc_coeff_zero_one_sub_X_mul, sub_mul, one_mul, map_sub, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      PowerSeries.coeff_rescale]
    simp
  · rw [pc_coeff_one_sub_X_mul, pc_coeff_one_sub_CX_mul]
    simp only [pc_B, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, pc_qc_succ,
      qPochShift_succ, zero_add]
    have h1 := hQ n
    have h2 := pc_one_sub_ne hQ n
    field_simp
    ring

/-- Euler: `(u; Q)_∞ · 1/(u; Q)_∞ = 1`. -/
private lemma pc_E_mul_e {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) : pc_E Q * pc_e Q = 1 := by
  have hP : pc_E Q * pc_e Q = PowerSeries.rescale Q (pc_E Q * pc_e Q) := by
    conv_lhs => rw [pc_E_func hQ]
    rw [map_mul, ← pc_e_func hQ]
    ring
  ext n
  rcases n with _ | n
  · simp [pc_E, pc_e, PowerSeries.coeff_mul, pcQc]
  · have h := congrArg (PowerSeries.coeff (n + 1)) hP
    rw [PowerSeries.coeff_rescale] at h
    have h2 := pc_one_sub_ne hQ n
    have : (1 - Q ^ (n + 1)) * PowerSeries.coeff (n + 1) (pc_E Q * pc_e Q) = 0 := by
      linear_combination h
    simpa [h2] using this

/-- `(u; Q)_∞ = (u; Q)_r (Q^r u; Q)_∞`. -/
private lemma pc_E_iter {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) :
    ∀ r, pc_E Q = pc_α Q r * PowerSeries.rescale (Q ^ r) (pc_E Q)
  | 0 => by simp [pc_α]
  | r + 1 => by
    have ih := pc_E_iter hQ r
    have E := congrArg (PowerSeries.rescale (Q ^ r)) (pc_E_func hQ)
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X,
      PowerSeries.rescale_rescale] at E
    rw [show Q * Q ^ r = Q ^ (r + 1) by ring] at E
    rw [pc_α, prod_range_succ, ← pc_α]
    calc pc_E Q = pc_α Q r * PowerSeries.rescale (Q ^ r) (pc_E Q) := ih
      _ = _ := by rw [E]; ring

/-- `G(u) = (zu; Q)_∞ (xu; Q)_∞/(u; Q)_∞` solves `(1 − u)G(u) = (1 − zu)(1 − xu)G(Qu)`. -/
private lemma pc_G_func {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (x z : K) :
    (1 - PowerSeries.X) * (PowerSeries.rescale z (pc_E Q) * pc_B Q x) =
      (1 - PowerSeries.C z * PowerSeries.X) * (1 - PowerSeries.C x * PowerSeries.X) *
        PowerSeries.rescale Q (PowerSeries.rescale z (pc_E Q) * pc_B Q x) + 0 := by
  have hE := congrArg (PowerSeries.rescale z) (pc_E_func hQ)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X,
    PowerSeries.rescale_rescale] at hE
  rw [map_mul, PowerSeries.rescale_rescale, add_zero]
  rw [show (1 - PowerSeries.X) * (PowerSeries.rescale z (pc_E Q) * pc_B Q x) =
    PowerSeries.rescale z (pc_E Q) * ((1 - PowerSeries.X) * pc_B Q x) by ring,
    pc_B_func hQ x]
  conv_lhs => rw [hE]
  rw [mul_comm Q z]
  ring

/-- `F_n = Σ_j (−1)^j Q^{C(j,2)} [n; j] (x; Q)_{n−j} z^j`. -/
private noncomputable def pc_F {A : Type*} [CommRing A] (Q x z : A) (n : ℕ) : A :=
  ∑ j ∈ range (n + 1),
    (-1) ^ j * Q ^ (j.choose 2) * qChoose Q n j * qPochShift x Q 0 (n - j) * z ^ j

private lemma pc_coeff_G {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (x z : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale z (pc_E Q) * pc_B Q x) =
      pc_F Q x z n / pcQc Q n := by
  rw [pc_coeff_mul, pc_F, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [PowerSeries.coeff_rescale, pc_E, pc_B, PowerSeries.coeff_mk]
  have h := pc_qChoose_mul_qc Q n j hj'
  have h1 := hQ j
  have h2 := hQ (n - j)
  have h3 := hQ n
  field_simp
  rw [← h]
  ring

/-- `(Q; Q)_{j+i} = (Q; Q)_j (Q^{j+1}; Q)_i`. -/
private lemma pc_qc_add {A : Type*} [CommRing A] (Q : A) (j i : ℕ) :
    pcQc Q (j + i) = pcQc Q j * qPochShift Q Q j i := by
  rw [pcQc, pcQc, prod_range_add, qPochShift]
  congr 1
  refine prod_congr rfl fun l _ ↦ ?_
  rw [← pow_succ']
  congr 2
  omega

/-- The `p`-step identity for `F_n` in a field. -/
private lemma pc_step1_field {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (x z : K) (p n : ℕ) :
    ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q x z p) * (Q ^ p) ^ (n - k)) *
        (qPochShift Q Q (n - k) k * pc_F Q x z (n - k)) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (pc_iter Q x z _ 0 (pc_G_func hQ x z) p)
  rw [pc_Rk_zero, add_zero, pc_coeff_mul, pc_coeff_mul_rescale] at h
  simp only [pc_coeff_G hQ] at h
  have h' : ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q x z p) * (Q ^ p) ^ (n - k)) *
        (pc_F Q x z (n - k) / pcQc Q (n - k)) = 0 := by
    rw [← sub_eq_zero.2 h, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 := congrArg (· * pcQc Q n) h'
  simp only [sum_mul, zero_mul] at h2
  rw [← h2]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hq := pc_qc_add Q (n - k) k
  rw [show n - k + k = n by omega] at hq
  rw [hq]
  have := hQ (n - k)
  field_simp

end Field

/-! ### Transfer to a domain -/

section Domain

variable {A : Type*} [CommRing A] [IsDomain A]

omit [IsDomain A] in
private lemma pc_map_F {B : Type*} [CommRing B] (φ : A →+* B) (Q x z : A) (n : ℕ) :
    φ (pc_F Q x z n) = pc_F (φ Q) (φ x) (φ z) n := by
  simp [pc_F, map_qChoose, pc_map_qPochShift]

/-- The `p`-step identity for `F_n` in a domain. -/
private lemma pc_step1 (Q x z : A) (hQ : ∀ n, pcQc Q n ≠ 0) (p n : ℕ) :
    ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q x z p) * (Q ^ p) ^ (n - k)) *
        (qPochShift Q Q (n - k) k * pc_F Q x z (n - k)) = 0 := by
  set φ := algebraMap A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  apply hφ
  have hQ' : ∀ n, pcQc (φ Q) n ≠ 0 := fun n ↦ by
    rw [← pc_map_qc]; exact (map_ne_zero_iff φ hφ).2 (hQ n)
  have := pc_step1_field hQ' (φ x) (φ z) p n
  simp only [map_sum, map_mul, map_sub, map_pow, map_zero, pc_map_qPochShift, pc_map_F]
  rw [← this]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, pc_map_α, pc_map_β]

end Domain

/-! ### The second family `Ĥ_n` (for `P_M`) -/

/-- `R(u) = Σ_{r ≤ s} (−1)^r Q^{C(r,2)} [s; r] c^r Q^r z u (zu; Q)_r`: the inhomogeneous term,
times `(c; Q)_s`. -/
private noncomputable def pc_Rpoly {A : Type*} [CommRing A] (Q c z : A) (s : ℕ) : PowerSeries A :=
  ∑ r ∈ range (s + 1), PowerSeries.C ((-1) ^ r * Q ^ (r.choose 2) * qChoose Q s r * c ^ r *
    Q ^ r * z) * PowerSeries.X * ∏ l ∈ range r, (1 - PowerSeries.C (z * Q ^ l) * PowerSeries.X)

/-- `Ĥ_n = (c; Q)_N H_n`, with
`H_n = Σ_{m ≤ n} z^m Σ_{j ≤ m} (−1)^j Q^{C(j,2)} [n; j] (x; Q)_{n−j}/(c; Q)_{m−j}`. -/
private noncomputable def pc_H {A : Type*} [CommRing A] (Q c x z : A) (N n : ℕ) : A :=
  ∑ m ∈ range (n + 1), z ^ m * ∑ j ∈ range (m + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q n j *
    qPochShift x Q 0 (n - j) * qPochShift c Q (m - j) (N - (m - j))

section Field2

variable {K : Type*} [Field K]

/-- `Σ_{t ≤ k} z^t/(c; Q)_t`. -/
private noncomputable def pc_S (Q c z : K) (k : ℕ) : K :=
  ∑ t ∈ range (k + 1), z ^ t / qPochShift c Q 0 t

/-- `L(u) = Σ_k (x; Q)_k S_k u^k/(Q; Q)_k`. -/
private noncomputable def pc_L (Q c x z : K) : PowerSeries K :=
  PowerSeries.mk fun k ↦ qPochShift x Q 0 k / pcQc Q k * pc_S Q c z k

private lemma pc_apoch_shift (c Q : K) (s k : ℕ) :
    qPochShift (c * Q ^ s) Q 0 k = qPochShift c Q s k := by
  unfold qPochShift
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zero_add, mul_assoc, ← pow_add]

private lemma pc_L_func {Q c : K} (hQ : ∀ n, pcQc Q n ≠ 0) (hc : ∀ t, qPochShift c Q 0 t ≠ 0)
    (z : K)
    (s : ℕ) :
    (1 - PowerSeries.X) * pc_L Q c (c * Q ^ s) z =
      (1 - PowerSeries.C (c * Q ^ s) * PowerSeries.X) *
        PowerSeries.rescale Q (pc_L Q c (c * Q ^ s) z) +
      PowerSeries.C (1 / qPochShift c Q 0 s) * ∑ r ∈ range (s + 1),
        PowerSeries.C ((-1) ^ r * Q ^ (r.choose 2) * qChoose Q s r * c ^ r * Q ^ r * z) *
          PowerSeries.X * PowerSeries.rescale (Q ^ r * z) (pc_e Q) := by
  ext n
  rcases n with _ | n
  · rw [pc_coeff_zero_one_sub_X_mul, map_add, sub_mul, one_mul, map_sub, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, map_sum]
    simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
      sum_const_zero, add_zero, pow_zero, one_mul]
  · rw [pc_coeff_one_sub_X_mul, map_add, pc_coeff_one_sub_CX_mul,
      PowerSeries.coeff_C_mul, map_sum]
    have hR : ∑ r ∈ range (s + 1), PowerSeries.coeff (n + 1)
        (PowerSeries.C ((-1) ^ r * Q ^ (r.choose 2) * qChoose Q s r * c ^ r * Q ^ r * z) *
          PowerSeries.X * PowerSeries.rescale (Q ^ r * z) (pc_e Q)) =
        z ^ (n + 1) * qPochShift c Q (n + 1) s / pcQc Q n := by
      rw [pc_rothe_qPochShift Q c (n + 1) s, mul_sum, sum_div]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, pc_e, PowerSeries.coeff_mk]
      ring
    rw [hR]
    simp only [pc_L, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, pc_S,
      sum_range_succ _ (n + 1), pc_qc_succ, qPochShift_succ, zero_add, pc_apoch_shift]
    have hD : qPochShift c Q 0 s * qPochShift c Q s (n + 1) =
        qPochShift c Q 0 (n + 1) * qPochShift c Q (n + 1) s := by
      have e1 := qPochShift_add c Q 0 s (n + 1)
      have e2 := qPochShift_add c Q 0 (n + 1) s
      rw [zero_add] at e1 e2
      rw [← e1, ← e2, add_comm]
    rw [qPochShift_succ c Q s n, qPochShift_succ c Q 0 n, zero_add] at hD
    have h1 := hQ n
    have h2 := pc_one_sub_ne hQ n
    have h3 := hc s
    have h4 := hc (n + 1)
    rw [qPochShift_succ c Q 0 n, zero_add] at h4
    have h5 := left_ne_zero_of_mul h4
    have h6 := right_ne_zero_of_mul h4
    set S := ∑ t ∈ range (n + 1), z ^ t / qPochShift c Q 0 t
    field_simp
    linear_combination (z ^ (n + 1) * (1 - Q ^ (n + 1))) * hD

/-- `(zu; Q)_∞ / (Q^r z u; Q)_∞ = (zu; Q)_r`. -/
private lemma pc_E_e {Q : K} (hQ : ∀ n, pcQc Q n ≠ 0) (z : K) (r : ℕ) :
    PowerSeries.rescale z (pc_E Q) * PowerSeries.rescale (Q ^ r * z) (pc_e Q) =
      ∏ l ∈ range r, (1 - PowerSeries.C (z * Q ^ l) * PowerSeries.X) := by
  conv_lhs => rw [pc_E_iter hQ r]
  rw [map_mul, PowerSeries.rescale_rescale, mul_assoc, ← map_mul, pc_E_mul_e hQ, map_one,
    mul_one]
  simp only [pc_α, map_prod, map_sub, map_one, map_mul, pc_rescale_C,
    PowerSeries.rescale_X]
  refine prod_congr rfl fun l _ ↦ ?_
  ring

private lemma pc_K_func {Q c : K} (hQ : ∀ n, pcQc Q n ≠ 0) (hc : ∀ t, qPochShift c Q 0 t ≠ 0)
    (z : K)
    (s : ℕ) :
    (1 - PowerSeries.X) * (PowerSeries.rescale z (pc_E Q) * pc_L Q c (c * Q ^ s) z) =
      (1 - PowerSeries.C z * PowerSeries.X) * (1 - PowerSeries.C (c * Q ^ s) * PowerSeries.X) *
        PowerSeries.rescale Q (PowerSeries.rescale z (pc_E Q) * pc_L Q c (c * Q ^ s) z) +
      PowerSeries.C (1 / qPochShift c Q 0 s) * pc_Rpoly Q c z s := by
  have hE := congrArg (PowerSeries.rescale z) (pc_E_func hQ)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X,
    PowerSeries.rescale_rescale] at hE
  rw [show (1 - PowerSeries.X) * (PowerSeries.rescale z (pc_E Q) *
      pc_L Q c (c * Q ^ s) z) =
    PowerSeries.rescale z (pc_E Q) * ((1 - PowerSeries.X) * pc_L Q c (c * Q ^ s) z) by
      ring, pc_L_func hQ hc z s, map_mul (PowerSeries.rescale Q),
      PowerSeries.rescale_rescale, pc_Rpoly]
  have hsum : PowerSeries.rescale z (pc_E Q) * ∑ r ∈ range (s + 1),
      PowerSeries.C ((-1) ^ r * Q ^ (r.choose 2) * qChoose Q s r * c ^ r * Q ^ r * z) *
        PowerSeries.X * PowerSeries.rescale (Q ^ r * z) (pc_e Q) =
      ∑ r ∈ range (s + 1), PowerSeries.C ((-1) ^ r * Q ^ (r.choose 2) * qChoose Q s r * c ^ r *
        Q ^ r * z) * PowerSeries.X *
          ∏ l ∈ range r, (1 - PowerSeries.C (z * Q ^ l) * PowerSeries.X) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← pc_E_e hQ z r]
    ring
  rw [mul_add, mul_left_comm _ (PowerSeries.C _), hsum]
  conv_lhs => rw [hE]
  rw [mul_comm Q z]
  ring

private lemma pc_coeff_K {Q c : K} (hQ : ∀ n, pcQc Q n ≠ 0) (hc : ∀ t, qPochShift c Q 0 t ≠ 0)
    (x z : K) {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (PowerSeries.rescale z (pc_E Q) * pc_L Q c x z) =
      pc_H Q c x z N n / (qPochShift c Q 0 N * pcQc Q n) := by
  rw [pc_coeff_mul]
  simp only [PowerSeries.coeff_rescale, pc_E, pc_L, PowerSeries.coeff_mk, pc_S,
    mul_sum]
  set f : ℕ → ℕ → K := fun a t ↦ z ^ a * ((-1) ^ a * Q ^ (a.choose 2) / pcQc Q a) *
    (qPochShift x Q 0 (n - a) / pcQc Q (n - a) * (z ^ t / qPochShift c Q 0 t)) with hf
  have h1 : ∑ a ∈ range (n + 1), ∑ t ∈ range (n - a + 1), z ^ a *
      ((-1) ^ a * Q ^ (a.choose 2) / pcQc Q a) *
        (qPochShift x Q 0 (n - a) / pcQc Q (n - a) * (z ^ t / qPochShift c Q 0 t)) =
      ∑ a ∈ range (n + 1), ∑ t ∈ range (n + 1 - a), f a t := by
    refine sum_congr rfl fun a ha ↦ ?_
    have := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [show n - a + 1 = n + 1 - a by omega]
  rw [h1, ← sum_range_diag_flip, pc_H, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hq := pc_qChoose_mul_qc Q n j (by omega)
  have hD : qPochShift c Q 0 (m - j) * qPochShift c Q (m - j) (N - (m - j)) =
      qPochShift c Q 0 N := by
    have e := qPochShift_add c Q 0 (m - j) (N - (m - j))
    rw [zero_add, show m - j + (N - (m - j)) = N by omega] at e
    exact e.symm
  have hz : z ^ m = z ^ j * z ^ (m - j) := by rw [← pow_add]; congr 1; omega
  have hN := hc N
  have hq0 := hQ n
  rw [← hD] at hN
  rw [← hq] at hq0
  have ha := left_ne_zero_of_mul hN
  have hb := right_ne_zero_of_mul hN
  have hq1 := left_ne_zero_of_mul (left_ne_zero_of_mul hq0)
  have hq2 := right_ne_zero_of_mul (left_ne_zero_of_mul hq0)
  have hq3 := right_ne_zero_of_mul hq0
  simp only [hf]
  rw [show n - j = n - j by rfl, ← hq, ← hD, hz]
  field_simp

/-- The `p`-step identity for `Ĥ_n` in a field (`x = cQ^s`, `n ≤ s`). -/
private lemma pc_step2_field {Q c : K} (hQ : ∀ n, pcQc Q n ≠ 0) (hc : ∀ t, qPochShift c Q 0 t ≠ 0)
    (z : K) (s p : ℕ) {n : ℕ} (hn : n ≤ s) :
    ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q (c * Q ^ s) z p) * (Q ^ p) ^ (n - k)) *
        (qPochShift Q Q (n - k) k * pc_H Q c (c * Q ^ s) z s (n - k)) =
      pcQc Q n * PowerSeries.coeff n (pc_Rk Q (c * Q ^ s) z (pc_Rpoly Q c z s) p) := by
  have h := congrArg (PowerSeries.coeff n)
    (pc_iter Q (c * Q ^ s) z _ _ (pc_K_func hQ hc z s) p)
  rw [pc_Rk_C_mul, map_add, PowerSeries.coeff_C_mul, pc_coeff_mul,
    pc_coeff_mul_rescale] at h
  have hK : ∀ k, PowerSeries.coeff (n - k)
      (PowerSeries.rescale z (pc_E Q) * pc_L Q c (c * Q ^ s) z) =
      pc_H Q c (c * Q ^ s) z s (n - k) / (qPochShift c Q 0 s * pcQc Q (n - k)) :=
    fun k ↦ pc_coeff_K hQ hc _ z (by omega)
  simp only [hK] at h
  have h3 := hc s
  have h4 := hQ n
  have h' : ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q (c * Q ^ s) z p) * (Q ^ p) ^ (n - k)) *
        (pc_H Q c (c * Q ^ s) z s (n - k) / (qPochShift c Q 0 s * pcQc Q (n - k))) =
      1 / qPochShift c Q 0 s *
        PowerSeries.coeff n (pc_Rk Q (c * Q ^ s) z (pc_Rpoly Q c z s) p) := by
    rw [← sub_eq_iff_eq_add'.2 h, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 := congrArg (· * (qPochShift c Q 0 s * pcQc Q n)) h'
  simp only [sum_mul] at h2
  rw [show pcQc Q n * PowerSeries.coeff n (pc_Rk Q (c * Q ^ s) z (pc_Rpoly Q c z s) p) =
    1 / qPochShift c Q 0 s * PowerSeries.coeff n (pc_Rk Q (c * Q ^ s) z (pc_Rpoly Q c z s) p) *
      (qPochShift c Q 0 s * pcQc Q n) by field_simp, ← h2]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hq := pc_qc_add Q (n - k) k
  rw [show n - k + k = n by omega] at hq
  rw [hq]
  have := hQ (n - k)
  field_simp

end Field2

section Domain2

variable {A : Type*} [CommRing A]

private lemma pc_map_H {B : Type*} [CommRing B] (φ : A →+* B) (Q c x z : A) (N n : ℕ) :
    φ (pc_H Q c x z N n) = pc_H (φ Q) (φ c) (φ x) (φ z) N n := by
  simp [pc_H, map_qChoose, pc_map_qPochShift]

private lemma pc_map_Rpoly {B : Type*} [CommRing B] (φ : A →+* B) (Q c z : A) (s : ℕ) :
    PowerSeries.map φ (pc_Rpoly Q c z s) = pc_Rpoly (φ Q) (φ c) (φ z) s := by
  simp [pc_Rpoly, map_prod, PowerSeries.map_C, PowerSeries.map_X, map_qChoose]

/-- The `p`-step identity for `Ĥ_n` in a domain (`x = cQ^s`, `n ≤ s`). -/
private lemma pc_step2 [IsDomain A] (Q c z : A) (hQ : ∀ n, pcQc Q n ≠ 0)
    (hc : ∀ t, qPochShift c Q 0 t ≠ 0) (s p : ℕ) {n : ℕ} (hn : n ≤ s) :
    ∑ k ∈ range (n + 1), (PowerSeries.coeff k (pc_α Q p) -
      PowerSeries.coeff k (pc_β Q (c * Q ^ s) z p) * (Q ^ p) ^ (n - k)) *
        (qPochShift Q Q (n - k) k * pc_H Q c (c * Q ^ s) z s (n - k)) =
      pcQc Q n * PowerSeries.coeff n (pc_Rk Q (c * Q ^ s) z (pc_Rpoly Q c z s) p) := by
  set φ := algebraMap A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  apply hφ
  have hQ' : ∀ n, pcQc (φ Q) n ≠ 0 := fun n ↦ by
    rw [← pc_map_qc]; exact (map_ne_zero_iff φ hφ).2 (hQ n)
  have hc' : ∀ t, qPochShift (φ c) (φ Q) 0 t ≠ 0 := fun t ↦ by
    rw [← pc_map_qPochShift]; exact (map_ne_zero_iff φ hφ).2 (hc t)
  have := pc_step2_field hQ' hc' (φ z) s p hn
  simp only [map_sum, map_mul, map_sub, map_pow, pc_map_qPochShift, pc_map_H, pc_map_qc]
  rw [← PowerSeries.coeff_map, pc_map_Rk, pc_map_Rpoly, map_mul, map_pow]
  rw [← this]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, pc_map_α, pc_map_β, map_mul,
    map_pow]

end Domain2

/-! ### Divisibility by `π = q − ζ` in `ℂ[q]` -/

section Val

private lemma pc_prim_pow {ζ : ℂ} {d δ : ℕ} (hζ : IsPrimitiveRoot ζ d) (hδ : δ ≠ 0) :
    IsPrimitiveRoot (ζ ^ δ) (d / d.gcd δ) := by
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow' ζ hδ, hζ.eq_orderOf]

private lemma pc_qc_ne {δ : ℕ} (hδ : δ ≠ 0) (n : ℕ) : pcQc ((X : ℂ[X]) ^ δ) n ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [pcQc, eval_prod, hδ] at this

variable {ζ : ℂ} {p δ : ℕ} (hp : 0 < p) (hω : IsPrimitiveRoot (ζ ^ δ) p)
include hp hω

omit hp in
/-- `π ∣ 1 − Q^e` when `p ∣ e`. -/
private lemma pc_pi_dvd {e : ℕ} (he : p ∣ e) :
    X - C ζ ∣ 1 - ((X : ℂ[X]) ^ δ) ^ e := by
  rw [dvd_iff_isRoot]
  simp only [IsRoot, eval_sub, eval_one, eval_pow, eval_X]
  rw [(hω.pow_eq_one_iff_dvd e).2 he, sub_self]

omit hp in
/-- `π^{⌊(j+i)/p⌋ − ⌊j/p⌋} ∣ (Q^{j+1}; Q)_i`. -/
private lemma pc_pi_pow_dvd_apoch (j : ℕ) : ∀ i : ℕ,
    (X - C ζ) ^ ((j + i) / p - j / p) ∣ qPochShift ((X : ℂ[X]) ^ δ) (X ^ δ) j i
  | 0 => by simp
  | i + 1 => by
    have ih := pc_pi_pow_dvd_apoch j i
    rw [qPochShift_succ, show j + (i + 1) = (j + i) + 1 by omega, Nat.succ_div]
    have hle : j / p ≤ (j + i) / p := Nat.div_le_div_right (by omega)
    split_ifs with hdvd
    · rw [show (j + i) / p + 1 - j / p = ((j + i) / p - j / p) + 1 by omega, pow_succ]
      refine mul_dvd_mul ih ?_
      have := pc_pi_dvd hω hdvd
      rwa [show ((X : ℂ[X]) ^ δ) ^ (j + i + 1) = X ^ δ * (X ^ δ) ^ (j + i) by ring] at this
    · rw [add_zero]
      exact dvd_mul_of_dvd_left ih _

/-- `1 − Q^{pn} = π h` with `h(ζ) ≠ 0` (`n ≥ 1`). -/
private lemma pc_one_sub_pow (hδ : δ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℂ[X], 1 - (((X : ℂ[X]) ^ δ) ^ p) ^ n = (X - C ζ) * h ∧ h.eval ζ ≠ 0 := by
  have hN : (((X : ℂ[X]) ^ δ) ^ p) ^ n = X ^ (δ * (p * n)) := by rw [← pow_mul, ← pow_mul]
  have hd : p ∣ p * n := dvd_mul_right _ _
  obtain ⟨h, hh⟩ := pc_pi_dvd hω hd
  rw [← pow_mul] at hh
  rw [hN]
  refine ⟨h, hh, fun h0 ↦ ?_⟩
  have hder := congrArg (fun f ↦ (derivative f).eval ζ) hh
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one,
    derivative_X_pow, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_neg, eval_pow,
    sub_self, zero_mul, add_zero, one_mul, zero_sub, h0, sub_zero] at hder
  have hζ0 : ζ ≠ 0 := by
    intro hz
    have := hω.pow_eq_one
    rw [hz, zero_pow hδ, zero_pow hp.ne'] at this
    exact zero_ne_one this
  have hN0 : ((δ * (p * n) : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.mul_ne_zero hδ (Nat.mul_ne_zero hp.ne' (by omega))
  rw [neg_eq_zero] at hder
  exact mul_ne_zero hN0 (pow_ne_zero _ hζ0) hder

omit hp hω in
/-- Cancellation of a factor of exact valuation `1`. -/
private lemma pc_cancel {h Y : ℂ[X]} {e : ℕ} (hh : h.eval ζ ≠ 0)
    (hd : (X - C ζ) ^ (e + 1) ∣ (X - C ζ) * h * Y) : (X - C ζ) ^ e ∣ Y := by
  have hπ : (X - C ζ) ≠ 0 := X_sub_C_ne_zero ζ
  rw [pow_succ, show (X - C ζ) * h * Y = h * Y * (X - C ζ) by ring] at hd
  have hd' := (mul_dvd_mul_iff_right hπ).1 hd
  have hcop : IsCoprime (X - C ζ) h :=
    (irreducible_X_sub_C ζ).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])
  exact (hcop.pow_left).dvd_of_dvd_mul_left hd'

/-- `(u; Q)_p = 1 − u^p` at `ζ`. -/
private lemma pc_α_root :
    PowerSeries.map (Polynomial.evalRingHom ζ) (pc_α ((X : ℂ[X]) ^ δ) p) =
      1 - PowerSeries.X ^ p := by
  rw [pc_map_α]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  rw [pc_α]
  have := pc_prod_root_ps hp hω 1
  simpa using this

/-- For `i ≠ 2p`, `π ∣ α_i − β_i Q^{pj}`, when `x(ζ)^p + z(ζ)^p = 1`. -/
private lemma pc_pi_dvd_coeff {x z : ℂ[X]} (hxz : (x.eval ζ) ^ p + (z.eval ζ) ^ p = 1) {i : ℕ}
    (hi : i ≠ 2 * p) (j : ℕ) :
    X - C ζ ∣ PowerSeries.coeff i (pc_α ((X : ℂ[X]) ^ δ) p) -
      PowerSeries.coeff i (pc_β ((X : ℂ[X]) ^ δ) x z p) * (((X : ℂ[X]) ^ δ) ^ p) ^ j := by
  rw [dvd_iff_isRoot, IsRoot, ← coe_evalRingHom, map_sub, map_mul, ← PowerSeries.coeff_map,
    ← PowerSeries.coeff_map, pc_α_root hp hω, pc_map_β]
  have hQ1 : Polynomial.evalRingHom ζ ((((X : ℂ[X]) ^ δ) ^ p) ^ j) = 1 := by
    simp [hω.pow_eq_one]
  rw [hQ1, mul_one]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  set a := z.eval ζ
  set b := x.eval ζ
  have hβ : pc_β (ζ ^ δ) b a p = (1 - PowerSeries.C (a ^ p) * PowerSeries.X ^ p) *
      (1 - PowerSeries.C (b ^ p) * PowerSeries.X ^ p) := by
    rw [pc_β, prod_mul_distrib, ← pc_prod_root_ps hp hω a, ← pc_prod_root_ps hp hω b]
  have hab : PowerSeries.C (a ^ p) + PowerSeries.C (b ^ p) = (1 : PowerSeries ℂ) := by
    rw [← map_add, add_comm, hxz, map_one]
  have key : (1 - PowerSeries.X ^ p) - pc_β (ζ ^ δ) b a p =
      -(PowerSeries.C (a ^ p * b ^ p) * PowerSeries.X ^ (2 * p)) := by
    rw [hβ, map_mul, two_mul, pow_add]
    linear_combination (PowerSeries.X : PowerSeries ℂ) ^ p * hab
  rw [← map_sub, key, map_neg, PowerSeries.coeff_C_mul_X_pow]
  simp [hi]

/-- The induction step shared by both families. -/
private lemma pc_val_step (hδ : δ ≠ 0) (a b : ℕ → ℂ[X]) (ha : a 0 = 1) (hb : b 0 = 1)
    (Y : ℕ → ℂ[X]) (T : ℂ[X]) {n e : ℕ} (hn : 1 ≤ n)
    (hid : ∑ k ∈ range (n + 1), (a k - b k * (((X : ℂ[X]) ^ δ) ^ p) ^ (n - k)) *
      (qPochShift ((X : ℂ[X]) ^ δ) (X ^ δ) (n - k) k * Y (n - k)) = T)
    (hT : (X - C ζ) ^ (e + 1) ∣ T)
    (hterm : ∀ k, 1 ≤ k → k ≤ n → (X - C ζ) ^ (e + 1) ∣ (a k - b k *
      (((X : ℂ[X]) ^ δ) ^ p) ^ (n - k)) *
        (qPochShift ((X : ℂ[X]) ^ δ) (X ^ δ) (n - k) k * Y (n - k))) :
    (X - C ζ) ^ e ∣ Y n := by
  obtain ⟨h, hh, hh0⟩ := pc_one_sub_pow hp hω hδ hn
  rw [sum_range_succ', ha, hb, one_mul, Nat.sub_zero, qPochShift_zero, one_mul] at hid
  have h1 : (X - C ζ) * h * Y n = T - ∑ k ∈ range n, (a (k + 1) - b (k + 1) *
      (((X : ℂ[X]) ^ δ) ^ p) ^ (n - (k + 1))) *
        (qPochShift ((X : ℂ[X]) ^ δ) (X ^ δ) (n - (k + 1)) (k + 1) * Y (n - (k + 1))) := by
    rw [← hh, ← hid]
    ring
  refine pc_cancel hh0 ?_
  rw [h1]
  exact dvd_sub hT (dvd_sum fun k hk ↦ hterm (k + 1) (by omega) (by
    have := mem_range.1 hk; omega))

omit hp hω in
/-- The exponent bookkeeping: `π^{E} ∣` a term with `E ≥ e + 1`. -/
private lemma pc_term_dvd {u v w : ℂ[X]} {a b c e : ℕ} (hu : (X - C ζ) ^ a ∣ u)
    (hv : (X - C ζ) ^ b ∣ v) (hw : (X - C ζ) ^ c ∣ w) (he : e + 1 ≤ a + b + c) :
    (X - C ζ) ^ (e + 1) ∣ u * (v * w) :=
  (pow_dvd_pow _ he).trans (by
    rw [pow_add, pow_add, mul_assoc]; exact mul_dvd_mul hu (mul_dvd_mul hv hw))

/-- **Step 1**: `π^{⌊n/p⌋ − ⌊n/(2p)⌋} ∣ F_n` (with `x(ζ)^p + z(ζ)^p = 1`). -/
private lemma pc_pi_dvd_F (hδ : δ ≠ 0) {x z : ℂ[X]} (hxz : (x.eval ζ) ^ p + (z.eval ζ) ^ p = 1) :
    ∀ n, (X - C ζ) ^ (n / p - n / (2 * p)) ∣ pc_F ((X : ℂ[X]) ^ δ) x z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hid := pc_step1 ((X : ℂ[X]) ^ δ) x z (pc_qc_ne hδ) p n
  have h2p : ∀ m, m / (2 * p) = m / p / 2 := fun m ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  refine pc_val_step hp hω hδ _ _ (pc_coeff_α_zero _ _) (pc_coeff_β_zero _ _ _ _)
    (pc_F ((X : ℂ[X]) ^ δ) x z) 0 hn hid (dvd_zero _) fun k hk1 hkn ↦ ?_
  have hj := ih (n - k) (by omega)
  have hA := pc_pi_pow_dvd_apoch hω (n - k) k
  rw [show n - k + k = n by omega] at hA
  have hB : (n - k) / p ≤ n / p := Nat.div_le_div_right (by omega)
  simp only [h2p] at hj ⊢
  by_cases hk : k = 2 * p
  · subst hk
    have hBA : (n - 2 * p) / p = n / p - 2 := by
      rw [mul_comm]; exact Nat.sub_mul_div n p 2
    have hA2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp).2 (by linarith)
    refine pc_term_dvd (a := 0) (by simp) hA hj ?_
    rw [hBA] at hj ⊢
    omega
  · refine pc_term_dvd (a := 1) (by rw [pow_one]; exact pc_pi_dvd_coeff hp hω hxz hk _)
      hA hj ?_
    omega

/-- **Step 2**: `π^{⌊n/(2p)⌋} ∣ Ĥ_n` (`n ≤ s`, with `(cQ^s)(ζ)^p + z(ζ)^p = 1`). -/
private lemma pc_pi_dvd_H (hδ : δ ≠ 0) {c z : ℂ[X]}
    (hc : ∀ t, qPochShift c ((X : ℂ[X]) ^ δ) 0 t ≠ 0)
    (s : ℕ) (hxz : ((c * ((X : ℂ[X]) ^ δ) ^ s).eval ζ) ^ p + (z.eval ζ) ^ p = 1) :
    ∀ n, n ≤ s → (X - C ζ) ^ (n / (2 * p)) ∣
      pc_H ((X : ℂ[X]) ^ δ) c (c * ((X : ℂ[X]) ^ δ) ^ s) z s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hns
  have h2p : ∀ m, m / (2 * p) = m / p / 2 := fun m ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  rw [h2p]
  rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
  · simp [h0]
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hpos
    · exact h
  have hid := pc_step2 ((X : ℂ[X]) ^ δ) c z (pc_qc_ne hδ) hc s p hns
  have hq := pc_pi_pow_dvd_apoch hω 0 n
  rw [zero_add, Nat.zero_div, Nat.sub_zero] at hq
  have hqc : pcQc ((X : ℂ[X]) ^ δ) n = qPochShift ((X : ℂ[X]) ^ δ) (X ^ δ) 0 n := by
    have := pc_qc_add ((X : ℂ[X]) ^ δ) 0 n
    rw [zero_add] at this
    rw [this]; simp [pcQc]
  refine pc_val_step hp hω hδ _ _ (pc_coeff_α_zero _ _) (pc_coeff_β_zero _ _ _ _)
    (pc_H ((X : ℂ[X]) ^ δ) c (c * ((X : ℂ[X]) ^ δ) ^ s) z s) _ hn hid ?_ fun k hk1 hkn ↦ ?_
  · rw [hqc]
    exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_of_dvd_left hq _)
  have hj := ih (n - k) (by omega) (by omega)
  rw [h2p] at hj
  have hA := pc_pi_pow_dvd_apoch hω (n - k) k
  rw [show n - k + k = n by omega] at hA
  have hB : (n - k) / p ≤ n / p := Nat.div_le_div_right (by omega)
  by_cases hk : k = 2 * p
  · subst hk
    have hBA : (n - 2 * p) / p = n / p - 2 := by
      rw [mul_comm]; exact Nat.sub_mul_div n p 2
    have hA2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp).2 (by linarith)
    refine pc_term_dvd (a := 0) (by simp) hA hj ?_
    rw [hBA]
    omega
  · refine pc_term_dvd (a := 1) (by rw [pow_one]; exact pc_pi_dvd_coeff hp hω hxz hk _)
      hA hj ?_
    omega

end Val

/-! ### `Q_M`, `P_M` in terms of `F_M`, `Ĥ_M` -/

section Link

variable {A : Type*} [CommRing A]

private lemma pc_apoch_shift_ring (c Q : A) (s k : ℕ) :
    qPochShift (c * Q ^ s) Q 0 k = qPochShift c Q s k := by
  unfold qPochShift
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zero_add, mul_assoc, ← pow_add]

/-- `Q_M(z) = (c; Q)_M F_M` with `x = cQ^M`. -/
private lemma pc_QF_eq (Q c z : A) (M : ℕ) :
    padeDenom Q c M z = qPochShift c Q 0 M * pc_F Q (c * Q ^ M) z M := by
  rw [padeDenom, pc_F, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have e := qPochShift_add c Q 0 M (M - j)
  rw [zero_add, show M + (M - j) = 2 * M - j by omega] at e
  rw [padeDenomCoeff, e, pc_apoch_shift_ring]
  ring

/-- `P_M(z) = Ĥ_M` (with `N = M`, `x = cQ^M`). -/
private lemma pc_PF_eq (Q c z : A) (M : ℕ) :
    padeNum Q c M z = pc_H Q c (c * Q ^ M) z M M := by
  rw [padeNum, pc_H]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [padeNumCoeff, mul_comm]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have e := qPochShift_add c Q (m - j) (M - (m - j)) (M - j)
  rw [show m - j + (M - (m - j)) = M by omega,
    show M - (m - j) + (M - j) = 2 * M - m by omega] at e
  rw [e, pc_apoch_shift_ring]
  ring

private lemma pc_map_QF {B : Type*} [CommRing B] (φ : A →+* B) (Q c z : A) (M : ℕ) :
    φ (padeDenom Q c M z) = padeDenom (φ Q) (φ c) M (φ z) := by
  simp [padeDenom, padeDenomCoeff, map_qChoose, pc_map_qPochShift]

private lemma pc_map_PF {B : Type*} [CommRing B] (φ : A →+* B) (Q c z : A) (M : ℕ) :
    φ (padeNum Q c M z) = padeNum (φ Q) (φ c) M (φ z) := by
  simp [padeNum, padeNumCoeff, map_qChoose, pc_map_qPochShift]

end Link

/-! ### Assembly over `ℂ[q]` and over subrings -/

section Main

private lemma pc_apoch_ne {S : Type*} [CommRing S] [IsDomain S] {c : S[X]} (hc : c ≠ 1) {δ : ℕ}
    (hδ : δ ≠ 0) (t : ℕ) : qPochShift c ((X : S[X]) ^ δ) 0 t ≠ 0 := by
  rw [qPochShift, prod_ne_zero_iff]
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [sub_eq_zero] using (Ne.symm hc)
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp [← pow_mul, hδ, hi.ne'] at this

/-- The per-root statements. -/
private lemma pc_root {ζ : ℂ} {d δ : ℕ} (hd : 0 < d) (hδ : δ ≠ 0) (hζ : IsPrimitiveRoot ζ d)
    {c z : ℂ[X]} (hcz : (c.eval ζ) ^ (d / d.gcd δ) + (z.eval ζ) ^ (d / d.gcd δ) = 1) (M : ℕ) :
    (X - C ζ) ^ ((M / (d / d.gcd δ) + 1) / 2) ∣ padeDenom ((X : ℂ[X]) ^ δ) c M z ∧
      (c ≠ 1 → (X - C ζ) ^ (M / (2 * (d / d.gcd δ))) ∣ padeNum ((X : ℂ[X]) ^ δ) c M z) := by
  set p := d / d.gcd δ
  have hω : IsPrimitiveRoot (ζ ^ δ) p := pc_prim_pow hζ hδ
  have hp : 0 < p := Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  have hx : ((c * ((X : ℂ[X]) ^ δ) ^ M).eval ζ) ^ p + (z.eval ζ) ^ p = 1 := by
    rw [eval_mul, mul_pow, eval_pow, eval_pow, eval_X, ← pow_mul, mul_comm M p, pow_mul,
      hω.pow_eq_one, one_pow, mul_one, hcz]
  have h2p : M / (2 * p) = M / p / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
  refine ⟨?_, fun hc ↦ ?_⟩
  · rw [pc_QF_eq]
    refine dvd_mul_of_dvd_right ((pow_dvd_pow _ ?_).trans (pc_pi_dvd_F hp hω hδ hx M)) _
    omega
  · rw [pc_PF_eq]
    exact pc_pi_dvd_H hp hω hδ (pc_apoch_ne hc hδ) M hx M le_rfl

/-- **Cyclotomic multiplicity of the Padé approximants, over `ℂ[q]`.** Let `Q = q^δ`,
`p = d/gcd(d, δ)` and `Φ_d ∣ cᵖ + zᵖ − 1`. Then `Φ_d^{⌈⌊M/p⌋/2⌉}` divides the Padé denominator
`Q_M(z)` of `F_c(z; Q)`, and, if `c ≠ 1`, `Φ_d^{⌊M/(2p)⌋}` divides the numerator `P_M(z)`. -/
theorem cyclotomic_pow_dvd_padeDenom_padeNum_complex {d δ : ℕ} (hd : 0 < d) (hδ : δ ≠ 0)
    {c z : ℂ[X]}
    (hcz : cyclotomic d ℂ ∣ c ^ (d / d.gcd δ) + z ^ (d / d.gcd δ) - 1) (M : ℕ) :
    cyclotomic d ℂ ^ ((M / (d / d.gcd δ) + 1) / 2) ∣ padeDenom ((X : ℂ[X]) ^ δ) c M z ∧
      (c ≠ 1 → cyclotomic d ℂ ^ (M / (2 * (d / d.gcd δ))) ∣ padeNum ((X : ℂ[X]) ^ δ) c M z) := by
  have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
  have hcyc := cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hroot : ∀ μ ∈ primitiveRoots d ℂ, (c.eval μ) ^ (d / d.gcd δ) +
      (z.eval μ) ^ (d / d.gcd δ) = 1 := by
    intro μ hμ
    have hμ' := (mem_primitiveRoots hd).1 hμ
    have h0 : (cyclotomic d ℂ).eval μ = 0 := by
      exact IsPrimitiveRoot.isRoot_cyclotomic hd hμ'
    obtain ⟨g, hg⟩ := hcz
    have := congrArg (Polynomial.eval μ) hg
    simp only [eval_sub, eval_add, eval_pow, eval_one, eval_mul, h0, zero_mul] at this
    exact sub_eq_zero.1 this
  have hcop : ∀ e : ℕ, Set.Pairwise (primitiveRoots d ℂ : Set ℂ)
      (Function.onFun IsCoprime fun μ ↦ (X - C μ) ^ e) := fun e a _ b _ hab ↦
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow
  have hcomb : ∀ (e : ℕ) (Y : ℂ[X]), (∀ μ ∈ primitiveRoots d ℂ, (X - C μ) ^ e ∣ Y) →
      cyclotomic d ℂ ^ e ∣ Y := fun e Y h ↦ by
    rw [hcyc, ← prod_pow]
    exact prod_dvd_of_coprime (hcop e) h
  refine ⟨hcomb _ _ fun μ hμ ↦ ?_, fun hc ↦ hcomb _ _ fun μ hμ ↦ ?_⟩
  · exact (pc_root hd hδ ((mem_primitiveRoots hd).1 hμ) (hroot μ hμ) M).1
  · exact (pc_root hd hδ ((mem_primitiveRoots hd).1 hμ) (hroot μ hμ) M).2 hc


/-- **Cyclotomic multiplicity of the Padé approximants**, over a domain `S` with an injective
`ι : S →+* ℂ` (e.g. `ℤ`, `ℤ[ω]`). Let `Q = q^δ`, `p = d/gcd(d, δ)` and `Φ_d ∣ cᵖ + zᵖ − 1` in
`S[q]`. Then `Φ_d^{⌈⌊M/p⌋/2⌉} ∣ Q_M(z)`, and, if `c ≠ 1`, `Φ_d^{⌊M/(2p)⌋} ∣ P_M(z)`. -/
theorem cyclotomic_pow_dvd_padeDenom_padeNum {S : Type*} [CommRing S] [IsDomain S]
    (ι : S →+* ℂ) (hι : Function.Injective ι) {d δ : ℕ} (hd : 0 < d) (hδ : δ ≠ 0) {c z : S[X]}
    (hcz : cyclotomic d S ∣ c ^ (d / d.gcd δ) + z ^ (d / d.gcd δ) - 1) (M : ℕ) :
    cyclotomic d S ^ ((M / (d / d.gcd δ) + 1) / 2) ∣ padeDenom ((X : S[X]) ^ δ) c M z ∧
      (c ≠ 1 → cyclotomic d S ^ (M / (2 * (d / d.gcd δ))) ∣
        padeNum ((X : S[X]) ^ δ) c M z) := by
  set φ := Polynomial.mapRingHom ι
  have hφ : Function.Injective φ := Polynomial.map_injective ι hι
  have hcz' : cyclotomic d ℂ ∣ (φ c) ^ (d / d.gcd δ) + (φ z) ^ (d / d.gcd δ) - 1 := by
    have := map_dvd φ hcz
    simpa [φ, map_cyclotomic] using this
  have hX : φ ((X : S[X]) ^ δ) = X ^ δ := by simp [φ]
  have hmon : ∀ e, ((cyclotomic d S) ^ e).Monic := fun e ↦ (cyclotomic.monic d S).pow e
  obtain ⟨h1, h2⟩ := cyclotomic_pow_dvd_padeDenom_padeNum_complex hd hδ hcz' M
  refine ⟨?_, fun hc ↦ ?_⟩
  · rw [← map_dvd_map ι hι (hmon _), Polynomial.map_pow, map_cyclotomic]
    have := pc_map_QF φ ((X : S[X]) ^ δ) c z M
    rw [hX] at this
    rw [show Polynomial.map ι (padeDenom ((X : S[X]) ^ δ) c M z) =
      φ (padeDenom ((X : S[X]) ^ δ) c M z) from rfl, this]
    exact h1
  · have hc' : φ c ≠ 1 := fun h ↦ hc (hφ (by rw [h, map_one]))
    rw [← map_dvd_map ι hι (hmon _), Polynomial.map_pow, map_cyclotomic]
    have := pc_map_PF φ ((X : S[X]) ^ δ) c z M
    rw [hX] at this
    rw [show Polynomial.map ι (padeNum ((X : S[X]) ^ δ) c M z) =
      φ (padeNum ((X : S[X]) ^ δ) c M z) from rfl, this]
    exact h2 hc'

/-- The same, with the hypothesis that `(c; Q)_M` is coprime to `Φ_d` in place of `c ≠ 1`. -/
theorem cyclotomic_pow_dvd_padeDenom_padeNum_of_isCoprime {S : Type*} [CommRing S] [IsDomain S]
    (ι : S →+* ℂ) (hι : Function.Injective ι) {d δ : ℕ} (hd : 0 < d) (hδ : δ ≠ 0) {c z : S[X]}
    {M : ℕ} (hcop : IsCoprime (qPochShift c ((X : S[X]) ^ δ) 0 M) (cyclotomic d S))
    (hcz : cyclotomic d S ∣ c ^ (d / d.gcd δ) + z ^ (d / d.gcd δ) - 1) :
    cyclotomic d S ^ ((M / (d / d.gcd δ) + 1) / 2) ∣ padeDenom ((X : S[X]) ^ δ) c M z ∧
      cyclotomic d S ^ (M / (2 * (d / d.gcd δ))) ∣ padeNum ((X : S[X]) ^ δ) c M z := by
  obtain ⟨h1, h2⟩ := cyclotomic_pow_dvd_padeDenom_padeNum ι hι hd hδ hcz M
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  refine h2 fun hc ↦ ?_
  subst hc
  have h0 : qPochShift (1 : S[X]) ((X : S[X]) ^ δ) 0 M = 0 :=
    prod_eq_zero (mem_range.2 hM) (by simp)
  rw [h0, isCoprime_zero_left] at hcop
  exact not_isUnit_of_degree_pos _ (degree_cyclotomic_pos d S hd) hcop

end Main

end QSeries.Cyclotomic
