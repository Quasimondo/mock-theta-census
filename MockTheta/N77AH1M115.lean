module

public import MockTheta.N77AA3C153b
public import QSeries.Cyclotomic.ModPrimeCheck
import Mathlib.Tactic

/-!
# v284 Observation M115: the zeros of `A_±(h/m; z)` at `z^m = −1` for odd `m ≤ 25`

`A_±(h/m; z) = Σ_{r<m} ζ^{r(r+1)/2}(zy_±)^r Π_{k=1}^{r}(1 + ζ^k y_±)` (`zf_Wc m ζ z y_± 0`),
`ζ = e^{2πih/m}`, `y_± = e^{∓2πi/(3m)}`. With `ω = e^{iπ/(3m)}`, a primitive `6m`-th root of
unity: `ζ = ω^{6h}`, `z = ω^{3(2j+1)}` (`j < m`), `y₊ = ω^{6m−2}`, `y₋ = ω²`, so `A_± = P(ω)`
with `P ∈ ℤ[X]`. One evaluation of `P` at a primitive `6m`-th root of unity modulo a prime
`p ≡ 1 (mod 6m)` (`QSeries.Cyclotomic.aeval_ne_zero_of_natCast`) proves `A_± ≠ 0`; the two
zeros at `m = 3` are `n77_aa1_Aplus_zero` and `n77_aa3_Aminus_zero2`.
-/

@[expose] public section

open Complex Finset Polynomial
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z2 QSeries.Cyclotomic

/-! ### The sum in any commutative ring -/

/-- `c_r = Π_{k=1}^{r} zyζ^k(1 + ζ^k y)` in a commutative ring. -/
def n77_ah1_cc {R : Type*} [CommRing R] (ζ z y : R) : ℕ → R
  | 0 => 1
  | r + 1 => n77_ah1_cc ζ z y r * (z * y * ζ ^ (r + 1) * (1 + ζ ^ (r + 1) * y))

lemma n77_ah1_cc_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (ζ z y : R)
    (r : ℕ) : f (n77_ah1_cc ζ z y r) = n77_ah1_cc (f ζ) (f z) (f y) r := by
  induction r with
  | zero => simp [n77_ah1_cc]
  | succ r ih => simp [n77_ah1_cc, ih]

lemma n77_ah1_cc_eq (ζ z y : ℂ) (r : ℕ) : zf_cc ζ z y r = n77_ah1_cc ζ z y r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [zf_cc, n77_ah1_cc, ih]

lemma n77_ah1_Wc_eq (m : ℕ) (ζ z y : ℂ) :
    zf_Wc m ζ z y 0 = ∑ r ∈ range m, n77_ah1_cc ζ z y r := by
  simp [zf_Wc, n77_ah1_cc_eq]

/-! ### The same sum modulo `p` on natural numbers -/

/-- One step `(ζ^r, c_r, Σ_{i<r} c_i) ↦ (ζ^{r+1}, c_{r+1}, Σ_{i≤r} c_i)` modulo `p`. -/
def n77_ah1_step (p a z y : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match t with
  | (b, c, s) =>
    (b * a % p, c * (z * y % p * (b * a % p) % p * ((1 + b * a % p * y) % p) % p) % p,
      (s + c) % p)

/-- `(ζ^r, c_r, Σ_{i<r} c_i)` modulo `p`. -/
def n77_ah1_nst (p a z y : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 0)
  | r + 1 => n77_ah1_step p a z y (n77_ah1_nst p a z y r)

lemma n77_ah1_nst_cast (p a z y r : ℕ) :
    ((n77_ah1_nst p a z y r).1 : ZMod p) = (a : ZMod p) ^ r ∧
    ((n77_ah1_nst p a z y r).2.1 : ZMod p) = n77_ah1_cc (a : ZMod p) z y r ∧
    ((n77_ah1_nst p a z y r).2.2 : ZMod p) =
      ∑ i ∈ range r, n77_ah1_cc (a : ZMod p) z y i := by
  induction r with
  | zero => simp [n77_ah1_nst, n77_ah1_cc]
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rcases e : n77_ah1_nst p a z y r with ⟨b, c, s⟩
    rw [e] at h1 h2 h3
    simp only [n77_ah1_nst, e, n77_ah1_step, n77_ah1_cc, sum_range_succ, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1 h2 h3 ⊢
    rw [h1, h2, h3, ← pow_succ]
    exact ⟨rfl, by ring, rfl⟩

lemma n77_ah1_nst_lt {p : ℕ} (hp : 0 < p) (a z y r : ℕ) :
    (n77_ah1_nst p a z y (r + 1)).2.2 < p := by
  rcases e : n77_ah1_nst p a z y r with ⟨b, c, s⟩
  simp only [n77_ah1_nst, e, n77_ah1_step]
  exact Nat.mod_lt _ hp

/-! ### The check -/

/-- The two zeros: `(m, h, j) = (3, 1, 0)` for `A₊`, `(3, 2, 2)` for `A₋`. -/
def n77_ah1_exc (m h j : ℕ) (plus : Bool) : Bool :=
  m == 3 && (if plus then h == 1 && j == 0 else h == 2 && j == 2)

/-- The exponent of `y_±` in powers of `ω`. -/
def n77_ah1_ye (m : ℕ) (plus : Bool) : ℕ := if plus then 6 * m - 2 else 2

/-- `A_±(h/m; ω^{3(2j+1)})` evaluated at `ω = g` modulo `p`. -/
def n77_ah1_val (m p g h j : ℕ) (plus : Bool) : ℕ :=
  (n77_ah1_nst p (g ^ (6 * h) % p) (g ^ (3 * (2 * j + 1)) % p) (g ^ n77_ah1_ye m plus % p)
    m).2.2

/-- `g` is a primitive `6m`-th root modulo `p`, and every non-exceptional value is nonzero. -/
def n77_ah1_chk (m p g : ℕ) : Bool :=
  primCheck p g (6 * m) && (List.range m).all fun h ↦ Nat.gcd h m != 1 ||
    (List.range m).all fun j ↦
      (n77_ah1_exc m h j true || n77_ah1_val m p g h j true != 0) &&
      (n77_ah1_exc m h j false || n77_ah1_val m p g h j false != 0)

/-- `ω = e^{iπ/(3m)}`. -/
def n77_ah1_om (m : ℕ) : ℂ := cexp (π * I / (3 * m))

lemma n77_ah1_om_def (m : ℕ) : n77_ah1_om m = cexp (π * I / (3 * m)) := rfl

lemma n77_ah1_om_prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (n77_ah1_om m) (6 * m) := by
  have := Complex.isPrimitiveRoot_exp (6 * m) (by omega)
  rw [n77_ah1_om_def]
  convert this using 2
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

lemma n77_ah1_om_pow (m k : ℕ) : n77_ah1_om m ^ k = cexp (k * π * I / (3 * m)) := by
  rw [n77_ah1_om, ← Complex.exp_nat_mul]; congr 1; ring

/-- The core: a non-exceptional `A_±(h/m; ω^{3(2j+1)})` is nonzero. -/
theorem n77_ah1_core {m p g : ℕ} [Fact p.Prime] (hm : 0 < m) (hc : n77_ah1_chk m p g = true)
    {h j : ℕ} (hh : h < m) (hcop : Nat.Coprime h m) (hj : j < m) (plus : Bool)
    (he : n77_ah1_exc m h j plus = false) :
    zf_Wc m (n77_ah1_om m ^ (6 * h)) (n77_ah1_om m ^ (3 * (2 * j + 1)))
      (n77_ah1_om m ^ n77_ah1_ye m plus) 0 ≠ 0 := by
  simp only [n77_ah1_chk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨hprim, hall⟩ := hc
  have hv : n77_ah1_val m p g h j plus ≠ 0 := by
    rcases hall h hh with h0 | h1
    · exact absurd hcop h0
    · obtain ⟨hp, hm'⟩ := h1 j hj
      cases plus
      · rcases hm' with h | h
        · rw [he] at h; exact absurd h (by decide)
        · exact h
      · rcases hp with h | h
        · rw [he] at h; exact absurd h (by decide)
        · exact h
  set P : ℤ[X] := ∑ r ∈ range m, n77_ah1_cc ((X : ℤ[X]) ^ (6 * h)) (X ^ (3 * (2 * j + 1)))
    (X ^ n77_ah1_ye m plus) r with hP
  have hval : ∀ {R : Type} [CommRing R] (w : R), aeval w P =
      ∑ r ∈ range m, n77_ah1_cc (w ^ (6 * h)) (w ^ (3 * (2 * j + 1))) (w ^ n77_ah1_ye m plus) r :=
    fun w ↦ by
      rw [hP, map_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have := n77_ah1_cc_map (aeval w).toRingHom ((X : ℤ[X]) ^ (6 * h)) (X ^ (3 * (2 * j + 1)))
        (X ^ n77_ah1_ye m plus) r
      simpa using this
  rw [n77_ah1_Wc_eq, ← hval]
  have hlt : n77_ah1_val m p g h j plus < p := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact n77_ah1_nst_lt (Fact.out : p.Prime).pos _ _ _ _
  refine aeval_ne_zero_of_natCast (n77_ah1_om_prim hm) (by omega) hprim
    (v := n77_ah1_val m p g h j plus) ?_ (by rwa [Nat.mod_eq_of_lt hlt])
  rw [hval, n77_ah1_val, (n77_ah1_nst_cast _ _ _ _ _).2.2]
  simp only [ZMod.natCast_mod, Nat.cast_pow]

/-! ### Every `ζ`, `z`, `y_±` as a power of `ω` -/

lemma n77_ah1_om3m {m : ℕ} (hm : 0 < m) : n77_ah1_om m ^ (3 * m) = -1 := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [n77_ah1_om_pow, show ((3 * m : ℕ) : ℂ) * π * I / (3 * m) = π * I by push_cast; field_simp,
    Complex.exp_pi_mul_I]

lemma n77_ah1_yp {m : ℕ} (hm : 0 < m) :
    cexp (-(2 * π * I / (3 * m))) = n77_ah1_om m ^ n77_ah1_ye m true := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h6 := (n77_ah1_om_prim hm).pow_eq_one
  have hne : n77_ah1_om m ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  refine mul_right_cancel₀ hne ?_
  rw [show n77_ah1_ye m true = 6 * m - 2 from rfl, ← pow_add, Nat.sub_add_cancel (by omega),
    h6, n77_ah1_om_pow, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast; field_simp; ring

lemma n77_ah1_ym (m : ℕ) : cexp (2 * π * I / (3 * m)) = n77_ah1_om m ^ n77_ah1_ye m false := by
  rw [show n77_ah1_ye m false = 2 from rfl, n77_ah1_om_pow]; push_cast; ring_nf

lemma n77_ah1_rep {m : ℕ} (hm : 0 < m) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ m) (hz : z ^ m = -1) :
    ∃ h < m, Nat.Coprime h m ∧ ζ = n77_ah1_om m ^ (6 * h) ∧
      ∃ j < m, z = n77_ah1_om m ^ (3 * (2 * j + 1)) := by
  have hω := n77_ah1_om_prim hm
  have : NeZero m := ⟨hm.ne'⟩
  have hω6 : IsPrimitiveRoot (n77_ah1_om m ^ 6) m := hω.pow (by omega) rfl
  obtain ⟨h, hh, he⟩ := hω6.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hcop : Nat.Coprime h m := (hω6.pow_iff_coprime hm h).1 (he ▸ hζ)
  have h3 : n77_ah1_om m ^ 3 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hu : (z / n77_ah1_om m ^ 3) ^ m = 1 := by
    rw [div_pow, ← pow_mul, hz, n77_ah1_om3m hm]; norm_num
  obtain ⟨j, hj, hje⟩ := hω6.eq_pow_of_pow_eq_one hu
  refine ⟨h, hh, hcop, by rw [← he, ← pow_mul], j, hj, ?_⟩
  rw [eq_div_iff h3] at hje
  rw [← hje, ← pow_mul, ← pow_add]; ring_nf

/-! ### The theorem for one `m`, from its check -/

lemma n77_ah1_exc_true {m h j : ℕ} (e : n77_ah1_exc m h j true = true) :
    m = 3 ∧ h = 1 ∧ j = 0 := by
  simpa [n77_ah1_exc] using e

lemma n77_ah1_exc_false {m h j : ℕ} (e : n77_ah1_exc m h j false = true) :
    m = 3 ∧ h = 2 ∧ j = 2 := by
  simpa [n77_ah1_exc] using e

lemma n77_ah1_zero_exc {m p g : ℕ} [Fact p.Prime] (hm : 0 < m) (hc : n77_ah1_chk m p g = true)
    {h j : ℕ} (hh : h < m) (hcop : Nat.Coprime h m) (hj : j < m) (plus : Bool)
    (h0 : zf_Wc m (n77_ah1_om m ^ (6 * h)) (n77_ah1_om m ^ (3 * (2 * j + 1)))
      (n77_ah1_om m ^ n77_ah1_ye m plus) 0 = 0) : n77_ah1_exc m h j plus = true := by
  by_contra he
  exact n77_ah1_core hm hc hh hcop hj plus (by simpa using he) h0

/-- Observation M115 for one odd `m`, given its check. -/
theorem n77_ah1_of_chk {m p g : ℕ} [Fact p.Prime] (hm : 0 < m) (hc : n77_ah1_chk m p g = true)
    {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ m) (hz : z ^ m = -1) :
    (zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 = 0 →
      m = 3 ∧ ζ = cexp (2 * π * I / 3) ∧ z = cexp (π * I / 3)) ∧
    (zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 = 0 →
      m = 3 ∧ ζ = cexp (4 * π * I / 3) ∧ z = cexp (-(π * I / 3))) ∧
    ¬(zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 = 0 ∧
      zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 = 0) := by
  obtain ⟨h, hh, hcop, rfl, j, hj, rfl⟩ := n77_ah1_rep hm hζ hz
  rw [n77_ah1_yp hm, n77_ah1_ym]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := n77_ah1_exc_true (n77_ah1_zero_exc hm hc hh hcop hj true h0)
    refine ⟨rfl, ?_, ?_⟩ <;> rw [n77_ah1_om_pow] <;> congr 1 <;> push_cast <;> ring
  · obtain ⟨rfl, rfl, rfl⟩ := n77_ah1_exc_false (n77_ah1_zero_exc hm hc hh hcop hj false h0)
    refine ⟨rfl, ?_, ?_⟩ <;> rw [n77_ah1_om_pow]
    · congr 1; push_cast; ring
    · rw [show ((3 * (2 * 2 + 1) : ℕ) : ℂ) * π * I / (3 * ((3 : ℕ) : ℂ)) =
        -(π * I / 3) + 2 * π * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
        mul_one]
  · have e1 := n77_ah1_exc_true (n77_ah1_zero_exc hm hc hh hcop hj true h1)
    have e2 := n77_ah1_exc_false (n77_ah1_zero_exc hm hc hh hcop hj false h2)
    omega

/-! ### The certificates -/

/-- The prime `p ≡ 1 (mod 6m)` and the primitive `6m`-th root `g` modulo `p`, for odd `m ≤ 25`. -/
def n77_ah1_tbl : ℕ → ℕ × ℕ
  | 1 => (100003, 7121)
  | 3 => (100153, 61709)
  | 5 => (100291, 29106)
  | 7 => (100003, 98331)
  | 9 => (100279, 64060)
  | 11 => (100057, 50381)
  | 13 => (100153, 61176)
  | 15 => (100621, 51825)
  | 17 => (100267, 54369)
  | 19 => (100207, 19526)
  | 21 => (100297, 78270)
  | 23 => (100189, 95790)
  | 25 => (100501, 8604)
  | _ => (2, 1)

lemma n77_ah1_tbl_ok {m : ℕ} (ho : Odd m) (hl : m ≤ 25) :
    (n77_ah1_tbl m).1.Prime ∧ n77_ah1_chk m (n77_ah1_tbl m).1 (n77_ah1_tbl m).2 = true := by
  interval_cases m <;>
    first
    | exact absurd ho (by decide)
    | exact ⟨by norm_num [n77_ah1_tbl], by decide +kernel⟩

/-! ### Observation M115 -/

lemma n77_ah1_zero_plus :
    zf_Wc 3 (cexp (2 * π * I / 3)) (cexp (π * I / 3))
      (cexp (-(2 * π * I / (3 * ((3 : ℕ) : ℂ))))) 0 = 0 := by
  have e1 : cexp (2 * π * I / 3) = cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) := by
    congr 1; push_cast; ring
  have e2 : cexp (-(2 * π * I / (3 * ((3 : ℕ) : ℂ)))) = cexp (-(2 * π * I / 9)) := by
    congr 1; push_cast; ring
  rw [e1, e2]
  exact n77_aa1_Aplus_zero

lemma n77_ah1_zero_minus :
    zf_Wc 3 (cexp (4 * π * I / 3)) (cexp (-(π * I / 3)))
      (cexp (2 * π * I / (3 * ((3 : ℕ) : ℂ)))) 0 = 0 := by
  have e1 : cexp (4 * π * I / 3) = cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) := by
    congr 1; push_cast; ring
  have e2 : cexp (2 * π * I / (3 * ((3 : ℕ) : ℂ))) = cexp (2 * π * I / 9) := by
    congr 1; push_cast; ring
  rw [e1, e2]
  exact n77_aa3_Aminus_zero2

/-- **Observation M115** of v284. For odd `1 ≤ m ≤ 25`, every primitive `m`-th root of unity `ζ`
(`ζ = e^{2πih/m}`, `gcd(h, m) = 1`) and every antipodal point `z^m = −1`:
`A₊(h/m; z) = 0` only at `(m, ζ, z) = (3, e^{2πi/3}, e^{iπ/3})`, `A₋(h/m; z) = 0` only at
`(3, e^{4πi/3}, e^{−iπ/3})` (and there they do vanish), and `A₊`, `A₋` never vanish together.

Scope: `A_±(h/m; z) = zf_Wc m ζ z y_± 0` with `y_± = e^{∓2πi/(3m)}`; the pairs `(h, z)` are
given as primitive roots `ζ` and points `z` with `z^m = −1`; certified by one evaluation modulo a
prime `p ≡ 1 (mod 6m)` per value (`n77_ah1_tbl`, `decide +kernel`); nothing is left out.
[formalises: v284 Observation M115] -/
theorem n77_ah1_M115 {m : ℕ} (ho : Odd m) (hl : m ≤ 25) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hz : z ^ m = -1) :
    (zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 = 0 ↔
      m = 3 ∧ ζ = cexp (2 * π * I / 3) ∧ z = cexp (π * I / 3)) ∧
    (zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 = 0 ↔
      m = 3 ∧ ζ = cexp (4 * π * I / 3) ∧ z = cexp (-(π * I / 3))) ∧
    ¬(zf_Wc m ζ z (cexp (-(2 * π * I / (3 * m)))) 0 = 0 ∧
      zf_Wc m ζ z (cexp (2 * π * I / (3 * m))) 0 = 0) := by
  obtain ⟨hp, hc⟩ := n77_ah1_tbl_ok ho hl
  have : Fact (n77_ah1_tbl m).1.Prime := ⟨hp⟩
  obtain ⟨h1, h2, h3⟩ := n77_ah1_of_chk ho.pos hc hζ hz
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact n77_ah1_zero_plus
  · rintro ⟨rfl, rfl, rfl⟩; exact n77_ah1_zero_minus

end MockTheta.N77
