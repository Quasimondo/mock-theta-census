module

public import QSeries.Modular.GaussSquare
public import QSeries.Modular.ResidueProjection
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Evaluation of the quadratic Gauss sum `g(a, N)` with Jacobi symbols

`gaussQ a c = g(a, c) = Σ_{r=0}^{c−1} e^{πi a r²/c}` (`ThetaGauss.lean`). For `N = 2^e m`,
`e ≥ 1`, `m` odd, and `a ≡ 1 mod 4` prime to `m`:
`g(a, N) = e^{πi/4} √N · χ₈(a)^{e+1} · (a/m)` (`gaussQ_eval`), with Mathlib's `χ₈` and Jacobi
symbol. The sign of `g(1, N)` comes from the theta transformation (`gaussQ_one_two_mul`); the
dependence on `a` is reduced by the Chinese remainder theorem (`gaussQ_mul`, and the odd version
`gaussQ_mul_odd`) to `2`-powers (`gaussQ_two_pow_twist`, through `g(a, 4B) = 2g(a, B)`) and to
odd prime powers (`gaussQ_prime_pow_add_two`: `g(2t, p^{n+2}) = p g(2t, pⁿ)`, and
`gaussQ_mul_prime`), so Gauss's evaluation of the sign of `g(2, p)` is not needed.
The case `a ≡ 3 mod 4` is not treated.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- `g(x, 2) = 1 + e^{πix/2}`. -/
lemma gaussQ_two (x : ℤ) : gaussQ x 2 = 1 + cexp (π * I * x / 2) := by
  simp [gaussQ, Finset.sum_range_succ]

lemma cexp_pi_I_odd {x : ℤ} (hx : Odd x) : cexp (π * I * x) = -1 := by
  obtain ⟨k, rfl⟩ := hx
  rw [show (π : ℂ) * I * ((2 * k + 1 : ℤ) : ℂ) = π * I + k * (2 * π * I) by push_cast; ring,
    cexp_add_int_mul, Complex.exp_pi_mul_I]

/-- `g(x, 4) = 2e^{πix/4}` for odd `x`. -/
lemma gaussQ_four_odd {x : ℤ} (hx : Odd x) : gaussQ x 4 = 2 * cexp (π * I * x / 4) := by
  rw [gaussQ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one]
  have h2 : cexp (π * I * x * 2 ^ 2 / 4) = -1 := by
    rw [← cexp_pi_I_odd hx]; congr 1; ring
  have h3 : cexp (π * I * x * 3 ^ 2 / 4) = cexp (π * I * x / 4) := by
    rw [← cexp_add_int_mul (π * I * x / 4) x]; congr 1; ring
  rw [h2, h3]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, one_pow, mul_one]
  ring

lemma chi8_sq_eq_one {u : ℤ} (hu : Odd u) : ((ZMod.χ₈ u : ℤ) : ℂ) ^ 2 = 1 := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  have : u % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := hu; omega
  rw [ite_eq_right this]
  split_ifs <;> norm_num

/-- **Twisting a `2`-power Gauss sum**: `g(xu, 2^e) = χ₈(u)^{e+1} g(x, 2^e)` for odd `x`,
`u ≡ 1 mod 4`, `e ≥ 1`. -/
theorem gaussQ_two_pow_twist {x u : ℤ} (hx : Odd x) (hu : u % 4 = 1) :
    ∀ e : ℕ, 1 ≤ e →
      gaussQ (x * u) (2 ^ e) = ((ZMod.χ₈ u : ℤ) : ℂ) ^ (e + 1) * gaussQ x (2 ^ e) := by
  have huo : Odd u := ⟨u / 2, by omega⟩
  have hxu : Odd (x * u) := hx.mul huo
  obtain ⟨j, hj⟩ : ∃ j, u = 1 + 4 * j := ⟨u / 4, by omega⟩
  intro e he
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases (show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with rfl | rfl | h3
    · rw [pow_one, gaussQ_two, gaussQ_two, chi8_sq_eq_one huo, one_mul]
      congr 1
      rw [← cexp_add_int_mul (π * I * x / 2) (x * j)]
      congr 1; rw [hj]; push_cast; ring
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, gaussQ_four_odd hx, gaussQ_four_odd hxu,
        pow_succ, chi8_sq_eq_one huo, one_mul]
      have hc : cexp (π * I * ((x * u : ℤ) : ℂ) / 4) =
          cexp (π * I * ((x * j : ℤ) : ℂ)) * cexp (π * I * x / 4) := by
        rw [← Complex.exp_add]; congr 1; rw [hj]; push_cast; ring
      have hχ : ((ZMod.χ₈ u : ℤ) : ℂ) = cexp (π * I * ((x * j : ℤ) : ℂ)) := by
        rw [ZMod.χ₈_int_eq_if_mod_eight]
        rcases Int.even_or_odd j with hje | hjo
        · obtain ⟨k, hk⟩ := hje
          have h1 : u % 2 ≠ 0 := by omega
          have h2 : u % 8 = 1 := by omega
          rw [ite_eq_right h1, ite_eq_left (Or.inl h2),
            show (π : ℂ) * I * ((x * j : ℤ) : ℂ) = 0 + (x * k : ℤ) * (2 * π * I) by
              rw [hk]; push_cast; ring, cexp_add_int_mul]
          simp
        · have h1 : u % 2 ≠ 0 := by omega
          have h2 : ¬ (u % 8 = 1 ∨ u % 8 = 7) := by obtain ⟨k, hk⟩ := hjo; omega
          rw [ite_eq_right h1, ite_eq_right h2, cexp_pi_I_odd (hx.mul hjo)]
          simp
      rw [hc, hχ]; ring
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
      have hB : Even (2 ^ e') := (Nat.even_pow.2 ⟨even_two, by omega⟩)
      rw [show 2 ^ (e' + 2) = 4 * 2 ^ e' by ring, gaussQ_four_mul hx hB, gaussQ_four_mul hxu hB,
        ih e' (by omega) (by omega)]
      linear_combination (-(2 * ((ZMod.χ₈ u : ℤ) : ℂ) ^ (e' + 1) * gaussQ x (2 ^ e'))) *
        chi8_sq_eq_one huo

/-- `e^{2πit(n + Cm)²/C} = e^{2πitn²/C}`. -/
lemma cexp_two_quad_nat {C : ℕ} (hC : 0 < C) (t : ℤ) (n m : ℕ) :
    cexp (π * I * ((2 * t : ℤ) : ℂ) * ((n + C * m : ℕ) : ℂ) ^ 2 / C) =
      cexp (π * I * ((2 * t : ℤ) : ℂ) * (n : ℂ) ^ 2 / C) := by
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  conv_rhs => rw [← cexp_add_int_mul _ (t * (2 * n * m + C * m ^ 2))]
  congr 1
  push_cast
  field_simp
  ring

/-- **Chinese remainder theorem for `g` with even numerator**: `g(2t, Ap) = g(2tp, A) g(2tA, p)`
for coprime `A, p > 0`. -/
lemma gaussQ_mul_odd {A p : ℕ} (hA0 : 0 < A) (hp0 : 0 < p) (hcop : Nat.Coprime A p) (t : ℤ) :
    gaussQ (2 * t) (A * p) = gaussQ (2 * t * p) A * gaussQ (2 * t * A) p := by
  have hA0' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set T : ℕ → ℂ := fun n ↦ cexp (π * I * ((2 * t : ℤ) : ℂ) * (n : ℂ) ^ 2 / ((A * p : ℕ) : ℂ))
    with hT
  have hTmod : ∀ n : ℕ, T (n % (A * p)) = T n := fun n ↦ by
    have := cexp_two_quad_nat (Nat.mul_pos hA0 hp0) t (n % (A * p)) (n / (A * p))
    rw [Nat.mod_add_div] at this
    exact this.symm
  have hprod : gaussQ (2 * t * p) A * gaussQ (2 * t * A) p =
      ∑ q ∈ Finset.range A ×ˢ Finset.range p, T ((q.1 * p + q.2 * A) % (A * p)) := by
    rw [gaussQ, gaussQ, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [hTmod, ← Complex.exp_add, ← cexp_add_int_mul _ (2 * t * r₁ * r₂)]
    simp only [hT]
    congr 1
    push_cast
    field_simp
    ring
  have hinj : Set.InjOn (fun q : ℕ × ℕ ↦ (q.1 * p + q.2 * A) % (A * p))
      ↑(Finset.range A ×ˢ Finset.range p) := by
    rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hr hs
    have h' : r₁ * p + r₂ * A ≡ s₁ * p + s₂ * A [MOD A * p] := h
    have h1 : r₁ * p ≡ s₁ * p [MOD A] := by
      have := Nat.ModEq.of_mul_right p h'
      unfold Nat.ModEq at this ⊢
      simpa [Nat.add_mul_mod_self_right] using this
    have h2 : r₂ * A ≡ s₂ * A [MOD p] := by
      have := Nat.ModEq.of_mul_left A h'
      unfold Nat.ModEq at this ⊢
      simpa [Nat.mul_add_mod_self_right, Nat.add_comm (r₁ * p), Nat.add_comm (s₁ * p)] using this
    have e1 := (Nat.ModEq.cancel_right_of_coprime hcop h1).eq_of_lt_of_lt hr.1 hs.1
    have e2 := (Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.1 hcop) h2).eq_of_lt_of_lt
      hr.2 hs.2
    rw [e1, e2]
  have himg : (Finset.range A ×ˢ Finset.range p).image
      (fun q : ℕ × ℕ ↦ (q.1 * p + q.2 * A) % (A * p)) = Finset.range (A * p) := by
    refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (Nat.mod_lt _ (Nat.mul_pos hA0 hp0))
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range]
  rw [hprod, ← Finset.sum_image hinj, himg, gaussQ]

/-- `Σ_{r < NK} f(r) = Σ_{k < K} Σ_{s < N} f(Nk + s)`. -/
lemma sum_range_mul_split (f : ℕ → ℂ) (N K : ℕ) :
    ∑ r ∈ range (N * K), f r = ∑ k ∈ range K, ∑ s ∈ range N, f (N * k + s) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma gaussQ_one_eq (x : ℤ) : gaussQ x 1 = 1 := by simp [gaussQ]

/-- **Reduction of odd prime powers**: `g(2t, p^{n+2}) = p g(2t, pⁿ)` for an odd prime `p ∤ t`. -/
theorem gaussQ_prime_pow_add_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t : ℤ}
    (ht : ¬ (p : ℤ) ∣ t) (n : ℕ) : gaussQ (2 * t) (p ^ (n + 2)) = p * gaussQ (2 * t) (p ^ n) := by
  have hp0 : 0 < p := hp.pos
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hpn0 : ((p ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp0 n).ne'
  set N := p ^ (n + 1) with hN
  set F : ℕ → ℂ := fun r ↦ cexp (π * I * ((2 * t : ℤ) : ℂ) * (r : ℂ) ^ 2 / ((N * p : ℕ) : ℂ))
    with hF
  -- the inner sum over `k`
  have hinner : ∀ s : ℕ, ∑ k ∈ range p, F (N * k + s) =
      cexp (π * I * ((2 * t : ℤ) : ℂ) * (s : ℂ) ^ 2 / ((N * p : ℕ) : ℂ)) *
        (if (p : ℤ) ∣ 2 * t * s then (p : ℂ) else 0) := by
    intro s
    rw [← sum_range_cexp_int_mul hp0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add, ← cexp_add_int_mul _ (t * p ^ n * k ^ 2)]
    simp only [hF, hN]
    congr 1
    push_cast
    field_simp
    ring
  have hsum : gaussQ (2 * t) (p ^ (n + 2)) = ∑ s ∈ range N, ∑ k ∈ range p, F (N * k + s) := by
    rw [gaussQ, show p ^ (n + 2) = N * p by rw [hN]; ring, sum_range_mul_split, Finset.sum_comm]
  rw [hsum, Finset.sum_congr rfl fun s _ ↦ hinner s]
  -- only multiples of `p` survive
  have hdvd : ∀ s : ℕ, (p : ℤ) ∣ 2 * t * s ↔ p ∣ s := by
    intro s
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    constructor
    · intro h
      rcases hpZ.dvd_or_dvd h with h | h
      · rcases hpZ.dvd_or_dvd h with h | h
        · exfalso
          have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
          have : 2 ≤ p := hp.two_le
          have : p = 2 := by omega
          exact hp2 this
        · exact absurd h ht
      · exact_mod_cast h
    · intro h; exact Dvd.dvd.mul_left (by exact_mod_cast h) _
  rw [show N = p * p ^ n by rw [hN]; ring, sum_range_mul_split]
  rw [gaussQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left ((hdvd _).2 ⟨j, by ring⟩)]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    field_simp
    ring
  · intro i hi hi0
    rw [ite_eq_right (fun h ↦ hi0 ?_), mul_zero]
    have h1 := (hdvd _).1 h
    have h2 : p ∣ i := (Nat.dvd_add_right (dvd_mul_right p j)).1 h1
    exact Nat.eq_zero_of_dvd_of_lt h2 (Finset.mem_range.1 hi)
  · intro h; exact absurd (Finset.mem_range.2 hp0) h

lemma isCoprime_prime_not_dvd {u : ℤ} {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : IsCoprime u ((p ^ n : ℕ) : ℤ)) : ¬ (p : ℤ) ∣ u := by
  intro hd
  have h1 : IsCoprime u (p : ℤ) := by
    obtain ⟨a, b, hab⟩ := h
    exact ⟨a, b * (p : ℤ) ^ (n - 1), by
      rw [← hab]; push_cast
      rw [show (p : ℤ) ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega]; ring⟩
  exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (h1.isUnit_of_dvd' hd dvd_rfl)

/-- **Twisting an odd Gauss sum by a Jacobi symbol**: `g(2ut, m) = (u/m) g(2t, m)` for odd
`m`, `t`, `u` prime to `m`. -/
theorem gaussQ_odd_twist : ∀ m : ℕ, Odd m → ∀ t u : ℤ, IsCoprime t m → IsCoprime u m →
    gaussQ (2 * (u * t)) m = jacobiSym u m * gaussQ (2 * t) m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ t u _ _; simp [gaussQ_one_eq, jacobiSym.one_right]
  | prime_pow p n hp hn =>
    intro hodd t u ht hu
    have hp' : p.Prime := hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow.2 ⟨even_two, hn.ne'⟩))
    have := Fact.mk hp'
    have hpt := isCoprime_prime_not_dvd hp' hn ht
    have hpu := isCoprime_prime_not_dvd hp' hn hu
    have hu0 : (u : ZMod p) ≠ 0 := fun h ↦ hpu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 h)
    have hut : ¬ (p : ℤ) ∣ u * t := fun h ↦
      ((Nat.prime_iff_prime_int.1 hp').dvd_or_dvd h).elim hpu hpt
    have hJ : (jacobiSym u p : ℂ) ^ 2 = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]; exact_mod_cast legendreSym.sq_one p hu0
    rw [jacobiSym.pow_right]
    push_cast
    have key : ∀ k : ℕ, gaussQ (2 * (u * t)) (p ^ k) = (jacobiSym u p : ℂ) ^ k *
        gaussQ (2 * t) (p ^ k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | h2
        · simp [gaussQ_one_eq]
        · rw [pow_one, pow_one, gaussQ_mul_prime hp2 hu0 (fun h ↦
            hpt ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).1 h)),
            ← jacobiSym.legendreSym.to_jacobiSym]
          rfl
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          rw [gaussQ_prime_pow_add_two hp' hp2 hut, gaussQ_prime_pow_add_two hp' hp2 hpt,
            ih k' (by omega), pow_add, hJ]
          ring
    exact key n
  | coprime a b ha hb hab iha ihb =>
    intro hodd t u ht hu
    have hao : Odd a := Nat.Odd.of_mul_left hodd
    have hbo : Odd b := Nat.Odd.of_mul_right hodd
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    push_cast at ht hu
    rw [gaussQ_mul_odd (by omega) (by omega) hab, gaussQ_mul_odd (by omega) (by omega) hab,
      show 2 * (u * t) * b = 2 * (u * (t * b)) by ring,
      show 2 * (u * t) * a = 2 * (u * (t * a)) by ring,
      iha hao (t * b) u (ht.of_mul_right_left.mul_left ?_) hu.of_mul_right_left,
      ihb hbo (t * a) u (ht.of_mul_right_right.mul_left ?_) hu.of_mul_right_right,
      jacobiSym.mul_right, show 2 * t * (b : ℤ) = 2 * (t * b) by ring,
      show 2 * t * (a : ℤ) = 2 * (t * a) by ring]
    · push_cast; ring
    · exact Nat.isCoprime_iff_coprime.2 hab
    · exact Nat.isCoprime_iff_coprime.2 hab.symm

/-- `e^{πi/4} √2 = 1 + i`. -/
lemma cexp_pi_I_div_four_mul_sqrt_two : cexp (π * I / 4) * (Real.sqrt 2 : ℂ) = 1 + I := by
  rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (1 + I) / 2 * h

/-- **Evaluation of the quadratic Gauss sum**: for `N = 2^e m`, `e ≥ 1`, `m` odd, and
`a ≡ 1 mod 4` prime to `m`, `g(a, N) = e^{πi/4} √N χ₈(a)^{e+1} (a/m)`. -/
theorem gaussQ_eval {e m : ℕ} (he : 1 ≤ e) (hm : Odd m) {a : ℤ} (ha : a % 4 = 1)
    (hcop : IsCoprime a m) :
    gaussQ a (2 ^ e * m) = cexp (π * I / 4) * (Real.sqrt ((2 ^ e * m : ℕ) : ℝ) : ℂ) *
      ((ZMod.χ₈ a : ℤ) : ℂ) ^ (e + 1) * (jacobiSym a m : ℂ) := by
  have hA : Even (2 ^ e) := Nat.even_pow.2 ⟨even_two, by omega⟩
  have hA0 : 0 < 2 ^ e := pow_pos two_pos e
  have hm0 : 0 < m := hm.pos
  have hcop' : Nat.Coprime (2 ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.prime_two.coprime_iff_not_dvd).2 (fun h ↦
      (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h)))
  have h1 := gaussQ_mul hA hA0 hm0 hcop' a
  have h2 := gaussQ_mul hA hA0 hm0 hcop' 1
  have hmZ : Odd (m : ℤ) := by exact_mod_cast hm
  have h3 := gaussQ_two_pow_twist hmZ ha e he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hcop2 : IsCoprime ((2 : ℤ) ^ e') (m : ℤ) := by
    refine IsCoprime.pow_left ?_
    obtain ⟨k, hk⟩ := hmZ
    exact ⟨-k, 1, by rw [hk]; ring⟩
  have h4 := gaussQ_odd_twist m hm (2 ^ e') a (by exact_mod_cast hcop2) hcop
  have h5 := gaussQ_one_two_mul (A := 2 ^ e' * m) (Nat.mul_pos (pow_pos two_pos e') hm0)
  rw [show 2 * (2 ^ e' * m) = 2 ^ (e' + 1) * m by ring] at h5
  rw [one_mul, one_mul, h5] at h2
  rw [h1, show a * ((m : ℕ) : ℤ) = (m : ℤ) * a by ring, h3,
    show a * ((2 ^ (e' + 1) : ℕ) : ℤ) = 2 * (a * 2 ^ e') by push_cast; ring, h4,
    show 2 * (2 : ℤ) ^ e' = ((2 ^ (e' + 1) : ℕ) : ℤ) by push_cast; ring]
  have hsq : (Real.sqrt ((2 ^ (e' + 1) * m : ℕ) : ℝ) : ℂ) =
      Real.sqrt 2 * Real.sqrt ((2 ^ e' * m : ℕ) : ℝ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    congr 2; push_cast; ring
  rw [hsq, ← mul_assoc (cexp _), cexp_pi_I_div_four_mul_sqrt_two]
  linear_combination (-(((ZMod.χ₈ a : ℤ) : ℂ) ^ (e' + 1 + 1) * (jacobiSym a m : ℂ))) * h2

end QSeries.Modular
