module

public import MockTheta.N77AE1Thm337
import Mathlib.Tactic

/-!
# v289 Corollary 158: non-vanishing of the leading term, and the `v187` sum at `e(−h/N)`

* (1) `σ(ζ) ≠ 0` at every primitive root of unity of prime-power order `p^a`
  (`σ(ζ)/2 = P(ζ)` with `P ∈ ℤ[X]`, `P(1) = 1`, and `Φ_{p^a}(1) = p`), hence `f(x) ≠ 0` when the
  reduced denominator of `x` is a prime power, and the leading coefficient `−conj f(r/(2h))/(h√2)`
  of Theorem 337 (1) is nonzero for `h = 2^m`, and for `h = p^m` at even `N`;
* (2) at `ζ = e(−h/N)`, `N = 2M`: `Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2` (Lemma P378 (e) of v277) and its
  expansion from Theorem 337 (1).
-/

@[expose] public section

open Finset Complex QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6

/-! ### Corollary 158 -/

/-- **Corollary 158 (1)**, the leading coefficient: `f(r/(2h)) ≠ 0`, hence
`−conj f(r/(2h))/(h√2) ≠ 0`, when `h = 2^m`, or `h = p^m` (`p` prime) and `N` is even. -/
theorem n77_ae1_cor158_1_lead {N h : ℕ} (hh : 0 < h)
    (hcase : (∃ m, h = 2 ^ m) ∨ ∃ p m, p.Prime ∧ h = p ^ m ∧ Even N) :
    n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h)) ≠ 0 ∧
      ((-1 / (h * √2) : ℝ) : ℂ) *
        (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) ≠ 0 := by
  have hne : n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h)) ≠ 0 := by
    rcases hcase with ⟨m, rfl⟩ | ⟨p, m, hp, rfl, he⟩
    · have hd := n77_ae1_den_dvd (N % (2 * 2 ^ m)) (2 * 2 ^ m)
      rw [show 2 * 2 ^ m = 2 ^ (m + 1) by ring] at hd
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      refine n77_ae1_f_ne_zero Nat.prime_two (a := i) ?_
      convert hi using 3 <;> push_cast <;> ring_nf
    · have h2 : 2 ∣ N % (2 * p ^ m) := (Nat.dvd_mod_iff (Dvd.intro _ rfl)).2 he.two_dvd
      obtain ⟨s, hs⟩ := h2
      have hx : (((N % (2 * p ^ m) : ℕ) : ℚ) / (2 * ((p ^ m : ℕ) : ℚ))) =
          ((s : ℕ) : ℚ) / ((p ^ m : ℕ) : ℚ) := by
        rw [hs]
        have : ((p ^ m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos m).ne'
        push_cast; field_simp
      rw [hx]
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (n77_ae1_den_dvd s (p ^ m))
      exact n77_ae1_f_ne_zero hp hi
  refine ⟨hne, mul_ne_zero ?_ ((map_ne_zero _).2 hne)⟩
  have : (0 : ℝ) < h * √2 := by positivity
  exact_mod_cast (div_ne_zero (by norm_num) this.ne')

/-- **v289 Corollary 158 (1)**, prime-power part: `σ(ζ) ≠ 0` at every primitive root `ζ` of
prime-power order `p^a` (`a ≥ 0`); `f(x) ≠ 0` when `den x = p^a`; and the leading coefficient
`−conj f(r/(2h))/(h√2)` of Theorem 337 (1) is nonzero for `h = 2^m`, and for `h = p^m` at even `N`.

Scope: `σ(ζ) = N6.n6_sigM ζ (p^a)`, `f = n77_ae1_f`; unconditional; the numerical statement
`min_{q ≤ 100, (p, q) = 1}|σ(e(p/q))| = 2` (and with it the non-vanishing for all `h ≤ 50`) is
not formalised.
[formalises: v289 Corollary 158 (1, prime-power part)] -/
theorem n77_ae1_cor158_1 :
    (∀ {ζ : ℂ} {p a : ℕ}, p.Prime → IsPrimitiveRoot ζ (p ^ a) → n6_sigM ζ (p ^ a) ≠ 0) ∧
    (∀ {x : ℚ} {p a : ℕ}, p.Prime → x.den = p ^ a → n77_ae1_f x ≠ 0) ∧
    ∀ {N h : ℕ}, 0 < h → ((∃ m, h = 2 ^ m) ∨ ∃ p m, p.Prime ∧ h = p ^ m ∧ Even N) →
      ((-1 / (h * √2) : ℝ) : ℂ) * (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) ≠ 0 :=
  ⟨n77_ae1_sig_ne_zero, n77_ae1_f_ne_zero, fun hh hc ↦ (n77_ae1_cor158_1_lead hh hc).2⟩

lemma n77_ae1_prim {N h : ℕ} (hN : 0 < N) (hc : Nat.Coprime h N) :
    IsPrimitiveRoot (cexp (-(2 * π * I * h / N))) N := by
  have := Complex.isPrimitiveRoot_exp_of_isCoprime (-(h : ℤ)) N hN.ne'
    (Nat.isCoprime_iff_coprime.2 hc).neg_left
  convert this using 2
  push_cast; ring

/-- **v289 Corollary 158 (2)**: at `ζ = e(−h/N)`, `N = 2M`, `h` coprime to `N`, `r = N mod 2h`:
`Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2` and
`|Σ_{i<M}(−ζ; ζ)_i − N/(2h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) + ½σ̂_J(2πih/N)|
≤ C_J(h/N)^J`.

Scope: the identity is unconditional (Lemma P378 (e) of v277 for every primitive root of even
order); the estimate is Theorem 337 (1) and so uses the hypothesis `n77_ae1_Hyp` (Lemmas P410 (3)
and P411 (2)) and `h ≤ N`; `h` odd is implied by coprimality.
[formalises: v289 Corollary 158 (2, given Lemma P410 and Lemma P411)] -/
theorem n77_ae1_cor158_2 (hyp : n77_ae1_Hyp) (J : ℕ) : ∃ C : ℝ, ∀ M h : ℕ, 0 < M → 0 < h →
    h ≤ 2 * M → Nat.Coprime h (2 * M) →
    ∑ i ∈ range M, (-cexp (-(2 * π * I * h / (2 * M : ℕ))); cexp (-(2 * π * I * h / (2 * M : ℕ))))_i
        = -n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) / 2 ∧
    ‖∑ i ∈ range M,
          (-cexp (-(2 * π * I * h / (2 * M : ℕ))); cexp (-(2 * π * I * h / (2 * M : ℕ))))_i
        - ((((2 * M : ℕ) : ℝ) / (2 * h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((2 * M % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-((((2 * M : ℕ) : ℂ) - (2 * M % (2 * h) : ℕ)) / (48 * h)) +
            h / (24 * (2 * M : ℕ)))) +
        n77_n9_sigHat J (2 * π * I * h / (2 * M : ℕ)) / 2‖ ≤
      C * ((h : ℝ) / (2 * M : ℕ)) ^ J := by
  obtain ⟨C, hC⟩ := n77_ae1_thm337_1s hyp J
  refine ⟨C / 2, fun M h hM hh hN hc ↦ ?_⟩
  have hζ := n77_ae1_prim (by omega : 0 < 2 * M) hc
  have hA := (n77_n9_P378e hζ hM).1
  have hS : ∑ i ∈ range M, (-cexp (-(2 * π * I * h / (2 * M : ℕ)));
      cexp (-(2 * π * I * h / (2 * M : ℕ))))_i =
      -n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) / 2 := by
    rw [hA]; ring
  refine ⟨hS, ?_⟩
  have h1 := hC (2 * M) h hh hN hc
  rw [hS]
  have hc2 : ((((2 * M : ℕ) : ℝ) / (2 * h * √2) : ℝ) : ℂ) =
      ((((2 * M : ℕ) : ℝ) / (h * √2) : ℝ) : ℂ) / 2 := by
    push_cast; ring
  rw [hc2]
  calc _ = ‖n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) +
        ((((2 * M : ℕ) : ℝ) / (h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((2 * M % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-((((2 * M : ℕ) : ℂ) - (2 * M % (2 * h) : ℕ)) / (48 * h)) +
            h / (24 * (2 * M : ℕ)))) -
        n77_n9_sigHat J (2 * π * I * h / (2 * M : ℕ))‖ / 2 := by
        rw [← norm_neg, show (2 : ℝ) = ‖(2 : ℂ)‖ by simp, ← norm_div]
        congr 1; ring
    _ ≤ C * ((h : ℝ) / (2 * M : ℕ)) ^ J / 2 := by gcongr
    _ = _ := by ring

end MockTheta.N77
