module

public import MockTheta.N77AH1SigA
public import MockTheta.N77AH1SigB
public import MockTheta.N77AH1SigC
public import MockTheta.N77AH1SigD
import Mathlib.Tactic

/-!
# v289 Corollary 158 (1): `min_{q ≤ 100}|σ(e(p/q))| = 2`, and the whole of part (1)

`|σ(ζ)| ≥ 2` at every primitive root of unity of order `q ≤ 100` (`q = 1, 2` exactly, `σ = ±2`;
`3 ≤ q ≤ 100` by the ball checks of `N77AH1SigA`–`N77AH1SigD`), with equality at `ζ = 1`; hence
`σ(ζ) ≠ 0` for all orders `≤ 100`, `f(x) ≠ 0` when `den x ≤ 100`, and the leading coefficient
`−conj f(r/(2h))/(h√2)` of Theorem 337 (1) is nonzero for every `1 ≤ h ≤ 50` and every `N`.
-/

@[expose] public section

open Complex Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N6

lemma n77_ah1_sig_one : n6_sigM (1 : ℂ) 1 = 2 := by
  norm_num [n6_sigM, qPochhammer]

lemma n77_ah1_sig_two : n6_sigM (-1 : ℂ) 2 = -2 := by
  norm_num [n6_sigM, qPochhammer, sum_range_succ]

/-- `|σ(ζ)| ≥ 2` at every primitive root of unity `ζ` of order `1 ≤ q ≤ 100`. -/
theorem n77_ah1_sig_ge {q : ℕ} (h1 : 1 ≤ q) (h100 : q ≤ 100) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) : 2 ≤ ‖n6_sigM ζ q‖ := by
  interval_cases q
  · rw [IsPrimitiveRoot.one_right_iff.1 hζ, n77_ah1_sig_one]; norm_num
  · rw [hζ.eq_neg_one_of_two_right, n77_ah1_sig_two]; norm_num
  exacts [n77_ah1_sig3 hζ, n77_ah1_sig4 hζ, n77_ah1_sig5 hζ, n77_ah1_sig6 hζ, n77_ah1_sig7 hζ,
    n77_ah1_sig8 hζ, n77_ah1_sig9 hζ, n77_ah1_sig10 hζ, n77_ah1_sig11 hζ, n77_ah1_sig12 hζ,
    n77_ah1_sig13 hζ, n77_ah1_sig14 hζ, n77_ah1_sig15 hζ, n77_ah1_sig16 hζ, n77_ah1_sig17 hζ,
    n77_ah1_sig18 hζ, n77_ah1_sig19 hζ, n77_ah1_sig20 hζ, n77_ah1_sig21 hζ, n77_ah1_sig22 hζ,
    n77_ah1_sig23 hζ, n77_ah1_sig24 hζ, n77_ah1_sig25 hζ, n77_ah1_sig26 hζ, n77_ah1_sig27 hζ,
    n77_ah1_sig28 hζ, n77_ah1_sig29 hζ, n77_ah1_sig30 hζ, n77_ah1_sig31 hζ, n77_ah1_sig32 hζ,
    n77_ah1_sig33 hζ, n77_ah1_sig34 hζ, n77_ah1_sig35 hζ, n77_ah1_sig36 hζ, n77_ah1_sig37 hζ,
    n77_ah1_sig38 hζ, n77_ah1_sig39 hζ, n77_ah1_sig40 hζ, n77_ah1_sig41 hζ, n77_ah1_sig42 hζ,
    n77_ah1_sig43 hζ, n77_ah1_sig44 hζ, n77_ah1_sig45 hζ, n77_ah1_sig46 hζ, n77_ah1_sig47 hζ,
    n77_ah1_sig48 hζ, n77_ah1_sig49 hζ, n77_ah1_sig50 hζ, n77_ah1_sig51 hζ, n77_ah1_sig52 hζ,
    n77_ah1_sig53 hζ, n77_ah1_sig54 hζ, n77_ah1_sig55 hζ, n77_ah1_sig56 hζ, n77_ah1_sig57 hζ,
    n77_ah1_sig58 hζ, n77_ah1_sig59 hζ, n77_ah1_sig60 hζ, n77_ah1_sig61 hζ, n77_ah1_sig62 hζ,
    n77_ah1_sig63 hζ, n77_ah1_sig64 hζ, n77_ah1_sig65 hζ, n77_ah1_sig66 hζ, n77_ah1_sig67 hζ,
    n77_ah1_sig68 hζ, n77_ah1_sig69 hζ, n77_ah1_sig70 hζ, n77_ah1_sig71 hζ, n77_ah1_sig72 hζ,
    n77_ah1_sig73 hζ, n77_ah1_sig74 hζ, n77_ah1_sig75 hζ, n77_ah1_sig76 hζ, n77_ah1_sig77 hζ,
    n77_ah1_sig78 hζ, n77_ah1_sig79 hζ, n77_ah1_sig80 hζ, n77_ah1_sig81 hζ, n77_ah1_sig82 hζ,
    n77_ah1_sig83 hζ, n77_ah1_sig84 hζ, n77_ah1_sig85 hζ, n77_ah1_sig86 hζ, n77_ah1_sig87 hζ,
    n77_ah1_sig88 hζ, n77_ah1_sig89 hζ, n77_ah1_sig90 hζ, n77_ah1_sig91 hζ, n77_ah1_sig92 hζ,
    n77_ah1_sig93 hζ, n77_ah1_sig94 hζ, n77_ah1_sig95 hζ, n77_ah1_sig96 hζ, n77_ah1_sig97 hζ,
    n77_ah1_sig98 hζ, n77_ah1_sig99 hζ, n77_ah1_sig100 hζ]

/-- `f(x) ≠ 0` when the reduced denominator of `x` is at most `100`. -/
theorem n77_ah1_f_ne_zero {x : ℚ} (hx : x.den ≤ 100) : n77_ae1_f x ≠ 0 := by
  unfold n77_ae1_f
  refine mul_ne_zero (Complex.exp_ne_zero _) fun h ↦ ?_
  have := n77_ah1_sig_ge x.den_pos hx (Complex.isPrimitiveRoot_exp_rat x)
  rw [h, norm_zero] at this
  norm_num at this

/-- **v289 Corollary 158 (1)**, numerical part: `min_{1 ≤ q ≤ 100, gcd(p, q) = 1}|σ(e(p/q))| = 2`
(attained at `p/q = 0/1`); hence `σ(ζ) ≠ 0` at every primitive root of unity of order `≤ 100`,
and the leading coefficient `−conj f(r/(2h))/(h√2)` of Theorem 337 (1) (`r = N mod 2h`) is
nonzero for every `1 ≤ h ≤ 50` and every `N`.

Scope: `σ(ζ) = N6.n6_sigM ζ q` at a root of order `q`, `f = n77_ae1_f`; `|σ| ≥ 2` is certified
by ball arithmetic at scale `2¹²⁸` (`decide +kernel`), `q = 1, 2` exactly; the coprimality of
`h` and `N` is not needed for the last clause.
[formalises: v289 Corollary 158 (1, numerical part)] -/
theorem n77_ah1_cor158_1_num :
    IsLeast {x : ℝ | ∃ q p : ℕ, 1 ≤ q ∧ q ≤ 100 ∧ Nat.Coprime p q ∧
      x = ‖n6_sigM (cexp (2 * π * I * (p / q))) q‖} 2 ∧
    (∀ {q : ℕ} {ζ : ℂ}, 1 ≤ q → q ≤ 100 → IsPrimitiveRoot ζ q → n6_sigM ζ q ≠ 0) ∧
    ∀ {N h : ℕ}, 0 < h → h ≤ 50 →
      ((-1 / (h * √2) : ℝ) : ℂ) *
        (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) ≠ 0 := by
  refine ⟨⟨⟨1, 0, le_rfl, by norm_num, by norm_num, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [n77_ah1_sig_one]
  · rintro x ⟨q, p, h1, h100, hcop, rfl⟩
    exact n77_ah1_sig_ge h1 h100 (Complex.isPrimitiveRoot_exp_of_coprime p q (by omega) hcop)
  · intro q ζ h1 h100 hζ h0
    have := n77_ah1_sig_ge h1 h100 hζ
    rw [h0, norm_zero] at this
    norm_num at this
  · intro N h hh h50
    refine mul_ne_zero ?_ ((map_ne_zero _).2 (n77_ah1_f_ne_zero ?_))
    · have : (0 : ℝ) < h * √2 := by positivity
      exact_mod_cast (div_ne_zero (by norm_num) this.ne')
    · have hd := Nat.le_of_dvd (by omega) (n77_ae1_den_dvd (N % (2 * h)) (2 * h))
      have e : (((N % (2 * h) : ℕ) : ℚ) / (2 * (h : ℚ))) =
          ((N % (2 * h) : ℕ) : ℚ) / ((2 * h : ℕ) : ℚ) := by push_cast; ring
      rw [e]
      omega

/-- **v289 Corollary 158 (1)**: `σ(ζ) ≠ 0` at every primitive root of unity of prime-power order,
hence `f(x) ≠ 0` when `den x` is a prime power, and the leading coefficient
`−conj f(r/(2h))/(h√2)` of Theorem 337 (1) is nonzero for `h = 2^m`, and for `h = p^m` at even
`N`; `min_{1 ≤ q ≤ 100, gcd(p, q) = 1}|σ(e(p/q))| = 2`, so the leading coefficient is nonzero
for every `1 ≤ h ≤ 50` (and every `N`).

Scope: the combination of `n77_ae1_cor158_1` (prime-power part) and `n77_ah1_cor158_1_num`
(numerical part, ball arithmetic in the kernel); nothing is left out.
[formalises: v289 Corollary 158 (1)] -/
theorem n77_ah1_cor158_1 :
    ((∀ {ζ : ℂ} {p a : ℕ}, p.Prime → IsPrimitiveRoot ζ (p ^ a) → n6_sigM ζ (p ^ a) ≠ 0) ∧
      (∀ {x : ℚ} {p a : ℕ}, p.Prime → x.den = p ^ a → n77_ae1_f x ≠ 0) ∧
      ∀ {N h : ℕ}, 0 < h → ((∃ m, h = 2 ^ m) ∨ ∃ p m, p.Prime ∧ h = p ^ m ∧ Even N) →
        ((-1 / (h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) ≠ 0) ∧
    IsLeast {x : ℝ | ∃ q p : ℕ, 1 ≤ q ∧ q ≤ 100 ∧ Nat.Coprime p q ∧
      x = ‖n6_sigM (cexp (2 * π * I * (p / q))) q‖} 2 ∧
    (∀ {q : ℕ} {ζ : ℂ}, 1 ≤ q → q ≤ 100 → IsPrimitiveRoot ζ q → n6_sigM ζ q ≠ 0) ∧
    ∀ {N h : ℕ}, 0 < h → h ≤ 50 →
      ((-1 / (h * √2) : ℝ) : ℂ) *
        (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) ≠ 0 :=
  ⟨n77_ae1_cor158_1, n77_ah1_cor158_1_num⟩

end MockTheta.N77
