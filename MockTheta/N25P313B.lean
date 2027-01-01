module

public import MockTheta.N25LArith
public import MockTheta.N25LDom
import Mathlib.Tactic

/-!
# v235 Lemma P313 (b), (c), (d): the quartic character `χ` of `ℤ[√15]` and `T(D)` modulo 4

`docs/addendum-v235.md` §4. With the character `χ` of `MockTheta/N25LChar.lean` (values in `ℂ`,
`χ((β)) = χ₀(β)`, `χ(I) = χ₀(β)η` for non-principal `I` with `I𝔭₇ = (β)`, `η² = i`) and
`S_χ(D) = Σ_{N(𝔞) = D} χ(𝔞)` (`n25_lSf n25_lχ D`):

* `n25_lemmaP313_b`: Lemma P313 (b);
* `n25_lemmaP313_c`: Lemma P313 (c), with the multiplicativity and the Euler product of `S_χ`;
* `n25_l_hypT : n25_kHypT`: Lemma P313 (d) in the encoding of `MockTheta/N25T246.lean`
  (`T(D) = 2A₀(D)` for `D ≡ 59`, `T(D) = 2B₁(D)` for `D ≡ 11 (mod 60)`);
* `n25_lemmaP313`: the whole lemma, with (a) from `n25_lemmaP313_a`.

## Proof of (d)

`r(D) = 2(A + B)` and `S_χ(D) = 2(A₀ − B₀)`, resp. `2i(A₁ − B₁)` (`MockTheta/N25LDom.lean`);
by the Euler products (`MockTheta/N25LLocal.lean`) `r(D) = NR(D)`, `S_χ(D) = NS(D)·u`. With `O`
the set of primes with odd exponent and `P(D) = ∏_{p∈O} (v_p(D) + 1)`:

1. an inert prime in `O`: `r(D) = 0`, so `A = B = 0` and `T(D) = 0`;
2. otherwise `r(D) = P(D)·a`, `a` odd; if a prime `≡ ±7, ±17 (mod 60)` lies in `O`, then
   `S_χ(D) = 0`, so `T(D) = r(D)/2` and `4T(D) = 2P(D)·a`, with `4 ∣ P(D)`, and
   `P(D) ≡ 4 (mod 8)` iff `n25_kTCase D` (`MockTheta/N25LArith.lean`);
3. otherwise `NS(D) = P(D)·b`, `b` odd, `u = ±1` (resp. `±i`), and
   `4T(D) = P(D)(a ± b) ≡ 0 (mod 8)`, so `T(D) ≡ 0 (mod 4)`.

In case 3 this replaces the text's comparison of the `2`-adic valuations of `R(D)` and
`½S_χ(D)` by `4 ∣ P(D)` and `a ± b` even.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Ideal Finset

lemma n25_l_coprime30 {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) : Nat.Coprime D 30 :=
  Nat.Coprime.coprime_dvd_right (by norm_num : 30 ∣ 60) (n25_i_coprime hD)

/-- `x = N·u` with `x ∈ ℤ`, `u ∈ {±1, ±i}`, `N ≠ 0`: `x = ±N`. -/
lemma n25_l_eq_cases {x : ℤ} {N : ℕ} {u : ℂ} (hu : n25_lIsU u) (hN : N ≠ 0)
    (h : (x : ℂ) = (N : ℂ) * u) : x = N ∨ x = -N := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases n25_l_isU_cases hu with rfl | rfl | rfl | rfl
  · left
    have : (x : ℝ) = N := by simpa using hre
    exact_mod_cast this
  · right
    have : (x : ℝ) = -N := by simpa using hre
    exact_mod_cast this
  · exact absurd (by simpa using him.symm) hN
  · exact absurd (by simpa using him) hN

/-- `i·x = N·u` with `x ∈ ℤ`, `u ∈ {±1, ±i}`, `N ≠ 0`: `x = ±N`. -/
lemma n25_l_eqI_cases {x : ℤ} {N : ℕ} {u : ℂ} (hu : n25_lIsU u) (hN : N ≠ 0)
    (h : Complex.I * (x : ℂ) = (N : ℂ) * u) : x = N ∨ x = -N := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases n25_l_isU_cases hu with rfl | rfl | rfl | rfl
  · exact absurd (by simpa using hre.symm) hN
  · exact absurd (by simpa using hre) hN
  · left
    have : (x : ℝ) = N := by simpa using him
    exact_mod_cast this
  · right
    have : (x : ℝ) = -N := by simpa using him
    exact_mod_cast this

/-- **Lemma P313 (d) for `D ≡ 59 (mod 60)`**: `T(D) = 2A₀(D)`. -/
theorem n25_l_T59 {D : ℕ} (hD : D % 60 = 59) (h1 : ¬ n25_kOne D) :
    (n25_kTCase D → 2 * (n25_dA0 D : ℤ) ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kTCase D → 2 * (n25_dA0 D : ℤ) ≡ 0 [ZMOD 4]) := by
  have hD30 := n25_l_coprime30 (Or.inr hD)
  obtain ⟨hR, u, hu, hS⟩ := n25_l_shape hD30
  have hR2 := n25_l_rI59 hD
  have hS2 := n25_l_S59 hD
  by_cases hin : ∃ p ∈ n25_kOddPrimes D, chi p = -1
  · have h0 := n25_l_NR_zero hin
    have hA : n25_dA0 D = 0 := by omega
    have hnT : ¬ n25_kTCase D := fun hT ↦ by
      obtain ⟨p, hp, hc⟩ := hin
      exact (n25_l_TCase_O hT).1 p hp hc
    refine ⟨fun hT ↦ absurd hT hnT, fun _ ↦ ?_⟩
    rw [hA]
    rfl
  · push Not at hin
    obtain ⟨a, ha, hNR⟩ := n25_l_NR_shape hD30 hin
    have h4 := n25_l_PO_four (Or.inr hD) h1
    by_cases hnp : ∃ p ∈ n25_kOddPrimes D, n25_kNP p
    · rw [n25_l_NS_zero hnp, Nat.cast_zero, zero_mul, hS2] at hS
      have hAB : n25_dA0 D = n25_dB0 D := by
        have : (n25_dA0 D : ℂ) = n25_dB0 D := by linear_combination hS / 2
        exact_mod_cast this
      have h4A : 4 * n25_dA0 D = n25_lPO D * a := by
        rw [← hNR, ← hR, hR2, hAB]; ring
      have hk := n25_l_PO_eight (Or.inr hD) hnp
      obtain ⟨h8a, h8b⟩ := n25_l_arith_np h4A ha h4
      exact ⟨fun hT ↦ h8a (hk.2 hT), fun hT ↦ h8b fun h ↦ hT (hk.1 h)⟩
    · push Not at hnp
      obtain ⟨b, hb, hNS⟩ := n25_l_NS_shape hD30 hin hnp
      have hnT : ¬ n25_kTCase D := fun hT ↦ by
        obtain ⟨p, hp, hc⟩ := (n25_l_TCase_O hT).2
        exact hnp p hp hc
      refine ⟨fun hT ↦ absurd hT hnT, fun _ ↦ ?_⟩
      have hN : n25_lPO D * b ≠ 0 :=
        Nat.mul_ne_zero (n25_l_PO_pos D).ne' (Odd.pos hb).ne'
      have hc : ((2 * ((n25_dA0 D : ℤ) - n25_dB0 D) : ℤ) : ℂ) =
          ((n25_lPO D * b : ℕ) : ℂ) * u := by
        rw [← hNS]; push_cast; rw [← hS2, hS]
      have hR' : 2 * (n25_dA0 D + n25_dB0 D) = n25_lPO D * a := by rw [← hNR, ← hR, hR2]
      rcases n25_l_eq_cases hu hN hc with hx | hx
      · exact n25_l_arith_pr hR' (s := 1) (by rw [hx, mul_one]) (Or.inl rfl) ha hb h4
      · exact n25_l_arith_pr hR' (s := -1) (by rw [hx]; ring) (Or.inr rfl) ha hb h4

/-- **Lemma P313 (d) for `D ≡ 11 (mod 60)`**: `T(D) = 2B₁(D)`. -/
theorem n25_l_T11 {D : ℕ} (hD : D % 60 = 11) (h1 : ¬ n25_kOne D) :
    (n25_kTCase D → 2 * (n25_dB1 D : ℤ) ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kTCase D → 2 * (n25_dB1 D : ℤ) ≡ 0 [ZMOD 4]) := by
  have hD30 := n25_l_coprime30 (Or.inl hD)
  obtain ⟨hR, u, hu, hS⟩ := n25_l_shape hD30
  have hR2 := n25_l_rI11 hD
  have hS2 := n25_l_S11 hD
  by_cases hin : ∃ p ∈ n25_kOddPrimes D, chi p = -1
  · have h0 := n25_l_NR_zero hin
    have hB : n25_dB1 D = 0 := by omega
    have hnT : ¬ n25_kTCase D := fun hT ↦ by
      obtain ⟨p, hp, hc⟩ := hin
      exact (n25_l_TCase_O hT).1 p hp hc
    refine ⟨fun hT ↦ absurd hT hnT, fun _ ↦ ?_⟩
    rw [hB]
    rfl
  · push Not at hin
    obtain ⟨a, ha, hNR⟩ := n25_l_NR_shape hD30 hin
    have h4 := n25_l_PO_four (Or.inl hD) h1
    by_cases hnp : ∃ p ∈ n25_kOddPrimes D, n25_kNP p
    · rw [n25_l_NS_zero hnp, Nat.cast_zero, zero_mul, hS2] at hS
      have hAB : n25_dA1 D = n25_dB1 D := by
        have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        have : (n25_dA1 D : ℂ) - n25_dB1 D = 0 := (mul_eq_zero.1 hS).resolve_left hI
        exact_mod_cast sub_eq_zero.1 this
      have h4B : 4 * n25_dB1 D = n25_lPO D * a := by
        rw [← hNR, ← hR, hR2, hAB]; ring
      have hk := n25_l_PO_eight (Or.inl hD) hnp
      obtain ⟨h8a, h8b⟩ := n25_l_arith_np h4B ha h4
      exact ⟨fun hT ↦ h8a (hk.2 hT), fun hT ↦ h8b fun h ↦ hT (hk.1 h)⟩
    · push Not at hnp
      obtain ⟨b, hb, hNS⟩ := n25_l_NS_shape hD30 hin hnp
      have hnT : ¬ n25_kTCase D := fun hT ↦ by
        obtain ⟨p, hp, hc⟩ := (n25_l_TCase_O hT).2
        exact hnp p hp hc
      refine ⟨fun hT ↦ absurd hT hnT, fun _ ↦ ?_⟩
      have hN : n25_lPO D * b ≠ 0 :=
        Nat.mul_ne_zero (n25_l_PO_pos D).ne' (Odd.pos hb).ne'
      have hc : Complex.I * ((2 * ((n25_dA1 D : ℤ) - n25_dB1 D) : ℤ) : ℂ) =
          ((n25_lPO D * b : ℕ) : ℂ) * u := by
        rw [← hNS, ← hS, hS2]; push_cast; ring
      have hR' : 2 * (n25_dB1 D + n25_dA1 D) = n25_lPO D * a := by
        rw [← hNR, ← hR, hR2]; ring
      rcases n25_l_eqI_cases hu hN hc with hx | hx
      · exact n25_l_arith_pr hR' (s := -1) (by linear_combination -hx) (Or.inr rfl) ha hb h4
      · exact n25_l_arith_pr hR' (s := 1) (by linear_combination -hx) (Or.inl rfl) ha hb h4

/-! ## Lemma P313 (d) -/

/-- **v235 Lemma P313 (d)**: let `T(D) = 2A₀(D)` for `D ≡ 59 (mod 60)` and `T(D) = 2B₁(D)` for
`D ≡ 11 (mod 60)`, and `D = D₀f²` with `D₀` squarefree. Whenever `D` is not of the form
`p^{4a+1}m²` (`p` prime, `p ∤ m`): if `D₀ = pq` with both `p, q ≡ ±7, ±17 (mod 60)` and
`v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`, then `T(D) ≡ 2 (mod 4)`; in every other case `T(D) ≡ 0 (mod 4)`.

Scope: the statement is `n25_kHypT` of `MockTheta/N25T246.lean`: `T(D) = 2A₀(D)`, resp.
`2B₁(D)`, with the counts `n25_dA0`, `n25_dB1` on `𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}`
(`n25_dFD`), for every natural number `D ≡ 59`, resp. `11 (mod 60)` (this is `D = 60n − 1`,
`n ≥ 1`, resp. `D = 60n + 11`, `n ≥ 0`); "`D` of the form `p^{4a+1}m²`" is `n25_kOne D`
(`n25_kOne_iff_pow`), and the case `T(D) ≡ 2` is `n25_kTCase D`
(`∃ p q, n25_kTwo D p q ∧ n25_kNP p ∧ n25_kNP q`). The proof follows the text through the
quartic character `χ` (`n25_lχ`, Lemma P313 (b)) and the Euler products of `S_χ(D)` and of
the number of ideals of norm `D` (`n25_l_shape`, with the local factors of the text,
`n25_l_loc_χ`, `n25_l_loc_one`), and `T(D) = R + ½S_χ`, resp. `R − S_χ/(2i)`
(`n25_l_S59`, `n25_l_S11`, `n25_l_rI59`, `n25_l_rI11`). In the case where every prime with
odd exponent is `≡ 1, 11, 49, 59 (mod 60)` the text compares the `2`-adic valuations of `R(D)`
and `½S_χ(D)`; here `4T(D) = P(a ± b)` with `4 ∣ P = ∏_{v_p(D) odd} (v_p(D) + 1)` and `a`, `b`
odd is used instead (`n25_l_T59`, `n25_l_T11`). No hypothesis.
[formalises: v235 Lemma P313 (d)] -/
theorem n25_l_hypT : n25_kHypT :=
  fun _ h1 ↦ ⟨fun h59 ↦ n25_l_T59 h59 h1, fun h11 ↦ n25_l_T11 h11 h1⟩

/-! ## Lemma P313 (b) -/

lemma n25_l_coprime_of_mod {p : ℕ} (h : p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59 ∨
    p % 60 = 7 ∨ p % 60 = 17 ∨ p % 60 = 43 ∨ p % 60 = 53) : Nat.Coprime p 30 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  have h30 : p % 30 = 1 ∨ p % 30 = 11 ∨ p % 30 = 19 ∨ p % 30 = 29 ∨ p % 30 = 7 ∨
      p % 30 = 17 ∨ p % 30 = 13 ∨ p % 30 = 23 := by omega
  rcases h30 with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

/-- A prime `p` with `χ₆₀(p) = 1` splits: there is an ideal of norm `p`, and every ideal `P` of
norm `p` has `(p) = PP̄` and `P̄ ≠ P`. -/
lemma n25_l_split_facts {p : ℕ} (hp : p.Prime) (hc : chi p = 1) :
    (∃ P : Ideal ZSqrt15, absNorm P = p) ∧ ∀ P : Ideal ZSqrt15, absNorm P = p →
      span {(p : ZSqrt15)} = P * P.map conj ∧ P.map conj ≠ P := by
  obtain ⟨b, hb, hbb, -⟩ := exists_sq_of_chi hp hc
  have hb' : -b * -b = 15 := (neg_mul_neg b b).trans hb
  have hne : primeAbove (-b) hb' ≠ primeAbove b hb := fun h ↦ by
    have h1 := primeAbove_inf hp b hb hbb
    rw [h, inf_idem] at h1
    have h2 := congrArg absNorm h1
    rw [absNorm_primeAbove, absNorm_span_natCast] at h2
    have := hp.one_lt
    nlinarith
  refine ⟨⟨_, absNorm_primeAbove b hb⟩, fun P hP ↦ ⟨?_, ?_⟩⟩
  · rw [mul_map_conj, hP]
  · rcases eq_primeAbove_of_absNorm hp b hb hP with rfl | rfl
    · rw [map_conj_primeAbove]; exact hne
    · rw [map_conj_primeAbove, primeAbove_congr (-(-b)) _ (neg_neg b) hb]
      exact hne.symm

/-- **v235 Lemma P313 (b)**: `χ₀` extends to a character `χ` on the ideals of `ℤ[√15]` prime
to `30`. For a prime `p ≡ 1, 11, 49, 59 (mod 60)`, `(p) = 𝔭𝔭̄` with `𝔭` principal and
`χ(𝔭̄) = χ(𝔭)`; for a prime `p ≡ ±7, ±17 (mod 60)`, `(p) = 𝔭𝔭̄` with `𝔭` not principal and
`χ(𝔭̄) = −χ(𝔭)`.

Scope: `𝒪_K = ℤ[√15]` is `QSeries.Arithmetic.SqrtFifteen.ZSqrt15`; `χ = n25_lχ` is defined on
all ideals, with values in `ℂ`, and meaningful on the ideals `I` with `N(I)` prime to `30`
(`Nat.Coprime (absNorm I) 30`). Fractional ideals are not used: the extension is to the monoid
of integral ideals prime to `30`, which suffices for (c) and (d) (the character of the group of
fractional ideals prime to `30` is determined by it). `χ₀(β)` for `β ∈ ZSqrt15` is
`n25_lχ0 β`, the value of `n25_gχ0` (Lemma P313 (a), `MockTheta/N25P313.lean`) at the image of
`β` in `ℤ√15`, as a complex number. The extension is explicit: `χ(I) = χ₀(β)·η` for a
non-principal `I` with `I𝔭₇ = (β)`, `η = (1 + i)/√2` (`n25_lχ_np`); the text only asserts
existence (the extension is unique up to the choice of `χ(𝔭₇)`, a square root of
`χ₀(8 + √15) = −i`). That `χ` is a ray class character modulo `30` is expressed only through
`χ((β)) = χ₀(β)`, `χ₀(x + y√15)` being a function of `x mod 30` and `y mod 2`; the ray class
group itself is not formalised. The clauses: `χ((β)) = χ₀(β)` for `β` of norm prime to `30`;
`χ((1)) = 1`; `χ(IJ) = χ(I)χ(J)`; the values are eighth roots of unity; `χ(Ī) = χ(I)` for principal
and `χ(Ī) = −χ(I)` for non-principal `I` (`Ī = I.map conj`), which gives the two statements on
`χ(𝔭̄)`; for the primes `p` of the two residue classes: an ideal of norm `p` exists, and every ideal
`𝔭` of norm `p` satisfies `(p) = 𝔭𝔭̄`, `𝔭̄ ≠ 𝔭`, is principal resp. not principal, and
`χ(𝔭̄) = ±χ(𝔭)`. ("`p ≥ 7`" of the text is implied by the residue classes.)
[formalises: v235 Lemma P313 (b)] -/
theorem n25_lemmaP313_b :
    (∀ β : ZSqrt15, Nat.Coprime (absNorm (span {β})) 30 → n25_lχ (span {β}) = n25_lχ0 β) ∧
    n25_lχ ⊤ = 1 ∧
    (∀ I J : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 → Nat.Coprime (absNorm J) 30 →
      n25_lχ (I * J) = n25_lχ I * n25_lχ J) ∧
    (∀ I : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 → n25_lχ I ^ 8 = 1) ∧
    (∀ I : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 →
      ((∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = n25_lχ I) ∧
      ((¬ ∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = -n25_lχ I)) ∧
    (∀ p : ℕ, p.Prime → (p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59) →
      (∃ P : Ideal ZSqrt15, absNorm P = p) ∧ ∀ P : Ideal ZSqrt15, absNorm P = p →
        span {(p : ZSqrt15)} = P * P.map conj ∧ P.map conj ≠ P ∧
        (∃ β : ZSqrt15, P = span {β}) ∧ n25_lχ (P.map conj) = n25_lχ P) ∧
    (∀ p : ℕ, p.Prime → (p % 60 = 7 ∨ p % 60 = 17 ∨ p % 60 = 43 ∨ p % 60 = 53) →
      (∃ P : Ideal ZSqrt15, absNorm P = p) ∧ ∀ P : Ideal ZSqrt15, absNorm P = p →
        span {(p : ZSqrt15)} = P * P.map conj ∧ P.map conj ≠ P ∧
        (¬ ∃ β : ZSqrt15, P = span {β}) ∧ n25_lχ (P.map conj) = -n25_lχ P) := by
  refine ⟨fun β hβ ↦ n25_lχ_span hβ, n25_lχ_top, fun I J hI hJ ↦ n25_lχ_mul hI hJ,
    fun I hI ↦ n25_lχ_pow_eight hI, fun I hI ↦ n25_lχ_conj hI, fun p hp h60 ↦ ?_,
    fun p hp h60 ↦ ?_⟩
  · have hc : chi p = 1 := (chi_eq_one_iff p).2 (by omega)
    obtain ⟨hex, hall⟩ := n25_l_split_facts hp hc
    refine ⟨hex, fun P hP ↦ ⟨(hall P hP).1, (hall P hP).2, ?_⟩⟩
    have hpr : ∃ β : ZSqrt15, P = span {β} := exists_eq_span (by rw [hP]; omega)
    have hPc : Nat.Coprime (absNorm P) 30 := by rw [hP]; exact n25_l_coprime_of_mod (by omega)
    exact ⟨hpr, (n25_lχ_conj hPc).1 hpr⟩
  · have hc : chi p = 1 := (chi_eq_one_iff p).2 (by omega)
    obtain ⟨hex, hall⟩ := n25_l_split_facts hp hc
    refine ⟨hex, fun P hP ↦ ⟨(hall P hP).1, (hall P hP).2, ?_⟩⟩
    have hpr : ¬ ∃ β : ZSqrt15, P = span {β} := fun ⟨β, hβ⟩ ↦
      ne_span_of_absNorm (by rw [hP]; omega) β hβ
    have hPc : Nat.Coprime (absNorm P) 30 := by rw [hP]; exact n25_l_coprime_of_mod (by omega)
    exact ⟨hpr, (n25_lχ_conj hPc).2 hpr⟩

/-! ## Lemma P313 (c) -/

/-- **v235 Lemma P313 (c)**: `S_χ(D) = Σ_{N(𝔞) = D} χ(𝔞)` is multiplicative, and
`S_χ(60n − 1) = 2(A₀(60n − 1) − B₀(60n − 1)) = −2c(F₃(1, 1); n)`,
`S_χ(60n + 11) = 2i(A₁(60n + 11) − B₁(60n + 11)) = 2i·c(F₁(1, 1); n)`.

Scope: `S_χ(D)` is `n25_lSf n25_lχ D`, the sum of `χ = n25_lχ` (Lemma P313 (b)) over the finite
set of ideals of `ZSqrt15` of norm `D`, as a complex number. "Multiplicative in prime powers of
`D`" is stated as: `S_χ(1) = 1`, `S_χ(mn) = S_χ(m)S_χ(n)` for coprime `m`, `n` prime to `30`,
and the Euler product `S_χ(D) = ∏_{p ∣ D} S_χ(p^{v_p(D)})` for `D` prime to `30` (the local
factors are `n25_l_loc_χ`). `A₀, B₀, A₁, B₁` are `n25_dA0, …` (`MockTheta/N25DDefs.lean`),
`c(F₃(1, 1); n) = n25_dcF3 n`, `c(F₁(1, 1); n) = n25_dcF1 n`; the second equalities are Lemma
P312 (a) (`n25_lemmaP312_a`). `60n − 1` is a natural number, `n ≥ 1`. No hypothesis.
[formalises: v235 Lemma P313 (c)] -/
theorem n25_lemmaP313_c :
    n25_lSf n25_lχ 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → Nat.Coprime m 30 → Nat.Coprime n 30 →
      n25_lSf n25_lχ (m * n) = n25_lSf n25_lχ m * n25_lSf n25_lχ n) ∧
    (∀ D : ℕ, Nat.Coprime D 30 →
      n25_lSf n25_lχ D = ∏ p ∈ D.primeFactors, n25_lSf n25_lχ (p ^ D.factorization p)) ∧
    (∀ n : ℕ, 1 ≤ n →
      n25_lSf n25_lχ (60 * n - 1) =
        2 * ((n25_dA0 (60 * n - 1) : ℂ) - n25_dB0 (60 * n - 1)) ∧
      n25_lSf n25_lχ (60 * n - 1) = -2 * (n25_dcF3 n : ℂ)) ∧
    ∀ n : ℕ,
      n25_lSf n25_lχ (60 * n + 11) =
        2 * Complex.I * ((n25_dA1 (60 * n + 11) : ℂ) - n25_dB1 (60 * n + 11)) ∧
      n25_lSf n25_lχ (60 * n + 11) = 2 * Complex.I * (n25_dcF1 n : ℂ) := by
  obtain ⟨⟨-, h3⟩, h1⟩ := n25_lemmaP312_a
  refine ⟨n25_l_Sf_one n25_l_mult_χ, fun m n hmn hm hn ↦ n25_l_Sf_mul n25_l_mult_χ hmn hm hn,
    fun D hD ↦ n25_l_Sf_prod n25_l_mult_χ hD, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have hS := n25_l_S59 (D := 60 * n - 1) (by omega)
    refine ⟨hS, ?_⟩
    have e : ((-n25_dcF3 n : ℤ) : ℂ) =
        (((n25_dA0 (60 * n - 1) : ℤ) - n25_dB0 (60 * n - 1) : ℤ) : ℂ) := by rw [h3 n hn]
    push_cast at e
    rw [hS, ← e]
    ring
  · have hS := n25_l_S11 (D := 60 * n + 11) (by omega)
    refine ⟨hS, ?_⟩
    have e : ((n25_dcF1 n : ℤ) : ℂ) =
        (((n25_dA1 (60 * n + 11) : ℤ) - n25_dB1 (60 * n + 11) : ℤ) : ℂ) := by rw [h1 n]
    push_cast at e
    rw [hS, e]

/-! ## The whole lemma -/

/-- **v235 Lemma P313**: (a) `χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x)` is a multiplicative
homomorphism on the elements of `ℤ[√15]` prime to `30`, trivial on the units `±(4 + √15)^ℤ`
and invariant under conjugation; (b) it extends to a character `χ` on the ideals prime to `30`
with `χ(𝔭̄) = χ(𝔭)` for `p ≡ 1, 11, 49, 59` and `χ(𝔭̄) = −χ(𝔭)` for `p ≡ ±7, ±17 (mod 60)`;
(c) `S_χ(60n − 1) = 2(A₀ − B₀) = −2c(F₃(1, 1); n)`, `S_χ(60n + 11) = 2i(A₁ − B₁) =
2i·c(F₁(1, 1); n)`; (d) `T(D) ≡ 2 (mod 4)` iff `D₀ = pq` with `p, q ≡ ±7, ±17 (mod 60)` and
`v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`, `T(D) ≡ 0 (mod 4)` otherwise, outside `D = p^{4a+1}m²`.

Scope: the conjunction of `n25_lemmaP313_a` (part (a), on Mathlib's `ℤ√15`, values in `ℤ[i]`),
`n25_lemmaP313_b`, `n25_lemmaP313_c` and `n25_l_hypT` (part (d), the statement `n25_kHypT`);
see their Scope paragraphs (integral ideals only in (b); `χ` explicit with values in `ℂ`;
`S_χ` as `n25_lSf n25_lχ`; `T(D) = 2A₀(D)`, resp. `2B₁(D)`). No hypothesis.
[formalises: v235 Lemma P313] -/
theorem n25_lemmaP313 :
    ((∀ α β : ℤ√15, IsCoprime α.norm 30 → IsCoprime β.norm 30 →
      IsCoprime (α * β).norm 30 ∧ n25_gχ0 (α * β) = n25_gχ0 α * n25_gχ0 β) ∧
    n25_gχ0 1 = 1 ∧
    (∀ α : ℤ√15, IsCoprime α.norm 30 → n25_gχ0 α ^ 4 = 1) ∧
    (∀ u : (ℤ√15)ˣ, ∃ k : ℤ, u = n25_gε ^ k ∨ u = -n25_gε ^ k) ∧
    (n25_gχ0 (-1) = 1 ∧ n25_gχ0 ⟨4, 1⟩ = 1) ∧
    (∀ k : ℤ, n25_gχ0 ((n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1 ∧
      n25_gχ0 ((-n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1) ∧
    (∀ u : (ℤ√15)ˣ, n25_gχ0 u = 1) ∧
    ∀ α : ℤ√15, n25_gχ0 (star α) = n25_gχ0 α) ∧
    ((∀ β : ZSqrt15, Nat.Coprime (absNorm (span {β})) 30 → n25_lχ (span {β}) = n25_lχ0 β) ∧
    n25_lχ ⊤ = 1 ∧
    (∀ I J : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 → Nat.Coprime (absNorm J) 30 →
      n25_lχ (I * J) = n25_lχ I * n25_lχ J) ∧
    (∀ I : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 → n25_lχ I ^ 8 = 1) ∧
    (∀ I : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 →
      ((∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = n25_lχ I) ∧
      ((¬ ∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = -n25_lχ I)) ∧
    (∀ p : ℕ, p.Prime → (p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59) →
      (∃ P : Ideal ZSqrt15, absNorm P = p) ∧ ∀ P : Ideal ZSqrt15, absNorm P = p →
        span {(p : ZSqrt15)} = P * P.map conj ∧ P.map conj ≠ P ∧
        (∃ β : ZSqrt15, P = span {β}) ∧ n25_lχ (P.map conj) = n25_lχ P) ∧
    (∀ p : ℕ, p.Prime → (p % 60 = 7 ∨ p % 60 = 17 ∨ p % 60 = 43 ∨ p % 60 = 53) →
      (∃ P : Ideal ZSqrt15, absNorm P = p) ∧ ∀ P : Ideal ZSqrt15, absNorm P = p →
        span {(p : ZSqrt15)} = P * P.map conj ∧ P.map conj ≠ P ∧
        (¬ ∃ β : ZSqrt15, P = span {β}) ∧ n25_lχ (P.map conj) = -n25_lχ P)) ∧
    (n25_lSf n25_lχ 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → Nat.Coprime m 30 → Nat.Coprime n 30 →
      n25_lSf n25_lχ (m * n) = n25_lSf n25_lχ m * n25_lSf n25_lχ n) ∧
    (∀ D : ℕ, Nat.Coprime D 30 →
      n25_lSf n25_lχ D = ∏ p ∈ D.primeFactors, n25_lSf n25_lχ (p ^ D.factorization p)) ∧
    (∀ n : ℕ, 1 ≤ n →
      n25_lSf n25_lχ (60 * n - 1) =
        2 * ((n25_dA0 (60 * n - 1) : ℂ) - n25_dB0 (60 * n - 1)) ∧
      n25_lSf n25_lχ (60 * n - 1) = -2 * (n25_dcF3 n : ℂ)) ∧
    ∀ n : ℕ,
      n25_lSf n25_lχ (60 * n + 11) =
        2 * Complex.I * ((n25_dA1 (60 * n + 11) : ℂ) - n25_dB1 (60 * n + 11)) ∧
      n25_lSf n25_lχ (60 * n + 11) = 2 * Complex.I * (n25_dcF1 n : ℂ)) ∧
    n25_kHypT :=
  ⟨n25_lemmaP313_a, n25_lemmaP313_b, n25_lemmaP313_c, n25_l_hypT⟩

end MockTheta.N25
