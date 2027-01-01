module

public import MockTheta.N25P313
public import QSeries.Arithmetic.SqrtFifteen
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# v235 Lemma P313 (b): the quartic character `χ` on the ideals of `ℤ[√15]` prime to `30`

`docs/addendum-v235.md` §4. The character `χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x)` of
`MockTheta/N25P313.lean` (values in `ℤ[i]`) is transported to
`QSeries.Arithmetic.SqrtFifteen.ZSqrt15` (`n25_lχ0`, values in `ℂ`) and extended to all ideals:

* `n25_lη = (1 + i)/√2`, a square root of `i` (`n25_lη_sq`); `1/η` is the `ζ` with `ζ² = −i`
  of the text;
* `n25_lχ I = χ₀(β)` if `I = (β)`, and `n25_lχ I = χ₀(β)·η` if `I` is not principal and
  `I𝔭₇ = (β)` (`𝔭₇ = (7, 1 + √15)`, `primeSeven`); the choice of `β` does not matter because
  `χ₀` is trivial on units (`n25_lχ0_eq_of_span_eq`);
* `n25_lχ_span`, `n25_lχ_np`: these two formulas for every choice of `β`, when the norm of `I`
  is prime to `30`;
* `n25_lχ_mul`: `χ(IJ) = χ(I)χ(J)` for ideals of norm prime to `30`; in the case of two
  non-principal ideals `I𝔭₇ = (β)`, `J𝔭₇ = (γ)`, `IJ = (δ)`, `𝔭₇² = (8 + √15)` gives
  `χ₀(β)χ₀(γ) = χ₀(δ)χ₀(8 + √15) = −iχ₀(δ)`, and `η² = i`;
* `n25_lχ_conj`: `χ(Ī) = χ(I)` for principal `I`, `χ(Ī) = −χ(I)` for non-principal `I`
  (`Ī𝔭₇ = (γ)` with `(7γ) = (β̄(8 + √15))`, so `iχ₀(γ) = −iχ₀(β)`);
* `n25_lχ_pow_eight`: the values on ideals of norm prime to `30` are eighth roots of unity, and
  `n25_lIsU`: on principal ideals they are fourth roots of unity in `ℤ[i]`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Ideal

/-! ## The square root `η` of `i` -/

/-- `η = (1 + i)/√2`, `η² = i` (so `ζ = 1/η` satisfies `ζ² = −i`). -/
def n25_lη : ℂ := (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)

lemma n25_lη_sq : n25_lη ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at h2
    norm_num at h2
  rw [n25_lη, div_pow, h2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## `χ₀` on `ZSqrt15` -/

/-- `χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x)` on `ZSqrt15`, as a complex number. -/
def n25_lχ0 (z : ZSqrt15) : ℂ := GaussianInt.toComplex (n25_gχ0 (toZsqrtd z))

/-- The values of `χ₀` on elements of norm prime to `30`: the image of a fourth root of unity
of `ℤ[i]`. -/
def n25_lIsU (z : ℂ) : Prop := ∃ g : GaussianInt, g ^ 4 = 1 ∧ z = GaussianInt.toComplex g

lemma n25_lIsU_one : n25_lIsU 1 := ⟨1, one_pow 4, (map_one _).symm⟩

lemma n25_lIsU_mul {z w : ℂ} (hz : n25_lIsU z) (hw : n25_lIsU w) : n25_lIsU (z * w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨h, hh, rfl⟩ := hw
  exact ⟨g * h, by rw [mul_pow, hg, hh, one_mul], (map_mul _ _ _).symm⟩

lemma n25_lIsU_pow {z : ℂ} (hz : n25_lIsU z) (k : ℕ) : n25_lIsU (z ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact n25_lIsU_one
  | succ k ih => rw [pow_succ]; exact n25_lIsU_mul ih hz

lemma n25_lIsU_neg {z : ℂ} (hz : n25_lIsU z) : n25_lIsU (-z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  exact ⟨-g, by rw [neg_pow, hg]; norm_num, (map_neg _ _).symm⟩

lemma n25_lIsU_pow_four {z : ℂ} (hz : n25_lIsU z) : z ^ 4 = 1 := by
  obtain ⟨g, hg, rfl⟩ := hz
  rw [← map_pow, hg, map_one]

lemma n25_lIsU_ne_zero {z : ℂ} (hz : n25_lIsU z) : z ≠ 0 := fun h ↦ by
  have := n25_lIsU_pow_four hz
  rw [h] at this
  norm_num at this

/-- An element whose principal ideal has norm prime to `30` has norm prime to `30` in `ℤ√15`. -/
lemma n25_l_isCoprime {z : ZSqrt15} (h : Nat.Coprime (absNorm (span {z})) 30) :
    IsCoprime (toZsqrtd z).norm 30 := by
  rw [absNorm_span] at h
  rw [norm_toZsqrtd, Int.isCoprime_iff_gcd_eq_one]
  exact h

lemma n25_lχ0_isU {z : ZSqrt15} (h : Nat.Coprime (absNorm (span {z})) 30) :
    n25_lIsU (n25_lχ0 z) :=
  ⟨_, n25_gχ0_pow_four (n25_l_isCoprime h), rfl⟩

lemma n25_lχ0_mul {z w : ZSqrt15} (hz : Nat.Coprime (absNorm (span {z})) 30)
    (hw : Nat.Coprime (absNorm (span {w})) 30) : n25_lχ0 (z * w) = n25_lχ0 z * n25_lχ0 w := by
  rw [n25_lχ0, map_mul, n25_gχ0_mul (n25_l_isCoprime hz) (n25_l_isCoprime hw), map_mul]
  rfl

lemma n25_lχ0_unit (u : ZSqrt15ˣ) : n25_lχ0 u = 1 := by
  have h := n25_gχ0_unit (Units.map toZsqrtd.toRingHom.toMonoidHom u)
  rw [Units.coe_map] at h
  rw [n25_lχ0]
  change GaussianInt.toComplex (n25_gχ0 (toZsqrtd.toRingHom.toMonoidHom u)) = 1
  rw [h, map_one]

lemma n25_lχ0_star (z : ZSqrt15) : n25_lχ0 (star z) = n25_lχ0 z := by
  rw [n25_lχ0, n25_lχ0, toZsqrtd_star, n25_gχ0_star]

lemma n25_lχ0_one : n25_lχ0 1 = 1 := by
  have : n25_gχ0 1 = 1 := by decide
  rw [n25_lχ0, map_one, this, map_one]

lemma n25_lχ0_eight : n25_lχ0 ⟨8, 1⟩ = -Complex.I := by
  have h : n25_gχ0 ⟨8, 1⟩ = ⟨0, -1⟩ := by decide
  rw [n25_lχ0, toZsqrtd_mk, h, GaussianInt.toComplex_def']
  simp

lemma n25_lχ0_seven : n25_lχ0 7 = Complex.I := by
  have e : (7 : ZSqrt15) = ⟨7, 0⟩ := by ext <;> rfl
  have h : n25_gχ0 ⟨7, 0⟩ = ⟨0, 1⟩ := by decide
  rw [e, n25_lχ0, toZsqrtd_mk, h, GaussianInt.toComplex_def']
  simp

lemma n25_l_coprime_unit (u : ZSqrt15ˣ) : Nat.Coprime (absNorm (span {(u : ZSqrt15)})) 30 := by
  rw [span_singleton_eq_top.2 u.isUnit, absNorm_top]
  exact Nat.coprime_one_left 30

/-- `χ₀` takes the same value on two generators of an ideal of norm prime to `30`. -/
lemma n25_lχ0_eq_of_span_eq {z w : ZSqrt15} (hz : Nat.Coprime (absNorm (span {z})) 30)
    (h : span {z} = span {w}) : n25_lχ0 z = n25_lχ0 w := by
  obtain ⟨u, hu⟩ := span_singleton_eq_span_singleton.1 h
  rw [← hu, n25_lχ0_mul hz (n25_l_coprime_unit u), n25_lχ0_unit, mul_one]

lemma n25_l_ne_zero_of_coprime {z : ZSqrt15} (h : Nat.Coprime (absNorm (span {z})) 30) :
    z ≠ 0 := by
  rintro rfl
  rw [Set.singleton_zero, span_zero, absNorm_bot] at h
  norm_num at h

lemma n25_l_ne_bot_of_coprime {I : Ideal ZSqrt15} (h : Nat.Coprime (absNorm I) 30) :
    I ≠ ⊥ := by
  rintro rfl
  rw [absNorm_bot] at h
  norm_num at h

lemma n25_l_coprime_mul {I J : Ideal ZSqrt15} (hI : Nat.Coprime (absNorm I) 30)
    (hJ : Nat.Coprime (absNorm J) 30) : Nat.Coprime (absNorm (I * J)) 30 := by
  rw [map_mul]
  exact Nat.Coprime.mul_left hI hJ

lemma n25_l_coprime_seven : Nat.Coprime (absNorm primeSeven) 30 := by
  rw [absNorm_primeSeven]; norm_num

lemma n25_l_coprime_eight : Nat.Coprime (absNorm (span {(⟨8, 1⟩ : ZSqrt15)})) 30 := by
  rw [absNorm_span, norm_mk]; norm_num

lemma n25_l_coprime_natSeven : Nat.Coprime (absNorm (span {(7 : ZSqrt15)})) 30 := by
  have := absNorm_span_natCast 7
  push_cast at this
  rw [this]; norm_num

/-! ## The character `χ` on ideals -/

open Classical in
/-- `χ(I) = χ₀(β)` if `I = (β)`, and `χ(I) = χ₀(β)·η` if `I` is not principal and
`I𝔭₇ = (β)` (one of the two always holds, `exists_eq_span_or`). Meaningful for ideals of norm
prime to `30`. -/
def n25_lχ (I : Ideal ZSqrt15) : ℂ :=
  if h : ∃ β : ZSqrt15, I = span {β} then n25_lχ0 h.choose
  else if h' : ∃ β : ZSqrt15, I * primeSeven = span {β} then n25_lχ0 h'.choose * n25_lη
  else 0

/-- `χ((β)) = χ₀(β)` for `β` of norm prime to `30`. -/
theorem n25_lχ_span {β : ZSqrt15} (hβ : Nat.Coprime (absNorm (span {β})) 30) :
    n25_lχ (span {β}) = n25_lχ0 β := by
  have h : ∃ γ : ZSqrt15, span {β} = span {γ} := ⟨β, rfl⟩
  rw [n25_lχ, dite_eq_left h]
  exact (n25_lχ0_eq_of_span_eq hβ h.choose_spec).symm

/-- `χ(I) = χ₀(β)·η` for a non-principal `I` of norm prime to `30` with `I𝔭₇ = (β)`. -/
theorem n25_lχ_np {I : Ideal ZSqrt15} {β : ZSqrt15} (hI : ¬ ∃ γ : ZSqrt15, I = span {γ})
    (hβ : I * primeSeven = span {β}) (hc : Nat.Coprime (absNorm I) 30) :
    n25_lχ I = n25_lχ0 β * n25_lη := by
  have h : ∃ γ : ZSqrt15, I * primeSeven = span {γ} := ⟨β, hβ⟩
  rw [n25_lχ, dite_eq_right hI, dite_eq_left h]
  have hc' : Nat.Coprime (absNorm (span {h.choose})) 30 := by
    rw [← h.choose_spec]; exact n25_l_coprime_mul hc n25_l_coprime_seven
  rw [n25_lχ0_eq_of_span_eq hc' (h.choose_spec.symm.trans hβ)]

lemma n25_lχ_top : n25_lχ ⊤ = 1 := by
  rw [← span_singleton_one, n25_lχ_span (by rw [span_singleton_one, absNorm_top]; norm_num),
    n25_lχ0_one]

/-- Principal times non-principal. -/
lemma n25_lχ_mul_np {β : ZSqrt15} {J : Ideal ZSqrt15}
    (hI : Nat.Coprime (absNorm (span {β})) 30) (hJ : Nat.Coprime (absNorm J) 30)
    (hpJ : ¬ ∃ γ : ZSqrt15, J = span {γ}) :
    n25_lχ (span {β} * J) = n25_lχ (span {β}) * n25_lχ J := by
  obtain ⟨γ, hγ⟩ := (exists_eq_span_or J).resolve_left hpJ
  have hn : ¬ ∃ δ : ZSqrt15, span {β} * J = span {δ} :=
    not_exists_span_mul_eq_span (n25_l_ne_zero_of_coprime hI) hpJ
  have e : span {β} * J * primeSeven = span {β * γ} := by
    rw [mul_assoc, hγ, span_singleton_mul_span_singleton]
  have hγc : Nat.Coprime (absNorm (span {γ})) 30 := by
    rw [← hγ]; exact n25_l_coprime_mul hJ n25_l_coprime_seven
  rw [n25_lχ_np hn e (n25_l_coprime_mul hI hJ), n25_lχ_span hI, n25_lχ_np hpJ hγ hJ,
    n25_lχ0_mul hI hγc]
  ring

/-- **`χ` is multiplicative** on the ideals of norm prime to `30`. -/
theorem n25_lχ_mul {I J : Ideal ZSqrt15} (hI : Nat.Coprime (absNorm I) 30)
    (hJ : Nat.Coprime (absNorm J) 30) : n25_lχ (I * J) = n25_lχ I * n25_lχ J := by
  have hIJ := n25_l_coprime_mul hI hJ
  by_cases hpI : ∃ β : ZSqrt15, I = span {β}
  · obtain ⟨β, rfl⟩ := hpI
    by_cases hpJ : ∃ γ : ZSqrt15, J = span {γ}
    · obtain ⟨γ, rfl⟩ := hpJ
      rw [span_singleton_mul_span_singleton] at hIJ ⊢
      rw [n25_lχ_span hIJ, n25_lχ_span hI, n25_lχ_span hJ, n25_lχ0_mul hI hJ]
    · exact n25_lχ_mul_np hI hJ hpJ
  · by_cases hpJ : ∃ γ : ZSqrt15, J = span {γ}
    · obtain ⟨γ, rfl⟩ := hpJ
      rw [mul_comm, n25_lχ_mul_np hJ hI hpI, mul_comm]
    · obtain ⟨β, hβ⟩ := (exists_eq_span_or I).resolve_left hpI
      obtain ⟨γ, hγ⟩ := (exists_eq_span_or J).resolve_left hpJ
      obtain ⟨δ, hδ⟩ := exists_mul_eq_span hpI hpJ
      have hβc : Nat.Coprime (absNorm (span {β})) 30 := by
        rw [← hβ]; exact n25_l_coprime_mul hI n25_l_coprime_seven
      have hγc : Nat.Coprime (absNorm (span {γ})) 30 := by
        rw [← hγ]; exact n25_l_coprime_mul hJ n25_l_coprime_seven
      have hδc : Nat.Coprime (absNorm (span {δ})) 30 := by rw [← hδ]; exact hIJ
      have e : span {β * γ} = span {δ * ⟨8, 1⟩} := by
        rw [← span_singleton_mul_span_singleton, ← hβ, ← hγ, ← span_singleton_mul_span_singleton,
          ← hδ, ← primeSeven_mul_self]
        ring
      have hβγ : Nat.Coprime (absNorm (span {β * γ})) 30 := by
        rw [← span_singleton_mul_span_singleton]; exact n25_l_coprime_mul hβc hγc
      have h1 := n25_lχ0_eq_of_span_eq hβγ e
      rw [n25_lχ0_mul hβc hγc, n25_lχ0_mul hδc n25_l_coprime_eight, n25_lχ0_eight] at h1
      rw [hδ, n25_lχ_span hδc, n25_lχ_np hpI hβ hI, n25_lχ_np hpJ hγ hJ]
      calc n25_lχ0 δ = n25_lχ0 δ * (-Complex.I) * Complex.I := by
            rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
        _ = n25_lχ0 β * n25_lχ0 γ * n25_lη ^ 2 := by rw [← h1, n25_lη_sq]
        _ = n25_lχ0 β * n25_lη * (n25_lχ0 γ * n25_lη) := by ring

/-- **Conjugation**: `χ(Ī) = χ(I)` if `I` is principal and `χ(Ī) = −χ(I)` if not (norm prime
to `30`). -/
theorem n25_lχ_conj {I : Ideal ZSqrt15} (hI : Nat.Coprime (absNorm I) 30) :
    ((∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = n25_lχ I) ∧
      ((¬ ∃ β : ZSqrt15, I = span {β}) → n25_lχ (I.map conj) = -n25_lχ I) := by
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun hpI ↦ ?_⟩
  · subst hβ
    have hs : Nat.Coprime (absNorm (span {star β})) 30 := by
      rw [← map_conj_span, absNorm_map_conj]; exact hI
    rw [map_conj_span, n25_lχ_span hs, n25_lχ_span hI, n25_lχ0_star]
  · obtain ⟨β, hβ, -, h7⟩ := exists_mul_eq_primeSeven_mul hpI
    have hpI' : ¬ ∃ γ : ZSqrt15, I.map conj = span {γ} := by
      rintro ⟨γ, hγ⟩
      refine hpI ⟨star γ, ?_⟩
      rw [← map_conj_map_conj I, hγ, map_conj_span]
    have hIc : Nat.Coprime (absNorm (I.map conj)) 30 := by rw [absNorm_map_conj]; exact hI
    obtain ⟨γ, hγ⟩ := (exists_eq_span_or (I.map conj)).resolve_left hpI'
    have h7' : span {(7 : ZSqrt15)} * I.map conj = primeSeven * span {star β} := by
      have := congrArg (Ideal.map conj) h7
      rw [Ideal.map_mul, Ideal.map_mul, map_conj_span, map_conj_map_conj, map_conj_span] at this
      have hs : star (7 : ZSqrt15) = 7 := by ext <;> simp
      rwa [hs] at this
    have e : span {7 * γ} = span {star β * ⟨8, 1⟩} := by
      rw [← span_singleton_mul_span_singleton, ← hγ, ← mul_assoc, h7',
        ← span_singleton_mul_span_singleton, ← primeSeven_mul_self]
      ring
    have hβc : Nat.Coprime (absNorm (span {β})) 30 := by
      rw [← hβ]; exact n25_l_coprime_mul hI n25_l_coprime_seven
    have hγc : Nat.Coprime (absNorm (span {γ})) 30 := by
      rw [← hγ]; exact n25_l_coprime_mul hIc n25_l_coprime_seven
    have hsβ : Nat.Coprime (absNorm (span {star β})) 30 := by
      rw [← map_conj_span, absNorm_map_conj]; exact hβc
    have h7γ : Nat.Coprime (absNorm (span {7 * γ})) 30 := by
      rw [← span_singleton_mul_span_singleton]
      exact n25_l_coprime_mul n25_l_coprime_natSeven hγc
    have h1 := n25_lχ0_eq_of_span_eq h7γ e
    rw [n25_lχ0_mul n25_l_coprime_natSeven hγc, n25_lχ0_mul hsβ n25_l_coprime_eight,
      n25_lχ0_seven, n25_lχ0_eight, n25_lχ0_star] at h1
    have h2 : n25_lχ0 γ = -n25_lχ0 β := by
      linear_combination (-Complex.I) * h1 + (n25_lχ0 γ + n25_lχ0 β) * Complex.I_sq
    rw [n25_lχ_np hpI' hγ hIc, n25_lχ_np hpI hβ hI, h2]
    ring

/-- On a principal ideal of norm prime to `30` the value is a fourth root of unity of `ℤ[i]`. -/
lemma n25_lχ_isU_span {β : ZSqrt15} (hβ : Nat.Coprime (absNorm (span {β})) 30) :
    n25_lIsU (n25_lχ (span {β})) := by
  rw [n25_lχ_span hβ]; exact n25_lχ0_isU hβ

/-- The values of `χ` on ideals of norm prime to `30` are eighth roots of unity. -/
theorem n25_lχ_pow_eight {I : Ideal ZSqrt15} (hI : Nat.Coprime (absNorm I) 30) :
    n25_lχ I ^ 8 = 1 := by
  by_cases hp : ∃ β : ZSqrt15, I = span {β}
  · obtain ⟨β, rfl⟩ := hp
    rw [show 8 = 4 * 2 by rfl, pow_mul, n25_lIsU_pow_four (n25_lχ_isU_span hI), one_pow]
  · obtain ⟨β, hβ⟩ := (exists_eq_span_or I).resolve_left hp
    have hβc : Nat.Coprime (absNorm (span {β})) 30 := by
      rw [← hβ]; exact n25_l_coprime_mul hI n25_l_coprime_seven
    rw [n25_lχ_np hp hβ hI, mul_pow, show 8 = 4 * 2 by rfl, pow_mul,
      n25_lIsU_pow_four (n25_lχ0_isU hβc), one_pow, one_mul,
      show n25_lη ^ (4 * 2) = (n25_lη ^ 2) ^ 4 by ring, n25_lη_sq, Complex.I_pow_four]

end MockTheta.N25
