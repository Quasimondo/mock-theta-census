module

public import QSeries.Modular.ThetaMixed
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-!
# The theta multiplier through quadratic Gauss sums

`gaussQ a c = g(a, c) = Σ_{r=0}^{c−1} e^{πi a r²/c}`. We prove

* `jacobiTheta_moebius`: for `ad − bc = 1`, `c > 0`, `b, c` even,
  `θ((aτ + b)/(cτ + d)) = (−i(cτ + d)/c)^{1/2} g(a, c) θ(τ)`, `θ(τ) = Σ_n e^{πin²τ}`
  (Poisson summation, `jacobiTheta₂_functional_equation`, in each residue class mod `c`);
* `thetaLaw_Gamma8`, `thetaChar_scaled_gauss`: the multiplier of the theta law
  (`ThetaLaw`) of `ϑ` for `γ ∈ Γ(8)` with `c > 0` is `(−i(cτ + d)/c)^{1/2} g(a, c)`; so for
  `γ ∈ Γ(8ML²)`, `c > 0`, `Θ_{(r/L, s/L)}(M·γτ) = (−iM(cτ + d)/c)^{1/2} g(a, c/M) Θ(Mτ)`;
* the arithmetic of `g`: `gaussQ_add` (`g(x, A)` depends on `x mod 2A`), `gaussQ_mul` (Chinese
  remainder theorem, `g(x, Ap) = g(xp, A) g(xA, p)` for coprime `A, p`, `A` even),
  `gaussQ_mul_prime` (`g(2ut, p) = (u/p) g(2t, p)` for an odd prime `p`, through the
  quadratic character, `quadraticChar_card_sqrts`).

The sign of `g(1, c)` (Gauss) is not evaluated, so the multiplier is not written with Jacobi
symbols; `ThetaCongruence.lean` uses only the twisting rule `gaussQ_mul_prime`.
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups
open UpperHalfPlane hiding I

noncomputable section

namespace QSeries.Modular

/-- `g(a, c) = Σ_{r=0}^{c−1} e^{πi a r²/c}`. -/
def gaussQ (a : ℤ) (c : ℕ) : ℂ := ∑ r ∈ Finset.range c, cexp (π * I * a * (r : ℂ) ^ 2 / c)

/-- `e^{πi a n²/c}` depends only on `n mod c` for even `c`. -/
lemma cexp_quad_add_mul {a c : ℤ} (hc : Even c) (hc0 : (c : ℂ) ≠ 0) (n m : ℤ) :
    cexp (π * I * a * ((n + c * m : ℤ) : ℂ) ^ 2 / c) = cexp (π * I * a * (n : ℂ) ^ 2 / c) := by
  obtain ⟨e, rfl⟩ := hc
  conv_rhs => rw [← cexp_add_int_mul _ (a * n * m + a * e * m ^ 2)]
  congr 1
  push_cast at hc0 ⊢
  have he : (e : ℂ) ≠ 0 := fun h ↦ hc0 (by rw [h, add_zero])
  field_simp
  ring

/-- Sums of a `C`-periodic function over a full period do not depend on the shift. -/
lemma sum_fin_shift {C : ℕ} (h : ℤ → ℂ) (hp : ∀ n, h (n + C) = h n) (s : ℤ) :
    ∑ r : Fin C, h (r + s) = ∑ r : Fin C, h r := by
  have step : ∀ s : ℤ, ∑ r : Fin C, h (r + (s + 1)) = ∑ r : Fin C, h (r + s) := by
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ h (r + (s + 1))),
      Fin.sum_univ_eq_sum_range (fun r ↦ h (r + s))]
    cases C with
    | zero => simp
    | succ C =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have := hp s
      push_cast at this ⊢
      rw [show (C : ℤ) + (s + 1) = s + (C + 1) by ring, this, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ring
  induction s using Int.induction_on with
  | zero => simp
  | succ s ih => rw [step, ih]
  | pred s ih =>
    rw [← ih, ← step]
    congr 2; ext r; congr 1; ring

/-- `Σ_{r : Fin C} e^{πi a r²/C} = g(a, C)`. -/
lemma gaussQ_eq_sum_fin (a : ℤ) (C : ℕ) :
    gaussQ a C = ∑ r : Fin C, cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / C) := by
  rw [gaussQ,
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / C))]
  simp


/-- **The theta transformation through a Gauss sum**: for `ad − bc = 1`, `c > 0` and `b, c`
even, `θ((aτ + b)/(cτ + d)) = (−i(cτ + d)/c)^{1/2} g(a, c) θ(τ)`, `θ(τ) = Σ_n e^{πin²τ}`
(Poisson summation in each residue class mod `c`). -/
theorem jacobiTheta_moebius {a b d : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hCe : Even (C : ℤ)) (hbe : Even b) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta ((a * τ + b) / (C * τ + d)) =
      (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ) * gaussQ a C * jacobiTheta τ := by
  have : NeZero C := ⟨hC.ne'⟩
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  set w : ℂ := C * τ + d with hw
  have hwim : w.im = C * τ.im := by simp [hw]
  have hwpos : 0 < w.im := by rw [hwim]; exact mul_pos (by exact_mod_cast hC) hτ
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hwpos; exact lt_irrefl _ hwpos
  have hdetC : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
  set σ : ℂ := (a * τ + b) / w with hσ
  have hσ' : σ = a / C - 1 / (C * w) := by
    rw [hσ]; field_simp; rw [hw]; linear_combination (-1 : ℂ) * hdetC
  have hσim : 0 < σ.im := by
    have h1 : ((a : ℂ) / C).im = 0 := by
      rw [show (a : ℂ) / C = ((a / C : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    have h2 : ((C : ℂ) * w).im = C * w.im := by simp
    have h3 : 0 < normSq ((C : ℂ) * w) := normSq_pos.2 (mul_ne_zero hC0 hw0)
    have : 0 < (C : ℝ) * w.im := mul_pos (by exact_mod_cast hC) hwpos
    rw [hσ', sub_im, one_div, inv_im, h1, h2]
    rw [neg_div, zero_sub, neg_neg]
    exact div_pos this h3
  -- the series of `θ(σ)`, split into the residue classes mod `C`
  set f : ℤ → ℂ := fun n ↦ cexp (π * I * (n : ℂ) ^ 2 * σ) with hf
  have hfs : Summable f := by
    refine ((summable_jacobiTheta₂_term_iff 0 σ).2 hσim).congr fun n ↦ ?_
    simp [jacobiTheta₂_term, f]
  let e : ℤ ≃ Fin C × ℤ := (Int.divModEquiv C).trans (Equiv.prodComm _ _)
  have he : ∀ p : Fin C × ℤ, e.symm p = p.2 * C + ((p.1 : ℕ) : ℤ) := fun p ↦ rfl
  have hfe : Summable (f ∘ e.symm) := (e.symm.summable_iff).2 hfs
  have hsplit : jacobiTheta σ = ∑ r : Fin C, ∑' m : ℤ, f (m * C + ((r : ℕ) : ℤ)) := by
    have h1 : HasSum (f ∘ e.symm) (jacobiTheta σ) := (e.symm.hasSum_iff).2 hfs.hasSum
    have h2 := h1.prod_fiberwise fun r ↦ (hfe.prod_factor r).hasSum
    rw [h2.unique (hasSum_fintype _)]
    rfl
  -- each residue class by Poisson summation
  set s : ℂ := (-I * (w / C)) ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, cpow_eq_zero_iff]
    exact fun h ↦ (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (div_ne_zero hw0 hC0)) h.1
  have hterm : ∀ n m : ℤ, f (m * C + n) = cexp (π * I * a * (n : ℂ) ^ 2 / C) *
      (cexp (-(π * I * (n : ℂ) ^ 2 / (C * w))) * jacobiTheta₂_term m (-n / w) (-C / w)) := by
    intro n m
    have hq := cexp_quad_add_mul (a := a) (c := C) hCe (by exact_mod_cast hC0) n m
    push_cast at hq
    rw [← hq, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    simp only [f]
    congr 1
    rw [hσ']
    push_cast
    field_simp
    ring
  have hres : ∀ n : ℤ, ∑' m : ℤ, f (m * C + n) =
      cexp (π * I * a * (n : ℂ) ^ 2 / C) * s * jacobiTheta₂ (-(n : ℂ) / C) (w / C) := by
    intro n
    rw [tsum_congr (hterm n), tsum_mul_left, tsum_mul_left]
    change _ * (_ * jacobiTheta₂ _ _) = _
    have hFE := jacobiTheta₂_functional_equation (-(n : ℂ) / C) (w / C)
    rw [show -(n : ℂ) / C / (w / C) = -n / w by field_simp,
      show -1 / (w / C) = -C / w by field_simp] at hFE
    have hE : cexp (-(π * I * (n : ℂ) ^ 2 / (C * w))) =
        cexp (-π * I * (-(n : ℂ) / C) ^ 2 / (w / C)) := by
      congr 1; field_simp
    rw [hE, hFE, ← hs]
    field_simp
  -- the theta series in `w/C`
  have hwC : w / C = τ + d / C := by rw [hw]; field_simp
  have hwCim : 0 < (w / C).im := by
    rw [hwC, add_im, show (d : ℂ) / C = ((d / C : ℝ) : ℂ) by push_cast; rfl, ofReal_im, add_zero]
    exact hτ
  have hθ₂ : ∀ n : ℤ, HasSum (fun k : ℤ ↦ cexp (π * I * (k : ℂ) ^ 2 * τ) *
      cexp (π * I * (d * k ^ 2 - 2 * k * n) / C)) (jacobiTheta₂ (-(n : ℂ) / C) (w / C)) := by
    intro n
    have := ((summable_jacobiTheta₂_term_iff (-(n : ℂ) / C) (w / C)).2 hwCim).hasSum
    change HasSum _ (jacobiTheta₂ _ _) at this
    convert this using 1
    ext k
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    rw [hw]
    field_simp
    ring
  have hall : HasSum (fun k : ℤ ↦ ∑ r : Fin C, cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / C) * s *
      (cexp (π * I * (k : ℂ) ^ 2 * τ) *
        cexp (π * I * (d * k ^ 2 - 2 * k * (((r : ℕ) : ℤ) : ℂ)) / C))) (jacobiTheta σ) := by
    rw [hsplit]
    refine hasSum_sum fun r _ ↦ ?_
    rw [hres]
    exact (hθ₂ _).mul_left _
  have hgauss : ∀ k : ℤ, ∑ r : Fin C, cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / C) * s *
      (cexp (π * I * (k : ℂ) ^ 2 * τ) *
        cexp (π * I * (d * k ^ 2 - 2 * k * (((r : ℕ) : ℤ) : ℂ)) / C)) =
      s * gaussQ a C * cexp (π * I * (k : ℂ) ^ 2 * τ) := by
    intro k
    set h : ℤ → ℂ := fun n ↦ cexp (π * I * a * (n : ℂ) ^ 2 / C) with hh
    have hp : ∀ n, h (n + C) = h n := fun n ↦ by
      have := cexp_quad_add_mul (a := a) (c := C) hCe (by exact_mod_cast hC0) n 1
      push_cast at this
      simpa [h] using this
    have hsh := sum_fin_shift h hp (-(d * k))
    obtain ⟨b', hb'⟩ := hbe
    have hbC : (a : ℂ) * d - (b' + b') * C = 1 := by rw [← hdetC, hb']; push_cast; ring
    have hterm2 : ∀ r : Fin C, cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / C) * s *
        (cexp (π * I * (k : ℂ) ^ 2 * τ) *
          cexp (π * I * (d * k ^ 2 - 2 * k * (((r : ℕ) : ℤ) : ℂ)) / C)) =
        s * cexp (π * I * (k : ℂ) ^ 2 * τ) * h (((r : ℕ) : ℤ) + -(d * k)) := by
      intro r
      set x : ℂ := (((r : ℕ) : ℤ) : ℂ)
      have e1 : h (((r : ℕ) : ℤ) + -(d * k)) = cexp (π * I * a * x ^ 2 / C) *
          cexp (π * I * (d * k ^ 2 - 2 * k * x) / C) := by
        rw [← Complex.exp_add, ← cexp_add_int_mul _ (b' * (d * k ^ 2 - 2 * k * ((r : ℕ) : ℤ)))]
        simp only [h]
        congr 1
        push_cast
        field_simp
        linear_combination (d * k ^ 2 - 2 * k * x) * hbC
      rw [e1]
      ring
    rw [Finset.sum_congr rfl fun r _ ↦ hterm2 r, ← Finset.mul_sum, hsh, gaussQ_eq_sum_fin]
    ring
  have hT : HasSum (fun k : ℤ ↦ cexp (π * I * (k : ℂ) ^ 2 * τ)) (jacobiTheta τ) := by
    refine (((summable_jacobiTheta₂_term_iff 0 τ).2 hτ).congr fun n ↦ ?_).hasSum
    simp [jacobiTheta₂_term]
  simp_rw [hgauss] at hall
  exact hall.unique (hT.mul_left _)

/-- `Σ_x ψ(t x²) = Σ_y χ(y) ψ(t y)` for a primitive additive character `ψ` and the quadratic
character `χ` of a finite field of odd characteristic, `t ≠ 0`. -/
lemma sum_addChar_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) :
    ∑ x : F, ψ (t * x ^ 2) = ∑ y : F, (quadraticChar F y : ℂ) * ψ (t * y) := by
  have h1 : ∑ x : F, ψ (t * x ^ 2) =
      ∑ y : F, ((quadraticChar F y + 1 : ℤ) : ℂ) * ψ (t * y) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x ↦ x ^ 2) (fun x ↦ ψ (t * x ^ 2))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ ψ (t * y))
      (fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul,
      ← quadraticChar_card_sqrts hF y, Set.toFinset_ofPred]
    push_cast
    rfl
  have h0 : ∑ y : F, ψ (t * y) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (hψ ht)
    simpa [AddChar.mulShift_apply] using this
  rw [h1]
  push_cast
  simp only [add_mul, one_mul, Finset.sum_add_distrib, h0, add_zero]

/-- `Σ_x ψ(u t x²) = χ(u) Σ_x ψ(t x²)` for `u, t ≠ 0`. -/
lemma sum_addChar_sq_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {u t : F} (hu : u ≠ 0) (ht : t ≠ 0) :
    ∑ x : F, ψ (u * t * x ^ 2) = quadraticChar F u * ∑ x : F, ψ (t * x ^ 2) := by
  rw [sum_addChar_sq hF hψ (mul_ne_zero hu ht), sum_addChar_sq hF hψ ht, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun y ↦ ?_
  change _ = (quadraticChar F u : ℂ) * ((quadraticChar F (u * y) : ℂ) * ψ (t * (u * y)))
  rw [map_mul (quadraticChar F) u y, show t * (u * y) = u * t * y by ring]
  have hsq : ((quadraticChar F u : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one hu
  push_cast at hsq ⊢
  linear_combination (-(quadraticChar F y : ℂ) * ψ (u * t * y)) * hsq

/-- `g(2t, p) = Σ_{x ∈ ℤ/p} e^{2πi t x²/p}`. -/
lemma gaussQ_two_mul (p : ℕ) [NeZero p] (t : ℤ) :
    gaussQ (2 * t) p = ∑ x : ZMod p, ZMod.stdAddChar ((t : ZMod p) * x ^ 2) := by
  rw [gaussQ]
  symm
  refine Finset.sum_nbij' (fun x ↦ x.val) (fun r ↦ (r : ZMod p)) (fun x _ ↦ by
    simpa using ZMod.val_lt x) (by simp) (fun x _ ↦ by simp)
    (fun r hr ↦ ZMod.val_cast_of_lt (Finset.mem_range.1 hr)) fun x _ ↦ ?_
  rw [show (t : ZMod p) * x ^ 2 = ((t * (x.val : ℤ) ^ 2 : ℤ) : ZMod p) by
    push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- **Twisting a quadratic Gauss sum mod an odd prime**: `g(2ut, p) = (u/p) g(2t, p)`. -/
lemma gaussQ_mul_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u t : ℤ} (hu : (u : ZMod p) ≠ 0)
    (ht : (t : ZMod p) ≠ 0) :
    gaussQ (2 * (u * t)) p = quadraticChar (ZMod p) u * gaussQ (2 * t) p := by
  rw [gaussQ_two_mul, gaussQ_two_mul]
  push_cast
  exact sum_addChar_sq_mul (by rwa [ZMod.ringChar_zmod_n]) (ZMod.isPrimitive_stdAddChar p) hu ht

/-- `g(x, A)` depends only on `x mod 2A`. -/
lemma gaussQ_add (x k : ℤ) (A : ℕ) : gaussQ (x + 2 * A * k) A = gaussQ x A := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp [gaussQ]
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← cexp_add_int_mul (π * I * x * (r : ℂ) ^ 2 / A) (k * r ^ 2)]
  congr 1
  push_cast
  field_simp

/-- `e^{πi a n²/c}` depends only on `n mod c` for even `c` (natural numbers). -/
lemma cexp_quad_nat {a : ℤ} {c : ℕ} (hc : Even c) (hc0 : 0 < c) (n m : ℕ) :
    cexp (π * I * a * ((n + c * m : ℕ) : ℂ) ^ 2 / c) = cexp (π * I * a * (n : ℂ) ^ 2 / c) := by
  have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  obtain ⟨e, rfl⟩ := hc
  conv_rhs => rw [← cexp_add_int_mul _ (a * n * m + a * e * m ^ 2)]
  congr 1
  push_cast at hc0' ⊢
  have he : (e : ℂ) ≠ 0 := fun h ↦ hc0' (by rw [h, add_zero])
  field_simp
  ring

/-- **Chinese remainder theorem for `g`**: `g(x, Ap) = g(xp, A) g(xA, p)` for coprime `A, p`,
`A` even. -/
lemma gaussQ_mul {A p : ℕ} (hA : Even A) (hA0 : 0 < A) (hp0 : 0 < p) (hcop : Nat.Coprime A p)
    (x : ℤ) : gaussQ x (A * p) = gaussQ (x * p) A * gaussQ (x * A) p := by
  have hA0' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set T : ℕ → ℂ := fun n ↦ cexp (π * I * x * (n : ℂ) ^ 2 / ((A * p : ℕ) : ℂ)) with hT
  have hTmod : ∀ n : ℕ, T (n % (A * p)) = T n := fun n ↦ by
    have := cexp_quad_nat (a := x) (hA.mul_right p) (Nat.mul_pos hA0 hp0) (n % (A * p))
      (n / (A * p))
    rw [Nat.mod_add_div] at this
    exact this.symm
  have hprod : gaussQ (x * p) A * gaussQ (x * A) p =
      ∑ q ∈ Finset.range A ×ˢ Finset.range p, T ((q.1 * p + q.2 * A) % (A * p)) := by
    rw [gaussQ, gaussQ, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [hTmod, ← Complex.exp_add, ← cexp_add_int_mul _ (x * r₁ * r₂)]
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


/-! ## The theta multiplier on `Γ(8)` -/

/-- `Θ_{(−1/2, −1/2)} = e^{πi/4} θ`. -/
lemma thetaChar_neg_half (τ : ℂ) :
    thetaChar (-1 / 2) (-1 / 2) τ = cexp (π * I / 4) * jacobiTheta τ := by
  rw [thetaChar, oddTheta, jacobiTheta_eq_jacobiTheta₂,
    show (-1 / 2 : ℂ) * τ + -1 / 2 + 1 / 2 + τ / 2 = 0 by ring, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma jacobiTheta_ne_zero (τ : ℍ) : jacobiTheta τ ≠ 0 := by
  have h := thetaChar_sub_one_ne_zero (1 / 2) (-1 / 2) τ.im_pos fun n m h ↦ by
    obtain ⟨h1, -⟩ := h
    have : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast this
    omega
  rw [show (((1 / 2 : ℝ) : ℂ) - 1) = -1 / 2 by push_cast; ring,
    show (((-1 / 2 : ℝ)) : ℂ) = -1 / 2 by push_cast; ring, thetaChar_neg_half] at h
  exact right_ne_zero_of_mul h

/-- **The theta multiplier on `Γ(8)`, explicitly**: if `ϑ` has the law `J` under
`γ = (a b; c d) ∈ Γ(8)` with `c > 0`, then `J(τ) = (−i(cτ + d)/c)^{1/2} g(a, c)`, with the
quadratic Gauss sum `g(a, c) = Σ_{r=0}^{c−1} e^{πi a r²/c}` (`gaussQ`). -/
theorem thetaLaw_Gamma8 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 8) (hc : 0 < γ 1 0)
    {J : ℍ → ℂ} (h : ThetaLaw γ J) (τ : ℍ) :
    J τ = (-I * (dnm γ τ / (γ 1 0 : ℂ))) ^ (1 / 2 : ℂ) * gaussQ (γ 0 0) (γ 1 0).toNat := by
  obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
  have key := thetaChar_transform_of_law h (-1 / 2) (-1 / 2) τ
  set l : ℤ := -4 * (x + z) with hl
  set m : ℤ := -4 * (y + w) with hm
  have e1 : (-1 / 2 : ℂ) * (γ 0 0 : ℤ) + (-1 / 2) * (γ 1 0 : ℤ) = -1 / 2 + l := by
    rw [hA, hC, hl]; push_cast; ring
  have e2 : (-1 / 2 : ℂ) * (γ 0 1 : ℤ) + (-1 / 2) * (γ 1 1 : ℤ) = -1 / 2 + m := by
    rw [hB, hD, hm]; push_cast; ring
  rw [e1, e2, thetaChar_add_int] at key
  have hph : cexp (π * I * (m * (-1 / 2) - l * (-1 / 2) - l * m + l + m)) = 1 := by
    have e : (π * I * (m * (-1 / 2) - l * (-1 / 2) - l * m + l + m) : ℂ) =
        0 + ((-(y + w) - 3 * (x + z) - 8 * (x + z) * (y + w) : ℤ) : ℂ) * (2 * π * I) := by
      rw [hl, hm]; push_cast; ring
    rw [e, cexp_add_int_mul, Complex.exp_zero]
  rw [hph, one_mul, thetaChar_neg_half, thetaChar_neg_half] at key
  obtain ⟨C, hC'⟩ := Int.eq_ofNat_of_zero_le hc.le
  have hCpos : 0 < C := by omega
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (C : ℤ) = 1 := by rw [← hC']; exact det_entries γ
  have hCe : Even (C : ℤ) := ⟨4 * z, by rw [← hC', hC]; push_cast; ring⟩
  have hbe : Even (γ 0 1) := ⟨4 * y, by rw [hB]; push_cast; ring⟩
  have hP := jacobiTheta_moebius hdet hCpos hCe hbe τ.im_pos
  have hsm : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((C : ℂ) * τ + (γ 1 1 : ℂ)) := by
    rw [coe_smul_eq, dnm, hC']; push_cast; rfl
  have hdn : dnm γ τ = (C : ℂ) * τ + (γ 1 1 : ℂ) := by rw [dnm, hC']; push_cast; rfl
  rw [hsm, hP] at key
  have h0 := jacobiTheta_ne_zero τ
  have he := Complex.exp_ne_zero (π * I / 4)
  rw [hdn, hC']
  simp only [Int.cast_natCast, Int.toNat_natCast]
  have key' : (cexp (π * I / 4) * jacobiTheta τ) *
      ((-I * ((C * τ + γ 1 1) / C)) ^ (1 / 2 : ℂ) * gaussQ (γ 0 0) C - J τ) = 0 := by
    linear_combination key
  rcases mul_eq_zero.1 key' with h1 | h1
  · exact absurd h1 (mul_ne_zero he h0)
  · exact (sub_eq_zero.1 h1).symm

/-- **The explicit multiplier of `Θ_{(r/L, s/L)}(Mτ)`**: for `γ = (a b; c d) ∈ Γ(8ML²)` with
`c > 0`, `Θ_{(r/L, s/L)}(M·γτ) = (−iM(cτ + d)/c)^{1/2} g(a, c/M) Θ_{(r/L, s/L)}(Mτ)`. -/
theorem thetaChar_scaled_gauss {M L : ℕ} (hM : 0 < M) (hL : 0 < L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (M * (8 * L ^ 2))) (hc : 0 < γ 1 0) (r s : ℤ) (τ : ℍ) :
    thetaChar (r / L) (s / L) (M * ((γ • τ : ℍ) : ℂ)) =
      (-I * (M * dnm γ τ / (γ 1 0 : ℂ))) ^ (1 / 2 : ℂ) * gaussQ (γ 0 0) (γ 1 0 / M).toNat *
        thetaChar (r / L) (s / L) (M * (τ : ℂ)) := by
  have hdvd := dvd_of_mem_Gamma_mul hγ
  have hγ' := scaleSL_mem hM hγ hdvd
  have h8 := Gamma_le_of_dvd (show 8 ∣ 8 * L ^ 2 from dvd_mul_right _ _) hγ'
  have h2 := Gamma_le_of_dvd (show 2 * L ^ 2 ∣ 8 * L ^ 2 from ⟨4, by ring⟩) hγ'
  obtain ⟨J, -, hlaw, hth⟩ := exists_thetaChar_Gamma hL h2
  obtain ⟨h00, -, h10, -⟩ := scaleSL_apply M γ hdvd
  obtain ⟨c', hc'⟩ := hdvd
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc'' : γ 1 0 / M = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ hM0
  have hcpos : 0 < scaleSL M γ ⟨c', hc'⟩ 1 0 := by
    rw [h10, hc'']
    rcases lt_trichotomy c' 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hc'; omega
    · exact h
  have hJ := thetaLaw_Gamma8 h8 hcpos hlaw (scaleH M hM τ)
  obtain ⟨hs, hd⟩ := scaleSL_smul M hM γ ⟨c', hc'⟩ τ
  have := hth r s (scaleH M hM τ)
  rw [hs, coe_scaleH, hJ, hd, h00, h10, hc''] at this
  rw [this, hc'', hc']
  congr 3
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc0 : (c' : ℂ) ≠ 0 := by
    intro h0
    have : c' = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hc'; omega
  push_cast
  field_simp

end QSeries.Modular
