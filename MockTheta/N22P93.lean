module

public import MockTheta.N22Series
import Mathlib.Tactic

/-!
# v111 Lemma P93, whole: the corrections at the special points

Notation of v110, v111, `Im x > 0`: `b = x^{1/2}`, `r = Q^{1/4}` (`z7_r x`), `s = Q̃^{1/4}`
(`crt x`), `p = Q̃^{1/2} = s²`; the special points
`u_{j,N} = i(1 − 4N)/(4b) + i(2j + 1)b/4` (`n22_u x j N`, `j, N ∈ ℤ`).

* `n22_Yt0`, `n22_Y0`: at `u = u_{j,N}`, `Ỹ₀ = e^{−2πu/b} = −i(−1)ʲQ̃^{1/4−N}` and
  `Y₀ = e^{−2πub} = −i·Q^{−j/2−1/4}` (Lemma P92 (iii) of v111 in the form used here).
* `n22_C2_special`:
  `𝒞₂(u_{j,0}) = c·[(Σ_{t≥1} A_t)·X₁(Q̃) − i(−1)ʲQ̃^{−1/4}·(Σ_{t≥1} (−1)ᵗA_t)·χ(Q̃)]`,
  `A_t = Q^{t²/2−jt/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}` (`n22_A r j m`, `t = m + 1`), from
  (C₂) of v110 (`n22_C2_eq`, proved in `MockTheta/N22C2.lean`).
* `n22_arg_k3`, `n22_arg_k1`: the arguments of `Φ₊` in (C₃) and of `Φ₋` in (C₁) at `u_{j,N}`.
* `n22_lemmaP93`: the whole lemma.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic QSeries.AppellLerch

noncomputable section

namespace MockTheta.N22

open MockTheta.V118C MockTheta.Z7 MockTheta.Z9
open scoped Real

variable {x r : ℂ}

/-! ### The special points -/

/-- The special points `u_{j,N} = i(1 − 4N)/(4b) + i(2j + 1)b/4` of v111 (Lemma P92). -/
def n22_u (x : ℂ) (j N : ℤ) : ℂ :=
  I * (1 - 4 * N) / (4 * z9_b x) + I * (2 * j + 1) * z9_b x / 4

lemma n22_neg_I : -I = cexp (-(π * I / 2)) := by
  have h := z9_pow_neg_I 1
  simpa using h

lemma n22_neg_one_zpow (j : ℤ) : (-1 : ℂ) ^ j = cexp (j * (π * I)) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- `Ỹ₀ = e^{−2πu/b} = −i(−1)ʲQ̃^{1/4−N}` at `u = u_{j,N}`. -/
theorem n22_Yt0 (hx : 0 < x.im) (j N : ℤ) :
    cexp (-(2 * π * n22_u x j N / z9_b x)) = -I * (-1) ^ j * crt x ^ (1 - 4 * N) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [n22_neg_I, n22_neg_one_zpow, crt, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-j, ?_⟩
  rw [n22_u]
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring

/-- `Y₀ = e^{−2πub} = −i·Q^{−j/2−1/4}` at `u = u_{j,N}`. -/
theorem n22_Y0 (hx : 0 < x.im) (j N : ℤ) :
    cexp (-(2 * π * n22_u x j N * z9_b x)) = -I * z7_r x ^ (-(2 * j) - 1) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [n22_neg_I, z7_r, ← Complex.exp_int_mul, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨N, ?_⟩
  rw [n22_u]
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring

/-! ### The correction `𝒞₂` at `u_{j,0}` -/

/-- `A_t = Q^{t²/2−jt/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}` of Lemma P93, `t = m + 1`. -/
def n22_A (r : ℂ) (j : ℤ) (m : ℕ) : ℂ :=
  r ^ (2 * ((m : ℤ) + 1) ^ 2 - 2 * j * ((m : ℤ) + 1)) * cωq r (r ^ (1 - 2 * (m : ℤ))) /
    qPochhammer (r ^ 6) (r ^ 4) m

/-- The summand of (C₂) at `W = i·Y₀ = Q^{−j/2−1/4}` is `A_t`. -/
lemma n22_a_eq_A (hr0 : r ≠ 0) (j : ℤ) (m : ℕ) :
    n22_a r (r ^ (-(2 * j) - 1)) m = n22_A r j m := by
  rw [n22_a, n22_A]
  congr 2
  rw [← zpow_natCast r (2 * (m + 1) ^ 2 + (m + 1)), ← zpow_natCast (r ^ (-(2 * j) - 1)) (m + 1),
    ← zpow_mul, ← zpow_add₀ hr0]
  congr 1
  push_cast
  ring

/-- Lemma P93 (k = 2), the formula for the correction: for `N = 0`,
`𝒞₂(u_{j,0}) = c·[(Σ_{t≥1} A_t)·X₁(Q̃) − i(−1)ʲQ̃^{−1/4}·(Σ_{t≥1} (−1)ᵗA_t)·χ(Q̃)]`, with the
convergence of the two series in `Q`.

Scope: `Im x > 0`, `j ∈ ℤ`; `t = m + 1`, `c` the constant of (C₂) at `u = u_{j,0}` (`n22_c`).
`𝒞₂` is the sum over the poles of Theorem 121 of v110 (`n22_C2`); (C₂) of v110, which the
text uses as a verified derivation, is proved (`n22_C2_eq`).
[formalises: v111 Lemma P93 (k = 2, the formula for the correction at N = 0)] -/
theorem n22_C2_special (hx : 0 < x.im) (j : ℤ) :
    Summable (n22_A (z7_r x) j) ∧
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * n22_A (z7_r x) j m) ∧
    n22_C2 x (n22_u x j 0) = n22_c x (n22_u x j 0) *
      ((∑' m : ℕ, n22_A (z7_r x) j m) * n22_tX1 (crt x ^ 4) -
        I * (-1) ^ j * (crt x)⁻¹ * (∑' m : ℕ, (-1) ^ (m + 1) * n22_A (z7_r x) j m) *
          n22_tχ (crt x ^ 4)) := by
  have hr0 := n22_r_ne_zero x
  have hr := z9_norm_r_lt_one hx
  have hs0 := crt_ne_zero x
  have hs := norm_crt_lt_one hx
  have hAn : Summable fun m ↦ ‖n22_A (z7_r x) j m‖ :=
    (n22_summable_norm_a hr0 hr (z7_r x ^ (-(2 * j) - 1))).congr fun m ↦ by
      rw [n22_a_eq_A hr0]
  have hA : Summable (n22_A (z7_r x) j) := hAn.of_norm
  have hA' : Summable (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * n22_A (z7_r x) j m) :=
    Summable.of_norm (hAn.congr fun m ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
  refine ⟨hA, hA', ?_⟩
  have hW : I * cexp (-(2 * π * n22_u x j 0 * z9_b x)) = z7_r x ^ (-(2 * j) - 1) := by
    rw [n22_Y0 hx, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hD : ∀ m : ℕ, n22_D (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * n22_u x j 0 / z9_b x))) =
      n22_tX1 (crt x ^ 4) - (-1) ^ (m + 1) * I * (-1) ^ j *
        ((crt x)⁻¹ * n22_tχ (crt x ^ 4)) := fun m ↦ by
    rw [n22_Yt0 hx, n22_k2_split hs0 hs j 0 (σ := (-1) ^ (m + 1))
      (by rw [← pow_mul, mul_comm, pow_mul]; norm_num), n22_DE0 hs0 hs, n22_DO0 hs0 hs]
  rw [n22_C2_eq hx, hW]
  congr 1
  have h := (hA.hasSum.mul_right (n22_tX1 (crt x ^ 4))).sub
    (hA'.hasSum.mul_left (I * (-1) ^ j * (crt x)⁻¹ * n22_tχ (crt x ^ 4)))
  rw [show (∑' m : ℕ, n22_A (z7_r x) j m) * n22_tX1 (crt x ^ 4) -
      I * (-1) ^ j * (crt x)⁻¹ * (∑' m : ℕ, (-1) ^ (m + 1) * n22_A (z7_r x) j m) *
        n22_tχ (crt x ^ 4) = (∑' m : ℕ, n22_A (z7_r x) j m) * n22_tX1 (crt x ^ 4) -
      I * (-1) ^ j * (crt x)⁻¹ * n22_tχ (crt x ^ 4) *
        ∑' m : ℕ, (-1) ^ (m + 1) * n22_A (z7_r x) j m by ring]
  refine (h.congr_fun fun m ↦ ?_).tsum_eq
  rw [n22_a_eq_A hr0, hD]
  ring

/-! ### The arguments of `Φ_±` -/

/-- Lemma P93 (k = 3): the argument `(−1)^{m+1}i·Ỹ₀` of `Φ₊` in (C₃) is
`(−1)^{m+1+j}Q̃^{1/4−N}` at `u = u_{j,N}`. -/
theorem n22_arg_k3 (hx : 0 < x.im) (j N : ℤ) (m : ℕ) :
    (-1) ^ (m + 1) * I * cexp (-(2 * π * n22_u x j N / z9_b x)) =
      (-1) ^ ((m : ℤ) + 1 + j) * crt x ^ (1 - 4 * N) := by
  rw [n22_Yt0 hx, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  linear_combination (-((-1 : ℂ) ^ (m + 1) * (-1) ^ j * crt x ^ (1 - 4 * N))) * I_mul_I

/-- Lemma P93 (k = 1): the argument `(−1)ᵗ·Ỹ₀` of `Φ₋` in (C₁) is
`(−1)^{t+j}(−i)Q̃^{1/4−N}` at `u = u_{j,N}`. -/
theorem n22_arg_k1 (hx : 0 < x.im) (j N : ℤ) (t : ℕ) :
    (-1) ^ t * cexp (-(2 * π * n22_u x j N / z9_b x)) =
      (-1) ^ ((t : ℤ) + j) * -I * crt x ^ (1 - 4 * N) := by
  rw [n22_Yt0 hx, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  ring

/-- Lemma P93, the arguments of `Φ_±` at `u = u_{j,N}`: `(−1)^{m+1}i·Ỹ₀ = (−1)^{m+1+j}Q̃^{1/4−N}`
(the argument of `Φ₊` in (C₃)) and `(−1)ᵗ·Ỹ₀ = (−1)^{t+j}(−i)Q̃^{1/4−N}` (that of `Φ₋` in
(C₁)), with `Ỹ₀ = e^{−2πu/b} = −i(−1)ʲQ̃^{1/4−N}`.

Scope: `Im x > 0`, `j, N ∈ ℤ`, `m, t ∈ ℕ`; `Q̃^{1/4} = e^{−πi/(2x)}` (`crt x`). The clause is
about the expressions that occur in (C₃), (C₁) of v111 §2; (C₃), (C₁) themselves (derivations
in v111, not part of the lemma) are not formalised.
[formalises: v111 Lemma P93 (the arguments of Φ₊ and Φ₋)] -/
theorem n22_lemmaP93_arguments (hx : 0 < x.im) (j N : ℤ) :
    cexp (-(2 * π * n22_u x j N / z9_b x)) = -I * (-1) ^ j * crt x ^ (1 - 4 * N) ∧
    (∀ m : ℕ, (-1) ^ (m + 1) * I * cexp (-(2 * π * n22_u x j N / z9_b x)) =
      (-1) ^ ((m : ℤ) + 1 + j) * crt x ^ (1 - 4 * N)) ∧
    ∀ t : ℕ, (-1) ^ t * cexp (-(2 * π * n22_u x j N / z9_b x)) =
      (-1) ^ ((t : ℤ) + j) * -I * crt x ^ (1 - 4 * N) :=
  ⟨n22_Yt0 hx j N, n22_arg_k3 hx j N, n22_arg_k1 hx j N⟩

/-! ### The whole lemma -/

/-- **v111 Lemma P93**, whole. Let `u = u_{j,N}`, so `Ỹ₀ = e^{−2πu/b} = −i(−1)ʲQ̃^{1/4−N}`, and
`p = Q̃^{1/2}`.

* (k = 2) `𝔇_± = 𝔇(±Ỹ₀) = D_e ∓ i(−1)ʲD_o`; for `N = 0`: `D_e = X₁(Q̃)`,
  `D_o = Q̃^{−1/4}χ(Q̃)`; for `N = 1`: `D_e = 2 − χ₁(Q̃) − X₁(Q̃)`,
  `D_o = Q̃^{−1/4}(X(Q̃) − χ(Q̃))`; and
  `𝒞₂(u_{j,0}) = c·[(Σ_{t≥1} A_t)·X₁(Q̃) − i(−1)ʲQ̃^{−1/4}·(Σ_{t≥1} (−1)ᵗA_t)·χ(Q̃)]`,
  `A_t = Q^{t²/2−jt/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}`, both series convergent.
* (k = 3) The argument of `Φ₊` is `(−1)^{m+1+j}Q̃^{1/4−N}`; `Φ₊(p^{1/2}) = ψ(p)`,
  `Φ₊(−p^{1/2}) = ψ^♭(p)`, `Φ₊(p^{−3/2}) = (1 + φ(p) + ψ(p))/p`,
  `Φ₊(−p^{−3/2}) = (ψ^♭(p) − 1 − φ^♭(p))/p`.
* (k = 1) The argument of `Φ₋` is `(−1)^{t+j}(−i)Q̃^{1/4−N}`;
  `Φ₋(±i·p^{1/2}) = (ψ(−p) ± i·ψ^♭(−p))/(1 ± i)`.

Scope: analytic, `Im x > 0`, `j, N ∈ ℤ`; `Q̃^{1/4} = e^{−πi/(2x)}` (`crt x`), `Q^{1/4} = e^{πix/2}`
(`z7_r x`), all series convergent series of complex numbers (`n22_D`, `n22_DE`, `n22_DO`,
`n22_Φ`, `n22_tφ`, …; the formal versions of the series identities are in `V111P93.lean`).
`𝒞₂` is the sum of `2πi·F(p)·Res G₂` over the poles of Theorem 121 of v110 (`n22_C2`, with
`Ĝ^{(2)}` as defined in v85, v86 and the residue as a limit); (C₂) of v110, which the text
quotes as a verified derivation, is proved here (`n22_C2_eq`). "The argument of `Φ₊`, `Φ₋`" is
the expression `(−1)^{m+1}i·Ỹ₀`, resp. `(−1)ᵗ·Ỹ₀`, of (C₃), (C₁) of v111 §2; (C₃), (C₁) and
Theorem 121 are not part of the lemma and are not formalised. Sums over `t ≥ 1` are indexed
by `m = t − 1`.
[formalises: v111 Lemma P93] -/
theorem n22_lemmaP93 (hx : 0 < x.im) (j N : ℤ) :
    cexp (-(2 * π * n22_u x j N / z9_b x)) = -I * (-1) ^ j * crt x ^ (1 - 4 * N) ∧
    -- k = 2
    ((n22_D (crt x) (-I * (-1) ^ j * crt x ^ (1 - 4 * N)) =
        n22_DE (crt x) N - I * (-1) ^ j * n22_DO (crt x) N ∧
      n22_D (crt x) (-(-I * (-1) ^ j * crt x ^ (1 - 4 * N))) =
        n22_DE (crt x) N + I * (-1) ^ j * n22_DO (crt x) N) ∧
      (n22_DE (crt x) 0 = n22_tX1 (crt x ^ 4) ∧
        n22_DO (crt x) 0 = (crt x)⁻¹ * n22_tχ (crt x ^ 4)) ∧
      (n22_DE (crt x) 1 = 2 - n22_tχ1 (crt x ^ 4) - n22_tX1 (crt x ^ 4) ∧
        n22_DO (crt x) 1 = (crt x)⁻¹ * (n22_tX (crt x ^ 4) - n22_tχ (crt x ^ 4))) ∧
      Summable (n22_A (z7_r x) j) ∧
      Summable (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * n22_A (z7_r x) j m) ∧
      n22_C2 x (n22_u x j 0) = n22_c x (n22_u x j 0) *
        ((∑' m : ℕ, n22_A (z7_r x) j m) * n22_tX1 (crt x ^ 4) -
          I * (-1) ^ j * (crt x)⁻¹ * (∑' m : ℕ, (-1) ^ (m + 1) * n22_A (z7_r x) j m) *
            n22_tχ (crt x ^ 4))) ∧
    -- k = 3
    ((∀ m : ℕ, (-1) ^ (m + 1) * I * cexp (-(2 * π * n22_u x j N / z9_b x)) =
        (-1) ^ ((m : ℤ) + 1 + j) * crt x ^ (1 - 4 * N)) ∧
      n22_Φ (crt x) (crt x ^ 2) (crt x) = n22_tψ (crt x ^ 2) ∧
      n22_Φ (crt x) (crt x ^ 2) (-crt x) = n22_tψb (crt x ^ 2) ∧
      n22_Φ (crt x) (crt x ^ 2) (crt x ^ 3)⁻¹ =
        (1 + n22_tφ (crt x ^ 2) + n22_tψ (crt x ^ 2)) / crt x ^ 2 ∧
      n22_Φ (crt x) (crt x ^ 2) (-(crt x ^ 3)⁻¹) =
        (n22_tψb (crt x ^ 2) - 1 - n22_tφb (crt x ^ 2)) / crt x ^ 2) ∧
    -- k = 1
    ((∀ t : ℕ, (-1) ^ t * cexp (-(2 * π * n22_u x j N / z9_b x)) =
        (-1) ^ ((t : ℤ) + j) * -I * crt x ^ (1 - 4 * N)) ∧
      n22_Φ (crt x) (-(crt x ^ 2)) (I * crt x) =
        (n22_tψ (-(crt x ^ 2)) + I * n22_tψb (-(crt x ^ 2))) / (1 + I) ∧
      n22_Φ (crt x) (-(crt x ^ 2)) (-I * crt x) =
        (n22_tψ (-(crt x ^ 2)) - I * n22_tψb (-(crt x ^ 2))) / (1 - I)) := by
  have hs0 := crt_ne_zero x
  have hs := norm_crt_lt_one hx
  have h1 := n22_k2_split hs0 hs j N (σ := 1) (by norm_num)
  have h2 := n22_k2_split hs0 hs j N (σ := -1) (by norm_num)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  obtain ⟨hA, hA', hC⟩ := n22_C2_special hx j
  exact ⟨n22_Yt0 hx j N,
    ⟨⟨h1.trans (by ring), h2.trans (by ring)⟩, ⟨n22_DE0 hs0 hs, n22_DO0 hs0 hs⟩,
      ⟨n22_DE1 hs0 hs, n22_DO1 hs0 hs⟩, hA, hA', hC⟩,
    ⟨n22_arg_k3 hx j N, n22_k3 hs0 hs⟩, ⟨n22_arg_k1 hx j N, n22_k1 hs0 hs⟩⟩

end MockTheta.N22
