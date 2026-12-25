module

public import MockTheta.RecipeR
import Mathlib.Tactic

/-!
# The formal Gaussian integral is invariant under the Morse coordinate

For `Ψ` holomorphic at `0` with `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β ≠ 0`, amplitudes `𝔞_k`
holomorphic at `0`, and `u` holomorphic at `0` with `u(0) = 0`, `Ψ(u(𝗌)) = −𝗌²/2` near `0`:
the coefficients of Lemma P190 of v190 (`lapCoef Ψ β 𝔞 j`) are
`u′(0)⁻¹·Σ_{k≤j} (2(j − k) − 1)!!·[𝗌^{2(j−k)}](𝔞_k(u(𝗌))u′(𝗌))` (`n77_lapCoef_morse`).

Both sides, as functionals `Δ_j` of the amplitude, satisfy the formal integration by parts
`Δ_{j+1}(Ψ′f) = −Δ_j(f′)`, `Δ_0(Ψ′f) = 0`, the relation `Δ_{j+1}(Ψf) = −(j + ½)Δ_j(f)` (the
derivative in `τ` of `τ^{1/2}∫e^{Ψ/τ}f`) and `Δ_0(1) = 1`; these determine `Δ` (`n77_unique`).
-/

@[expose] public section

open Complex Filter Topology PowerSeries

noncomputable section

namespace MockTheta.N77

open MockTheta.V190

/-! ### Taylor coefficients -/

lemma n77_tcoef_eq (f : ℂ → ℂ) (p : ℕ) : tcoef f p = coeff p (tay f) := by
  rw [coeff_tay]; rfl

lemma n77_tcoef_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (p : ℕ) : tcoef f p = tcoef g p := by
  rw [n77_tcoef_eq, n77_tcoef_eq, tay_congr h]

lemma n77_tcoef_lin {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a b : ℂ)
    (p : ℕ) : tcoef (fun x ↦ a * f x + b * g x) p = a * tcoef f p + b * tcoef g p := by
  rw [n77_tcoef_eq, tay_add (by fun_prop) (by fun_prop), tay_const_mul, tay_const_mul, map_add,
    coeff_C_mul, coeff_C_mul, n77_tcoef_eq, n77_tcoef_eq]

lemma n77_tcoef_X_mul {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (p : ℕ) :
    tcoef (fun x ↦ x * g x) (p + 1) = tcoef g p := by
  rw [n77_tcoef_eq, tay_mul (f := fun x ↦ x) (by fun_prop) hg, tay_id, coeff_succ_X_mul,
    n77_tcoef_eq]

lemma n77_tcoef_X_mul_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    tcoef (fun x ↦ x * g x) 0 = 0 := by
  rw [n77_tcoef_eq, tay_mul (f := fun x ↦ x) (by fun_prop) hg, tay_id, coeff_zero_X_mul]

lemma n77_tcoef_deriv (g : ℂ → ℂ) (p : ℕ) :
    tcoef (deriv g) p = ((p : ℂ) + 1) * tcoef g (p + 1) := by
  rw [n77_tcoef_eq, n77_tcoef_eq, coeff_tay_succ]
  have : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  field_simp

lemma n77_tcoef_zero (f : ℂ → ℂ) : tcoef f 0 = f 0 := by simp [tcoef]

lemma n77_tcoef_one (f : ℂ → ℂ) : tcoef f 1 = deriv f 0 := by simp [tcoef]

/-! ### The uniqueness of the formal Gaussian functional -/

section Unique

variable {Ψ : ℂ → ℂ} {Δ : ℕ → (ℂ → ℂ) → ℂ}

/-- `Ψ′ = x·w` with `w(0) = Ψ″(0)`. -/
lemma n77_dslope_eq {f : ℂ → ℂ} (h0 : f 0 = 0) (x : ℂ) : f x = x * dslope f 0 x := by
  have := sub_smul_dslope f 0 x
  rw [sub_zero, smul_eq_mul, h0, sub_zero] at this
  exact this.symm

/-- If `Ψ′(0) = 0 ≠ Ψ″(0)`, every `x·g` is `Ψ′·h` near `0` with `h` holomorphic. -/
lemma n77_exists_h {g : ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (h1 : deriv Ψ 0 = 0)
    (h2 : deriv (deriv Ψ) 0 ≠ 0) (hg : AnalyticAt ℂ g 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (fun x ↦ deriv Ψ x * h x) =ᶠ[𝓝 0] fun x ↦ x * g x := by
  set w := dslope (deriv Ψ) 0
  have hw : AnalyticAt ℂ w 0 := hΨ.deriv.dslope 0
  have hw0 : w 0 ≠ 0 := by simp only [w, dslope_same]; exact h2
  refine ⟨fun x ↦ g x / w x, hg.div hw hw0, ?_⟩
  filter_upwards [hw.continuousAt.eventually_ne hw0] with x hx
  rw [n77_dslope_eq h1 x]
  simp only [w] at hx ⊢
  field_simp

variable (hΨ : AnalyticAt ℂ Ψ 0) (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0) (h2 : deriv (deriv Ψ) 0 ≠ 0)
  (hcongr : ∀ j f g, f =ᶠ[𝓝 0] g → Δ j f = Δ j g)
  (hlin : ∀ j f g, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → ∀ a b : ℂ,
    Δ j (fun x ↦ a * f x + b * g x) = a * Δ j f + b * Δ j g)
  (hibp0 : ∀ f, AnalyticAt ℂ f 0 → Δ 0 (fun x ↦ deriv Ψ x * f x) = 0)
  (hibp : ∀ j f, AnalyticAt ℂ f 0 → Δ (j + 1) (fun x ↦ deriv Ψ x * f x) = -Δ j (deriv f))
  (hD : ∀ j f, AnalyticAt ℂ f 0 → Δ (j + 1) (fun x ↦ Ψ x * f x) = -((j : ℂ) + 1 / 2) * Δ j f)
  (hN : Δ 0 (fun _ ↦ 1) = 0)
include hΨ h0 h1 h2 hcongr hlin hibp0 hibp hD hN

/-- `Δ_j(f) = f(0)Δ_j(1)` once `Δ_j(x·g) = 0` for all `g`. -/
lemma n77_unique_step {j : ℕ} (hX : ∀ g, AnalyticAt ℂ g 0 → Δ j (fun x ↦ x * g x) = 0)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : Δ j f = f 0 * Δ j (fun _ ↦ 1) := by
  have hd : AnalyticAt ℂ (dslope f 0) 0 := hf.dslope 0
  have e : f = fun x ↦ f 0 * (fun _ ↦ (1 : ℂ)) x + 1 * (fun x ↦ x * dslope f 0 x) x := by
    funext x
    have := sub_smul_dslope f 0 x
    rw [sub_zero, smul_eq_mul] at this
    simp only
    linear_combination -this
  rw [e, hlin j _ _ analyticAt_const (by fun_prop), hX _ hd]
  simp

/-- **Uniqueness**: a family of functionals with the integration by parts, the `τ`-relation and
`Δ_0(1) = 0` vanishes on functions holomorphic at `0`. -/
theorem n77_unique : ∀ j f, AnalyticAt ℂ f 0 → Δ j f = 0 := by
  -- `Ψ = Ψ′·h₀` with `h₀′(0) = 1/2`
  have hΨ1 : AnalyticAt ℂ (deriv Ψ) 0 := hΨ.deriv
  obtain ⟨h0f, hh0, hE0⟩ := n77_exists_h hΨ h1 h2 (hΨ.dslope 0)
  have hE0' : (fun x ↦ deriv Ψ x * h0f x) =ᶠ[𝓝 0] Ψ := by
    filter_upwards [hE0] with x hx; rw [hx, ← n77_dslope_eq h0 x]
  have hder : deriv h0f 0 = 1 / 2 := by
    have ht := tay_congr hE0'
    rw [tay_mul hΨ1 hh0] at ht
    have c1 := congrArg (coeff 1) ht
    have c2 := congrArg (coeff 2) ht
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k ↦ coeff i (tay (deriv Ψ)) * coeff k (tay h0f))] at c1 c2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at c1 c2
    simp only [← n77_tcoef_eq] at c1 c2
    have t0 : tcoef (deriv Ψ) 0 = 0 := by rw [n77_tcoef_zero, h1]
    have t1 : tcoef (deriv Ψ) 1 = deriv (deriv Ψ) 0 := n77_tcoef_one _
    have p1 : tcoef Ψ 1 = 0 := by rw [n77_tcoef_one, h1]
    have p2 : tcoef Ψ 2 = deriv (deriv Ψ) 0 / 2 := by
      rw [n77_tcoef_eq, show (2 : ℕ) = 1 + 1 from rfl, coeff_tay_succ, ← n77_tcoef_eq,
        n77_tcoef_one]; norm_num
    rw [t0, t1, p1] at c1
    have hq0 : tcoef h0f 0 = 0 := by
      have := c1; simp at this; rcases this with h | h
      · exact absurd h h2
      · exact h
    rw [t0, t1, p2, hq0, n77_tcoef_one] at c2
    have : deriv (deriv Ψ) 0 * (deriv h0f 0 - 1 / 2) = 0 := by linear_combination c2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · linear_combination h
  -- `Δ_{j+1}(x·g) = 0` when `Δ_j = 0`
  have hXs : ∀ j, (∀ f, AnalyticAt ℂ f 0 → Δ j f = 0) →
      ∀ g, AnalyticAt ℂ g 0 → Δ (j + 1) (fun x ↦ x * g x) = 0 := by
    intro j hj g hg
    obtain ⟨h, hh, hE⟩ := n77_exists_h hΨ h1 h2 hg
    rw [← hcongr _ _ _ hE, hibp j h hh, hj _ hh.deriv, neg_zero]
  have hX0 : ∀ g, AnalyticAt ℂ g 0 → Δ 0 (fun x ↦ x * g x) = 0 := by
    intro g hg
    obtain ⟨h, hh, hE⟩ := n77_exists_h hΨ h1 h2 hg
    rw [← hcongr _ _ _ hE, hibp0 h hh]
  intro j
  induction j with
  | zero =>
    intro f hf
    rw [n77_unique_step hΨ h0 h1 h2 hcongr hlin hibp0 hibp hD hN hX0 hf, hN, mul_zero]
  | succ j ih =>
    have hX := hXs j ih
    have hst : ∀ f, AnalyticAt ℂ f 0 → Δ (j + 1) f = f 0 * Δ (j + 1) (fun _ ↦ 1) :=
      fun f hf ↦ n77_unique_step hΨ h0 h1 h2 hcongr hlin hibp0 hibp hD hN hX hf
    set d := Δ (j + 1) (fun _ ↦ 1)
    have hA : Δ (j + 2) (fun x ↦ Ψ x * (fun _ ↦ (1 : ℂ)) x) = -((↑(j + 1) : ℂ) + 1 / 2) * d :=
      hD (j + 1) _ analyticAt_const
    have hB : Δ (j + 2) (fun x ↦ deriv Ψ x * h0f x) = -(1 / 2 * d) := by
      rw [hibp (j + 1) h0f hh0, hst _ hh0.deriv, hder]
    have hC : Δ (j + 2) (fun x ↦ Ψ x * (fun _ ↦ (1 : ℂ)) x) =
        Δ (j + 2) (fun x ↦ deriv Ψ x * h0f x) := by
      refine hcongr _ _ _ ?_
      filter_upwards [hE0'] with x hx; simp only [mul_one]; exact hx.symm
    have hd : d = 0 := by
      rw [hA, hB] at hC
      push_cast at hC
      have : ((j : ℂ) + 1) * d = 0 := by linear_combination -hC
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by exact_mod_cast Nat.succ_ne_zero j)
      · exact h
    intro f hf
    rw [hst f hf, hd, mul_zero]

end Unique

/-! ### The functional of Lemma P190 -/

/-- `G_β(g, m) = [v^{2m}]g·(2m − 1)!!/β^m`. -/
def n77_G (β : ℂ) (g : ℂ → ℂ) (m : ℕ) : ℂ :=
  tcoef g (2 * m) * ((2 * m - 1).doubleFactorial : ℂ) / β ^ m

/-- `Σ_{l<L} G_β(χ^l f, j + l)/l!`. -/
def n77_MS (Ψ : ℂ → ℂ) (β : ℂ) (L j : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∑ l ∈ Finset.range L, n77_G β (fun v ↦ chi Ψ β v ^ l * f v) (j + l) / l.factorial

/-- `M_j(f) = Σ_l G_β(χ^l f, j + l)/l!`: the coefficient of `τ^j` in `⟨e^{χ/τ}f⟩`. -/
def n77_M (Ψ : ℂ → ℂ) (β : ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ := n77_MS Ψ β (2 * j + 1) j f

lemma n77_G_congr {β : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) :
    n77_G β f m = n77_G β g m := by
  rw [n77_G, n77_G, n77_tcoef_congr h]

lemma n77_G_lin {β : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a b : ℂ)
    (m : ℕ) : n77_G β (fun x ↦ a * f x + b * g x) m = a * n77_G β f m + b * n77_G β g m := by
  rw [n77_G, n77_G, n77_G, n77_tcoef_lin hf hg]; ring

lemma n77_df_succ (m : ℕ) : ((2 * (m + 1) - 1).doubleFactorial : ℂ) =
    (2 * (m : ℂ) + 1) * ((2 * m - 1).doubleFactorial : ℂ) := by
  rw [df_succ]; push_cast; ring

lemma n77_G_X {β : ℂ} (hβ : β ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    n77_G β (fun x ↦ x * g x) (m + 1) = n77_G β (deriv g) m / β := by
  rw [n77_G, n77_G, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, n77_tcoef_X_mul hg,
    n77_tcoef_deriv, ← show 2 * (m + 1) = (2 * m + 1) + 1 by ring, n77_df_succ]
  push_cast
  field_simp
  ring

lemma n77_G_X_zero {β : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    n77_G β (fun x ↦ x * g x) 0 = 0 := by
  rw [n77_G, mul_zero, n77_tcoef_X_mul_zero hg]; simp

lemma n77_G_X2 {β : ℂ} (hβ : β ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    n77_G β (fun x ↦ x ^ 2 * g x) (m + 1) = (2 * (m : ℂ) + 1) / β * n77_G β g m := by
  have e : (fun x : ℂ ↦ x ^ 2 * g x) = fun x ↦ x * (fun x ↦ x * g x) x := by
    funext x; ring
  rw [n77_G, n77_G, e, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
    n77_tcoef_X_mul (by fun_prop), n77_tcoef_X_mul hg, ← show 2 * (m + 1) = (2 * m + 1) + 1 by
      ring, n77_df_succ]
  field_simp
  ring

/-- Coefficients below the order vanish. -/
lemma n77_tcoef_of_dvd {g : ℂ → ℂ} {a n : ℕ} (h : (X : ℂ⟦X⟧) ^ a ∣ tay g) (hn : n < a) :
    tcoef g n = 0 := by
  rw [n77_tcoef_eq]; exact X_pow_dvd_iff.1 h n hn

section Phase

variable {Ψ : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0)
  (h2 : deriv (deriv Ψ) 0 = -β)
include hΨ h0 h1 h2

lemma n77_dvd_chi : (X : ℂ⟦X⟧) ^ 3 ∣ tay (chi Ψ β) := by
  have h : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt (chi Ψ β) 0 := chi_order hΨ h0 h1 h2
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_chi hΨ)] at h
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [coeff_tay, h m hm, zero_div]

lemma n77_dvd_chi_pow (l : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    (X : ℂ⟦X⟧) ^ (3 * l) ∣ tay (fun v ↦ chi Ψ β v ^ l * f v) := by
  have hc := analyticAt_chi (β := β) hΨ
  rw [tay_mul (f := fun v ↦ chi Ψ β v ^ l) (by fun_prop) hf, tay_pow hc, pow_mul]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (n77_dvd_chi hΨ h0 h1 h2) l) _

lemma n77_G_chi_zero (l : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {m : ℕ} (hm : 2 * m < 3 * l) :
    n77_G β (fun v ↦ chi Ψ β v ^ l * f v) m = 0 := by
  rw [n77_G, n77_tcoef_of_dvd (n77_dvd_chi_pow hΨ h0 h1 h2 l hf) hm]; simp

omit hΨ h0 h1 h2 in
lemma n77_MS_succ (L j : ℕ) (f : ℂ → ℂ) : n77_MS Ψ β (L + 1) j f = n77_MS Ψ β L j f +
    n77_G β (fun v ↦ chi Ψ β v ^ L * f v) (j + L) / L.factorial := by
  rw [n77_MS, Finset.sum_range_succ]; rfl

lemma n77_MS_eq {L j : ℕ} (hL : 2 * j + 1 ≤ L) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_MS Ψ β L j f = n77_M Ψ β j f := by
  induction L, hL using Nat.le_induction with
  | base => rfl
  | succ L hL ih =>
    rw [n77_MS_succ, ih, n77_G_chi_zero hΨ h0 h1 h2 L hf (by omega), zero_div, add_zero]

omit hΨ h0 h1 h2 in
lemma n77_hasDerivAt_chi {x : ℂ} (hx : DifferentiableAt ℂ Ψ x) :
    HasDerivAt (chi Ψ β) (deriv Ψ x + β * x) x := by
  have := hx.hasDerivAt.add (((hasDerivAt_pow 2 x).const_mul β).div_const 2)
  convert this using 1
  · funext v; simp [chi]
  · push_cast; ring

omit h0 h1 h2 in
/-- `(χ^l f)′ = l·χ^{l−1}χ′f + χ^l f′` near `0`, with `χ′ = Ψ′ + βv`. -/
lemma n77_deriv_chi_pow (l : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    deriv (fun v ↦ chi Ψ β v ^ (l + 1) * f v) =ᶠ[𝓝 0] fun v ↦
      ((l : ℂ) + 1) * (chi Ψ β v ^ l * ((deriv Ψ v + β * v) * f v)) +
        1 * (chi Ψ β v ^ (l + 1) * deriv f v) := by
  filter_upwards [hΨ.eventually_analyticAt, hf.eventually_analyticAt] with x hx hfx
  have hc := n77_hasDerivAt_chi (β := β) hx.differentiableAt
  have h := (hc.fun_pow (l + 1)).fun_mul hfx.differentiableAt.hasDerivAt
  rw [h.deriv]
  push_cast
  ring

/-- **Integration by parts**, `M_{j+1}(Ψ′f) = −M_j(f′)`. -/
lemma n77_M_ibp (hβ : β ≠ 0) (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_M Ψ β (j + 1) (fun x ↦ deriv Ψ x * f x) = -n77_M Ψ β j (deriv f) := by
  have hc := analyticAt_chi (β := β) hΨ
  have hΨ1 : AnalyticAt ℂ (deriv Ψ) 0 := hΨ.deriv
  have hc1 : AnalyticAt ℂ (fun v ↦ deriv Ψ v + β * v) 0 := by fun_prop
  set L := 2 * j + 4
  rw [← n77_MS_eq hΨ h0 h1 h2 (show 2 * (j + 1) + 1 ≤ L + 1 by omega) (by fun_prop),
    ← n77_MS_eq hΨ h0 h1 h2 (show 2 * j + 1 ≤ L + 1 by omega) hf.deriv]
  set a : ℕ → ℂ := fun l ↦
    n77_G β (fun v ↦ chi Ψ β v ^ l * ((deriv Ψ v + β * v) * f v)) (j + 1 + l) / l.factorial
  -- the term `l`
  have hterm : ∀ l, n77_G β (fun v ↦ chi Ψ β v ^ l * (deriv Ψ v * f v)) (j + 1 + l) /
      l.factorial = a l - (if l = 0 then 0 else a (l - 1)) -
        n77_G β (fun v ↦ chi Ψ β v ^ l * deriv f v) (j + l) / l.factorial := by
    intro l
    have e : (fun v ↦ chi Ψ β v ^ l * (deriv Ψ v * f v)) = fun v ↦
        1 * (chi Ψ β v ^ l * ((deriv Ψ v + β * v) * f v)) +
          (-β) * (v * (chi Ψ β v ^ l * f v)) := by funext v; ring
    rw [e, n77_G_lin (by fun_prop) (by fun_prop), show j + 1 + l = (j + l) + 1 by ring,
      n77_G_X hβ (by fun_prop)]
    have hf' : ((l.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rcases l with _ | l
    · simp only [pow_zero, one_mul, if_true]
      have e0 : deriv (fun v ↦ (1 : ℂ) * f v) = deriv f := by
        funext v; simp
      simp only [one_mul] at e0 ⊢
      rw [show (fun v ↦ f v) = f from rfl]
      simp only [a, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, add_zero]
      field_simp
      ring
    · rw [n77_G_congr (n77_deriv_chi_pow hΨ l hf), n77_G_lin (by fun_prop) (by fun_prop)]
      simp only [a, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show j + (l + 1) + 1 = j + 1 + (l + 1) by ring, show j + (l + 1) = j + 1 + l by ring]
      generalize n77_G β (fun v ↦ chi Ψ β v ^ (l + 1) * ((deriv Ψ v + β * v) * f v))
        (j + 1 + (l + 1)) = A
      generalize n77_G β (fun v ↦ chi Ψ β v ^ l * ((deriv Ψ v + β * v) * f v)) (j + 1 + l) = B
      generalize n77_G β (fun v ↦ chi Ψ β v ^ (l + 1) * deriv f v) (j + 1 + l) = C
      rw [Nat.factorial_succ]
      push_cast
      have hl : ((l.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hl1 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      field_simp
      ring
  simp only [n77_MS, hterm, Finset.sum_sub_distrib]
  have htel : ∑ l ∈ Finset.range (L + 1), (if l = 0 then 0 else a (l - 1)) =
      ∑ l ∈ Finset.range L, a l := by
    rw [Finset.sum_range_succ']; simp
  rw [htel, Finset.sum_range_succ]
  have hlast : a L = 0 := by
    simp only [a]
    rw [n77_G_chi_zero hΨ h0 h1 h2 L (by fun_prop) (by omega), zero_div]
  rw [hlast]
  ring

/-- `M_0(Ψ′f) = 0`. -/
lemma n77_M_ibp0 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_M Ψ β 0 (fun x ↦ deriv Ψ x * f x) = 0 := by
  simp only [n77_M, n77_MS, mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul,
    Nat.factorial_zero, Nat.cast_one, div_one]
  rw [n77_G, mul_zero, n77_tcoef_zero, h1, zero_mul]; simp

/-- `M_{j+1}(Ψf) = −(j + ½)M_j(f)`. -/
lemma n77_M_D (hβ : β ≠ 0) (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_M Ψ β (j + 1) (fun x ↦ Ψ x * f x) = -((j : ℂ) + 1 / 2) * n77_M Ψ β j f := by
  have hc := analyticAt_chi (β := β) hΨ
  set L := 2 * j + 3
  rw [← n77_MS_eq hΨ h0 h1 h2 (show 2 * (j + 1) + 1 ≤ L by omega) (by fun_prop),
    ← n77_MS_eq hΨ h0 h1 h2 (show 2 * j + 1 ≤ L by omega) hf]
  set b : ℕ → ℂ := fun l ↦ n77_G β (fun v ↦ chi Ψ β v ^ l * f v) (j + l) / l.factorial
  have hterm : ∀ l, n77_G β (fun v ↦ chi Ψ β v ^ l * (Ψ v * f v)) (j + 1 + l) / l.factorial =
      ((l : ℂ) + 1) * b (l + 1) - ((j : ℂ) + l + 1 / 2) * b l := by
    intro l
    have e : (fun v ↦ chi Ψ β v ^ l * (Ψ v * f v)) = fun v ↦
        1 * (chi Ψ β v ^ (l + 1) * f v) + (-β / 2) * (v ^ 2 * (chi Ψ β v ^ l * f v)) := by
      funext v; simp only [chi]; ring
    rw [e, n77_G_lin (by fun_prop) (by fun_prop), show j + 1 + l = (j + l) + 1 by ring,
      n77_G_X2 hβ (by fun_prop)]
    simp only [b]
    rw [Nat.factorial_succ, show j + l + 1 = j + (l + 1) by ring]
    push_cast
    have hl : ((l.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hl1 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    field_simp
    ring
  simp only [n77_MS, hterm, Finset.sum_sub_distrib]
  have hs : ∑ l ∈ Finset.range L, ((l : ℂ) + 1) * b (l + 1) =
      ∑ l ∈ Finset.range L, (l : ℂ) * b l := by
    have h := Finset.sum_range_succ' (fun l ↦ (l : ℂ) * b l) L
    rw [Finset.sum_range_succ] at h
    have hlast : b L = 0 := by
      simp only [b]; rw [n77_G_chi_zero hΨ h0 h1 h2 L hf (by omega), zero_div]
    rw [hlast, mul_zero, add_zero] at h
    rw [h]; push_cast; simp
  rw [hs, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [b]; ring

omit h0 h1 h2 in
lemma n77_M_norm : n77_M Ψ β 0 (fun _ ↦ 1) = 1 := by
  simp [n77_M, n77_MS, n77_G, n77_tcoef_zero]

end Phase

/-! ### The functional in the Morse coordinate -/

/-- `P_j(f) = (2j − 1)!!·[𝗌^{2j}](f(u(𝗌))u′(𝗌))`. -/
def n77_P (u : ℂ → ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ :=
  tcoef (fun s ↦ f (u s) * deriv u s) (2 * j) * ((2 * j - 1).doubleFactorial : ℂ)

section Morse

variable {Ψ u : ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
  (hΨu : ∀ᶠ s in 𝓝 0, Ψ (u s) = -s ^ 2 / 2)
include hu hu0

lemma n77_comp_an {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun s ↦ f (u s)) 0 := by
  have hf' : AnalyticAt ℂ f (u 0) := by rw [hu0]; exact hf
  exact hf'.comp hu

lemma n77_P_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (j : ℕ) : n77_P u j f = n77_P u j g := by
  have h' : (fun s ↦ f (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦ g (u s) * deriv u s := by
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      have := hu.continuousAt; rwa [ContinuousAt, hu0] at this
    filter_upwards [ht.eventually h] with s hs; rw [hs]
  rw [n77_P, n77_P, n77_tcoef_congr h']

lemma n77_P_lin {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a b : ℂ)
    (j : ℕ) : n77_P u j (fun x ↦ a * f x + b * g x) = a * n77_P u j f + b * n77_P u j g := by
  have hf' := n77_comp_an hu hu0 hf
  have hg' := n77_comp_an hu hu0 hg
  have hu1 : AnalyticAt ℂ (deriv u) 0 := hu.deriv
  have e : (fun s ↦ (a * f (u s) + b * g (u s)) * deriv u s) = fun s ↦
      a * (f (u s) * deriv u s) + b * (g (u s) * deriv u s) := by funext s; ring
  have h1 : AnalyticAt ℂ (fun s ↦ f (u s) * deriv u s) 0 := hf'.mul hu1
  have h2 : AnalyticAt ℂ (fun s ↦ g (u s) * deriv u s) 0 := hg'.mul hu1
  rw [n77_P, n77_P, n77_P, e, n77_tcoef_lin h1 h2]; ring

include hΨ hΨu

/-- `Ψ′(u(𝗌))u′(𝗌) = −𝗌` near `0`. -/
lemma n77_dPsi_u : (fun s ↦ deriv Ψ (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦ -s := by
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      have := hu.continuousAt; rwa [ContinuousAt, hu0] at this
  have hE : (fun s ↦ Ψ (u s)) =ᶠ[𝓝 0] fun s : ℂ ↦ -s ^ 2 / 2 := hΨu
  have hd : deriv (fun s ↦ Ψ (u s)) =ᶠ[𝓝 0] deriv (fun s : ℂ ↦ -s ^ 2 / 2) := hE.deriv
  filter_upwards [hd, ht.eventually hΨ.eventually_analyticAt, hu.eventually_analyticAt]
    with s hs hΨs hus
  have hc : HasDerivAt (fun s ↦ Ψ (u s)) (deriv Ψ (u s) * deriv u s) s :=
    hΨs.differentiableAt.hasDerivAt.comp s hus.differentiableAt.hasDerivAt
  rw [← hc.deriv, hs]
  have : HasDerivAt (fun s : ℂ ↦ -s ^ 2 / 2) (-s) s := by
    convert ((hasDerivAt_pow 2 s).neg).div_const 2 using 1; push_cast; ring
  exact this.deriv

lemma n77_P_ibp (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_P u (j + 1) (fun x ↦ deriv Ψ x * f x) = -n77_P u j (deriv f) := by
  have hF := n77_comp_an hu hu0 hf
  have e1 : (fun s ↦ deriv Ψ (u s) * f (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦ -1 * (s * f (u s)) := by
    filter_upwards [n77_dPsi_u hΨ hu hu0 hΨu] with s hs
    rw [show deriv Ψ (u s) * f (u s) * deriv u s = (deriv Ψ (u s) * deriv u s) * f (u s) by ring,
      hs]; ring
  have e2 : (fun s ↦ deriv f (u s) * deriv u s) =ᶠ[𝓝 0] deriv (fun s ↦ f (u s)) := by
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      have := hu.continuousAt; rwa [ContinuousAt, hu0] at this
    filter_upwards [ht.eventually hf.eventually_analyticAt, hu.eventually_analyticAt]
      with s hfs hus
    exact (hfs.differentiableAt.hasDerivAt.comp s hus.differentiableAt.hasDerivAt).deriv.symm
  rw [n77_P, n77_P, n77_tcoef_congr e1, n77_tcoef_congr e2, n77_tcoef_deriv,
    show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
  have hX : tcoef (fun s ↦ -1 * (s * f (u s))) (2 * j + 1 + 1) = -tcoef (fun s ↦ f (u s))
      (2 * j + 1) := by
    have := n77_tcoef_lin (f := fun s ↦ s * f (u s)) (g := fun _ ↦ (0 : ℂ))
      (analyticAt_id.mul hF) analyticAt_const (-1) 0 (2 * j + 1 + 1)
    simp only [mul_zero, add_zero] at this
    rw [this, n77_tcoef_X_mul hF]; ring
  rw [hX, ← show 2 * (j + 1) = (2 * j + 1) + 1 by ring, n77_df_succ]
  push_cast; ring

lemma n77_P_ibp0 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_P u 0 (fun x ↦ deriv Ψ x * f x) = 0 := by
  have hF := n77_comp_an hu hu0 hf
  have e1 : (fun s ↦ deriv Ψ (u s) * f (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦ -1 * (s * f (u s)) := by
    filter_upwards [n77_dPsi_u hΨ hu hu0 hΨu] with s hs
    rw [show deriv Ψ (u s) * f (u s) * deriv u s = (deriv Ψ (u s) * deriv u s) * f (u s) by ring,
      hs]; ring
  rw [n77_P, n77_tcoef_congr e1, mul_zero, n77_tcoef_zero]; simp

lemma n77_P_D (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_P u (j + 1) (fun x ↦ Ψ x * f x) = -((j : ℂ) + 1 / 2) * n77_P u j f := by
  have hF := n77_comp_an hu hu0 hf
  have hu1 : AnalyticAt ℂ (deriv u) 0 := hu.deriv
  have e1 : (fun s ↦ Ψ (u s) * f (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦
      (-1 / 2) * (s ^ 2 * (f (u s) * deriv u s)) + 0 * 0 := by
    filter_upwards [hΨu] with s hs; rw [hs]; ring
  have hFu : AnalyticAt ℂ (fun s ↦ f (u s) * deriv u s) 0 := hF.mul hu1
  have hX1 : AnalyticAt ℂ (fun s ↦ s * (f (u s) * deriv u s)) 0 := analyticAt_id.mul hFu
  have hX2 : AnalyticAt ℂ (fun s ↦ s ^ 2 * (f (u s) * deriv u s)) 0 :=
    (analyticAt_id.pow 2).mul hFu
  rw [n77_P, n77_P, n77_tcoef_congr e1, n77_tcoef_lin hX2 analyticAt_const,
    show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
  have e2 : (fun s ↦ s ^ 2 * (f (u s) * deriv u s)) = fun s ↦ s * (fun s ↦ s * (f (u s) *
      deriv u s)) s := by funext s; ring
  rw [e2, n77_tcoef_X_mul hX1, n77_tcoef_X_mul hFu,
    ← show 2 * (j + 1) = (2 * j + 1) + 1 by ring, n77_df_succ]
  ring

/-- `u′(0)² = 1/β`; in particular `u′(0) ≠ 0`. -/
lemma n77_deriv_u_sq {β : ℂ} (h1 : deriv Ψ 0 = 0) (h2 : deriv (deriv Ψ) 0 = -β) :
    β * deriv u 0 ^ 2 = 1 := by
  have hd := (n77_dPsi_u hΨ hu hu0 hΨu).deriv_eq
  have hΨ1 : AnalyticAt ℂ (deriv Ψ) 0 := hΨ.deriv
  have hΨ1' : AnalyticAt ℂ (deriv Ψ) (u 0) := by rw [hu0]; exact hΨ1
  have hc : HasDerivAt (fun s ↦ deriv Ψ (u s) * deriv u s)
      (deriv (deriv Ψ) (u 0) * deriv u 0 * deriv u 0 + deriv Ψ (u 0) * deriv (deriv u) 0) 0 :=
    (hΨ1'.differentiableAt.hasDerivAt.comp 0 hu.differentiableAt.hasDerivAt).mul
      hu.deriv.differentiableAt.hasDerivAt
  rw [hc.deriv, hu0, h1, h2, deriv_neg'] at hd
  beta_reduce at hd
  linear_combination -hd

end Morse

/-- **The formal Gaussian integral in the Morse coordinate**: `M_j(f) = u′(0)⁻¹P_j(f)`. -/
theorem n77_M_eq_P {Ψ u : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (h0 : Ψ 0 = 0)
    (h1 : deriv Ψ 0 = 0) (h2 : deriv (deriv Ψ) 0 = -β) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
    (hΨu : ∀ᶠ s in 𝓝 0, Ψ (u s) = -s ^ 2 / 2) (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    n77_M Ψ β j f = (deriv u 0)⁻¹ * n77_P u j f := by
  have hsq := n77_deriv_u_sq hΨ hu hu0 hΨu h1 h2
  have hβ : β ≠ 0 := by rintro rfl; simp at hsq
  have hu1 : deriv u 0 ≠ 0 := by rintro h; rw [h] at hsq; simp at hsq
  have h2' : deriv (deriv Ψ) 0 ≠ 0 := by rw [h2]; exact neg_ne_zero.2 hβ
  set c := (deriv u 0)⁻¹
  set Δ : ℕ → (ℂ → ℂ) → ℂ := fun j f ↦ n77_M Ψ β j f - c * n77_P u j f
  have hcongr : ∀ j f g, f =ᶠ[𝓝 0] g → Δ j f = Δ j g := by
    intro j f g h
    simp only [Δ, n77_P_congr hu hu0 h]
    congr 1
    simp only [n77_M, n77_MS]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    refine n77_G_congr ?_ _
    filter_upwards [h] with x hx; rw [hx]
  have hlin : ∀ j f g, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → ∀ a b : ℂ,
      Δ j (fun x ↦ a * f x + b * g x) = a * Δ j f + b * Δ j g := by
    intro j f g hf hg a b
    simp only [Δ, n77_P_lin hu hu0 hf hg]
    have hc := analyticAt_chi (β := β) hΨ
    have hM : n77_M Ψ β j (fun x ↦ a * f x + b * g x) = a * n77_M Ψ β j f + b * n77_M Ψ β j g := by
      simp only [n77_M, n77_MS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have e : (fun v ↦ chi Ψ β v ^ l * (a * f v + b * g v)) = fun v ↦
          a * (chi Ψ β v ^ l * f v) + b * (chi Ψ β v ^ l * g v) := by funext v; ring
      rw [e, n77_G_lin (by fun_prop) (by fun_prop)]; ring
    rw [hM]; ring
  have hibp0 : ∀ f, AnalyticAt ℂ f 0 → Δ 0 (fun x ↦ deriv Ψ x * f x) = 0 := by
    intro f hf
    simp only [Δ, n77_M_ibp0 hΨ h0 h1 h2 hf, n77_P_ibp0 hΨ hu hu0 hΨu hf]; ring
  have hibp : ∀ j f, AnalyticAt ℂ f 0 → Δ (j + 1) (fun x ↦ deriv Ψ x * f x) = -Δ j (deriv f) := by
    intro j f hf
    simp only [Δ, n77_M_ibp hΨ h0 h1 h2 hβ j hf, n77_P_ibp hΨ hu hu0 hΨu j hf]; ring
  have hD : ∀ j f, AnalyticAt ℂ f 0 →
      Δ (j + 1) (fun x ↦ Ψ x * f x) = -((j : ℂ) + 1 / 2) * Δ j f := by
    intro j f hf
    simp only [Δ, n77_M_D hΨ h0 h1 h2 hβ j hf, n77_P_D hΨ hu hu0 hΨu j hf]; ring
  have hN : Δ 0 (fun _ ↦ 1) = 0 := by
    simp only [Δ, n77_M_norm hΨ, n77_P, mul_zero, one_mul, n77_tcoef_zero, c]
    simp [hu1]
  have := n77_unique hΨ h0 h1 h2' hcongr hlin hibp0 hibp hD hN j f hf
  simp only [Δ] at this
  linear_combination this

/-! ### `lapCoef` -/

lemma n77_lapCoef_eq (Ψ : ℂ → ℂ) (β : ℂ) (𝔞 : ℕ → ℂ → ℂ) (j : ℕ) :
    lapCoef Ψ β 𝔞 j = ∑ k ∈ Finset.range (j + 1), n77_MS Ψ β (2 * j + 1) (j - k) (𝔞 k) := by
  rw [lapCoef, lapIdx, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [n77_MS, Finset.sum_product]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl2 : l < 2 * j + 1 := Finset.mem_range.1 hl
  have hc : ∀ m, (m + k = j + l) ↔ m = j - k + l := fun m ↦ by omega
  simp only [hc]
  rw [Finset.sum_ite_eq' (Finset.range (3 * j + 1)) (j - k + l), if_pos (Finset.mem_range.2
    (by omega))]
  simp only [lapTerm, qc, n77_G]
  ring

/-- **Lemma P190's coefficients in the Morse coordinate**: if `Ψ(u(𝗌)) = −𝗌²/2` near `0`, then
`c_j = u′(0)⁻¹·Σ_{k≤j} (2(j − k) − 1)!!·[𝗌^{2(j−k)}](𝔞_k(u(𝗌))u′(𝗌))`. -/
theorem n77_lapCoef_morse {Ψ u : ℂ → ℂ} {β : ℂ} {𝔞 : ℕ → ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0)
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0) (h2 : deriv (deriv Ψ) 0 = -β) (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0 = 0) (hΨu : ∀ᶠ s in 𝓝 0, Ψ (u s) = -s ^ 2 / 2) (h𝔞 : ∀ k, AnalyticAt ℂ (𝔞 k) 0)
    (j : ℕ) :
    lapCoef Ψ β 𝔞 j = (deriv u 0)⁻¹ * ∑ k ∈ Finset.range (j + 1), n77_P u (j - k) (𝔞 k) := by
  rw [n77_lapCoef_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [n77_MS_eq hΨ h0 h1 h2 (by omega) (h𝔞 k), n77_M_eq_P hΨ h0 h1 h2 hu hu0 hΨu _ (h𝔞 k)]

end MockTheta.N77
