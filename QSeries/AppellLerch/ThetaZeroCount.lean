module

public import QSeries.AppellLerch.NegDegree
import Mathlib.Tactic

/-!
# Zero counting for theta functions of degree `n`

For `0 < ‖Q‖ < 1`: a holomorphic `F` on `ℂ ∖ {0}` with `F(Qx)·xⁿ = κ·F(x)` (a theta function of
degree `n`, which has exactly `n` zeros modulo `Q^ℤ` unless it vanishes) that vanishes at `n + 1`
points with pairwise distinct `Q`-orbits is identically zero (`eq_zero_of_theta_zeros`). This is
the consequence of Hickerson–Mortenson's Proposition 1.3 (*Hecke-type double sums, Appell–Lerch
sums, and mock theta functions, I*, Proc. LMS 109 (2014)) used in their proofs of theta function
identities such as their (1.9).

Proof: divide by `j(x/a; Q)` for each zero `a` (`exists_eq_jTheta_mul`); each division lowers the
degree by one, and a function of degree `−1` vanishes (`eq_zero_of_mul_pow_dilation`).

`orbit_ne_of_pow`: the orbit condition for points `iᶜ·sᵉ`, `c < 4`, `e < N`, `Q = s^N`.
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

open Complex

/-- The vanishing of `F` on the `Q`-orbit of a zero `a`, from `F(Qx)·xⁿ = κ·F(x)`, `κ ≠ 0`. -/
lemma eq_zero_on_orbit {Q κ : ℂ} (hQ0 : Q ≠ 0) (hκ : κ ≠ 0) {n : ℕ} {F : ℂ → ℂ}
    (hfe : ∀ x : ℂ, x ≠ 0 → F (Q * x) * x ^ n = κ * F x) {a : ℂ} (ha : a ≠ 0) (hFa : F a = 0)
    (m : ℤ) : F (Q ^ m * a) = 0 := by
  induction m using Int.induction_on with
  | zero => simpa using hFa
  | succ k ih =>
    have hx : Q ^ (k : ℤ) * a ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) ha
    have h := hfe _ hx
    rw [ih, mul_zero] at h
    rw [show Q ^ ((k : ℤ) + 1) * a = Q * (Q ^ (k : ℤ) * a) by rw [zpow_add_one₀ hQ0]; ring]
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.mp h).1 hx
  | pred k ih =>
    have hx : Q ^ (-(k : ℤ) - 1) * a ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) ha
    have h := hfe _ hx
    rw [show Q * (Q ^ (-(k : ℤ) - 1) * a) = Q ^ (-(k : ℤ)) * a by
      rw [zpow_sub_one₀ hQ0]; field_simp, ih, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hκ

/-- The inductive step: a function with `F(Qx)·xᵏ = κ·x·F(x)` and `k` zeros in distinct orbits
vanishes. -/
lemma eq_zero_of_theta_zeros_aux {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (k : ℕ) :
    ∀ (κ : ℂ) (F : ℂ → ℂ) (a : Fin k → ℂ), DifferentiableOn ℂ F {0}ᶜ →
      (∀ x : ℂ, x ≠ 0 → F (Q * x) * x ^ k = κ * x * F x) → (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ m : ℤ, a i ≠ Q ^ m * a j) → (∀ i, F (a i) = 0) →
      ∀ x : ℂ, x ≠ 0 → F x = 0 := by
  induction k with
  | zero =>
    intro κ F a hF hfe _ _ _ x hx
    refine eq_zero_of_mul_pow_dilation hQ0 hQ (n := 1) le_rfl hF (κ := κ) (fun y hy ↦ ?_) hx
    have := hfe y hy
    simpa using this
  | succ k ih =>
    intro κ F a hF hfe ha hd hz x hx
    rcases eq_or_ne κ 0 with rfl | hκ
    · have h := hfe (x / Q) (div_ne_zero hx hQ0)
      rw [mul_div_cancel₀ x hQ0, zero_mul, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (div_ne_zero hx hQ0))
    set a₀ := a 0 with ha₀
    have ha0 : a₀ ≠ 0 := ha 0
    have hfe' : ∀ y : ℂ, y ≠ 0 → F (Q * y) * y ^ (k + 1) = (κ * y) * F y := fun y hy ↦ by
      rw [hfe y hy]
    have horb : ∀ m : ℤ, F (Q ^ m / a₀⁻¹) = 0 := fun m ↦ by
      rw [div_inv_eq_mul]
      -- the orbit argument for the degree `k + 1 - 1` form
      have hfe2 : ∀ y : ℂ, y ≠ 0 → F (Q * y) * y ^ k = κ * F y := fun y hy ↦ by
        have h := hfe y hy
        have hy' : y ≠ 0 := hy
        apply mul_left_cancel₀ hy'
        rw [show y * (F (Q * y) * y ^ k) = F (Q * y) * y ^ (k + 1) by ring, h]; ring
      exact eq_zero_on_orbit hQ0 hκ hfe2 ha0 (hz 0) m
    obtain ⟨G, hG, hFG⟩ := exists_eq_jTheta_mul hQ0 hQ hF (inv_ne_zero ha0) horb
    -- the functional equation of `G`, first off the orbit of `a₀`
    set c : ℂ := -κ / a₀ with hc
    have hGfe : ∀ y : ℂ, y ≠ 0 → G (Q * y) * y ^ k = c * y * G y := by
      intro y hy
      refine eq_of_eq_off_countable (countable_zpow_div Q (inv_ne_zero ha0))
        (f := fun y ↦ G (Q * y) * y ^ k) (g := fun y ↦ c * y * G y) ?_ ?_ (fun y hy hyS ↦ ?_) hy
      · refine ContinuousOn.mul ?_ (continuousOn_id.pow k)
        refine hG.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun y hy ↦ ?_
        exact mul_ne_zero hQ0 hy
      · exact (continuousOn_const.mul continuousOn_id).mul hG.continuousOn
      · have hj : jTheta Q (a₀⁻¹ * y) ≠ 0 := fun h ↦
          hyS ((jTheta_eq_zero_iff hQ0 hQ (mul_ne_zero (inv_ne_zero ha0) hy)).mp h)
        have h1 := hFG (Q * y) (mul_ne_zero hQ0 hy)
        have h2 := hFG y hy
        have h3 := hfe y hy
        rw [h1, h2, show a₀⁻¹ * (Q * y) = Q * (a₀⁻¹ * y) by ring,
          jTheta_mul_q hQ0 hQ (mul_ne_zero (inv_ne_zero ha0) hy)] at h3
        have hy0 : y ≠ 0 := hy
        set J := jTheta Q (a₀⁻¹ * y)
        have h3' : -(a₀ * J * G (Q * y) * y ^ k) = κ * y * (J * G y) := by
          rw [← h3]; field_simp; ring
        have hi : a₀⁻¹ * a₀ = 1 := inv_mul_cancel₀ ha0
        change G (Q * y) * y ^ k = c * y * G y
        apply mul_left_cancel₀ hj
        rw [hc, div_eq_mul_inv]
        linear_combination (-a₀⁻¹) * h3' + (-(J * G (Q * y) * y ^ k)) * hi
    have hGz : ∀ i : Fin k, G (a i.succ) = 0 := by
      intro i
      have h := hFG (a i.succ) (ha _)
      rw [hz] at h
      have hj : jTheta Q (a₀⁻¹ * a i.succ) ≠ 0 := by
        intro hj
        obtain ⟨m, hm⟩ := (jTheta_eq_zero_iff hQ0 hQ (mul_ne_zero (inv_ne_zero ha0) (ha _))).mp hj
        refine hd i.succ 0 (Fin.succ_ne_zero i) m ?_
        rw [← hm, ← ha₀]; field_simp
      exact (mul_eq_zero.mp h.symm).resolve_left hj
    have hG0 := ih c G (fun i ↦ a i.succ) hG hGfe (fun i ↦ ha _)
      (fun i j hij m ↦ hd _ _ (fun h ↦ hij (Fin.succ_injective _ h)) m) hGz x hx
    rw [hFG x hx, hG0, mul_zero]

/-- **Zero counting** (Hickerson–Mortenson, Proposition 1.3): a holomorphic `F` on `ℂ ∖ {0}`
with `F(Qx)·xⁿ = κ·F(x)` (`0 < ‖Q‖ < 1`) vanishing at `n + 1` nonzero points `aᵢ` in pairwise
distinct `Q`-orbits is identically zero. -/
theorem eq_zero_of_theta_zeros {Q κ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {n : ℕ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {0}ᶜ) (hfe : ∀ x : ℂ, x ≠ 0 → F (Q * x) * x ^ n = κ * F x)
    (a : Fin (n + 1) → ℂ) (ha : ∀ i, a i ≠ 0) (hd : ∀ i j, i ≠ j → ∀ m : ℤ, a i ≠ Q ^ m * a j)
    (hz : ∀ i, F (a i) = 0) {x : ℂ} (hx : x ≠ 0) : F x = 0 :=
  eq_zero_of_theta_zeros_aux hQ0 hQ (n + 1) κ F a hF
    (fun y hy ↦ by rw [pow_succ, ← mul_assoc, hfe y hy]; ring) ha hd hz x hx

/-- `iᶜ = iᶜ'` for `c, c' < 4` forces `c = c'`. -/
lemma I_pow_inj {c c' : ℕ} (hc : c < 4) (hc' : c' < 4) (h : I ^ c = I ^ c') : c = c' := by
  interval_cases c <;> interval_cases c' <;> simp_all [pow_succ, Complex.ext_iff] <;> norm_num at h

/-- **Distinct orbits of the points `iᶜsᵉ`**: for `0 < ‖s‖ < 1`, `c, c' < 4`, `e, e' < N` and
`(c, e) ≠ (c', e')`, the point `iᶜsᵉ` is not in the `s^N`-orbit of `iᶜ'sᵉ'`. -/
theorem orbit_ne_of_pow {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {N c c' e e' : ℕ} (hc : c < 4)
    (hc' : c' < 4) (he : e < N) (he' : e' < N) (hne : c ≠ c' ∨ e ≠ e') (m : ℤ) :
    I ^ c * s ^ e ≠ (s ^ N) ^ m * (I ^ c' * s ^ e') := by
  intro h
  have hn := congrArg norm h
  simp only [norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_zpow] at hn
  have hr0 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hinj := zpow_right_injective₀ hr0 hs.ne
  have hee : (e : ℤ) = N * m + e' := by
    apply hinj
    simp only
    rw [zpow_add₀ hr0.ne', zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, hn]
  have hm : m = 0 := by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · nlinarith
    · exact hm
    · nlinarith
  subst hm
  have hee' : e = e' := by omega
  subst hee'
  simp only [zpow_zero, one_mul] at h
  have := I_pow_inj hc hc' (mul_right_cancel₀ (pow_ne_zero e hs0) h)
  rcases hne with h' | h'
  · exact h' this
  · exact h' rfl

end

end QSeries.AppellLerch
