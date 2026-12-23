module

public import QSeries.Modular.ThetaResidue
import Mathlib.Tactic

/-!
# Products of two residue-class theta series are modular forms of weight 1 on `Γ(N)`

For even `K₁, K₂ > 0` with `2K₁ ∣ N`, `2K₂ ∣ N`, the product
`P(τ) = θ_{K₁,ν}(τ) θ_{K₂,μ}(τ)` (`thetaPair`) of two theta series of residue classes
(`thetaRes`) satisfies `P(γτ) = (cτ + d) P(τ)` for every `γ ∈ Γ(N)` (`thetaPair_Gamma`); this is
Schoeneberg's theorem for the diagonal binary lattice `K₁m² /2 + K₂s²/2` (with the theta series
of its cosets), in weight 1, on `Γ(N)`. `thetaPairMF` packages `P` as a Mathlib
`ModularForm (Gamma N) 1`.

The proof follows the plan of `ThetaCongruence.lean`, with the explicit Gauss-sum multiplier of
`thetaRes_moebius` in place of the eighth roots of unity:

* for `c > 0` the multiplier is `(−iw/(K₁c))^{1/2}(−iw/(K₂c))^{1/2} g(aK₁, c) g(aK₂, c)`,
  `w = cτ + d` (`thetaPair_pos`); for `(1 0; m 1)`, `N ∣ m > 0`, it is `w` by
  `g(1, 2A) = (1 + i)√A` (`sqrt_prod_gauss`);
* for general `c > 0`, left multiplication by `(1 0; Nk 1)` and Dirichlet's theorem make
  `c = Np` with a prime `p > N`; then `g(aKᵢ, Np) = (a/p) g(Kᵢ, Np)` (`gaussQ_twist_scale`) and
  `(a/p)² = 1`;
* `c < 0` by inversion, `c = 0` since then `γ = T^{Nb}` (`thetaRes_add_int`).

Holomorphy at the cusps: `‖θ_{K,ν}(γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2}` for `Im τ ≥ K`
(`norm_thetaChar_scaled_le`), so `P ∣[1] γ` is bounded at `i∞` for every `γ ∈ SL(2, ℤ)`.
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups ModularForm Manifold
open UpperHalfPlane hiding I

noncomputable section

namespace QSeries.Modular

/-- `P(τ) = θ_{K₁,ν}(τ) θ_{K₂,μ}(τ)`. -/
def thetaPair (K₁ K₂ : ℕ) (ν μ : ℤ) (τ : ℂ) : ℂ := thetaRes K₁ ν τ * thetaRes K₂ μ τ

/-- The weight-1 law `P(γτ) = (cτ + d) P(τ)`. -/
def PairLaw (P : ℂ → ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ τ : ℍ, P ((γ • τ : ℍ) : ℂ) = dnm γ τ * P τ

lemma PairLaw.mul {P : ℂ → ℂ} {g h : SL(2, ℤ)} (hg : PairLaw P g) (hh : PairLaw P h) :
    PairLaw P (g * h) := fun τ ↦ by
  rw [mul_smul, hg, hh, dnm_mul]; ring

lemma dnm_one (τ : ℂ) : dnm (1 : SL(2, ℤ)) τ = 1 := by simp [dnm]

lemma PairLaw.inv {P : ℂ → ℂ} {g : SL(2, ℤ)} (hg : PairLaw P g) : PairLaw P g⁻¹ := fun τ ↦ by
  have h1 := hg (g⁻¹ • τ)
  rw [smul_inv_smul] at h1
  have h2 := dnm_mul g g⁻¹ τ
  rw [mul_inv_cancel, dnm_one] at h2
  linear_combination (-dnm g⁻¹ τ) * h1 + P ((g⁻¹ • τ : ℍ) : ℂ) * h2

lemma PairLaw.one (P : ℂ → ℂ) : PairLaw P 1 := fun τ ↦ by simp [dnm_one]

/-! ## Square roots and Gauss sums -/

lemma cpow_half_ofReal_mul {r : ℝ} (hr : 0 < r) (u : ℂ) :
    ((r : ℂ) * u) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * u ^ (1 / 2 : ℂ) := by
  rw [mul_cpow ?_ _, Real.sqrt_eq_rpow, ofReal_cpow hr.le]
  · push_cast; rfl
  · rw [arg_ofReal_of_nonneg hr.le, zero_add]
    exact arg_mem_Ioc u

lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact cpow_nat_inv_pow _ two_ne_zero

/-- **The multiplier of `(1 0; c 1)` is `w`**: for `c = 2K₁A₁ = 2K₂A₂ > 0`,
`(−iw/(K₁c))^{1/2}(−iw/(K₂c))^{1/2} g(K₁, c) g(K₂, c) = w`. -/
lemma sqrt_prod_gauss {K₁ K₂ A₁ A₂ c : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h₁ : c = K₁ * (2 * A₁)) (h₂ : c = K₂ * (2 * A₂)) (hc : 0 < c) (w : ℂ) :
    (-I * (w / (K₁ * c))) ^ (1 / 2 : ℂ) * (-I * (w / (K₂ * c))) ^ (1 / 2 : ℂ) *
      (gaussQ (1 * K₁) c * gaussQ (1 * K₂) c) = w := by
  have hA₁ : 0 < A₁ := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at h₁; omega
  have hA₂ : 0 < A₂ := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at h₂; omega
  have g₁ : gaussQ (1 * K₁) c = K₁ * ((1 + I) * (Real.sqrt A₁ : ℂ)) := by
    rw [h₁, gaussQ_mul_scale 1 K₁ ⟨A₁, by ring⟩, gaussQ_one_two_mul hA₁]
  have g₂ : gaussQ (1 * K₂) c = K₂ * ((1 + I) * (Real.sqrt A₂ : ℂ)) := by
    rw [h₂, gaussQ_mul_scale 1 K₂ ⟨A₂, by ring⟩, gaussQ_one_two_mul hA₂]
  have hr₁ : (0 : ℝ) < 1 / (K₁ * c) := by positivity
  have hr₂ : (0 : ℝ) < 1 / (K₂ * c) := by positivity
  have e₁ : -I * (w / (K₁ * c)) = (((1 / (K₁ * c) : ℝ)) : ℂ) * (-I * w) := by
    push_cast; ring
  have e₂ : -I * (w / (K₂ * c)) = (((1 / (K₂ * c) : ℝ)) : ℂ) * (-I * w) := by
    push_cast; ring
  rw [e₁, e₂, cpow_half_ofReal_mul hr₁, cpow_half_ofReal_mul hr₂, g₁, g₂]
  set X : ℝ := Real.sqrt (1 / (K₁ * c)) * Real.sqrt (1 / (K₂ * c)) * K₁ * K₂ *
    Real.sqrt A₁ * Real.sqrt A₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = 1 / 4 := by
    rw [hX, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr₁.le,
      Real.sq_sqrt hr₂.le, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hc₁ : (c : ℝ) = K₁ * (2 * A₁) := by exact_mod_cast h₁
    have hc₂ : (c : ℝ) = K₂ * (2 * A₂) := by exact_mod_cast h₂
    have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hK₁' : (K₁ : ℝ) ≠ 0 := by exact_mod_cast hK₁.ne'
    have hK₂' : (K₂ : ℝ) ≠ 0 := by exact_mod_cast hK₂.ne'
    field_simp
    nlinarith [hc₁, hc₂]
  have hXv : X = 1 / 2 := by nlinarith [hX0, hX2]
  have hsq := cpow_half_sq (-I * w)
  have key : ((Real.sqrt (1 / (K₁ * c)) : ℝ) : ℂ) * (-I * w) ^ (1 / 2 : ℂ) *
      ((Real.sqrt (1 / (K₂ * c)) : ℝ) * (-I * w) ^ (1 / 2 : ℂ)) *
      (K₁ * ((1 + I) * (Real.sqrt A₁ : ℂ)) * (K₂ * ((1 + I) * (Real.sqrt A₂ : ℂ)))) =
      (X : ℂ) * ((-I * w) ^ (1 / 2 : ℂ)) ^ 2 * (1 + I) ^ 2 := by
    rw [hX]; push_cast; ring
  rw [key, hsq, hXv]
  push_cast
  linear_combination (-(w + I * w / 2)) * I_sq

/-- `g(aK, Np) = (a/p) g(K, Np)` for `a ≡ 1 mod N`, `K` even, `2K ∣ N`, `p > N` prime. -/
lemma gaussQ_twist_scale {N K p : ℕ} [Fact p.Prime] (hN : 0 < N) (hK : 0 < K) (hKe : Even K)
    (hKN : 2 * K ∣ N) (hNp : N < p) {a : ℤ} (ha : (N : ℤ) ∣ a - 1) (hpa : (a : ZMod p) ≠ 0) :
    gaussQ (a * K) (N * p) = (quadraticChar (ZMod p) a : ℂ) * gaussQ (1 * K) (N * p) := by
  obtain ⟨j, hj⟩ := hKN
  obtain ⟨k', hk'⟩ := hKe
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hj; omega
  have hNp' : N * p = K * (2 * j * p) := by rw [hj]; ring
  have hev : Even (2 * j * p) := ⟨j * p, by ring⟩
  rw [hNp', gaussQ_mul_scale a K hev, gaussQ_mul_scale 1 K hev]
  obtain ⟨s, hs⟩ := ha
  have hA : Even (2 * j) := ⟨j, by ring⟩
  have hAp : 2 * j < p := by
    have : 2 * j ≤ N := by rw [hj]; nlinarith
    omega
  have ha' : ∃ t, a = 1 + 2 * ((2 * j : ℕ) : ℤ) * t := by
    refine ⟨k' * s, ?_⟩
    rw [hj, hk'] at hs
    push_cast at hs ⊢
    linear_combination hs
  rw [gaussQ_twist hA (by omega) hAp ha' hpa]
  ring

/-! ## The law on `Γ(N)` -/

lemma dvd_of_two_mul_dvd {K N : ℕ} (h : 2 * K ∣ N) {x : ℤ} (hx : (N : ℤ) ∣ x) :
    (2 * K : ℤ) ∣ x := by
  have h2 : ((2 * K : ℕ) : ℤ) ∣ N := Int.natCast_dvd_natCast.2 h
  push_cast at h2
  exact h2.trans hx

/-- **The multiplier for `c > 0`** through Gauss sums. -/
lemma thetaPair_pos {N K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hN₁ : 2 * K₁ ∣ N)
    (hN₂ : 2 * K₂ ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) (hc : 0 < γ 1 0)
    (ν μ : ℤ) (τ : ℍ) :
    thetaPair K₁ K₂ ν μ ((γ • τ : ℍ) : ℂ) =
      (-I * (dnm γ τ / (K₁ * (γ 1 0).toNat))) ^ (1 / 2 : ℂ) *
        (-I * (dnm γ τ / (K₂ * (γ 1 0).toNat))) ^ (1 / 2 : ℂ) *
        (gaussQ (γ 0 0 * K₁) (γ 1 0).toNat * gaussQ (γ 0 0 * K₂) (γ 1 0).toNat) *
        thetaPair K₁ K₂ ν μ τ := by
  obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
  set C := (γ 1 0).toNat with hCdef
  have hC' : (C : ℤ) = γ 1 0 := Int.toNat_of_nonneg hc.le
  have hCpos : 0 < C := by omega
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (C : ℤ) = 1 := by rw [hC']; exact det_entries γ
  have hdn : dnm γ τ = (C : ℂ) * τ + (γ 1 1 : ℂ) := by rw [dnm, ← hC']; push_cast; rfl
  have hsm : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((C : ℂ) * τ + (γ 1 1 : ℂ)) := by
    rw [coe_smul_eq, hdn]
  have hNC : (N : ℤ) ∣ (C : ℤ) := ⟨z, by rw [hC', hC]⟩
  have hNb : (N : ℤ) ∣ γ 0 1 := ⟨y, hB⟩
  have hNa : (N : ℤ) ∣ γ 0 0 - 1 := ⟨x, by rw [hA]; ring⟩
  have hNd : (N : ℤ) ∣ γ 1 1 - 1 := ⟨w, by rw [hD]; ring⟩
  have hK : ∀ K : ℕ, 2 * K ∣ N → 2 * K ∣ C ∧ (2 * K : ℤ) ∣ γ 0 1 ∧ (K : ℤ) ∣ γ 0 0 - 1 ∧
      (K : ℤ) ∣ γ 1 1 - 1 := by
    intro K hKN
    have h2 : ((2 * K : ℕ) : ℤ) ∣ N := Int.natCast_dvd_natCast.2 hKN
    have h2' : (2 * K : ℤ) ∣ N := by push_cast at h2; exact h2
    have h1 : (K : ℤ) ∣ N := (dvd_mul_left _ _).trans h2'
    exact ⟨Int.natCast_dvd_natCast.1 (h2.trans hNC), h2'.trans hNb, h1.trans hNa, h1.trans hNd⟩
  obtain ⟨c₁, b₁, a₁, d₁⟩ := hK K₁ hN₁
  obtain ⟨c₂, b₂, a₂, d₂⟩ := hK K₂ hN₂
  rw [thetaPair, thetaPair, hsm, thetaRes_moebius hK₁ ν hdet hCpos c₁ b₁ a₁ d₁ τ.im_pos,
    thetaRes_moebius hK₂ μ hdet hCpos c₂ b₂ a₂ d₂ τ.im_pos, hdn]
  ring

/-- The law for `(1 0; m 1)`, `N ∣ m`. -/
lemma thetaPair_lower {N K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hN₁ : 2 * K₁ ∣ N)
    (hN₂ : 2 * K₂ ∣ N) (ν μ : ℤ) {m : ℤ} (hm : (N : ℤ) ∣ m) :
    PairLaw (thetaPair K₁ K₂ ν μ) (lowerSL m) := by
  have pos : ∀ m : ℤ, (N : ℤ) ∣ m → 0 < m → PairLaw (thetaPair K₁ K₂ ν μ) (lowerSL m) := by
    intro m hm hm0 τ
    obtain ⟨L00, -, L10, L11⟩ := lowerSL_apply m
    have hc : 0 < (lowerSL m) 1 0 := by rw [L10]; exact hm0
    rw [thetaPair_pos hK₁ hK₂ hN₁ hN₂ (lowerSL_mem hm) hc, L00, L10]
    have hmN : N ∣ m.toNat :=
      Int.natCast_dvd_natCast.1 (by rw [Int.toNat_of_nonneg hm0.le]; exact hm)
    obtain ⟨A₁, hA₁⟩ := hN₁.trans hmN
    obtain ⟨A₂, hA₂⟩ := hN₂.trans hmN
    rw [sqrt_prod_gauss hK₁ hK₂ (A₁ := A₁) (A₂ := A₂) (by rw [hA₁]; ring) (by rw [hA₂]; ring)
      (by omega)]
  rcases lt_trichotomy m 0 with h | rfl | h
  · have := (pos (-m) (dvd_neg.2 hm) (by omega)).inv
    rwa [lowerSL_inv, neg_neg] at this
  · rw [lowerSL_zero]; exact PairLaw.one _
  · exact pos m hm h

/-- **Schoeneberg's theorem for two residue-class theta series, weight 1, on `Γ(N)`**: for even
`K₁, K₂ > 0` with `2K₁ ∣ N`, `2K₂ ∣ N`, `θ_{K₁,ν}θ_{K₂,μ}(γτ) = (cτ + d) θ_{K₁,ν}θ_{K₂,μ}(τ)`
for every `γ ∈ Γ(N)`. -/
theorem thetaPair_Gamma {N K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (he₁ : Even K₁)
    (he₂ : Even K₂) (hN₁ : 2 * K₁ ∣ N) (hN₂ : 2 * K₂ ∣ N) (hN : 0 < N) (ν μ : ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) : PairLaw (thetaPair K₁ K₂ ν μ) γ := by
  set P := thetaPair K₁ K₂ ν μ with hP
  have hN4 : 4 ∣ N := by
    obtain ⟨k, hk⟩ := he₁
    exact (show 4 ∣ 2 * K₁ from ⟨k, by omega⟩).trans hN₁
  have hpos : ∀ g ∈ CongruenceSubgroup.Gamma N, 0 < g 1 0 → PairLaw P g := by
    intro g hg hc
    obtain ⟨x0, y0, z0, w0, hA, hB, hC, hD⟩ := exists_Gamma_entries hg
    have hz0 : 0 < z0 := by
      rw [hC] at hc
      exact pos_of_mul_pos_right hc (by positivity)
    have hcop : IsCoprime (g 0 0) z0 := by
      have hdet := det_entries g
      rw [hC] at hdet
      exact ⟨g 1 1, -(g 0 1 * N), by linear_combination hdet⟩
    have ha0 : g 0 0 ≠ 0 := by
      intro h0
      rw [h0] at hA
      have : (N : ℤ) * x0 = -1 := by linarith
      have h1 : (N : ℤ) ∣ 1 := ⟨-x0, by linarith⟩
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    set q := (g 0 0).natAbs with hq_def
    have hq : 0 < q := Int.natAbs_pos.2 ha0
    have : NeZero q := ⟨hq.ne'⟩
    have hunit : IsUnit ((z0.natAbs : ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Int.isCoprime_iff_gcd_eq_one.1 hcop.symm
    obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
    have := Fact.mk hp
    have hdvd : g 0 0 ∣ (p : ℤ) - z0 := by
      have h1 : ((z0 : ℤ) : ZMod q) = ((p : ℤ) : ZMod q) := by
        rw [Int.cast_natCast, hpmod, ← Int.cast_natCast, Int.natAbs_of_nonneg hz0.le]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
      exact Int.natAbs_dvd.1 h1
    obtain ⟨k, hk⟩ := hdvd
    set g' := lowerSL (N * k) * g with hg'_def
    obtain ⟨g00, -, g10, -⟩ := lowerSL_mul_apply (N * k) g
    have hc' : g' 1 0 = N * p := by
      rw [g10, hC]; linear_combination -(N : ℤ) * hk
    have hg' : g' ∈ CongruenceSubgroup.Gamma N := mul_mem (lowerSL_mem ⟨k, rfl⟩) hg
    have hg_eq : g = lowerSL (-(N * k)) * g' := by
      rw [hg'_def, ← mul_assoc, lowerSL_add, neg_add_cancel, lowerSL_zero, one_mul]
    rw [hg_eq]
    refine (thetaPair_lower hK₁ hK₂ hN₁ hN₂ ν μ ⟨-k, by ring⟩).mul fun τ ↦ ?_
    have hcp : 0 < g' 1 0 := by rw [hc']; have := hp.pos; positivity
    have hpa : ((g 0 0 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hdet' := det_entries g'
      rw [g00, hc'] at hdet'
      have : (p : ℤ) ∣ 1 := by
        rw [← hdet']
        exact dvd_sub (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      have := Int.eq_one_of_dvd_one (by positivity) this
      have := hp.one_lt
      omega
    have hNa : (N : ℤ) ∣ g 0 0 - 1 := ⟨x0, by rw [hA]; ring⟩
    have hct : (g' 1 0).toNat = N * p := by rw [hc']; exact_mod_cast rfl
    rw [thetaPair_pos hK₁ hK₂ hN₁ hN₂ hg' hcp, g00, hct,
      gaussQ_twist_scale hN hK₁ he₁ hN₁ hpgt hNa hpa,
      gaussQ_twist_scale hN hK₂ he₂ hN₂ hpgt hNa hpa]
    have hχ : ((quadraticChar (ZMod p) (g 0 0) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one hpa
    obtain ⟨A₁, hA₁⟩ := hN₁
    obtain ⟨A₂, hA₂⟩ := hN₂
    have key := sqrt_prod_gauss hK₁ hK₂ (A₁ := A₁ * p) (A₂ := A₂ * p) (c := N * p)
      (by rw [hA₁]; ring) (by rw [hA₂]; ring) (by have := hp.pos; positivity) (dnm g' τ)
    calc _ = ((quadraticChar (ZMod p) (g 0 0) : ℤ) : ℂ) ^ 2 *
          ((-I * (dnm g' τ / (K₁ * ((N * p : ℕ) : ℂ)))) ^ (1 / 2 : ℂ) *
            (-I * (dnm g' τ / (K₂ * ((N * p : ℕ) : ℂ)))) ^ (1 / 2 : ℂ) *
            (gaussQ (1 * K₁) (N * p) * gaussQ (1 * K₂) (N * p))) * P τ := by
          push_cast; ring
      _ = _ := by rw [hχ, key, one_mul]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hinv : γ⁻¹ ∈ CongruenceSubgroup.Gamma N := inv_mem hγ
    have hc' : 0 < γ⁻¹ 1 0 := by rw [(inv_entries γ).2.2.1]; omega
    have h1 := (hpos _ hinv hc').inv
    rwa [inv_inv] at h1
  · obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
    have hdet := det_entries γ
    rw [hc, mul_zero, sub_zero] at hdet
    have ha : γ 0 0 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
      · exact h
      · exfalso
        rw [hA] at h
        obtain ⟨t, ht⟩ := hN4
        have h' : (4 : ℤ) * (t * x) = -2 := by rw [ht] at h; push_cast at h; linarith
        omega
    have hd : γ 1 1 = 1 := by rw [ha, one_mul] at hdet; exact hdet
    intro τ
    have hγT : γ = ModularGroup.T ^ (N * y) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hd, hc, hB]
    rw [hγT, UpperHalfPlane.modular_T_zpow_smul, coe_vadd, dnm]
    simp only [ModularGroup.coe_T_zpow]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_zero, zero_mul, Int.cast_one,
      zero_add, one_mul]
    rw [hP, thetaPair, thetaPair, show ((((N * y : ℤ) : ℝ) : ℂ) + (τ : ℂ)) = (τ : ℂ) + (N * y : ℤ)
      by push_cast; ring, thetaRes_add_int hK₁ ν _ (dvd_of_two_mul_dvd hN₁ ⟨y, rfl⟩),
      thetaRes_add_int hK₂ μ _ (dvd_of_two_mul_dvd hN₂ ⟨y, rfl⟩)]
  · exact hpos γ hγ hc

/-! ## The modular form -/

lemma differentiableAt_thetaPair {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ν μ : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) : DifferentiableAt ℂ (thetaPair K₁ K₂ ν μ) τ :=
  (differentiableAt_thetaRes hK₁ ν hτ).mul (differentiableAt_thetaRes hK₂ μ hτ)

/-- `‖θ_{K,ν}(γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2}` for `Im τ ≥ K`. -/
lemma norm_thetaRes_smul_le {K : ℕ} (hK : 0 < K) (ν : ℤ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hτ : (K : ℝ) ≤ τ.im) :
    ‖thetaRes K ν ((γ • τ : ℍ) : ℂ)‖ ≤ Real.exp 6 * Real.sqrt ‖dnm γ τ‖ := by
  rw [thetaRes_eq_thetaChar hK, norm_mul, norm_cexp_pi_I_real, one_mul, Real.sqrt_eq_rpow]
  exact norm_thetaChar_scaled_le hK _ _ γ τ hτ

/-- `θ_{K₁,ν}θ_{K₂,μ}` as a modular form of weight 1 on `Γ(N)`. -/
def thetaPairMF (N K₁ K₂ : ℕ) [NeZero N] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (he₁ : Even K₁)
    (he₂ : Even K₂) (hN₁ : 2 * K₁ ∣ N) (hN₂ : 2 * K₂ ∣ N) (ν μ : ℤ) :
    ModularForm (CongruenceSubgroup.Gamma N) 1 where
  toFun τ := thetaPair K₁ K₂ ν μ τ
  slash_action_eq' γ hγ := by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.1 hγ
    ext τ
    change ((fun τ : ℍ ↦ thetaPair K₁ K₂ ν μ τ) ∣[(1 : ℤ)] γ') τ = _
    rw [ModularForm.SL_slash_apply,
      thetaPair_Gamma hK₁ hK₂ he₁ he₂ hN₁ hN₂ (Nat.pos_of_ne_zero (NeZero.ne N)) ν μ hγ' τ]
    have hd : UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) τ = dnm γ' τ := by
      simp [UpperHalfPlane.denom, dnm]
    rw [hd, zpow_neg_one]
    field_simp [dnm_ne_zero γ' τ]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z ↦ thetaPair K₁ K₂ ν μ z) ?_ ?_
    · intro z hz
      exact (differentiableAt_thetaPair hK₁ hK₂ ν μ hz).differentiableWithinAt
    · intro z hz
      simp [Function.comp, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc)]
    intro γ _
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨Real.exp 6 * Real.exp 6, K₁ + K₂, fun τ hτ ↦ ?_⟩
    change ‖((fun τ : ℍ ↦ thetaPair K₁ K₂ ν μ τ) ∣[(1 : ℤ)] γ) τ‖ ≤ _
    rw [ModularForm.SL_slash_apply]
    have hd : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ = dnm γ τ := by
      simp [UpperHalfPlane.denom, dnm]
    have hK₁0 : (0 : ℝ) ≤ K₁ := by positivity
    have hK₂0 : (0 : ℝ) ≤ K₂ := by positivity
    have hτ' : (K₁ : ℝ) + K₂ ≤ τ.im := by exact_mod_cast hτ
    have h1 := norm_thetaRes_smul_le hK₁ ν γ τ (by linarith)
    have h2 := norm_thetaRes_smul_le hK₂ μ γ τ (by linarith)
    have hn : 0 < ‖dnm γ τ‖ := norm_pos_iff.2 (dnm_ne_zero γ τ)
    rw [hd, zpow_neg_one, norm_mul, norm_inv, thetaPair, norm_mul]
    calc ‖thetaRes K₁ ν ((γ • τ : ℍ) : ℂ)‖ * ‖thetaRes K₂ μ ((γ • τ : ℍ) : ℂ)‖ * ‖dnm γ τ‖⁻¹ ≤
        (Real.exp 6 * Real.sqrt ‖dnm γ τ‖) * (Real.exp 6 * Real.sqrt ‖dnm γ τ‖) * ‖dnm γ τ‖⁻¹ := by
          gcongr
      _ = Real.exp 6 * Real.exp 6 := by
          rw [show Real.exp 6 * Real.sqrt ‖dnm γ τ‖ * (Real.exp 6 * Real.sqrt ‖dnm γ τ‖) =
            Real.exp 6 * Real.exp 6 * (Real.sqrt ‖dnm γ τ‖ * Real.sqrt ‖dnm γ τ‖) by ring,
            Real.mul_self_sqrt hn.le]
          field_simp

lemma thetaPairMF_apply (N K₁ K₂ : ℕ) [NeZero N] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (he₁ : Even K₁) (he₂ : Even K₂) (hN₁ : 2 * K₁ ∣ N) (hN₂ : 2 * K₂ ∣ N) (ν μ : ℤ) (τ : ℍ) :
    thetaPairMF N K₁ K₂ hK₁ hK₂ he₁ he₂ hN₁ hN₂ ν μ τ = thetaPair K₁ K₂ ν μ τ := rfl

end QSeries.Modular
