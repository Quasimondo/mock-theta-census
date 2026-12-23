module

public import MockTheta.Theorem218
public import QSeries.Arithmetic.GoldenInt
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-!
# v208 Corollary 71 for the ideals of `ℚ(√5)`

Theorem218.lean has Corollary 71 over the fundamental domains of Lemma P236 in the coordinates
`γ = m + aφ` (`corollary71_G0`, `corollary71_G1`, `corollary71_G2`). Here the rest, with the
arithmetic of `ℤ[φ] = O_K` from `QSeries/Arithmetic/GoldenInt.lean` (principal ideal domain,
`#{𝔞 : N𝔞 = M} = Σ_{d∣M} χ₅(d)`):

* the units of `ℤ[φ]` are `±φ^k` (`units_eq`, from Lemma P236 (i));
* each domain of Lemma P236 is in bijection with the nonzero ideals, `γ ↦ (γ)` (`eqvD`);
* the sums over ideals, the forms with `r(m) = Σ_{d∣m} χ₅(d)`, the Lambert series and the
  5-dissection (`corollary71`).
-/

@[expose] public section

open PowerSeries Filter Topology Ideal
open scoped PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.Z5

namespace C71

open QSeries.Arithmetic.GoldenInt QuadraticAlgebra MockTheta.V208

/-! ## Coordinates -/

/-- `γ = m + aφ` for `p = (m, a)`. -/
def ι (p : ℤ × ℤ) : ZPhi := ⟨p.1, p.2⟩

lemma ι_injective : Function.Injective ι := fun p q h ↦ by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  exact Prod.ext h1 h2

lemma ι_re_im (z : ZPhi) : ι (z.re, z.im) = z := rfl

lemma norm_ι (p : ℤ × ℤ) : (ι p).norm = nrmK p := by
  rw [norm_eq]; simp only [ι, nrmK]

/-- The unit `φ`. -/
def ωU : ZPhiˣ where
  val := ⟨0, 1⟩
  inv := ⟨-1, 1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

lemma ι_epsK (p : ℤ × ℤ) : ι (epsK p) = ι p * ωU := by
  rw [epsK_apply]; ext <;> simp [ι, ωU]

lemma ι_epsK_inv (p : ℤ × ℤ) : ι (epsK⁻¹ p) = ι p * ↑ωU⁻¹ := by
  have : epsK⁻¹ p = (p.2 - p.1, p.1) := epsK_symm_apply p
  rw [this]
  ext
  · simp [ι, ωU]; ring
  · simp [ι, ωU]

lemma ι_zpow (k : ℤ) (p : ℤ × ℤ) : ι ((epsK ^ k) p) = ι p * ↑(ωU ^ k) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih => rw [zpow_add_one, mul_apply_eq_comp, ih, ι_epsK, zpow_add_one, Units.val_mul]; ring
  | pred n ih =>
    rw [zpow_sub_one, mul_apply_eq_comp, ih, ι_epsK_inv, zpow_sub_one, Units.val_mul]; ring

/-- `±1` as a unit of `ℤ[φ]`. -/
def sU (s : ℤˣ) : ZPhiˣ := Units.map (Int.castRingHom ZPhi).toMonoidHom s

lemma sU_val (s : ℤˣ) : (sU s : ZPhi) = ((s : ℤ) : ZPhi) := rfl

lemma ι_smul (n : ℤ) (p : ℤ × ℤ) : ι (n • p) = (n : ZPhi) * ι p := by
  ext <;> simp [ι]

lemma ι_act (s : ℤˣ) (k : ℤ) (p : ℤ × ℤ) :
    ι ((s : ℤ) • (epsK ^ k) p) = ι p * ↑(sU s * ωU ^ k) := by
  rw [ι_smul, ι_zpow, Units.val_mul, sU_val]; ring

lemma nrmK_ne_zero_of_domI {p : ℤ × ℤ} (h : domI p) : nrmK p ≠ 0 := h.1.ne

lemma nrmK_ne_zero_of_domII {p : ℤ × ℤ} (h : domII p) : nrmK p ≠ 0 := h.1.ne'

/-- The only point of the domain of Lemma P236 (i) of norm `−1` is `φ − 1 = φ⁻¹`. -/
lemma domI_unit {p : ℤ × ℤ} (h : domI p) (hN : nrmK p = -1) : p = (-1, 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  simp only [nrmK] at hN
  have ha : p.2 ≤ 1 := by nlinarith
  have ha' : p.2 = 1 := by omega
  rw [ha'] at hN h2 h3
  have : p.1 = -1 := by nlinarith
  exact Prod.ext this ha'

/-- **The units of `ℤ[φ]` are `±φ^k`** (from Lemma P236 (i)). -/
lemma units_eq (u : ZPhiˣ) : ∃ s : ℤˣ, ∃ k : ℤ, u = sU s * ωU ^ k := by
  set w : ℤ × ℤ := ((u : ZPhi).re, (u : ZPhi).im)
  have hw : ι w = u := ι_re_im _
  have hN : nrmK w ≠ 0 := by rw [← norm_ι, hw]; exact norm_ne_zero u.ne_zero
  obtain ⟨⟨s, k⟩, hd, -⟩ := lemmaP236_i w hN
  have hq := ι_act s k w
  rw [hw] at hq
  have hU : IsUnit (ι ((s : ℤ) • (epsK ^ k) w)) := by rw [hq]; exact (u * _).isUnit
  rw [isUnit_iff_natAbs, norm_ι] at hU
  have hN1 : nrmK ((s : ℤ) • (epsK ^ k) w) = -1 := by
    have := hd.1; simp only at this; omega
  have hp := domI_unit hd hN1
  rw [hp] at hq
  have h : sU s * u * ωU ^ k = ωU⁻¹ := by
    apply Units.ext
    have e1 : ι (-1, 1) = ↑ωU⁻¹ := rfl
    rw [← e1, hq, Units.val_mul, Units.val_mul, Units.val_mul]
    ring
  refine ⟨s, -k - 1, ?_⟩
  · have hs : (sU s)⁻¹ = sU s := by rw [sU, ← map_inv, Int.units_inv_eq_self]
    calc u = (sU s)⁻¹ * (sU s * u * ωU ^ k) * ωU ^ (-k) := by group
      _ = sU s * ωU ^ (-k - 1) := by rw [h, hs]; group

/-! ## The domains of Lemma P236 and the ideals -/

variable (D : ℤ × ℤ → Prop)
  (hD : ∀ p, nrmK p ≠ 0 → ∃! v : ℤˣ × ℤ, D ((v.1 : ℤ) • (epsK ^ v.2) p))
  (hD0 : ∀ p, D p → nrmK p ≠ 0)

lemma ι_ne_zero {p : ℤ × ℤ} (h : nrmK p ≠ 0) : ι p ≠ 0 := by
  intro h0; apply h; rw [← norm_ι, h0, QuadraticAlgebra.norm_zero]

/-- A domain of Lemma P236 → nonzero ideals, `γ ↦ (γ)`. -/
def toIdeal (p : {p // D p}) : {I : Ideal ZPhi // I ≠ ⊥} :=
  ⟨span {ι p.1}, by rw [Ne, span_singleton_eq_bot]; exact ι_ne_zero (hD0 p.1 p.2)⟩

include hD hD0 in
lemma toIdeal_bijective : Function.Bijective (toIdeal D hD0) := by
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h' : span {ι p} = span {ι q} := congrArg Subtype.val h
    obtain ⟨u, hu⟩ := (span_singleton_eq_span_singleton).1 h'
    obtain ⟨s, k, rfl⟩ := units_eq u
    rw [← ι_act] at hu
    have hq' := ι_injective hu
    have h1 : D (((1 : ℤˣ) : ℤ) • (epsK ^ (0 : ℤ)) p) := by simpa using hp
    have h2 : D ((s : ℤ) • (epsK ^ k) p) := by rw [hq']; exact hq
    have e := (hD p (hD0 p hp)).unique (y₁ := (s, k)) (y₂ := (1, 0)) h2 h1
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2] at hq'
    exact Subtype.ext (by simpa using hq')
  · rintro ⟨I, hI⟩
    obtain ⟨γ, rfl⟩ := exists_gen I
    have hγ : γ ≠ 0 := by rintro rfl; exact hI (span_singleton_eq_bot.2 rfl)
    have hN : nrmK (γ.re, γ.im) ≠ 0 := by rw [← norm_ι, ι_re_im]; exact norm_ne_zero hγ
    obtain ⟨⟨s, k⟩, hd, -⟩ := hD _ hN
    refine ⟨⟨_, hd⟩, Subtype.ext ?_⟩
    change span {ι _} = span {γ}
    rw [ι_act, ι_re_im, span_singleton_mul_right_unit (Units.isUnit _)]

/-- The bijection of Lemma P236: a domain ≃ the nonzero ideals. -/
def eqvD : {p // D p} ≃ {I : Ideal ZPhi // I ≠ ⊥} :=
  Equiv.ofBijective _ (toIdeal_bijective D hD hD0)

lemma absNorm_eqvD (p : {p // D p}) : absNorm (eqvD D hD hD0 p).1 = (nrmK p.1).natAbs := by
  change absNorm (span {ι p.1}) = _
  rw [absNorm_span, norm_ι]

/-! ## Sums -/

variable {K : Type*} [Field K]

include hD hD0 in
/-- Transport of a sum over a domain of Lemma P236 to the ideals. -/
lemma hasSum_ideals (F : Ideal ZPhi → K⟦X⟧) (hF0 : F ⊥ = 0) (f : ℤ × ℤ → K⟦X⟧)
    (hf : ∀ p, ¬ D p → f p = 0) (hfe : ∀ p : {p // D p}, f p = F (eqvD D hD hD0 p))
    {a : K⟦X⟧} (h : HasSum f a) : HasSum F a := by
  have h1 : HasSum (f ∘ Subtype.val : {p // D p} → K⟦X⟧) a :=
    (hasSum_subtype_iff_of_support_subset (s := {p | D p})
      (fun p hp ↦ by_contra fun h' ↦ hp (hf p h'))).2 h
  have h2 : HasSum ((F ∘ Subtype.val) ∘ eqvD D hD hD0) a := by
    convert h1 using 1; funext p; exact (hfe p).symm
  rw [Equiv.hasSum_iff] at h2
  exact (hasSum_subtype_iff_of_support_subset (s := {I : Ideal ZPhi | I ≠ ⊥})
    (fun I hI ↦ by rintro rfl; exact hI hF0)).1 h2

/-- Grouping a sum `Σ_i c_i X^{e(i)}` with finite fibres by the exponent. -/
lemma hasSum_fiber {ι' : Type*} (e : ι' → ℕ) [∀ m, Fintype {i // e i = m}] (c : ι' → K⟦X⟧)
    {a : K⟦X⟧} (h : HasSum (fun i ↦ c i * X ^ e i) a) :
    HasSum (fun m ↦ (∑ i : {i // e i = m}, c i) * X ^ m) a := by
  rw [← (Equiv.sigmaFiberEquiv e).hasSum_iff] at h
  refine h.sigma fun m ↦ ?_
  have h2 := hasSum_fintype (fun i : {i // e i = m} ↦ c i * X ^ e i)
  rw [show (∑ i : {i // e i = m}, c i * X ^ e i) = (∑ i : {i // e i = m}, c i) * X ^ m by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [i.2]] at h2
  exact h2

/-- Counting version of `hasSum_fiber`. -/
lemma hasSum_count {ι' : Type*} (e : ι' → ℕ) (hfin : ∀ m, Finite {i // e i = m})
    {a : K⟦X⟧} (h : HasSum (fun i ↦ (X : K⟦X⟧) ^ e i) a) :
    HasSum (fun m ↦ (Nat.card {i // e i = m} : K⟦X⟧) * X ^ m) a := by
  have := fun m ↦ Fintype.ofFinite {i // e i = m}
  have h' := hasSum_fiber e (fun _ ↦ (1 : K⟦X⟧)) (by simpa using h)
  convert h' using 3 with m
  simp [Nat.card_eq_fintype_card]

/-- The coefficients of `Σ_m c_m X^m`. -/
lemma eq_mk_of_hasSum {c : ℕ → K} {a : K⟦X⟧} (h : HasSum (fun m ↦ C (c m) * X ^ m) a) :
    a = PowerSeries.mk c :=
  h.unique (PowerSeries.DiscreteTopology.hasSum_C_mul_X_pow c)

lemma finite_fiber (P : Ideal ZPhi → Prop) (e : {I // P I} → ℕ) (m : ℕ)
    (he : ∀ I : {I // P I}, e I = m → absNorm I.1 ∈ Finset.range (5 * m + 5)) :
    Finite {I // e I = m} := by
  have hfin : {I : Ideal ZPhi | absNorm I < 5 * m + 5}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (5 * m + 5)).subset
      fun I (h : absNorm I < 5 * m + 5) ↦ (show absNorm I ≤ 5 * m + 5 from h.le)
  have := hfin.to_subtype
  exact Finite.of_injective (fun I : {I // e I = m} ↦
    (⟨I.1.1, Finset.mem_range.1 (he I.1 I.2)⟩ : {I : Ideal ZPhi | absNorm I < 5 * m + 5}))
    fun I J h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

lemma card_norm_eq (P : Ideal ZPhi → Prop) (e : {I // P I} → ℕ) (m M : ℕ)
    (he : ∀ I : {I // P I}, e I = m ↔ absNorm I.1 = M) (hP : ∀ I, absNorm I = M → P I) :
    Nat.card {I // e I = m} = rI M := by
  rw [rI, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.1, (he I.1).1 I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, hP I.1 I.2⟩, (he _).2 I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_empty (P : Ideal ZPhi → Prop) (e : {I // P I} → ℕ) (m : ℕ)
    (he : ∀ I : {I // P I}, e I ≠ m) : Nat.card {I // e I = m} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun I ↦ he I.1 I.2⟩

lemma rD_zero : rD 0 = 0 := by simp [rD]

lemma rI_rD (M : ℕ) (hM : M ≠ 0) : ((rI M : ℕ) : K⟦X⟧) = C ((rD M : ℤ) : K) := by
  rw [← rI_eq_rD hM]; simp

/-! ## The three series -/

/-- `−G₀ = Σ_{𝔞 ≠ 0} x^{N𝔞}`. -/
lemma hasSum_G0_ideals :
    HasSum (fun I : {I : Ideal ZPhi // I ≠ ⊥} ↦ (X : K⟦X⟧) ^ absNorm I.1) (-G0s) := by
  have h := hasSum_ideals domI lemmaP236_i (fun _ ↦ nrmK_ne_zero_of_domI)
    (fun I ↦ if I = ⊥ then 0 else (X : K⟦X⟧) ^ absNorm I) (by simp) _
    (fun p hp ↦ by rw [ite_eq_right hp]) (fun p ↦ by
      rw [ite_eq_left p.2, ite_eq_right (eqvD _ _ _ p).2, absNorm_eqvD]
      have := p.2.1; congr 1; omega) corollary71_G0
  refine (hasSum_subtype_iff_of_support_subset (s := {I : Ideal ZPhi | I ≠ ⊥})
    (fun I hI ↦ by rintro rfl; simp at hI)).2 h |>.congr_fun fun I ↦ ?_
  simp [ite_eq_right I.2]

/-- `−G₀ = Σ_m r(m)x^m`. -/
lemma hasSum_G0_r : HasSum (fun m : ℕ ↦ C ((rD m : ℤ) : K) * X ^ m) (-G0s) := by
  have h := hasSum_count (K := K) (fun I : {I : Ideal ZPhi // I ≠ ⊥} ↦ absNorm I.1)
    (fun m ↦ finite_fiber _ _ m fun I h ↦ by simp only [Finset.mem_range]; omega)
    hasSum_G0_ideals
  convert h using 2 with m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [rD_zero, card_empty _ _ 0
      fun (I : {I : Ideal ZPhi // I ≠ ⊥}) (h : absNorm I.1 = 0) ↦ I.2 (absNorm_eq_zero_iff.1 h)]
    simp
  · rw [card_norm_eq _ _ m m (fun _ ↦ Iff.rfl)
      (fun I h h' ↦ by rw [h', absNorm_bot] at h; omega), rI_rD m hm.ne']

/-- `G₂ = Σ_{N𝔞 ≡ 1 (5)} x^{(N𝔞−1)/5}`. -/
lemma hasSum_G2_ideals :
    HasSum (fun I : {I : Ideal ZPhi // absNorm I % 5 = 1} ↦
      (X : K⟦X⟧) ^ ((absNorm I.1 - 1) / 5)) G2s := by
  have h := hasSum_ideals domII lemmaP236_ii (fun _ ↦ nrmK_ne_zero_of_domII)
    (fun I ↦ if absNorm I % 5 = 1 then (X : K⟦X⟧) ^ ((absNorm I - 1) / 5) else 0) (by simp) _
    (fun p hp ↦ by rw [ite_eq_right (fun h ↦ hp h.1)]) (fun p ↦ by
      simp only [absNorm_eqvD]
      have := p.2.1
      by_cases h1 : nrmK p.1 % 5 = 1
      · rw [ite_eq_left ⟨p.2, h1⟩, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right (fun h ↦ h1 h.2), ite_eq_right (by omega)]) corollary71_G2
  refine (hasSum_subtype_iff_of_support_subset (s := {I : Ideal ZPhi | absNorm I % 5 = 1})
    (fun I hI ↦ by_contra fun h' ↦ hI (ite_eq_right h'))).2 h |>.congr_fun fun I ↦ ?_
  simp [show absNorm (I : Ideal ZPhi) % 5 = 1 from I.2]

/-- `−G₁ = Σ_{N𝔞 ≡ 4 (5)} x^{(N𝔞+1)/5}`. -/
lemma hasSum_G1_ideals :
    HasSum (fun I : {I : Ideal ZPhi // absNorm I % 5 = 4} ↦
      (X : K⟦X⟧) ^ ((absNorm I.1 + 1) / 5)) (-G1s) := by
  have h := hasSum_ideals domII lemmaP236_ii (fun _ ↦ nrmK_ne_zero_of_domII)
    (fun I ↦ if absNorm I % 5 = 4 then (X : K⟦X⟧) ^ ((absNorm I + 1) / 5) else 0) (by simp) _
    (fun p hp ↦ by rw [ite_eq_right (fun h ↦ hp h.1)]) (fun p ↦ by
      simp only [absNorm_eqvD]
      have := p.2.1
      by_cases h1 : nrmK p.1 % 5 = 4
      · rw [ite_eq_left ⟨p.2, h1⟩, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right (fun h ↦ h1 h.2), ite_eq_right (by omega)]) corollary71_G1
  refine (hasSum_subtype_iff_of_support_subset (s := {I : Ideal ZPhi | absNorm I % 5 = 4})
    (fun I hI ↦ by_contra fun h' ↦ hI (ite_eq_right h'))).2 h |>.congr_fun fun I ↦ ?_
  simp [show absNorm (I : Ideal ZPhi) % 5 = 4 from I.2]

/-- `G₂ = Σ_{m≥0} r(5m + 1)x^m`. -/
lemma hasSum_G2_r : HasSum (fun m : ℕ ↦ C ((rD (5 * m + 1) : ℤ) : K) * X ^ m) G2s := by
  have h := hasSum_count (K := K)
    (fun I : {I : Ideal ZPhi // absNorm I % 5 = 1} ↦ (absNorm I.1 - 1) / 5)
    (fun m ↦ finite_fiber _ _ m fun I h ↦ by
      have := I.2; simp only [Finset.mem_range] at h ⊢; omega) hasSum_G2_ideals
  convert h using 2 with m
  rw [card_norm_eq _ _ m (5 * m + 1) (fun I ↦ by have := I.2; omega) (fun I h ↦ by omega),
    rI_rD _ (by omega)]

/-- `−G₁ = Σ_{m≥1} r(5m − 1)x^m` (the term `m = 0` is `r(0) = 0`). -/
lemma hasSum_G1_r : HasSum (fun m : ℕ ↦ C ((rD (5 * m - 1) : ℤ) : K) * X ^ m) (-G1s) := by
  have h := hasSum_count (K := K)
    (fun I : {I : Ideal ZPhi // absNorm I % 5 = 4} ↦ (absNorm I.1 + 1) / 5)
    (fun m ↦ finite_fiber _ _ m fun I h ↦ by
      have := I.2; simp only [Finset.mem_range] at h ⊢; omega) hasSum_G1_ideals
  convert h using 2 with m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [card_empty _ _ 0 fun (I : {I : Ideal ZPhi // absNorm I % 5 = 4}) h ↦ by
      have h1 : absNorm I.1 % 5 = 4 := I.2
      omega]
    simp [rD_zero]
  · rw [card_norm_eq _ _ m (5 * m - 1) (fun I ↦ by have := I.2; omega) (fun I h ↦ by omega),
      rI_rD _ (by omega)]

/-! ## The Lambert series -/

/-- The pairs `(d, e)` with `(d + 1)(e + 1) = m` are the divisors of `m`. -/
def divEqv (m : ℕ) : {x : ℕ × ℕ // (x.1 + 1) * (x.2 + 1) = m} ≃ {d // d ∈ m.divisors} where
  toFun x := ⟨x.1.1 + 1, Nat.mem_divisors.2 ⟨⟨x.1.2 + 1, x.2.symm⟩, by rw [← x.2]; positivity⟩⟩
  invFun d := ⟨(d.1 - 1, m / d.1 - 1), by
    have h := Nat.mem_divisors.1 d.2
    have hd : 0 < d.1 := Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero h.2)
    have hq : 0 < m / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) hd
    simp only
    rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hq, Nat.mul_div_cancel' h.1]⟩
  left_inv x := by
    obtain ⟨⟨a, b⟩, h⟩ := x
    subst h
    ext
    · simp
    · simp [Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
  right_inv d := by
    have h := Nat.mem_divisors.1 d.2
    have hd : 0 < d.1 := Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero h.2)
    ext
    simp only
    omega

instance (m : ℕ) : Fintype {x : ℕ × ℕ // (x.1 + 1) * (x.2 + 1) = m} :=
  Fintype.ofEquiv _ (divEqv m).symm

/-- `Σ_{d≥1} χ₅(d)x^d/(1 − x^d) = Σ_m r(m)x^m = −G₀`. -/
lemma hasSum_G0_lambert :
    HasSum (fun d : ℕ ↦ C ((chi5 (d + 1) : ℤ) : K) * X ^ (d + 1) * bInv (1 - X ^ (d + 1)))
      (-G0s) := by
  set f2 : ℕ × ℕ → K⟦X⟧ := fun x ↦ C ((chi5 (x.1 + 1) : ℤ) : K) * X ^ ((x.1 + 1) * (x.2 + 1))
  have hs : Summable f2 := MockTheta.ZS.summable_of_dvd' MockTheta.ZS.tendsto_add_cofinite
    fun x ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _
  have h1 := hs.hasSum.prod_fiberwise fun d ↦
    MockTheta.V207.hasSum_geomX (C ((chi5 (d + 1) : ℤ) : K)) (d + 1) (Nat.succ_pos d)
  have h2 := hasSum_fiber (fun x : ℕ × ℕ ↦ (x.1 + 1) * (x.2 + 1))
    (fun x ↦ C ((chi5 (x.1 + 1) : ℤ) : K)) hs.hasSum
  have h3 : HasSum (fun m : ℕ ↦ C ((rD m : ℤ) : K) * X ^ m) (∑' x, f2 x) := by
    convert h2 using 2 with m
    rw [Fintype.sum_equiv (divEqv m) (fun i ↦ C ((chi5 ((i : ℕ × ℕ).1 + 1) : ℤ) : K))
      (fun d ↦ C ((chi5 d.1 : ℤ) : K)) (fun _ ↦ rfl),
      Finset.sum_coe_sort m.divisors (fun d ↦ C ((chi5 d : ℤ) : K)), rD]
    simp
  rwa [hasSum_G0_r.unique h3]

/-! ## The 5-dissection -/

lemma rD_five (j : ℕ) : rD (5 * j) = rD j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · rw [← rI_eq_rD (by omega), ← rI_eq_rD (by omega), rI_five]

lemma rD_two_three {k : ℕ} (h : k % 5 = 2 ∨ k % 5 = 3) : rD k = 0 := by
  rw [← rI_eq_rD (by omega), rI_eq_zero h]; rfl

/-- The coefficients of the 5-dissection. -/
lemma dissect_coeff (k : ℕ) : rD k = (if 5 ∣ k then rD (k / 5) else 0) +
    (if 5 ∣ k + 1 then rD (5 * ((k + 1) / 5) - 1) else 0) +
    (if 2 ≤ k + 1 then if 5 ∣ k + 1 - 2 then rD (5 * ((k + 1 - 2) / 5) + 1) else 0 else 0) := by
  have hk := Nat.mod_lt k (by norm_num : 5 > 0)
  by_cases c0 : k % 5 = 0
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero c0
    rw [ite_eq_left (dvd_mul_right 5 j), ite_eq_right (by omega),
      Nat.mul_div_cancel_left _ (by norm_num), rD_five]
    split_ifs <;> first | (exfalso; omega) | simp
  by_cases c4 : k % 5 = 4
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show 5 * ((k + 1) / 5) - 1 = k by omega]
    split_ifs <;> first | (exfalso; omega) | simp
  by_cases c1 : k % 5 = 1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show 5 * ((k + 1 - 2) / 5) + 1 = k by omega]
    simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), rD_two_three (by omega)]
    split_ifs <;> first | (exfalso; omega) | simp

/-- `G₀(x) = G₀(x⁵) + x⁻¹G₁(x⁵) − xG₂(x⁵)`, multiplied by `x`. -/
lemma dissection :
    X * G0s = X * expand 5 (by norm_num) (G0s : K⟦X⟧) + expand 5 (by norm_num) (G1s : K⟦X⟧) -
      X ^ 2 * expand 5 (by norm_num) (G2s : K⟦X⟧) := by
  have h0 := eq_mk_of_hasSum (hasSum_G0_r (K := K))
  have h1 := eq_mk_of_hasSum (hasSum_G1_r (K := K))
  have h2 := eq_mk_of_hasSum (hasSum_G2_r (K := K))
  rw [neg_eq_iff_eq_neg] at h0 h1
  rw [h0, h1, h2]
  ext n
  rcases n with _ | k
  · simp [rD_zero]
  · simp only [map_sub, map_add, map_neg, coeff_succ_X_mul, coeff_expand, coeff_X_pow_mul',
      coeff_mk]
    rw [dissect_coeff k]
    push_cast [apply_ite]
    split_ifs <;> ring

end C71

open C71 QSeries.Arithmetic.GoldenInt MockTheta.V208 in
/-- **Corollary 71**: with the nonzero ideals `𝔞` of `O_K = ℤ[φ]`, `K = ℚ(√5)`,
`r(m) = Σ_{d∣m} χ₅(d)` (`rD`, `r(0) = 0`):

* `G₀ = −Σ_𝔞 x^{N𝔞} = −Σ_{m≥1} r(m)x^m = −Σ_{d≥1} χ₅(d)x^d/(1 − x^d)`;
* `G₁ = −Σ_{N𝔞 ≡ 4 (5)} x^{(N𝔞+1)/5} = −Σ_{m≥1} r(5m − 1)x^m`;
* `G₂ = Σ_{N𝔞 ≡ 1 (5)} x^{(N𝔞−1)/5} = Σ_{m≥0} r(5m + 1)x^m`;
* `G₀(x) = G₀(x⁵) + x⁻¹G₁(x⁵) − xG₂(x⁵)`, multiplied by `x` (`expand 5` is `x ↦ x⁵`).

Scope: in `K⟦X⟧` for any field `K` (`G0s`, `G1s`, `G2s` of Theorem218.lean); `O_K` is
`QuadraticAlgebra ℤ 1 1` (that it is the ring of integers of `ℚ(√5)` is Mathlib's
`QuadraticAlgebra.Int.algEquivIntegralClosure` and not restated). The classical facts used
(`O_K` a principal ideal domain, units `±φ^k`, `#{𝔞 : N𝔞 = M} = Σ_{d∣M} χ₅(d)`) are proved in
`QSeries/Arithmetic/GoldenInt.lean` and `units_eq`; the sums over ideals are `HasSum` over the
subtypes of `Ideal ℤ[φ]`, the term `m = 0` of the form of `G₁` is `r(0) = 0`.

[formalises: v208 Corollary 71] -/
theorem corollary71 {K : Type*} [Field K] :
    (HasSum (fun I : {I : Ideal ZPhi // I ≠ ⊥} ↦ (X : K⟦X⟧) ^ absNorm I.1) (-G0s) ∧
      HasSum (fun m : ℕ ↦ C ((rD m : ℤ) : K) * X ^ m) (-G0s) ∧
      HasSum (fun d : ℕ ↦ C ((chi5 (d + 1) : ℤ) : K) * X ^ (d + 1) * bInv (1 - X ^ (d + 1)))
        (-G0s)) ∧
    (HasSum (fun I : {I : Ideal ZPhi // absNorm I % 5 = 4} ↦
        (X : K⟦X⟧) ^ ((absNorm I.1 + 1) / 5)) (-G1s) ∧
      HasSum (fun m : ℕ ↦ C ((rD (5 * m - 1) : ℤ) : K) * X ^ m) (-G1s)) ∧
    (HasSum (fun I : {I : Ideal ZPhi // absNorm I % 5 = 1} ↦
        (X : K⟦X⟧) ^ ((absNorm I.1 - 1) / 5)) G2s ∧
      HasSum (fun m : ℕ ↦ C ((rD (5 * m + 1) : ℤ) : K) * X ^ m) G2s) ∧
    X * G0s = X * expand 5 (by norm_num) (G0s : K⟦X⟧) + expand 5 (by norm_num) (G1s : K⟦X⟧) -
      X ^ 2 * expand 5 (by norm_num) (G2s : K⟦X⟧) :=
  ⟨⟨hasSum_G0_ideals, hasSum_G0_r, hasSum_G0_lambert⟩, ⟨hasSum_G1_ideals, hasSum_G1_r⟩,
    ⟨hasSum_G2_ideals, hasSum_G2_r⟩, dissection⟩

end MockTheta.Z5
