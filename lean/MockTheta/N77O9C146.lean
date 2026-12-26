module

public import MockTheta.N77O9T311
public import MockTheta.N77O9T312
public import MockTheta.N77PT304D
import Mathlib.Tactic

/-!
# v278 Corollary 146: non-vanishing of `𝒲̃_{[h]}` on `|T| = 1` and the volume rule

`n77_o9_NZ h`: `𝒲̃_{[h]}(T; p₀) ≠ 0` for every `|T| = 1` and every primitive `2h`-th root of unity
`p₀`. Under `n77_o9_NZ h`, `|𝒲̃_{[h]}|` is bounded below on the circle uniformly in `p₀`
(`n77_o9_minW`), and Theorem 311 (2) gives `S_{h,k}(z) = 𝒲̃Π(1 + O(h/k))` and
`(1/k)log|S_{h,k}(z)| → Vol(z)/(2πh)` (`n77_o9_c146_conseq`). The cases (1)–(4) of the text are
proved from Theorem 312: (1), (3) through (2) of Theorem 312 (with v273 Theorem 304 for
`r ∈ {5, 9, 11, 13, 15}`), (2), (4) through its core (3) (`n77_o9_t312_core`), for (4) with
explicit Bezout certificates for `Ñ₂ = 1`, `M̃₂ = 17`, `17·41 ∣ Ñ₄`, `3·73·89·3217 ∣ M̃₄`
(`n77_o9_certR2`, …; `linear_combination` modulo `y^r + 1 = Φ_{2r}(y)`).
-/

@[expose] public section

open Complex Finset Polynomial Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z2 MockTheta.N50 MockTheta.N53

/-- `𝒲̃_{[h]}(T; p₀) ≠ 0` for every `|T| = 1` and every primitive `2h`-th root of unity `p₀`. -/
def n77_o9_NZ (h : ℕ) : Prop :=
  ∀ p : ℂ, IsPrimitiveRoot p (2 * h) → ∀ T : ℂ, ‖T‖ = 1 → n77_o9_W h p T ≠ 0

lemma n77_o9_continuous_W (h : ℕ) : Continuous fun x : ℂ × ℂ ↦ n77_o9_W h x.1 x.2 := by
  unfold n77_o9_W n1_c qPochhammer
  refine continuous_finsetSum _ fun n _ ↦ ?_
  refine Continuous.mul (Continuous.mul (by fun_prop) ?_) (by fun_prop)
  exact continuous_finsetProd _ fun i _ ↦ by fun_prop

/-- Under `n77_o9_NZ h`, `|𝒲̃_{[h]}(T; p₀)| ≥ d > 0` on the circle, uniformly in `p₀`. -/
lemma n77_o9_minW {h : ℕ} (hh : 0 < h) (hnz : n77_o9_NZ h) :
    ∃ d > 0, ∀ p : ℂ, IsPrimitiveRoot p (2 * h) → ∀ T : ℂ, ‖T‖ = 1 →
      d ≤ ‖n77_o9_W h p T‖ := by
  set K : Set (ℂ × ℂ) := (primitiveRoots (2 * h) ℂ : Set ℂ) ×ˢ Metric.sphere 0 1
  have hK : IsCompact K := (primitiveRoots (2 * h) ℂ).finite_toSet.isCompact.prod
    (isCompact_sphere 0 1)
  have hmem : ∀ x : ℂ × ℂ, x ∈ K ↔ IsPrimitiveRoot x.1 (2 * h) ∧ ‖x.2‖ = 1 := fun x ↦ by
    simp [K, mem_primitiveRoots (show 0 < 2 * h by omega)]
  have hne : K.Nonempty :=
    ⟨(cexp (2 * π * I / (2 * h : ℕ)), 1), (hmem _).2
      ⟨Complex.isPrimitiveRoot_exp _ (by omega), norm_one⟩⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne
    ((n77_o9_continuous_W h).norm.continuousOn)
  obtain ⟨hp0, hT0⟩ := (hmem x0).1 hx0
  refine ⟨‖n77_o9_W h x0.1 x0.2‖, norm_pos_iff.2 (hnz _ hp0 _ hT0), fun p hp T hT ↦ ?_⟩
  exact hmin ((hmem (p, T)).2 ⟨hp, hT⟩)

/-- The consequence of `n77_o9_NZ h` (Theorem 311 (2)): for every `0 < a < 1`,
`S_{h,k}(z) = 𝒲̃_{[h]}(T₀; p₀)Π(z; h/k)(1 + O(h/k))` and `(1/k)log|S_{h,k}(z)| → Vol(z)/(2πh)`
along every sequence of odd `k → ∞` prime to `h`. -/
theorem n77_o9_c146_conseq {h : ℕ} (hh : 0 < h) (hnz : n77_o9_NZ h) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) :
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k →
      ‖n77_o9_S h k (cexp (2 * π * I * a)) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) := by
  obtain ⟨d, hd, hdW⟩ := n77_o9_minW hh hnz
  have hW : ∀ k : ℕ, Odd k → h.Coprime k →
      d ≤ ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)‖ := fun k hk hhk ↦
    hdW _ (n77_o9_p0_prim hh hk hhk) _ (n77_o9_norm_T0_real h k a)
  obtain ⟨hseq, hdform⟩ := n77_o9_t311_seq hh h0 h1
  refine ⟨?_, fun ks hks hkt ↦ hseq ks hks hkt fun ε hε ↦ ?_⟩
  · obtain ⟨k₀, C, hC⟩ := hdform d hd
    refine ⟨k₀, C / d, fun k hk hhk hkk ↦ (hC k hk hhk hkk (hW k hk hhk)).trans (le_of_eq ?_)⟩
    ring
  · have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
    have he : Tendsto (fun n ↦ Real.exp (-(ε * ks n))) atTop (𝓝 0) := by
      have := (hkr.const_mul_atTop hε)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp this
    filter_upwards [he.eventually (gt_mem_nhds hd)] with n hn
    exact hn.le.trans (hW _ (hks n).1 (hks n).2)

/-- `Φ_{2·2^j}(Y) = Y^{2^j} + 1`. -/
lemma n77_o9_cyc_two_pow {D : Type*} [CommRing D] (j : ℕ) (y : D)
    (h : (cyclotomic (2 * 2 ^ j) ℤ).eval₂ (Int.castRingHom D) y = 0) : y ^ 2 ^ j + 1 = 0 := by
  rw [show 2 * 2 ^ j = 2 ^ (j + 1) by ring,
    cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
  simpa [eval₂_finsetSum, Finset.sum_range_succ, add_comm] using h

/-- The certificate for `Ñ_2`: a common zero of `Ã_2(·; y)` and `B̃_2(·; y⁻¹)`, `y^2 = −1`, gives
`1 = 0`. -/
lemma n77_o9_certR2 {D : Type*} [CommRing D] (y t : D) (hΦ : y ^ 2 + 1 = 0)
    (hA : n77_o9_W 2 y t = 0) (hB : n1_B 3 (-y) t = 0) :
    ((1 : ℕ) : D) = 0 := by
  simp only [n77_o9_W, n1_B, n1_c, qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, zero_add] at hA hB
  push_cast
  linear_combination (-1) * hA + (1 - y) * hB - (-t*y + t + y^2 - 2) * hΦ

/-- The certificate for `M̃_2`: a common zero of `Ã_2(·; y)` and `T^2 + 2`, `y^2 = −1`, gives `17
= 0`. -/
lemma n77_o9_certM2 {D : Type*} [CommRing D] (y t : D) (hΦ : y ^ 2 + 1 = 0)
    (hA : n77_o9_W 2 y t = 0) (hB : t ^ 2 + 2 = 0) :
    ((17 : ℕ) : D) = 0 := by
  simp only [n77_o9_W, n1_c, qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.reduceAdd, Nat.reduceMul, zero_add] at hA
  push_cast
  linear_combination (-3*t*y - 5*t + 4*y + 1) * hA + (8 - 2*y) * hB - (-3*t^2*y^2 - 2*t^2*y +
    8*t^2 + 4*t*y^2 - 3*t*y - 5*t) * hΦ

/-- The certificate for `Ñ_4`: a common zero of `Ã_4(·; y)` and `B̃_4(·; y⁻¹)`, `y^4 = −1`, gives
`697 = 0`. -/
lemma n77_o9_certR4 {D : Type*} [CommRing D] (y t : D) (hΦ : y ^ 4 + 1 = 0)
    (hA : n77_o9_W 4 y t = 0) (hB : n1_B 7 (-y ^ 3) t = 0) :
    ((697 : ℕ) : D) = 0 := by
  simp only [n77_o9_W, n1_B, n1_c, qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, zero_add] at hA hB
  push_cast
  linear_combination (137*t^2*y^3 - 377*t^2*y^2 - 493*t^2*y - 303*t^2 - 547*t*y^3 - 307*t*y^2 +
    26*t*y + 644*t + 162*y^3 + 626*y^2 + 1250*y + 1207) * hA + (-1310*t^2*y^3 - 556*t^2*y^2 +
    430*t^2*y + 1036*t^2 - 150*t*y^3 + 562*t*y^2 + 518*t*y + 308*t + 232*y^3 + 312*y^2 - 370*y -
    336) * hB - (137*t^5*y^20 - 514*t^5*y^19 - 116*t^5*y^18 + 53*t^5*y^17 + 680*t^5*y^16 +
    493*t^5*y^15 + 440*t^5*y^14 - 240*t^5*y^13 - 733*t^5*y^12 - 1310*t^5*y^11 - 556*t^5*y^10 +
    430*t^5*y^9 + 1036*t^5*y^8 + 1310*t^5*y^7 + 556*t^5*y^6 - 430*t^5*y^5 - 1036*t^5*y^4 -
    1310*t^5*y^3 - 556*t^5*y^2 + 430*t^5*y + 1036*t^5 - 547*t^4*y^20 + 240*t^4*y^19 +
    333*t^4*y^18 + 1165*t^4*y^17 - 337*t^4*y^16 - 26*t^4*y^15 - 1191*t^4*y^14 - 854*t^4*y^13 -
    828*t^4*y^12 + 910*t^4*y^11 + 1524*t^4*y^10 + 1609*t^4*y^9 + 980*t^4*y^8 - 470*t^4*y^7 -
    1901*t^4*y^6 - 518*t^4*y^5 - 308*t^4*y^4 - 150*t^4*y^3 + 562*t^4*y^2 + 518*t^4*y + 308*t^4 -
    1310*t^3*y^29 - 556*t^3*y^28 + 430*t^3*y^27 - 274*t^3*y^26 + 754*t^3*y^25 + 986*t^3*y^24 +
    606*t^3*y^23 + 274*t^3*y^22 - 754*t^3*y^21 - 2134*t^3*y^20 - 698*t^3*y^19 + 780*t^3*y^18 +
    275*t^3*y^17 - 93*t^3*y^16 + 342*t^3*y^15 - 165*t^3*y^14 + 308*t^3*y^13 + 298*t^3*y^12 +
    1329*t^3*y^11 + 789*t^3*y^10 - 898*t^3*y^9 - 1115*t^3*y^8 - 1558*t^3*y^7 - 142*t^3*y^6 -
    144*t^3*y^5 + 220*t^3*y^4 + 422*t^3*y^3 + 615*t^3*y^2 - 370*t^3*y - 336*t^3 + 1310*t^2*y^62 +
    556*t^2*y^61 - 430*t^2*y^60 + 274*t^2*y^59 - 754*t^2*y^58 - 986*t^2*y^57 - 606*t^2*y^56 -
    274*t^2*y^55 + 754*t^2*y^54 + 2296*t^2*y^53 + 1162*t^2*y^52 - 156*t^2*y^51 - 480*t^2*y^50 -
    1740*t^2*y^49 - 1592*t^2*y^48 + 430*t^2*y^47 + 1036*t^2*y^46 + 1310*t^2*y^45 + 1866*t^2*y^44
    + 126*t^2*y^43 - 1466*t^2*y^42 - 2346*t^2*y^41 - 1866*t^2*y^40 - 126*t^2*y^39 + 2776*t^2*y^38
    + 2902*t^2*y^37 + 1436*t^2*y^36 + 400*t^2*y^35 - 2220*t^2*y^34 - 3332*t^2*y^33 -
    2472*t^2*y^32 - 400*t^2*y^31 + 2220*t^2*y^30 + 3182*t^2*y^29 + 3034*t^2*y^28 + 918*t^2*y^27 -
    2062*t^2*y^26 - 2620*t^2*y^25 - 2516*t^2*y^24 - 610*t^2*y^23 + 2062*t^2*y^22 + 2620*t^2*y^21
    + 2366*t^2*y^20 + 1172*t^2*y^19 - 1544*t^2*y^18 - 2462*t^2*y^17 - 1804*t^2*y^16 -
    654*t^2*y^15 + 1852*t^2*y^14 + 2462*t^2*y^13 + 1804*t^2*y^12 + 654*t^2*y^11 - 1852*t^2*y^10 -
    2300*t^2*y^9 - 1572*t^2*y^8 - 342*t^2*y^7 + 2017*t^2*y^6 + 733*t^2*y^5 + 636*t^2*y^4 +
    755*t^2*y^3 - 1021*t^2*y^2 - 493*t^2*y - 303*t^2 + 150*t*y^62 - 562*t*y^61 - 518*t*y^60 -
    158*t*y^59 - 712*t*y^58 + 44*t*y^57 + 210*t*y^56 + 158*t*y^55 + 712*t*y^54 + 106*t*y^53 -
    772*t*y^52 - 676*t*y^51 - 870*t*y^50 - 668*t*y^49 + 254*t*y^48 + 518*t*y^47 + 308*t*y^46 +
    150*t*y^45 - 412*t*y^44 - 1080*t*y^43 - 826*t*y^42 - 458*t*y^41 + 412*t*y^40 + 1080*t*y^39 +
    976*t*y^38 - 104*t*y^37 - 930*t*y^36 - 1238*t*y^35 - 1538*t*y^34 - 414*t*y^33 + 622*t*y^32 +
    1238*t*y^31 + 1538*t*y^30 + 646*t*y^29 - 310*t*y^28 - 1608*t*y^27 - 1642*t*y^26 - 334*t*y^25
    - 60*t*y^24 + 1272*t*y^23 + 1642*t*y^22 + 334*t*y^21 + 292*t*y^20 - 960*t*y^19 - 2012*t*y^18
    - 438*t*y^17 + 20*t*y^16 + 590*t*y^15 + 1676*t*y^14 + 438*t*y^13 - 20*t*y^12 - 590*t*y^11 -
    1676*t*y^10 - 438*t*y^9 + 20*t*y^8 + 590*t*y^7 + 1676*t*y^6 + 438*t*y^5 - 20*t*y^4 -
    590*t*y^3 - 1514*t*y^2 + 26*t*y + 644*t - 232*y^62 - 312*y^61 + 370*y^60 + 104*y^59 - 80*y^58
    + 682*y^57 - 34*y^56 - 104*y^55 + 80*y^54 - 914*y^53 - 278*y^52 + 474*y^51 + 24*y^50 +
    602*y^49 + 648*y^48 - 370*y^47 - 336*y^46 - 232*y^45 - 544*y^44 + 58*y^43 + 706*y^42 +
    568*y^41 + 544*y^40 - 58*y^39 - 938*y^38 - 880*y^37 - 174*y^36 + 162*y^35 + 626*y^34 +
    1250*y^33 + 510*y^32 - 162*y^31 - 626*y^30 - 1250*y^29 - 510*y^28 + 162*y^27 + 626*y^26 +
    1250*y^25 + 510*y^24 - 162*y^23 - 626*y^22 - 1250*y^21 - 510*y^20 + 162*y^19 + 626*y^18 +
    1250*y^17 + 510*y^16 - 162*y^15 - 626*y^14 - 1250*y^13 - 510*y^12 + 162*y^11 + 626*y^10 +
    1250*y^9 + 510*y^8 - 162*y^7 - 626*y^6 - 1250*y^5 - 510*y^4 + 162*y^3 + 626*y^2 + 1250*y +
    510) * hΦ

/-- The certificate for `M̃_4`: a common zero of `Ã_4(·; y)` and `T^4 + 2`, `y^4 = −1`, gives
`62702547 = 0`. -/
lemma n77_o9_certM4 {D : Type*} [CommRing D] (y t : D) (hΦ : y ^ 4 + 1 = 0)
    (hA : n77_o9_W 4 y t = 0) (hB : t ^ 4 + 2 = 0) :
    ((62702547 : ℕ) : D) = 0 := by
  simp only [n77_o9_W, n1_c, qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.reduceAdd, Nat.reduceMul, zero_add] at hA
  push_cast
  linear_combination (2025650*t^3*y^3 - 3264862*t^3*y^2 + 1225158*t^3*y - 1365852*t^3 -
    4154323*t^2*y^3 - 2275027*t^2*y^2 + 2998433*t^2*y - 3482075*t^2 - 4663199*t*y^3 -
    5224949*t*y^2 - 2947752*t*y - 2912964*t + 5248816*y^3 - 7062680*y^2 + 2249356*y + 7919267) *
    hA + (-5431206*t^2*y^3 + 1098518*t^2*y^2 - 1351798*t^2*y + 1379906*t^2 - 503356*t*y^3 +
    9196516*t*y^2 - 4681872*t*y + 6112500*t - 2624408*y^3 + 3531340*y^2 - 1124678*y + 27391640) *
    hB - (2025650*t^6*y^20 - 5290512*t^6*y^19 + 4490020*t^6*y^18 - 4616660*t^6*y^17 +
    4630714*t^6*y^16 - 1225158*t^6*y^15 + 3391502*t^6*y^14 - 1239212*t^6*y^13 - 14054*t^6*y^12 -
    5431206*t^6*y^11 + 1098518*t^6*y^10 - 1351798*t^6*y^9 + 1379906*t^6*y^8 + 5431206*t^6*y^7 -
    1098518*t^6*y^6 + 1351798*t^6*y^5 - 1379906*t^6*y^4 - 5431206*t^6*y^3 + 1098518*t^6*y^2 -
    1351798*t^6*y + 1379906*t^6 - 4154323*t^5*y^20 + 1879296*t^5*y^19 + 5273460*t^5*y^18 -
    2326185*t^5*y^17 + 5757102*t^5*y^16 - 2998433*t^5*y^15 - 672248*t^5*y^14 - 6429350*t^5*y^13 -
    3430917*t^5*y^12 + 1395654*t^5*y^11 + 5945708*t^5*y^10 + 1974492*t^5*y^9 + 1622480*t^5*y^8 +
    3094366*t^5*y^7 - 10562368*t^5*y^6 + 4681872*t^5*y^5 - 6112500*t^5*y^4 - 503356*t^5*y^3 +
    9196516*t^5*y^2 - 4681872*t^5*y + 6112500*t^5 - 4663199*t^4*y^20 - 561750*t^4*y^19 +
    2277197*t^4*y^18 + 4697987*t^4*y^17 + 8137913*t^4*y^16 + 2947752*t^4*y^15 - 1750235*t^4*y^14
    - 9888148*t^4*y^13 - 12835900*t^4*y^12 - 6422466*t^4*y^11 + 4027432*t^4*y^10 +
    5768613*t^4*y^9 + 17628160*t^4*y^8 + 11695926*t^4*y^7 - 6353617*t^4*y^6 - 4165834*t^4*y^5 -
    22901620*t^4*y^4 - 5215418*t^4*y^3 + 4897192*t^4*y^2 - 1124678*t^4*y + 27391640*t^4 +
    5248816*t^3*y^20 - 12311496*t^3*y^19 + 9312036*t^3*y^18 + 421095*t^3*y^17 - 856587*t^3*y^16 -
    2249356*t^3*y^15 - 2670451*t^3*y^14 - 1813864*t^3*y^13 + 435492*t^3*y^12 - 2142873*t^3*y^11 +
    11982487*t^3*y^10 + 2820576*t^3*y^9 - 8916509*t^3*y^8 + 4420070*t^3*y^7 - 7284500*t^3*y^6 +
    654138*t^3*y^5 + 6639312*t^3*y^4 - 4454858*t^3*y^3 + 217213*t^3*y^2 + 1225158*t^3*y -
    1365852*t^3 + 5248816*t^2*y^9 - 12311496*t^2*y^8 + 9312036*t^2*y^7 + 421095*t^2*y^6 -
    856587*t^2*y^5 + 2999460*t^2*y^4 - 14981947*t^2*y^3 + 2834973*t^2*y^2 + 294837*t^2*y -
    722263*t^2 + 5248816*t*y^2 - 12311496*t*y + 9312036*t) * hΦ

/-- A prime dividing a product of primes is one of them. -/
lemma n77_o9_mem_of_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) {L : List ℕ} (hL : ∀ q ∈ L, q.Prime)
    (h : ℓ ∣ L.prod) : ℓ ∈ L := by
  obtain ⟨q, hq, hd⟩ := hℓ.prime.dvd_prod_iff.1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hℓ (hL q hq)).1 hd]

lemma n77_o9_nz_one : n77_o9_NZ 1 := fun p _ T _ ↦ by
  simp [n77_o9_W, n77_o9_c_zero]

/-- Corollary 146 (1): `h = 2^a`, `a ≥ 1` (Theorem 312 (2) with `r = 1`, `N₁ = 1`). -/
lemma n77_o9_nz_two_pow {a : ℕ} (ha : 1 ≤ a) : n77_o9_NZ (2 ^ a) := fun p hp T hT ↦ by
  have := n77_o9_t312_two (a := a) (r := 1) (by omega) odd_one (Or.inl (by rw [zf_N_one]; norm_num))
    (by rwa [mul_one]) hT
  rwa [mul_one] at this

/-- Corollary 146 (2): `h = ℓ^a`, `ℓ ≥ 5`, `a ≥ 1` (Theorem 312 (3) with `r = 1`). -/
lemma n77_o9_nz_prime_pow {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 1 ≤ a) :
    n77_o9_NZ (ℓ ^ a) := fun p hp T hT ↦ by
  have hNM : ¬ (ℓ : ℤ) ∣ n77_o9_Nt 1 * n77_o9_Mt 1 := by
    rw [n77_o9_Nt_one.1, n77_o9_Nt_one.2, mul_one]
    exact fun h ↦ hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have := n77_o9_t312_three (a := a) hℓ hℓ5 (by omega) one_pos (Nat.Prime.not_dvd_one hℓ) hNM
    (by rwa [mul_one]) hT
  rwa [mul_one] at this

/-- Corollary 146 (3): `h = 2^a r`, `a ≥ 1`, `r` odd with `2 ∤ N_r`. -/
lemma n77_o9_nz_two_pow_mul {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hN : ¬ (2 : ℤ) ∣ zf_N r) :
    n77_o9_NZ (2 ^ a * r) := fun _ hp _ hT ↦
  n77_o9_t312_two (by omega) hr (Or.inl hN) hp hT

/-- Corollary 146 (3) for `r ∈ {5, 9, 11, 13, 15}` (through v273 Theorem 304 at `ℓ = 2`). -/
lemma n77_o9_nz_two_pow_mul_list {a r : ℕ} (ha : 1 ≤ a)
    (hr : r ∈ ({5, 9, 11, 13, 15} : Finset ℕ)) : n77_o9_NZ (2 ^ a * r) := fun _ hp _ hT ↦ by
  have hr' : Odd r ∧ 0 < r ∧ ¬ 2 ∣ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  refine n77_o9_t312_hub (by omega) hr'.1 ?_ hp hT
  have hρ := Complex.isPrimitiveRoot_exp r hr'.2.1.ne'
  refine (n77_pp_a_iff_hub hr'.2.1 hr'.2.2 hρ).1 ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact n77_pp_t304_5 Nat.prime_two (by norm_num) hρ
  · exact n77_pp_t304_9 Nat.prime_two (by norm_num) hρ
  · exact n77_pp_t304_11 Nat.prime_two (by norm_num) hρ
  · exact n77_pp_t304_13 Nat.prime_two (by norm_num) hρ
  · exact n77_pp_t304_15 Nat.prime_two (by norm_num) hρ

/-- Corollary 146 (4), first half: `h = 2ℓ^a`, `ℓ ≥ 5`, `ℓ ≠ 17`. -/
lemma n77_o9_nz_two_mul {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 1 ≤ a) (h17 : ℓ ≠ 17) :
    n77_o9_NZ (2 * ℓ ^ a) := fun p hp T hT ↦ by
  have hl2 : ¬ ℓ ∣ 2 := fun h ↦ by have := Nat.le_of_dvd two_pos h; omega
  rw [show 2 * ℓ ^ a = ℓ ^ a * 2 from mul_comm _ _] at hp ⊢
  refine n77_o9_t312_core hℓ hℓ5 (by omega) two_pos hl2 (fun _ D _ _ y t hz hA hB ↦ ?_)
    (fun D _ _ y t hz hA hB ↦ ?_) hp hT
  · have hΦ : y ^ 2 + 1 = 0 := by simpa using n77_o9_cyc_two_pow 1 y (by simpa using hz)
    have hu : y ^ (2 * 2 - 1) = -y := by
      rw [show 2 * 2 - 1 = 2 + 1 from rfl, pow_succ]; linear_combination y * hΦ
    rw [hu] at hB
    have := n77_o9_certR2 y t hΦ hA hB
    rw [CharP.cast_eq_zero_iff D ℓ] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)
  · have hΦ : y ^ 2 + 1 = 0 := by simpa using n77_o9_cyc_two_pow 1 y (by simpa using hz)
    have := n77_o9_certM2 y t hΦ hA hB
    rw [CharP.cast_eq_zero_iff D ℓ] at this
    exact h17 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).1 this)

/-- Corollary 146 (4), second half: `h = 4ℓ^a`, `ℓ ≥ 5`, `ℓ ∉ {17, 41, 73, 89, 3217}`. -/
lemma n77_o9_nz_four_mul {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 1 ≤ a)
    (hex : ℓ ∉ ({17, 41, 73, 89, 3217} : Finset ℕ)) : n77_o9_NZ (4 * ℓ ^ a) := fun p hp T hT ↦ by
  have hl4 : ¬ ℓ ∣ 4 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hex
  rw [show 4 * ℓ ^ a = ℓ ^ a * 4 from mul_comm _ _] at hp ⊢
  refine n77_o9_t312_core hℓ hℓ5 (by omega) (by norm_num) hl4 (fun _ D _ _ y t hz hA hB ↦ ?_)
    (fun D _ _ y t hz hA hB ↦ ?_) hp hT
  · have hΦ : y ^ 4 + 1 = 0 := by simpa using n77_o9_cyc_two_pow 2 y (by simpa using hz)
    have hu : y ^ (2 * 4 - 1) = -y ^ 3 := by
      rw [show 2 * 4 - 1 = 4 + 3 from rfl, pow_add]; linear_combination y ^ 3 * hΦ
    rw [hu] at hB
    have := n77_o9_certR4 y t hΦ hA hB
    rw [CharP.cast_eq_zero_iff D ℓ, show 697 = [17, 41].prod by norm_num] at this
    have := n77_o9_mem_of_dvd hℓ (by norm_num) this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact hex.1 h
    · exact hex.2.1 h
  · have hΦ : y ^ 4 + 1 = 0 := by simpa using n77_o9_cyc_two_pow 2 y (by simpa using hz)
    have := n77_o9_certM4 y t hΦ hA hB
    rw [CharP.cast_eq_zero_iff D ℓ, show 62702547 = [3, 73, 89, 3217].prod by norm_num] at this
    have := n77_o9_mem_of_dvd hℓ (by norm_num) this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h
    · omega
    · exact hex.2.2.1 h
    · exact hex.2.2.2.1 h
    · exact hex.2.2.2.2 h

/-- **v278 Corollary 146 (1)–(4)**: `𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1` for every primitive
`2h`-th root of unity `p₀` (`n77_o9_NZ h`) for (1) `h = 1` and `h = 2^a`, `a ≥ 1`; (2) `h = ℓ^a`,
`ℓ ≥ 5` prime, `a ≥ 1`; (3) `h = 2^a r`, `a ≥ 1`, `r` odd with `2 ∤ N_r`, in particular
`r ∈ {5, 9, 11, 13, 15}`; (4) `h = 2ℓ^a` (`ℓ ≥ 5`, `ℓ ≠ 17`) and `h = 4ℓ^a`
(`ℓ ≥ 5`, `ℓ ∉ {17, 41, 73, 89, 3217}`). For every such `h` (indeed for every `h > 0` with
`n77_o9_NZ h`) and `0 < a < 1`: `|S_{h,k}(z) − 𝒲̃_{[h]}(T₀; p₀)Π(z; h/k)| ≤
C(h/k)|𝒲̃_{[h]}(T₀; p₀)Π(z; h/k)|` for odd `k ≥ k₀` prime to `h`, and
`(1/k)log|S_{h,k}(z)| → Vol(z)/(2πh)` along every sequence of odd `k → ∞` prime to `h`.

Scope: `N_r` is `zf_N r`, the resultant norm of v261 §2 (`Z2Reduce`). In (3) the list
`r ∈ {5, 9, 11, 13, 15}` is not obtained from the values of `N_r` but from v273 Theorem 304 at
`ℓ = 2` (`n77_pp_t304_5`, …) and Theorem 312 (2) in its weak form (`R_r ∉ 𝔓` for one `𝔓 ∣ 2`).
In (4) the exact norms `Ñ₂ = 1`, `M̃₂ = 17`, `Ñ₄ = 17²·41²`, `M̃₄ = 3⁴·73·89·3217` are replaced by
Bezout identities modulo `Φ_{2r}` with the integers `1`, `17`, `17·41`, `3·73·89·3217` on the
right (`n77_o9_certR2`, `n77_o9_certM2`, `n77_o9_certR4`, `n77_o9_certM4`), used in the core of
Theorem 312 (3). Part (5) of the text (every `h ≤ 2000`, `h ≠ 3`) is not included. The
consequence holds for every `h > 0` with `n77_o9_NZ h`, as a separate clause.
[formalises: v278 Corollary 146 (1 and 2 and 3 and 4)] -/
theorem n77_o9_c146 :
    (n77_o9_NZ 1 ∧ ∀ a : ℕ, 1 ≤ a → n77_o9_NZ (2 ^ a)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → n77_o9_NZ (ℓ ^ a)) ∧
    (∀ a r : ℕ, 1 ≤ a → Odd r → ¬ (2 : ℤ) ∣ zf_N r → n77_o9_NZ (2 ^ a * r)) ∧
    (∀ a r : ℕ, 1 ≤ a → r ∈ ({5, 9, 11, 13, 15} : Finset ℕ) → n77_o9_NZ (2 ^ a * r)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → ℓ ≠ 17 → n77_o9_NZ (2 * ℓ ^ a)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → ℓ ∉ ({17, 41, 73, 89, 3217} : Finset ℕ) →
      n77_o9_NZ (4 * ℓ ^ a)) ∧
    (∀ h : ℕ, 0 < h → n77_o9_NZ h → ∀ a : ℝ, 0 < a → a < 1 →
      (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k →
        ‖n77_o9_S h k (cexp (2 * π * I * a)) -
            n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
          C * (h / k) * ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (2 * π * h))))) :=
  ⟨⟨n77_o9_nz_one, fun _ ha ↦ n77_o9_nz_two_pow ha⟩,
    fun _ _ hℓ h5 ha ↦ n77_o9_nz_prime_pow hℓ h5 ha,
    fun _ _ ha hr hN ↦ n77_o9_nz_two_pow_mul ha hr hN,
    fun _ _ ha hr ↦ n77_o9_nz_two_pow_mul_list ha hr,
    fun _ _ hℓ h5 ha h17 ↦ n77_o9_nz_two_mul hℓ h5 ha h17,
    fun _ _ hℓ h5 ha hex ↦ n77_o9_nz_four_mul hℓ h5 ha hex,
    fun _ hh hnz _ h0 h1 ↦ n77_o9_c146_conseq hh hnz h0 h1⟩

end MockTheta.N77
