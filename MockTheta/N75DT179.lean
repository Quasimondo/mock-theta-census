module

public import MockTheta.N75DT178b
public import MockTheta.N75DT177
public import MockTheta.N74BP166b
public import MockTheta.K159P155
import Mathlib.Tactic

/-!
# v177 Theorem 179: the radial limit at the roots of odd order

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, `γ_n = s₂^n q^{E₂(n)}/(−q)_n`
(`n75_d_gam179`) with `E₂(n) = (cn² + en)/2`, `f = Σ_n γ_n I_n` (`n75_d_f179`) with `I_n` of
Theorem 178. If `log²2·c/(2(ac − b²)) < π²/(2a + 1)`, then `f(ζe^{−t}) → f°(ζ)`
(`n75_d_thm179`).

Proof as in the text: `I_n = L_n + T_n` (Theorem 178). By Lemma P166 (a), `1/|(−q)_n|` is bounded
and at most `C·ϑ₁^n` with `ϑ₁ < 1` while `nt` is bounded (`n75_d_poch179`); so `|γ_n| ≤ C·ϑ^n`
uniformly (`n75_d_gam179_dom`), `Σ γ_n T_n → 0` (`n75_d_T179`), and in `Σ γ_n L_n` dominated
convergence applies with `γ_n → s₂^n ζ^{E₂(n)}/(−ζ; ζ)_n` and `L_n → A_n(0)/3`. The sum over
`n = s + Nl` is geometric by Lemma P155 (`n75_d_limit_sum179`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `γ_n = s₂^n q^{E₂(n)}/(−q)_n` at `q = ζe^{−t}`, `E₂(n) = (cn² + en)/2`. -/
def n75_d_gam179 (ζ : ℂ) (c e : ℤ) (s : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  s ^ n * (ζ * (Real.exp (-t) : ℂ)) ^ n75_d_E1 c e n /
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n

/-- `f(ζe^{−t}) = Σ_n γ_n I_n` (the double sum of the text, summed over `m` first). -/
def n75_d_f179 (ζ : ℂ) (a b c d e : ℤ) (s : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, n75_d_gam179 ζ c e s t n * n75_d_I178 ζ a b d t n

/-- `f°(ζ) = (1/3)·(1/(1 − s₂/2))·Σ_{r,s<N} (−1)^r s₂^s ζ^{E(r,s)} (−ζ; ζ)_r/(−ζ; ζ)_s`. -/
def n75_d_fcirc179 (N : ℕ) [NeZero N] (ζ : ℂ) (a b c d e : ℤ) (s₂ : ℂ) : ℂ :=
  1 / 3 * (1 / (1 - s₂ / 2)) * ∑ j : ZMod N, ∑ i : ZMod N, (-1) ^ i.val * s₂ ^ j.val *
    ζ ^ (n75_d_E1 a d i.val + b * i.val * j.val + n75_d_E1 c e j.val) *
      qPochhammer (-ζ) ζ i.val / qPochhammer (-ζ) ζ j.val

/-- A function on `ℕ` whose restrictions to the residue classes mod `N` are absolutely summable
is summable. -/
lemma n75_d_summable_res {N : ℕ} [NeZero N] {f : ℕ → ℂ}
    (h : ∀ j : ZMod N, Summable (fun k : ℕ ↦ ‖f (j.val + N * k)‖)) : Summable f := by
  set G : ZMod N × ℕ → ℂ := fun p ↦ f (p.1.val + N * p.2) with hG
  have hGs : Summable G := by
    refine Summable.of_norm ?_
    exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨h, Summable.of_finite⟩
  have := (Nat.residueClassesEquiv N).summable_iff.2 hGs
  refine this.congr fun m ↦ ?_
  simp only [hG, Function.comp_apply, Nat.residueClassesEquiv, Equiv.coe_fn_mk,
    ZMod.val_natCast]
  rw [Nat.mod_add_div]

/-- `‖(ζe^{−t})^E‖ = e^{−tE}`. -/
lemma n75_d_norm_qpow {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (E : ℤ) :
    ‖(ζ * (Real.exp (-t) : ℂ)) ^ E‖ = Real.exp (-(t * E)) := by
  rw [norm_zpow, norm_mul, hζ.norm'_eq_one hN.ne', one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_intCast, ← Real.exp_mul]
  ring_nf

/-! ### Lemma P166 (a): `1/|(−q)_n|` -/

/-- From Lemma P166 (a): `1/|(−q)_n| ≤ e^C`, and `1/|(−q)_n| ≤ e^C·ϑ₁^n` with
`ϑ₁ = e^{−log(1+e^{−NT})/N} < 1` when `nt ≤ T`. -/
lemma n75_d_poch179 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      0 < ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n‖ ∧
      1 / ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n‖ ≤
        Real.exp C ∧
      ∀ T : ℝ, 0 ≤ T → (n : ℝ) * t ≤ T →
        1 / ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n‖ ≤
          Real.exp C * Real.exp (-(Real.log (1 + Real.exp (-(N * T))) / N)) ^ n := by
  obtain ⟨C, hC, h⟩ := (MockTheta.N74.n74_b_lemmaP166 hN hζ).1
  refine ⟨C, hC, fun t ht n ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set P := qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n with hP
  have hq : ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
    rw [norm_mul, hζ.norm'_eq_one hN.pos.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hP0 : P ≠ 0 := by
    rw [hP, qPochhammer, Finset.prod_ne_zero_iff]
    intro i _ h0
    have h1 : ‖-(ζ * (Real.exp (-t) : ℂ)) * (ζ * (Real.exp (-t) : ℂ)) ^ i‖ < 1 := by
      rw [norm_mul, norm_pow, norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt
        hq
    rw [sub_eq_zero] at h0
    rw [← h0, norm_one] at h1
    exact lt_irrefl _ h1
  have hPpos : 0 < ‖P‖ := norm_pos_iff.2 hP0
  have hcast : ((Real.exp (-t) : ℝ) : ℂ) = cexp (-(t : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  set I := ∫ s in (0 : ℝ)..n * t, Real.log (1 + Real.exp (-(N * s))) with hI
  have hlog := h t ht n
  rw [← hcast, ← hP, ← hI] at hlog
  have hlow : I / (N * t) - C ≤ Real.log ‖P‖ := by
    have := (abs_le.1 hlog).1
    rw [one_div_mul_eq_div] at this
    linarith
  -- `1/‖P‖ ≤ e^C·e^{−I/(Nt)}`
  have hbase : 1 / ‖P‖ ≤ Real.exp C * Real.exp (-(I / (N * t))) := by
    rw [← Real.exp_add, div_le_iff₀ hPpos, ← Real.exp_log hPpos, ← Real.exp_add]
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.2 (by linarith)
  have hnt : 0 ≤ (n : ℝ) * t := by positivity
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hnt fun s _ ↦
    Real.log_nonneg (by linarith [Real.exp_pos (-(N * s))])
  refine ⟨hPpos, hbase.trans ?_, fun T hT hTn ↦ hbase.trans ?_⟩
  · refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ I / (N * t) := by positivity
    linarith
  · -- `I ≥ nt·log(1 + e^{−NT})`
    set L := Real.log (1 + Real.exp (-(N * T))) with hL
    have hIL : (n * t) * L ≤ I := by
      have h1 : ∫ _ in (0 : ℝ)..n * t, L ≤ I := by
        refine intervalIntegral.integral_mono_on hnt intervalIntegrable_const ?_ ?_
        · refine Continuous.intervalIntegrable ?_ _ _
          exact (by fun_prop : Continuous fun s : ℝ ↦ 1 + Real.exp (-(N * s))).log
            fun s ↦ by positivity
        · intro s hs
          refine Real.log_le_log (by positivity) ?_
          have : N * s ≤ N * T := by nlinarith [hs.2]
          linarith [Real.exp_le_exp.2 (neg_le_neg this)]
      simpa [intervalIntegral.integral_const] using h1
    gcongr
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have : n * (L / N) * (N * t) = (n * t) * L := by field_simp
    linarith

/-! ### The terms `γ_n` -/

lemma n75_d_norm_gam179 {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) {s : ℂ} (hs : s = 1 ∨ s = -1) (t : ℝ) (n : ℕ) :
    ‖n75_d_gam179 ζ c e s t n‖ = Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) /
      ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n‖ := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [n75_d_gam179, norm_div, norm_mul, norm_pow, hs1, one_pow, one_mul,
    n75_d_norm_qpow hN hζ]
  have h2 := n75_d_E1_two hce n
  have h2' : (2 : ℝ) * (n75_d_E1 c e n : ℝ) = c * (n : ℝ) ^ 2 + e * n := by exact_mod_cast h2
  congr 2
  linear_combination (-t / 2) * h2'

/-- The domination: `|γ_n|·e^{Knt} ≤ C·ϑ^n` for `0 < t ≤ 1`. -/
lemma n75_d_gam179_dom {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 < c) (hce : Even (c + e)) {s : ℂ} (hs : s = 1 ∨ s = -1) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ϑ : ℝ, 0 < C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_gam179 ζ c e s t n‖ * Real.exp (K * (n * t)) ≤ C * ϑ ^ n := by
  obtain ⟨C₀, hC₀, hP⟩ := n75_d_poch179 hN hζ
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set K' := K + |(e : ℝ)| / 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set T := max 1 (4 * K' / c) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : 4 * K' / c ≤ T := le_max_right _ _
  set ϑ₁ := Real.exp (-(Real.log (1 + Real.exp (-(N * T))) / N)) with hϑ₁
  set ϑ₂ := Real.exp (-(T * c / 4)) with hϑ₂
  have hϑ₁0 : 0 ≤ ϑ₁ := (Real.exp_pos _).le
  have hϑ₁1 : ϑ₁ < 1 := by
    rw [hϑ₁, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos (Real.log_pos (by linarith [Real.exp_pos (-(N * T))])) hNr
  have hϑ₂1 : ϑ₂ < 1 := Real.exp_lt_one_iff.2 (by
    have := mul_pos (by linarith : (0 : ℝ) < T) hc'; linarith)
  refine ⟨Real.exp C₀ * Real.exp (K' * T), max ϑ₁ ϑ₂, by positivity, le_max_of_le_left hϑ₁0,
    max_lt hϑ₁1 hϑ₂1, fun t ht ht1 n ↦ ?_⟩
  obtain ⟨hPpos, hP1, hPT⟩ := hP t ht n
  set Pn := ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n‖ with hPn
  have hnt : 0 ≤ (n : ℝ) * t := by positivity
  have key : ‖n75_d_gam179 ζ c e s t n‖ * Real.exp (K * (n * t)) ≤
      Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) * (1 / Pn) := by
    rw [n75_d_norm_gam179 hN.pos hζ hce hs, ← hPn, div_mul_eq_mul_div, ← Real.exp_add,
      mul_one_div]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hPpos.le
    have h1 : 0 ≤ |(e : ℝ)| + e := by linarith [neg_abs_le (e : ℝ)]
    rw [hK']
    nlinarith [mul_nonneg h1 hnt]
  have hC1 : 1 ≤ Real.exp (K' * T) := Real.one_le_exp (by positivity)
  refine key.trans ?_
  rcases le_or_gt ((n : ℝ) * t) T with h | h
  · have he : Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) ≤ Real.exp (K' * T) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ t * c * n ^ 2 / 2 := by positivity
      nlinarith
    calc _ ≤ Real.exp (K' * T) * (Real.exp C₀ * ϑ₁ ^ n) :=
          mul_le_mul he (hPT T (by linarith) h) (by positivity) (by positivity)
      _ = Real.exp C₀ * Real.exp (K' * T) * ϑ₁ ^ n := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hn : T < n := by nlinarith
    have hcn : 4 * K' ≤ c * n := by
      rw [div_le_iff₀ hc'] at hT2; nlinarith
    have hex : -(t * c * n ^ 2 / 2) + K' * (n * t) ≤ -(T * c / 4) * n := by
      have h1 : -(t * c * n ^ 2 / 2) + K' * (n * t) ≤ -((n * t) * (c * n / 4)) := by
        nlinarith
      have h2 : T * (c * n / 4) ≤ (n * t) * (c * n / 4) :=
        mul_le_mul_of_nonneg_right h.le (by positivity)
      nlinarith
    have h3 : Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) ≤ ϑ₂ ^ n := by
      rw [hϑ₂, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ϑ₂ ^ n * Real.exp C₀ := mul_le_mul h3 hP1 (by positivity) (by positivity)
      _ ≤ max ϑ₁ ϑ₂ ^ n * (Real.exp C₀ * Real.exp (K' * T)) := by
          gcongr
          · exact le_max_right _ _
          · exact le_mul_of_one_le_right (Real.exp_pos _).le hC1
      _ = _ := by ring

/-! ### The part `Σ γ_n T_n` -/

section Main

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e)) (hD : 0 < a * c - b ^ 2)
  {s : ℂ} (hs : s = 1 ∨ s = -1)
include hN hζ ha had hce hD hs

/-- The part `Σ γ_n T_n`: pointwise bound. -/
lemma n75_d_T179_pt : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_gam179 ζ c e s t n * (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)‖ ≤
        A / t * Real.exp (-((π ^ 2 / (2 * a + 1) -
          Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2))) / (N ^ 2 * t))) * Real.exp (-t) ^ n := by
  obtain ⟨C, C₁, hC, hC₁, hT0, -⟩ := n75_d_thm178 (b := b) hN hζ ha had
  obtain ⟨C₀, hC₀, hP⟩ := n75_d_poch179 hN hζ
  have hT := fun t ht ht1 n ↦ (hT0 t ht ht1 n).2.2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show (0 : ℤ) < a by linarith)
  have hD' : (0 : ℝ) < a * c - b ^ 2 := by exact_mod_cast hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  set l := Real.log 2 with hl
  set D : ℝ := a * c - b ^ 2 with hDdef
  set Q := l ^ 2 * c / (2 * D) with hQ
  set P := π ^ 2 / (2 * a + 1) with hP'
  set K := C₁ + |(e : ℝ)| / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set α := D / (2 * a) with hα
  have hα0 : 0 < α := by positivity
  set β := K + 1 - b * l / a with hβ
  set K₂ := β ^ 2 / (4 * α) + l ^ 2 / (2 * a) - Q with hK₂
  refine ⟨Real.exp C₀ * C * Real.exp K₂, by positivity, fun t ht ht1 n ↦ ?_⟩
  set τ : ℝ := N ^ 2 * t with hτ
  have hτ0 : 0 < τ := by positivity
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set V : ℝ := N * v with hV
  have hvV : v ≤ V := by rw [hV]; nlinarith
  set R := l ^ 2 / (2 * a) - b * l / a * V - α * V ^ 2 with hR
  have hMR : n75_d_M a b V - c * V ^ 2 / 2 ≤ R := n75_d_M_sub_le c ha0
  have hRQ : R - Q ≤ 0 := by
    have e : Q - R = (l * b + D * V) ^ 2 / (2 * a * D) := by
      rw [hQ, hR, hα]; field_simp; ring
    have : 0 ≤ Q - R := by rw [e]; positivity
    linarith
  have hRQt : (R - Q) / τ ≤ R - Q := by
    rw [div_le_iff₀ hτ0]; nlinarith
  have hquad : K * V + (R - Q) ≤ K₂ - V := by
    have e : K₂ - V - (K * V + (R - Q)) = (2 * α * V - β) ^ 2 / (4 * α) := by
      rw [hK₂, hR, hβ]; field_simp; ring
    have : 0 ≤ (2 * α * V - β) ^ 2 / (4 * α) := by positivity
    linarith
  have hKv : K * v ≤ K * V := mul_le_mul_of_nonneg_left hvV hK0
  obtain ⟨hPpos, hP1, -⟩ := hP t ht n
  have hgam1 : ‖n75_d_gam179 ζ c e s t n‖ ≤
      Real.exp C₀ * Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) := by
    rw [n75_d_norm_gam179 hN.pos hζ hce hs, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hP1 (Real.exp_pos _).le
  rw [norm_mul]
  have hTn := hT t ht ht1 n
  have hexp : -(t * (c * n ^ 2 + e * n) / 2) + C₁ * v + (n75_d_M a b V - P) / τ ≤
      -((P - Q) / τ) + K₂ + -t * n := by
    have h1 : t * (c * n ^ 2) / 2 = c * V ^ 2 / 2 / τ := by rw [hV, hv, hτ]; field_simp
    have h2 : -(t * e * n / 2) ≤ |(e : ℝ)| / 2 * v := by
      have h := mul_le_mul_of_nonneg_right (neg_le_abs (e : ℝ)) hv0
      have e1 : -(t * e * n / 2) = -(e : ℝ) * v / 2 := by rw [hv]; ring
      rw [e1]; linarith
    have h3 : (n75_d_M a b V - P) / τ =
        (n75_d_M a b V - c * V ^ 2 / 2 - R) / τ + c * V ^ 2 / 2 / τ + (R - Q) / τ -
          (P - Q) / τ := by
      ring
    have h4 : (n75_d_M a b V - c * V ^ 2 / 2 - R) / τ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hτ0.le
    have h5 : -(t * (c * n ^ 2 + e * n) / 2) = -(t * (c * n ^ 2) / 2) - t * e * n / 2 := by ring
    rw [h3, h5, h1]
    have : -t * n = -v := by rw [hv]; ring
    rw [this]
    have hKv' : K * v = C₁ * v + |(e : ℝ)| / 2 * v := by rw [hK]; ring
    linarith
  calc ‖n75_d_gam179 ζ c e s t n‖ * ‖n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n‖ ≤
      Real.exp C₀ * Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) *
        (C / t * Real.exp (C₁ * v) * Real.exp ((n75_d_M a b V - P) / τ)) :=
        mul_le_mul hgam1 hTn (norm_nonneg _) (by positivity)
    _ = Real.exp C₀ * C / t * Real.exp (-(t * (c * n ^ 2 + e * n) / 2) + C₁ * v +
          (n75_d_M a b V - P) / τ) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp C₀ * C / t * Real.exp (-((P - Q) / τ) + K₂ + -t * n) := by gcongr
    _ = _ := by
        rw [Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
        rw [show (n : ℝ) * -t = -t * n by ring]
        ring

/-- `Σ γ_n T_n`: summable, and tends to `0`. -/
lemma n75_d_T179
    (hyp : Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 → Summable (fun n : ℕ ↦ n75_d_gam179 ζ c e s t n *
      (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n))) ∧
    Tendsto (fun t ↦ ∑' n : ℕ, n75_d_gam179 ζ c e s t n *
        (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, hpt⟩ := n75_d_T179_pt hN hζ ha had hce hD hs
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
    nlinarith
  set δ := (π ^ 2 / (2 * a + 1) - Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2))) / N ^ 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by positivity)
  have hδt : ∀ t : ℝ, (π ^ 2 / (2 * a + 1) - Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2))) /
      (N ^ 2 * t) = δ / t := fun t ↦ by rw [hδ, div_div]
  simp only [hδt] at hpt
  have hgeo : ∀ t : ℝ, 0 < t → Summable (fun n : ℕ ↦ Real.exp (-t) ^ n) := fun t ht ↦
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  have hsum : ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n : ℕ ↦ n75_d_gam179 ζ c e s t n *
        (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)) :=
    fun t ht ht1 ↦ Summable.of_norm_bounded ((hgeo t ht).mul_left _) (hpt t ht ht1)
  refine ⟨hsum, ?_⟩
  have hbd : ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 → ‖∑' n : ℕ, n75_d_gam179 ζ c e s t n *
      (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)‖ ≤
        2 * A / δ ^ 2 * ((δ / t) ^ 2 * Real.exp (-(δ / t))) := by
    intro t ht ht1
    have ht1' : t ≤ 1 := by nlinarith
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded
      ((hgeo t ht).mul_left _) (hpt t ht ht1)).norm).trans ?_
    refine (Summable.tsum_le_tsum (hpt t ht ht1) (Summable.of_norm_bounded
      ((hgeo t ht).mul_left _) (hpt t ht ht1)).norm ((hgeo t ht).mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))]
    have hge := n75_d_one_sub_exp_ge ht ht1'
    have hpos : 0 < 1 - Real.exp (-t) := by linarith
    calc A / t * Real.exp (-(δ / t)) * (1 - Real.exp (-t))⁻¹ ≤
        A / t * Real.exp (-(δ / t)) * (2 / t) := by
          gcongr
          rw [inv_le_comm₀ hpos (by positivity), inv_div]; exact hge
      _ = _ := by field_simp
  have hlim : Tendsto (fun t : ℝ ↦ 2 * A / δ ^ 2 * ((δ / t) ^ 2 * Real.exp (-(δ / t))))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ δ / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ0
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1).const_mul
      (2 * A / δ ^ 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / N ^ 2 by positivity)] with t ht
  refine hbd t ht.1 ?_
  have := ht.2.le
  rw [le_div_iff₀ (by positivity)] at this
  linarith

end Main

/-! ### The limits of the terms -/

lemma n75_d_gam179_zero (ζ : ℂ) (c e : ℤ) (s : ℂ) (n : ℕ) :
    n75_d_gam179 ζ c e s 0 n = s ^ n * ζ ^ n75_d_E1 c e n / qPochhammer (-ζ) ζ n := by
  simp [n75_d_gam179]

/-- `γ_n(t) → s₂^n ζ^{E₂(n)}/(−ζ; ζ)_n`. -/
lemma n75_d_gam179_tendsto {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (c e : ℤ)
    (s : ℂ) (n : ℕ) :
    Tendsto (fun t ↦ n75_d_gam179 ζ c e s t n) (𝓝[>] 0) (𝓝 (n75_d_gam179 ζ c e s 0 n)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  have hg : Continuous (fun t : ℝ ↦ ζ * (Real.exp (-t) : ℂ)) := by fun_prop
  have hP : Continuous (fun t : ℝ ↦
      qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n) := by
    unfold qPochhammer
    exact continuous_finsetProd _ fun i _ ↦ by fun_prop
  have hP0 : qPochhammer (-(ζ * (Real.exp (-(0 : ℝ)) : ℂ))) (ζ * (Real.exp (-(0 : ℝ)) : ℂ)) n ≠
      0 := by
    simpa using ((MockTheta.K159.lemmaP155 hN hζ).1 0 n).2
  have hc : ContinuousAt (fun t ↦ n75_d_gam179 ζ c e s t n) 0 := by
    unfold n75_d_gam179
    refine ContinuousAt.div (continuousAt_const.mul ?_) hP.continuousAt hP0
    exact hg.continuousAt.zpow₀ _ (Or.inl (by simpa using hζ0))
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `L_n(t) → A_n(0)/3` as `t → 0⁺`, for fixed `n`. -/
lemma n75_d_L178_tendsto {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b d : ℤ} (ha : 1 ≤ a) (had : Even (a + d)) (n : ℕ) :
    Tendsto (fun t ↦ n75_d_L178 N ζ a b d t n) (𝓝[>] 0) (𝓝 (n75_d_A178 N ζ a b d n 0 / 3)) := by
  set r : ℝ → ℂ := fun t ↦ n75_d_A178 N ζ a b d n (n * t) /
    (1 + 2 * (Real.exp (-(b * N * (n * t))) : ℂ)) with hr
  have hr0 : Tendsto r (𝓝[>] 0) (𝓝 (n75_d_A178 N ζ a b d n 0 / 3)) := by
    have hc : ContinuousAt r 0 := by
      refine ContinuousAt.div ?_ (by fun_prop) ?_
      · unfold n75_d_A178
        exact (continuous_finsetSum _ fun i _ ↦ by fun_prop).continuousAt
      · simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one]; norm_num
    have e : r 0 = n75_d_A178 N ζ a b d n 0 / 3 := by
      simp only [hr, mul_zero, neg_zero, Real.exp_zero, ofReal_one]; norm_num
    rw [← e]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun t ↦ n75_d_L178 N ζ a b d t n - r t) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨-, -, -, -, -, hlim⟩ := n75_d_thm178 (b := b) hN hζ ha had
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨t₁, ht₁, h⟩ := hlim 1 zero_le_one (ε / 2) (by positivity)
    refine ⟨min t₁ (1 / (n + 1)), lt_min ht₁ (by positivity), fun t ht hdt ↦ ?_⟩
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdt
    have hnt : (n : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (n + 1) := (hdt.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    rw [dist_zero_right]
    exact (h t ht0 (hdt.trans_le (min_le_left _ _)).le n hnt).trans_lt (by linarith)
  simpa using hd.add hr0

/-! ### The value of the limit -/

lemma n75_d_zpow_N {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (x y : ℤ) :
    ζ ^ (x + N * y) = ζ ^ x := by
  rw [zpow_add₀ (hζ.ne_zero hN.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]

/-- The limit of the term `n = j + Nk` is `(s₂/2)^k` times the term `n = j`. -/
lemma n75_d_term179_block {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (hce : Even (c + e)) {s : ℂ} (hs : s = 1 ∨ s = -1) (j k : ℕ) :
    n75_d_gam179 ζ c e s 0 (j + N * k) * (n75_d_A178 N ζ a b d (j + N * k) 0 / 3) =
      (s / 2) ^ k * (n75_d_gam179 ζ c e s 0 j * (n75_d_A178 N ζ a b d j 0 / 3)) := by
  have hP := MockTheta.K159.lemmaP155 hN hζ
  rw [n75_d_gam179_zero, n75_d_gam179_zero]
  obtain ⟨m, hm⟩ := n75_d_E1_block hN hce j k
  have hE : ζ ^ n75_d_E1 c e (j + N * k) = ζ ^ n75_d_E1 c e j := by
    rw [show n75_d_E1 c e (j + N * k) = n75_d_E1 c e j + N * m by linarith,
      n75_d_zpow_N hN.pos hζ]
  have hpo : qPochhammer (-ζ) ζ (j + N * k) = 2 ^ k * qPochhammer (-ζ) ζ j := by
    rw [add_comm]; exact (hP.1 k j).1
  have hsg : s ^ (j + N * k) = s ^ k * s ^ j := by rw [add_comm]; exact hP.2.2.1 s hs k j
  have hA : n75_d_A178 N ζ a b d (j + N * k) 0 = n75_d_A178 N ζ a b d j 0 := by
    unfold n75_d_A178
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 3
    have : n75_d_E1 a d i.val + b * i.val * ((j + N * k : ℕ) : ℤ) =
        n75_d_E1 a d i.val + b * i.val * j + N * (b * i.val * k) := by push_cast; ring
    rw [this, n75_d_zpow_N hN.pos hζ]
  have h0 := (hP.1 0 j).2
  rw [hE, hpo, hsg, hA, div_pow]
  field_simp

/-- `Σ_n s₂^n ζ^{E₂(n)}/(−ζ; ζ)_n·A_n(0)/3 = f°(ζ)`. -/
lemma n75_d_limit_sum179 {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (hce : Even (c + e)) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Summable (fun n ↦ n75_d_gam179 ζ c e s 0 n * (n75_d_A178 N ζ a b d n 0 / 3)) ∧
    ∑' n, n75_d_gam179 ζ c e s 0 n * (n75_d_A178 N ζ a b d n 0 / 3) =
      n75_d_fcirc179 N ζ a b c d e s := by
  have hs2 : ‖s / 2‖ < 1 := by rcases hs with rfl | rfl <;> norm_num
  set F := fun n ↦ n75_d_gam179 ζ c e s 0 n * (n75_d_A178 N ζ a b d n 0 / 3) with hF
  have hblk : ∀ j : ZMod N, (fun k : ℕ ↦ F (j.val + N * k)) =
      fun k ↦ (s / 2) ^ k * F j.val := fun j ↦ funext fun k ↦
    n75_d_term179_block hN hζ hce hs j.val k
  have hsum : Summable F := by
    refine n75_d_summable_res (N := N) fun j ↦ ?_
    have h := congrFun (hblk j)
    simp only [h, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hs2).mul_right _
  refine ⟨hsum, ?_⟩
  rw [Nat.sumByResidueClasses hsum N]
  simp only [hblk, tsum_mul_right, tsum_geometric_of_norm_lt_one hs2]
  rw [n75_d_fcirc179, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hF]
  simp only
  rw [n75_d_gam179_zero, n75_d_A178, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  rw [zpow_add₀ hζ0 (n75_d_E1 a d i.val + b * i.val * j.val)]
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, ofReal_one, mul_one]
  ring

/-- **Theorem 179** of v177: if `log²2·c/(2(ac − b²)) < π²/(2a + 1)`, then at every root of
unity `ζ` of odd order `N`, `f(ζe^{−t}) → f°(ζ) = (1/3)·(1/(1 − s₂/2))·Σ_{0≤r,s<N} (−1)^r s₂^s
ζ^{E(r,s)}(−ζ; ζ)_r/(−ζ; ζ)_s`; in particular `f` is bounded on the radius.

Scope: `ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, integers `a ≥ 1`, `b, c, d,
e` with `a + d`, `c + e` even and `ac − b² > 0`, `s₂ = ±1`; `f = Σ_n γ_n I_n` (`n75_d_f179`) with
`γ_n = s₂^n q^{E₂(n)}/(−q)_n` and `I_n = Σ_m (−1)^m q^{E₁(m)+bmn}(−q)_m` (Theorem 178); `f°(ζ)` is
`n75_d_fcirc179` (sums over `ZMod N`). Hypotheses that differ: the double sum is summed over `m`
first (`f = Σ_n γ_n I_n`, as in the text's proof); the hypothesis `ac − b² > 0` is explicit (the
text's quotient needs it). Boundedness is the existence of the limit. Not formalised: nothing.
[formalises: v177 Theorem 179] -/
theorem n75_d_thm179 {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hyp : Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n : ℕ ↦ n75_d_gam179 ζ c e s t n * n75_d_I178 ζ a b d t n)) ∧
    Tendsto (fun t ↦ n75_d_f179 ζ a b c d e s t) (𝓝[>] 0)
      (𝓝 (n75_d_fcirc179 N ζ a b c d e s)) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  obtain ⟨hTs, hTl⟩ := n75_d_T179 hN hζ ha had hce hD hs hyp
  obtain ⟨CL, C₁, hCL, hC₁, hL0, -⟩ := n75_d_thm178 (b := b) hN hζ ha had
  have hL := fun t ht ht1 n ↦ (hL0 t ht ht1 n).2.1
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hdom⟩ := n75_d_gam179_dom hN hζ hc hce hs hC₁.le
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
    nlinarith
  have hbd : ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_gam179 ζ c e s t n * n75_d_L178 N ζ a b d t n‖ ≤ CL * C * ϑ ^ n := by
    intro t ht ht1 n
    have ht1' : t ≤ 1 := by nlinarith
    rw [norm_mul]
    calc ‖n75_d_gam179 ζ c e s t n‖ * ‖n75_d_L178 N ζ a b d t n‖ ≤
        ‖n75_d_gam179 ζ c e s t n‖ * (CL * Real.exp (C₁ * (n * t))) :=
          mul_le_mul_of_nonneg_left (hL t ht ht1 n) (norm_nonneg _)
      _ = CL * (‖n75_d_gam179 ζ c e s t n‖ * Real.exp (C₁ * (n * t))) := by ring
      _ ≤ CL * (C * ϑ ^ n) := mul_le_mul_of_nonneg_left (hdom t ht ht1' n) hCL.le
      _ = _ := by ring
  have hgeo : Summable (fun n : ℕ ↦ CL * C * ϑ ^ n) :=
    (summable_geometric_of_lt_one hϑ0 hϑ1).mul_left _
  have hLs : ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n : ℕ ↦ n75_d_gam179 ζ c e s t n * n75_d_L178 N ζ a b d t n) :=
    fun t ht ht1 ↦ Summable.of_norm_bounded hgeo (hbd t ht ht1)
  have hsplit : ∀ t : ℝ, ∀ n : ℕ,
      n75_d_gam179 ζ c e s t n * n75_d_I178 ζ a b d t n = n75_d_gam179 ζ c e s t n *
        n75_d_L178 N ζ a b d t n + n75_d_gam179 ζ c e s t n *
          (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n) :=
    fun _ _ ↦ by ring
  refine ⟨fun t ht ht1 ↦ by
    simpa only [← hsplit t] using (hLs t ht ht1).add (hTs t ht ht1), ?_⟩
  have hmain : Tendsto (fun t ↦ ∑' n : ℕ, n75_d_gam179 ζ c e s t n * n75_d_L178 N ζ a b d t n)
      (𝓝[>] 0) (𝓝 (∑' n : ℕ, n75_d_gam179 ζ c e s 0 n * (n75_d_A178 N ζ a b d n 0 / 3))) := by
    refine tendsto_tsum_of_dominated_convergence hgeo (fun n ↦ ?_) ?_
    · exact (n75_d_gam179_tendsto hN hζ c e s n).mul (n75_d_L178_tendsto hN hζ ha had n)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / N ^ 2 by positivity)] with t ht
      refine hbd t ht.1 ?_
      have := ht.2.le
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  rw [(n75_d_limit_sum179 hN hζ hce hs).2] at hmain
  have hfe : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∑' n : ℕ, n75_d_gam179 ζ c e s t n * n75_d_L178 N ζ a b d t n) +
        (∑' n : ℕ, n75_d_gam179 ζ c e s t n *
          (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)) =
      n75_d_f179 ζ a b c d e s t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / N ^ 2 by positivity)] with t ht
    have ht1 : (N : ℝ) ^ 2 * t ≤ 1 := by
      have := ht.2.le
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [n75_d_f179, ← (hLs t ht.1 ht1).tsum_add (hTs t ht.1 ht1)]
    exact tsum_congr fun n ↦ (hsplit t n).symm
  simpa using (hmain.add hTl).congr' hfe

end MockTheta.N75
