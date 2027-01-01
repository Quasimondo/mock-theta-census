module

public import MockTheta.N69FP275
public import MockTheta.N48EP274
import Mathlib.Tactic

/-!
# v220, v221: the series `v₁`, `P` and the termwise bounds near a root of unity

`v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m` and `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}`
(the two series of Ramanujan's identity (L1) of v220), and the functions
`E^ε(Y; σ) = −Y²/8 + ½·Re[(Li₂(ε) − Li₂(ε·e^{−Yτ₁}))/τ₁]` (`E^{−1} = E⁺`, `E^1 = E⁻`).

The proofs of Lemma P276 (a), (b) of v220 and P279 of v221 bound the series termwise:
for `q = ζe^{−τ}` near a root of unity `ζ` the `m`-th term of `P` is at most
`(2/t)^C·exp(E^ε(4νmt; σ)/(ν²t))` by Lemma P274 (a) of v220 (`n75_b1_sharpP`), and that of `v₁`
at most `(2/t)^C·exp(E^{ε′}(2νmt; σ)/(ν²t))` by Lemma P277 of v221 (`n75_b1_sharpV`); a bound
`E ≤ B` on the relevant set of `σ` then gives `C·t^{−C}·e^{B/(ν²t)}` for the whole series, since
only `O(1/t)` terms have `Y < 6` and the others decay (`E ≤ −Y²/8 + π²/6`).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N52 MockTheta.N69 MockTheta.N48

/-- `v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m`. -/
def n75_b1_v1 (q : ℂ) : ℂ :=
  ∑' m : ℕ, q ^ (m * (m + 1) / 2) * (∏ k ∈ Finset.Icc 1 m, (1 + q ^ (2 * k)))⁻¹

/-- `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}`, written with the index `m + 1`. -/
def n75_b1_P (q : ℂ) : ℂ :=
  ∑' m : ℕ, (-1) ^ m * q ^ (2 * (m + 1) ^ 2) *
    (∏ k ∈ range (2 * (m + 1)), (1 + q ^ (2 * k + 1)))⁻¹

/-- `E^ε(Y; σ) = −Y²/8 + ½·Re[(Li₂(ε) − Li₂(ε·e^{−Yτ₁}))/τ₁]`, `τ₁ = 1 + iσ`. -/
def n75_b1_E (ε : ℂ) (Y σ : ℝ) : ℝ :=
  -Y ^ 2 / 8 + ((Li2 ε - Li2 (ε * cexp (-(Y : ℂ) * (1 + σ * I)))) / (1 + σ * I)).re / 2

lemma n75_b1_E_neg_one (Y σ : ℝ) : n75_b1_E (-1) Y σ = n69_f_Ep Y σ := by
  rw [n75_b1_E, n69_f_Ep, n48_e_Li2_neg_one, neg_one_mul,
    show -((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-(Y : ℂ) * (1 + σ * I))) =
      -(Li2 (-cexp (-(Y : ℂ) * (1 + σ * I))) + (π : ℂ) ^ 2 / 12) by ring]
  simp only [neg_div, Complex.neg_re]; ring

lemma n75_b1_E_one (Y σ : ℝ) : n75_b1_E 1 Y σ = n52_ca_Em Y σ := by
  rw [n75_b1_E, n52_ca_Em, n69_f_Li2_one, one_mul]

lemma n75_b1_norm_Li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Li2 z‖ ≤ π ^ 2 / 6 := by
  rw [Li2]
  refine tsum_of_norm_bounded n52_ca_hasSum_one fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h1]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma n75_b1_norm_w {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : ‖cexp (-(Y : ℂ) * (1 + σ * I))‖ ≤ 1 := by
  rw [n69_f_norm_w]; exact Real.exp_le_one_iff.2 (by linarith)

/-- `E^ε(Y; σ) ≤ −Y²/8 + π²/6` for `|ε| = 1`, `Y ≥ 0`. -/
lemma n75_b1_E_le_quad {ε : ℂ} (hε : ‖ε‖ = 1) {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) :
    n75_b1_E ε Y σ ≤ -Y ^ 2 / 8 + π ^ 2 / 6 := by
  have h1 := n75_b1_norm_Li2_le hε.le
  have h2 := n75_b1_norm_Li2_le (z := ε * cexp (-(Y : ℂ) * (1 + σ * I)))
    (by rw [norm_mul, hε, one_mul]; exact n75_b1_norm_w hY σ)
  have hτ : 1 ≤ ‖(1 : ℂ) + σ * I‖ := by
    have := Complex.re_le_norm ((1 : ℂ) + σ * I); simpa using this
  have h3 : ((Li2 ε - Li2 (ε * cexp (-(Y : ℂ) * (1 + σ * I)))) / (1 + σ * I)).re ≤
      π ^ 2 / 3 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hτ).trans ?_
    refine (norm_sub_le _ _).trans ?_
    linarith
  rw [n75_b1_E]; linarith

/-! ### Summation -/

/-- `‖Σ a_m‖ ≤ A·(N + 1/(1 − e^{−ρ}))` if `‖a_m‖ ≤ A` for `m < N` and `≤ A·e^{−ρm}` after. -/
lemma n75_b1_tsum_le {a : ℕ → ℂ} {A ρ : ℝ} {N : ℕ} (hA : 0 ≤ A) (hρ : 0 < ρ)
    (h1 : ∀ m, m < N → ‖a m‖ ≤ A) (h2 : ∀ m, N ≤ m → ‖a m‖ ≤ A * Real.exp (-ρ * m)) :
    ‖∑' m, a m‖ ≤ A * (N + 1 / (1 - Real.exp (-ρ))) := by
  set r := Real.exp (-ρ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set g : ℕ → ℝ := fun m ↦ A * ((if m < N then 1 else 0) + r ^ m)
  have hI : HasSum (fun m : ℕ ↦ if m < N then (1 : ℝ) else 0) N := by
    have h : HasSum (fun m : ℕ ↦ if m < N then (1 : ℝ) else 0)
        (∑ b ∈ range N, (if b < N then (1 : ℝ) else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun b hb ↦ by simp only [Finset.mem_range] at hb; simp [hb])
    have e : ∑ b ∈ range N, (if b < N then (1 : ℝ) else 0) = N := by
      rw [Finset.sum_congr rfl (fun b hb ↦ by rw [if_pos (Finset.mem_range.1 hb)])]
      simp
    rwa [e] at h
  have hg : HasSum g (A * (N + 1 / (1 - r))) := by
    rw [one_div]
    exact (hI.add (hasSum_geometric_of_lt_one hr0 hr1)).mul_left A
  refine tsum_of_norm_bounded hg fun m ↦ ?_
  simp only [g]
  by_cases hm : m < N
  · rw [if_pos hm]
    have := pow_nonneg hr0 m
    nlinarith [h1 m hm]
  · rw [if_neg hm, zero_add]
    have e : Real.exp (-ρ * m) = r ^ m := by
      rw [hr, ← Real.exp_nat_mul]; ring_nf
    rw [← e]; exact h2 m (by omega)

/-- The sum of terms `K·exp(f_m/(Dt))` with `f_m ≤ B`, `f_m ≤ 2 − Y_m²/8`, `Y_m ≥ cmt`. -/
lemma n75_b1_sum_exp {a : ℕ → ℂ} {t K B c D : ℝ} {f Y : ℕ → ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hc : 0 < c) (hD : 0 < D)
    (ha : ∀ m, ‖a m‖ ≤ K * Real.exp (f m / (D * t))) (hfB : ∀ m, f m ≤ B)
    (hf2 : ∀ m, f m ≤ 2 - Y m ^ 2 / 8) (hY : ∀ m, c * m * t ≤ Y m) :
    ‖∑' m, a m‖ ≤ K * Real.exp (B / (D * t)) *
      (6 / (c * t) + 1 + 1 / (1 - Real.exp (-(3 * c / (8 * D))))) := by
  set N := ⌈6 / (c * t)⌉₊
  have hN : (N : ℝ) ≤ 6 / (c * t) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hDt : 0 < D * t := by positivity
  have hE1 : 1 ≤ Real.exp (B / (D * t)) := Real.one_le_exp (by positivity)
  have hA : 0 ≤ K * Real.exp (B / (D * t)) := by positivity
  have key := n75_b1_tsum_le (a := a) (N := N) hA (by positivity : 0 < 3 * c / (8 * D))
    (fun m _ ↦ (ha m).trans (by gcongr; exact hfB m)) (fun m hm ↦ by
      refine (ha m).trans ?_
      have hm' : 6 / (c * t) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have h6 : 6 ≤ c * m * t := by
        rw [div_le_iff₀ (by positivity)] at hm'; linarith
      have hY6 : 6 ≤ Y m := h6.trans (hY m)
      have hf : f m ≤ -(3 / 8) * (c * m * t) := by
        have := hf2 m; nlinarith [hY m]
      have hfd : f m / (D * t) ≤ -(3 * c / (8 * D)) * m := by
        rw [div_le_iff₀ hDt]
        have e : -(3 * c / (8 * D)) * m * (D * t) = -(3 / 8) * (c * m * t) := by
          field_simp
        linarith
      calc K * Real.exp (f m / (D * t)) ≤ K * Real.exp (-(3 * c / (8 * D)) * m) := by
            gcongr
        _ ≤ K * Real.exp (B / (D * t)) * Real.exp (-(3 * c / (8 * D)) * m) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hE1) hK)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hA)
  linarith

/-- `A·t^{−E} ≤ C·t^{−C}` for `0 < t ≤ 1`, `0 ≤ A ≤ C`, `E ≤ C`. -/
lemma n75_b1_rpow_le {t A E C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A) (hAC : A ≤ C)
    (hEC : E ≤ C) : A * t ^ (-E) ≤ C * t ^ (-C) :=
  mul_le_mul hAC (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith))
    (Real.rpow_nonneg ht.le _) (hA.trans hAC)

/-- The final form: `exp(C₀·log(2/t))·e^{x}·(6/(ct) + 1 + G) ≤ C·t^{−C}·e^{x}`. -/
lemma n75_b1_final {C₀ c G : ℝ} (_hC₀ : 0 ≤ C₀) (hc : 0 < c) (hG : 0 ≤ G) :
    ∃ C : ℝ, ∀ t x : ℝ, 0 < t → t ≤ 1 →
      Real.exp (C₀ * Real.log (2 / t)) * Real.exp x * (6 / (c * t) + 1 + G) ≤
        C * t ^ (-C) * Real.exp x := by
  set A := 2 ^ C₀ * (6 / c + 1 + G)
  refine ⟨max A (C₀ + 1), fun t x ht ht1 ↦ ?_⟩
  have hK : Real.exp (C₀ * Real.log (2 / t)) = 2 ^ C₀ * t ^ (-C₀) := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos ht, ← Real.exp_add,
      Real.log_div two_ne_zero ht.ne']
    ring_nf
  have h1 : 6 / (c * t) + 1 + G ≤ (6 / c + 1 + G) * t ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    have ht' : 1 ≤ t⁻¹ := one_le_inv_iff₀.2 ⟨ht, ht1⟩
    have e : 6 / (c * t) = 6 / c * t⁻¹ := by field_simp
    rw [e]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hc]
  have h2 : 0 ≤ 6 / (c * t) + 1 + G := by positivity
  rw [hK]
  calc 2 ^ C₀ * t ^ (-C₀) * Real.exp x * (6 / (c * t) + 1 + G)
      ≤ 2 ^ C₀ * t ^ (-C₀) * Real.exp x * ((6 / c + 1 + G) * t ^ (-(1 : ℝ))) := by gcongr
    _ = A * t ^ (-(C₀ + 1)) * Real.exp x := by
        rw [neg_add, Real.rpow_add ht]; simp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (n75_b1_rpow_le ht ht1 (by positivity) (le_max_left _ _) (le_max_right _ _))
        (Real.exp_pos _).le

/-! ### Products -/

lemma n75_b1_norm_inv_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ‖(∏ i ∈ s, f i)⁻¹‖ = Real.exp (-∑ i ∈ s, Real.log ‖f i‖) := by
  rw [norm_inv, norm_prod, Real.exp_neg, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ (Real.exp_log (norm_pos_iff.2 (hf i hi))).symm

lemma n75_b1_one_add_pow_ne {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) : 1 + q ^ n ≠ 0 := by
  intro h
  have h1 : q ^ n = -1 := by linear_combination h
  have := congrArg norm h1
  rw [norm_pow, norm_neg, norm_one] at this
  exact absurd this (pow_lt_one₀ (norm_nonneg _) hq hn.ne').ne

lemma n75_b1_norm_q (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t σ : ℝ) :
    ‖ζ * cexp (-(t * (1 + σ * I)))‖ = Real.exp (-t) := by
  rw [norm_mul, hζ, one_mul, Complex.norm_exp]; simp

lemma n75_b1_norm_root {ζ : ℂ} (hζ : IsOfFinOrder ζ) : ‖ζ‖ = 1 := by
  obtain ⟨n, hn, h⟩ := hζ.exists_pow_eq_one
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this

/-- The key identity: `−2tn² + Re[X/(2ν²τ)] = E/(ν²t)` with `Y = 4νnt`, and the same for `v₁`. -/
lemma n75_b1_exp_id {t σ ν Y a : ℝ} (ht : 0 < t) (hν : 0 < ν) (X : ℂ) :
    -(a * t) + (X / (2 * ν ^ 2 * (t * (1 + σ * I)))).re =
      (-Y ^ 2 / 8 + (X / (1 + σ * I)).re / 2) / (ν ^ 2 * t) +
        (Y ^ 2 / (8 * ν ^ 2 * t) - a * t) := by
  have e : X / (2 * ν ^ 2 * (t * (1 + σ * I))) = X / (1 + σ * I) / ((2 * ν ^ 2 * t : ℝ) : ℂ) := by
    have h1 : (1 + σ * I : ℂ) ≠ 0 := n69_f_tau_ne σ
    push_cast; field_simp
  rw [e, Complex.div_ofReal_re]
  field_simp
  ring

/-- **Termwise bound for `P` near a root of unity** (from Lemma P274 (a) of v220): if
`E^ε(Y; σ) ≤ B` for `Y ≥ 0` and `σ ∈ S ⊆ [−σ_max, σ_max]`, `ε = (−1)^ν·ζ^ν`, then
`|P(ζe^{−τ})| ≤ C·t^{−C}·e^{B/(ν²t)}` for `0 < t ≤ ½`, `σ ∈ S`. -/
theorem n75_b1_sharpP (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm B : ℝ) (S : Set ℝ) (hB : 0 ≤ B)
    (hS : ∀ σ ∈ S, |σ| ≤ σm)
    (hE : ∀ Y σ : ℝ, 0 ≤ Y → σ ∈ S →
      n75_b1_E ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2)) Y σ ≤ B) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → σ ∈ S →
      ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (B / (orderOf (ζ ^ 2) ^ 2 * t)) := by
  obtain ⟨hε1, C₀, hC₀⟩ := n48_eP274_a ζ hζ σm
  obtain ⟨hν0, -, -⟩ := n48_e_ord ζ hζ
  set ν := orderOf (ζ ^ 2)
  set ε : ℂ := (-1) ^ ν * ζ ^ ν with hεdef
  have hεn : ‖ε‖ = 1 := by rcases hε1 with h | h <;> rw [h] <;> simp
  have hζn := n75_b1_norm_root hζ
  have hν : (0 : ℝ) < ν := by exact_mod_cast hν0
  obtain ⟨C, hC⟩ := n75_b1_final (abs_nonneg C₀) (by positivity : (0 : ℝ) < 4 * ν)
    (G := 1 / (1 - Real.exp (-(3 * (4 * ν) / (8 * (ν : ℝ) ^ 2)))))
    (by
      have : Real.exp (-(3 * (4 * ν) / (8 * (ν : ℝ) ^ 2))) < 1 :=
        Real.exp_lt_one_iff.2 (by have : 0 < 3 * (4 * ν) / (8 * (ν : ℝ) ^ 2) := by positivity
                                  linarith)
      have : 0 < 1 - Real.exp (-(3 * (4 * ν) / (8 * (ν : ℝ) ^ 2))) := by linarith
      positivity)
  refine ⟨C, fun t σ ht ht2 hσS ↦ ?_⟩
  have hσ := hS σ hσS
  set q := ζ * cexp (-(t * (1 + σ * I))) with hqdef
  have hqn : ‖q‖ = Real.exp (-t) := n75_b1_norm_q ζ hζn t σ
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hlog : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  refine (n75_b1_sum_exp (t := t) (K := Real.exp (|C₀| * Real.log (2 / t))) (B := B)
    (c := 4 * ν) (D := (ν : ℝ) ^ 2)
    (f := fun m ↦ n75_b1_E ε (4 * ν * ((m : ℝ) + 1) * t) σ)
    (Y := fun m ↦ 4 * ν * ((m : ℝ) + 1) * t) ht (Real.exp_pos _).le hB (by positivity)
    (by positivity) (fun m ↦ ?_) (fun m ↦ hE _ _ (by positivity) hσS)
    (fun m ↦ by
      have := n75_b1_E_le_quad hεn (Y := 4 * ν * ((m : ℝ) + 1) * t) (by positivity) σ
      have hp : π ^ 2 / 6 ≤ 2 := by
        have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
      linarith)
    (fun m ↦ by nlinarith)).trans ?_
  · -- the termwise bound
    set n := m + 1 with hn
    have hprod := n75_b1_norm_inv_prod (range (2 * n)) (fun k ↦ 1 + q ^ (2 * k + 1))
      (fun k _ ↦ n75_b1_one_add_pow_ne hq1 (by omega))
    have hb := hC₀ t σ (2 * n) ht ht2 hσ
    set L := -∑ k ∈ range (2 * n), Real.log ‖1 + q ^ (2 * k + 1)‖
    set X : ℂ := Li2 ε - Li2 (ε * cexp (-(((4 * ν * ((m : ℝ) + 1) * t : ℝ)) : ℂ) * (1 + σ * I)))
    have hX : (V210.Li2 ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2)) -
        V210.Li2 ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2) *
          cexp (-(2 * orderOf (ζ ^ 2) * ((2 * n : ℕ) : ℂ) * (t * (1 + σ * I)))))) = X := by
      simp only [X, ε, ν, hn]; congr 4; push_cast; ring
    rw [hX] at hb
    have hL : L ≤ (X / (2 * (ν : ℂ) ^ 2 * (t * (1 + σ * I)))).re + |C₀| * Real.log (2 / t) := by
      have h1 := (abs_le.1 hb).2
      have h2 : C₀ * Real.log (2 / t) ≤ |C₀| * Real.log (2 / t) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hlog
      simp only [L]; push_cast at h1 ⊢; linarith
    have hnorm : ‖(-1 : ℂ) ^ m * q ^ (2 * n ^ 2) *
        (∏ k ∈ range (2 * n), (1 + q ^ (2 * k + 1)))⁻¹‖ =
        Real.exp (-(2 * ((n : ℝ) ^ 2) * t)) * Real.exp L := by
      rw [norm_mul, norm_mul, hprod, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        hqn, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hnorm, ← Real.exp_add, mul_comm (Real.exp _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hid := n75_b1_exp_id (a := 2 * (n : ℝ) ^ 2) (Y := 4 * ν * ((m : ℝ) + 1) * t) (σ := σ)
      ht hν X
    have hz : (4 * ν * ((m : ℝ) + 1) * t) ^ 2 / (8 * (ν : ℝ) ^ 2 * t) -
        2 * (n : ℝ) ^ 2 * t = 0 := by
      rw [hn]; push_cast; field_simp; ring
    rw [hz, add_zero] at hid
    have e : n75_b1_E ε (4 * ν * ((m : ℝ) + 1) * t) σ = -(4 * ν * ((m : ℝ) + 1) * t) ^ 2 / 8 +
        (X / (1 + σ * I)).re / 2 := rfl
    rw [e]
    have e2 : -(2 * (n : ℝ) ^ 2 * t) = -(2 * (n : ℝ) ^ 2 * t) := rfl
    push_cast at hid ⊢
    linarith
  · exact hC t (B / ((ν : ℝ) ^ 2 * t)) ht (by linarith)

/-- **Termwise bound for `v₁` near a root of unity** (from Lemma P277 of v221): if
`E^{ε′}(Y; σ) ≤ B` for `Y ≥ 0` and `σ ∈ S ⊆ [−σ_max, σ_max]`, `ε′ = (−1)^ν`, then
`|v₁(ζe^{−τ})| ≤ C·t^{−C}·e^{B/(ν²t)}` for `0 < t ≤ ½`, `σ ∈ S`. -/
theorem n75_b1_sharpV (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm B : ℝ) (S : Set ℝ) (hB : 0 ≤ B)
    (hS : ∀ σ ∈ S, |σ| ≤ σm)
    (hE : ∀ Y σ : ℝ, 0 ≤ Y → σ ∈ S → n75_b1_E ((-1) ^ orderOf (ζ ^ 2)) Y σ ≤ B) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → σ ∈ S →
      ‖n75_b1_v1 (ζ * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (B / (orderOf (ζ ^ 2) ^ 2 * t)) := by
  obtain ⟨C₀, hC₀⟩ := n48_e_P277_main ζ hζ σm
  obtain ⟨hν0, -, -⟩ := n48_e_ord ζ hζ
  set ν := orderOf (ζ ^ 2)
  set ε : ℂ := (-1) ^ ν with hεdef
  have hεn : ‖ε‖ = 1 := by simp [ε]
  have hζn := n75_b1_norm_root hζ
  have hν : (0 : ℝ) < ν := by exact_mod_cast hν0
  obtain ⟨C, hC⟩ := n75_b1_final (abs_nonneg C₀) (by positivity : (0 : ℝ) < 2 * ν)
    (G := 1 / (1 - Real.exp (-(3 * (2 * ν) / (8 * (ν : ℝ) ^ 2)))))
    (by
      have : Real.exp (-(3 * (2 * ν) / (8 * (ν : ℝ) ^ 2))) < 1 :=
        Real.exp_lt_one_iff.2 (by have : 0 < 3 * (2 * ν) / (8 * (ν : ℝ) ^ 2) := by positivity
                                  linarith)
      have : 0 < 1 - Real.exp (-(3 * (2 * ν) / (8 * (ν : ℝ) ^ 2))) := by linarith
      positivity)
  refine ⟨C, fun t σ ht ht2 hσS ↦ ?_⟩
  have hσ := hS σ hσS
  set q := ζ * cexp (-(t * (1 + σ * I))) with hqdef
  have hqn : ‖q‖ = Real.exp (-t) := n75_b1_norm_q ζ hζn t σ
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hlog : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  refine (n75_b1_sum_exp (t := t) (K := Real.exp (|C₀| * Real.log (2 / t))) (B := B)
    (c := 2 * ν) (D := (ν : ℝ) ^ 2)
    (f := fun m ↦ n75_b1_E ε (2 * ν * (m : ℝ) * t) σ)
    (Y := fun m ↦ 2 * ν * (m : ℝ) * t) ht (Real.exp_pos _).le hB (by positivity)
    (by positivity) (fun m ↦ ?_) (fun m ↦ hE _ _ (by positivity) hσS)
    (fun m ↦ by
      have := n75_b1_E_le_quad hεn (Y := 2 * ν * (m : ℝ) * t) (by positivity) σ
      have hp : π ^ 2 / 6 ≤ 2 := by
        have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
      linarith)
    (fun m ↦ le_refl _)).trans ?_
  · -- the termwise bound
    have hprod := n75_b1_norm_inv_prod (Finset.Icc 1 m) (fun k ↦ 1 + q ^ (2 * k))
      (fun k hk ↦ n75_b1_one_add_pow_ne hq1 (by have := (Finset.mem_Icc.1 hk).1; omega))
    have hb := hC₀ t σ m ht ht2 hσ
    set L := -∑ k ∈ Finset.Icc 1 m, Real.log ‖1 + q ^ (2 * k)‖
    set X : ℂ := Li2 ε - Li2 (ε * cexp (-(((2 * ν * (m : ℝ) * t : ℝ)) : ℂ) * (1 + σ * I)))
    have hX : (V210.Li2 ((-1) ^ orderOf (ζ ^ 2)) - V210.Li2 ((-1) ^ orderOf (ζ ^ 2) *
          cexp (-(2 * orderOf (ζ ^ 2) * (m : ℂ) * (t * (1 + σ * I)))))) = X := by
      simp only [X, ε, ν]; congr 4; push_cast; ring
    rw [hX] at hb
    have hL : L ≤ (X / (2 * (ν : ℂ) ^ 2 * (t * (1 + σ * I)))).re + |C₀| * Real.log (2 / t) := by
      have h1 := (abs_le.1 hb).2
      have h2 : C₀ * Real.log (2 / t) ≤ |C₀| * Real.log (2 / t) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hlog
      simp only [L]; push_cast at h1 ⊢; linarith
    have hmm : (m : ℝ) ^ 2 / 2 ≤ ((m * (m + 1) / 2 : ℕ) : ℝ) := by
      have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      have h3 : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * (m + 1) := by
        exact_mod_cast h2
      nlinarith
    have hnorm : ‖q ^ (m * (m + 1) / 2) * (∏ k ∈ Finset.Icc 1 m, (1 + q ^ (2 * k)))⁻¹‖ ≤
        Real.exp (-((m : ℝ) ^ 2 / 2 * t)) * Real.exp L := by
      rw [norm_mul, hprod, norm_pow, hqn, ← Real.exp_nat_mul]
      gcongr
      nlinarith
    refine hnorm.trans ?_
    rw [← Real.exp_add, mul_comm (Real.exp _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hid := n75_b1_exp_id (a := (m : ℝ) ^ 2 / 2) (Y := 2 * ν * (m : ℝ) * t) (σ := σ)
      ht hν X
    have hz : (2 * ν * (m : ℝ) * t) ^ 2 / (8 * (ν : ℝ) ^ 2 * t) - (m : ℝ) ^ 2 / 2 * t = 0 := by
      field_simp; ring
    rw [hz, add_zero] at hid
    have e : n75_b1_E ε (2 * ν * (m : ℝ) * t) σ = -(2 * ν * (m : ℝ) * t) ^ 2 / 8 +
        (X / (1 + σ * I)).re / 2 := rfl
    rw [e]
    push_cast at hid ⊢
    linarith
  · exact hC t (B / ((ν : ℝ) ^ 2 * t)) ht (by linarith)

end MockTheta.N75
