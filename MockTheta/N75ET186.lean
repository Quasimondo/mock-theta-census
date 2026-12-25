module

public import MockTheta.N69CP174
public import QSeries.Analytic.EntireApproxExpansion
import Mathlib.Tactic

/-!
# v180 Theorem 186: two factors `(−q)` at a root of unity of even order

`f = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)} (−q)_m (−q)_n`, `E(m, n) = (am² + dm)/2 + bmn + (cn² + en)/2`
with a positive definite form, at `q = ζe^{−t}`, `ζ` a primitive root of unity of even order
`N = 2M`. By Lemma P174 (b), (c) of v180 (`n69_c_lemmaP174`) the double series equals its
partial sum over `m, n < NJ` up to `O(t^J)`; at `q = ζ` the series terminates (`(−ζ; ζ)_m = 0`
for `m ≥ M`) and `f(ζe^{−t}) → f(ζ)`; the partial sums are entire in `t`, which gives the
expansion to all orders (`QSeries.Analytic.expansion_of_entire_approx`).
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 QSeries.Analytic

/-- The exponent `E(m, n) = (am² + dm)/2 + bmn + (cn² + en)/2` (integer division; exact when
`a ≡ d` and `c ≡ e mod 2`, as in the census). -/
def n75_E (a b c d e : ℤ) (m n : ℕ) : ℤ :=
  (a * m ^ 2 + d * m) / 2 + b * m * n + (c * n ^ 2 + e * n) / 2

/-- The term `s₁^m s₂^n q^{E(m,n)} (−q)_m (−q)_n` of a function with two factors `(−q)`. -/
def n75_tB (a b c d e : ℤ) (s₁ s₂ q : ℂ) (m n : ℕ) : ℂ :=
  s₁ ^ m * s₂ ^ n * q ^ (n75_E a b c d e m n) * qPochhammer (-q) q m * qPochhammer (-q) q n

/-- The double series `f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)} (−q)_m (−q)_n`. -/
def n75_fB (a b c d e : ℤ) (s₁ s₂ q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, n75_tB a b c d e s₁ s₂ q p.1 p.2

lemma n75_E_lower {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (m n : ℕ) : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (2 * (a + c)) - |(d : ℝ)| * m / 2
      - |(e : ℝ)| * n / 2 - 1 ≤ (n75_E a b c d e m n : ℝ) := by
  have h1 : ∀ x : ℤ, x - 1 ≤ 2 * (x / 2) := fun x ↦ by omega
  have hx := h1 (a * m ^ 2 + d * m)
  have hy := h1 (c * n ^ 2 + e * n)
  have hx' : ((a : ℝ) * m ^ 2 + d * m) - 1 ≤ 2 * (((a * m ^ 2 + d * m) / 2 : ℤ) : ℝ) := by
    exact_mod_cast hx
  have hy' : ((c : ℝ) * n ^ 2 + e * n) - 1 ≤ 2 * (((c * n ^ 2 + e * n) / 2 : ℤ) : ℝ) := by
    exact_mod_cast hy
  have hdet : (1 : ℝ) ≤ a * c - b ^ 2 := by
    have : (1 : ℤ) ≤ a * c - b ^ 2 := by omega
    exact_mod_cast this
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hQ : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (a + c) ≤ a * m ^ 2 + 2 * b * m * n + c * n ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((a : ℝ) * m + b * n), sq_nonneg ((b : ℝ) * m + c * n),
      mul_nonneg (sub_nonneg.2 hdet) (add_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg (n : ℝ)))]
  have hd : -(|(d : ℝ)| * m) ≤ d * m :=
    by nlinarith [neg_abs_le (d : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have he : -(|(e : ℝ)| * n) ≤ e * n :=
    by nlinarith [neg_abs_le (e : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold n75_E
  push_cast
  have : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (2 * (a + c)) =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (a + c) / 2 := by
    rw [div_div, mul_comm]
  rw [this]
  linarith

lemma n75_zpow_eq {ζ : ℂ} (hζ : ζ ≠ 0) (z : ℂ) (E : ℤ) :
    (ζ * cexp (-z)) ^ E = ζ ^ E * cexp (-(E * z)) := by
  rw [mul_zpow, ← Complex.exp_int_mul]; ring_nf

lemma n75_norm_zpow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : ℝ) (E : ℤ) :
    ‖(ζ * cexp (-(t : ℂ))) ^ E‖ = Real.exp (-(E * t)) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  rw [n75_zpow_eq hζ0, norm_mul, norm_zpow, hζ, one_zpow, one_mul, Complex.norm_exp]
  congr 1
  simp

lemma n75_norm_poch_le_two_pow {q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖qPochhammer (-q) q n‖ ≤ 2 ^ n := by
  unfold qPochhammer
  rw [norm_prod]
  calc ∏ i ∈ range n, ‖1 - -q * q ^ i‖ ≤ ∏ _i ∈ range n, (2 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        calc ‖1 - -q * q ^ i‖ ≤ ‖(1 : ℂ)‖ + ‖-q * q ^ i‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_one, norm_mul, norm_neg, norm_pow]
            gcongr
            exact mul_le_one₀ hq (by positivity) (pow_le_one₀ (norm_nonneg _) hq)
          _ = 2 := by norm_num
    _ = 2 ^ n := by rw [prod_const, card_range]

/-- The weight of Lemma P174 (c): `e^{−λtm²/2 + C₁tm}·|(−q)_m|`. -/
def n75_w (ζ : ℂ) (lam C₁ t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(lam * t * (m : ℝ) ^ 2 / 2) + C₁ * t * m) *
    ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m‖

lemma n75_w_nonneg (ζ : ℂ) (lam C₁ t : ℝ) (m : ℕ) : 0 ≤ n75_w ζ lam C₁ t m := by
  unfold n75_w; positivity

/-- The bound of a term by the product of two weights. -/
lemma n75_norm_tB_le {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    {s₁ s₂ ζ : ℂ} (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t)
    (m n : ℕ) :
    ‖n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) m n‖ ≤
      Real.exp t * (n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t m *
        n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t n) := by
  unfold n75_tB n75_w
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hs₁, hs₂, one_pow, one_pow,
    one_mul, one_mul, n75_norm_zpow hζ]
  have hE := n75_E_lower d e ha hc hb m n
  have hexp : Real.exp (-(↑(n75_E a b c d e m n) * t)) ≤ Real.exp t *
      (Real.exp (-(1 / (↑a + ↑c) * t * (m : ℝ) ^ 2 / 2) + |(d : ℝ)| / 2 * t * m) *
        Real.exp (-(1 / (↑a + ↑c) * t * (n : ℝ) ^ 2 / 2) + |(e : ℝ)| / 2 * t * n)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 1 / ((a : ℝ) + c) * t * (m : ℝ) ^ 2 / 2 + 1 / ((a : ℝ) + c) * t * (n : ℝ) ^ 2 / 2 =
        t * (((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (2 * (a + c))) := by
      field_simp
    nlinarith
  calc Real.exp (-(↑(n75_E a b c d e m n) * t)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m‖ *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) n‖
      ≤ (Real.exp t *
      (Real.exp (-(1 / (↑a + ↑c) * t * (m : ℝ) ^ 2 / 2) + |(d : ℝ)| / 2 * t * m) *
        Real.exp (-(1 / (↑a + ↑c) * t * (n : ℝ) ^ 2 / 2) + |(e : ℝ)| / 2 * t * n))) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m‖ *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) n‖ := by gcongr
    _ = _ := by ring

/-- P174 (c) for the weight `n75_w`, with `G` and the sum written over `G + n`. -/
lemma n75_P174c {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {lam : ℝ}
    (hlam : 0 < lam) (C₁ : ℝ) (G : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ n75_w ζ lam C₁ t (n + G)) ∧
      ∑' n : ℕ, n75_w ζ lam C₁ t (n + G) ≤ C * t ^ ((G : ℝ) / (2 * M) - 1 / 2) := by
  obtain ⟨C, hC⟩ := (n69_c_lemmaP174 hζ hM).2.2 lam hlam C₁ G
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC t ht ht1
  have e : (fun n : ℕ ↦ n75_w ζ lam C₁ t (n + G)) = fun n : ℕ ↦
      Real.exp (-(lam * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) + C₁ * t * (G + n : ℕ)) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ := by
    funext n; unfold n75_w; rw [add_comm n G]
  rw [e]; exact ⟨h1, h2⟩

lemma n75_P174c0 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {lam : ℝ}
    (hlam : 0 < lam) (C₁ : ℝ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (n75_w ζ lam C₁ t) ∧ ∑' n : ℕ, n75_w ζ lam C₁ t n ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := n75_P174c hζ hM hlam C₁ 0
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC t ht ht1
  simp only [add_zero, CharP.cast_eq_zero, zero_div, zero_sub] at h1 h2
  exact ⟨h1, h2⟩

/-- Tail of a weight sum: `Σ_m 1[m ≥ K] w(m) = Σ_n w(n + K)`. -/
lemma n75_tsum_ind {w : ℕ → ℝ} (hw : Summable w) (K : ℕ) :
    Summable (fun m ↦ if K ≤ m then w m else 0) ∧
    ∑' m, (if K ≤ m then w m else 0) = ∑' n, w (n + K) := by
  have hs : Summable (fun m ↦ if K ≤ m then w m else 0) := by
    refine (summable_nat_add_iff K).1 ?_
    have : (fun n ↦ if K ≤ n + K then w (n + K) else 0) = fun n ↦ w (n + K) := by
      funext n; rw [if_pos (by omega)]
    rw [this]; exact (summable_nat_add_iff K).2 hw
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add K]
  rw [sum_eq_zero fun i hi ↦ by rw [if_neg (by simp at hi; omega)], zero_add]
  exact tsum_congr fun n ↦ by rw [if_pos (by omega)]

/-- The pieces of Theorem 186 at one `t`: summability and the tail bound outside the square
`m, n < K` by the two weight sums. -/
lemma n75_tail_le {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    {s₁ s₂ ζ : ℂ} (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t)
    (hu : Summable (n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t))
    (hv : Summable (n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t)) (K : ℕ) :
    Summable (fun p : ℕ × ℕ ↦ n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2) ∧
    ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) -
      ∑ p ∈ range K ×ˢ range K, n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤
      Real.exp t * ((∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t (n + K)) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t n) +
        (∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t n) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t (n + K))) := by
  set u := n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t with hu_def
  set v := n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t with hv_def
  set T : ℕ × ℕ → ℂ := fun p ↦ n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2 with hT
  have hu0 : 0 ≤ u := fun m ↦ n75_w_nonneg _ _ _ _ m
  have hv0 : 0 ≤ v := fun m ↦ n75_w_nonneg _ _ _ _ m
  have hTle : ∀ p, ‖T p‖ ≤ Real.exp t * (u p.1 * v p.2) := fun p ↦
    n75_norm_tB_le d e ha hc hb hs₁ hs₂ hζ ht p.1 p.2
  have huv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) := hu.mul_of_nonneg hv hu0 hv0
  have hTs : Summable T := Summable.of_norm_bounded (huv.mul_left (Real.exp t)) hTle
  refine ⟨hTs, ?_⟩
  set S := range K ×ˢ range K
  set g : ℕ × ℕ → ℂ := fun p ↦ if p ∈ S then 0 else T p with hg
  have hsplit : n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ S, T p = ∑' p, g p := by
    have h1 : ∀ p, T p = (if p ∈ S then T p else 0) + g p := fun p ↦ by
      simp only [hg]; split_ifs <;> simp
    have hfin : Summable (fun p ↦ if p ∈ S then T p else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp ↦ by rw [if_neg hp]
    have hgs : Summable g := by
      have : g = fun p ↦ T p - (if p ∈ S then T p else 0) := by
        funext p; simp only [hg]; split_ifs <;> simp
      rw [this]; exact hTs.sub hfin
    have hsum : ∑' p, (if p ∈ S then T p else 0) = ∑ p ∈ S, T p := by
      rw [tsum_eq_sum (s := S) fun p hp ↦ by rw [if_neg hp]]
      exact sum_congr rfl fun p hp ↦ by rw [if_pos hp]
    unfold n75_fB
    change ∑' p, T p - _ = _
    rw [show (∑' p, T p) = ∑' p, ((if p ∈ S then T p else 0) + g p) from
      tsum_congr h1, hfin.tsum_add hgs, hsum]
    ring
  rw [hsplit]
  obtain ⟨hui, hui'⟩ := n75_tsum_ind hu K
  obtain ⟨hvi, hvi'⟩ := n75_tsum_ind hv K
  set B : ℕ × ℕ → ℝ := fun p ↦ Real.exp t * ((if K ≤ p.1 then u p.1 else 0) * v p.2 +
    u p.1 * (if K ≤ p.2 then v p.2 else 0)) with hB
  have hgB : ∀ p, ‖g p‖ ≤ B p := by
    intro p
    have hu1 := hu0 p.1
    have hv2 := hv0 p.2
    have he := Real.exp_pos t
    simp only [hg, hB]
    split_ifs with h0 h1 h2 h2
    · rw [norm_zero]; have := mul_nonneg hu1 hv2; nlinarith
    · rw [norm_zero]; have := mul_nonneg hu1 hv2; nlinarith
    · rw [norm_zero]; have := mul_nonneg hu1 hv2; nlinarith
    · rw [norm_zero]; nlinarith
    · refine (hTle p).trans ?_
      have := mul_nonneg (hu0 p.1) (hv0 p.2)
      nlinarith [Real.exp_pos t]
    · refine (hTle p).trans ?_; nlinarith [Real.exp_pos t]
    · refine (hTle p).trans ?_; nlinarith [Real.exp_pos t]
    · exfalso; apply h0
      simp only [S, mem_product, mem_range]; omega
  have hs1 : Summable (fun p : ℕ × ℕ ↦ (if K ≤ p.1 then u p.1 else 0) * v p.2) :=
    hui.mul_of_nonneg hv (fun m ↦ by simp only; split_ifs; exacts [hu0 m, le_rfl]) hv0
  have hs2 : Summable (fun p : ℕ × ℕ ↦ u p.1 * (if K ≤ p.2 then v p.2 else 0)) :=
    hu.mul_of_nonneg hvi hu0 (fun m ↦ by simp only; split_ifs; exacts [hv0 m, le_rfl])
  have hBs : Summable B := (hs1.add hs2).mul_left _
  calc ‖∑' p, g p‖ ≤ ∑' p, B p :=
        tsum_of_norm_bounded hBs.hasSum hgB
    _ = Real.exp t * ((∑' p : ℕ × ℕ, (if K ≤ p.1 then u p.1 else 0) * v p.2) +
          ∑' p : ℕ × ℕ, u p.1 * (if K ≤ p.2 then v p.2 else 0)) := by
        rw [hB, tsum_mul_left, hs1.tsum_add hs2]
    _ = _ := by
        rw [← hui.tsum_mul_tsum hv hs1, ← hu.tsum_mul_tsum hvi hs2, hui', hvi']

lemma n75_norm_q {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : ℝ) : ‖ζ * cexp (-(t : ℂ))‖ = Real.exp (-t) := by
  rw [norm_mul, hζ, one_mul, Complex.norm_exp]; simp

/-- A term with `m ≥ NJ` or `n ≥ NJ` is `O(t^J)` (Lemma P174 (b)), with an explicit constant. -/
lemma n75_mid_term {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (a b c d e : ℤ) {s₁ s₂ : ℂ} (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) {J m n : ℕ}
    (hmn : 2 * M * J ≤ m ∨ 2 * M * J ≤ n) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) m n‖ ≤
      Real.exp |(n75_E a b c d e m n : ℝ)| * 2 ^ m * 2 ^ n *
        ((m : ℝ) ^ ((m + M) / (2 * M)) + (n : ℝ) ^ ((n + M) / (2 * M))) * t ^ J := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hq : ‖ζ * cexp (-(t : ℂ))‖ ≤ 1 := by
    rw [n75_norm_q hζ1]; exact Real.exp_le_one_iff.2 (by linarith)
  have hb := (n69_c_lemmaP174 hζ hM).2.1.1 t ht
  set E : ℝ := (n75_E a b c d e m n : ℝ)
  have hexp : Real.exp (-(E * t)) ≤ Real.exp |E| := by
    refine Real.exp_le_exp.2 ?_
    have : -(E * t) ≤ |E| * t := by nlinarith [neg_abs_le E, abs_nonneg E]
    nlinarith [abs_nonneg E]
  have hpow : ∀ g : ℕ, 2 * M * J ≤ g → t ^ ((g + M) / (2 * M)) ≤ t ^ J := fun g hg ↦
    pow_le_pow_of_le_one ht.le ht1 ((Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith))
  unfold n75_tB
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hs₁, hs₂, one_pow, one_pow,
    one_mul, one_mul, n75_norm_zpow hζ1]
  set Pm := ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m‖
  set Pn := ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) n‖
  have hPm2 : Pm ≤ 2 ^ m := n75_norm_poch_le_two_pow hq m
  have hPn2 : Pn ≤ 2 ^ n := n75_norm_poch_le_two_pow hq n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ ((m + M) / (2 * M)) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ ((n + M) / (2 * M)) := by positivity
  have htJ : 0 ≤ t ^ J := by positivity
  have hE0 := Real.exp_pos (-(E * t))
  rcases hmn with hm | hn
  · have h1 : Pm ≤ 2 ^ m * (m : ℝ) ^ ((m + M) / (2 * M)) * t ^ J := by
      refine (hb m).trans ?_
      have := hpow m hm
      gcongr
    calc Real.exp (-(E * t)) * Pm * Pn ≤ Real.exp |E| *
          (2 ^ m * (m : ℝ) ^ ((m + M) / (2 * M)) * t ^ J) * 2 ^ n := by
          gcongr
      _ ≤ _ := by
          have : (m : ℝ) ^ ((m + M) / (2 * M)) ≤ (m : ℝ) ^ ((m + M) / (2 * M)) +
            (n : ℝ) ^ ((n + M) / (2 * M)) := by linarith
          have := Real.exp_pos |E|
          calc Real.exp |E| * (2 ^ m * (m : ℝ) ^ ((m + M) / (2 * M)) * t ^ J) * 2 ^ n =
              Real.exp |E| * 2 ^ m * 2 ^ n * (m : ℝ) ^ ((m + M) / (2 * M)) * t ^ J := by ring
            _ ≤ _ := by gcongr
  · have h1 : Pn ≤ 2 ^ n * (n : ℝ) ^ ((n + M) / (2 * M)) * t ^ J := by
      refine (hb n).trans ?_
      have := hpow n hn
      gcongr
    calc Real.exp (-(E * t)) * Pm * Pn ≤ Real.exp |E| * 2 ^ m *
          (2 ^ n * (n : ℝ) ^ ((n + M) / (2 * M)) * t ^ J) := by
          gcongr
      _ ≤ _ := by
          have : (n : ℝ) ^ ((n + M) / (2 * M)) ≤ (m : ℝ) ^ ((m + M) / (2 * M)) +
            (n : ℝ) ^ ((n + M) / (2 * M)) := by linarith
          have := Real.exp_pos |E|
          calc Real.exp |E| * 2 ^ m * (2 ^ n * (n : ℝ) ^ ((n + M) / (2 * M)) * t ^ J) =
              Real.exp |E| * 2 ^ m * 2 ^ n * (n : ℝ) ^ ((n + M) / (2 * M)) * t ^ J := by ring
            _ ≤ _ := by gcongr

/-- **The expansion of Theorem 186 with finite sums**: for every `J`,
`f = Σ_{m,n<NJ} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n + O(t^J)`, the series converging absolutely. -/
theorem n75_thm186_sum {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {s₁ s₂ : ℂ}
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ℕ × ℕ ↦ n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2) ∧
      ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ range (2 * M * J) ×ˢ
        range (2 * M * J), n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤ C * t ^ J := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hac : (0 : ℝ) < 1 / ((a : ℝ) + c) := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity
  set K := 2 * M * (J + 1) with hK
  obtain ⟨Cu0, hu0⟩ := n75_P174c0 hζ hM hac (|(d : ℝ)| / 2)
  obtain ⟨Cv0, hv0⟩ := n75_P174c0 hζ hM hac (|(e : ℝ)| / 2)
  obtain ⟨CuK, huK⟩ := n75_P174c hζ hM hac (|(d : ℝ)| / 2) K
  obtain ⟨CvK, hvK⟩ := n75_P174c hζ hM hac (|(e : ℝ)| / 2) K
  set S₁ := range (2 * M * J) ×ˢ range (2 * M * J)
  set S₂ := range K ×ˢ range K
  set B : ℕ × ℕ → ℝ := fun p ↦ Real.exp |(n75_E a b c d e p.1 p.2 : ℝ)| * 2 ^ p.1 * 2 ^ p.2 *
    ((p.1 : ℝ) ^ ((p.1 + M) / (2 * M)) + (p.2 : ℝ) ^ ((p.2 + M) / (2 * M))) with hB
  refine ⟨Real.exp 1 * (CuK * Cv0 + Cu0 * CvK) + ∑ p ∈ S₂ \ S₁, B p, fun t ht ht1 ↦ ?_⟩
  obtain ⟨hus, hu⟩ := hu0 t ht ht1
  obtain ⟨hvs, hv⟩ := hv0 t ht ht1
  obtain ⟨huKs, huK'⟩ := huK t ht ht1
  obtain ⟨hvKs, hvK'⟩ := hvK t ht ht1
  obtain ⟨hTs, htail⟩ := n75_tail_le d e ha hc hb hs₁ hs₂ hζ1 ht hus hvs K
  refine ⟨hTs, ?_⟩
  set T : ℕ × ℕ → ℂ := fun p ↦ n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, mem_product, mem_range] at hp ⊢
    constructor <;> nlinarith [hp.1, hp.2]
  have hmid : ‖∑ p ∈ S₂, T p - ∑ p ∈ S₁, T p‖ ≤ (∑ p ∈ S₂ \ S₁, B p) * t ^ J := by
    rw [← sum_sdiff hsub, add_sub_cancel_right, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    have hp' : 2 * M * J ≤ p.1 ∨ 2 * M * J ≤ p.2 := by
      have h2 := (mem_sdiff.1 hp).2
      by_contra hc
      apply h2
      simp only [S₁, mem_product, mem_range]
      omega
    exact n75_mid_term hζ hM a b c d e hs₁ hs₂ hp' ht ht1
  -- the tail
  have hrp : t ^ ((K : ℝ) / (2 * M) - 1 / 2) * t ^ (-(1 / 2 : ℝ)) = t ^ J := by
    rw [← Real.rpow_add ht]
    have : (K : ℝ) / (2 * M) - 1 / 2 + -(1 / 2) = (J : ℝ) := by
      rw [hK]; push_cast
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp; ring
    rw [this, Real.rpow_natCast]
  have hn1 : 0 ≤ ∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t (n + K) :=
    tsum_nonneg fun n ↦ n75_w_nonneg _ _ _ _ _
  have hn2 : 0 ≤ ∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t n :=
    tsum_nonneg fun n ↦ n75_w_nonneg _ _ _ _ _
  have hn3 : 0 ≤ ∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t n :=
    tsum_nonneg fun n ↦ n75_w_nonneg _ _ _ _ _
  have hn4 : 0 ≤ ∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t (n + K) :=
    tsum_nonneg fun n ↦ n75_w_nonneg _ _ _ _ _
  have hprod1 := mul_le_mul huK' hv hn2 (hn1.trans huK')
  have hprod2 := mul_le_mul hu hvK' hn4 (hn3.trans hu)
  have htail' : ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ S₂, T p‖ ≤
      Real.exp 1 * (CuK * Cv0 + Cu0 * CvK) * t ^ J := by
    refine htail.trans ?_
    have he : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
    have hs0 : 0 ≤ (∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t (n + K)) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t n) +
        (∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t n) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t (n + K)) := by positivity
    calc Real.exp t * ((∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t (n + K)) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t n) +
        (∑' n, n75_w ζ (1 / (a + c)) (|(d : ℝ)| / 2) t n) *
          (∑' n, n75_w ζ (1 / (a + c)) (|(e : ℝ)| / 2) t (n + K)))
        ≤ Real.exp 1 * (CuK * t ^ ((K : ℝ) / (2 * M) - 1 / 2) * (Cv0 * t ^ (-(1 / 2 : ℝ))) +
          Cu0 * t ^ (-(1 / 2 : ℝ)) * (CvK * t ^ ((K : ℝ) / (2 * M) - 1 / 2))) := by
          gcongr
      _ = Real.exp 1 * (CuK * Cv0 + Cu0 * CvK) *
          (t ^ ((K : ℝ) / (2 * M) - 1 / 2) * t ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [hrp]
  calc ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ S₁, T p‖
      ≤ ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ S₂, T p‖ +
        ‖∑ p ∈ S₂, T p - ∑ p ∈ S₁, T p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add htail' hmid

lemma n75_tB_zeta_zero {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (a b c d e : ℤ) (s₁ s₂ : ℂ) {m n : ℕ} (hmn : M ≤ m ∨ M ≤ n) :
    n75_tB a b c d e s₁ s₂ ζ m n = 0 := by
  have h0 : ∀ g, M ≤ g → qPochhammer (-ζ) ζ g = 0 := fun g hg ↦
    ((n69_c_lemmaP174 hζ hM).2.1.2 g).2 hg
  unfold n75_tB
  rcases hmn with h | h
  · rw [h0 m h]; ring
  · rw [h0 n h]; ring

/-- At `q = ζ` the series terminates: its terms vanish for `m ≥ M` or `n ≥ M`. -/
lemma n75_fB_zeta {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (a b c d e : ℤ) (s₁ s₂ : ℂ) {K : ℕ} (hK : M ≤ K) :
    Summable (fun p : ℕ × ℕ ↦ n75_tB a b c d e s₁ s₂ ζ p.1 p.2) ∧
    n75_fB a b c d e s₁ s₂ ζ = ∑ p ∈ range K ×ˢ range K, n75_tB a b c d e s₁ s₂ ζ p.1 p.2 := by
  have hz : ∀ p ∉ range K ×ˢ range K, n75_tB a b c d e s₁ s₂ ζ p.1 p.2 = 0 := by
    intro p hp
    simp only [mem_product, mem_range, not_and_or, not_lt] at hp
    exact n75_tB_zeta_zero hζ hM a b c d e s₁ s₂ (by omega)
  exact ⟨summable_of_ne_finset_zero hz, tsum_eq_sum hz⟩

/-- The partial sum over `m, n < K` as an entire function of `z` (`q = ζe^{−z}`). -/
def n75_PB (a b c d e : ℤ) (s₁ s₂ ζ : ℂ) (K : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ range K ×ˢ range K, s₁ ^ p.1 * s₂ ^ p.2 *
    (ζ ^ (n75_E a b c d e p.1 p.2) * cexp (-((n75_E a b c d e p.1 p.2 : ℂ) * z))) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) p.1 *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) p.2

lemma n75_PB_eq (a b c d e : ℤ) (s₁ s₂ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (K : ℕ) (z : ℂ) :
    n75_PB a b c d e s₁ s₂ ζ K z =
      ∑ p ∈ range K ×ˢ range K, n75_tB a b c d e s₁ s₂ (ζ * cexp (-z)) p.1 p.2 := by
  unfold n75_PB n75_tB
  exact sum_congr rfl fun p _ ↦ by rw [n75_zpow_eq hζ]

lemma n75_PB_diff (a b c d e : ℤ) (s₁ s₂ ζ : ℂ) (K : ℕ) :
    Differentiable ℂ (n75_PB a b c d e s₁ s₂ ζ K) := by
  unfold n75_PB qPochhammer
  fun_prop

/-- **The limit from entire approximants**: if `‖F(t) − P_J(t)‖ ≤ C_J·t^J` on `(0, 1]` for every
`J` with entire `P_J`, then `F(t) → P_1(0)` as `t → 0⁺`. -/
theorem n75_lim_of_approx {F : ℝ → ℂ} {P : ℕ → ℂ → ℂ} (hP : ∀ J, Differentiable ℂ (P J))
    (hf : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖F t - P J t‖ ≤ C * t ^ J) :
    Tendsto F (𝓝[>] 0) (𝓝 (P 1 0)) := by
  obtain ⟨C, hC⟩ := hf 1
  have hcont : Tendsto (fun t : ℝ ↦ P 1 t) (𝓝[>] 0) (𝓝 (P 1 0)) := by
    have := ((hP 1).continuous.comp Complex.continuous_ofReal).tendsto 0
    simp only [Function.comp_def, Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun t : ℝ ↦ C * t ^ 1) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ C * t ^ 1) (𝓝 0) (𝓝 (C * 0 ^ 1)) :=
      (continuous_const.mul (continuous_pow 1)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun t : ℝ ↦ F t - P 1 t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hC t ht.1 ht.2.le
  have := hdiff.add hcont
  rw [zero_add] at this
  exact this.congr fun t ↦ by ring

/-- At `q = −1` the series is `1`: all terms but the one at `(0, 0)` vanish. -/
lemma n75_fB_neg_one (a b c d e : ℤ) (s₁ s₂ : ℂ) : n75_fB a b c d e s₁ s₂ (-1) = 1 := by
  have hp : ∀ m : ℕ, 0 < m → qPochhammer (-(-1 : ℂ)) (-1) m = 0 := by
    intro m hm
    unfold qPochhammer
    exact prod_eq_zero (i := 0) (by simp; omega) (by simp)
  unfold n75_fB
  rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
  · simp [n75_tB, n75_E, qPochhammer]
  · intro p hp0
    unfold n75_tB
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · have h2 : 0 < p.2 := by
        rcases Nat.eq_zero_or_pos p.2 with h2 | h2
        · exact absurd (Prod.ext h1 h2) hp0
        · exact h2
      rw [hp p.2 h2, mul_zero]
    · rw [hp p.1 h1]; ring

/-- **v180 Theorem 186** (case B: two factors `(−q)`), at `q = ζe^{−t}`, `ζ` a primitive root of
unity of even order `N = 2M`, `f = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n` with
`E(m, n) = (am² + dm)/2 + bmn + (cn² + en)/2`, `a, c > 0`, `ac > b²`:
(1) for every `J`, `f = Σ_{m,n<NJ} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n + O(t^J)` (for `J = 0`: `f` is
bounded on the radius), the double series converging absolutely; (2) at `q = ζ` the terms with
`m ≥ M` or `n ≥ M` are `0`, so `f(ζ) = Σ_{m,n<M} …` is the terminating series; (3)
`f(ζe^{−t}) → f(ζ)`; (4) `f(ζe^{−t})` has an asymptotic expansion `Σ_k A_k t^k` to all orders;
(5) `f(−1) = 1`.

Scope: setting as in the text with `(−q)_m = qPochhammer (−q) q m`, the exponent by integer
division (exact for `a ≡ d`, `c ≡ e mod 2`; the theorem holds for the floor in general).
Hypotheses that differ: the signs `s₁, s₂` may be any complex numbers of modulus `1`. Nothing of
the statement is left out.
[formalises: v180 Theorem 186] -/
theorem n75_thm186 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {a b c : ℤ} (d e : ℤ) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {s₁ s₂ : ℂ}
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ℕ × ℕ ↦ n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2) ∧
      ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) - ∑ p ∈ range (2 * M * J) ×ˢ
        range (2 * M * J), n75_tB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤
        C * t ^ J) ∧
    ((∀ m n : ℕ, M ≤ m ∨ M ≤ n → n75_tB a b c d e s₁ s₂ ζ m n = 0) ∧
      Summable (fun p : ℕ × ℕ ↦ n75_tB a b c d e s₁ s₂ ζ p.1 p.2) ∧
      n75_fB a b c d e s₁ s₂ ζ = ∑ p ∈ range M ×ˢ range M, n75_tB a b c d e s₁ s₂ ζ p.1 p.2) ∧
    Tendsto (fun t : ℝ ↦ n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 (n75_fB a b c d e s₁ s₂ ζ)) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ))) -
        ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤ C * t ^ J) ∧
    n75_fB a b c d e s₁ s₂ (-1) = 1 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsum := n75_thm186_sum hζ hM d e ha hc hb hs₁ hs₂
  obtain ⟨hzs, hzf⟩ := n75_fB_zeta hζ hM a b c d e s₁ s₂ (le_refl M)
  refine ⟨hsum, ⟨fun m n h ↦ n75_tB_zeta_zero hζ hM a b c d e s₁ s₂ h, hzs, hzf⟩, ?_,
    expansion_of_entire_approx (P := fun J ↦ n75_PB a b c d e s₁ s₂ ζ (2 * M * J))
      (fun J ↦ n75_PB_diff a b c d e s₁ s₂ ζ _) (fun J ↦ ?_), n75_fB_neg_one a b c d e s₁ s₂⟩
  · -- the limit
    have hP0 : n75_PB a b c d e s₁ s₂ ζ (2 * M * 1) 0 = n75_fB a b c d e s₁ s₂ ζ := by
      rw [n75_PB_eq a b c d e s₁ s₂ hζ0, neg_zero, Complex.exp_zero]
      simp only [mul_one]
      rw [(n75_fB_zeta hζ hM a b c d e s₁ s₂ (by omega : M ≤ 2 * M)).2]
    rw [← hP0]
    refine n75_lim_of_approx (P := fun J ↦ n75_PB a b c d e s₁ s₂ ζ (2 * M * J))
      (fun J ↦ n75_PB_diff a b c d e s₁ s₂ ζ _) fun J ↦ ?_
    obtain ⟨C, hC⟩ := hsum J
    refine ⟨C, fun t ht ht1 ↦ ?_⟩
    rw [n75_PB_eq a b c d e s₁ s₂ hζ0]
    exact (hC t ht ht1).2
  · obtain ⟨C, hC⟩ := hsum J
    refine ⟨C, fun t ht ht1 ↦ ?_⟩
    rw [n75_PB_eq a b c d e s₁ s₂ hζ0]
    exact (hC t ht ht1).2

end MockTheta.N75
