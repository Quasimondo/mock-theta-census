module

public import MockTheta.N75JT189a
public import MockTheta.N75HT188d
import Mathlib.Tactic

/-!
# v181 Theorem 189, part 2: the terms `τ_{m,n}` at a root of unity of odd order

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, two factors `(−q)` without signs:
`τ_{m,n} = q^{E(m,n)}(−q)_m(−q)_n` (`n75_j_term`, the term of Lemma P167 of v174 with
`ε₁ = ε₂ = −1`), `f = Σ τ_{m,n}` (`n75_j_f`), `E_τ = Σ_{k,l} τ_{Nk,Nl}` (`n75_j_Et`).

* `τ_{m,n} = β_m^{(a,d)}β_n^{(c,e)}q^{bmn}` (`n75_j_term_eq`), so by Lemma P166 (a) for both
  factors `|log|τ_{m,n}| − H_odd(U, V)/(N²t) + (dmt + ent)/2| ≤ C` with `U = Nmt`, `V = Nnt`
  (`n75_j_term_bd`);
* with `H_odd ≤ μ − Q(U − U*, V − V*)` this gives, for every region `S` on which
  `|(U, V) − (U*, V*)|² ≥ κ`, `Σ_{(U,V)∈S} |τ_{m,n}| ≤ (C/t)e^{(μ − λκ)/(N²t)}`
  (`n75_j_term_gauss`, two Gaussian sums);
* the largest term: `|τ_{Nk*,Nl*}| ≥ c₁e^{μ/(N²t)}` for `k* = ⌊U*/(N²t)⌋`, `l* = ⌊V*/(N²t)⌋`
  when `(U*, V*)` is interior (`n75_j_central`).
-/

@[expose] public section

open Finset Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.K159

/-- The term `τ_{m,n} = q^{E(m,n)}(−q)_m(−q)_n`, `q = ζe^{−t}`. -/
def n75_j_term (ζ : ℂ) (t : ℝ) (a b c d e : ℤ) (p : ℕ × ℕ) : ℂ :=
  n74_b_term ζ t 1 1 a b c d e (-1) (-1) p

/-- `f = Σ_{m,n≥0} q^{E(m,n)}(−q)_m(−q)_n`. -/
def n75_j_f (ζ : ℂ) (t : ℝ) (a b c d e : ℤ) : ℂ := n74_b_f ζ t 1 1 a b c d e (-1) (-1)

lemma n75_j_f_eq (ζ : ℂ) (t : ℝ) (a b c d e : ℤ) :
    n75_j_f ζ t a b c d e = ∑' p, n75_j_term ζ t a b c d e p := rfl

/-- `E_τ = Σ_{k,l≥0} τ_{Nk,Nl}`. -/
def n75_j_Et (N : ℕ) (ζ : ℂ) (t : ℝ) (a b c d e : ℤ) : ℂ :=
  ∑' p : ℕ × ℕ, n75_j_term ζ t a b c d e (N * p.1, N * p.2)

lemma n75_j_kfE {a b c d e : ℤ} (had : Even (a + d)) (hce : Even (c + e)) (m n : ℤ) :
    2 * kf_E a b c d e m n = a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n :=
  kf_two_E (by rw [show a - d = a + d - 2 * d by ring]; exact had.sub (even_two_mul d))
    (by rw [show c - e = c + e - 2 * e by ring]; exact hce.sub (even_two_mul e)) m n

/-- `τ_{m,n} = β_m^{(a,d)}·β_n^{(c,e)}·q^{bmn}`. -/
lemma n75_j_term_eq {ζ : ℂ} (hζ0 : ζ ≠ 0) {a b c d e : ℤ} (had : Even (a + d))
    (hce : Even (c + e)) (t : ℝ) (m n : ℕ) :
    n75_j_term ζ t a b c d e (m, n) = n75_d_beta180 ζ a d t m * n75_d_beta180 ζ c e t n *
      (ζ * (Real.exp (-t) : ℂ)) ^ (b * m * n) := by
  have hE : kf_E a b c d e m n = n75_d_E1 a d m + b * m * n + n75_d_E1 c e n := by
    have h1 := n75_j_kfE (b := b) had hce m n
    have h2 := n75_d_E1_two had m
    have h3 := n75_d_E1_two hce n
    linarith
  have hq : ζ * cexp (-(t : ℂ)) = ζ * (Real.exp (-t) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  set q : ℂ := ζ * (Real.exp (-t) : ℂ) with hqd
  have hq0 : q ≠ 0 := mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')
  simp only [n75_j_term, n74_b_term, n74_b_F, hq, n75_d_beta180, one_pow, mul_one, neg_neg,
    zpow_one]
  rw [← hqd, hE, zpow_add₀ hq0, zpow_add₀ hq0]
  ring

lemma n75_j_term_ne {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (had : Even (a + d)) (hce : Even (c + e)) {t : ℝ} (ht : 0 < t) (p : ℕ × ℕ) :
    n75_j_term ζ t a b c d e p ≠ 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  rw [show p = (p.1, p.2) from rfl, n75_j_term_eq hζ0 had hce]
  refine mul_ne_zero (mul_ne_zero (n75_d_beta180_ne hN hζ a d ht _)
    (n75_d_beta180_ne hN hζ c e ht _)) (zpow_ne_zero _ ?_)
  exact mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')

/-- The exponent: `k_a(U)/(N²t) + k_c(V)/(N²t) − tbmn = H_odd(U, V)/(N²t)`. -/
lemma n75_j_exp_id {N : ℕ} (hN : 0 < N) (a b c : ℤ) {t : ℝ} (ht : 0 < t) (m n : ℕ) :
    n75_d_k a (N * (m * t)) / (N ^ 2 * t) + n75_d_k c (N * (n * t)) / (N ^ 2 * t) -
      t * ((b * m * n : ℤ) : ℝ) = n75_j_H a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold n75_d_k n75_j_H n74_b_Q
  rw [n75_h_B_eq (by positivity), n75_h_B_eq (by positivity)]
  push_cast
  field_simp
  ring

/-- **The terms** (Lemma P166 (a) for both factors). -/
lemma n75_j_term_bd {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (had : Even (a + d)) (hce : Even (c + e)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m n : ℕ,
      Real.exp (-C) * Real.exp (n75_j_H a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) -
          (d * (m * t) + e * (n * t)) / 2) ≤ ‖n75_j_term ζ t a b c d e (m, n)‖ ∧
      ‖n75_j_term ζ t a b c d e (m, n)‖ ≤
        Real.exp C * Real.exp (n75_j_H a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) -
          (d * (m * t) + e * (n * t)) / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := n75_d_beta180_bd hN hζ had
  obtain ⟨C₂, hC₂, h₂⟩ := n75_d_beta180_bd hN hζ hce
  refine ⟨C₁ + C₂, by positivity, fun t ht m n ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  have hq := n75_d_norm_qpow hN.pos hζ t (b * m * n)
  have hid := n75_j_exp_id hN.pos a b c ht m n
  have hnorm : ‖n75_j_term ζ t a b c d e (m, n)‖ =
      ‖n75_d_beta180 ζ a d t m‖ * ‖n75_d_beta180 ζ c e t n‖ *
        Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) := by
    rw [n75_j_term_eq hζ0 had hce, norm_mul, norm_mul, hq]
  have hsplit : Real.exp (n75_j_H a b c (N * (m * t)) (N * (n * t)) / (N ^ 2 * t) -
      (d * (m * t) + e * (n * t)) / 2) =
      Real.exp (n75_d_k a (N * (m * t)) / (N ^ 2 * t) - d * (m * t) / 2) *
        Real.exp (n75_d_k c (N * (n * t)) / (N ^ 2 * t) - e * (n * t) / 2) *
        Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← hid]; congr 1; ring
  rw [hnorm, hsplit]
  obtain ⟨l1, u1⟩ := h₁ t ht m
  obtain ⟨l2, u2⟩ := h₂ t ht n
  have hE := Real.exp_pos (-(t * ((b * m * n : ℤ) : ℝ)))
  constructor
  · rw [neg_add, Real.exp_add]
    have := mul_le_mul l1 l2 (by positivity) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_right this hE.le
    calc _ = Real.exp (-C₁) * Real.exp (n75_d_k a (N * (m * t)) / (N ^ 2 * t) - d * (m * t) / 2) *
          (Real.exp (-C₂) * Real.exp (n75_d_k c (N * (n * t)) / (N ^ 2 * t) - e * (n * t) / 2)) *
          Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) := by ring
      _ ≤ _ := this
  · rw [Real.exp_add]
    have := mul_le_mul u1 u2 (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right this hE.le
    calc _ ≤ Real.exp C₁ * Real.exp (n75_d_k a (N * (m * t)) / (N ^ 2 * t) - d * (m * t) / 2) *
          (Real.exp C₂ * Real.exp (n75_d_k c (N * (n * t)) / (N ^ 2 * t) - e * (n * t) / 2)) *
          Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) := this
      _ = _ := by ring

/-! ### Gaussian sums -/

/-- `Σ_m exp(D·mt − λ(Nmt − u₀)²/(N²t)) ≤ C/√t` for `0 < t ≤ 1`. -/
lemma n75_j_gsum {N : ℕ} (hN : 0 < N) {lam D u₀ : ℝ} (hl : 0 < lam) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun m : ℕ ↦ Real.exp (D * (m * t) - lam * (N * (m * t) - u₀) ^ 2 / (N ^ 2 * t))) ∧
      ∑' m : ℕ, Real.exp (D * (m * t) - lam * (N * (m * t) - u₀) ^ 2 / (N ^ 2 * t)) ≤
        C / Real.sqrt t := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set M : ℝ := D * |u₀ / N| + D ^ 2 / (2 * lam) + 1 / 4 with hM
  set s₀ : ℝ := Real.sqrt (lam / 2) with hs₀
  have hs0 : 0 < s₀ := Real.sqrt_pos.2 (by positivity)
  have hs2 : s₀ ^ 2 = lam / 2 := Real.sq_sqrt (by positivity)
  refine ⟨Real.exp M * (2 * Real.exp s₀ * (1 + 1 / s₀)), by positivity, fun t ht ht1 ↦ ?_⟩
  set a₀ : ℝ := s₀ * Real.sqrt t with ha₀
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀2 : a₀ ^ 2 = lam * t / 2 := by rw [ha₀, mul_pow, hs2, hst2]; ring
  set v : ℝ := u₀ / N with hv
  set y : ℝ := v / t with hy
  have hterm : ∀ m : ℕ, Real.exp (D * (m * t) - lam * (N * (m * t) - u₀) ^ 2 / (N ^ 2 * t)) ≤
      Real.exp M * Real.exp (-(a₀ * |(m : ℝ) - y|)) := by
    intro m
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    set z : ℝ := (m : ℝ) - y with hz
    have hx : (m : ℝ) * t - v = t * z := by rw [hz, hy]; field_simp
    have e1 : lam * (N * (m * t) - u₀) ^ 2 / (N ^ 2 * t) = lam * t * z ^ 2 := by
      have : (N : ℝ) * (m * t) - u₀ = N * ((m : ℝ) * t - v) := by rw [hv]; field_simp
      rw [this, hx]; field_simp
    have e2 : D * (m * t) = D * (t * z) + D * v := by rw [← hx]; ring
    rw [e1, e2]
    have h1 : D * (t * z) ≤ D * (t * |z|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self z) ht.le) hD
    have h2 : D * (t * |z|) ≤ lam * t * z ^ 2 / 2 + D ^ 2 / (2 * lam) := by
      have hsq : 0 ≤ (lam * |z| - D) ^ 2 * t / (2 * lam) := by positivity
      have e : (lam * |z| - D) ^ 2 * t / (2 * lam) =
          lam * t * |z| ^ 2 / 2 - D * (t * |z|) + D ^ 2 * t / (2 * lam) := by
        field_simp; ring
      have e3 : D ^ 2 * t / (2 * lam) ≤ D ^ 2 / (2 * lam) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg D) ht1) (by positivity)
      rw [sq_abs] at e
      linarith
    have h3 : D * v ≤ D * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) hD
    have h4 : a₀ * |z| - 1 / 4 ≤ lam * t * z ^ 2 / 2 := by
      have := sq_nonneg (a₀ * |z| - 1 / 2)
      have e : (a₀ * |z|) ^ 2 = lam * t * z ^ 2 / 2 := by rw [mul_pow, sq_abs, ha₀2]; ring
      nlinarith
    rw [hM]
    linarith
  obtain ⟨hgs, hgle⟩ := n74_b_two_sided ha₀0 y
  have hs := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm
    (hgs.mul_left (Real.exp M))
  refine ⟨hs, ?_⟩
  refine (hs.tsum_le_tsum hterm (hgs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h1 : Real.exp a₀ ≤ Real.exp s₀ := Real.exp_le_exp.2 (by
    rw [ha₀]; nlinarith)
  have h2 : 1 + 1 / a₀ ≤ (1 + 1 / s₀) / Real.sqrt t := by
    rw [le_div_iff₀ hst, add_mul, one_mul]
    have e1 : 1 / a₀ * Real.sqrt t = 1 / s₀ := by
      rw [ha₀]; field_simp
    rw [e1]
    linarith
  calc Real.exp M * ∑' m : ℕ, Real.exp (-(a₀ * |(m : ℝ) - y|)) ≤
      Real.exp M * (2 * Real.exp a₀ * (1 + 1 / a₀)) :=
        mul_le_mul_of_nonneg_left hgle (by positivity)
    _ ≤ Real.exp M * (2 * Real.exp s₀ * ((1 + 1 / s₀) / Real.sqrt t)) := by
        gcongr
    _ = _ := by field_simp

/-- **The sums over regions**: if `|(U, V) − (U*, V*)|² ≥ κ` on `S`, then
`Σ_{(Nmt, Nnt) ∈ S} |τ_{m,n}| ≤ (C/t)·e^{(μ − λκ)/(N²t)}` for `0 < t ≤ 1`. -/
lemma n75_j_term_gauss {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (S : Set (ℝ × ℝ)) (κ : ℝ),
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S →
        κ ≤ (U - (n75_j_pstar a b c).1) ^ 2 + (V - (n75_j_pstar a b c).2) ^ 2) →
      Summable (fun p : ℕ × ℕ ↦
        {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
        (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) p) ∧
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
        (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) p ≤
        C / t * Real.exp ((n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 -
          n74_b_lam a b c * κ) / (N ^ 2 * t)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := n75_j_term_bd hN hζ (b := b) had hce
  obtain ⟨hU0, hV0, hquad⟩ := n75_j_pstar_spec ha hc hb
  have hl := n74_b_lam_pos ha hc hb
  set U₀ := (n75_j_pstar a b c).1
  set V₀ := (n75_j_pstar a b c).2
  set μ := n75_j_H a b c U₀ V₀
  set lam := n74_b_lam a b c
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  obtain ⟨C₁, hC₁, hg₁⟩ := n75_j_gsum hN.pos (lam := lam) (D := |(d : ℝ)| / 2) (u₀ := U₀) hl
    (by positivity)
  obtain ⟨C₂, hC₂, hg₂⟩ := n75_j_gsum hN.pos (lam := lam) (D := |(e : ℝ)| / 2) (u₀ := V₀) hl
    (by positivity)
  refine ⟨Real.exp C₀ * (C₁ * C₂), by positivity, fun t ht ht1 S κ hS ↦ ?_⟩
  obtain ⟨hs₁, hle₁⟩ := hg₁ t ht ht1
  obtain ⟨hs₂, hle₂⟩ := hg₂ t ht ht1
  set G₁ := fun m : ℕ ↦ Real.exp (|(d : ℝ)| / 2 * (m * t) - lam * (N * (m * t) - U₀) ^ 2 /
    (N ^ 2 * t)) with hG₁
  set G₂ := fun n : ℕ ↦ Real.exp (|(e : ℝ)| / 2 * (n * t) - lam * (N * (n * t) - V₀) ^ 2 /
    (N ^ 2 * t)) with hG₂
  set K := Real.exp C₀ * Real.exp ((μ - lam * κ) / (N ^ 2 * t)) with hK
  have hpt : ∀ p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S}.indicator
      (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) p ≤ K * (G₁ p.1 * G₂ p.2) := by
    intro p
    by_cases hp : ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈ S
    · rw [Set.indicator_of_mem (by exact hp)]
      have hUV := hS _ _ (by positivity) (by positivity) hp
      have hq := hquad (N * (p.1 * t)) (N * (p.2 * t)) (by positivity) (by positivity)
      have hQ := n74_b_Q_ge_lam (b := b) ha hc (N * (p.1 * t) - U₀) (N * (p.2 * t) - V₀)
      refine (hbd t ht p.1 p.2).2.trans ?_
      simp only [hK, hG₁, hG₂, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hd : -((d : ℝ) * (p.1 * t)) ≤ |(d : ℝ)| * (p.1 * t) := by
        have := mul_le_mul_of_nonneg_right (neg_le_abs (d : ℝ))
          (by positivity : (0 : ℝ) ≤ p.1 * t)
        linarith
      have he : -((e : ℝ) * (p.2 * t)) ≤ |(e : ℝ)| * (p.2 * t) := by
        have := mul_le_mul_of_nonneg_right (neg_le_abs (e : ℝ))
          (by positivity : (0 : ℝ) ≤ p.2 * t)
        linarith
      have hH : n75_j_H a b c (N * (p.1 * t)) (N * (p.2 * t)) ≤
          μ - lam * κ - lam * ((N * (p.1 * t) - U₀) ^ 2 + (N * (p.2 * t) - V₀) ^ 2) := by
        nlinarith
      have hH' : n75_j_H a b c (N * (p.1 * t)) (N * (p.2 * t)) / (N ^ 2 * t) ≤
          (μ - lam * κ) / (N ^ 2 * t) - lam * (N * (p.1 * t) - U₀) ^ 2 / (N ^ 2 * t) -
            lam * (N * (p.2 * t) - V₀) ^ 2 / (N ^ 2 * t) := by
        have := div_le_div_of_nonneg_right hH (by positivity : (0 : ℝ) ≤ N ^ 2 * t)
        have e : (μ - lam * κ - lam * ((N * (p.1 * t) - U₀) ^ 2 + (N * (p.2 * t) - V₀) ^ 2)) /
            (N ^ 2 * t) = (μ - lam * κ) / (N ^ 2 * t) - lam * (N * (p.1 * t) - U₀) ^ 2 /
              (N ^ 2 * t) - lam * (N * (p.2 * t) - V₀) ^ 2 / (N ^ 2 * t) := by ring
        linarith
      linarith
    · rw [Set.indicator_of_notMem (by exact hp)]
      positivity
  have hprod : Summable (fun p : ℕ × ℕ ↦ G₁ p.1 * G₂ p.2) := by
    have := summable_mul_of_summable_norm (f := G₁) (g := G₂)
      (by simpa using hs₁.abs)
      (by simpa using hs₂.abs)
    exact this
  have hsum : Summable (fun p : ℕ × ℕ ↦ K * (G₁ p.1 * G₂ p.2)) := hprod.mul_left K
  have hsI := Summable.of_nonneg_of_le (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p)
    hpt hsum
  refine ⟨hsI, (hsI.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm
    (by simpa using hs₁.abs)
    (by simpa using hs₂.abs)]
  have h12 : (∑' m, G₁ m) * (∑' n, G₂ n) ≤ C₁ / Real.sqrt t * (C₂ / Real.sqrt t) :=
    mul_le_mul hle₁ hle₂ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have e : C₁ / Real.sqrt t * (C₂ / Real.sqrt t) = C₁ * C₂ / t := by
    rw [div_mul_div_comm, hst]
  rw [e] at h12
  calc K * ((∑' m, G₁ m) * (∑' n, G₂ n)) ≤ K * (C₁ * C₂ / t) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = _ := by rw [hK]; ring

/-! ### The largest term -/

/-- `H_odd` near its maximum: for `0 ≤ h ≤ 1`, `h ≤ U₀`, `h ≤ V₀`, `U₀ − h ≤ U ≤ U₀`,
`V₀ − h ≤ V ≤ V₀`: `H_odd(U, V) ≥ H_odd(U₀, V₀) − K₀h`. -/
lemma n75_j_H_near {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) {U₀ V₀ : ℝ} (hU₀ : 0 ≤ U₀)
    (hV₀ : 0 ≤ V₀) {h U V : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hhU : h ≤ U₀) (hhV : h ≤ V₀)
    (hU1 : U₀ - h ≤ U) (hU2 : U ≤ U₀) (hV1 : V₀ - h ≤ V) (hV2 : V ≤ V₀) :
    n75_j_H a b c U₀ V₀ - (2 * Real.log 2 +
      (a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)) * h ≤
      n75_j_H a b c U V := by
  have hA1 := n74_b_B_lip (by linarith : 0 ≤ U) hU2
  have hA2 := n74_b_B_lip (by linarith : 0 ≤ V) hV2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1' : (U₀ - U) * Real.log 2 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl2.le
  have hA2' : (V₀ - V) * Real.log 2 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl2.le
  set h₁ := U₀ - U
  set h₂ := V₀ - V
  have h10 : 0 ≤ h₁ := by simp only [h₁]; linarith
  have h20 : 0 ≤ h₂ := by simp only [h₂]; linarith
  have h11 : h₁ ≤ h := by simp only [h₁]; linarith
  have h21 : h₂ ≤ h := by simp only [h₂]; linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hQ : n74_b_Q a b c U V - n74_b_Q a b c U₀ V₀ ≤
      ((a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)) * h := by
    have eU : U = U₀ - h₁ := by simp only [h₁]; ring
    have eV : V = V₀ - h₂ := by simp only [h₂]; ring
    rw [eU, eV]
    unfold n74_b_Q
    have e : ((a : ℝ) * (U₀ - h₁) ^ 2 + 2 * b * (U₀ - h₁) * (V₀ - h₂) + c * (V₀ - h₂) ^ 2) / 2 -
        (a * U₀ ^ 2 + 2 * b * U₀ * V₀ + c * V₀ ^ 2) / 2 =
        -(a * U₀ * h₁) - b * (U₀ * h₂ + V₀ * h₁) - c * V₀ * h₂ +
          (a * h₁ ^ 2 + 2 * b * h₁ * h₂ + c * h₂ ^ 2) / 2 := by ring
    rw [e]
    have hb1 : -((b : ℝ) * (U₀ * h₂ + V₀ * h₁)) ≤ |(b : ℝ)| * (U₀ + V₀) * h := by
      have : |(b : ℝ) * (U₀ * h₂ + V₀ * h₁)| ≤ |(b : ℝ)| * (U₀ + V₀) * h := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ U₀ * h₂ + V₀ * h₁), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith
      linarith [neg_abs_le ((b : ℝ) * (U₀ * h₂ + V₀ * h₁))]
    have hp : h₁ * h₂ ≤ h := by
      have := mul_le_mul h11 (h21.trans hh1) h20 hh; linarith
    have hb2a : (b : ℝ) * (h₁ * h₂) ≤ |(b : ℝ)| * (h₁ * h₂) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hb2b : |(b : ℝ)| * (h₁ * h₂) ≤ |(b : ℝ)| * h :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have hp1 : h₁ * h₁ ≤ h := by
      have := mul_le_mul h11 (h11.trans hh1) h10 hh; linarith
    have hp2 : h₂ * h₂ ≤ h := by
      have := mul_le_mul h21 (h21.trans hh1) h20 hh; linarith
    have hq1 : (a : ℝ) * (h₁ * h₁) ≤ a * h := mul_le_mul_of_nonneg_left hp1 ha'.le
    have hq2 : (c : ℝ) * (h₂ * h₂) ≤ c * h := mul_le_mul_of_nonneg_left hp2 hc'.le
    have : 0 ≤ (a : ℝ) * U₀ * h₁ := by positivity
    have : 0 ≤ (c : ℝ) * V₀ * h₂ := by positivity
    have e2 : ((a : ℝ) * h₁ ^ 2 + 2 * b * h₁ * h₂ + c * h₂ ^ 2) / 2 =
        ((a : ℝ) * (h₁ * h₁) + 2 * (b * (h₁ * h₂)) + c * (h₂ * h₂)) / 2 := by ring
    rw [e2]
    have : 0 ≤ (a : ℝ) * U₀ * h := by positivity
    have : 0 ≤ (c : ℝ) * V₀ * h := by positivity
    have : 0 ≤ |(b : ℝ)| * h := by positivity
    have : 0 ≤ (a : ℝ) * h := by positivity
    have : 0 ≤ (c : ℝ) * h := by positivity
    linarith
  unfold n75_j_H
  linarith

/-- **The largest term**: `|τ_{Nk*,Nl*}| ≥ c₁e^{μ/(N²t)}`. -/
lemma n75_j_central {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e))
    (hU : 0 < (n75_j_pstar a b c).1) (hV : 0 < (n75_j_pstar a b c).2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℝ, 0 < t →
      (N : ℝ) ^ 2 * t ≤ min 1 (min ((n75_j_pstar a b c).1 / 2) ((n75_j_pstar a b c).2 / 2)) →
      c₁ * Real.exp (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 /
          ((N : ℝ) ^ 2 * t)) ≤
        ‖n75_j_term ζ t a b c d e (N * ⌊(n75_j_pstar a b c).1 / ((N : ℝ) ^ 2 * t)⌋₊,
          N * ⌊(n75_j_pstar a b c).2 / ((N : ℝ) ^ 2 * t)⌋₊)‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := n75_j_term_bd hN hζ (b := b) had hce
  set U₀ := (n75_j_pstar a b c).1
  set V₀ := (n75_j_pstar a b c).2
  set K₀ := 2 * Real.log 2 + (a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)
  set K₁ := (|(d : ℝ)| * U₀ + |(e : ℝ)| * V₀) / 2
  refine ⟨Real.exp (-C₀ - K₀ - K₁), Real.exp_pos _, fun t ht hh ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  set h := (N : ℝ) ^ 2 * t with hhdef
  have hpos : 0 < h := by positivity
  set b₁ := ⌊U₀ / h⌋₊
  set b₂ := ⌊V₀ / h⌋₊
  have hb₁ : h * b₁ ≤ U₀ := by
    have := Nat.floor_le (show 0 ≤ U₀ / h by positivity)
    rw [le_div_iff₀ hpos] at this; linarith
  have hb₁' : U₀ - h ≤ h * b₁ := by
    have := Nat.lt_floor_add_one (U₀ / h)
    rw [div_lt_iff₀ hpos] at this; nlinarith
  have hb₂ : h * b₂ ≤ V₀ := by
    have := Nat.floor_le (show 0 ≤ V₀ / h by positivity)
    rw [le_div_iff₀ hpos] at this; linarith
  have hb₂' : V₀ - h ≤ h * b₂ := by
    have := Nat.lt_floor_add_one (V₀ / h)
    rw [div_lt_iff₀ hpos] at this; nlinarith
  have hh1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have hhU : h ≤ U₀ / 2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhV : h ≤ V₀ / 2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnear := n75_j_H_near (b := b) ha hc hU.le hV.le hpos.le hh1 (by linarith) (by linarith)
    hb₁' hb₁ hb₂' hb₂
  have hg := (hbd t ht (N * b₁) (N * b₂)).1
  have eU : (N : ℝ) * (((N * b₁ : ℕ) : ℝ) * t) = h * b₁ := by
    rw [hhdef]; push_cast; ring
  have eV : (N : ℝ) * (((N * b₂ : ℕ) : ℝ) * t) = h * b₂ := by
    rw [hhdef]; push_cast; ring
  rw [eU, eV] at hg
  have key : n75_j_H a b c U₀ V₀ / h - K₀ - K₁ ≤
      n75_j_H a b c (h * b₁) (h * b₂) / h -
        (d * (((N * b₁ : ℕ) : ℝ) * t) + e * (((N * b₂ : ℕ) : ℝ) * t)) / 2 := by
    have h1 : n75_j_H a b c U₀ V₀ / h - K₀ ≤ n75_j_H a b c (h * b₁) (h * b₂) / h := by
      rw [div_sub' hpos.ne', div_le_div_iff_of_pos_right hpos]
      nlinarith
    have hm1 : ((N * b₁ : ℕ) : ℝ) * t ≤ U₀ / N := by
      rw [le_div_iff₀ hNr]; push_cast; nlinarith
    have hm2 : ((N * b₂ : ℕ) : ℝ) * t ≤ V₀ / N := by
      rw [le_div_iff₀ hNr]; push_cast; nlinarith
    have hm1' : U₀ / N ≤ U₀ := div_le_self hU.le hN1
    have hm2' : V₀ / N ≤ V₀ := div_le_self hV.le hN1
    have hd : (d : ℝ) * (((N * b₁ : ℕ) : ℝ) * t) ≤ |(d : ℝ)| * U₀ := by
      have h0 : (0 : ℝ) ≤ ((N * b₁ : ℕ) : ℝ) * t := by positivity
      calc (d : ℝ) * (((N * b₁ : ℕ) : ℝ) * t) ≤ |(d : ℝ)| * (((N * b₁ : ℕ) : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |(d : ℝ)| * U₀ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have he : (e : ℝ) * (((N * b₂ : ℕ) : ℝ) * t) ≤ |(e : ℝ)| * V₀ := by
      have h0 : (0 : ℝ) ≤ ((N * b₂ : ℕ) : ℝ) * t := by positivity
      calc (e : ℝ) * (((N * b₂ : ℕ) : ℝ) * t) ≤ |(e : ℝ)| * (((N * b₂ : ℕ) : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |(e : ℝ)| * V₀ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    simp only [K₁]
    linarith
  calc Real.exp (-C₀ - K₀ - K₁) * Real.exp (n75_j_H a b c U₀ V₀ / h) =
      Real.exp (-C₀) * Real.exp (n75_j_H a b c U₀ V₀ / h - K₀ - K₁) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (Real.exp_pos _).le
    _ ≤ _ := hg

end MockTheta.N75
