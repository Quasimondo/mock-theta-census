module

public import MockTheta.LemmaP256
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v231: Theorem 242, `F(z; q)` near a root of unity of even order

`F(z; q) = Σ_n zⁿq^{n(n+1)/2}(−q; q)_n`. For even `m`, `ζ = e^{2πih/m}` with `gcd(h, m) = 1` and
`|z| = 1`: `|F(z; ζe^{−t}) − Σ_{n<m/2} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n| ≤ C·t` for `0 < t ≤ t₀`, with
`t₀`, `C` depending on `m` only. The proof is the addendum's: the factor `1 + q^{m/2}` is
`1 − e^{−mt/2}`; the products over full blocks of `m` factors are at most `(8/5)·min(1, lm²t)` by
`Π_{ρ}(1 + ζ^ρλ) = 1 − λ^m`; the sum over the blocks against `e^{−m²tj²/2}`.
-/

@[expose] public section

open Complex Finset Polynomial
open scoped Real

noncomputable section

namespace MockTheta.V231

/-- `(−q; q)_n = Π_{k=1}^{n} (1 + q^k)`. -/
def pochN (q : ℂ) (n : ℕ) : ℂ := ∏ k ∈ range n, (1 + q ^ (k + 1))

/-- `F(z; q) = Σ_n zⁿq^{n(n+1)/2}(−q; q)_n`. -/
def Fz (z q : ℂ) : ℂ := ∑' n : ℕ, z ^ n * q ^ (n * (n + 1) / 2) * pochN q n

/-- `ζ = e^{2πih/m}`. -/
def zeta (h m : ℕ) : ℂ := cexp (2 * π * I * (h / m))

lemma zeta_prim {h m : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) : IsPrimitiveRoot (zeta h m) m :=
  Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh

/-- `Π_{ρ<m}(1 + ζ^ρx) = 1 − x^m` for a primitive `m`-th root `ζ`, `m` even. -/
lemma prod_one_add {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm0 : 0 < m) (hm : Even m)
    (x : ℂ) : ∏ ρ ∈ range m, (1 + ζ ^ ρ * x) = 1 - x ^ m := by
  classical
  have hpoly := X_pow_sub_one_eq_prod hm0 hζ
  have hinj : Set.InjOn (fun ρ : ℕ ↦ ζ ^ ρ) (range m) := fun i hi j hj hij ↦
    hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have hset : nthRootsFinset m (1 : ℂ) = (range m).image (fun ρ : ℕ ↦ ζ ^ ρ) := by
    refine (eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · obtain ⟨ρ, -, rfl⟩ := mem_image.1 hy
      rw [mem_nthRootsFinset hm0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  rw [hset, prod_image hinj] at hpoly
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_pow hm0.ne']
  have he := congrArg (Polynomial.eval (-x⁻¹)) hpoly
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at he
  have e1 : ∏ ρ ∈ range m, (1 + ζ ^ ρ * x) = ∏ ρ ∈ range m, ((-x) * (-x⁻¹ - ζ ^ ρ)) :=
    prod_congr rfl fun ρ _ ↦ by field_simp; ring
  rw [e1, prod_mul_distrib, prod_const, card_range, ← he, hm.neg_pow, hm.neg_pow, inv_pow]
  field_simp

/-- `δ = min |1 + ωλ|` over the `m`-th roots of unity `ω ≠ −1` and `0 ≤ λ ≤ 1` is positive. -/
lemma exists_delta {m : ℕ} (hm0 : 0 < m) : ∃ δ > 0, ∀ ω : ℂ, ω ^ m = 1 → ω ≠ -1 →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → δ ≤ ‖1 + ω * x‖ := by
  classical
  set S : Set ℂ := {ω | ω ^ m = 1 ∧ ω ≠ -1}
  have hS : S.Finite := (nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun ω hω ↦ by
    simpa [mem_nthRootsFinset hm0] using hω.1
  have hK : IsCompact (S ×ˢ Set.Icc (0 : ℝ) 1) := hS.isCompact.prod isCompact_Icc
  have hne : (S ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(1, 0), ⟨one_pow m, by norm_num⟩, by norm_num⟩
  have hc : Continuous fun p : ℂ × ℝ ↦ ‖1 + p.1 * p.2‖ := by fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  refine ⟨‖1 + p0.1 * p0.2‖, ?_, fun ω hω hω1 x hx0 hx1 ↦
    isMinOn_iff.1 hmin (ω, x) ⟨⟨hω, hω1⟩, hx0, hx1⟩⟩
  refine norm_pos_iff.2 fun h0 ↦ ?_
  obtain ⟨⟨hpm, hp1⟩, hx0, hx1⟩ := hp0
  have hn : ‖p0.1‖ = 1 := norm_eq_one_of_pow_eq_one hpm hm0.ne'
  have h1 : p0.1 * p0.2 = -1 := by linear_combination h0
  have hx : p0.2 = 1 := by
    have := congrArg norm h1
    rw [norm_mul, hn, one_mul, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0] at this
    exact this
  exact hp1 (by rw [hx] at h1; simpa using h1)

/-- `|Π a_k − Π b_k| ≤ n·2ⁿ·ε` if all factors have norm at most `2` and differ by at most `ε`. -/
lemma norm_prod_sub_le (a b : ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (h : ∀ k < n, ‖a k‖ ≤ 2 ∧ ‖b k‖ ≤ 2 ∧ ‖a k - b k‖ ≤ ε) :
    ‖∏ k ∈ range n, a k - ∏ k ∈ range n, b k‖ ≤ n * 2 ^ n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun k hk ↦ h k (by omega)
    obtain ⟨ha, hb, hab⟩ := h n (by omega)
    have hA : ‖∏ k ∈ range n, a k‖ ≤ 2 ^ n := by
      rw [norm_prod]
      exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦
        (h k (by simp at hk; omega)).1).trans (by simp)
    rw [prod_range_succ, prod_range_succ,
      show (∏ k ∈ range n, a k) * a n - (∏ k ∈ range n, b k) * b n =
        (∏ k ∈ range n, a k) * (a n - b n) + (∏ k ∈ range n, a k - ∏ k ∈ range n, b k) * b n
        by ring]
    calc _ ≤ ‖∏ k ∈ range n, a k‖ * ‖a n - b n‖ +
          ‖∏ k ∈ range n, a k - ∏ k ∈ range n, b k‖ * ‖b n‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 ^ n * ε + (n * 2 ^ n * ε) * 2 := by gcongr
      _ ≤ _ := by push_cast; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- The block estimate: if `0 ≤ B_l ≤ (8/5)·min(1, lT)` then
`Π_{1≤l<j} B_l · e^{−Tj²/2} ≤ (5/2)·(9/10)^j`. -/
lemma blocks_le {T : ℝ} (hT : 0 < T) (B : ℕ → ℝ) (hB0 : ∀ l, 0 ≤ B l)
    (hB1 : ∀ l, 1 ≤ l → B l ≤ 8 / 5) (hB2 : ∀ l, 1 ≤ l → B l ≤ 8 / 5 * (l * T)) (j : ℕ) :
    (∏ l ∈ Ico 1 j, B l) * Real.exp (-T * j ^ 2 / 2) ≤ 5 / 2 * (9 / 10) ^ j := by
  set K := ⌊1 / (4 * T)⌋₊
  have hsmall : ∀ l, 1 ≤ l → l ≤ K → B l ≤ 2 / 5 := fun l hl1 hl ↦ by
    have : (l : ℝ) ≤ 1 / (4 * T) := (Nat.cast_le.2 hl).trans (Nat.floor_le (by positivity))
    have : (l : ℝ) * T ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    linarith [hB2 l hl1]
  have hP0 : 0 ≤ ∏ l ∈ Ico 1 j, B l := prod_nonneg fun l _ ↦ hB0 l
  have hE : Real.exp (-T * j ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ T * j ^ 2 := by positivity
    linarith)
  rcases le_or_gt j (K + 1) with hj | hj
  · have hP : ∏ l ∈ Ico 1 j, B l ≤ (2 / 5) ^ (j - 1) := by
      calc ∏ l ∈ Ico 1 j, B l ≤ ∏ _l ∈ Ico 1 j, (2 / 5 : ℝ) :=
            prod_le_prod₀ (fun l _ ↦ hB0 l) fun l hl ↦
              hsmall l (by simp at hl; omega) (by simp at hl; omega)
        _ = _ := by rw [prod_const, Nat.card_Ico]
    calc _ ≤ (2 / 5 : ℝ) ^ (j - 1) * 1 := mul_le_mul hP hE (Real.exp_pos _).le (by positivity)
      _ ≤ 5 / 2 * (2 / 5) ^ j := by
          rcases j with _ | j
          · norm_num
          · rw [Nat.add_sub_cancel, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 5) j]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
          (by norm_num)
  · have hsplit := prod_Ico_consecutive B (show 1 ≤ K + 1 by omega) hj.le
    have hP1 : ∏ l ∈ Ico 1 (K + 1), B l ≤ (2 / 5) ^ K := by
      calc ∏ l ∈ Ico 1 (K + 1), B l ≤ ∏ _l ∈ Ico 1 (K + 1), (2 / 5 : ℝ) :=
            prod_le_prod₀ (fun l _ ↦ hB0 l) fun l hl ↦
              hsmall l (by simp at hl; omega) (by simp at hl; omega)
        _ = _ := by rw [prod_const, Nat.card_Ico]; rfl
    have hP2 : ∏ l ∈ Ico (K + 1) j, B l ≤ (8 / 5) ^ (j - (K + 1)) := by
      calc ∏ l ∈ Ico (K + 1) j, B l ≤ ∏ _l ∈ Ico (K + 1) j, (8 / 5 : ℝ) :=
            prod_le_prod₀ (fun l _ ↦ hB0 l) fun l hl ↦ hB1 l (by simp at hl; omega)
        _ = _ := by rw [prod_const, Nat.card_Ico]
    have hP : ∏ l ∈ Ico 1 j, B l ≤ (2 / 5) ^ K * (8 / 5) ^ (j - (K + 1)) := by
      rw [← hsplit]
      exact mul_le_mul hP1 hP2 (prod_nonneg fun l _ ↦ hB0 l) (by positivity)
    -- `(2/5)^K (8/5)^{j−K−1} = (5/8)(1/4)^K (8/5)^j`
    have hpow : (2 / 5 : ℝ) ^ K * (8 / 5) ^ (j - (K + 1)) =
        5 / 8 * ((1 / 4) ^ K * (8 / 5) ^ j) := by
      rw [show (2 / 5 : ℝ) ^ K = (1 / 4) ^ K * (8 / 5) ^ K by rw [← mul_pow]; norm_num,
        show j = K + (j - (K + 1)) + 1 by omega, pow_add, pow_add]
      rw [show K + (j - (K + 1)) + 1 - (K + 1) = j - (K + 1) by omega]
      ring
    -- the Gaussian against the growth
    set c := Real.log (16 / 9)
    have hc0 : 0 < c := Real.log_pos (by norm_num)
    have hc1 : c ≤ 7 / 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 9 by norm_num); linarith
    have hl4 : 1.38 < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    have hK1 : 1 / (4 * T) < K + 1 := Nat.lt_floor_add_one _
    have hg : (16 / 9 : ℝ) ^ j * Real.exp (-T * j ^ 2 / 2) ≤ Real.exp (c ^ 2 / (2 * T)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 16 / 9 by norm_num), ← Real.exp_nat_mul,
        ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      change (j : ℝ) * c + -T * j ^ 2 / 2 ≤ c ^ 2 / (2 * T)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (T * j - c)]
    have hq : (1 / 4 : ℝ) ^ K * Real.exp (c ^ 2 / (2 * T)) ≤ 4 := by
      have h1 : c ^ 2 / (2 * T) ≤ Real.log 4 * (1 / (4 * T)) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      have hl : Real.log (1 / 4) = -Real.log 4 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      have hexp : (K : ℝ) * Real.log (1 / 4) + c ^ 2 / (2 * T) ≤ Real.log 4 := by
        rw [hl]
        nlinarith [mul_le_mul_of_nonneg_left hK1.le (by linarith : (0 : ℝ) ≤ Real.log 4)]
      calc (1 / 4 : ℝ) ^ K * Real.exp (c ^ 2 / (2 * T))
          = Real.exp ((K : ℝ) * Real.log (1 / 4) + c ^ 2 / (2 * T)) := by
            rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 hexp
        _ = 4 := Real.exp_log (by norm_num)
    have h89 : (8 / 5 : ℝ) ^ j = (16 / 9) ^ j * (9 / 10) ^ j := by
      rw [← mul_pow]; norm_num
    calc (∏ l ∈ Ico 1 j, B l) * Real.exp (-T * j ^ 2 / 2)
        ≤ (2 / 5) ^ K * (8 / 5) ^ (j - (K + 1)) * Real.exp (-T * j ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ = (5 / 8) * ((1 / 4) ^ K * ((16 / 9) ^ j * Real.exp (-T * j ^ 2 / 2))) * (9 / 10) ^ j := by
          rw [hpow, h89]; ring
      _ ≤ (5 / 8) * ((1 / 4) ^ K * Real.exp (c ^ 2 / (2 * T))) * (9 / 10) ^ j := by gcongr
      _ ≤ (5 / 8) * 4 * (9 / 10) ^ j := by gcongr
      _ = _ := by ring

/-- `(9/10)^{⌊n/m⌋} ≤ (10/9)·s^n` with `s = (9/10)^{1/m} < 1`. -/
lemma floor_geom {m : ℕ} (hm0 : 0 < m) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ n : ℕ, (9 / 10 : ℝ) ^ (n / m) ≤ 10 / 9 * s ^ n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  refine ⟨(9 / 10 : ℝ) ^ ((1 : ℝ) / m), by positivity,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), fun n ↦ ?_⟩
  have hfl : (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) hm0
    rw [sub_le_iff_le_add, div_le_iff₀ hm']
    have : (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast h.le
    linarith
  rw [← Real.rpow_natCast (9 / 10 : ℝ), ← Real.rpow_natCast ((9 / 10 : ℝ) ^ ((1 : ℝ) / m)),
    ← Real.rpow_mul (by norm_num)]
  calc (9 / 10 : ℝ) ^ ((n / m : ℕ) : ℝ) ≤ (9 / 10) ^ ((n : ℝ) / m - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfl
    _ = 10 / 9 * (9 / 10) ^ ((1 : ℝ) / m * n) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, one_div_mul_eq_div]
        field_simp

section Block

variable {m h : ℕ}

lemma zeta_half (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) : zeta h m ^ (m / 2) = -1 := by
  have hζ := zeta_prim hm0 hh
  have h2d : 2 ∣ m := even_iff_two_dvd.1 hm
  have h2 : m / 2 ≠ 0 := by omega
  have := hζ.pow_of_dvd h2 (Nat.div_dvd_of_dvd h2d)
  rw [Nat.div_div_self h2d hm0.ne'] at this
  exact this.eq_neg_one_of_two_right

lemma zeta_pow_ne (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) (hk : k ≠ m / 2) : zeta h m ^ k ≠ -1 := by
  intro hc
  have hζ := zeta_prim hm0 hh
  have h2 : zeta h m ^ (2 * k) = 1 := by rw [pow_mul', hc]; norm_num
  obtain ⟨c, hc'⟩ := (hζ.pow_eq_one_iff_dvd _).1 h2
  obtain ⟨m', rfl⟩ := hm
  rcases c with _ | _ | _ | c
  · omega
  · omega
  · have : k = m' + m' := by omega
    rw [this, hζ.pow_eq_one] at hc; norm_num at hc
  · nlinarith

/-- `Π_{ρ<m}|1 + ζ^{ρ+1}x| = 1 − x^m` for `0 ≤ x < 1`. -/
lemma prod_norm_shift (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : ∏ ρ ∈ range m, ‖1 + zeta h m ^ (ρ + 1) * x‖ = 1 - x ^ m := by
  have hζ := zeta_prim hm0 hh
  have hshift : ∏ ρ ∈ range m, (1 + zeta h m ^ (ρ + 1) * x) =
      ∏ ρ ∈ range m, (1 + zeta h m ^ ρ * x) := by
    have h1 := prod_range_succ' (fun ρ ↦ 1 + zeta h m ^ ρ * (x : ℂ)) m
    have h2 := prod_range_succ (fun ρ ↦ 1 + zeta h m ^ ρ * (x : ℂ)) m
    have hfm : (1 + zeta h m ^ m * (x : ℂ)) = 1 + zeta h m ^ 0 * (x : ℂ) := by
      rw [hζ.pow_eq_one, pow_zero]
    rw [hfm] at h2
    have hne : (1 + zeta h m ^ 0 * (x : ℂ)) ≠ 0 := by
      rw [pow_zero, one_mul]; exact_mod_cast (by linarith : (1 : ℝ) + x ≠ 0)
    exact mul_right_cancel₀ hne (h1.symm.trans h2)
  rw [← norm_prod, hshift, prod_one_add hζ hm0 hm, ← ofReal_pow, ← ofReal_one, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  linarith [pow_le_one₀ hx0 hx1.le (n := m)]

lemma one_sub_exp_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- The full block `l ≥ 1`: `Π_{ρ<m}|1 + q^{lm+ρ+1}| ≤ (8/5)(1 − e^{−lm²t})`. -/
lemma block_le (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {δ t : ℝ} (hδ : 0 < δ)
    (hδm : ∀ ω : ℂ, ω ^ m = 1 → ω ≠ -1 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → δ ≤ ‖1 + ω * x‖)
    (ht : 0 < t) (ht16 : (1 + m * t / δ) ^ (m - 1) ≤ 16 / 15) {l : ℕ} (hl : 1 ≤ l) :
    ∏ ρ ∈ range m, ‖1 + (zeta h m * (Real.exp (-t) : ℂ)) ^ (l * m + ρ + 1)‖ ≤
      8 / 5 * (1 - Real.exp (-t) ^ (l * m * m)) := by
  have hζ := zeta_prim hm0 hh
  set ζ := zeta h m
  set e := Real.exp (-t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    rwa [Real.exp_zero] at this
  set lam := e ^ (l * m)
  have hlm : l * m ≠ 0 := by positivity
  have hlam0 : 0 < lam := pow_pos he0 _
  have hlam1 : lam < 1 := pow_lt_one₀ he0.le he1 hlm
  have hm2 : 1 ≤ m / 2 := by obtain ⟨k, rfl⟩ := hm; omega
  set i0 := m / 2 - 1
  have hi0 : i0 ∈ range m := mem_range.2 (by omega)
  have hi01 : i0 + 1 = m / 2 := by omega
  set G : ℕ → ℝ := fun ρ ↦ ‖1 + ζ ^ (ρ + 1) * lam‖
  set F : ℕ → ℝ := fun ρ ↦ ‖1 + ζ ^ (ρ + 1) * ((lam * e ^ (ρ + 1) : ℝ) : ℂ)‖
  have hq : ∀ ρ, ‖1 + (ζ * (e : ℂ)) ^ (l * m + ρ + 1)‖ = F ρ := fun ρ ↦ by
    simp only [F]
    have hz : ζ ^ (l * m + ρ + 1) = ζ ^ (ρ + 1) := by
      rw [show l * m + ρ + 1 = m * l + (ρ + 1) by ring, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
        one_mul]
    have he' : (e : ℂ) ^ (l * m + ρ + 1) = ((lam * e ^ (ρ + 1) : ℝ) : ℂ) := by
      push_cast; rw [show l * m + ρ + 1 = l * m + (ρ + 1) by ring, pow_add]
      simp only [lam, ofReal_pow]
    rw [mul_pow, hz, he']
  simp only [hq]
  -- the special factor and the others
  have hFi0 : F i0 = 1 - lam * e ^ (m / 2) := by
    simp only [F]
    rw [hi01, zeta_half hm0 hm hh, show (1 : ℂ) + -1 * ((lam * e ^ (m / 2) : ℝ) : ℂ) =
      ((1 - lam * e ^ (m / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg]
    have : lam * e ^ (m / 2) ≤ 1 := by
      have := pow_le_one₀ he0.le he1.le (n := m / 2); nlinarith
    linarith
  have hGi0 : G i0 = 1 - lam := by
    simp only [G]
    rw [hi01, zeta_half hm0 hm hh, show (1 : ℂ) + -1 * (lam : ℂ) = ((1 - lam : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hF : ∀ ρ ∈ (range m).erase i0, F ρ ≤ G ρ * (1 + m * t / δ) := fun ρ hρ ↦ by
    obtain ⟨hρ0, hρm⟩ := mem_erase.1 hρ
    have hρm' := mem_range.1 hρm
    have hω : ‖ζ ^ (ρ + 1)‖ = 1 := by
      rw [norm_pow, norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm0.ne', one_pow]
    have hGδ : δ ≤ G ρ := hδm _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
      (zeta_pow_ne hm0 hm hh (by omega) (by omega) (by omega)) lam hlam0.le hlam1.le
    have hμ : 1 - e ^ (ρ + 1) ≤ m * t := by
      have := one_sub_exp_le ((ρ + 1) * t)
      rw [show e ^ (ρ + 1) = Real.exp (-((ρ + 1) * t)) by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf]
      have : ((ρ : ℝ) + 1) * t ≤ m * t := by
        gcongr; exact_mod_cast hρm'
      linarith
    have hμ0 : e ^ (ρ + 1) ≤ 1 := pow_le_one₀ he0.le he1.le
    calc F ρ = ‖(1 + ζ ^ (ρ + 1) * lam) + ζ ^ (ρ + 1) * ((lam * (e ^ (ρ + 1) - 1) : ℝ) : ℂ)‖ := by
          simp only [F]; congr 1; push_cast; ring
      _ ≤ G ρ + lam * (1 - e ^ (ρ + 1)) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul, hω, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith))]
          linarith
      _ ≤ G ρ + m * t := by nlinarith
      _ ≤ G ρ + G ρ * (m * t / δ) := by
          have hmt : m * t ≤ G ρ * (m * t / δ) :=
            calc (m : ℝ) * t = δ * (m * t / δ) := by field_simp
              _ ≤ G ρ * (m * t / δ) := mul_le_mul_of_nonneg_right hGδ (by positivity)
          linarith
      _ = G ρ * (1 + m * t / δ) := by ring
  have hG0 : ∀ ρ, 0 ≤ G ρ := fun ρ ↦ norm_nonneg _
  have hprodG : (1 - lam) * ∏ ρ ∈ (range m).erase i0, G ρ = 1 - lam ^ m := by
    rw [← hGi0, mul_prod_erase _ _ hi0]
    exact prod_norm_shift hm0 hm hh hlam0.le hlam1
  have hcard : ((range m).erase i0).card = m - 1 := by rw [card_erase_of_mem hi0, card_range]
  have hspec : 1 - lam * e ^ (m / 2) ≤ 3 / 2 * (1 - lam) := by
    have h1 : 1 - e ^ (m / 2) ≤ m * t := by
      have := one_sub_exp_le ((m / 2 : ℕ) * t)
      rw [show e ^ (m / 2) = Real.exp (-((m / 2 : ℕ) * t)) by
        rw [← Real.exp_nat_mul]; ring_nf]
      have : ((m / 2 : ℕ) : ℝ) * t ≤ m * t := by
        gcongr; exact_mod_cast Nat.div_le_self m 2
      linarith
    have h2 : lam * (1 + m * t) ≤ 1 := by
      have hl' : lam ≤ Real.exp (-(m * t)) := by
        simp only [lam, e]
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : (m : ℝ) ≤ ((l * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left m hl
        nlinarith
      have := Real.add_one_le_exp (m * t)
      have hx : Real.exp (-(m * t)) * Real.exp (m * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (m * t)]
    have hhalf : 1 - e ^ (m / 2) ≤ m * t / 2 := by
      have := one_sub_exp_le ((m / 2 : ℕ) * t)
      rw [show e ^ (m / 2) = Real.exp (-((m / 2 : ℕ) * t)) by
        rw [← Real.exp_nat_mul]; ring_nf]
      have : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
      nlinarith
    nlinarith
  rw [← mul_prod_erase _ _ hi0, hFi0]
  calc (1 - lam * e ^ (m / 2)) * ∏ ρ ∈ (range m).erase i0, F ρ
      ≤ (1 - lam * e ^ (m / 2)) * ∏ ρ ∈ (range m).erase i0, (G ρ * (1 + m * t / δ)) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun ρ _ ↦ norm_nonneg _) hF) ?_
        have : lam * e ^ (m / 2) ≤ 1 := by
          have := pow_le_one₀ he0.le he1.le (n := m / 2); nlinarith
        linarith
    _ = (1 - lam * e ^ (m / 2)) * (∏ ρ ∈ (range m).erase i0, G ρ) * (1 + m * t / δ) ^ (m - 1) := by
        rw [prod_mul_distrib, prod_const, hcard, mul_assoc]
    _ ≤ (3 / 2 * (1 - lam)) * (∏ ρ ∈ (range m).erase i0, G ρ) * (16 / 15) := by
        gcongr
    _ = 8 / 5 * ((1 - lam) * ∏ ρ ∈ (range m).erase i0, G ρ) := by ring
    _ = 8 / 5 * (1 - e ^ (l * m * m)) := by rw [hprodG, ← pow_mul]

end Block

section Assembly

variable {m h : ℕ}

lemma norm_one_add_pow_le (ζ : ℂ) (hζ : ‖ζ‖ = 1) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (k : ℕ) :
    ‖1 + (ζ * (e : ℂ)) ^ k‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_pow, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg he0]
  linarith [pow_le_one₀ he0 he1 (n := k)]

/-- The prefix products contain the factor `|1 + q^{m/2}| = 1 − e^{−mt/2} ≤ mt/2`. -/
lemma prefix_le (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : m / 2 ≤ n) :
    ∏ k ∈ range n, ‖1 + (zeta h m * (Real.exp (-t) : ℂ)) ^ (k + 1)‖ ≤ m * t / 2 * 2 ^ n := by
  have hζ := zeta_prim hm0 hh
  have hn1 : ‖zeta h m‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm0.ne'
  set e := Real.exp (-t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    have := Real.exp_le_exp.2 (show -t ≤ 0 by linarith); rwa [Real.exp_zero] at this
  have hm2 : 1 ≤ m / 2 := by obtain ⟨k, rfl⟩ := hm; omega
  have hi0 : m / 2 - 1 ∈ range n := mem_range.2 (by omega)
  have hspec : ‖1 + (zeta h m * (e : ℂ)) ^ (m / 2 - 1 + 1)‖ ≤ m * t / 2 := by
    have hp : e ^ (m / 2) ≤ 1 := pow_le_one₀ he0.le he1
    rw [show m / 2 - 1 + 1 = m / 2 by omega, mul_pow, zeta_half hm0 hm hh,
      show (1 : ℂ) + -1 * (e : ℂ) ^ (m / 2) = ((1 - e ^ (m / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have := one_sub_exp_le ((m / 2 : ℕ) * t)
    rw [show e ^ (m / 2) = Real.exp (-((m / 2 : ℕ) * t)) by rw [← Real.exp_nat_mul]; ring_nf]
    have : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
    nlinarith
  rw [← mul_prod_erase _ _ hi0]
  calc _ ≤ m * t / 2 * ∏ k ∈ (range n).erase (m / 2 - 1), (2 : ℝ) :=
        mul_le_mul hspec (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
          norm_one_add_pow_le _ hn1 he0.le he1 _) (prod_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)
    _ ≤ m * t / 2 * 2 ^ n := by
        rw [prod_const, card_erase_of_mem hi0, card_range]
        gcongr
        · norm_num
        · omega

/-- `Π_{k<jm} = Π_{k<m}·Π_{1≤l<j} B_l`. -/
lemma prefix_blocks (c : ℕ → ℝ) (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∏ k ∈ range (j * m), c (k + 1) =
      (∏ k ∈ range m, c (k + 1)) * ∏ l ∈ Ico 1 j, ∏ ρ ∈ range m, c (l * m + ρ + 1) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show (j + 1) * m = j * m + m by ring, prod_range_add, ih, prod_Ico_succ_top hj, mul_assoc]

/-- The terms `n ≥ m/2`: `|zⁿq^{n(n+1)/2}(−q; q)_n| ≤ t·K·sⁿ`. -/
lemma tail_term_le (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) {δ t : ℝ} (hδ : 0 < δ)
    (hδm : ∀ ω : ℂ, ω ^ m = 1 → ω ≠ -1 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → δ ≤ ‖1 + ω * x‖)
    (ht : 0 < t) (ht16 : (1 + m * t / δ) ^ (m - 1) ≤ 16 / 15) {s : ℝ}
    (hsn : ∀ n : ℕ, (9 / 10 : ℝ) ^ (n / m) ≤ 10 / 9 * s ^ n) {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ}
    (hn : m / 2 ≤ n) :
    ‖z ^ n * (zeta h m * (Real.exp (-t) : ℂ)) ^ (n * (n + 1) / 2) *
        pochN (zeta h m * (Real.exp (-t) : ℂ)) n‖ ≤
      t * (m / 2 * 4 ^ m * (5 / 2) * (10 / 9)) * s ^ n := by
  have hζ := zeta_prim hm0 hh
  have hn1 : ‖zeta h m‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm0.ne'
  set e := Real.exp (-t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    have := Real.exp_le_exp.2 (show -t ≤ 0 by linarith); rwa [Real.exp_zero] at this
  set q := zeta h m * (e : ℂ)
  set c : ℕ → ℝ := fun k ↦ ‖1 + q ^ k‖
  set B : ℕ → ℝ := fun l ↦ ∏ ρ ∈ range m, c (l * m + ρ + 1)
  set j := n / m
  set T := (m : ℝ) ^ 2 * t
  have hT : 0 < T := by positivity
  have hB0 : ∀ l, 0 ≤ B l := fun l ↦ prod_nonneg fun _ _ ↦ norm_nonneg _
  have hBl : ∀ l, 1 ≤ l → B l ≤ 8 / 5 * (1 - e ^ (l * m * m)) := fun l hl ↦
    block_le hm0 hm hh hδ hδm ht ht16 hl
  have hel : ∀ l : ℕ, 1 - e ^ (l * m * m) ≤ l * T := fun l ↦ by
    have := one_sub_exp_le ((l * m * m : ℕ) * t)
    rw [show e ^ (l * m * m) = Real.exp (-((l * m * m : ℕ) * t)) by
      rw [← Real.exp_nat_mul]; ring_nf]
    push_cast at this ⊢; simp only [T]; nlinarith
  have hel1 : ∀ l : ℕ, 1 - e ^ (l * m * m) ≤ 1 := fun l ↦ by
    linarith [pow_pos he0 (l * m * m)]
  have hblk := blocks_le hT B hB0 (fun l hl ↦ (hBl l hl).trans (by nlinarith [hel1 l]))
    (fun l hl ↦ (hBl l hl).trans (by nlinarith [hel l])) j
  -- the prefix product
  have hQ : ∏ k ∈ range n, c (k + 1) ≤ m * t / 2 * 4 ^ m * ∏ l ∈ Ico 1 j, B l := by
    have hdm := Nat.div_add_mod n m
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have hnm : n < m := by
        by_contra hc; have : 1 ≤ n / m := Nat.div_pos (by omega) hm0; omega
      rw [hj0, Ico_eq_empty_of_le (by norm_num), prod_empty, mul_one]
      calc _ ≤ m * t / 2 * 2 ^ n := prefix_le hm0 hm hh ht hn
        _ ≤ m * t / 2 * 4 ^ m := by
            gcongr
            calc (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hnm.le
              _ ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    · have hsplit : ∏ k ∈ range n, c (k + 1) =
          (∏ k ∈ range (j * m), c (k + 1)) * ∏ x ∈ range (n % m), c (j * m + x + 1) := by
        conv_lhs => rw [← hdm, mul_comm m j]
        rw [prod_range_add]
      rw [hsplit, prefix_blocks c m hj0]
      have h1 := prefix_le hm0 hm hh ht (n := m) (by omega)
      have h2 : ∏ x ∈ range (n % m), c (j * m + x + 1) ≤ 2 ^ m := by
        calc _ ≤ ∏ _x ∈ range (n % m), (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun _ _ ↦ norm_one_add_pow_le _ hn1 he0.le he1 _
          _ ≤ 2 ^ m := by
              rw [prod_const, card_range]
              exact pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ hm0).le
      have hP0 : 0 ≤ ∏ l ∈ Ico 1 j, B l := prod_nonneg fun l _ ↦ hB0 l
      calc (∏ k ∈ range m, c (k + 1)) * (∏ l ∈ Ico 1 j, B l) *
            ∏ x ∈ range (n % m), c (j * m + x + 1)
          ≤ (m * t / 2 * 2 ^ m) * (∏ l ∈ Ico 1 j, B l) * 2 ^ m := by
            gcongr
          _ = m * t / 2 * 4 ^ m * ∏ l ∈ Ico 1 j, B l := by
            rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring
  -- the Gaussian factor
  have hTn : e ^ (n * (n + 1) / 2) ≤ Real.exp (-T * j ^ 2 / 2) := by
    rw [show e ^ (n * (n + 1) / 2) = Real.exp (-(((n * (n + 1) / 2 : ℕ) : ℝ) * t)) by
      rw [← Real.exp_nat_mul]; ring_nf]
    refine Real.exp_le_exp.2 ?_
    have hcast : ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) / 2 := by
      rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring
    have hjm : (j : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have hj0 : (0 : ℝ) ≤ j * m := by positivity
    rw [hcast]; simp only [T]
    nlinarith [mul_le_mul hjm hjm hj0 (by positivity : (0 : ℝ) ≤ n)]
  have hnorm : ‖z ^ n * q ^ (n * (n + 1) / 2) * pochN q n‖ =
      e ^ (n * (n + 1) / 2) * ∏ k ∈ range n, c (k + 1) := by
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul, norm_pow, norm_mul, hn1, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0, pochN, norm_prod]
  rw [hnorm]
  have hQ0 : 0 ≤ ∏ k ∈ range n, c (k + 1) := prod_nonneg fun _ _ ↦ norm_nonneg _
  calc e ^ (n * (n + 1) / 2) * ∏ k ∈ range n, c (k + 1)
      ≤ Real.exp (-T * j ^ 2 / 2) * (m * t / 2 * 4 ^ m * ∏ l ∈ Ico 1 j, B l) :=
        mul_le_mul hTn hQ hQ0 (Real.exp_pos _).le
    _ = m * t / 2 * 4 ^ m * ((∏ l ∈ Ico 1 j, B l) * Real.exp (-T * j ^ 2 / 2)) := by ring
    _ ≤ m * t / 2 * 4 ^ m * (5 / 2 * (10 / 9 * s ^ n)) :=
        mul_le_mul_of_nonneg_left (hblk.trans (mul_le_mul_of_nonneg_left (hsn n) (by norm_num)))
          (by positivity)
    _ = t * (m / 2 * 4 ^ m * (5 / 2) * (10 / 9)) * s ^ n := by ring

/-- The terms `n < m/2` move by at most `(n(n+1)/2 + n²)·2ⁿ·t`. -/
lemma head_term_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n * (ζ * (Real.exp (-t) : ℂ)) ^ (n * (n + 1) / 2) * pochN (ζ * (Real.exp (-t) : ℂ)) n -
        z ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n‖ ≤
      ((n * (n + 1) / 2 : ℕ) + n ^ 2) * 2 ^ n * t := by
  set e := Real.exp (-t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    have := Real.exp_le_exp.2 (show -t ≤ 0 by linarith); rwa [Real.exp_zero] at this
  set N := n * (n + 1) / 2
  have hdiff : ∀ k : ℕ, ‖(ζ * (e : ℂ)) ^ k - ζ ^ k‖ ≤ k * t := fun k ↦ by
    rw [mul_pow,
      show ζ ^ k * (e : ℂ) ^ k - ζ ^ k = ζ ^ k * ((e ^ k - 1 : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_pow, hζ, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [pow_le_one₀ he0.le he1 (n := k)])]
    have := one_sub_exp_le (k * t)
    rw [show e ^ k = Real.exp (-(k * t)) by rw [← Real.exp_nat_mul]; ring_nf]
    linarith
  have hA : ‖pochN (ζ * (e : ℂ)) n‖ ≤ 2 ^ n := by
    rw [pochN, norm_prod]
    calc _ ≤ ∏ _k ∈ range n, (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ norm_one_add_pow_le _ hζ he0.le he1 _
      _ = 2 ^ n := by rw [prod_const, card_range]
  have hAB : ‖pochN (ζ * (e : ℂ)) n - pochN ζ n‖ ≤ n * 2 ^ n * (n * t) :=
    norm_prod_sub_le _ _ (by positivity) n fun k hk ↦ ⟨norm_one_add_pow_le _ hζ he0.le he1 _,
      by simpa using norm_one_add_pow_le ζ hζ zero_le_one le_rfl (k + 1),
      by
        rw [add_sub_add_left_eq_sub]
        refine (hdiff (k + 1)).trans ?_
        gcongr; exact_mod_cast hk⟩
  rw [show z ^ n * (ζ * (e : ℂ)) ^ N * pochN (ζ * (e : ℂ)) n - z ^ n * ζ ^ N * pochN ζ n =
      z ^ n * (((ζ * (e : ℂ)) ^ N - ζ ^ N) * pochN (ζ * (e : ℂ)) n +
        ζ ^ N * (pochN (ζ * (e : ℂ)) n - pochN ζ n)) by ring,
    norm_mul, norm_pow, hz, one_pow, one_mul]
  calc _ ≤ ‖(ζ * (e : ℂ)) ^ N - ζ ^ N‖ * ‖pochN (ζ * (e : ℂ)) n‖ +
        ‖ζ ^ N‖ * ‖pochN (ζ * (e : ℂ)) n - pochN ζ n‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (N * t) * 2 ^ n + 1 * (n * 2 ^ n * (n * t)) := by
        rw [norm_pow, hζ, one_pow]
        gcongr
        exact hdiff N
    _ = _ := by ring

end Assembly

/-- **Theorem 242**: let `m` be even, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, `|z| = 1`. There are
`t₀ > 0` and `C` depending on `m` only such that for `0 < t ≤ t₀`
`|F(z; ζe^{−t}) − Σ_{n=0}^{m/2−1} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n| ≤ C·t`.

[formalises: v231 Theorem 242]

Scope: `F(z; q) = Σ_n zⁿq^{n(n+1)/2}(−q; q)_n` as a `tsum` (`Fz`), `(−q; q)_n` the finite product
(`pochN`); `h` a natural number coprime to `m` (the residues of `h` modulo `m` give the same `ζ`),
`m > 0`. The statement is uniform: `t₀`, `C` are chosen before `h`, `z`, `t`. -/
theorem theorem242 (m : ℕ) (hm0 : 0 < m) (hm : Even m) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ h : ℕ, h.Coprime m → ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (zeta h m * cexp (-t)) -
        ∑ n ∈ range (m / 2), z ^ n * zeta h m ^ (n * (n + 1) / 2) * pochN (zeta h m) n‖ ≤
        C * t := by
  obtain ⟨δ, hδ, hδm⟩ := exists_delta hm0
  obtain ⟨s, hs0, hs1, hsn⟩ := floor_geom hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set K₁ : ℝ := m / 2 * 4 ^ m * (5 / 2) * (10 / 9)
  refine ⟨δ / (16 * m ^ 2), by positivity,
    ∑ n ∈ range (m / 2), (((n * (n + 1) / 2 : ℕ) : ℝ) + n ^ 2) * 2 ^ n + K₁ / (1 - s),
    fun h hh z hz t ht htt ↦ ?_⟩
  have hζ := zeta_prim hm0 hh
  have hn1 : ‖zeta h m‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm0.ne'
  -- `(1 + mt/δ)^{m−1} ≤ 16/15`
  have ht16 : (1 + m * t / δ) ^ (m - 1) ≤ 16 / 15 := by
    have hx : m * t / δ ≤ 1 / (16 * m) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := mul_le_mul_of_nonneg_left htt (by positivity : (0 : ℝ) ≤ 16 * m ^ 2)
      field_simp at this
      nlinarith
    have h1 : (1 + m * t / δ) ^ (m - 1) ≤ (1 + m * t / δ) ^ m :=
      pow_le_pow_right₀ (by have : 0 ≤ m * t / δ := by positivity
                            linarith) (Nat.sub_le m 1)
    have h2 : (1 + m * t / δ) ^ m ≤ Real.exp (m * (m * t / δ)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m * t / δ)]) m
    have h3 : Real.exp (m * (m * t / δ)) ≤ Real.exp (1 / 16) := by
      refine Real.exp_le_exp.2 ?_
      calc (m : ℝ) * (m * t / δ) ≤ m * (1 / (16 * m)) := by gcongr
        _ = 1 / 16 := by field_simp
    have h4 : Real.exp (1 / 16) ≤ 16 / 15 := by
      have := Real.add_one_le_exp (-(1 / 16))
      have hx : Real.exp (1 / 16) * Real.exp (-(1 / 16)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 16)]
    linarith
  have hq : zeta h m * cexp (-t) = zeta h m * (Real.exp (-t) : ℂ) := by
    rw [ofReal_exp]; push_cast; ring_nf
  rw [hq]
  set q := zeta h m * (Real.exp (-t) : ℂ)
  set f : ℕ → ℂ := fun n ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n
  have htail : ∀ n : ℕ, ‖f (n + m / 2)‖ ≤ t * K₁ * s ^ n := fun n ↦
    (tail_term_le hm0 hm hh hδ hδm ht ht16 hsn hz (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1.le (Nat.le_add_right n (m / 2)))
        (by positivity))
  have hg : HasSum (fun n : ℕ ↦ t * K₁ * s ^ n) (t * K₁ / (1 - s)) := by
    have := (hasSum_geometric_of_lt_one hs0 hs1).mul_left (t * K₁)
    simpa [div_eq_mul_inv] using this
  have hsf : Summable f :=
    (summable_nat_add_iff (m / 2)).1 (Summable.of_norm_bounded hg.summable htail)
  rw [Fz, ← hsf.sum_add_tsum_nat_add (m / 2), add_sub_right_comm, ← sum_sub_distrib]
  calc _ ≤ ‖∑ n ∈ range (m / 2), (f n - z ^ n * zeta h m ^ (n * (n + 1) / 2) * pochN (zeta h m) n)‖
        + ‖∑' n : ℕ, f (n + m / 2)‖ := norm_add_le _ _
    _ ≤ ∑ n ∈ range (m / 2), (((n * (n + 1) / 2 : ℕ) : ℝ) + n ^ 2) * 2 ^ n * t +
        t * K₁ / (1 - s) := by
        gcongr
        · exact (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ head_term_le hn1 ht hz n)
        · exact tsum_of_norm_bounded hg htail
    _ = _ := by rw [← sum_mul]; field_simp

end MockTheta.V231
