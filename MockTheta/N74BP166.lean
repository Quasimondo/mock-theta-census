module

public import MockTheta.N57CSum
public import MockTheta.N55CT163
public import MockTheta.K159P155
import Mathlib.Tactic

/-!
# v172 Lemma P166 (a), (b): `(−q)_m` and `b_m` at a root of unity of odd order

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`. With `F_w(s) = log|1 + we^{−s}|`
(`N57.n57c_F`) and `Π_{c<N}(1 + ζ^c y) = 1 + y^N` (odd `N`), the `N` factors of a block
`j = Nk + 1, …, Nk + N` of `log|(−q)_m| = Σ_{j≤m} F_{ζ^j}(jt)` add up to `log(1 + e^{−N·Nkt})`
up to `(N/m₀)(e^{−Nkt} − e^{−N(k+1)t})` (Lipschitz bound of `F_w` in `e^{−s}`), which telescopes.
The block values are a Riemann sum of the decreasing `g(u) = log(1 + e^{−u})` with step `N²t`
(`N55.n55c_sum_g`). So `|log|(−q)_m| − B(Nmt)/(N²t)| ≤ C_N` with `B(u) = G(u) − G(0)`,
`G = N55.n55c_G` the primitive `Re Li₂(−e^{−u})` of `g`, and `B(Nx)/N = ∫₀^x log(1 + e^{−Ns})ds`.
-/

@[expose] public section

open Finset Complex Real

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189

/-- `B(u) = Li₂(−e^{−u}) + π²/12` (as `G(u) − G(0)`), the primitive of `log(1 + e^{−u})` with
`B(0) = 0`. -/
def n74_b_B (u : ℝ) : ℝ := n55c_G u - n55c_G 0

lemma n74_b_B_zero : n74_b_B 0 = 0 := by simp [n74_b_B]

lemma n74_b_B_eq {u : ℝ} (hu : 0 ≤ u) : n74_b_B u = Li2R (-Real.exp (-u)) + π ^ 2 / 12 := by
  rw [n74_b_B, n55c_G_eq hu, n55c_G_eq le_rfl, neg_zero, Real.exp_zero, n55c_Li2R_neg_one]
  ring

lemma n74_b_hasDerivAt_B (u : ℝ) : HasDerivAt n74_b_B (Real.log (1 + Real.exp (-u))) u := by
  have := (n55c_hasDerivAt_G u).sub_const (n55c_G 0)
  rwa [n55c_g_one] at this

lemma n74_b_B_mono {x y : ℝ} (h : x ≤ y) : n74_b_B x ≤ n74_b_B y := by
  have := (n55c_step x (sub_nonneg.2 h)).1
  rw [add_sub_cancel] at this
  have h2 := mul_nonneg (sub_nonneg.2 h) (n55c_g_nonneg y)
  unfold n74_b_B; linarith

lemma n74_b_B_lip {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    n74_b_B y - n74_b_B x ≤ (y - x) * Real.log 2 := by
  have := (n55c_step x (sub_nonneg.2 h)).2
  rw [add_sub_cancel] at this
  have hg : n55c_g 1 x ≤ Real.log 2 := by
    rw [n55c_g_one]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hx)])
  have h2 := mul_le_mul_of_nonneg_left hg (sub_nonneg.2 h)
  unfold n74_b_B; linarith

lemma n74_b_B_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ n74_b_B u := by
  have := n74_b_B_mono hu; rwa [n74_b_B_zero] at this

/-- `∫₀^x log(1 + e^{−Ns}) ds = B(Nx)/N`. -/
lemma n74_b_integral {N : ℝ} (hN : 0 < N) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.log (1 + Real.exp (-(N * s))) = n74_b_B (N * x) / N := by
  have hd : ∀ s ∈ Set.uIcc 0 x, HasDerivAt (fun s ↦ n74_b_B (N * s) / N)
      (Real.log (1 + Real.exp (-(N * s)))) s := fun s _ ↦ by
    have := ((n74_b_hasDerivAt_B (N * s)).comp s ((hasDerivAt_id s).const_mul N)).div_const N
    convert this using 1
    · rfl
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (Continuous.log (by fun_prop) fun x ↦ by positivity) _ _)]
  simp [n74_b_B_zero]

/-! ### The product over the `N`-th roots of unity -/

lemma n74_b_prod_odd {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (y : ℂ) :
    ∏ c ∈ range N, (1 + ζ ^ c * y) = 1 + y ^ N := by
  have hN : 0 < N := hodd.pos
  have : NeZero N := ⟨hN.ne'⟩
  have e := hζ.pow_add_pow_eq_prod_add_mul hodd (x := (1 : ℂ)) (y := y)
  rw [one_pow] at e
  rw [e]
  have : Polynomial.nthRootsFinset N (1 : ℂ) = (range N).image (ζ ^ ·) := by
    ext ξ
    rw [Polynomial.mem_nthRootsFinset hN, mem_image]
    constructor
    · intro hξ
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
      exact ⟨i, mem_range.2 hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [this, prod_image (fun i hi j hj hij ↦ hζ.injOn_pow hi hj hij)]

lemma n74_b_norm_zeta_pow {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (j : ℕ) :
    ‖ζ ^ j‖ = 1 := by
  rw [norm_pow, hζ.norm'_eq_one hN.ne', one_pow]

lemma n74_b_zeta_ne {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (j : ℕ) :
    ζ ^ j ≠ -1 := fun h ↦ K159.kf_one_add_ne hodd hζ j (by rw [h]; ring)

/-- `Σ_{c<N} F_{ζ^c}(s) = log(1 + e^{−Ns})`. -/
lemma n74_b_sum_F {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (s : ℝ) :
    ∑ c ∈ range N, n57c_F (ζ ^ c) s = Real.log (1 + Real.exp (-(N * s))) := by
  unfold n57c_F
  rw [← Real.log_prod]
  · congr 1
    rw [← norm_prod, n74_b_prod_odd hodd hζ, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring_nf
  · intro c _
    have := n57c_one_sub_le_norm (n74_b_norm_zeta_pow hodd.pos hζ c) (Real.exp_pos (-s)).le
    exact norm_ne_zero_iff.2 fun h0 ↦ by
      rw [h0, norm_zero] at this
      exact absurd (n74_b_zeta_ne hodd hζ c) (by
        intro hne
        have hn := n57c_m_pos (n74_b_norm_zeta_pow hodd.pos hζ c) hne
        have := n57c_m_le (n74_b_norm_zeta_pow hodd.pos hζ c) (Real.exp_pos (-s)).le
        rw [h0, norm_zero] at this
        linarith)

/-- A uniform lower bound `m₀ ≤ |1 + ζ^j y|` for `y ≥ 0`. -/
lemma n74_b_exists_m {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖ := by
  have hN := hodd.pos
  obtain ⟨m, hm0, hm1, hm⟩ := n57c_exists_pos_le (range N) (fun c ↦ n57c_m (ζ ^ c))
    (fun c _ ↦ n57c_m_pos (n74_b_norm_zeta_pow hN hζ c) (n74_b_zeta_ne hodd hζ c))
  refine ⟨m, hm0, hm1, fun j y hy ↦ ?_⟩
  have hj : ζ ^ j = ζ ^ (j % N) := by
    conv_lhs => rw [← Nat.div_add_mod j N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hj]
  exact (hm _ (mem_range.2 (Nat.mod_lt _ hN))).trans
    (n57c_m_le (n74_b_norm_zeta_pow hN hζ _) hy)

/-! ### The block comparison -/

lemma n74_b_log_negPoch {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (t : ℝ)
    (n : ℕ) :
    Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ =
      ∑ i ∈ range n, n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) := by
  rw [n55d_negPoch_eq, norm_prod, Real.log_prod]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [n57c_q_pow]; rfl
  · intro i _
    rw [n57c_q_pow]
    obtain ⟨m, hm0, -, hm⟩ := n74_b_exists_m hodd hζ
    exact (hm0.trans_le (hm (i + 1) _ (Real.exp_pos _).le)).ne'

/-- The sum over one block `j = Nk + 1, …, Nk + N` against `log(1 + e^{−N·Nkt})`. -/
lemma n74_b_block {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {m : ℝ}
    (hm0 : 0 < m) (hm : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    |∑ c ∈ range N, n57c_F (ζ ^ (N * k + c + 1)) (((N * k + c + 1 : ℕ) : ℝ) * t) -
        Real.log (1 + Real.exp (-(N * ((N * k : ℕ) * t))))| ≤
      N / m * (Real.exp (-((N * k : ℕ) * t)) - Real.exp (-((N * (k + 1) : ℕ) * t))) := by
  have hN := hodd.pos
  -- reindex the sum `Σ_{c<N} F_{ζ^{c+1}}` to `Σ_{c<N} F_{ζ^c}`
  have hper : ∀ s, ∑ c ∈ range N, n57c_F (ζ ^ (c + 1)) s = ∑ c ∈ range N, n57c_F (ζ ^ c) s := by
    intro s
    have h1 := sum_range_succ (fun c ↦ n57c_F (ζ ^ c) s) N
    have h2 := sum_range_succ' (fun c ↦ n57c_F (ζ ^ c) s) N
    rw [hζ.pow_eq_one] at h1
    rw [pow_zero] at h2
    linarith
  rw [← n74_b_sum_F hodd hζ, ← hper, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show N / m * (Real.exp (-((N * k : ℕ) * t)) - Real.exp (-((N * (k + 1) : ℕ) * t))) =
    ∑ _c ∈ range N, (Real.exp (-((N * k : ℕ) * t)) - Real.exp (-((N * (k + 1) : ℕ) * t))) / m by
    rw [sum_const, card_range, nsmul_eq_mul]; ring]
  refine sum_le_sum fun c hc ↦ ?_
  have hcN := mem_range.1 hc
  have hz : ζ ^ (N * k + c + 1) = ζ ^ (c + 1) := by
    rw [show N * k + c + 1 = N * k + (c + 1) by ring, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  rw [hz, abs_sub_comm]
  have hle : ((N * k : ℕ) : ℝ) * t ≤ ((N * k + c + 1 : ℕ) : ℝ) * t := by
    gcongr; exact_mod_cast (by omega : N * k ≤ N * k + c + 1)
  refine (n57c_F_lip (n74_b_norm_zeta_pow hN hζ _) hm0 (hm (c + 1)) hle).trans ?_
  gcongr
  exact_mod_cast (by nlinarith : N * k + c + 1 ≤ N * (k + 1))

/-- `|F_{ζ^j}(s)| ≤ log 2 − log m₀` for `s ≥ 0`. -/
lemma n74_b_F_abs {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖)
    (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : |n57c_F (ζ ^ j) s| ≤ Real.log 2 - Real.log m :=
  n57c_F_abs_le (n74_b_norm_zeta_pow hN hζ j) hm0 hm1 (hm j) hs

/-- The sum of the first `K` blocks against the Riemann sum `Σ_{k<K} g(kN²t)`. -/
lemma n74_b_blocks {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {m : ℝ}
    (hm0 : 0 < m) (hm : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖) {t : ℝ}
    (ht : 0 < t) (K : ℕ) :
    |∑ i ∈ range (N * K), n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
        ∑ k ∈ range K, Real.log (1 + Real.exp (-(N * ((N * k : ℕ) * t))))| ≤ N / m := by
  have hN := hodd.pos
  have key : ∀ K : ℕ, |∑ i ∈ range (N * K), n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
      ∑ k ∈ range K, Real.log (1 + Real.exp (-(N * ((N * k : ℕ) * t))))| ≤
      N / m * (1 - Real.exp (-((N * K : ℕ) * t))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show N * (K + 1) = N * K + N by ring, sum_range_add, sum_range_succ]
      have hb := n74_b_block hodd hζ hm0 hm ht K
      set A := ∑ i ∈ range (N * K), n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t)
      set B := ∑ x ∈ range N, n57c_F (ζ ^ (N * K + x + 1)) (((N * K + x + 1 : ℕ) : ℝ) * t)
      set C := ∑ k ∈ range K, Real.log (1 + Real.exp (-(N * ((N * k : ℕ) * t))))
      set D := Real.log (1 + Real.exp (-(N * ((N * K : ℕ) * t))))
      calc |A + B - (C + D)| = |(A - C) + (B - D)| := by ring_nf
        _ ≤ |A - C| + |B - D| := abs_add_le _ _
        _ ≤ N / m * (1 - Real.exp (-((N * K : ℕ) * t))) +
            N / m * (Real.exp (-((N * K : ℕ) * t)) - Real.exp (-((N * (K + 1) : ℕ) * t))) :=
          add_le_add ih hb
        _ = N / m * (1 - Real.exp (-((N * (K + 1) : ℕ) * t))) := by ring
  have := key K
  have h1 : 0 ≤ Real.exp (-((N * K : ℕ) * t)) := (Real.exp_pos _).le
  have h2 : 0 ≤ N / m := by positivity
  calc _ ≤ _ := this
    _ ≤ N / m := by nlinarith

/-- The Riemann sum `Σ_{k<K} g(kH)` against `B(KH)/H`. -/
lemma n74_b_riemann {H : ℝ} (hH : 0 < H) (K : ℕ) :
    |∑ k ∈ range K, Real.log (1 + Real.exp (-(k * H))) - n74_b_B (K * H) / H| ≤
      Real.log 2 := by
  obtain ⟨h1, h2⟩ := n55c_sum_g hH.le K
  have hs : ∑ k ∈ range K, Real.log (1 + Real.exp (-(k * H))) =
      ∑ j ∈ range K, n55c_g 1 ((j + 1) * H) + (n55c_g 1 0 - n55c_g 1 (K * H)) := by
    have e1 := sum_range_succ (fun k : ℕ ↦ n55c_g 1 (k * H)) K
    have e2 := sum_range_succ' (fun k : ℕ ↦ n55c_g 1 (k * H)) K
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at e1 e2
    have : ∑ k ∈ range K, Real.log (1 + Real.exp (-(k * H))) =
        ∑ k ∈ range K, n55c_g 1 (k * H) := sum_congr rfl fun k _ ↦ (n55c_g_one _).symm
    rw [this]; linarith
  have hg0 : n55c_g 1 0 = Real.log 2 := by rw [n55c_g_one]; norm_num
  have hgK := n55c_g_nonneg (K * H)
  have hgK2 : n55c_g 1 (K * H) ≤ n55c_g 1 0 := n55c_g_anti (by positivity)
  rw [hs, abs_le]
  have hB : n74_b_B (K * H) = n55c_G (K * H) - n55c_G 0 := rfl
  set S' := ∑ j ∈ range K, n55c_g 1 ((j + 1) * H)
  have k1 : S' ≤ n74_b_B (K * H) / H := by
    rw [le_div_iff₀ hH, hB]; linarith [mul_comm H S']
  have k2 : n74_b_B (K * H) / H ≤ S' + Real.log 2 := by
    rw [div_le_iff₀ hH, hB]; nlinarith
  constructor <;> linarith

/-- **Lemma P166 (a)**, in the form `|log|(−q)_n| − B(Nnt)/(N²t)| ≤ C_N`. -/
lemma n74_b_P166a_B {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        n74_b_B (N * (n * t)) / (N ^ 2 * t)| ≤ C := by
  have hN := hodd.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, hm0, hm1, hm⟩ := n74_b_exists_m hodd hζ
  have hB0 : 0 ≤ Real.log 2 - Real.log m := by
    have := Real.log_nonpos hm0.le hm1
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  refine ⟨N / m + N * (Real.log 2 - Real.log m) + 2 * Real.log 2, by positivity,
    fun t ht n ↦ ?_⟩
  set H := (N : ℝ) ^ 2 * t with hH
  have hH0 : 0 < H := by positivity
  set K := n / N
  set r := n % N
  have hn : n = N * K + r := (Nat.div_add_mod n N).symm
  have hr : r < N := Nat.mod_lt n hN
  rw [n74_b_log_negPoch hodd hζ, hn, sum_range_add]
  have hbl := n74_b_blocks hodd hζ hm0 hm ht K
  have hrem : |∑ x ∈ range r, n57c_F (ζ ^ (N * K + x + 1)) (((N * K + x + 1 : ℕ) : ℝ) * t)| ≤
      N * (Real.log 2 - Real.log m) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun x _ ↦ n74_b_F_abs hN hζ hm0 hm1 hm _ (by positivity)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    gcongr
  have hS : ∑ k ∈ range K, Real.log (1 + Real.exp (-(N * ((N * k : ℕ) * t)))) =
      ∑ k ∈ range K, Real.log (1 + Real.exp (-(k * H))) :=
    sum_congr rfl fun k _ ↦ by rw [hH]; push_cast; ring_nf
  rw [hS] at hbl
  have hri := n74_b_riemann hH0 K
  have hKn : (K : ℝ) * H ≤ N * (((N * K + r : ℕ) : ℝ) * t) := by
    rw [hH]; push_cast; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hmono := n74_b_B_mono hKn
  have hlip := n74_b_B_lip (by positivity) hKn
  have hgap : N * (((N * K + r : ℕ) : ℝ) * t) - K * H ≤ H := by
    rw [hH]; push_cast
    have : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    nlinarith
  have hl2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hdiff : |n74_b_B (K * H) / H - n74_b_B (N * (((N * K + r : ℕ) : ℝ) * t)) / H| ≤
      Real.log 2 := by
    rw [← sub_div, abs_div, abs_of_pos hH0, div_le_iff₀ hH0, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    nlinarith
  set A := ∑ i ∈ range (N * K), n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t)
  set R := ∑ x ∈ range r, n57c_F (ζ ^ (N * K + x + 1)) (((N * K + x + 1 : ℕ) : ℝ) * t)
  set S := ∑ k ∈ range K, Real.log (1 + Real.exp (-(k * H)))
  calc |A + R - n74_b_B (N * (((N * K + r : ℕ) : ℝ) * t)) / H|
      = |(A - S) + R + (S - n74_b_B (K * H) / H) +
          (n74_b_B (K * H) / H - n74_b_B (N * (((N * K + r : ℕ) : ℝ) * t)) / H)| := by ring_nf
    _ ≤ |A - S| + |R| + |S - n74_b_B (K * H) / H| +
          |n74_b_B (K * H) / H - n74_b_B (N * (((N * K + r : ℕ) : ℝ) * t)) / H| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ N / m + N * (Real.log 2 - Real.log m) + Real.log 2 + Real.log 2 := by gcongr
    _ = _ := by ring

/-- **Lemma P166 (a)** of v172: at `q = ζe^{−t}`, `ζ` a primitive root of unity of odd order
`N`, `|log|(−q)_m| − (1/(Nt))∫₀^{mt} log(1 + e^{−Ns}) ds| ≤ C_N` for all `m` and all `t > 0`. -/
theorem n74_b_P166a {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m‖ -
        1 / (N * t) * ∫ s in (0 : ℝ)..m * t, Real.log (1 + Real.exp (-(N * s)))| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := n74_b_P166a_B hodd hζ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hodd.pos
  refine ⟨C, hC0, fun t ht m ↦ ?_⟩
  rw [n74_b_integral hNr]
  convert hC t ht m using 3
  field_simp

end MockTheta.N74
