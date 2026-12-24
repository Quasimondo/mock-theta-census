module

public import MockTheta.N55DEven
import Mathlib.Tactic

/-!
# v180 Lemma P174 (b and c), v191 Lemma P195, v168 Lemma P162 (b and first claim of a)

At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`:

* `|(−q; q)_g| ≤ 2^g g^{ν(g)} t^{ν(g)}`, `ν(g) = ⌊(g + M)/N⌋`, and `(−ζ; ζ)_g = 0` exactly for
  `g ≥ M` (P174 (b), P162 (b));
* `|(z; q)_i| ≤ 2^N e^{2^N N²}` for `z^N ∈ [0, 1]` (P162 (a)), and
  `|(−q; q)_j| ≤ C₀|(−q; q)_J|` for `j ≥ J`;
* `Σ_{g≥G} w_g |(−q; q)_g| ≤ C t^{G/N − 1/2}` for the weights `e^{−tg}` (P195) and
  `e^{−atg²/2 + C₁tg}` (P174 (c)).

The tail sums are bounded by the block estimates of `N55DEven` (blocks of the tail
`(−q^{s+1}; q)_n` with `s = Nν − M`), not by the integral bound P174 (a) used in the texts.
-/

@[expose] public section

open Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N55

lemma n55d_negPoch_add (q : ℂ) (s k : ℕ) :
    qPochhammer (-q) q (s + k) = qPochhammer (-q) q s * qPochhammer (-q ^ (s + 1)) q k := by
  unfold qPochhammer
  rw [prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_add, pow_succ]; ring

lemma n55d_tail_pow {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (ρ : ℝ) (s : ℕ) :
    (-((ρ : ℂ) * ζ) ^ (s + 1)) ^ (2 * M) = ((ρ ^ ((s + 1) * (2 * M)) : ℝ) : ℂ) := by
  rw [neg_pow, (even_two_mul M).neg_one_pow, one_mul, ← pow_mul, mul_pow, mul_comm (s + 1),
    pow_mul ζ, hζ.pow_eq_one, one_pow, mul_one, mul_comm (2 * M)]
  push_cast; ring

/-- `(1/2)^L ≤ 4(N² + A)δ` for `L = ⌊(1/(2δ) − A)/N²⌋₊`. -/
lemma n55d_half_pow_floor {N : ℝ} (hN : 1 ≤ N) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ((1 : ℝ) / 2) ^ ⌊(1 / (2 * δ) - A) / N ^ 2⌋₊ ≤ 4 * (N ^ 2 + A) * δ := by
  set x := (1 / (2 * δ) - A) / N ^ 2 with hx
  set L := ⌊x⌋₊
  have hN2 : 0 < N ^ 2 := by positivity
  have hpow : (1 / 2 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  by_cases hAδ : A * δ ≤ 1 / 4
  · have hx4 : 1 / (4 * δ * N ^ 2) ≤ x := by
      rw [hx, div_le_div_iff₀ (by positivity) hN2]
      have : 1 / (2 * δ) * (4 * δ) = 2 := by field_simp; norm_num
      have h2 : (1 / (2 * δ) - A) * (4 * δ) ≥ 1 := by nlinarith
      nlinarith
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx4
    have hL1 : x < L + 1 := Nat.lt_floor_add_one x
    have h2L : (L : ℝ) + 1 ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have e : (1 / 2 : ℝ) ^ L = 1 / 2 ^ L := by rw [div_pow, one_pow]
    rw [e]
    calc (1 : ℝ) / 2 ^ L ≤ 1 / x := one_div_le_one_div_of_le hxpos (by linarith)
      _ ≤ 4 * δ * N ^ 2 := by
          rw [div_le_iff₀ hxpos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * δ * N ^ 2)).1 hx4
          linarith [mul_comm x (4 * δ * N ^ 2)]
      _ ≤ _ := by nlinarith
  · push Not at hAδ
    nlinarith

/-- **The weighted tail.** For `q = ρζ`, `0 ≤ ρ < 1`, `s ≤ G` and weights `0 ≤ w_g ≤ W₀` with
`Σ w_g ≤ W₁/(1 − ρ)`: `Σ_{n≥0} w_{G+n}|(−q; q)_{G+n}| ≤ |(−q; q)_s|·C` with `C` depending only on
`N, s, W₀, W₁`. -/
lemma n55d_weighted {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {s G : ℕ} (hsG : s ≤ G) {w : ℕ → ℝ} {W₀ W₁ : ℝ}
    (hw0 : ∀ g, 0 ≤ w g) (hwW : ∀ g, w g ≤ W₀) (hws : Summable w)
    (hwt : ∑' g, w g ≤ W₁ / (1 - ρ)) :
    Summable (fun n : ℕ ↦ w (G + n) * ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) (G + n)‖) ∧
    ∑' n : ℕ, w (G + n) * ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) (G + n)‖ ≤
      ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) s‖ * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) *
        (W₀ * ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n / (2 * M)) +
          4 * (((2 * M : ℕ) : ℝ) ^ 2 + ((2 * M : ℕ) * (s + 1) + n55d_D (2 * M))) * W₁) := by
  set N := 2 * M with hNdef
  have hN0 : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set q : ℂ := (ρ : ℂ) * ζ with hq
  set δ := 1 - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hD := n55d_D_nonneg N
  set A : ℝ := (N : ℝ) * (s + 1) + n55d_D N with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set L := ⌊(1 / (2 * δ) - A) / (N : ℝ) ^ 2⌋₊ with hLdef
  set y : ℝ := ρ ^ ((s + 1) * N) with hy
  have hy0 : 0 ≤ y := pow_nonneg h0 _
  have hy1 : y ≤ 1 := pow_le_one₀ h0 h1.le
  have hz : (-q ^ (s + 1)) ^ N = (y : ℂ) := n55d_tail_pow hζ ρ s
  have hL : ∀ b < L, (1 - y * ρ ^ (b * N * N)) + n55d_D N * (1 - ρ) * ρ ^ (b * N) ≤ 1 / 2 := by
    intro b hb
    have hLpos : 0 < L := by omega
    have hx1 : 1 ≤ (1 / (2 * δ) - A) / (N : ℝ) ^ 2 := Nat.floor_pos.1 hLpos
    have hbL : ((b : ℝ) + 1) ≤ (1 / (2 * δ) - A) / (N : ℝ) ^ 2 := by
      have : ((b + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hb
      push_cast at this
      exact this.trans (Nat.floor_le (by linarith))
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hN2] at hbL
    have h1y : 1 - y * ρ ^ (b * N * N) ≤ ((s + 1) * N + b * N * N : ℕ) * δ := by
      rw [hy, ← pow_add]; exact one_sub_pow_le_mul h0 _
    have hρb : ρ ^ (b * N) ≤ 1 := pow_le_one₀ h0 h1.le
    have hDρ : n55d_D N * (1 - ρ) * ρ ^ (b * N) ≤ n55d_D N * δ := by
      rw [← hδ]; exact mul_le_of_le_one_right (by positivity) hρb
    push_cast at h1y
    have : ((s + 1) * N + b * N * N + n55d_D N) * δ ≤ 1 / 2 := by
      have e : 1 / (2 * δ) * δ = 1 / 2 := by field_simp
      have : ((s + 1) * N + b * N * N + n55d_D N : ℝ) ≤ 1 / (2 * δ) := by
        rw [hA] at hbL; nlinarith
      calc ((s + 1) * N + b * N * N + n55d_D N) * δ ≤ 1 / (2 * δ) * δ :=
            mul_le_mul_of_nonneg_right this hδ0.le
        _ = 1 / 2 := e
    nlinarith
  set B := 2 ^ N * Real.exp (n55d_D N) with hB
  have hB0 : 0 ≤ B := by positivity
  set P := ‖qPochhammer (-q) q s‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have hterm : ∀ n : ℕ, w (G + n) * ‖qPochhammer (-q) q (G + n)‖ ≤
      P * B * (W₀ * (1 / 2) ^ (n / N) + (1 / 2) ^ L * w (G + n)) := by
    intro n
    have hGn : G + n = s + (G - s + n) := by omega
    rw [hGn, n55d_negPoch_add, norm_mul, ← hGn]
    have hT := n55d_poch_R_le hζ hN0 h0 h1.le hy0 hy1 hz L hL (G - s + n)
    have hmin : ((1 : ℝ) / 2) ^ (min ((G - s + n) / N) L) ≤
        (1 / 2) ^ (n / N) + (1 / 2) ^ L := by
      rcases min_cases ((G - s + n) / N) L with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        have : ((1 : ℝ) / 2) ^ ((G - s + n) / N) ≤ (1 / 2) ^ (n / N) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.div_le_div_right (by omega))
        linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) L]
      · rw [h]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n / N)]
    have hw := hw0 (G + n)
    calc w (G + n) * (P * ‖qPochhammer (-q ^ (s + 1)) q (G - s + n)‖)
        ≤ w (G + n) * (P * (B * ((1 / 2) ^ (n / N) + (1 / 2) ^ L))) := by
          gcongr
          exact hT.trans (by rw [hB]; gcongr)
      _ = P * B * (w (G + n) * (1 / 2) ^ (n / N) + (1 / 2) ^ L * w (G + n)) := by ring
      _ ≤ P * B * (W₀ * (1 / 2) ^ (n / N) + (1 / 2) ^ L * w (G + n)) := by
          gcongr
          exact hwW _
  have hsum1 : Summable fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n / N) :=
    summable_pow_natDiv (by norm_num) (by norm_num) hN0
  have hsumw : Summable fun n : ℕ ↦ w (G + n) :=
    hws.comp_injective (add_right_injective G)
  have hmaj : Summable fun n : ℕ ↦ P * B * (W₀ * (1 / 2) ^ (n / N) + (1 / 2) ^ L * w (G + n)) :=
    ((hsum1.mul_left W₀).add (hsumw.mul_left _)).mul_left _
  have hnn : ∀ n : ℕ, 0 ≤ w (G + n) * ‖qPochhammer (-q) q (G + n)‖ := fun n ↦
    mul_nonneg (hw0 _) (norm_nonneg _)
  have hsum : Summable fun n : ℕ ↦ w (G + n) * ‖qPochhammer (-q) q (G + n)‖ :=
    Summable.of_nonneg_of_le hnn hterm hmaj
  refine ⟨hsum, ?_⟩
  have hwG : ∑' n : ℕ, w (G + n) ≤ W₁ / δ :=
    (hsumw.tsum_le_tsum_of_inj (fun n ↦ G + n) (add_right_injective G)
      (fun c _ ↦ hw0 c) (fun _ ↦ le_rfl) hws).trans hwt
  have hW₁ : 0 ≤ W₁ := by
    have : 0 ≤ W₁ / δ := (tsum_nonneg hw0).trans hwt
    rwa [div_nonneg_iff, or_iff_left (by intro h; linarith [h.2]), and_iff_left hδ0.le] at this
  have hhalf := n55d_half_pow_floor hN1 hA0 hδ0
  rw [← hLdef] at hhalf
  calc ∑' n : ℕ, w (G + n) * ‖qPochhammer (-q) q (G + n)‖
      ≤ ∑' n : ℕ, P * B * (W₀ * (1 / 2) ^ (n / N) + (1 / 2) ^ L * w (G + n)) :=
        hsum.tsum_le_tsum hterm hmaj
    _ = P * B * (W₀ * ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n / N) + (1 / 2) ^ L * ∑' n : ℕ, w (G + n)) := by
        rw [tsum_mul_left, (hsum1.mul_left W₀).tsum_add (hsumw.mul_left _), tsum_mul_left,
          tsum_mul_left]
    _ ≤ P * B * (W₀ * ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n / N) + 4 * ((N : ℝ) ^ 2 + A) * W₁) := by
        have hlast : (1 / 2 : ℝ) ^ L * ∑' n : ℕ, w (G + n) ≤ 4 * ((N : ℝ) ^ 2 + A) * W₁ :=
          calc (1 / 2 : ℝ) ^ L * ∑' n : ℕ, w (G + n) ≤ 4 * ((N : ℝ) ^ 2 + A) * δ * (W₁ / δ) :=
                mul_le_mul hhalf hwG (tsum_nonneg fun n ↦ hw0 _) (by positivity)
            _ = 4 * ((N : ℝ) ^ 2 + A) * W₁ := by field_simp
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [hA]

lemma n55d_q_eq (ζ : ℂ) (t : ℝ) : ζ * cexp (-t) = ((Real.exp (-t) : ℝ) : ℂ) * ζ := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

lemma n55d_one_sub_exp_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

lemma n55d_one_sub_exp_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]

/-- `|(−q; q)_g| ≤ 2^g g^{ν(g)} t^{ν(g)}` at `q = ζe^{−t}`. -/
lemma n55d_negPoch_le_t {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) (g : ℕ) :
    ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
      2 ^ g * (g : ℝ) ^ ((g + M) / (2 * M)) * t ^ ((g + M) / (2 * M)) := by
  rw [n55d_q_eq]
  refine (n55d_negPoch_le_nu hζ hM (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) g).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact mul_nonneg g.cast_nonneg (n55d_one_sub_exp_nonneg ht.le)
  · exact n55d_one_sub_exp_le

/-- **v180 Lemma P174 (b)**: `|(−q)_g| ≤ C·t^{⌊(g+M)/N⌋}` (with `C = 2^g g^{⌊(g+M)/N⌋}`), and
`(−ζ; ζ)_g = 0` exactly for `g ≥ M`.

Scope: `ζ` any primitive root of unity of order `N = 2M`, `q = ζe^{−t}`, every `t > 0`; the
constant is explicit (the text: `C` depending on a bound for `g`).
[formalises: v180 Lemma P174 (b)] -/
theorem n55d_lemmaP174_b {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ t : ℝ, 0 < t → ∀ g : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
      2 ^ g * (g : ℝ) ^ ((g + M) / (2 * M)) * t ^ ((g + M) / (2 * M))) ∧
    (∀ g : ℕ, qPochhammer (-ζ) ζ g = 0 ↔ M ≤ g) :=
  ⟨fun _ ht g ↦ n55d_negPoch_le_t hζ hM ht g, n55d_negPoch_zeta_eq_zero_iff hζ hM⟩

/-- **v168 Lemma P162**, the first claim of (a) and (b). Let `ζ` be a primitive root of unity of
even order `N = 2M`, `q = ζe^{−t}`, `t > 0`, and `C₀ = 2^N e^{2^N N²}`.
(a) `|(z; q)_i| ≤ C₀` for all `z ∈ 𝓡 = {z : z^N ∈ [0, 1]}` and `i ≥ 0`.
(b) `|(−q)_J| ≤ 2^J (Jt)^{ν(J)}`, `ν(J) = ⌊(J + M)/N⌋` (the number of `1 ≤ i ≤ J`, `i ≡ M`
mod `N`), and `|(−q)_j| ≤ C₀|(−q)_J|` for `j ≥ J`.

Scope: every `t > 0` (the text: `Nt ≤ 1`); `C₀ = 2^N e^{2^N N²}` (the text:
`2^N e^{2K/N}`, `K = 2^{N−1}N²`); `ν(J)` is written `⌊(J + M)/N⌋`. Not formalised: the second
claim of (a), `|G(z)| ≤ (1 + 2C₀)/t`, and (c), (d); these (except (d)) are in
`n55d_lemmaP162_abc` (`N55DP162`), which carries the tag. -/
theorem n55d_lemmaP162_ab {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ t : ℝ, 0 < t → ∀ z : ℂ, (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → ∀ i : ℕ,
      ‖qPochhammer z (ζ * cexp (-t)) i‖ ≤ 2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) ∧
    (∀ t : ℝ, 0 < t → ∀ J : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ ≤
      2 ^ J * ((J : ℝ) * t) ^ ((J + M) / (2 * M))) ∧
    (∀ t : ℝ, 0 < t → ∀ J j : ℕ, J ≤ j →
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j‖ ≤
        2 ^ (2 * M) * Real.exp (n55d_D (2 * M)) *
          ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖) := by
  have hN0 : 0 < 2 * M := by omega
  refine ⟨fun t ht z ⟨y, hy0, hy1, hz⟩ i ↦ ?_, fun t ht J ↦ ?_, fun t ht J j hJj ↦ ?_⟩
  · rw [n55d_q_eq]
    exact n55d_poch_R_le_C0 hζ hN0 (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) hy0 hy1 hz i
  · rw [mul_pow, ← mul_assoc]; exact n55d_negPoch_le_t hζ hM ht J
  · rw [n55d_q_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJj
    rw [n55d_negPoch_add, norm_mul, mul_comm]
    gcongr
    exact n55d_poch_R_le_C0 hζ hN0 (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) (pow_nonneg (Real.exp_pos _).le _)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)))
      (n55d_tail_pow hζ _ J) k

/-- `t^{⌊(G+M)/N⌋} ≤ t^{G/N − 1/2}` for `0 < t ≤ 1`. -/
lemma n55d_pow_le_rpow {M G : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ ((G + M) / (2 * M)) ≤ t ^ ((G : ℝ) / (2 * M) - 1 / 2) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
  have h := Nat.div_add_mod (G + M) (2 * M)
  have hr := Nat.mod_lt (G + M) (show 0 < 2 * M by omega)
  set K := (G + M) / (2 * M)
  set r := (G + M) % (2 * M)
  have hK : (G : ℝ) + M = 2 * M * K + r := by exact_mod_cast h.symm
  have hr' : (r : ℝ) ≤ 2 * M := by exact_mod_cast hr.le
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- The tail bound for any family of weights with `0 ≤ w_g ≤ W₀`, `Σ w_g ≤ W₁/(1 − e^{−t})`. -/
lemma n55d_tail_core {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (G : ℕ)
    (W₀ W₁ : ℝ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : ℕ → ℝ, (∀ g, 0 ≤ w g) →
      (∀ g, w g ≤ W₀) → Summable w → ∑' g, w g ≤ W₁ / (1 - Real.exp (-t)) →
      Summable (fun n : ℕ ↦
        w (G + n) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖) ∧
      ∑' n : ℕ, w (G + n) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ ≤
        C * t ^ ((G : ℝ) / (2 * M) - 1 / 2) := by
  set K := (G + M) / (2 * M) with hKdef
  set s := if K = 0 then 0 else K * (2 * M) - M with hsdef
  have hs : s ≤ G ∧ (s + M) / (2 * M) = K := by
    by_cases hK : K = 0
    · simp only [hsdef, hK, ite_true, zero_add]
      exact ⟨Nat.zero_le _, Nat.div_eq_of_lt (by omega)⟩
    · simp only [hsdef, hK, ite_false]
      have h1 : K * (2 * M) ≤ G + M := Nat.div_mul_le_self _ _
      have h2 : M ≤ K * (2 * M) := by
        have : 1 ≤ K := Nat.one_le_iff_ne_zero.2 hK
        nlinarith
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel _ (by omega)]
  set X := W₀ * ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n / (2 * M)) +
    4 * (((2 * M : ℕ) : ℝ) ^ 2 + ((2 * M : ℕ) * (s + 1) + n55d_D (2 * M))) * W₁ with hX
  set B := 2 ^ (2 * M) * Real.exp (n55d_D (2 * M)) with hB
  refine ⟨2 ^ s * (s : ℝ) ^ K * (B * max X 0), fun t ht ht1 w hw0 hwW hws hwt ↦ ?_⟩
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hsum, hle⟩ := n55d_weighted hζ hM hρ0 hρ1 hs.1 hw0 hwW hws hwt
  rw [n55d_q_eq]
  refine ⟨hsum, hle.trans ?_⟩
  have hP := n55d_negPoch_le_t hζ hM ht s
  rw [hs.2, n55d_q_eq] at hP
  have hB0 : 0 ≤ B := by positivity
  have htK := n55d_pow_le_rpow (G := G) hM ht ht1
  rw [← hKdef] at htK
  calc ‖qPochhammer (-((Real.exp (-t) : ℂ) * ζ)) ((Real.exp (-t) : ℂ) * ζ) s‖ * B * X
      ≤ ‖qPochhammer (-((Real.exp (-t) : ℂ) * ζ)) ((Real.exp (-t) : ℂ) * ζ) s‖ * B * max X 0 := by
        gcongr; exact le_max_left _ _
    _ ≤ (2 ^ s * (s : ℝ) ^ K * t ^ K) * B * max X 0 := by gcongr
    _ ≤ (2 ^ s * (s : ℝ) ^ K * t ^ ((G : ℝ) / (2 * M) - 1 / 2)) * B * max X 0 := by gcongr
    _ = _ := by ring

/-- **v191 Lemma P195**: let `N = 2M`, `ζ` a primitive `N`-th root of unity, `q = ζe^{−t}`,
`0 < t ≤ 1`, and `G ≥ 0` an integer. Then `Σ_{g≥G} e^{−tg}·|(−q)_g| ≤ C·t^{G/N−1/2}`.

Scope: the sum is written `Σ_{n≥0}` over `g = G + n`, and its convergence is part of the
statement; `C` depends on `M` and `G`. The proof is not the one of the text (via Lemma P174 (a)
of v180, which is not formalised): the factor `t^{ν(s)}`, `s = Nν − M ≤ G`, comes from
`(−q)_s`, and the tail `(−q^{s+1}; q)_n` is bounded by blocks of `N` factors.
[formalises: v191 Lemma P195] -/
theorem n55d_lemmaP195 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (G : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ Real.exp (-(t * (G + n : ℕ))) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖) ∧
      ∑' n : ℕ, Real.exp (-(t * (G + n : ℕ))) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ ≤
        C * t ^ ((G : ℝ) / (2 * M) - 1 / 2) := by
  obtain ⟨C, hC⟩ := n55d_tail_core hζ hM G 1 1
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  have hw : (fun g : ℕ ↦ Real.exp (-(t * g))) = fun g : ℕ ↦ Real.exp (-t) ^ g := by
    funext g; rw [← Real.exp_nat_mul]; ring_nf
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := hC t ht ht1 (fun g ↦ Real.exp (-(t * g))) (fun g ↦ (Real.exp_pos _).le)
    (fun g ↦ Real.exp_le_one_iff.2 (by nlinarith [g.cast_nonneg (α := ℝ)]))
    (by rw [hw]; exact summable_geometric_of_lt_one hρ0 hρ1)
    (by rw [hw, tsum_geometric_of_lt_one hρ0 hρ1, one_div])
  exact h

/-- **v180 Lemma P174 (c)**: for real `a > 0`, `C₁` and an integer `G ≥ 0`:
`Σ_{g≥G} e^{−atg²/2+C₁tg}·|(−q)_g| ≤ C·t^{G/N−1/2}` for `0 < t ≤ 1`, `q = ζe^{−t}`. -/
theorem n55d_P174_c {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a : ℝ}
    (ha : 0 < a) (C₁ : ℝ) (G : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) +
        C₁ * t * (G + n : ℕ)) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖) ∧
      ∑' n : ℕ, Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) + C₁ * t * (G + n : ℕ)) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ ≤
        C * t ^ ((G : ℝ) / (2 * M) - 1 / 2) := by
  set W₀ := Real.exp (C₁ ^ 2 / (2 * a)) with hW₀
  set g₂ := ⌈2 * (|C₁| + 1) / a⌉₊ with hg₂
  obtain ⟨C, hC⟩ := n55d_tail_core hζ hM G W₀ (W₀ * Real.exp g₂)
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  set w : ℕ → ℝ := fun g ↦ Real.exp (-(a * t * (g : ℝ) ^ 2 / 2) + C₁ * t * g) with hwd
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hX : ∀ g : ℕ, t * (C₁ * g - a * (g : ℝ) ^ 2 / 2) ≤ C₁ ^ 2 / (2 * a) := by
    intro g
    have hsq : C₁ * g - a * (g : ℝ) ^ 2 / 2 ≤ C₁ ^ 2 / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a * g - C₁)]
    have h0 : 0 ≤ C₁ ^ 2 / (2 * a) := by positivity
    rcases le_or_gt 0 (C₁ * g - a * (g : ℝ) ^ 2 / 2) with h | h
    · nlinarith
    · nlinarith
  have hwW : ∀ g, w g ≤ W₀ := fun g ↦ by
    simp only [hwd, hW₀]; apply Real.exp_le_exp.2; nlinarith [hX g]
  have hwgeom : ∀ g : ℕ, w g ≤ W₀ * Real.exp g₂ * Real.exp (-t) ^ g := fun g ↦ by
    simp only [hwd, hW₀]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
    rcases le_or_gt g₂ g with hg | hg
    · have hg' : 2 * (|C₁| + 1) / a ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast hg)
      rw [div_le_iff₀ ha] at hg'
      have hC₁ : C₁ ≤ |C₁| := le_abs_self C₁
      have : C₁ * g - a * (g : ℝ) ^ 2 / 2 + g ≤ 0 := by nlinarith
      have : 0 ≤ C₁ ^ 2 / (2 * a) := by positivity
      have : (0 : ℝ) ≤ g₂ := Nat.cast_nonneg _
      nlinarith
    · have hg' : (g : ℝ) ≤ g₂ := by exact_mod_cast hg.le
      have := hX g
      nlinarith
  have hws : Summable w := Summable.of_nonneg_of_le (fun g ↦ (Real.exp_pos _).le) hwgeom
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  have hwt : ∑' g, w g ≤ W₀ * Real.exp g₂ / (1 - Real.exp (-t)) := by
    calc ∑' g, w g ≤ ∑' g : ℕ, W₀ * Real.exp g₂ * Real.exp (-t) ^ g :=
          hws.tsum_le_tsum hwgeom ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  exact hC t ht ht1 w (fun g ↦ (Real.exp_pos _).le) hwW hws hwt

/-- **v180 Lemma P174**, parts (b) and (c), at `q = ζe^{−t}`, `ζ` a primitive root of unity of
order `N = 2M`. (b) `|(−q)_g| ≤ C·t^{⌊(g+M)/N⌋}` with `C = 2^g g^{⌊(g+M)/N⌋}`, and
`(−ζ; ζ)_g = 0` exactly for `g ≥ M`. (c) For real `a > 0`, `C₁` and an integer `G ≥ 0`:
`Σ_{g≥G} e^{−atg²/2+C₁tg}·|(−q)_g| ≤ C·t^{G/N−1/2}` for `0 < t ≤ 1`.

Scope: in (b) every `t > 0` and an explicit constant; in (c) the sum is written over
`g = G + n`, `n ≥ 0`, its convergence is included, `C₁` is any real number, and the proof does
not use (a) (as in the text) but the block estimates of `N55DEven`. Not formalised: (a), the
bound `|(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t))`.
[formalises: v180 Lemma P174 (b and c)] -/
theorem n55d_lemmaP174_bc {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((∀ t : ℝ, 0 < t → ∀ g : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
      2 ^ g * (g : ℝ) ^ ((g + M) / (2 * M)) * t ^ ((g + M) / (2 * M))) ∧
    (∀ g : ℕ, qPochhammer (-ζ) ζ g = 0 ↔ M ≤ g)) ∧
    (∀ a : ℝ, 0 < a → ∀ (C₁ : ℝ) (G : ℕ), ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) +
        C₁ * t * (G + n : ℕ)) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖) ∧
      ∑' n : ℕ, Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) + C₁ * t * (G + n : ℕ)) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ ≤
        C * t ^ ((G : ℝ) / (2 * M) - 1 / 2)) :=
  ⟨n55d_lemmaP174_b hζ hM, fun _ ha C₁ G ↦ n55d_P174_c hζ hM ha C₁ G⟩

end MockTheta.N55
