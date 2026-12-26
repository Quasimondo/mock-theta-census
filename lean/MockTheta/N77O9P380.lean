module

public import MockTheta.N77O9Alg
public import MockTheta.N50T282
public import MockTheta.N50T291
public import MockTheta.N9P314
import Mathlib.Tactic

/-!
# v278 Lemma P380: the block multipliers and the radial limits for large `Im a`

Notation of v278: `h ≥ 1`, `k ≥ 1` odd, `gcd(h, k) = 1`, `q₀ = e^{2πih/k}` (`V231.zeta h k`),
`p₀ = e^{−πik/h}` (`N50.n50_t291_p0 h k`, a primitive `2h`-th root of unity),
`T₀ = e^{πi(2a−1)k/h}` (`n77_o9_T0 h k a`, `a ∈ ℂ`), `z = e^{2πia}`,
`S_{h,k}(z) = Σ_{n<k} zⁿq₀^{n(n+1)/2}(−q₀; q₀)_n` (`n77_o9_S h k z`, which is
`N9.n9_Fm k z q₀`) and `𝒲̃_{[h]}(T; p) = Σ_{n<h} (−T)ⁿp^{n(n+1)}(p; p²)_n` (`n77_o9_W h p T`).

* `n77_o9_block`, `n77_o9_u_block`: the two block multipliers of (1);
* `n77_o9_hasSum_q`, `n77_o9_hasSum_p`: the block sums (`|2z^k| < 1`, resp. `|2T^h| < 1`);
* `n77_o9_radial` (the `q`-side of (2), for any primitive root of odd order),
  `n77_o9_dual` (the `p`-side of (2): `p → p₀`, `|p| ≤ 1`, `T → T₀`, `|2T₀| < 1`);
* `n77_o9_p380`: **Lemma P380**.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N9 MockTheta.N21 MockTheta.N47 MockTheta.N50 QSeries.Modular

/-- `S_{h,k}(z) = Σ_{n<k} zⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`, `q₀ = e^{2πih/k}`. -/
def n77_o9_S (h k : ℕ) (z : ℂ) : ℂ := n9_Fm k z (V231.zeta h k)

/-- `T₀ = e^{πi(2a−1)k/h}` for complex `a`. -/
def n77_o9_T0 (h k : ℕ) (a : ℂ) : ℂ := cexp (π * I * (2 * a - 1) * k / h)

lemma n77_o9_S_eq (h k : ℕ) (z : ℂ) :
    n77_o9_S h k z = ∑ n ∈ range k, n50_t282_term (V231.zeta h k) z n := by
  unfold n77_o9_S n9_Fm
  exact sum_congr rfl fun n _ ↦ by unfold n50_t282_term; ring

/-! ### The `q`-side block multiplier at any primitive root of odd order -/

/-- `term_{n+X}(ζ, z) = 2z^X·term_n(ζ, z)` for a primitive `X`-th root of unity `ζ`, `X` odd. -/
theorem n77_o9_block {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) (z : ℂ) (n : ℕ) :
    n50_t282_term ζ z (n + X) = 2 * z ^ X * n50_t282_term ζ z n := by
  have h1 : ζ ^ ((n + X) * (n + X + 1) / 2) = ζ ^ (n * (n + 1) / 2) := by
    rw [n50_t282_tri hX, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have h2 : (-ζ; ζ)_(n + X) = (-ζ; ζ)_n * 2 := by
    rw [n47_poch_neg, n47_poch_neg, prod_range_add]
    congr 1
    have := n50_t282_prod_odd hζ hX (ζ ^ n)
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] at this
    rw [show (2 : ℂ) = 1 + 1 by norm_num, ← this]
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  unfold n50_t282_term
  rw [h1, h2, pow_add]
  ring

/-- The block sum: if `f(mX + r) = c^m f(r)` and `|c| < 1`, then `Σ f = (Σ_{r<X} f(r))/(1 − c)`. -/
theorem n77_o9_hasSum_blocks {X : ℕ} [NeZero X] {f : ℕ → ℂ} {c : ℂ} (hc : ‖c‖ < 1)
    (hf : ∀ m r, f (m * X + r) = c ^ m * f r) :
    HasSum f ((∑ r ∈ range X, f r) / (1 - c)) := by
  rw [← (Nat.divModEquiv X).symm.hasSum_iff]
  have hg := hasSum_geometric_of_norm_lt_one hc
  have hF := hasSum_fintype (fun r : Fin X ↦ f r)
  have hs : Summable fun p : ℕ × Fin X ↦ c ^ p.1 * f p.2 := by
    refine summable_mul_of_summable_norm (f := fun k : ℕ ↦ c ^ k)
      (g := fun r : Fin X ↦ f r) ?_ Summable.of_finite
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) hc
  have h := hg.mul hF hs
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ f r)] at h
  convert h using 1
  · funext p
    simp only [Function.comp_apply, Nat.divModEquiv_symm_apply]
    exact hf p.1 p.2
  · rw [div_eq_inv_mul]

lemma n77_o9_term_blocks {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) (z : ℂ)
    (m r : ℕ) : n50_t282_term ζ z (m * X + r) = (2 * z ^ X) ^ m * n50_t282_term ζ z r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * X + r = m * X + r + X by ring, n77_o9_block hζ hX, ih, pow_succ]
    ring

theorem n77_o9_hasSum_q {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) {z : ℂ}
    (hz : ‖2 * z ^ X‖ < 1) :
    HasSum (n50_t282_term ζ z) ((∑ n ∈ range X, n50_t282_term ζ z n) / (1 - 2 * z ^ X)) :=
  have : NeZero X := ⟨hX.pos.ne'⟩
  n77_o9_hasSum_blocks hz (n77_o9_term_blocks hζ hX z)

/-- The term bound at `q = ρζ`, any primitive `X`-th root of unity `ζ`, `X` odd. -/
theorem n77_o9_term_le {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) (z : ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (k r : ℕ) :
    ‖n50_t282_term ((ρ : ℂ) * ζ) z (k * X + r)‖ ≤
      ((2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X) ^ k * (2 * ‖z‖) ^ r := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hX.pos.ne'
  set q : ℂ := (ρ : ℂ) * ζ
  have hq : ‖q‖ ≤ 1 := by
    simp only [q, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact hρ1
  set B : ℝ := 2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)
  unfold n50_t282_term
  rw [n47_poch_neg, prod_range_add, QSeries.Analytic.prod_range_mul_blocks, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow]
  have h1 : ‖q‖ ^ ((k * X + r) * (k * X + r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  have h2 : ‖∏ m ∈ range k, ∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ ≤ B ^ k := by
    rw [norm_prod]
    calc ∏ m ∈ range k, ‖∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ ≤ ∏ _m ∈ range k, B :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ n50_t282_block_le hζ hX hρ0 hρ1 m
      _ = B ^ k := by simp
  have h3 : ‖∏ j ∈ range r, (1 + q ^ (k * X + j + 1))‖ ≤ 2 ^ r :=
    n50_t282_norm_poch_le hq r _
  have hz : ‖z‖ ^ (k * X + r) = (‖z‖ ^ X) ^ k * ‖z‖ ^ r := by
    rw [pow_add, mul_comm k X, pow_mul]
  rw [hz]
  calc ‖q‖ ^ ((k * X + r) * (k * X + r + 1) / 2) * ((‖z‖ ^ X) ^ k * ‖z‖ ^ r) *
        (‖∏ m ∈ range k, ∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ *
          ‖∏ j ∈ range r, (1 + q ^ (k * X + j + 1))‖) ≤
        1 * ((‖z‖ ^ X) ^ k * ‖z‖ ^ r) * (B ^ k * 2 ^ r) := by gcongr
    _ = (B * ‖z‖ ^ X) ^ k * (2 * ‖z‖) ^ r := by rw [mul_pow, mul_pow]; ring

/-- The radial limit at any primitive root `ζ` of odd order `X`: for `|2z^X| < 1`,
`F(z; ρζ) → (Σ_{n<X} term_n(ζ, z))/(1 − 2z^X)` as `ρ → 1⁻`. -/
theorem n77_o9_radial {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) {z : ℂ}
    (hz : ‖2 * z ^ X‖ < 1) :
    Tendsto (fun ρ : ℝ ↦ n21_F ((ρ : ℂ) * ζ) z) (𝓝[<] 1)
      (𝓝 ((∑ n ∈ range X, n50_t282_term ζ z n) / (1 - 2 * z ^ X))) := by
  have : NeZero X := ⟨hX.pos.ne'⟩
  rw [← (n77_o9_hasSum_q hζ hX hz).tsum_eq]
  simp only [n50_t282_F_eq]
  set R : ℝ := ‖2 * z ^ X‖
  set s : ℝ := (1 + R) / 2
  have hR0 : 0 ≤ R := norm_nonneg _
  have hRs : R < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hRe : R = 2 * ‖z‖ ^ X := by simp [R, norm_pow]
  set M : ℝ := (1 + 2 * ‖z‖) ^ X
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ M * s ^ (n / X))
    ((n50_t282_summable_div hs0 hs1).mul_left M) (fun n ↦ ?_) ?_
  · have hc : Continuous fun q : ℂ ↦ n50_t282_term q z n := by
      unfold n50_t282_term
      simp only [n47_poch_neg]
      fun_prop
    have h1 : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
      have : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * ζ := by fun_prop
      have h := this.tendsto 1
      simp only [ofReal_one, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (hc.tendsto _).comp h1
  · have hcont : Tendsto (fun ρ : ℝ ↦ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X)
        (𝓝[<] 1) (𝓝 R) := by
      have : Continuous fun ρ : ℝ ↦ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X := by
        fun_prop
      have h := this.tendsto 1
      simp only [sub_self, mul_zero, add_zero] at h
      rw [hRe]
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [hcont.eventually_le_const hRs, hpos, self_mem_nhdsWithin] with ρ hρs hρ0 hρ1
    intro n
    have hρ1' : ρ ≤ 1 := le_of_lt hρ1
    have hn := Nat.div_add_mod' n X
    conv_lhs => rw [← hn]
    refine (n77_o9_term_le hζ hX z hρ0 hρ1' _ _).trans ?_
    have hB0 : 0 ≤ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    have hr : (2 * ‖z‖) ^ (n % X) ≤ M := by
      calc (2 * ‖z‖) ^ (n % X) ≤ (1 + 2 * ‖z‖) ^ (n % X) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ M := pow_le_pow_right₀ (by linarith [norm_nonneg z])
            (Nat.mod_lt n (Nat.pos_of_neZero X)).le
    calc _ ≤ s ^ (n / X) * M := by
          gcongr
      _ = M * s ^ (n / X) := by ring

/-! ### The `p`-side block multiplier and the dual limit -/

/-- `u_n(T; p) = (−T)ⁿp^{n(n+1)}(p; p²)_n`, the terms of `𝒲(T; p)`. -/
lemma n77_o9_u_eq (p T : ℂ) (n : ℕ) :
    (-T) ^ n * p ^ (n ^ 2 + n) * (p; p ^ 2)_n = n1_c p n * T ^ n := by
  rw [n1_c, neg_pow, show n ^ 2 + n = n * (n + 1) by ring]; ring

/-- `u_{n+h}(T; p₀) = −2T^h·u_n(T; p₀)` for a primitive `2h`-th root of unity `p₀`. -/
theorem n77_o9_u_block {h : ℕ} (hh : 0 < h) {p : ℂ} (hp : IsPrimitiveRoot p (2 * h)) (T : ℂ)
    (n : ℕ) : n1_c p (n + h) * T ^ (n + h) = -2 * T ^ h * (n1_c p n * T ^ n) := by
  rw [n77_o9_c_add hh hp, pow_add]; ring

theorem n77_o9_hasSum_p {h : ℕ} (hh : 0 < h) {p : ℂ} (hp : IsPrimitiveRoot p (2 * h)) {T : ℂ}
    (hT : ‖2 * T ^ h‖ < 1) :
    HasSum (fun n ↦ n1_c p n * T ^ n) (n77_o9_W h p T / (1 + 2 * T ^ h)) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hc : ‖-2 * T ^ h‖ < 1 := by rwa [neg_mul, norm_neg]
  have := n77_o9_hasSum_blocks hc (f := fun n ↦ n1_c p n * T ^ n) fun m r ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * h + r = m * h + r + h by ring, n77_o9_u_block hh hp, ih, pow_succ]
      ring
  rw [show (1 : ℂ) - -2 * T ^ h = 1 + 2 * T ^ h by ring] at this
  exact this

lemma n77_o9_norm_pow_lt {T : ℂ} (hT : ‖2 * T‖ < 1) {h : ℕ} (hh : 0 < h) :
    ‖2 * T ^ h‖ < 1 := by
  rw [norm_mul, norm_pow] at *
  have h1 : ‖T‖ < 1 := by rw [Complex.norm_two] at hT; linarith
  calc ‖(2 : ℂ)‖ * ‖T‖ ^ h ≤ ‖(2 : ℂ)‖ * ‖T‖ :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) h1.le hh.ne') (norm_nonneg _)
    _ < 1 := hT

/-- **The dual series**: if `p → p₀` (a primitive `2h`-th root of unity) with `|p| ≤ 1`
eventually and `T → T₀` with `|2T₀| < 1`, then `𝒲(T; p) → 𝒲̃_{[h]}(T₀; p₀)/(1 + 2T₀^h)`. -/
theorem n77_o9_dual {α : Type*} {l : Filter α} {h : ℕ} (hh : 0 < h) {p T : α → ℂ} {p₀ T₀ : ℂ}
    (hp₀ : IsPrimitiveRoot p₀ (2 * h)) (hp : Tendsto p l (𝓝 p₀)) (hp1 : ∀ᶠ a in l, ‖p a‖ ≤ 1)
    (hT : Tendsto T l (𝓝 T₀)) (hT₀ : ‖2 * T₀‖ < 1) :
    Tendsto (fun a ↦ n21_W (p a) (T a)) l (𝓝 (n77_o9_W h p₀ T₀ / (1 + 2 * T₀ ^ h))) := by
  set s : ℝ := (1 + ‖2 * T₀‖) / 2
  have hs1 : s < 1 := by simp only [s]; linarith
  have hs : ‖2 * T₀‖ < s := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by linarith [norm_nonneg (2 * T₀)]
  rw [← (n77_o9_hasSum_p hh hp₀ (n77_o9_norm_pow_lt hT₀ hh)).tsum_eq]
  simp only [n21_W]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ s ^ k)
    (summable_geometric_of_lt_one hs0 hs1) (fun k ↦ ?_) ?_
  · have hc : Continuous fun pT : ℂ × ℂ ↦
        (-pT.2) ^ k * pT.1 ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - pT.1 ^ (2 * i + 1)) := by
      fun_prop
    have h := (hc.tendsto (p₀, T₀)).comp (hp.prodMk_nhds hT)
    have hv : (-T₀) ^ k * p₀ ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p₀ ^ (2 * i + 1)) =
        n1_c p₀ k * T₀ ^ k := by
      rw [← n77_o9_u_eq, n47_poch_odd]
    simp only [Function.comp_def, hv] at h
    refine h.congr fun a ↦ ?_
    rw [n47_poch_odd]
  · have hT2 : Tendsto (fun a ↦ ‖2 * T a‖) l (𝓝 ‖2 * T₀‖) :=
      ((tendsto_const_nhds (x := (2 : ℂ))).mul hT).norm
    filter_upwards [hp1, hT2.eventually_le_const hs] with a ha hTa
    intro k
    rw [n47_poch_odd, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
    have h1 : ‖p a‖ ^ (k ^ 2 + k) ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    have h2 : ‖∏ i ∈ range k, (1 - p a ^ (2 * i + 1))‖ ≤ 2 ^ k := by
      rw [norm_prod]
      calc ∏ i ∈ range k, ‖1 - p a ^ (2 * i + 1)‖ ≤ ∏ _i ∈ range k, (2 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, norm_pow]
            linarith [pow_le_one₀ (norm_nonneg (p a)) ha (n := 2 * i + 1)]
        _ = 2 ^ k := by simp
    have hT2a : 2 * ‖T a‖ ≤ s := by
      rw [norm_mul] at hTa; simpa using hTa
    calc ‖T a‖ ^ k * ‖p a‖ ^ (k ^ 2 + k) * ‖∏ i ∈ range k, (1 - p a ^ (2 * i + 1))‖ ≤
          ‖T a‖ ^ k * 1 * 2 ^ k := by gcongr
      _ = (2 * ‖T a‖) ^ k := by ring
      _ ≤ s ^ k := pow_le_pow_left₀ (by positivity) hT2a k

/-! ### The data `p₀`, `T₀` -/

/-- `p₀ = e^{−πik/h}` is a primitive `2h`-th root of unity (`k` odd, `gcd(h, k) = 1`). -/
lemma n77_o9_p0_prim {h k : ℕ} (hh : 0 < h) (hk : Odd k) (hhk : h.Coprime k) :
    IsPrimitiveRoot (n50_t291_p0 h k) (2 * h) := by
  have hc : k.Coprime (2 * h) :=
    Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (fun h2 ↦ by obtain ⟨m, hm⟩ := hk; omega)).symm hhk.symm
  have := (Complex.isPrimitiveRoot_exp_of_coprime k (2 * h) (by omega) hc).inv
  convert this using 1
  rw [n50_t291_p0, ← Complex.exp_neg]
  congr 1
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp

lemma n77_o9_q0_prim {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    IsPrimitiveRoot (V231.zeta h k) k := V231.zeta_prim hk hhk

/-- `T₀^h = −z^k` (`k` odd). -/
lemma n77_o9_T0_pow {h k : ℕ} (hh : 0 < h) (hk : Odd k) (a : ℂ) :
    n77_o9_T0 h k a ^ h = -cexp (2 * π * I * a) ^ k := by
  rw [n77_o9_T0, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨m, rfl⟩ := hk
  have e : (h : ℂ) * (π * I * (2 * a - 1) * ((2 * m + 1 : ℕ) : ℂ) / h) =
      ((2 * m + 1 : ℕ) : ℂ) * (2 * π * I * a) + (-(m : ℤ) : ℂ) * (2 * π * I) + (-(π * I)) := by
    field_simp; push_cast; ring
  have h3 : cexp (-((m : ℤ) : ℂ) * (2 * π * I)) = 1 := by
    rw [show -((m : ℤ) : ℂ) = ((-(m : ℤ) : ℤ) : ℂ) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [e, Complex.exp_add, Complex.exp_add, h3, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

lemma n77_o9_norm_T0 (h k : ℕ) (a : ℂ) :
    ‖n77_o9_T0 h k a‖ = Real.exp (-(2 * π * a.im * k / h)) := by
  rw [n77_o9_T0, Complex.norm_exp]
  congr 1
  have : π * I * (2 * a - 1) * k / h = ((π * k / h : ℝ) : ℂ) * (I * (2 * a - 1)) := by
    push_cast; ring
  rw [this, re_ofReal_mul]
  simp only [mul_re, I_re, I_im, sub_re, sub_im, mul_im, re_ofNat, im_ofNat, one_re, one_im]
  ring

/-- `Im a > h log 2/(2πk)` gives `|2T₀| < 1` and `|2z^k| < 1`. -/
lemma n77_o9_small {h k : ℕ} (hh : 0 < h) (hk : Odd k) {a : ℂ}
    (ha : h * Real.log 2 / (2 * π * k) < a.im) :
    ‖2 * n77_o9_T0 h k a‖ < 1 ∧ ‖2 * cexp (2 * π * I * a) ^ k‖ < 1 := by
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : ‖2 * n77_o9_T0 h k a‖ < 1 := by
    rw [norm_mul, Complex.norm_two, n77_o9_norm_T0]
    have : Real.log 2 < 2 * π * a.im * k / h := by
      rw [div_lt_iff₀ (by positivity)] at ha
      rw [lt_div_iff₀ hh0]; linarith
    have h2 : Real.exp (-(2 * π * a.im * k / h)) < Real.exp (-Real.log 2) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [show Real.exp (-Real.log 2) = 1 / 2 by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num]
      at h2
    linarith
  refine ⟨h1, ?_⟩
  have := n77_o9_norm_pow_lt h1 hh
  rwa [n77_o9_T0_pow hh hk, mul_neg, norm_neg] at this

/-! ### Lemma P380 -/

/-- `q = e^{2πix}` on the path `x = h/k + iε` is `e^{−2πε}q₀`. -/
lemma n77_o9_qOf (h k : ℕ) (ε : ℝ) :
    qOf (n47_xe ((h : ℝ) / k) ε) = (Real.exp (-(2 * π * ε)) : ℂ) * V231.zeta h k := by
  simp only [qOf, n47_xe, V231.zeta, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * π * ε : ℂ) * I_sq

/-- `p = e^{−πi/x}` and `T = p·e^{2πia/x}` tend to `p₀`, `T₀` along `x = h/k + iε`. -/
lemma n77_o9_pT_tendsto {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (a : ℂ) :
    Tendsto (fun ε ↦ n21_p (n47_xe ((h : ℝ) / k) ε)) (𝓝[>] 0) (𝓝 (n50_t291_p0 h k)) ∧
    Tendsto (fun ε ↦ n21_p (n47_xe ((h : ℝ) / k) ε) *
      cexp (2 * π * I * a / n47_xe ((h : ℝ) / k) ε)) (𝓝[>] 0) (𝓝 (n77_o9_T0 h k a)) := by
  set x₀ : ℝ := h / k with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  have hx0c : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx₀.ne'
  have hxt := n47_xe_tendsto x₀
  have hpc : ContinuousAt n21_p (x₀ : ℂ) := by
    have : n21_p = fun y : ℂ ↦ cexp (-(π * I / y)) := funext n21_p_eq
    rw [this]
    exact ((continuousAt_const.div continuousAt_id hx0c).neg).cexp
  have hp0 : n21_p (x₀ : ℂ) = n50_t291_p0 h k := by
    rw [n21_p_eq, n50_t291_p0, hx₀def, n50_t291_x0_inv hh hk]
  have hTc : ContinuousAt (fun y ↦ n21_p y * cexp (2 * π * I * a / y)) (x₀ : ℂ) :=
    hpc.mul ((continuousAt_const.div continuousAt_id hx0c).cexp)
  have hT0 : n21_p (x₀ : ℂ) * cexp (2 * π * I * a / x₀) = n77_o9_T0 h k a := by
    simp only [n21_p_eq, n77_o9_T0, ← Complex.exp_add]
    congr 1
    rw [hx₀def]
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have := hpc.tendsto.comp hxt; rwa [hp0] at this
  · have := hTc.tendsto.comp hxt; rwa [hT0] at this

/-- `|p| ≤ 1` on the path. -/
lemma n77_o9_p_le {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖n21_p (n47_xe x₀ ε)‖ ≤ 1 := by
  filter_upwards [n50_t291_ev_path hx₀] with ε h
  exact (n21_p_norm_lt h.1).le

/-- **v278 Lemma P380.** Let `h ≥ 1`, `k ≥ 1` odd, `gcd(h, k) = 1`, `a ∈ ℂ`, `z = e^{2πia}`.
(1) `term_{n+k}(z) = 2z^k·term_n(z)` and `u_{n+h}(T; p₀) = −2T^h·u_n(T; p₀)` for all `T`, and
`−2T^h = 2z^k` for `T ∈ {T₀, p₀²T₀}`. (2) If `Im a > h log 2/(2πk)`, then `|2T₀| < 1`,
`|2z^k| < 1`, and along `x = h/k + iε`, `ε → 0⁺`: `F(z; q) → S_{h,k}(z)/(1 − 2z^k)`,
`𝒲(T; p) → 𝒲̃_{[h]}(T₀; p₀)/(1 − 2z^k)`, `𝒲(p²T; p) → 𝒲̃_{[h]}(p₀²T₀; p₀)/(1 − 2z^k)`.

Scope: `term_n(z)` is `N50.n50_t282_term q₀ z n` (`q₀ = V231.zeta h k`), `u_n(T; p)` is
`n1_c p n * T ^ n` (`n77_o9_u_eq`); `F(z; q)` is `n21_F q z`, `𝒲(T; p)` is `n21_W p T`, with
`q = qOf x`, `p = n21_p x = e^{−πi/x}`, `T = p·e^{2πia/x}` (the `T` of Theorem Z) at
`x = n47_xe (h/k) ε`. The `q`-side limit uses the additive block bound of `N50T282A.lean`
instead of the `sin(π/k)` bound of the text.

[formalises: v278 Lemma P380] -/
theorem n77_o9_p380 {h k : ℕ} (hh : 0 < h) (hk : Odd k) (hhk : h.Coprime k) (a : ℂ) :
    (∀ n, n50_t282_term (V231.zeta h k) (cexp (2 * π * I * a)) (n + k) =
        2 * cexp (2 * π * I * a) ^ k * n50_t282_term (V231.zeta h k) (cexp (2 * π * I * a)) n) ∧
    (∀ T : ℂ, ∀ n, n1_c (n50_t291_p0 h k) (n + h) * T ^ (n + h) =
        -2 * T ^ h * (n1_c (n50_t291_p0 h k) n * T ^ n)) ∧
    -2 * n77_o9_T0 h k a ^ h = 2 * cexp (2 * π * I * a) ^ k ∧
    -2 * (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a) ^ h = 2 * cexp (2 * π * I * a) ^ k ∧
    (h * Real.log 2 / (2 * π * k) < a.im →
      ‖2 * n77_o9_T0 h k a‖ < 1 ∧ ‖2 * cexp (2 * π * I * a) ^ k‖ < 1 ∧
      Tendsto (fun ε ↦ n21_F (qOf (n47_xe ((h : ℝ) / k) ε)) (cexp (2 * π * I * a))) (𝓝[>] 0)
        (𝓝 (n77_o9_S h k (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ k))) ∧
      Tendsto (fun ε ↦ n21_W (n21_p (n47_xe ((h : ℝ) / k) ε))
          (n21_p (n47_xe ((h : ℝ) / k) ε) * cexp (2 * π * I * a / n47_xe ((h : ℝ) / k) ε)))
        (𝓝[>] 0) (𝓝 (n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) /
          (1 - 2 * cexp (2 * π * I * a) ^ k))) ∧
      Tendsto (fun ε ↦ n21_W (n21_p (n47_xe ((h : ℝ) / k) ε))
          (n21_p (n47_xe ((h : ℝ) / k) ε) ^ 2 * (n21_p (n47_xe ((h : ℝ) / k) ε) *
            cexp (2 * π * I * a / n47_xe ((h : ℝ) / k) ε))))
        (𝓝[>] 0) (𝓝 (n77_o9_W h (n50_t291_p0 h k)
          (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a) / (1 - 2 * cexp (2 * π * I * a) ^ k)))) := by
  have hk0 := hk.pos
  have hp0 := n77_o9_p0_prim hh hk hhk
  have hq0 := n77_o9_q0_prim hk0 hhk
  have hT0h := n77_o9_T0_pow hh hk a
  have hp2h : n50_t291_p0 h k ^ (2 * h) = 1 := hp0.pow_eq_one
  have hT2h : (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a) ^ h = -cexp (2 * π * I * a) ^ k := by
    rw [mul_pow, ← pow_mul, hp2h, one_mul, hT0h]
  refine ⟨n77_o9_block hq0 hk _, n77_o9_u_block hh hp0, by rw [hT0h]; ring,
    by rw [hT2h]; ring, fun ha ↦ ?_⟩
  obtain ⟨hT, hz⟩ := n77_o9_small hh hk ha
  have hx₀ : (0 : ℝ) < (h : ℝ) / k := by positivity
  obtain ⟨hpt, hTt⟩ := n77_o9_pT_tendsto hh hk0 a
  have hp1 := n77_o9_p_le hx₀
  have hden : 1 + 2 * n77_o9_T0 h k a ^ h = 1 - 2 * cexp (2 * π * I * a) ^ k := by
    rw [hT0h]; ring
  have hden2 : 1 + 2 * (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a) ^ h =
      1 - 2 * cexp (2 * π * I * a) ^ k := by
    rw [hT2h]; ring
  have hp0n : ‖n50_t291_p0 h k‖ = 1 := hp0.norm'_eq_one (by omega)
  have hT' : ‖2 * (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a)‖ < 1 := by
    rwa [norm_mul, norm_mul, norm_pow, hp0n, one_pow, one_mul, ← norm_mul]
  refine ⟨hT, hz, ?_, ?_, ?_⟩
  · rw [n77_o9_S_eq]
    exact ((n77_o9_radial hq0 hk hz).comp n47_rho_tendsto).congr fun ε ↦ by
      simp only [Function.comp_apply, n77_o9_qOf]
  · rw [← hden]; exact n77_o9_dual hh hp0 hpt hp1 hTt hT
  · rw [← hden2]; exact n77_o9_dual hh hp0 hpt hp1 ((hpt.pow 2).mul hTt) hT'

end MockTheta.N77
