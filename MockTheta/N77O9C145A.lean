module

public import MockTheta.N77O9C146
import Mathlib.Tactic

/-!
# v278 Corollary 145, the algebra: the factorisation of `𝒲̃_{[3]}` and the cancellation locus

`p₀` a primitive sixth root of unity: `𝒲̃_{[3]}(T; p₀) = 1 − p₀T + 2p₀⁻¹T² =
(1 − p₀⁻²T)(1 − 2p₀T)`, with the unique zero `T = p₀² = −p₀⁻¹` on `|T| = 1` (`n77_o9_c145_one`).
At `p₀ = e^{−πik/3}`, `T₀ = e^{πi(2a−1)k/3}` (`k` odd, `3 ∤ k`): `T₀ = p₀²` iff
`(2a + 1)k ∈ 6ℤ` (`n77_o9_T0_eq_iff`); for `a = u/v` this is `v = 2m₀`, `m₀ ∣ k`, `3 ∣ u + m₀`
(`n77_o9_locus_iff`), which happens for infinitely many such `k` iff `m₀ ≥ 5` is odd, `3 ∤ m₀`,
`3 ∣ u + m₀` (`n77_o9_locus_infinite`). Off the locus, `|𝒲̃_{[3]}(T₀; p₀)| ≥ |T₀ − p₀²|`
(`n77_o9_W3_ge`), and `|e^{2πin/M} − 1| ≥ 2 sin(π/M)` for `M ∤ n` (`n77_o9_exp_sub_one_ge`).
-/

@[expose] public section

open Complex Finset Polynomial Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N50

/-- The relations of a primitive sixth root of unity: `p³ = −1`, `p² − p + 1 = 0`,
`p⁻¹ = −p²`. -/
lemma n77_o9_six {p : ℂ} (hp : IsPrimitiveRoot p 6) :
    p ^ 3 = -1 ∧ p ^ 2 - p + 1 = 0 ∧ p⁻¹ = -p ^ 2 ∧ p ≠ 0 := by
  have h6 : p ^ 6 = 1 := hp.pow_eq_one
  have h3 : p ^ 3 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : p ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hp0 : p ≠ 0 := hp.ne_zero (by norm_num)
  have e3 : p ^ 3 = -1 := by
    have : (p ^ 3 - 1) * (p ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · linear_combination h
  have hm1 : p + 1 ≠ 0 := fun h ↦ h2 (by rw [show p = -1 by linear_combination h]; norm_num)
  have e2 : p ^ 2 - p + 1 = 0 := by
    have : (p + 1) * (p ^ 2 - p + 1) = 0 := by linear_combination e3
    exact (mul_eq_zero.1 this).resolve_left hm1
  refine ⟨e3, e2, ?_, hp0⟩
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination -e3

/-- **Corollary 145 (1)**: `𝒲̃_{[3]}(T; p₀) = 1 − p₀T + 2p₀⁻¹T² = (1 − p₀⁻²T)(1 − 2p₀T)` for a
primitive sixth root of unity `p₀`; `p₀² = −p₀⁻¹`, and on `|T| = 1` the only zero is `T = p₀²`. -/
theorem n77_o9_c145_one {p : ℂ} (hp : IsPrimitiveRoot p 6) (T : ℂ) :
    n77_o9_W 3 p T = 1 - p * T + 2 * p⁻¹ * T ^ 2 ∧
    n77_o9_W 3 p T = (1 - p⁻¹ ^ 2 * T) * (1 - 2 * p * T) ∧ p ^ 2 = -p⁻¹ ∧
    (‖T‖ = 1 → (n77_o9_W 3 p T = 0 ↔ T = p ^ 2)) := by
  obtain ⟨e3, e2, ei, hp0⟩ := n77_o9_six hp
  have hW0 : n77_o9_W 3 p T = 1 + (-1) * p ^ 2 * (1 - p) * T +
      p ^ 6 * ((1 - p) * (1 - p * p ^ 2)) * T ^ 2 := by
    simp only [n77_o9_W, n1_c, qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
      Finset.sum_range_zero, Finset.prod_range_zero]
    ring
  have hW : n77_o9_W 3 p T = 1 - p * T + 2 * p⁻¹ * T ^ 2 := by
    rw [hW0, ei]
    linear_combination (T ^ 2 * p ^ 8 - T ^ 2 * p ^ 6 - 2 * T ^ 2 * p ^ 5 + 2 * T ^ 2 * p ^ 3 +
      2 * T ^ 2 * p ^ 2 + T * p) * e2
  have hW2 : n77_o9_W 3 p T = (1 - p⁻¹ ^ 2 * T) * (1 - 2 * p * T) := by
    rw [hW0, ei]
    linear_combination (T ^ 2 * p ^ 8 - T ^ 2 * p ^ 6 - 2 * T ^ 2 * p ^ 5 + T * p ^ 2 +
      2 * T * p) * e2
  have hp2 : p ^ 2 = -p⁻¹ := by rw [ei, neg_neg]
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by norm_num)
  refine ⟨hW, hW2, hp2, fun hT ↦ ?_⟩
  have hfac : n77_o9_W 3 p T = (1 + p * T) * (1 - 2 * p * T) := by
    rw [hW2, ei]; linear_combination (-(p * T) * (1 - 2 * p * T)) * e3
  rw [hfac]
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h | h
    · linear_combination (-p ^ 2) * h + T * e3
    · exfalso
      have : ‖(2 : ℂ) * p * T‖ = 1 := by rw [show 2 * p * T = 1 by linear_combination -h, norm_one]
      rw [norm_mul, norm_mul, hpn, hT] at this
      norm_num at this
  · intro h; rw [h]; linear_combination (1 - 2 * p * p ^ 2) * e3

/-- `T₀ = p₀²` iff `(2a + 1)k ∈ 6ℤ` (`p₀ = e^{−πik/3}`, `T₀ = e^{πi(2a−1)k/3}`). -/
lemma n77_o9_T0_eq_iff (k : ℕ) (a : ℝ) :
    n77_o9_T0 3 k a = n50_t291_p0 3 k ^ 2 ↔ ∃ n : ℤ, (2 * a + 1) * k = 6 * n := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne') I_ne_zero
  rw [n77_o9_T0, n50_t291_p0, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  have key : ∀ n : ℤ, (π * I * (2 * (a : ℂ) - 1) * ((k : ℕ) : ℂ) / ((3 : ℕ) : ℂ) =
      ((2 : ℕ) : ℂ) * -(π * I * ((k : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) + n * (2 * π * I)) ↔
      (2 * a + 1) * k = 6 * n := fun n ↦ by
    have e : ∀ c : ℂ, c * (π * I / 3) = 0 ↔ c = 0 := fun c ↦ by
      constructor
      · intro h; exact (mul_eq_zero.1 h).resolve_right (div_ne_zero hpi (by norm_num))
      · intro h; rw [h, zero_mul]
    constructor
    · intro h
      have h2 : (((2 * a + 1) * k - 6 * n : ℝ) : ℂ) * (π * I / 3) = 0 := by
        push_cast; linear_combination h
      have := (e _).1 h2
      exact_mod_cast sub_eq_zero.1 (by exact_mod_cast this)
    · intro h
      have h2 : (((2 * a + 1) * k - 6 * n : ℝ) : ℂ) = 0 := by rw [h, sub_self, ofReal_zero]
      have h3 := (e _).2 h2
      push_cast at h3
      linear_combination h3
  exact exists_congr key

/-- The number theory of the locus: for `gcd(u, v) = 1`, `k` odd, `3 ∤ k`:
`6v ∣ (2u + v)k` iff `v = 2m₀`, `m₀ ∣ k`, `3 ∣ u + m₀`. -/
lemma n77_o9_locus_nat {u v k : ℕ} (huv : u.Coprime v) (hk : Odd k) (h3 : ¬ 3 ∣ k) :
    6 * v ∣ (2 * u + v) * k ↔ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m := by
  constructor
  · intro h
    have h2 : 2 ∣ (2 * u + v) * k := (Dvd.intro_left _ rfl).trans (dvd_trans
      (by exact Dvd.intro 3 (by ring)) h)
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h2 | h2
    · obtain ⟨m, rfl⟩ : 2 ∣ v := by omega
      have h6 : 6 * m ∣ (u + m) * k := by
        have : 2 * (6 * m) ∣ 2 * ((u + m) * k) := by
          convert h using 1 <;> ring
        exact Nat.dvd_of_mul_dvd_mul_left two_pos this
      have hcop : m.Coprime (u + m) := by
        have : u.Coprime m := Nat.Coprime.coprime_mul_left_right huv
        rw [Nat.coprime_comm, Nat.coprime_add_self_left]; exact this
      refine ⟨m, rfl, ?_, ?_⟩
      · exact hcop.dvd_of_dvd_mul_left ((dvd_mul_left m 6).trans h6)
      · have h3' : 3 ∣ (u + m) * k := (Dvd.intro (2 * m) (by ring)).trans h6
        exact ((Nat.Prime.dvd_mul Nat.prime_three).1 h3').resolve_right h3
    · exact absurd h2 (by obtain ⟨j, rfl⟩ := hk; omega)
  · rintro ⟨m, rfl, hmk, h3m⟩
    have hm : Odd m := Odd.of_dvd_nat hk hmk
    have hu : ¬ 2 ∣ u := fun h2 ↦ by
      have := Nat.Coprime.coprime_dvd_left h2 huv
      rw [Nat.coprime_mul_iff_right] at this
      exact absurd this.1 (by norm_num)
    have h6 : 6 ∣ u + m :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
        (by obtain ⟨j, rfl⟩ := hm; omega) h3m
    have : 6 * m ∣ (u + m) * k := mul_dvd_mul h6 hmk
    calc 6 * (2 * m) = 2 * (6 * m) := by ring
      _ ∣ 2 * ((u + m) * k) := mul_dvd_mul_left 2 this
      _ = (2 * u + 2 * m) * k := by ring

/-- The locus for `a = u/v`: `(2a + 1)k ∈ 6ℤ` iff `v = 2m₀`, `m₀ ∣ k`, `3 ∣ u + m₀`. -/
lemma n77_o9_locus_iff {u v k : ℕ} (huv : u.Coprime v) (hv : 0 < v) (hk : Odd k)
    (h3 : ¬ 3 ∣ k) :
    (∃ n : ℤ, (2 * ((u : ℝ) / v) + 1) * k = 6 * n) ↔ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m := by
  rw [← n77_o9_locus_nat huv hk h3]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (((2 * u + v) * k : ℕ) : ℤ) = 6 * v * n := by
      have : ((2 * u + v) * k : ℝ) = 6 * v * n := by
        field_simp at hn; linear_combination hn
      exact_mod_cast this
    have h2 : ((6 * v : ℕ) : ℤ) ∣ (((2 * u + v) * k : ℕ) : ℤ) := ⟨n, by rw [h1]; push_cast; ring⟩
    exact Int.natCast_dvd_natCast.1 h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((2 * u + v) * k : ℝ) = 6 * v * n := by exact_mod_cast hn.trans (by ring)
    field_simp
    linear_combination this

/-- The locus is met by infinitely many odd `k`, `3 ∤ k`, iff `v = 2m₀` with `m₀ ≥ 5` odd,
`3 ∤ m₀`, `3 ∣ u + m₀`. -/
lemma n77_o9_locus_infinite {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    {k : ℕ | Odd k ∧ ¬ 3 ∣ k ∧ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m}.Infinite ↔
      ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m := by
  constructor
  · intro hinf
    obtain ⟨k, hk, h3, m, rfl, hmk, h3m⟩ := hinf.nonempty
    have hm : Odd m := Odd.of_dvd_nat hk hmk
    have hm3 : ¬ 3 ∣ m := fun h ↦ h3 (h.trans hmk)
    refine ⟨m, rfl, ?_, hm, hm3, h3m⟩
    obtain ⟨j, rfl⟩ := hm
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · omega
      · exact absurd ⟨1, rfl⟩ hm3
    · omega
  · rintro ⟨m, rfl, h5, hm, hm3, h3m⟩
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ m * (6 * j + 1)) ?_ ?_
    · intro i j hij
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hij
      omega
    · intro j
      refine ⟨hm.mul (by exact ⟨3 * j, by ring⟩), fun h ↦ ?_, m, rfl, Dvd.intro _ rfl, h3m⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
      · exact hm3 h
      · omega

/-- Off the zero: `|𝒲̃_{[3]}(T; p₀)| ≥ |T − p₀²|` for `|T| = 1`. -/
lemma n77_o9_W3_ge {p : ℂ} (hp : IsPrimitiveRoot p 6) {T : ℂ} (hT : ‖T‖ = 1) :
    ‖T - p ^ 2‖ ≤ ‖n77_o9_W 3 p T‖ := by
  obtain ⟨e3, -, ei, hp0⟩ := n77_o9_six hp
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by norm_num)
  have hfac : n77_o9_W 3 p T = (p * (T - p ^ 2)) * (1 - 2 * p * T) := by
    rw [(n77_o9_c145_one hp T).2.1, ei]
    linear_combination (1 - p * T) * (1 - 2 * p * T) * e3
  have h2 : 1 ≤ ‖1 - 2 * p * T‖ := by
    have := norm_sub_norm_le (2 * p * T) 1
    rw [norm_mul, norm_mul, hpn, hT, norm_one, norm_sub_rev] at this
    norm_num at this; linarith
  rw [hfac, norm_mul, norm_mul, hpn, one_mul]
  nlinarith [norm_nonneg (T - p ^ 2)]

/-- `|e^{2πin/M} − 1| ≥ 2 sin(π/M)` if `M ∤ n`. -/
lemma n77_o9_exp_sub_one_ge {n : ℤ} {M : ℕ} (hM : 0 < M) (hn : ¬ (M : ℤ) ∣ n) :
    2 * Real.sin (π / M) ≤ ‖cexp (2 * π * I * n / M) - 1‖ := by
  have hpi := Real.pi_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have e : 2 * π * I * n / M = I * ((2 * π * n / M : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set r := n % M with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have hrM : r < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
  have hr1 : r ≠ 0 := fun h ↦ hn (Int.dvd_of_emod_eq_zero h)
  have hn' : (n : ℝ) = r + M * ((n / M : ℤ) : ℝ) := by
    have := Int.emod_add_ediv_mul n M
    have h2 : (n : ℝ) = ((n % M + n / M * M : ℤ) : ℝ) := by rw [this]
    rw [h2, hr]; push_cast; ring
  have hs : 2 * π * n / M / 2 = π * r / M + (n / M : ℤ) * π := by
    rw [hn']; field_simp
  rw [hs, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have hrM' : (r : ℝ) ≤ M - 1 := by
    have : r ≤ M - 1 := by omega
    exact_mod_cast this
  have hx0 : π / M ≤ π * r / M := by
    rw [div_le_div_iff_of_pos_right hMr]; nlinarith
  have hx1 : π * r / M ≤ π - π / M := by
    rw [div_le_iff₀ hMr, sub_mul, div_mul_cancel₀ _ hMr.ne']; nlinarith
  have hpos : 0 ≤ Real.sin (π * r / M) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [div_pos hpi hMr])
  rw [abs_of_nonneg hpos]
  have hM2 : π / M ≤ π / 2 := by
    rcases Nat.lt_or_ge M 2 with h | h
    · exfalso; have : M = 1 := by omega
      subst this; omega
    · exact div_le_div_of_nonneg_left hpi.le two_pos (by exact_mod_cast h)
  rcases le_total (π * r / M) (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [div_pos hpi hMr]) h hx0
  · rw [← Real.sin_pi_sub (π * r / M)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [div_pos hpi hMr]) (by linarith)
      (by linarith)

end MockTheta.N77
