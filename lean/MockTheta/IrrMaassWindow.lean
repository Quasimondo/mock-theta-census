module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v239 Lemma P322 (b): the window divisor `g_M^{(0)}`, and the divisor degrees of Theorem 254

With `Q = X²`, `a = −Xˢ` (`s ∈ {3, 4}`):

* `Φ_{2p} ∣ 1 + X^{p(2t+1)}` (from `(X^p − 1) Φ_{2p} ∣ X^{2p} − 1`) and `Φ_{2p} ∣ 1 − X^{2k}` for
  `p ∣ k`; in `(−Xˢ; X²)_L` the factors divisible by `Φ_{2p}` (`p ≡ s mod 2`) form one residue class
  of indices mod `p`, so `L` consecutive factors contain `⌊L/p⌋` of them;
* hence `Φ_{2p}^{n₀(p)}`, `n₀(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 2)`, divides every `e_j` and `p_m`, and
  `g_M^{(0)}` divides `B_{M,M}` and `A_{M,M}`;
* `deg g_M^{(0)} = S(M) + Σ_{4 ≤ k ≤ 2M} S(⌊2M/k⌋)` with `S(y) = Σ_{p ≤ y, p ≡ s} φ(2p) ~ 2y²/π²`
  (for `s = 4`: `2 Σ_{e ≤ y even} φ(e)`), so `deg g_M^{(0)}/M² → (2/π²)(1 + 4 Σ_{k ≥ 4} k⁻²)
  = 4/3 − 80/(9π²)` (dominated convergence);
* `deg g_{M,M}/M² → 1 − 6/π²` for the odd divisor `g_{M,M}` of `IrrDegree2`
  (`deg = M² − Σ_{M < d ≤ 2M odd} φ(d)`).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real Function

namespace MockTheta.V239

/-! ### Cyclotomic divisibility of the factors -/

lemma cyc_two_mul_dvd_one_add {p n : ℕ} (hp : 0 < p) (h : ∃ t, n = p * (2 * t + 1)) :
    cyclotomic (2 * p) ℤ ∣ 1 + (X : ℤ[X]) ^ n := by
  obtain ⟨t, rfl⟩ := h
  have h1 : ((X : ℤ[X]) ^ p - 1) * cyclotomic (2 * p) ℤ ∣ X ^ (2 * p) - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.2 ⟨⟨2, by ring⟩, by omega⟩)
  have h2 : (X : ℤ[X]) ^ (2 * p) - 1 = (X ^ p - 1) * (X ^ p + 1) := by ring
  rw [h2] at h1
  have hne : (X : ℤ[X]) ^ p - 1 ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    simp at this; omega
  have h3 : cyclotomic (2 * p) ℤ ∣ X ^ p + 1 := (mul_dvd_mul_iff_left hne).1 h1
  have h4 : (X : ℤ[X]) ^ p + 1 ∣ (X ^ p) ^ (2 * t + 1) + 1 ^ (2 * t + 1) :=
    Odd.add_dvd_pow_add_pow _ _ (odd_two_mul_add_one t)
  rw [one_pow, ← pow_mul] at h4
  rw [add_comm]; exact h3.trans h4

lemma cyc_two_mul_dvd_one_sub {p k : ℕ} (h : p ∣ k) :
    cyclotomic (2 * p) ℤ ∣ 1 - ((X : ℤ[X]) ^ 2) ^ k := by
  rw [← pow_mul]; exact cyc_dvd_one_sub_pow (Nat.mul_dvd_mul_left 2 h)

/-- `c^{⌊L/p⌋} ∣ ∏_{i<L} f(a + i)` if `c ∣ f i` for every `i` in one residue class mod `p`. -/
lemma pow_dvd_prod_window {R : Type*} [CommRing R] {c : R} {p r : ℕ} (hp : 0 < p)
    (f : ℕ → R) (hf : ∀ i, i % p = r % p → c ∣ f i) :
    ∀ L a : ℕ, c ^ (L / p) ∣ ∏ i ∈ range L, f (a + i) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro a
    by_cases hL : L < p
    · rw [Nat.div_eq_of_lt hL, pow_zero]; exact one_dvd _
    obtain ⟨L', rfl⟩ : ∃ L', L = p + L' := ⟨L - p, by omega⟩
    rw [prod_range_add, Nat.add_div_left _ hp, pow_succ, mul_comm]
    refine mul_dvd_mul ?_ ?_
    · set i := (r % p + p - a % p) % p
      have hi : i < p := Nat.mod_lt _ hp
      refine (hf (a + i) ?_).trans (dvd_prod_of_mem (fun i ↦ f (a + i)) (mem_range.2 hi))
      have ha := Nat.mod_lt a hp
      have hr := Nat.mod_lt r hp
      change (a + (r % p + p - a % p) % p) % p = r % p
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show a % p + (r % p + p - a % p) = r % p + p by
        omega, Nat.add_mod_right, Nat.mod_mod]
    · have := ih L' (by omega) (a + p)
      simpa only [add_assoc] using this

lemma apoch_eq (s k n : ℕ) : apoch (-((X : ℤ[X]) ^ s)) (X ^ 2) k n =
    ∏ i ∈ range n, (1 + X ^ (s + 2 * (k + i))) := by
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [pow_add, pow_mul]; ring

/-- `Φ_{2p}^{⌊n/p⌋} ∣ (−Xˢ X^{2k}; X²)_n` for `p ≡ s (mod 2)`, `s ∈ {3, 4}`. -/
lemma cyc_pow_dvd_apoch {s p : ℕ} (hs : s = 3 ∨ s = 4) (hp : 0 < p) (hps : p % 2 = s % 2)
    (k n : ℕ) : cyclotomic (2 * p) ℤ ^ (n / p) ∣ apoch (-((X : ℤ[X]) ^ s)) (X ^ 2) k n := by
  rw [apoch_eq]
  rcases hs with rfl | rfl
  · -- `p` odd: `p ∣ 3 + 2i`
    refine pow_dvd_prod_window hp (fun i ↦ 1 + (X : ℤ[X]) ^ (3 + 2 * i)) (r := (3 * p - 3) / 2)
      (fun i hi ↦ cyc_two_mul_dvd_one_add hp ?_) n k
    have hmod : (2 * i + 3) % p = 0 := by
      have e : 2 * ((3 * p - 3) / 2) + 3 = 3 * p := by omega
      have h1 : (2 * i + 3) % p = (2 * ((3 * p - 3) / 2) + 3) % p := by
        rw [Nat.add_mod, Nat.mul_mod, hi, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h1, e, Nat.mul_mod_left]
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hodd : m % 2 = 1 := by
      rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
      · subst hu; exfalso
        have : 2 * i + 3 = 2 * (p * u) := by rw [hm]; ring
        omega
      · omega
    exact ⟨m / 2, by rw [show 2 * (m / 2) + 1 = m by omega, ← hm]; ring⟩
  · -- `p = 2e` even: `i + 2 ≡ e (mod p)`
    obtain ⟨e, rfl⟩ : ∃ e, p = 2 * e := ⟨p / 2, by omega⟩
    refine pow_dvd_prod_window hp (fun i ↦ 1 + (X : ℤ[X]) ^ (4 + 2 * i)) (r := 3 * e - 2)
      (fun i hi ↦ cyc_two_mul_dvd_one_add (by omega) ?_) n k
    have hmod : (i + 2) % (2 * e) = e := by
      have h1 : (i + 2) % (2 * e) = (3 * e - 2 + 2) % (2 * e) := by
        rw [Nat.add_mod, hi, ← Nat.add_mod]
      rw [h1, show 3 * e - 2 + 2 = e + 2 * e by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hd := Nat.div_add_mod (i + 2) (2 * e)
    rw [hmod] at hd
    refine ⟨(i + 2) / (2 * e), ?_⟩
    set w := (i + 2) / (2 * e)
    have : 4 + 2 * i = 2 * (2 * e * w + e) := by omega
    rw [this]; ring

lemma cyc_pow_dvd_poch2' {p : ℕ} (hp : 0 < p) (a n : ℕ) :
    cyclotomic (2 * p) ℤ ^ (n / p) ∣ poch ((X : ℤ[X]) ^ 2) a n :=
  pow_dvd_prod_window hp (fun i ↦ 1 - ((X : ℤ[X]) ^ 2) ^ i) (r := 0)
    (fun i hi ↦ cyc_two_mul_dvd_one_sub (Nat.dvd_of_mod_eq_zero (by simpa using hi))) n a

lemma div_add_div_add_one {a b p : ℕ} (hp : 0 < p) : (a + b) / p ≤ a / p + b / p + 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]
  have h1 := Nat.lt_mul_div_succ a hp
  have h2 := Nat.lt_mul_div_succ b hp
  nlinarith

/-! ### `Φ_{2p}^{n₀(p)}` divides `e_j` and `p_m` -/

lemma cyc_pow_dvd_eA {s M j p : ℕ} (hs : s = 3 ∨ s = 4) (hj : j ≤ M) (hp : 0 < p)
    (hps : p % 2 = s % 2) :
    cyclotomic (2 * p) ℤ ^ n0 M p ∣ eA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M j := by
  have hn : n0 M p ≤ j / p + (2 * M - j) / p := by
    have h1 := div_add_div_add_one (a := j) (b := 2 * M - j) hp
    rw [show j + (2 * M - j) = 2 * M by omega] at h1
    have h2 : M / p ≤ (2 * M - j) / p := Nat.div_le_div_right (by omega)
    unfold n0
    generalize j / p = A at *
    generalize (2 * M - j) / p = B at *
    generalize 2 * M / p = C at *
    generalize M / p = D at *
    omega
  refine (pow_dvd_pow _ hn).trans ?_
  rw [pow_add, eA, eP]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (cyc_pow_dvd_poch2' hp _ _) _)
    (cyc_pow_dvd_apoch hs hp hps _ _)

lemma cyc_pow_dvd_pA {s M m p : ℕ} (hs : s = 3 ∨ s = 4) (hm : m ≤ M) (hp : 0 < p)
    (hps : p % 2 = s % 2) :
    cyclotomic (2 * p) ℤ ^ n0 M p ∣ pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m := by
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hn : n0 M p ≤ j / p + (m - j) / p + (2 * M - m) / p := by
    have h1 := div_add_div_add_one (a := j) (b := m - j) hp
    have h2 := div_add_div_add_one (a := j + (m - j)) (b := 2 * M - m) hp
    rw [show j + (m - j) + (2 * M - m) = 2 * M by omega] at h2
    have h3 : M / p ≤ (2 * M - m) / p := Nat.div_le_div_right (by omega)
    unfold n0
    generalize j / p = A at *
    generalize (m - j) / p = B at *
    generalize (j + (m - j)) / p = A' at *
    generalize (2 * M - m) / p = B' at *
    generalize 2 * M / p = C at *
    generalize M / p = D at *
    omega
  refine (pow_dvd_pow _ hn).trans ?_
  rw [pow_add, pow_add, eP, qc]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (cyc_pow_dvd_poch2' hp _ _) _)
    (cyc_pow_dvd_poch2' hp _ _)) (cyc_pow_dvd_apoch hs hp hps _ _)

lemma g0_dvd_of {s M : ℕ} {P : ℤ[X]}
    (h : ∀ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), cyclotomic (2 * p) ℤ ^ n0 M p ∣ P) :
    g0 s M ∣ P := by
  have hcop : (↑((Icc 1 M).filter (fun p ↦ p % 2 = s % 2)) : Set ℕ).Pairwise
      (IsCoprime on fun p ↦ (cyclotomic (2 * p) ℤ ^ n0 M p).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat (by omega)).pow
  have hmon : (g0 s M).Monic :=
    monic_prod_of_monic _ _ fun p _ ↦ (cyclotomic.monic _ ℤ).pow _
  rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hmon, g0,
    Polynomial.map_prod]
  exact prod_dvd_of_coprime hcop fun p hp ↦ Polynomial.map_dvd _ (h p hp)

lemma g0_monic (s M : ℕ) : (g0 s M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma natDegree_g0 (s M : ℕ) : (g0 s M).natDegree =
    ∑ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), n0 M p * (2 * p).totient := by
  rw [g0, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

/-- **Lemma P322 (b)** of v239: the window divisor `g_M^{(0)}` divides every denominator
coefficient `e_j` (`j ≤ M`) of the Padé approximant at `Q = X²`, `a = −Xˢ`.

[formalises: v239 Lemma P322 (b)] -/
theorem g0_dvd_eA {s M j : ℕ} (hs : s = 3 ∨ s = 4) (hj : j ≤ M) :
    g0 s M ∣ eA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M j :=
  g0_dvd_of fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact cyc_pow_dvd_eA hs hj (mem_Icc.1 h1).1 h2

/-- **Lemma P322 (b)** of v239: the window divisor `g_M^{(0)}` divides every numerator
coefficient `p_m` (`m ≤ M`) of the Padé approximant at `Q = X²`, `a = −Xˢ`.

[formalises: v239 Lemma P322 (b)] -/
theorem g0_dvd_pA {s M m : ℕ} (hs : s = 3 ∨ s = 4) (hm : m ≤ M) :
    g0 s M ∣ pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m :=
  g0_dvd_of fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact cyc_pow_dvd_pA hs hm (mem_Icc.1 h1).1 h2

/-- **Lemma P322 (b)** of v239: the window divisor `g_M^{(0)}` divides `A_{M,M}` and `B_{M,M}`
in `ℤ[X]` (`Q = X²`, `a = −Xˢ`, `z_M = X^{2M+1}`).

[formalises: v239 Lemma P322 (b)]

Scope: the divisibility part; the coprimality with the odd divisor `g_M^{(1)}` is used in the
assembly (distinct cyclotomic polynomials are coprime over `ℚ`). -/
theorem g0_dvd_AA_BA {s M : ℕ} (hs : s = 3 ∨ s = 4) :
    g0 s M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M ∧
      g0 s M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M := by
  have ha : (X : ℤ[X]) ^ 2 * -(X ^ (s - 2)) = -(X ^ s) := by
    rcases hs with rfl | rfl <;> ring
  have hQ : ∀ z, g0 s M ∣ QA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun j hj ↦ dvd_mul_of_dvd_left
      (g0_dvd_eA hs (Nat.lt_succ_iff.1 (mem_range.1 hj))) _
  have hP : ∀ z, g0 s M ∣ PA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun m hm ↦ dvd_mul_of_dvd_left
      (g0_dvd_pA hs (Nat.lt_succ_iff.1 (mem_range.1 hm))) _
  rw [AA, BA, ha]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right (hP _) _) (dvd_mul_of_dvd_left (hQ _) _),
    dvd_mul_of_dvd_left (hQ _) _⟩

/-- `|log |g_M^{(0)}(x)|| ≤ 4M (1 + log M)`. -/
theorem abs_log_g0_le {x : ℝ} (hx : |x| ≤ 1 / 2) (s M : ℕ) :
    (g0 s M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((g0 s M).eval₂ (Int.castRingHom ℝ) x))| ≤ 4 * M * (1 + Real.log M) := by
  set S := (Icc 1 M).filter (fun p ↦ p % 2 = s % 2)
  have e : (g0 s M).eval₂ (Int.castRingHom ℝ) x =
      ∏ p ∈ S, ((cyclotomic (2 * p) ℝ).eval x) ^ n0 M p := by
    rw [eval₂_eq_eval_map, g0, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic, S]
  have hpos : ∀ p ∈ S, 0 < p := fun p hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1
  have hne : ∀ p ∈ S, (cyclotomic (2 * p) ℝ).eval x ≠ 0 := fun p hp ↦
    eval_cyc_ne_zero hx (by have := hpos p hp; omega)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hne p hp), ?_⟩
  rw [e, abs_prod, Real.log_prod fun p hp ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne p hp))]
  simp_rw [abs_pow, Real.log_pow]
  calc |∑ p ∈ S, ((n0 M p : ℕ) : ℝ) * Real.log (abs ((cyclotomic (2 * p) ℝ).eval x))|
      ≤ ∑ p ∈ S, ((n0 M p : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (by have := hpos p hp; omega)
    _ ≤ ∑ p ∈ Icc 1 M, 2 * (M : ℝ) * (p : ℝ)⁻¹ * 2 := by
        refine (sum_le_sum fun p hp ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦ by positivity)
        gcongr
        calc ((n0 M p : ℕ) : ℝ) ≤ ((2 * M / p : ℕ) : ℝ) := by
              have : M / p ≤ 2 * M / p := Nat.div_le_div_right (by omega)
              exact_mod_cast (show n0 M p ≤ 2 * M / p from max_le this (Nat.sub_le _ _))
          _ ≤ 2 * (M : ℝ) * (p : ℝ)⁻¹ := by
              rw [← div_eq_mul_inv]
              exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := p))
    _ = 4 * M * (harmonic M : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * M * (1 + Real.log M) := by
        gcongr; exact harmonic_le_one_add_log M

/-! ### The degree of the odd divisor `g_{M,M}` -/

lemma nd2_MM {M d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ M) : nd2 M M d = nuO d M := by
  unfold nd2
  refine min_eq_left ?_
  have hu : 1 ≤ M / d := (Nat.le_div_iff_mul_le h1).2 (by omega)
  have hl := Nat.lt_mul_div_succ M (show 0 < d by omega)
  have : (2 * M + d - 1) / (2 * d) < 2 * (M / d) + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : 2 * M + d - 1 < 2 * M + d := by omega
    nlinarith
  omega

lemma natDegree_gM2_MM (M : ℕ) :
    ((gM2 M M).natDegree : ℝ) = (M : ℝ) ^ 2 - (PhiO (2 * M) - PhiO M) := by
  have hall : ∑ d ∈ (Icc 1 (2 * M)).filter Odd, ((nuO d M * d.totient : ℕ) : ℝ) =
      (M : ℝ) ^ 2 := by exact_mod_cast sum_nuO_totient M
  rw [sum_odd_split _ (show M ≤ 2 * M by omega)] at hall
  have hhigh : ∑ d ∈ (Icc (M + 1) (2 * M)).filter Odd, ((nuO d M * d.totient : ℕ) : ℝ) =
      PhiO (2 * M) - PhiO M := by
    rw [PhiO, PhiO, sum_odd_split _ (show M ≤ 2 * M by omega), add_sub_cancel_left]
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdI, hodd⟩ := mem_filter.1 hd
    obtain ⟨a1, a2⟩ := mem_Icc.1 hdI
    rw [nuO_eq_one (M := M) (k := M) hodd (by omega) a2 (by omega)]; simp
  have hlow : ∑ d ∈ (Icc 1 M).filter Odd, ((nuO d M * d.totient : ℕ) : ℝ) =
      ∑ d ∈ (Icc 1 M).filter Odd, ((nd2 M M d * d.totient : ℕ) : ℝ) := by
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨a1, a2⟩ := mem_Icc.1 (mem_filter.1 hd).1
    rw [nd2_MM a1 a2]
  rw [natDegree_gM2, Nat.cast_sum]
  linarith

theorem tendsto_gM2M :
    Tendsto (fun M : ℕ ↦ ((gM2 M M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 - 6 / π ^ 2)) := by
  have h2 : ∀ M, |((2 * M : ℕ) : ℝ) - 2 * M| ≤ 0 := fun M ↦ by push_cast; simp
  have hid : ∀ M : ℕ, |((M : ℕ) : ℝ) - 1 * M| ≤ 0 := fun M ↦ by simp
  have t2 := tendsto_PhiO_comp _ 2 (tendsto_of_abs_le _ (by norm_num) h2)
    (tendsto_div_of_abs_le _ _ _ h2)
  have t1 := tendsto_PhiO_comp (fun M ↦ M) 1 (tendsto_of_abs_le _ (by norm_num) hid)
    (tendsto_div_of_abs_le _ _ _ hid)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (t2.sub t1)
  have e : (1 : ℝ) - (2 / π ^ 2 * 2 ^ 2 - 2 / π ^ 2 * 1 ^ 2) = 1 - 6 / π ^ 2 := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [natDegree_gM2_MM]
  field_simp

/-! ### The degree of the window divisor -/

/-- `S(y) = Σ_{p ≤ y, p ≡ s (mod 2)} φ(2p)`. -/
noncomputable def Sw (s y : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 y).filter (fun p ↦ p % 2 = s % 2), ((2 * p).totient : ℝ)

lemma Sw_zero (s : ℕ) : Sw s 0 = 0 := by simp [Sw]

lemma Sw_nonneg (s y : ℕ) : 0 ≤ Sw s y := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

lemma Sw_le (s y : ℕ) : Sw s y ≤ 2 * (y : ℝ) ^ 2 := by
  have h : ∀ p ∈ (Icc 1 y).filter (fun p ↦ p % 2 = s % 2), ((2 * p).totient : ℝ) ≤ 2 * y :=
    fun p hp ↦ by
      have := (Nat.totient_le (2 * p)).trans
        (show 2 * p ≤ 2 * y by have := (mem_Icc.1 (mem_filter.1 hp).1).2; omega)
      exact_mod_cast this
  calc Sw s y ≤ ∑ _p ∈ (Icc 1 y).filter (fun p ↦ p % 2 = s % 2), 2 * (y : ℝ) := sum_le_sum h
    _ ≤ ∑ _p ∈ Icc 1 y, 2 * (y : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = 2 * (y : ℝ) ^ 2 := by simp; ring

lemma Sw_three (y : ℕ) : Sw 3 y = PhiO y := by
  unfold Sw PhiO
  rw [show (Icc 1 y).filter (fun p ↦ p % 2 = 3 % 2) = (Icc 1 y).filter Odd by
    ext p; simp [Nat.odd_iff]]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [totient_two_mul_real, ite_eq_left (mem_filter.1 hp).2]; ring

lemma Sw_four (y : ℕ) : Sw 4 y = 2 * (PhiAll y - PhiO y) := by
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 y) Odd fun d ↦ (d.totient : ℝ)
  unfold Sw
  rw [show (Icc 1 y).filter (fun p ↦ p % 2 = 4 % 2) = (Icc 1 y).filter (fun p ↦ ¬ Odd p) by
    ext p; simp [Nat.odd_iff]]
  rw [show ∑ p ∈ (Icc 1 y).filter (fun p ↦ ¬ Odd p), ((2 * p).totient : ℝ) =
      2 * ∑ p ∈ (Icc 1 y).filter (fun p ↦ ¬ Odd p), (p.totient : ℝ) by
    rw [mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [totient_two_mul_real, ite_eq_right (mem_filter.1 hp).2]; ring]
  rw [PhiAll, PhiO, ← hsplit]; ring

lemma tendsto_Sw {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun y : ℕ ↦ Sw s y / (y : ℝ) ^ 2) atTop (𝓝 (2 / π ^ 2)) := by
  rcases hs with rfl | rfl
  · simpa only [Sw_three] using tendsto_PhiO
  · have hA : Tendsto (fun n : ℕ ↦ PhiAll n / (n : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) :=
      tendsto_sum_totient
    have := (hA.sub tendsto_PhiO).const_mul 2
    rw [show 2 * (3 / π ^ 2 - 2 / π ^ 2) = 2 / π ^ 2 by ring] at this
    refine this.congr fun y ↦ ?_
    rw [Sw_four]; ring

lemma tendsto_Sw_comp {s : ℕ} (hs : s = 3 ∨ s = 4) (f : ℕ → ℕ) (L : ℝ)
    (hf : Tendsto f atTop atTop) (hL : Tendsto (fun M : ℕ ↦ (f M : ℝ) / M) atTop (𝓝 L)) :
    Tendsto (fun M : ℕ ↦ Sw s (f M) / (M : ℝ) ^ 2) atTop (𝓝 (2 / π ^ 2 * L ^ 2)) := by
  refine (((tendsto_Sw hs).comp hf).mul (hL.pow 2)).congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with M h1 h2
  have : (f M : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have : (M : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  simp only [Function.comp]
  field_simp

/-- `n₀(p) = 1 + #{4 ≤ k ≤ 2M : p ≤ ⌊2M/k⌋}` for `1 ≤ p ≤ M`. -/
lemma n0_eq {M p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ M) :
    n0 M p = 1 + ((Icc 4 (2 * M)).filter (fun k ↦ p ≤ 2 * M / k)).card := by
  have hp : 0 < p := h1
  have hset : (Icc 4 (2 * M)).filter (fun k ↦ p ≤ 2 * M / k) = Icc 4 (2 * M / p) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk4, -⟩, hk⟩
      refine ⟨hk4, (Nat.le_div_iff_mul_le hp).2 ?_⟩
      have := (Nat.le_div_iff_mul_le (by omega)).1 hk
      linarith
    · rintro ⟨hk4, hk⟩
      have hkp := (Nat.le_div_iff_mul_le hp).1 hk
      refine ⟨⟨hk4, by nlinarith⟩, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩
  rw [hset, Nat.card_Icc]
  have hu : 1 ≤ M / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hv1 : 2 * (M / p) ≤ 2 * M / p :=
    (Nat.le_div_iff_mul_le hp).2 (by have := Nat.div_mul_le_self M p; linarith)
  have hv2 : 2 * M / p < 2 * (M / p) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have := Nat.lt_mul_div_succ M hp
    linarith
  unfold n0
  generalize M / p = u at *
  generalize 2 * M / p = v at *
  omega

lemma natDegree_g0_eq (s M : ℕ) : ((g0 s M).natDegree : ℝ) =
    Sw s M + ∑ k ∈ Icc 4 (2 * M), Sw s (2 * M / k) := by
  set S := (Icc 1 M).filter (fun p ↦ p % 2 = s % 2)
  have h1 : ((g0 s M).natDegree : ℝ) = ∑ p ∈ S, ((2 * p).totient : ℝ) +
      ∑ p ∈ S, ∑ k ∈ Icc 4 (2 * M), if p ≤ 2 * M / k then ((2 * p).totient : ℝ) else 0 := by
    rw [natDegree_g0, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨a1, a2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    rw [n0_eq a1 a2, ← sum_filter, sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [h1, sum_comm]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hk4 := (mem_Icc.1 hk).1
  rw [← sum_filter, Sw]
  congr 1
  ext p
  simp only [S, mem_filter, mem_Icc]
  have : 2 * M / k ≤ M := (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by nlinarith)
  constructor
  · rintro ⟨⟨⟨a, -⟩, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩
  · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨⟨a, by omega⟩, b⟩, c⟩

lemma hasSum_tail_zeta :
    HasSum (fun n : ℕ ↦ if 4 ≤ n then 1 / (n : ℝ) ^ 2 else 0) (π ^ 2 / 6 - 49 / 36) := by
  have h2 : HasSum (fun n : ℕ ↦ if n < 4 then 1 / (n : ℝ) ^ 2 else 0) (49 / 36) := by
    have : HasSum (fun n : ℕ ↦ if n < 4 then 1 / (n : ℝ) ^ 2 else 0)
        (∑ n ∈ range 4, if n < 4 then 1 / (n : ℝ) ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [ite_eq_right (by simpa using hn)]
    convert this using 1
    simp [sum_range_succ]; norm_num
  convert hasSum_zeta_two.sub h2 using 1
  ext n
  split_ifs <;> first | omega | ring

theorem tendsto_g0 {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ ((g0 s M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (4 / 3 - 80 / (9 * π ^ 2))) := by
  set F : ℕ → ℕ → ℝ := fun M k ↦ if 4 ≤ k then Sw s (2 * M / k) / (M : ℝ) ^ 2 else 0
  set f : ℕ → ℝ := fun k ↦ if 4 ≤ k then 2 / π ^ 2 * (2 / (k : ℝ)) ^ 2 else 0
  have hF : ∀ M, ∑ k ∈ Icc 4 (2 * M), Sw s (2 * M / k) / (M : ℝ) ^ 2 = ∑' k, F M k := by
    intro M
    rw [tsum_eq_sum (f := F M) (s := Icc 4 (2 * M)) fun k hk ↦ by
      simp only [F]
      split_ifs with h4
      · have : 2 * M / k = 0 := Nat.div_eq_of_lt (by simp [mem_Icc] at hk; omega)
        rw [this, Sw_zero, zero_div]
      · rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [F, ite_eq_left (mem_Icc.1 hk).1]
  have hlimk : ∀ k, Tendsto (fun M ↦ F M k) atTop (𝓝 (f k)) := by
    intro k
    simp only [F, f]
    split_ifs with h4
    · have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hb : ∀ M, |((2 * M / k : ℕ) : ℝ) - 2 / k * M| ≤ 1 := fun M ↦ by
        have e1 : ((2 * M / k : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / k := Nat.cast_div_le
        have e2 := Nat.lt_mul_div_succ (2 * M) (show 0 < k by omega)
        have e3 : ((2 * M : ℕ) : ℝ) < k * (((2 * M / k : ℕ) : ℝ) + 1) := by exact_mod_cast e2
        have e4 : ((2 * M : ℕ) : ℝ) / k < ((2 * M / k : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hk]; linarith
        push_cast at e1 e4
        rw [abs_le, show 2 / (k : ℝ) * M = 2 * M / k by ring]
        constructor <;> linarith
      exact tendsto_Sw_comp hs _ _ (tendsto_of_abs_le _ (by positivity) hb)
        (tendsto_div_of_abs_le _ _ _ hb)
    · exact tendsto_const_nhds
  have hsum : Summable fun k : ℕ ↦ 8 * ((k : ℝ) ^ 2)⁻¹ :=
    (summable_nat_pow_inv.2 (by norm_num)).mul_left 8
  have hbound : ∀ M k, ‖F M k‖ ≤ 8 * ((k : ℝ) ^ 2)⁻¹ := by
    intro M k
    simp only [F]
    split_ifs with h4
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hv : ((2 * M / k : ℕ) : ℝ) * k ≤ 2 * M := by
        exact_mod_cast Nat.div_mul_le_self (2 * M) k
      have hv0 : (0 : ℝ) ≤ ((2 * M / k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Sw_nonneg _ _) (by positivity)),
        div_le_iff₀ (by positivity)]
      have h1 := Sw_le s (2 * M / k)
      have h2 : (((2 * M / k : ℕ) : ℝ) * k) ^ 2 ≤ (2 * M) ^ 2 := by gcongr
      have h4 : 2 * ((2 * M / k : ℕ) : ℝ) ^ 2 ≤ 8 * ((k : ℝ) ^ 2)⁻¹ * (M : ℝ) ^ 2 := by
        rw [show 8 * ((k : ℝ) ^ 2)⁻¹ * (M : ℝ) ^ 2 = 8 * (M : ℝ) ^ 2 / k ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · simp
  have hT := tendsto_tsum_of_dominated_convergence hsum hlimk
    (Eventually.of_forall hbound)
  have hf : ∑' k, f k = 8 / π ^ 2 * (π ^ 2 / 6 - 49 / 36) := by
    have := hasSum_tail_zeta.mul_left (8 / π ^ 2)
    rw [← this.tsum_eq]
    congr 1; ext k
    simp only [f]; split_ifs <;> ring
  rw [hf] at hT
  have hS := tendsto_Sw_comp hs (fun M ↦ M) 1 tendsto_id (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp)
  have hlim := hS.add hT
  have e : 2 / π ^ 2 * 1 ^ 2 + 8 / π ^ 2 * (π ^ 2 / 6 - 49 / 36) = 4 / 3 - 80 / (9 * π ^ 2) := by
    have : π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hlim
  refine hlim.congr fun M ↦ ?_
  rw [natDegree_g0_eq, add_div, sum_div, hF]

end MockTheta.V239
