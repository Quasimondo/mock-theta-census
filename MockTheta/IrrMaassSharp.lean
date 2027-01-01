module

public import MockTheta.IrrMaassWindow
import Mathlib.Tactic

/-!
# v240 Lemma P324: the sharp window divisor `g_M^{(0,♯)}`

With `Q = X²`, `a = −Xˢ` (`s ∈ {3, 4}`), `p ≡ s (mod 2)`, `p ≤ M`:
`Φ_{2p}^{n₀^♯(p)}`, `n₀^♯(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 1)`, divides every `e_j` and `p_m`.

The half `⌊M/p⌋` is that of v239 Lemma P322 (b). For `⌊2M/p⌋ − 1`, in each summand
`ê_j (Q; Q)_{m−j} (aQ^{m−j}; Q)_{2M−m}` of `p_m` (and in `e_j`) we count:

* `v₁ = ⌊M/p⌋ − ⌊j/p⌋ − ⌊(M−j)/p⌋` factors `Φ_{2p}` in `[M; j]_{X²}`, from the exact
  `Φ_{2p}`-adic valuation of `(X²; X²)_n` in `ℚ[X]` (`X^n − 1` is squarefree);
* `v₂ = ⌊(M+1)/p⌋ − ⌊(M+1−j)/p⌋` in `(Q^{M+2−j}; Q)_j`;
* `(Q; Q)_{m−j}` and the window `(aQ^{m−j}; Q)_{2M−m}` together give at least
  `⌊(2M − j + p − c)/p⌋ − 1`, where `Φ_{2p} ∣ 1 + X^{s+2i}` iff `p ∣ i + (p − c) + 1`;

and `v₁ + v₂ + ⌊(2M − j + p − c)/p⌋ ≥ ⌊2M/p⌋` (reduction mod `p`).
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

/-! ### Counting in intervals -/

/-- `c^{#{i ∈ [a, a+L) : p ∣ i + e + 1}}` divides `∏_{i<L} f(a + i)` if `c ∣ f i` whenever
`p ∣ i + e + 1`. -/
lemma sh_window {R : Type*} [CommRing R] {c : R} {p e : ℕ} (f : ℕ → R)
    (hf : ∀ i, p ∣ i + e + 1 → c ∣ f i) :
    ∀ L a : ℕ, c ^ ((a + L + e) / p - (a + e) / p) ∣ ∏ i ∈ range L, f (a + i) := by
  intro L a
  induction L with
  | zero => simp
  | succ L ih =>
    have hmono : (a + e) / p ≤ (a + L + e) / p := Nat.div_le_div_right (by omega)
    rw [prod_range_succ, show a + (L + 1) + e = (a + L + e) + 1 by omega, Nat.succ_div]
    split_ifs with h
    · rw [show (a + L + e) / p + 1 - (a + e) / p = ((a + L + e) / p - (a + e) / p) + 1 by
        omega, pow_succ]
      exact mul_dvd_mul ih (hf _ (by simpa only [add_assoc] using h))
    · rw [add_zero]; exact dvd_mul_of_dvd_left ih _

/-- `c = 1 + ρ`, where `Φ_{2p} ∣ 1 + X^{s+2i}` iff `i ≡ ρ (mod p)`. -/
def sh_c (s p : ℕ) : ℕ :=
  if s = 3 then (if p = 1 then 1 else (p - 1) / 2) else (if p = 2 then 2 else p / 2 - 1)

lemma sh_c_props {s p : ℕ} (hs : s = 3 ∨ s = 4) (hp : 0 < p) (hps : p % 2 = s % 2) :
    1 ≤ sh_c s p ∧ sh_c s p ≤ p ∧ (2 * sh_c s p + 1 ≤ p ∨ (p ≤ 2 ∧ sh_c s p = p)) := by
  rcases hs with rfl | rfl <;> unfold sh_c <;> split_ifs <;> omega

lemma sh_cyc_dvd_window {s p i : ℕ} (hs : s = 3 ∨ s = 4) (hp : 0 < p) (hps : p % 2 = s % 2)
    (h : p ∣ i + (p - sh_c s p) + 1) :
    cyclotomic (2 * p) ℤ ∣ 1 + (X : ℤ[X]) ^ (s + 2 * i) := by
  refine cyc_two_mul_dvd_one_add hp ?_
  obtain ⟨k, hk⟩ := h
  rcases hs with rfl | rfl
  · by_cases hp1 : p = 1
    · subst hp1
      exact ⟨i + 1, by ring⟩
    · obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩
      have hc : sh_c 3 (2 * u + 1) = u := by unfold sh_c; split_ifs <;> omega
      rw [hc, show 2 * u + 1 - u = u + 1 by omega] at hk
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk; omega
        · omega⟩
      exact ⟨t, by nlinarith [hk]⟩
  · obtain ⟨w, rfl⟩ : ∃ w, p = 2 * w := ⟨p / 2, by omega⟩
    by_cases hw : w = 1
    · subst hw
      have hc : sh_c 4 (2 * 1) = 2 := by unfold sh_c; simp
      rw [hc] at hk
      exact ⟨k, by omega⟩
    · have hc : sh_c 4 (2 * w) = w - 1 := by unfold sh_c; split_ifs <;> omega
      rw [hc, show 2 * w - (w - 1) = w + 1 by omega] at hk
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk; omega
        · omega⟩
      exact ⟨t, by nlinarith [hk]⟩

/-- `Φ_{2p}^{#}` divides the window `(−Xˢ X^{2k}; X²)_n`, counted exactly. -/
lemma sh_cyc_pow_dvd_apoch {s p : ℕ} (hs : s = 3 ∨ s = 4) (hp : 0 < p) (hps : p % 2 = s % 2)
    (k n : ℕ) :
    cyclotomic (2 * p) ℤ ^ ((k + n + (p - sh_c s p)) / p - (k + (p - sh_c s p)) / p) ∣
      apoch (-((X : ℤ[X]) ^ s)) (X ^ 2) k n := by
  rw [apoch_eq]
  exact sh_window (fun i ↦ 1 + (X : ℤ[X]) ^ (s + 2 * i))
    (fun i hi ↦ sh_cyc_dvd_window hs hp hps hi) n k

/-- `Φ_{2p}^{⌊(M+1)/p⌋ − ⌊(M+1−j)/p⌋} ∣ (Q^{M+2−j}; Q)_j`. -/
lemma sh_cyc_pow_dvd_poch {p : ℕ} (hp : 0 < p) {M j : ℕ} (hj : j ≤ M) :
    cyclotomic (2 * p) ℤ ^ ((M + 1) / p - (M + 1 - j) / p) ∣
      poch ((X : ℤ[X]) ^ 2) (M + 2 - j) j := by
  have h := sh_window (c := cyclotomic (2 * p) ℤ) (p := p) (e := p - 1)
    (fun k ↦ 1 - ((X : ℤ[X]) ^ 2) ^ k)
    (fun i hi ↦ cyc_two_mul_dvd_one_sub (by
      rw [show i + (p - 1) + 1 = i + p by omega] at hi
      exact (Nat.dvd_add_self_right).1 hi)) j (M + 2 - j)
  rw [show M + 2 - j + j + (p - 1) = (M + 1) + p by omega,
    show M + 2 - j + (p - 1) = (M + 1 - j) + p by omega, Nat.add_div_right _ hp,
    Nat.add_div_right _ hp, Nat.add_sub_add_right] at h
  exact h

/-! ### The `Φ_{2p}`-adic valuation of `[M; j]_{X²}` -/

lemma sh_not_dvd {p k : ℕ} (hp : 0 < p) (hk : ¬ p ∣ k) :
    ¬ cyclotomic (2 * p) ℚ ∣ 1 - ((X : ℚ[X]) ^ 2) ^ k := by
  intro h
  have hd0 : 2 * p ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp (2 * p) hd0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ))
  have hroot : (cyclotomic (2 * p) ℂ).IsRoot ζ := hζ.isRoot_cyclotomic (by omega)
  have h' := Polynomial.map_dvd (algebraMap ℚ ℂ) h
  rw [map_cyclotomic] at h'
  obtain ⟨r, hr⟩ := h'
  have h1 : (1 - (ζ ^ 2) ^ k : ℂ) = 0 := by
    have := congrArg (eval ζ) hr
    rw [eval_mul, hroot.eq_zero, zero_mul] at this
    simpa using this
  have h2 : ζ ^ (2 * k) = 1 := by rw [pow_mul]; linear_combination -h1
  exact hk (Nat.dvd_of_mul_dvd_mul_left (by norm_num) ((hζ.pow_eq_one_iff_dvd _).1 h2))

lemma sh_emult_factor {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    emultiplicity (cyclotomic (2 * p) ℚ) (1 - ((X : ℚ[X]) ^ 2) ^ k) =
      if p ∣ k then 1 else 0 := by
  have hφ : Prime (cyclotomic (2 * p) ℚ) := (cyclotomic.irreducible_rat (by omega)).prime
  split_ifs with h
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by simp, emultiplicity_eq_coe]
    refine ⟨?_, ?_⟩
    · have := Polynomial.map_dvd (Int.castRingHom ℚ) (cyc_two_mul_dvd_one_sub (p := p) h)
      simpa [map_cyclotomic] using this
    · intro h2
      have hsep : (X ^ (2 * k) - C (1 : ℚ)).Separable :=
        separable_X_pow_sub_C (1 : ℚ) (by positivity) one_ne_zero
      have hsq := hsep.squarefree
      have h3 : cyclotomic (2 * p) ℚ * cyclotomic (2 * p) ℚ ∣ X ^ (2 * k) - C (1 : ℚ) := by
        rw [← pow_two, show X ^ (2 * k) - C (1 : ℚ) = -(1 - ((X : ℚ[X]) ^ 2) ^ k) by
          rw [← pow_mul]; simp]
        exact (dvd_neg).2 h2
      exact hφ.not_isUnit (hsq _ h3)
  · exact emultiplicity_eq_zero.2 (sh_not_dvd hp h)

lemma sh_emult_qc {p : ℕ} (hp : 0 < p) :
    ∀ n, emultiplicity (cyclotomic (2 * p) ℚ) (qc ((X : ℚ[X]) ^ 2) n) = ((n / p : ℕ) : ℕ∞)
  | 0 => by
    have hφ : Prime (cyclotomic (2 * p) ℚ) := (cyclotomic.irreducible_rat (by omega)).prime
    simp [qc, poch, emultiplicity_eq_zero.2 hφ.not_dvd_one]
  | n + 1 => by
    have hφ : Prime (cyclotomic (2 * p) ℚ) := (cyclotomic.irreducible_rat (by omega)).prime
    rw [qc_succ, emultiplicity_mul hφ, sh_emult_qc hp n, sh_emult_factor hp (by omega),
      Nat.succ_div]
    split_ifs <;> simp

/-- `Φ_{2p}^{⌊M/p⌋ − ⌊j/p⌋ − ⌊(M−j)/p⌋} ∣ [M; j]_{X²}`. -/
lemma sh_cyc_pow_dvd_qbin {p : ℕ} (hp : 0 < p) {M j : ℕ} (hj : j ≤ M) :
    cyclotomic (2 * p) ℤ ^ (M / p - j / p - (M - j) / p) ∣ qbin ((X : ℤ[X]) ^ 2) M j := by
  have hφ : Prime (cyclotomic (2 * p) ℚ) := (cyclotomic.irreducible_rat (by omega)).prime
  have h := congrArg (emultiplicity (cyclotomic (2 * p) ℚ)) (qbin_mul_qc ((X : ℚ[X]) ^ 2) M j hj)
  rw [emultiplicity_mul hφ, emultiplicity_mul hφ, sh_emult_qc hp, sh_emult_qc hp,
    sh_emult_qc hp] at h
  have hle : ((M / p - j / p - (M - j) / p : ℕ) : ℕ∞) ≤
      emultiplicity (cyclotomic (2 * p) ℚ) (qbin ((X : ℚ[X]) ^ 2) M j) := by
    generalize emultiplicity (cyclotomic (2 * p) ℚ) (qbin ((X : ℚ[X]) ^ 2) M j) = x at h
    induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe v =>
      norm_cast at h ⊢
      omega
  have hd := pow_dvd_of_le_emultiplicity hle
  have hmon : (cyclotomic (2 * p) ℤ ^ (M / p - j / p - (M - j) / p)).Monic :=
    (cyclotomic.monic _ ℤ).pow _
  rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hmon, Polynomial.map_pow,
    map_cyclotomic]
  have e := map_qbin (mapRingHom (Int.castRingHom ℚ)) ((X : ℤ[X]) ^ 2) M j
  simp only [coe_mapRingHom, Polynomial.map_pow, map_X] at e
  rw [e]
  exact hd

/-! ### Arithmetic -/

lemma sh_small {r P : ℤ} (hP : 0 < P) (h1 : -2 * P ≤ r) (h2 : r < 2 * P) :
    (r / P = -2 ∧ r < -P) ∨ (r / P = -1 ∧ -P ≤ r ∧ r < 0) ∨ (r / P = 0 ∧ 0 ≤ r ∧ r < P) ∨
      (r / P = 1 ∧ P ≤ r) := by
  have i1 := Int.le_ediv_iff_mul_le (a := -1) (b := r) hP
  have i2 := Int.le_ediv_iff_mul_le (a := 0) (b := r) hP
  have i3 := Int.le_ediv_iff_mul_le (a := 1) (b := r) hP
  have i4 := Int.le_ediv_iff_mul_le (a := -2) (b := r) hP
  have i5 := Int.ediv_lt_iff_lt_mul (a := r) (b := 2) hP
  generalize r / P = f at *
  omega

/-- `⌊2M/p⌋ ≤ v₁ + v₂ + ⌊(2M − j + p − c)/p⌋`. -/
lemma sh_arith {M j p c : ℕ} (hp : 0 < p) (hj : j ≤ M) (hc : c ≤ p)
    (hcp : 2 * c + 1 ≤ p ∨ (p ≤ 2 ∧ c = p)) :
    2 * M / p ≤ (M / p - j / p - (M - j) / p) + ((M + 1) / p - (M + 1 - j) / p) +
      (2 * M - j + (p - c)) / p := by
  have h1 : j / p + (M - j) / p ≤ M / p := by
    have := Nat.div_add_div_le_add_div (x := j) (y := M - j) (z := p)
    rwa [show j + (M - j) = M by omega] at this
  have h2 : (M + 1 - j) / p ≤ (M + 1) / p := Nat.div_le_div_right (by omega)
  suffices h : 2 * M / p + j / p + (M - j) / p + (M + 1 - j) / p ≤
      M / p + (M + 1) / p + (2 * M - j + (p - c)) / p by omega
  zify
  rw [Nat.cast_sub hj, Nat.cast_sub (show j ≤ M + 1 by omega),
    Nat.cast_sub (show j ≤ 2 * M by omega), Nat.cast_sub hc]
  push_cast
  have hC0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hP : (0 : ℤ) < p := by exact_mod_cast hp
  have hP0 : (p : ℤ) ≠ 0 := hP.ne'
  have hcp' : 2 * (c : ℤ) + 1 ≤ p ∨ ((p : ℤ) ≤ 2 ∧ (c : ℤ) = p) := by
    rcases hcp with h | h
    · left; exact_mod_cast h
    · right; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hc' : (c : ℤ) ≤ p := by exact_mod_cast hc
  generalize (p : ℤ) = P at *
  generalize (c : ℤ) = C at *
  generalize (M : ℤ) = A
  generalize (j : ℤ) = J
  obtain ⟨a, x, hx0, hxp, rfl⟩ : ∃ a x, 0 ≤ x ∧ x < P ∧ A = P * a + x :=
    ⟨A / P, A % P, Int.emod_nonneg _ hP0, Int.emod_lt_of_pos _ hP, (Int.mul_ediv_add_emod A P).symm⟩
  obtain ⟨b, y, hy0, hyp, rfl⟩ : ∃ b y, 0 ≤ y ∧ y < P ∧ J = P * b + y :=
    ⟨J / P, J % P, Int.emod_nonneg _ hP0, Int.emod_lt_of_pos _ hP, (Int.mul_ediv_add_emod J P).symm⟩
  rw [show 2 * (P * a + x) = P * (2 * a) + 2 * x by ring,
    show P * a + x - (P * b + y) = P * (a - b) + (x - y) by ring,
    show P * a + x + 1 - (P * b + y) = P * (a - b) + (x + 1 - y) by ring,
    show P * a + x + 1 = P * a + (x + 1) by ring,
    show P * (2 * a) + 2 * x - (P * b + y) + (P - C) = P * (2 * a - b + 1) + (2 * x - y - C) by
      ring]
  simp only [Int.mul_add_ediv_left _ _ hP0]
  have s1 := sh_small (r := 2 * x) hP (by omega) (by omega)
  have s2 := sh_small (r := y) hP (by omega) (by omega)
  have s3 := sh_small (r := x - y) hP (by omega) (by omega)
  have s4 := sh_small (r := x + 1 - y) hP (by omega) (by omega)
  have s5 := sh_small (r := x) hP (by omega) (by omega)
  have s6 := sh_small (r := x + 1) hP (by omega) (by omega)
  have s7 := sh_small (r := 2 * x - y - C) hP (by omega) (by omega)
  generalize 2 * x / P = f1 at *
  generalize y / P = f2 at *
  generalize (x - y) / P = f3 at *
  generalize (x + 1 - y) / P = f4 at *
  generalize x / P = f5 at *
  generalize (x + 1) / P = f6 at *
  generalize (2 * x - y - C) / P = f7 at *
  omega

/-! ### `Φ_{2p}^{n₀^♯(p)}` divides `e_j` and `p_m` -/

lemma sh_cyc_pow_dvd_eA {s M j p : ℕ} (hs : s = 3 ∨ s = 4) (hj : j ≤ M) (hp : 0 < p)
    (hps : p % 2 = s % 2) :
    cyclotomic (2 * p) ℤ ^ n0s M p ∣ eA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M j := by
  obtain ⟨hc1, hcp, hcc⟩ := sh_c_props hs hp hps
  rcases max_choice (M / p) (2 * M / p - 1) with h | h
  · rw [n0s, h]
    refine (pow_dvd_pow _ (le_max_left _ _ : M / p ≤ n0 M p)).trans ?_
    exact cyc_pow_dvd_eA hs hj hp hps
  · rw [n0s, h]
    set c := sh_c s p
    have hw := sh_cyc_pow_dvd_apoch hs hp hps 0 (2 * M - j)
    rw [zero_add, zero_add, Nat.div_eq_of_lt (show p - c < p by omega), Nat.sub_zero] at hw
    have ha := sh_arith (M := M) (j := j) hp hj hcp hcc
    refine (pow_dvd_pow _ ((Nat.sub_le _ 1).trans ha)).trans ?_
    rw [pow_add, pow_add, eA, eP]
    exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (sh_cyc_pow_dvd_qbin hp hj) _)
      (sh_cyc_pow_dvd_poch hp hj)) hw

lemma sh_cyc_pow_dvd_pA {s M m p : ℕ} (hs : s = 3 ∨ s = 4) (hm : m ≤ M) (hp : 0 < p)
    (hps : p % 2 = s % 2) :
    cyclotomic (2 * p) ℤ ^ n0s M p ∣ pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m := by
  obtain ⟨hc1, hcp, hcc⟩ := sh_c_props hs hp hps
  rcases max_choice (M / p) (2 * M / p - 1) with h | h
  · rw [n0s, h]
    refine (pow_dvd_pow _ (le_max_left _ _ : M / p ≤ n0 M p)).trans ?_
    exact cyc_pow_dvd_pA hs hm hp hps
  · rw [n0s, h]
    refine dvd_sum fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    set c := sh_c s p
    have hw := sh_cyc_pow_dvd_apoch hs hp hps (m - j) (2 * M - m)
    rw [show m - j + (2 * M - m) + (p - c) = 2 * M - j + (p - c) by omega] at hw
    have ha := sh_arith (M := M) (j := j) hp (by omega) hcp hcc
    have h3 : (m - j + (p - c)) / p ≤ (m - j) / p + 1 := by
      rw [← Nat.add_div_right _ hp]; exact Nat.div_le_div_right (by omega)
    have h4 : (m - j + (p - c)) / p ≤ (2 * M - j + (p - c)) / p := Nat.div_le_div_right (by omega)
    have hle : 2 * M / p - 1 ≤ (M / p - j / p - (M - j) / p) +
        ((M + 1) / p - (M + 1 - j) / p) + (m - j) / p +
        ((2 * M - j + (p - c)) / p - (m - j + (p - c)) / p) := by
      generalize 2 * M / p = A at *
      generalize (M / p - j / p - (M - j) / p) = B at *
      generalize ((M + 1) / p - (M + 1 - j) / p) = D at *
      generalize (m - j) / p = E at *
      generalize (2 * M - j + (p - c)) / p = F at *
      generalize (m - j + (p - c)) / p = G at *
      omega
    refine (pow_dvd_pow _ hle).trans ?_
    rw [pow_add, pow_add, pow_add, eP, qc]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (dvd_mul_of_dvd_right (sh_cyc_pow_dvd_qbin hp (by omega)) _)
      (sh_cyc_pow_dvd_poch hp (by omega))) (cyc_pow_dvd_poch2' hp _ _)) hw

lemma sh_g0s_dvd_of {s M : ℕ} {P : ℤ[X]}
    (h : ∀ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), cyclotomic (2 * p) ℤ ^ n0s M p ∣ P) :
    g0s s M ∣ P := by
  have hcop : (↑((Icc 1 M).filter (fun p ↦ p % 2 = s % 2)) : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun p ↦ (cyclotomic (2 * p) ℤ ^ n0s M p).map
        (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat (by omega)).pow
  have hmon : (g0s s M).Monic :=
    monic_prod_of_monic _ _ fun p _ ↦ (cyclotomic.monic _ ℤ).pow _
  rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hmon, g0s,
    Polynomial.map_prod]
  exact prod_dvd_of_coprime hcop fun p hp ↦ Polynomial.map_dvd _ (h p hp)

/-- **Lemma P324** of v240: the sharp window divisor `g_M^{(0,♯)}` divides every denominator
coefficient `e_j` (`j ≤ M`) of the Padé approximant at `Q = X²`, `a = −Xˢ`.

[formalises: v240 Lemma P324] -/
theorem g0s_dvd_eA {s M j : ℕ} (hs : s = 3 ∨ s = 4) (hj : j ≤ M) :
    g0s s M ∣ eA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M j :=
  sh_g0s_dvd_of fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact sh_cyc_pow_dvd_eA hs hj (mem_Icc.1 h1).1 h2

/-- **Lemma P324** of v240: the sharp window divisor `g_M^{(0,♯)}` divides every numerator
coefficient `p_m` (`m ≤ M`) of the Padé approximant at `Q = X²`, `a = −Xˢ`.

[formalises: v240 Lemma P324] -/
theorem g0s_dvd_pA {s M m : ℕ} (hs : s = 3 ∨ s = 4) (hm : m ≤ M) :
    g0s s M ∣ pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m :=
  sh_g0s_dvd_of fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact sh_cyc_pow_dvd_pA hs hm (mem_Icc.1 h1).1 h2

/-- `g_M^{(0,♯)}` divides `A_{M,M}` and `B_{M,M}` (v240 Lemma P324). -/
theorem g0s_dvd_AA_BA {s M : ℕ} (hs : s = 3 ∨ s = 4) :
    g0s s M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M ∧
      g0s s M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M := by
  have ha : (X : ℤ[X]) ^ 2 * -(X ^ (s - 2)) = -(X ^ s) := by
    rcases hs with rfl | rfl <;> ring
  have hQ : ∀ z, g0s s M ∣ QA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun j hj ↦ dvd_mul_of_dvd_left
      (g0s_dvd_eA hs (Nat.lt_succ_iff.1 (mem_range.1 hj))) _
  have hP : ∀ z, g0s s M ∣ PA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M z := fun z ↦
    dvd_sum fun m hm ↦ dvd_mul_of_dvd_left
      (g0s_dvd_pA hs (Nat.lt_succ_iff.1 (mem_range.1 hm))) _
  rw [AA, BA, ha]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right (hP _) _) (dvd_mul_of_dvd_left (hQ _) _),
    dvd_mul_of_dvd_left (hQ _) _⟩

end MockTheta.V239
