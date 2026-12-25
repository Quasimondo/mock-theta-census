module

public import MockTheta.N25LChar
import Mathlib.Tactic

/-!
# Sums over the ideals of norm `D` of `ℤ[√15]`: recursion, multiplicativity, local factors

For a function `f` on the ideals of `ℤ[√15]` that is multiplicative on the ideals of norm prime
to `30` with `f(1) = 1` (`n25_lMult f`; the examples are `χ` and the constant `1`), let
`S_f(D) = Σ_{N(𝔞) = D} f(𝔞)` (`n25_lSf f D`; `n25_lF D` is the finite set of ideals of norm
`D`). As in `QSeries.Arithmetic.SqrtFifteen.rI_split` (inclusion–exclusion over the ideals in
`𝔭` and in `𝔭̄`):

* `n25_l_split_rec`: for a split prime `p ∤ 30`, `(p) = 𝔭𝔭̄`, and `M` prime to `30`,
  `S_f(pM) = (f(𝔭) + f(𝔭̄))S_f(M) − f(𝔭)f(𝔭̄)S_f(M/p)` (the last term only if `p ∣ M`);
* `n25_l_inert_rec`: for an inert prime `p`, `S_f(pM) = f((p))S_f(M/p)` if `p ∣ M`, else `0`;
* `n25_l_Sf_pow_mul`, `n25_l_Sf_mul`: `S_f(mn) = S_f(m)S_f(n)` for coprime `m`, `n` prime to `30`;
  `n25_l_Sf_prod`: `S_f(D) = ∏_{p^e ‖ D} S_f(p^e)`;
* the local factors: `n25_l_Sf_pow_eq` (split, `f(𝔭̄) = f(𝔭) = t`: `S_f(p^e) = (e + 1)t^e`),
  `n25_l_Sf_pow_np` (split, `f(𝔭̄) = −f(𝔭) = −t`: `S_f(p^e) = 0` for odd `e`, `(t²)^{e/2}` for
  even `e`), `n25_l_Sf_pow_inert` (`S_f(p^e) = 0` for odd `e`, `f((p))^{e/2}` for even `e`).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Ideal Finset

/-- The ideals of `ℤ[√15]` of norm `D`, as a finite set. -/
def n25_lF (D : ℕ) : Finset (Ideal ZSqrt15) := (finite_absNorm D).toFinset

lemma n25_l_mem_F {D : ℕ} {I : Ideal ZSqrt15} : I ∈ n25_lF D ↔ absNorm I = D := by
  rw [n25_lF, Set.Finite.mem_toFinset]; rfl

/-- `S_f(D) = Σ_{N(𝔞) = D} f(𝔞)`. -/
def n25_lSf (f : Ideal ZSqrt15 → ℂ) (D : ℕ) : ℂ := ∑ I ∈ n25_lF D, f I

/-- `f(1) = 1`, and `f(IJ) = f(I)f(J)` for ideals of norm prime to `30`. -/
def n25_lMult (f : Ideal ZSqrt15 → ℂ) : Prop :=
  f ⊤ = 1 ∧ ∀ I J : Ideal ZSqrt15, Nat.Coprime (absNorm I) 30 → Nat.Coprime (absNorm J) 30 →
    f (I * J) = f I * f J

lemma n25_l_mult_χ : n25_lMult n25_lχ := ⟨n25_lχ_top, fun _ _ ↦ n25_lχ_mul⟩

lemma n25_l_mult_one : n25_lMult fun _ ↦ 1 := ⟨rfl, fun _ _ _ _ ↦ (one_mul 1).symm⟩

lemma n25_l_F_one : n25_lF 1 = {⊤} := by
  ext I
  rw [n25_l_mem_F, mem_singleton, absNorm_eq_one_iff]

lemma n25_l_Sf_one {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) : n25_lSf f 1 = 1 := by
  rw [n25_lSf, n25_l_F_one, sum_singleton, hf.1]

/-- `S_1(D)` is the number of ideals of norm `D`. -/
lemma n25_l_Sf_one_eq_rI (D : ℕ) : n25_lSf (fun _ ↦ 1) D = rI D := by
  rw [n25_lSf, sum_const, nsmul_eq_mul, mul_one, rI,
    Set.ncard_eq_toFinset_card _ (finite_absNorm D)]
  rfl

open Classical in
/-- The ideals of norm `K` inside `Q ≠ 0` are the `QJ` with `N(J) = K/N(Q)`. -/
lemma n25_l_sum_le (f : Ideal ZSqrt15 → ℂ) {Q : Ideal ZSqrt15} (hQ : Q ≠ ⊥) (K : ℕ) :
    ∑ I ∈ (n25_lF K).filter (· ≤ Q), f I =
      if absNorm Q ∣ K then ∑ J ∈ n25_lF (K / absNorm Q), f (Q * J) else 0 := by
  have hq : 0 < absNorm Q := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hQ)
  split_ifs with h
  · obtain ⟨L, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hq,
      ← sum_image (s := n25_lF L) (g := fun J ↦ Q * J)
        (fun a _ b _ hab ↦ mul_right_injective₀ hQ hab)]
    congr 1
    ext I
    simp only [mem_filter, mem_image, n25_l_mem_F]
    constructor
    · rintro ⟨hK, hle⟩
      obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.2 hle
      rw [map_mul] at hK
      exact ⟨J, Nat.eq_of_mul_eq_mul_left hq hK, rfl⟩
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨by rw [map_mul, hJ], Ideal.mul_le_left⟩
  · refine sum_eq_zero fun I hI ↦ ?_
    rw [mem_filter, n25_l_mem_F] at hI
    obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.2 hI.2
    rw [map_mul] at hI
    exact absurd ⟨_, hI.1.symm⟩ h

lemma n25_l_natCast_ne_bot {p : ℕ} (hp : p.Prime) : span {(p : ZSqrt15)} ≠ ⊥ := by
  rw [Ne, span_singleton_eq_bot]
  intro h0
  have := congrArg QuadraticAlgebra.re h0
  simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at this
  exact hp.ne_zero (by exact_mod_cast this)

open Classical in
/-- The sum over the ideals of norm `pM` inside `(p)`. -/
lemma n25_l_sum_le_natCast {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) {M : ℕ} (hM : Nat.Coprime M 30) :
    ∑ I ∈ (n25_lF (p * M)).filter (· ≤ span {(p : ZSqrt15)}), f I =
      f (span {(p : ZSqrt15)}) * (if p ∣ M then n25_lSf f (M / p) else 0) := by
  rw [n25_l_sum_le f (n25_l_natCast_ne_bot hp), absNorm_span_natCast]
  have hp0 := hp.pos
  by_cases hd : p ∣ M
  · obtain ⟨L, rfl⟩ := hd
    rw [ite_eq_left ⟨L, by ring⟩, ite_eq_left (dvd_mul_right _ _),
      show p * (p * L) / p ^ 2 = L by
        rw [← mul_assoc, ← sq, Nat.mul_div_cancel_left _ (by positivity)],
      Nat.mul_div_cancel_left _ hp0, n25_lSf, mul_sum]
    refine sum_congr rfl fun J hJ ↦ hf.2 _ _ ?_ ?_
    · rw [absNorm_span_natCast]; exact Nat.Coprime.pow_left 2 hp30
    · rw [n25_l_mem_F.1 hJ]; exact Nat.Coprime.coprime_mul_left hM
  · rw [ite_eq_right (fun h ↦ hd ?_), ite_eq_right hd, mul_zero]
    rw [sq] at h
    exact (Nat.mul_dvd_mul_iff_left hp0).1 h

open Classical in
/-- The sum over the ideals of norm `pM` inside an ideal `Q` of norm `p`. -/
lemma n25_l_sum_le_prime {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) {M : ℕ} (hM : Nat.Coprime M 30) {Q : Ideal ZSqrt15}
    (hQ : absNorm Q = p) :
    ∑ I ∈ (n25_lF (p * M)).filter (· ≤ Q), f I = f Q * n25_lSf f M := by
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot] at hQ
    exact hp.ne_zero hQ.symm
  rw [n25_l_sum_le f hQ0, hQ, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos,
    n25_lSf, mul_sum]
  exact sum_congr rfl fun J hJ ↦ hf.2 _ _ (by rw [hQ]; exact hp30)
    (by rw [n25_l_mem_F.1 hJ]; exact hM)

/-- **Split primes**: `S_f(pM) = (f(𝔭) + f(𝔭̄))S_f(M) − f(𝔭)f(𝔭̄)S_f(M/p)` (last term only if
`p ∣ M`). -/
lemma n25_l_split_rec {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b) {M : ℕ}
    (hM : Nat.Coprime M 30) :
    n25_lSf f (p * M) =
      (f (primeAbove b hb) + f (primeAbove (-b) ((neg_mul_neg b b).trans hb))) * n25_lSf f M -
        f (primeAbove b hb) * f (primeAbove (-b) ((neg_mul_neg b b).trans hb)) *
          (if p ∣ M then n25_lSf f (M / p) else 0) := by
  have hb' : -b * -b = 15 := (neg_mul_neg b b).trans hb
  set P := primeAbove b hb with hP
  set P' := primeAbove (-b) hb' with hP'
  set T := n25_lF (p * M)
  classical
  have hU : T.filter (· ≤ P) ∪ T.filter (· ≤ P') = T := by
    ext I
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_primeAbove hp b hb I (by rw [n25_l_mem_F.1 h]; exact dvd_mul_right p M) with
        h1 | h1
      exacts [Or.inl ⟨h, h1⟩, Or.inr ⟨h, h1⟩]
  have hI : T.filter (· ≤ P) ∩ T.filter (· ≤ P') = T.filter (· ≤ span {(p : ZSqrt15)}) := by
    ext I
    simp only [mem_inter, mem_filter]
    rw [← primeAbove_inf hp b hb hbb, le_inf_iff]
    tauto
  have hsum := sum_union_inter (s₁ := T.filter (· ≤ P)) (s₂ := T.filter (· ≤ P')) (f := f)
  rw [hU, hI, n25_l_sum_le_natCast hf hp hp30 hM,
    n25_l_sum_le_prime hf hp hp30 hM (absNorm_primeAbove b hb),
    n25_l_sum_le_prime hf hp hp30 hM (absNorm_primeAbove (-b) hb')] at hsum
  have hpp : f (span {(p : ZSqrt15)}) = f P * f P' := by
    rw [span_natCast_eq_mul hp b hb hbb]
    exact hf.2 _ _ (by rw [absNorm_primeAbove]; exact hp30) (by rw [absNorm_primeAbove]; exact hp30)
  rw [hpp] at hsum
  change ∑ I ∈ T, f I = _
  linear_combination hsum

/-- **Inert primes**: `S_f(pM) = f((p))S_f(M/p)` if `p ∣ M`, and `0` otherwise. -/
lemma n25_l_inert_rec {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) (h : ∀ b : ZMod p, b * b ≠ 15) {M : ℕ} (hM : Nat.Coprime M 30) :
    n25_lSf f (p * M) = f (span {(p : ZSqrt15)}) * (if p ∣ M then n25_lSf f (M / p) else 0) := by
  classical
  have hP := prime_natCast hp h
  have hPI : (span {(p : ZSqrt15)}).IsPrime := (span_singleton_prime hP.ne_zero).2 hP
  have hbot := n25_l_natCast_ne_bot hp
  have e : (n25_lF (p * M)).filter (· ≤ span {(p : ZSqrt15)}) = n25_lF (p * M) := by
    refine filter_true_of_mem fun I hI ↦ ?_
    rw [n25_l_mem_F] at hI
    by_cases hI0 : I = ⊥
    · rw [hI0]; exact bot_le
    obtain ⟨Q, hQ, hpQ, hle⟩ := exists_isPrime_le hp I hI0 (hI ▸ dvd_mul_right p M)
    have : span {(p : ZSqrt15)} = Q :=
      (hPI.isMaximal hbot).eq_of_le hQ.ne_top ((span_singleton_le_iff_mem Q).2 hpQ)
    rw [this]; exact hle
  rw [n25_lSf, ← e, n25_l_sum_le_natCast hf hp hp30 hM]

/-- For a prime `p ∤ 30` (split or inert) there are `a`, `c` with
`S_f(pM) = aS_f(M) − cS_f(M/p)` (last term only if `p ∣ M`) for all `M` prime to `30`. -/
lemma n25_l_exists_rec {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) : ∃ a c : ℂ, ∀ M : ℕ, Nat.Coprime M 30 →
      n25_lSf f (p * M) = a * n25_lSf f M - c * (if p ∣ M then n25_lSf f (M / p) else 0) := by
  have := Fact.mk hp
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hp30
  have h3 : p ≠ 3 := by rintro rfl; norm_num at hp30
  have h5 : p ≠ 5 := by rintro rfl; norm_num at hp30
  by_cases hex : ∃ b : ZMod p, b * b = 15
  · obtain ⟨b, hb⟩ := hex
    exact ⟨_, _, fun M hM ↦ n25_l_split_rec hf hp hp30 b hb (neg_ne_self_of_sq h2 h3 h5 hb) hM⟩
  · refine ⟨0, -f (span {(p : ZSqrt15)}), fun M hM ↦ ?_⟩
    rw [n25_l_inert_rec hf hp hp30 (fun b hb ↦ hex ⟨b, hb⟩) hM]
    ring

/-- The recursion in the form used for powers of `p`. -/
lemma n25_l_rec_pow {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) {a c : ℂ} (hrec : ∀ M : ℕ, Nat.Coprime M 30 →
      n25_lSf f (p * M) = a * n25_lSf f M - c * (if p ∣ M then n25_lSf f (M / p) else 0))
    {k : ℕ} (hk : Nat.Coprime k 30) (hpk : ¬ p ∣ k) :
    n25_lSf f (p * k) = a * n25_lSf f k ∧ n25_lSf f p = a ∧
      ∀ M : ℕ, Nat.Coprime M 30 →
        n25_lSf f (p * (p * M)) = a * n25_lSf f (p * M) - c * n25_lSf f M := by
  refine ⟨by rw [hrec k hk, ite_eq_right hpk, mul_zero, sub_zero], ?_, fun M hM ↦ ?_⟩
  · have := hrec 1 (Nat.coprime_one_left 30)
    rwa [mul_one, n25_l_Sf_one hf, mul_one, ite_eq_right (Nat.Prime.not_dvd_one hp), mul_zero,
      sub_zero] at this
  · rw [hrec (p * M) (Nat.Coprime.mul_left hp30 hM), ite_eq_left (dvd_mul_right p M),
      Nat.mul_div_cancel_left M hp.pos]

/-- `S_f(p^e k) = S_f(p^e)S_f(k)` for `p ∤ k`. -/
lemma n25_l_Sf_pow_mul {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) {k : ℕ} (hk : Nat.Coprime k 30) (hpk : ¬ p ∣ k) (e : ℕ) :
    n25_lSf f (p ^ e * k) = n25_lSf f (p ^ e) * n25_lSf f k := by
  obtain ⟨a, c, hrec⟩ := n25_l_exists_rec hf hp hp30
  obtain ⟨h1, hp1, h2⟩ := n25_l_rec_pow hf hp hp30 hrec hk hpk
  have hpow : ∀ e, Nat.Coprime (p ^ e) 30 := fun e ↦ Nat.Coprime.pow_left e hp30
  suffices H : ∀ e, n25_lSf f (p ^ e * k) = n25_lSf f (p ^ e) * n25_lSf f k ∧
      n25_lSf f (p ^ (e + 1) * k) = n25_lSf f (p ^ (e + 1)) * n25_lSf f k from (H e).1
  intro e
  induction e with
  | zero => exact ⟨by rw [pow_zero, one_mul, n25_l_Sf_one hf, one_mul],
      by rw [zero_add, pow_one, h1, hp1]⟩
  | succ e ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : p ^ (e + 1 + 1) * k = p * (p * (p ^ e * k)) := by ring
    have e2 : p ^ (e + 1 + 1) = p * (p * p ^ e) := by ring
    have e3 : p * (p ^ e * k) = p ^ (e + 1) * k := by ring
    have e4 : p * p ^ e = p ^ (e + 1) := by ring
    rw [e1, h2 _ (Nat.Coprime.mul_left (hpow e) hk), e2, h2 _ (hpow e), e3, e4, ih.1, ih.2]
    ring

/-- **`S_f` is multiplicative**: `S_f(mn) = S_f(m)S_f(n)` for coprime `m`, `n` prime to `30`. -/
theorem n25_l_Sf_mul {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {m n : ℕ} (hmn : Nat.Coprime m n)
    (hm : Nat.Coprime m 30) (hn : Nat.Coprime n 30) :
    n25_lSf f (m * n) = n25_lSf f m * n25_lSf f n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
  by_cases h1 : m = 1
  · subst h1
    rw [one_mul, n25_l_Sf_one hf, one_mul]
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hm
    norm_num at hm
  have hp : m.minFac.Prime := Nat.minFac_prime h1
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  set p := m.minFac with hpdef
  clear_value p
  have hp30 : Nat.Coprime p 30 := Nat.Coprime.coprime_dvd_left hpm hm
  obtain ⟨e, m', hpm', hme⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hme
    exact hpm' (hme ▸ hpm)
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hme
    exact hm0 hme
  have hlt : m' < m := by
    rw [hme]
    calc m' = 1 * m' := (one_mul m').symm
      _ < p ^ e * m' := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pos_of_ne_zero hm'0)
        exact Nat.one_lt_pow he hp.one_lt
  have hm'd : m' ∣ m := ⟨p ^ e, by rw [hme, mul_comm]⟩
  have hm'30 : Nat.Coprime m' 30 := Nat.Coprime.coprime_dvd_left hm'd hm
  have hm'n : Nat.Coprime m' n := Nat.Coprime.coprime_dvd_left hm'd hmn
  have hpn : ¬ p ∣ n := (Nat.Prime.coprime_iff_not_dvd hp).1
    (Nat.Coprime.coprime_dvd_left hpm hmn)
  have hpm'n : ¬ p ∣ m' * n := fun h ↦ (hp.dvd_mul.1 h).elim hpm' hpn
  have e1 : m * n = p ^ e * (m' * n) := by rw [hme, mul_assoc]
  rw [e1, n25_l_Sf_pow_mul hf hp hp30 (Nat.Coprime.mul_left hm'30 hn) hpm'n,
    ih m' hlt hm'n hm'30 hn, hme, n25_l_Sf_pow_mul hf hp hp30 hm'30 hpm', mul_assoc]

/-- **Euler product**: `S_f(D) = ∏_{p^e ‖ D} S_f(p^e)` for `D` prime to `30`. -/
theorem n25_l_Sf_prod {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {D : ℕ}
    (hD : Nat.Coprime D 30) :
    n25_lSf f D = ∏ p ∈ D.primeFactors, n25_lSf f (p ^ D.factorization p) := by
  set g : ℕ → ℂ := fun n ↦ if Nat.Coprime n 30 then n25_lSf f n else 0 with hg_def
  have hg : ∀ x y : ℕ, Nat.Coprime x y → g (x * y) = g x * g y := by
    intro x y hxy
    simp only [hg_def]
    by_cases hx : Nat.Coprime x 30
    · by_cases hy : Nat.Coprime y 30
      · rw [ite_eq_left (Nat.Coprime.mul_left hx hy), ite_eq_left hx, ite_eq_left hy,
          n25_l_Sf_mul hf hxy hx hy]
      · rw [ite_eq_right (fun h ↦ hy (Nat.Coprime.coprime_mul_left h)), ite_eq_right hy, mul_zero]
    · rw [ite_eq_right (fun h ↦ hx (Nat.Coprime.coprime_mul_right h)), ite_eq_right hx, zero_mul]
  have hg1 : g 1 = 1 := by
    simp only [hg_def]
    rw [ite_eq_left (Nat.coprime_one_left 30), n25_l_Sf_one hf]
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hD
    norm_num at hD
  have key := Nat.multiplicative_factorization g hg hg1 hD0
  simp only [hg_def, ite_eq_left hD] at key
  rw [key, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [ite_eq_left (Nat.Coprime.coprime_dvd_left (Nat.ordProj_dvd D p) hD)]

/-! ## The local factors -/

/-- The values `u e = S_f(p^e)` satisfy `u(e + 2) = a·u(e + 1) − c·u(e)`, `u(1) = a`, `u(0) = 1`. -/
lemma n25_l_Sf_pow_rec {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) {a c : ℂ} (hrec : ∀ M : ℕ, Nat.Coprime M 30 →
      n25_lSf f (p * M) = a * n25_lSf f M - c * (if p ∣ M then n25_lSf f (M / p) else 0)) :
    n25_lSf f (p ^ 0) = 1 ∧ n25_lSf f (p ^ 1) = a ∧ ∀ e : ℕ,
      n25_lSf f (p ^ (e + 2)) = a * n25_lSf f (p ^ (e + 1)) - c * n25_lSf f (p ^ e) := by
  obtain ⟨-, hp1, h2⟩ := n25_l_rec_pow hf hp hp30 hrec (Nat.coprime_one_left 30)
    (Nat.Prime.not_dvd_one hp)
  refine ⟨by rw [pow_zero, n25_l_Sf_one hf], by rw [pow_one, hp1], fun e ↦ ?_⟩
  have e1 : p ^ (e + 2) = p * (p * p ^ e) := by ring
  have e2 : p * p ^ e = p ^ (e + 1) := by ring
  rw [e1, h2 _ (Nat.Coprime.pow_left e hp30), e2]

/-- A two-step recursion with `u(e + 2) = 2t·u(e + 1) − t²u(e)`: `u(e) = (e + 1)t^e`. -/
lemma n25_l_closed_two (u : ℕ → ℂ) (t : ℂ) (h0 : u 0 = 1) (h1 : u 1 = 2 * t)
    (h : ∀ e, u (e + 2) = 2 * t * u (e + 1) - t ^ 2 * u e) (e : ℕ) :
    u e = (e + 1 : ℂ) * t ^ e := by
  suffices H : ∀ e, u e = (e + 1 : ℂ) * t ^ e ∧ u (e + 1) = (e + 2 : ℂ) * t ^ (e + 1) from (H e).1
  intro e
  induction e with
  | zero => exact ⟨by rw [h0]; simp, by rw [h1]; push_cast; ring⟩
  | succ e ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [h e, ih.1, ih.2]
    push_cast
    ring

/-- A two-step recursion with `u(1) = 0`, `u(e + 2) = −c·u(e)`: `u(2k) = (−c)^k`,
`u(2k + 1) = 0`. -/
lemma n25_l_closed_zero (u : ℕ → ℂ) (c : ℂ) (h0 : u 0 = 1) (h1 : u 1 = 0)
    (h : ∀ e, u (e + 2) = 0 * u (e + 1) - c * u e) (k : ℕ) :
    u (2 * k) = (-c) ^ k ∧ u (2 * k + 1) = 0 := by
  induction k with
  | zero => exact ⟨by rw [mul_zero, h0, pow_zero], by rw [mul_zero, zero_add, h1]⟩
  | succ k ih =>
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, h, ih.1, pow_succ]
      ring
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, h, ih.2]
      ring

/-- Split prime with `f(𝔭̄) = f(𝔭) = t`: `S_f(p^e) = (e + 1)t^e`. -/
theorem n25_l_Sf_pow_eq {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b)
    (heq : f (primeAbove (-b) ((neg_mul_neg b b).trans hb)) = f (primeAbove b hb)) (e : ℕ) :
    n25_lSf f (p ^ e) = (e + 1 : ℂ) * f (primeAbove b hb) ^ e := by
  have hrec := fun M (hM : Nat.Coprime M 30) ↦ n25_l_split_rec hf hp hp30 b hb hbb hM
  rw [heq] at hrec
  obtain ⟨h0, h1, h2⟩ := n25_l_Sf_pow_rec hf hp hp30 hrec
  refine n25_l_closed_two (fun e ↦ n25_lSf f (p ^ e)) _ h0 (by rw [h1]; ring) (fun e ↦ ?_) e
  rw [h2 e]
  ring

/-- Split prime with `f(𝔭̄) = −f(𝔭) = −t`: `S_f(p^{2k}) = (t²)^k`, `S_f(p^{2k+1}) = 0`. -/
theorem n25_l_Sf_pow_np {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b)
    (hneg : f (primeAbove (-b) ((neg_mul_neg b b).trans hb)) = -f (primeAbove b hb)) (k : ℕ) :
    n25_lSf f (p ^ (2 * k)) = (f (primeAbove b hb) ^ 2) ^ k ∧ n25_lSf f (p ^ (2 * k + 1)) = 0 := by
  have hrec := fun M (hM : Nat.Coprime M 30) ↦ n25_l_split_rec hf hp hp30 b hb hbb hM
  rw [hneg] at hrec
  obtain ⟨h0, h1, h2⟩ := n25_l_Sf_pow_rec hf hp hp30 hrec
  have := n25_l_closed_zero (fun e ↦ n25_lSf f (p ^ e)) (-(f (primeAbove b hb) ^ 2)) h0
    (by rw [h1]; ring) (fun e ↦ by rw [h2 e]; ring) k
  simp only [neg_neg] at this
  exact this

/-- Inert prime: `S_f(p^{2k}) = f((p))^k`, `S_f(p^{2k+1}) = 0`. -/
theorem n25_l_Sf_pow_inert {f : Ideal ZSqrt15 → ℂ} (hf : n25_lMult f) {p : ℕ} (hp : p.Prime)
    (hp30 : Nat.Coprime p 30) (h : ∀ b : ZMod p, b * b ≠ 15) (k : ℕ) :
    n25_lSf f (p ^ (2 * k)) = f (span {(p : ZSqrt15)}) ^ k ∧ n25_lSf f (p ^ (2 * k + 1)) = 0 := by
  have hrec : ∀ M : ℕ, Nat.Coprime M 30 → n25_lSf f (p * M) = 0 * n25_lSf f M -
      (-f (span {(p : ZSqrt15)})) * (if p ∣ M then n25_lSf f (M / p) else 0) := fun M hM ↦ by
    rw [n25_l_inert_rec hf hp hp30 h hM]; ring
  obtain ⟨h0, h1, h2⟩ := n25_l_Sf_pow_rec hf hp hp30 hrec
  have := n25_l_closed_zero (fun e ↦ n25_lSf f (p ^ e)) _ h0 h1 h2 k
  simp only [neg_neg] at this
  exact this

end MockTheta.N25
