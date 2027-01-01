module

public import MockTheta.Corollary57
public import MockTheta.S195b
public import MockTheta.S194
public import MockTheta.Theorem103
import Mathlib.Tactic

/-!
# v196: Theorem 206 with the variable `x`, and the first form of (c)

`Theorem 206 (a), (b)` for every `x` (Lemma P208 (ii) with `d_k = x^kQ^{k(k+1)}` and `d_k = x^k`),
and the first form of (c), `σ(Q) = Σ_N (Q^{2N+2}; Q²)∞·w_N`, from the second form
`𝒜₋₁ = −σ(−Q)` (`Acal_neg_one`) by `Q ↦ −Q`. That substitution is not available in `K[[s]]` with
`Q = s²`; it is made in two steps: `𝒜₋₁` and `σ(−Q)` are images under `s ↦ s²` (`ex2`, injective),
and on the preimages `s ↦ −s` (`rescale (−1)`) is `Q ↦ −Q` with `Q = s`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Theorem 206 (a), (b) for every `x` -/

/-- `Σ_k x^kQ^{k(k+1)}[n; k]_{Q²} = (−xQ²; Q²)_n`. -/
lemma zf_sum_qChoose_x (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), C x ^ k * (X : K⟦X⟧) ^ (2 * (k * (k + 1))) *
      qChoose (X ^ 4 : K⟦X⟧) n k = (-(C x * X ^ 4); X ^ 4)_n := by
  rw [qPochhammer_eq_sum_qChoose]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, mul_pow, ← pow_mul, ← pow_mul]
  have := two_mul_choose_two k
  rw [show 2 * (k * (k + 1)) = 4 * k + 4 * k.choose 2 by nlinarith [this], pow_add]
  ring

lemma zf_half_even_x (x : K) (m : ℕ) : ∑ k ∈ range (m + 1),
    C x ^ k * (X : K⟦X⟧) ^ (2 * (k * (k + 1))) * X ^ (4 * (k + 1) * (m + 1 - k)) =
      ∑ k ∈ range (m + 1), C x ^ k * X ^ (2 * ((k + 1) * (2 * (m + 1) - k))) := by
  refine sum_congr rfl fun k hk ↦ ?_
  have := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  rw [mul_assoc, ← pow_add, show k + d + 1 - k = d + 1 by omega,
    show 2 * (k + d + 1) - k = k + 2 * d + 2 by omega]
  ring_nf

/-- **Theorem 206 (a)** (v196) for every `x`, in the variable `p = Q²`:
`Σ_{N≥1} (p^{N+1}; p)∞·Σ_{m=1}^{N} x^{m−1}p^{m(2N+1−m)/2} = Σ_{n≥0} p^{n+1}(p; p)_n(−xp; p)_n`. -/
theorem zf_thm206_a (x : K) : ∃ S : K⟦X⟧,
    HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
      ∑ k ∈ range (m + 1), C x ^ k * (X : K⟦X⟧) ^ (2 * ((k + 1) * (2 * (m + 1) - k)))) S ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 4; X ^ 4)_n *
      (-(C x * X ^ 4); X ^ 4)_n) S := by
  obtain ⟨S, h1, h2⟩ := lemmaP208_ii2 (K := K) fun k ↦ C x ^ k * X ^ (2 * (k * (k + 1)))
  refine ⟨S, ?_, ?_⟩
  · convert h1 using 2 with m; rw [zf_half_even_x]
  · convert h2 using 2 with n; rw [zf_sum_qChoose_x]

/-- **Theorem 206 (b)** (v196) for every `x`, in the variable `p = Q²`:
`Σ_{N≥1} (p^{N+1}; p)∞·Σ_{a=1}^{N} x^{a−1}p^{a(N+1−a)} = Σ_{n≥0} p^{n+1}(p; p)_n·h_n(x)`,
`h_n(x) = Σ_k [n; k]_p x^k`. -/
theorem zf_thm206_b (x : K) : ∃ S : K⟦X⟧,
    HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
      ∑ k ∈ range (m + 1), C x ^ k * (X : K⟦X⟧) ^ (4 * (k + 1) * (m + 1 - k))) S ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 4; X ^ 4)_n *
      ∑ k ∈ range (n + 1), qChoose (X ^ 4 : K⟦X⟧) n k * C x ^ k) S := by
  obtain ⟨S, h1, h2⟩ := lemmaP208_ii2 (K := K) fun k ↦ C x ^ k
  refine ⟨S, h1, ?_⟩
  convert h2 using 2 with n
  congr 1
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ## The substitutions -/

lemma zf_ex2_injective : Function.Injective (ex2 (K := K)) := fun f g h ↦ by
  ext m
  have := congrArg (coeff (2 * m)) h
  simpa [ex2, coeff_expand_mul] using this

lemma zf_continuous_rescale (a : K) : Continuous (rescale a : K⟦X⟧ → K⟦X⟧) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 g) g).1
    tendsto_id
  refine (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).2 fun d ↦ ?_
  exact (h d).mono fun x hx ↦ by simp only [coeff_rescale]; rw [show coeff d x = coeff d g from hx]

/-- `Ω′` with `Q = s`: `ex2 (Ω₁ M) = Ω′(M)`. -/
noncomputable def zf_Ω1 : ℤ → K⟦X⟧
  | (n : ℕ) => ∑ a ∈ range n, (X : K⟦X⟧) ^ ((a + 1) * (n - a))
  | Int.negSucc r => -∑ b ∈ range (r + 1), (X : K⟦X⟧) ^ (b * (r - b))

lemma zf_ex2_Ω1 (M : ℤ) : ex2 (zf_Ω1 M : K⟦X⟧) = Ωp M := by
  rcases M with n | r
  · simp only [zf_Ω1, Ωp, map_sum, ex2_X_pow]
  · simp only [zf_Ω1, Ωp, map_neg, map_sum, ex2_X_pow]

lemma zf_X_pow_dvd_Ω1 (M : ℤ) : (X : K⟦X⟧) ^ M.toNat ∣ zf_Ω1 M := by
  rcases M with n | r
  · rw [Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact dvd_sum fun a ha ↦ pow_dvd_pow _ (by
      have := mem_range.1 ha
      nlinarith [Nat.sub_add_cancel this.le])
  · simp

lemma zf_summable_A1 (j : ℤ) :
    Summable (fun N : ℕ ↦ (Pinv N * zf_Ω1 (2 * (N : ℤ) + j) : K⟦X⟧)) := by
  refine summable_of_dvd' (n := fun N : ℕ ↦ (2 * (N : ℤ) + j).toNat) ?_ fun N ↦
    Dvd.dvd.mul_left (zf_X_pow_dvd_Ω1 _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + j.natAbs)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

lemma zf_summable_sigma (q : K⟦X⟧) (hq : X ∣ q) :
    Summable (fun n : ℕ ↦ (-1) ^ n * q ^ (n + 1) * (q; q)_n) :=
  summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (Nat.le_succ n)).trans (pow_dvd_pow_of_dvd hq _)) _) _

lemma zf_ex2_sigma : ex2 (sigmaQ (-X) : K⟦X⟧) = sigmaQ (-X ^ 2) := by
  rw [sigmaQ, sigmaQ, map_add, map_one, ← ((zf_summable_sigma (K := K) (-X)
    (by simp)).hasSum.map (ex2 (K := K)) continuous_ex2).tsum_eq]
  congr 1; congr 1; funext n
  have hX : ex2 (X : K⟦X⟧) = X ^ 2 := by simp
  simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one, map_qPochhammer, hX]

lemma zf_rescale_sigma : rescale (-1 : K) (sigmaQ (-X) : K⟦X⟧) = sigmaQ X := by
  rw [sigmaQ, sigmaQ, map_add, map_one, ← ((zf_summable_sigma (K := K) (-X) (by simp)).hasSum.map
    (rescale (-1 : K)) (zf_continuous_rescale _)).tsum_eq]
  congr 1; congr 1; funext n
  simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one, map_qPochhammer,
    rescale_neg_one_X, neg_neg]

lemma zf_rescale_X_sq : rescale (-1 : K) ((X : K⟦X⟧) ^ 2) = X ^ 2 := by
  rw [map_pow, rescale_neg_one_X, neg_sq]

lemma zf_rescale_PQ : rescale (-1 : K) (PQ : K⟦X⟧) = PQ := by
  rw [PQ, map_qPochhammerInf (rescale (-1 : K)) (zf_continuous_rescale _) _ (by simp),
    zf_rescale_X_sq]

lemma zf_rescale_Pinv (N : ℕ) : rescale (-1 : K) (Pinv N : K⟦X⟧) = Pinv N := by
  have h := congrArg (rescale (-1 : K)) (poch_mul_Pinv (K := K) N)
  rw [map_mul, map_one, map_qPochhammer, zf_rescale_X_sq] at h
  have h' := poch_mul_Pinv (K := K) N
  calc rescale (-1 : K) (Pinv N : K⟦X⟧)
      = (((X : K⟦X⟧) ^ 2; X ^ 2)_N * rescale (-1 : K) (Pinv N)) * Pinv N := by
        rw [mul_comm (((X : K⟦X⟧) ^ 2; X ^ 2)_N), mul_assoc, h', mul_one]
    _ = Pinv N := by rw [h, one_mul]

/-! ## Theorem 206 (c), first form -/

/-- `𝒜₋₁` with `Q = s` in place of `Q = s²`. -/
noncomputable def zf_A1 : K⟦X⟧ := PQ * ∑' N : ℕ, Pinv N * zf_Ω1 (2 * (N : ℤ) + -1)

lemma zf_ex2_A1 : ex2 (zf_A1 : K⟦X⟧) = Acal (-1) := by
  rw [zf_A1, map_mul, ← ((zf_summable_A1 (K := K) (-1)).hasSum.map (ex2 (K := K))
    continuous_ex2).tsum_eq, Acal]
  congr 1; congr 1; funext N
  simp only [Function.comp_apply, map_mul, zf_ex2_Ω1]

lemma zf_A1_eq : (zf_A1 : K⟦X⟧) = -sigmaQ (-X) :=
  zf_ex2_injective (by rw [zf_ex2_A1, Acal_neg_one, map_neg, zf_ex2_sigma])

/-- `w_N` of Theorem 206 (c): `w₀ = 1`, `w_N = (−1)^{N−1}Σ_{|j|<N} (−1)ʲQ^{N²−j²}` (`Q = X`). -/
noncomputable def zf_w (N : ℕ) : K⟦X⟧ :=
  if N = 0 then 1 else (-1) ^ (N - 1) * ∑ j ∈ Ioo (-(N : ℤ)) N,
    (-1) ^ j.natAbs * (X : K⟦X⟧) ^ (N * N - j.natAbs * j.natAbs)

lemma zf_neg_one_pow_mod (e : ℕ) : ((-1 : K⟦X⟧)) ^ e = (-1) ^ (e % 2) := by
  conv_lhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

lemma zf_w_eq (N : ℕ) : zf_w N = -rescale (-1 : K) (zf_Ω1 (2 * (N : ℤ) + -1) : K⟦X⟧) := by
  rcases N with _ | M
  · rw [show (2 * ((0 : ℕ) : ℤ) + -1) = Int.negSucc 0 by norm_num]
    simp [zf_w, zf_Ω1]
  rw [show 2 * ((M + 1 : ℕ) : ℤ) + -1 = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring]
  simp only [zf_w, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, zf_Ω1, map_sum, map_pow,
    rescale_neg_one_X]
  rw [← sum_neg_distrib, mul_sum]
  symm
  refine sum_nbij' (fun a ↦ (M : ℤ) - a) (fun j ↦ ((M : ℤ) - j).toNat) ?_ ?_ ?_ ?_ ?_
  · intro a ha; have := mem_range.1 ha; simp only [mem_Ioo]; push_cast; omega
  · intro j hj; simp only [mem_Ioo] at hj; simp only [mem_range]; omega
  · intro a ha; have := mem_range.1 ha; omega
  · intro j hj; simp only [mem_Ioo] at hj; omega
  · intro a ha
    have ha := mem_range.1 ha
    have hj2 : ((M : ℤ) - a).natAbs * ((M : ℤ) - a).natAbs + (a + 1) * (2 * M + 1 - a) =
        (M + 1) * (M + 1) := by
      zify [show a ≤ 2 * M + 1 by omega]
      rw [abs_mul_abs_self]
      ring
    have he : (M + 1) * (M + 1) - ((M : ℤ) - a).natAbs * ((M : ℤ) - a).natAbs =
        (a + 1) * (2 * M + 1 - a) := by omega
    rw [he, neg_pow X, ← mul_assoc, zf_neg_one_pow_mod ((a + 1) * (2 * M + 1 - a)),
      zf_neg_one_pow_mod M, zf_neg_one_pow_mod ((M : ℤ) - a).natAbs]
    have h1 : (a + 1) * (2 * M + 1 - a) % 2 = (a + 1) % 2 := by
      rw [Nat.mul_mod, show (2 * M + 1 - a) % 2 = (a + 1) % 2 by omega]
      rcases Nat.mod_two_eq_zero_or_one (a + 1) with h | h <;> rw [h]
    have h2 : ((M : ℤ) - a).natAbs % 2 = (M + a) % 2 := by omega
    rw [h1, h2]
    rcases Nat.mod_two_eq_zero_or_one M with hM | hM <;>
      rcases Nat.mod_two_eq_zero_or_one a with ha' | ha' <;>
      · have e1 : (a + 1) % 2 = 1 - a % 2 := by omega
        have e2 : (M + a) % 2 = (M % 2 + a % 2) % 2 := by omega
        rw [e1, e2, hM, ha']; norm_num

/-- **Theorem 206 (c)** (v196), first form, in `K[[Q]]` (`Q = X`):
`σ(Q) = Σ_{N≥0} (Q^{2N+2}; Q²)∞·w_N`, with `(Q^{2N+2}; Q²)∞ = (Q²; Q²)∞/(Q²; Q²)_N`. -/
theorem zf_thm206_c1 : HasSum (fun N : ℕ ↦ (PQ * Pinv N * zf_w N : K⟦X⟧)) (sigmaQ X) := by
  have hs := ((zf_summable_A1 (K := K) (-1)).hasSum.map (rescale (-1 : K))
    (zf_continuous_rescale _)).mul_left (-PQ)
  have e : -PQ * rescale (-1 : K) (∑' N : ℕ, Pinv N * zf_Ω1 (2 * (N : ℤ) + -1)) =
      (sigmaQ X : K⟦X⟧) := by
    rw [← zf_rescale_sigma, ← neg_neg (sigmaQ (-X)), ← zf_A1_eq, zf_A1, map_neg, map_mul,
      zf_rescale_PQ]
    ring
  rw [← e]
  convert hs using 2 with N
  simp only [Function.comp_apply, map_mul, zf_rescale_Pinv, zf_w_eq]
  ring

/-! ## Lemma P209 (i) for `j ≥ −1`, and (ii) -/

/-- Lemma P209 (i) at `j = t − 2 ≥ −1`, multiplied by `Q^t`:
`Q^t·𝒜_{t−2} = (1 + Q^t)·𝒜_t − 2Q^t`. -/
theorem zf_P209_i_pos (t : ℕ) :
    (X : K⟦X⟧) ^ (2 * t) * Acal ((t : ℤ) - 2) = (1 + X ^ (2 * t)) * Acal t - 2 * X ^ (2 * t) := by
  set Y : ℕ → K⟦X⟧ := fun N ↦ Ωp (2 * (N : ℤ) + ((t : ℤ) - 2)) with hY
  have hrec : ∀ N : ℕ, (P2 N * Ωp (2 * (N : ℤ) + t) : K⟦X⟧) = X ^ (2 * t) *
      (P2 N * Y N - (if N = 0 then 0 else P2 (N - 1) * Y N) + 2 * (P2 N * X ^ (4 * N))) := by
    intro N
    have h := Ωp_rec (K := K) (2 * N + t) 0
    rw [mul_zero, pow_zero, one_mul] at h
    push_cast at h
    simp only [sub_zero] at h
    rw [h, hY]
    simp only
    rw [show 2 * (N : ℤ) + ((t : ℤ) - 2) = 2 * N + t - 2 by ring]
    rcases N with _ | N
    · simp only [ite_true, P2, Pinv, qPochhammer_zero, inv_one, map_one, one_mul]
      push_cast
      ring
    · have hP := P2_succ (K := K) N
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast
      linear_combination -(X ^ (2 * t) * (Ωp (2 * ((N : ℤ) + 1) + t - 2) : K⟦X⟧)) * hP
  have hS2 : HasSum (fun N : ℕ ↦ if N = 0 then (0 : K⟦X⟧) else P2 (N - 1) * Y N)
      (∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + t)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, range_one, sum_singleton,
      ite_true, sub_zero, hY]
    convert hasSum_Acal (K := K) (t : ℤ) using 2 with N
    congr 2; push_cast; ring
  have H2 := (((hasSum_Acal (K := K) ((t : ℤ) - 2)).sub hS2).add
    ((hasSum_P2_pow (K := K)).mul_left (2 : K⟦X⟧))).mul_left (X ^ (2 * t))
  rw [← funext hrec] at H2
  have e := (hasSum_Acal (K := K) (t : ℤ)).unique H2
  have := congrArg (fun r ↦ (PQ2 : K⟦X⟧) * r) e
  rw [Acal, Acal]
  linear_combination -this - 2 * X ^ (2 * t) * PQ2_mul (K := K)

lemma zf_even_prod {m n : ℕ} (h : m < 2 * n) : Even ((m + 1) * (2 * n - m)) := by
  rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Nat.even_mul.2 (Or.inr ⟨n - u, by omega⟩)
  · exact Nat.even_mul.2 (Or.inl ⟨u + 1, by omega⟩)

lemma zf_four_half {P : ℕ} (h : Even P) : 4 * (P / 2) = 2 * P := by
  have := Nat.two_mul_div_two_of_even h
  omega

open MockTheta.RK MockTheta.V206 in
lemma zf_ex4_rk_Ω (M : ℤ) : ex4 (rk_Ω M : K⟦X⟧) = Ωp (2 * M) := by
  rw [rk_Ω]
  split_ifs with hM
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hM
    rw [Int.toNat_natCast, show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring]
    change _ = ∑ a ∈ range (2 * n), (X : K⟦X⟧) ^ (2 * ((a + 1) * (2 * n - a)))
    rw [rk_Ωn, map_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [ex4_X_pow, zf_four_half (zf_even_prod (mem_range.1 hm))]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, M = -((r + 1 : ℕ) : ℤ) := ⟨(-M).toNat - 1, by omega⟩
    subst hr
    rw [show (-(-(((r + 1 : ℕ) : ℤ)))).toNat = r + 1 by omega,
      show 2 * -(((r + 1 : ℕ) : ℤ)) = Int.negSucc (2 * r + 1) by push_cast; omega]
    change _ = -∑ b ∈ range (2 * r + 1 + 1), (X : K⟦X⟧) ^ (2 * (b * (2 * r + 1 - b)))
    rw [rk_Ωneg, map_neg, map_sum, show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.1 hi
    rw [ex4_X_pow, show 2 * r + 1 + 1 - 1 - i = 2 * r + 1 - i by omega]
    have hev : Even (i * (2 * r + 1 - i)) := by
      rcases Nat.even_or_odd i with h | ⟨u, hu⟩
      · exact Nat.even_mul.2 (Or.inl h)
      · exact Nat.even_mul.2 (Or.inr ⟨r - u, by omega⟩)
    rw [zf_four_half hev]

open MockTheta.RK MockTheta.V206 in
/-- **Lemma P209 (ii)** (v196): `𝒜_{2i}(Q) = A_i(Q²)`, `A_i` of v195 (`rk_A195`, in `Q = X`),
here with `Q = s²`, so `A_i(Q²)` is the image under `s ↦ s⁴`. -/
theorem zf_P209_ii (i : ℤ) : (Acal (2 * i) : K⟦X⟧) = ex4 (rk_A195 i) := by
  have h1 := (hasSum_Acal (K := K) (2 * i)).mul_left PQ2
  have h2 := (rk_hasSum_A195 (K := K) i).map (ex4 (K := K)) continuous_ex4
  refine h1.unique ?_
  convert h2 using 1
  funext N
  simp only [Function.comp_apply, map_mul, ex4_Pt, zf_ex4_rk_Ω]
  rw [mul_assoc]; congr 3; ring

/-! ## Corollary 57 (b) -/

lemma zf_dvd_of_tendsto {m : ℕ} {f : ℕ → K⟦X⟧} {g : K⟦X⟧} (h : Tendsto f atTop (𝓝 g))
    (hf : ∀ n, (X : K⟦X⟧) ^ m ∣ f n) : (X : K⟦X⟧) ^ m ∣ g := by
  rw [X_pow_dvd_iff]
  intro d hd
  obtain ⟨n, hn⟩ :=
    ((PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).1 h d).exists
  rw [← hn]
  exact X_pow_dvd_iff.1 (hf n) d hd

lemma zf_dvd_tsum {m : ℕ} {f : ℕ → K⟦X⟧} (hs : Summable f) (hf : ∀ i, (X : K⟦X⟧) ^ m ∣ f i) :
    (X : K⟦X⟧) ^ m ∣ ∑' n, f n :=
  zf_dvd_of_tendsto hs.hasSum.tendsto_sum_nat fun _ ↦ dvd_sum fun i _ ↦ hf i

lemma zf_tn4 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 4) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by norm_num)

lemma zf_dvd_poch_sub_one {m : ℕ} {c q : K⟦X⟧} (hc : (X : K⟦X⟧) ^ m ∣ c) (n : ℕ) :
    (X : K⟦X⟧) ^ m ∣ (c; q)_n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', show (c; q)_n * (1 - c * q ^ n) - 1 =
      ((c; q)_n - 1) * (1 - c * q ^ n) - c * q ^ n by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left hc _)

lemma zf_dvd_pochInf_sub_one' {m k : ℕ} (hk : 0 < k) {c : K⟦X⟧} (hc : (X : K⟦X⟧) ^ m ∣ c) :
    (X : K⟦X⟧) ^ m ∣ (c; X ^ k)_∞ - 1 :=
  zf_dvd_of_tendsto ((tendsto_qPochhammer_qPochhammerInf
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr hk.ne')).sub_const 1)
    (zf_dvd_poch_sub_one hc)

lemma zf_dvd_pochInf_sub_one {m : ℕ} {c : K⟦X⟧} (hc : (X : K⟦X⟧) ^ m ∣ c) :
    (X : K⟦X⟧) ^ m ∣ (c; X ^ 4)_∞ - 1 := zf_dvd_pochInf_sub_one' (by norm_num) hc

/-- `(−Q^{a/2}; Q²)∞ ≡ (−Q^{a/2}; Q²)_κ` modulo `Q^{(a+4κ)/2}` (`Q = s²`). -/
lemma zf_dvd_pochInf_sub_poch (a κ : ℕ) : (X : K⟦X⟧) ^ (a + 4 * κ) ∣
    ((-X ^ a : K⟦X⟧); X ^ 4)_∞ - (-X ^ a; X ^ 4)_κ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf κ zf_tn4,
    show ((-X ^ a : K⟦X⟧); X ^ 4)_κ * ((-X ^ a) * (X ^ 4) ^ κ; X ^ 4)_∞ - (-X ^ a; X ^ 4)_κ =
      (-X ^ a; X ^ 4)_κ * (((-X ^ a) * (X ^ 4) ^ κ; X ^ 4)_∞ - 1) by ring]
  refine dvd_mul_of_dvd_right (zf_dvd_pochInf_sub_one ?_) _
  rw [← pow_mul, pow_add]
  exact (mul_dvd_mul (dvd_neg.2 dvd_rfl) dvd_rfl)

lemma zf_summable_tails : Summable fun i : ℕ ↦
    (((-X ^ (4 * i + 6) : K⟦X⟧); X ^ 4)_∞ - 1) :=
  summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans
    (zf_dvd_pochInf_sub_one (dvd_neg.2 dvd_rfl))

lemma zf_eq_of_dvd {f g : K⟦X⟧} (h : ∀ κ : ℕ, (X : K⟦X⟧) ^ (4 * κ) ∣ f - g) : f = g := by
  rw [← sub_eq_zero]
  ext d
  rw [map_zero]
  exact X_pow_dvd_iff.1 (h (d + 1)) d (by omega)

/-- **Corollary 57 (b)**, the sum of tails before `Q ↦ −Q` (`Q = s²`):
`(−Q; Q²)∞·𝒜₋₁ = 2𝔇(Q²) − 1 + 2Σ_{i≥1} [(−Q^{2i+1}; Q²)∞ − 1]`. -/
theorem zf_cor57_b_tails : ((-X ^ 2 : K⟦X⟧); X ^ 4)_∞ * Acal (-1) =
    2 * frakD2 - 1 + 2 * ∑' i : ℕ, (((-X ^ (4 * i + 6) : K⟦X⟧); X ^ 4)_∞ - 1) := by
  refine zf_eq_of_dvd fun κ ↦ ?_
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  have h1 := zf_dvd_pochInf_sub_poch (K := K) 2 κ
  have hodd := Acal_odd (K := K) κ
  rw [← mul_neg, ← Acal_neg_one] at hodd
  obtain ⟨c, hc⟩ := lemmaP209_iii (K := K) (2 * κ + 1) (by omega)
  have hsplit := ((zf_summable_tails (K := K)).sum_add_tsum_nat_add κ).symm
  have htail : (X : K⟦X⟧) ^ (4 * κ) ∣ ∑' i : ℕ,
      (((-X ^ (4 * (i + κ) + 6) : K⟦X⟧); X ^ 4)_∞ - 1) :=
    zf_dvd_tsum ((summable_nat_add_iff κ).2 (zf_summable_tails (K := K))) fun i ↦
      (pow_dvd_pow _ (by omega)).trans (zf_dvd_pochInf_sub_one (dvd_neg.2 dvd_rfl))
  have hfin : (X : K⟦X⟧) ^ (4 * κ) ∣ ∑ i ∈ range κ,
      ((((-X ^ (4 * i + 6) : K⟦X⟧); X ^ 4)_∞ - 1) -
        ((-X ^ (4 * (i + 1) + 2) : K⟦X⟧); X ^ 4)_(κ - 1 - i) + 1) := by
    refine dvd_sum fun i hi ↦ ?_
    have := mem_range.1 hi
    have h := zf_dvd_pochInf_sub_poch (K := K) (4 * i + 6) (κ - 1 - i)
    rw [show 4 * (i + 1) + 2 = 4 * i + 6 by ring, show ∀ a b : K⟦X⟧, a - 1 - b + 1 = a - b from
      fun a b ↦ by ring]
    exact (pow_dvd_pow _ (by omega : 4 * κ ≤ 4 * i + 6 + 4 * (κ - 1 - i))).trans h
  have hX : (X : K⟦X⟧) ^ (2 * (2 * κ + 1 - 1)) = X ^ (4 * κ) := by congr 1; omega
  rw [hX] at hc
  obtain ⟨u, hu⟩ := (pow_dvd_pow _ (by omega : 4 * κ ≤ 2 + 4 * κ)).trans h1
  obtain ⟨v, hv⟩ := htail
  obtain ⟨w, hw⟩ := hfin
  refine ⟨u * Acal (-1) - c - 2 * v - 2 * w, ?_⟩
  rw [hsplit]
  have hr : ∑ i ∈ range κ, ((((-X ^ (4 * i + 6) : K⟦X⟧); X ^ 4)_∞ - 1)) =
      ∑ i ∈ range κ, ((-X ^ (4 * (i + 1) + 2) : K⟦X⟧); X ^ 4)_(κ - 1 - i) -
        (κ : K⟦X⟧) + X ^ (4 * κ) * w := by
    have := hw
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_one] at this ⊢
    linear_combination this
  rw [hr]
  rw [show -((2 * κ + 1 : ℕ) : ℤ) = -(((2 * κ + 1 : ℕ) : ℤ)) from rfl] at hodd
  have hodd' : (Acal (-((2 * κ + 1 : ℕ) : ℤ)) : K⟦X⟧) = (-X ^ 2; X ^ 4)_κ * Acal (-1) -
      2 * ∑ i ∈ range κ, (-X ^ (4 * (i + 1) + 2); X ^ 4)_(κ - 1 - i) := hodd
  have hc' : -(Acal (-((2 * κ + 1 : ℕ) : ℤ)) : K⟦X⟧) = (2 * κ + 1 : K⟦X⟧) - 2 * frakD2 +
      X ^ (4 * κ) * c := by rw [hc]; push_cast; ring
  rw [hodd'] at hc'
  linear_combination Acal (-1) * hu - hc' - 2 * hv

/-! ## Corollary 57 (b): Ramanujan's identity -/

lemma zf_tn1 : IsTopologicallyNilpotent (X : K⟦X⟧) := by
  simp

lemma zf_tn2 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).mpr (by norm_num)

lemma zf_summable_tails1 : Summable fun i : ℕ ↦
    (((-X ^ (2 * i + 3) : K⟦X⟧); X ^ 2)_∞ - 1) :=
  summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans
    (zf_dvd_pochInf_sub_one' (by norm_num) (dvd_neg.2 dvd_rfl))

lemma zf_summable_tails2 : Summable fun i : ℕ ↦
    ((((X : K⟦X⟧) ^ (2 * i + 3)); X ^ 2)_∞ - 1) :=
  summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans
    (zf_dvd_pochInf_sub_one' (by norm_num) dvd_rfl)

lemma zf_summable_frakD : Summable fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)

lemma zf_rescale_frakD : rescale (-1 : K) (frakD : K⟦X⟧) = frakD := by
  rw [frakD, ← (zf_summable_frakD.hasSum.map (rescale (-1 : K)) (zf_continuous_rescale _)).tsum_eq]
  congr 1; funext p
  simp only [Function.comp_apply, map_pow, rescale_neg_one_X, pow_mul, neg_sq]

lemma zf_ex2_neg_X : ex2 (-X : K⟦X⟧) = -X ^ 2 := by simp

/-- Euler: `(−Q; Q)∞(Q; Q²)∞ = 1` (`Q = X`). -/
lemma zf_euler1 : ((-X : K⟦X⟧); X)_∞ * ((X : K⟦X⟧); X ^ 2)_∞ = 1 := by
  refine zf_ex2_injective ?_
  rw [map_mul, map_one, map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ zf_tn1,
    map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ zf_tn2, zf_ex2_neg_X, ex2_X_pow,
    show ex2 (X : K⟦X⟧) = X ^ 2 by simp, show 2 * 2 = 4 by norm_num]
  exact MockTheta.RK.rk_euler_odd

/-- The tails identity of Corollary 57 (b) after `Q ↦ −Q`, with `Q = X`:
`−(Q; Q²)∞·σ(Q) = 2𝔇(Q²) − 1 + 2Σ_{i≥1} [(Q^{2i+1}; Q²)∞ − 1]`. -/
lemma zf_tails_flip : -((((X : K⟦X⟧); X ^ 2)_∞) * sigmaQ X) =
    2 * frakD - 1 + 2 * ∑' i : ℕ, ((((X : K⟦X⟧) ^ (2 * i + 3)); X ^ 2)_∞ - 1) := by
  -- before the flip, `Q = X`
  have hpre : -((((-X : K⟦X⟧)); X ^ 2)_∞ * sigmaQ (-X)) =
      2 * frakD - 1 + 2 * ∑' i : ℕ, (((-X ^ (2 * i + 3) : K⟦X⟧); X ^ 2)_∞ - 1) := by
    refine zf_ex2_injective ?_
    have h := zf_cor57_b_tails (K := K)
    rw [Acal_neg_one] at h
    rw [map_neg, map_mul, map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ zf_tn2, zf_ex2_neg_X,
      ex2_X_pow, zf_ex2_sigma, map_add, map_sub, map_mul, map_mul, ex2_frakD, map_ofNat, map_one,
      ← ((zf_summable_tails1 (K := K)).hasSum.map (ex2 (K := K)) continuous_ex2).tsum_eq]
    rw [show 2 * 2 = 4 by norm_num]
    convert h using 3
    · ring
    · congr 1; funext i
      simp only [Function.comp_apply, map_sub, map_one,
        map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ zf_tn2, map_neg, ex2_X_pow]
      congr 3; ring
  have h := congrArg (rescale (-1 : K)) hpre
  rw [map_neg, map_mul, map_qPochhammerInf (rescale (-1 : K)) (zf_continuous_rescale _) _ zf_tn2,
    zf_rescale_sigma, map_neg, rescale_neg_one_X, neg_neg, zf_rescale_X_sq, map_add, map_sub,
    map_mul, map_mul, zf_rescale_frakD, map_ofNat, map_one,
    ← ((zf_summable_tails1 (K := K)).hasSum.map (rescale (-1 : K))
      (zf_continuous_rescale _)).tsum_eq] at h
  rw [h]
  congr 2
  refine tsum_congr fun i ↦ ?_
  simp only [Function.comp_apply, map_sub, map_one,
    map_qPochhammerInf (rescale (-1 : K)) (zf_continuous_rescale _) _ zf_tn2, map_neg, map_pow,
    rescale_neg_one_X, neg_sq]
  rw [Odd.neg_pow ⟨i + 1, by ring⟩, neg_neg]

/-- **Corollary 57 (b)** (v196), Ramanujan's identity, multiplied by `2`, in `K[[Q]]` (`Q = X`):
`2Σ_{n≥0} [(−Q)∞ − 1/(Q; Q²)_{n+1}] = (−Q)∞·(2𝔇(Q²) − 1) + σ(Q)`. -/
theorem zf_cor57_b : HasSum (fun n : ℕ ↦ 2 * ((((-X : K⟦X⟧)); X)_∞ -
      (((X : K⟦X⟧); X ^ 2)_(n + 1))⁻¹))
    (((-X : K⟦X⟧); X)_∞ * (2 * frakD - 1) + sigmaQ X) := by
  set P : K⟦X⟧ := ((-X : K⟦X⟧); X)_∞ with hP
  have he := zf_euler1 (K := K)
  have hterm : ∀ n : ℕ, P * (((X : K⟦X⟧) ^ (2 * n + 3)); X ^ 2)_∞ =
      (((X : K⟦X⟧); X ^ 2)_(n + 1))⁻¹ := by
    intro n
    have hs := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (X : K⟦X⟧)) (n + 1) zf_tn2
    rw [show (X : K⟦X⟧) * (X ^ 2) ^ (n + 1) = X ^ (2 * n + 3) by ring] at hs
    have hc : constantCoeff (((X : K⟦X⟧); X ^ 2)_(n + 1)) ≠ 0 := by
      simp [qPochhammer, map_prod]
    rw [PowerSeries.eq_inv_iff_mul_eq_one hc, mul_comm, ← mul_assoc, mul_comm _ P, mul_assoc,
      ← hs]
    exact he
  have hs := (zf_summable_tails2 (K := K)).hasSum.mul_left (-(2 * P))
  rw [← hP] at he
  have e := zf_tails_flip (K := K)
  convert hs using 1
  · funext n
    rw [← hterm n]; ring
  · linear_combination (-P) * e - sigmaQ X * he

/-! ## Corollary 57 (c) -/

/-- **Corollary 57 (c)** (v196), times `−2`, in `K[[s]]` (`Q = s²`):
`−2P₁ = Σ_{n≥0} Q^{n+1}(Q)_n·Σ_{k=0}^{n} [n; k]`, given Theorem 103 of v96 (`theorem103`). -/
theorem zf_cor57_c (h2 : (2 : K) ≠ 0) :
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n *
      ∑ k ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n k) (-(2 * Nminus 3 1)) := by
  obtain ⟨⟨D, hD, hP1⟩, -⟩ := theorem103 (K := K) h2
  rw [hP1, neg_neg]
  -- the double sum by diagonals
  have hA : HasSum (fun m : ℕ ↦ PQ * (Pinv (m + 1) *
      ∑ k ∈ range (m + 1), (X : K⟦X⟧) ^ (2 * ((k + 1) * (m + 1 - k))))) (PQ * D) := by
    refine (hasSum_antidiag hD).mul_left PQ |>.congr_fun ?_
    intro m
    congr 1
    rw [mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun a ha ↦ ?_
    have := mem_range.mp ha
    rw [show a + (m - a) + 1 = m + 1 by omega, show m - a + 1 = m + 1 - a by omega, mul_comm]
  obtain ⟨S, h1, h2'⟩ := zf_thm206_b (K := K) 1
  have eA := (hasSum_ex2 hA).unique (by
    convert h1 using 2 with m
    simp only [map_mul, map_sum, ex2_X_pow, map_one, one_pow, one_mul]
    rw [← mul_assoc]
    congr 1
    exact sum_congr rfl fun k _ ↦ by congr 1; ring)
  have hg : Summable fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n *
      ∑ k ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n k :=
    summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have eg := (hasSum_ex2 hg.hasSum).unique (by
    convert h2' using 2 with n
    simp only [map_mul, map_sum, ex2_X_pow, map_qPochhammer, map_qChoose, map_one, one_pow,
      mul_one]
    rw [show 2 * (2 * (n + 1)) = 4 * (n + 1) by ring, show 2 * 2 = 4 by norm_num])
  have e : ∑' n : ℕ, (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n *
      ∑ k ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n k = PQ * D :=
    zf_ex2_injective (by rw [eg, eA])
  rw [← e]; exact hg.hasSum

/-! ## The whole results -/

/-- **Theorem 206** (v196). (a) `Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} x^{m−1}Q^{m(2N+1−m)/2} =
Σ_{n≥0} Q^{n+1}(Q)_n(−xQ)_n`; (b) `Σ_{N≥1} (Q^{N+1})∞·Σ_{a=1}^{N} x^{a−1}Q^{a(N+1−a)} =
Σ_{n≥0} Q^{n+1}(Q)_n·h_n(x)`; (c) `σ(Q) = Σ_{N≥0} (Q^{2N+2}; Q²)∞·w_N`, `w₀ = 1`,
`w_N = (−1)^{N−1}Q^{N²}Σ_{|j|<N} (−1)ʲQ^{−j²}`, equivalently `𝒜₋₁ = −σ(−Q)`.

Scope: (a), (b) in `K[[s]]` (`K` any field, `x ∈ K`) in the variable `p = Q² = s⁴` (an injective
substitution, so the identities in `p` are those of v196), both sides as `HasSum` with one value;
`(p^{N+1}; p)∞ = (p; p)∞/(p; p)_N`, the sums over `N = m + 1` and `a = k + 1`, `h_n(x)` written out
as `Σ_k [n; k]_p x^k`. Since `K` may be the field of fractions of `ℤ[x]`, this contains the
identities in `ℤ[x][[Q]]`. (c), first form, in `K[[Q]]` (`Q = X`), with `Q^{N²}Q^{−j²}` written as
`Q^{N²−j²}` (`zf_w`); second form in `K[[s]]`, `Q = s²` (`Acal_neg_one`). The first form is
derived from the second by `Q ↦ −Q` as in v196, carried out as `s ↦ s²` (injective) followed by
`s ↦ −s` on the preimages.

[formalises: v196 Theorem 206] -/
theorem theorem206 :
    (∀ x : K, ∃ S : K⟦X⟧,
      HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
        ∑ k ∈ range (m + 1), C x ^ k * (X : K⟦X⟧) ^ (2 * ((k + 1) * (2 * (m + 1) - k)))) S ∧
      HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 4; X ^ 4)_n *
        (-(C x * X ^ 4); X ^ 4)_n) S) ∧
    (∀ x : K, ∃ S : K⟦X⟧,
      HasSum (fun m : ℕ ↦ PQ2 * P2 (m + 1) *
        ∑ k ∈ range (m + 1), C x ^ k * (X : K⟦X⟧) ^ (4 * (k + 1) * (m + 1 - k))) S ∧
      HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (4 * (n + 1)) * (X ^ 4; X ^ 4)_n *
        ∑ k ∈ range (n + 1), qChoose (X ^ 4 : K⟦X⟧) n k * C x ^ k) S) ∧
    HasSum (fun N : ℕ ↦ (PQ * Pinv N * zf_w N : K⟦X⟧)) (sigmaQ X) ∧
    (Acal (-1) : K⟦X⟧) = -sigmaQ (-X ^ 2) :=
  ⟨zf_thm206_a, zf_thm206_b, zf_thm206_c1, Acal_neg_one⟩

open MockTheta.RK MockTheta.V206 in
/-- **Lemma P209** (v196). (i) `𝒜_j = (1 + Q^{−j−2})·𝒜_{j+2} − 2` for every integer `j`;
(ii) `𝒜_{2i}(Q) = A_i(Q²)` with `A_i` of v195; (iii) `𝒜_{−2κ−1} = −2κ − 1 + 2𝔇(Q²) + O(Q^{2κ})`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝒜_j` as `Acal`. (i) for `j ≤ −2` as it stands
(`j = −κ − 2`, `lemmaP209_i`) and for `j = t − 2 ≥ −1` multiplied by `Q^t`:
`Q^t𝒜_{t−2} = (1 + Q^t)𝒜_t − 2Q^t`. (ii) `A_i = rk_A195 i` in `K[[Q]]`, and `A_i(Q²)` its image
under `s ↦ s⁴`. (iii) as `lemmaP209_iii` (both parities, error an explicit multiple of `Q^{κ−1}`
for `𝒜_{−κ}`; at `κ ↦ 2κ + 1` this is `O(Q^{2κ})`).

[formalises: v196 Lemma P209] -/
theorem lemmaP209 :
    (∀ κ : ℕ, (Acal (-(κ : ℤ) - 2) : K⟦X⟧) = (1 + X ^ (2 * κ)) * Acal (-(κ : ℤ)) - 2) ∧
    (∀ t : ℕ, (X : K⟦X⟧) ^ (2 * t) * Acal ((t : ℤ) - 2) =
      (1 + X ^ (2 * t)) * Acal t - 2 * X ^ (2 * t)) ∧
    (∀ i : ℤ, (Acal (2 * i) : K⟦X⟧) = ex4 (rk_A195 i)) ∧
    ∀ κ : ℕ, 1 ≤ κ → ∃ c : K⟦X⟧,
      -(Acal (-(κ : ℤ)) : K⟦X⟧) = (κ : K⟦X⟧) - 2 * frakD2 + X ^ (2 * (κ - 1)) * c :=
  ⟨lemmaP209_i, zf_P209_i_pos, zf_P209_ii, lemmaP209_iii⟩

/-- **Corollary 57** (v196). (a) the lattice values with `j ≤ 0`; (b) Ramanujan's identity
`Σ_{n≥0} [(−Q)∞ − 1/(Q; Q²)_{n+1}] = (−Q)∞·(−½ + 𝔇(Q²)) + ½σ(Q)`, from the sum of tails
`(−Q; Q²)∞·𝒜₋₁ = 2𝔇(Q²) − 1 + 2Σ_{i≥1} [(−Q^{2i+1}; Q²)∞ − 1]`; (c) given Theorem 103 of v96,
`P₁ = −½·Σ_{n≥0} Q^{n+1}(Q)_n·Σ_{k=0}^{n} [n; k]`.

Scope: (a) as `corollary57_a` (`K[[s]]`, `Q = s²`). (b) the sum of tails in `K[[s]]`, `Q = s²`
(`zf_cor57_b_tails`), and Ramanujan's identity multiplied by `2` in `K[[Q]]` (`Q = X`,
`zf_cor57_b`; for `2 ≠ 0` this is the identity as stated), `𝔇(Q²) = frakD`. As in v196 it comes
from the sum of tails by `Q ↦ −Q` and Euler's `(−Q)∞(Q; Q²)∞ = 1`. (c) multiplied by `−2`, in
`K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, `P₁ = 𝒩⁻_{(3,1)}` (`Nminus 3 1`); Theorem 103 of
v96 is the formalised `theorem103`, Theorem 206 (b) at `x = 1` is used in base `Q`.

[formalises: v196 Corollary 57] -/
theorem corollary57 (h2 : (2 : K) ≠ 0) :
    ((Acal 0 : K⟦X⟧) = -sigmaStar (X ^ 4) ∧ (Acal (-1) : K⟦X⟧) = -sigmaQ (-X ^ 2) ∧
      (∀ κ : ℕ, (Acal (-((2 * (κ + 1) : ℕ) : ℤ)) : K⟦X⟧) =
        -(2 * (-X ^ 4; X ^ 4)_κ * sigmaStar (X ^ 4)) -
          2 * ∑ i ∈ range (κ + 1), (-X ^ (4 * (i + 1)); X ^ 4)_(κ - i)) ∧
      ∀ κ : ℕ, (Acal (-((2 * κ + 1 : ℕ) : ℤ)) : K⟦X⟧) =
        -((-X ^ 2; X ^ 4)_κ * sigmaQ (-X ^ 2)) -
          2 * ∑ i ∈ range κ, (-X ^ (4 * (i + 1) + 2); X ^ 4)_(κ - 1 - i)) ∧
    (((-X ^ 2 : K⟦X⟧); X ^ 4)_∞ * Acal (-1) =
      2 * frakD2 - 1 + 2 * ∑' i : ℕ, (((-X ^ (4 * i + 6) : K⟦X⟧); X ^ 4)_∞ - 1)) ∧
    HasSum (fun n : ℕ ↦ 2 * ((((-X : K⟦X⟧)); X)_∞ - (((X : K⟦X⟧); X ^ 2)_(n + 1))⁻¹))
      (((-X : K⟦X⟧); X)_∞ * (2 * frakD - 1) + sigmaQ X) ∧
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n *
      ∑ k ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n k) (-(2 * Nminus 3 1)) :=
  ⟨corollary57_a, zf_cor57_b_tails, zf_cor57_b, zf_cor57_c h2⟩

end MockTheta.ZS
