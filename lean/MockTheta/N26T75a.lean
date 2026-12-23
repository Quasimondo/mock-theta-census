module

public import MockTheta.N26T75
public import MockTheta.T5078d
public import MockTheta.LemmaP39
import Mathlib.Tactic

/-!
# Theorem 75 (a) of v77, second equality, and Lemma P39 of v73 over `ℂ`

For `0 < |Q| < 1`, with the objects of v72/v73 over `ℂ` (`q` for `Q`):

`𝔨 = Σ_{k≥0} (−1)ᵏq^{−(k+1)²}τ_{2k+1}` (`n26_t75_frk`),  `Y = −𝔨 + ½(−q; q)∞` (`n26_t75_Y`),

`X = 𝔰 + (−q; q)∞·𝔐` (`n18_X`), the frame `U₊`, `U₋` as series in `q` (`T5.cUp`, `T5.cUm`).

* `n26_t75_weighted`: `(q; q²)∞·Σ_k (−1)ᵏq^{k²+k}c_k/(q; q)_{2k+1}
  = Σ_n (−1)ⁿq^{n²+n}/(q²; q²)_n·Σ_k [n; k]_{q²}q^{n−k}c_k` for bounded weights `c` (v73, proof of
  Lemma P39), by absolute convergence;
* `n26_t75_frk_eq`: summation by parts, `𝔨 = −Σ_l (−1)ˡq^{l²+l}ω_l/(q; q)_{2l+1}`;
* `n26_t75_lemmaP39`: **Lemma P39** of v73 over `ℂ`, `𝔨 = −(−q; q)∞·Λ` (the formal statement is
  `MockTheta.V73.lemmaP39`; its finite parts `V73.omg_succ`, `V73.G_succ` are reused);
* `n26_t75_frame65`: the identity from the proof of Theorem 65 of v73,
  `(−Ψ₀, Q·Ψ₁) = 2(−Q; Q)∞·[(𝒮/(Q²; Q²)∞)·U₊ + Y·U₋]`;
* `n26_theorem75_a`: `X·U₊ + Y·U₋ = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q; Q)∞)`, by Theorem 66 of v73
  (`n18_theorem66`), Lemma P37, Proposition U and the Casoratians of Lemma P38 over `ℂ`
  (`T5.t5d_frame`);
* `n26_theorem75`: parts (a, second equality), (b), (c) together.

The first equality of (a), `(Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋`, is Theorem 67 of v73 (kernel and state
integrals below the axis); `Ψ₁°`, `Ψ₀°` are not defined here.
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.Analytic QSeries.Identities MockTheta.N14 MockTheta.N18

variable {q : ℂ}

/-! ### The weighted sum of the proof of Lemma P39 -/

/-- `(q; q²)∞·Σ_k (−1)ᵏq^{k²+k}c_k/(q; q)_{2k+1}
= Σ_n (−1)ⁿq^{n²+n}/(q²; q²)_n·Σ_k [n; k]_{q²}q^{n−k}c_k` for bounded weights `c`. -/
theorem n26_t75_weighted (hq : ‖q‖ < 1) (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (q ^ 2) (q ^ 2) n *
        ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * (q ^ (n - k) * c k))
      (qPochhammerInf q (q ^ 2) *
        ∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2 + k) * c k / qPochhammer q q (2 * k + 1)) := by
  have hq2 := T5.t5d_sq hq
  have hP : ∀ m, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := qPochhammer_self_ne_zero hq2
  have hQQ : ∀ m, qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  set F : ℕ × ℕ → ℂ := fun x ↦ (-1) ^ (x.1 + x.2) *
      q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * x.2) * c x.1 /
        (qPochhammer (q ^ 2) (q ^ 2) x.1 * qPochhammer (q ^ 2) (q ^ 2) x.2) with hF
  -- rows: Euler's identity in the base `q²`
  have hrow : ∀ k : ℕ, HasSum (fun m ↦ F (k, m)) (qPochhammerInf q (q ^ 2) *
      ((-1) ^ k * q ^ (k ^ 2 + k) * c k / qPochhammer q q (2 * k + 1))) := by
    intro k
    have hE := (hasSum_qPochhammerInf_euler' hq2 (q * (q ^ 2) ^ (k + 1))).mul_left
      ((-1) ^ k * q ^ (k ^ 2 + k) * c k / qPochhammer (q ^ 2) (q ^ 2) k)
    have hsplit := V73.qPoch_split q 1 k le_rfl
    have hO : qPochhammer q (q ^ 2) (k + 1) ≠ 0 := by
      intro h; apply hQQ (2 * k + 1); rw [hsplit, h, zero_mul]
    have hA : qPochhammerInf q (q ^ 2) *
        ((-1) ^ k * q ^ (k ^ 2 + k) * c k / qPochhammer q q (2 * k + 1)) =
        (-1) ^ k * q ^ (k ^ 2 + k) * c k / qPochhammer (q ^ 2) (q ^ 2) k *
          qPochhammerInf (q * (q ^ 2) ^ (k + 1)) (q ^ 2) := by
      rw [qPochhammerInf_eq_qPochhammer_mul q hq2 (k + 1), hsplit]
      have := hP k
      field_simp
    rw [hA]
    convert hE using 2 with m
    rw [eulerCoeff, hF]
    dsimp only
    have hc2 := T5.t5d_c2 m
    have e1 : q ^ (k ^ 2 + k) * ((q ^ 2) ^ m.choose 2 * (q * (q ^ 2) ^ (k + 1)) ^ m) =
        q ^ (k ^ 2 + k + m ^ 2 + 2 * k * m + 2 * m) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      rw [← hc2]; ring
    have := hP k
    have := hP m
    rw [← e1, pow_add (-1 : ℂ)]
    field_simp
  -- the double sum converges absolutely
  set r := ‖q‖
  have hD0 := qPochhammerInf_norm_pos hq2
  set D := qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖
  have hD : Summable F := by
    refine Summable.of_norm_bounded (g := fun x : ℕ × ℕ ↦ C * (r ^ x.1 / D * (r ^ x.2 / D))) ?_
      fun x ↦ ?_
    · exact (Summable.mul_of_nonneg
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const D)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const D)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
    · rw [hF]
      dsimp only
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow]
      have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq2 x.1
      have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq2 x.2
      have he : r ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * x.2) ≤ r ^ x.1 * r ^ x.2 := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc r ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * x.2) * ‖c x.1‖ /
            (‖qPochhammer (q ^ 2) (q ^ 2) x.1‖ * ‖qPochhammer (q ^ 2) (q ^ 2) x.2‖)
          ≤ r ^ x.1 * r ^ x.2 * C / (D * D) := by
            have := hc x.1
            gcongr
        _ = _ := by ring
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  -- the antidiagonals
  have hanti : ∀ n : ℕ, ∑ x ∈ antidiagonal n, F x =
      (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (q ^ 2) (q ^ 2) n *
        ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * (q ^ (n - k) * c k) := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.mp hk
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [show k + m - k = m by omega, hF]
    dsimp only
    have hch := qChoose_mul_qPochhammer_mul_qPochhammer (q := q ^ 2) (show k ≤ k + m by omega)
    rw [show k + m - k = m by omega] at hch
    have e : q ^ (k ^ 2 + k + m ^ 2 + 2 * k * m + 2 * m) =
        q ^ ((k + m) ^ 2 + (k + m)) * q ^ m := by
      rw [← pow_add]; congr 1; ring
    rw [e, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (hP k) (hP m)) (hP (k + m)), ← hch]
    ring
  simp only [hanti] at h2
  rw [← h1.tsum_eq, tsum_mul_left] at h2
  exact h2

/-! ### `𝔨`, `Y` and the summation by parts -/

/-- `𝔨 = Σ_{k≥0} (−1)ᵏq^{−(k+1)²}τ_{2k+1}` (v72). -/
noncomputable def n26_t75_frk (q : ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * (q ^ ((k + 1) ^ 2))⁻¹ * n18_tau q (2 * k + 1)

/-- `Y = −𝔨 + ½(−q; q)∞` (v72). -/
noncomputable def n26_t75_Y (q : ℂ) : ℂ := -n26_t75_frk q + 1 / 2 * qPochhammerInf (-q) q

/-- `D_l = q^{l(2l+1)}/(q; q)_{2l+1}`, the sum of the terms `2l` and `2l + 1` of the Euler series
`Σ_m q^{m(m+1)/2}/(q; q)_m`. -/
noncomputable def n26_t75_D (q : ℂ) (l : ℕ) : ℂ :=
  q ^ (2 * l + 1).choose 2 / qPochhammer q q (2 * l + 1)

/-- Two consecutive terms of the Euler series: for even `N = 2l`,
`q^{N(N+1)/2}/(q; q)_N + q^{(N+1)(N+2)/2}/(q; q)_{N+1} = D_l`. -/
theorem n26_t75_pair (hq : ‖q‖ < 1) (l N N' : ℕ) (hN : N = 2 * l) (hN' : N' = N + 1) :
    q ^ (N + 1).choose 2 / qPochhammer q q N + q ^ (N' + 1).choose 2 / qPochhammer q q N' =
      n26_t75_D q l := by
  subst hN' hN
  have hP1 := qPochhammer_self_ne_zero hq (2 * l)
  have hP2 := qPochhammer_self_ne_zero hq (2 * l + 1)
  have hs : qPochhammer q q (2 * l + 1) = qPochhammer q q (2 * l) * (1 - q * q ^ (2 * l)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer]
  have hd : 1 - q * q ^ (2 * l) ≠ 0 := by
    rw [hs] at hP2; exact right_ne_zero_of_mul hP2
  have c1 : (2 * l + 1 + 1).choose 2 = (2 * l + 1).choose 2 + (2 * l + 1) :=
    choose_two_succ' (2 * l + 1)
  rw [n26_t75_D, c1, hs, pow_add, pow_succ q (2 * l)]
  generalize (2 * l + 1).choose 2 = E
  generalize qPochhammer q q (2 * l) = P at hP1 ⊢
  rw [mul_comm q] at hd ⊢
  generalize q ^ (2 * l) * q = X at hd ⊢
  generalize q ^ E = Y
  field_simp
  ring

/-- `τ_{2k+1} = Σ_{l>k} D_l`. -/
theorem n26_t75_hasSum_tau (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun i : ℕ ↦ n26_t75_D q (k + 1 + i)) (n18_tau q (2 * k + 1)) := by
  set f : ℕ → ℂ := fun i ↦
    q ^ (2 * k + 1 + 1 + i + 1).choose 2 / qPochhammer q q (2 * k + 1 + 1 + i) with hf
  have hs : Summable f :=
    (n18_hasSum_e hq).summable.comp_injective (add_right_injective (2 * k + 1 + 1))
  have hi1 : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by simpa using h
  have hi2 : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by simpa using h
  have h1 : HasSum (fun i : ℕ ↦ f (2 * i)) (∑' i : ℕ, f (2 * i)) :=
    (hs.comp_injective hi1).hasSum
  have h2 : HasSum (fun i : ℕ ↦ f (2 * i + 1)) (∑' i : ℕ, f (2 * i + 1)) :=
    (hs.comp_injective hi2).hasSum
  have h3 := h1.add h2
  have h4 : n18_tau q (2 * k + 1) = ∑' i : ℕ, f (2 * i) + ∑' i : ℕ, f (2 * i + 1) :=
    (HasSum.even_add_odd (f := f) h1 h2).tsum_eq
  rw [h4]
  refine h3.congr_fun fun i ↦ ?_
  exact (n26_t75_pair hq (k + 1 + i) (2 * k + 1 + 1 + 2 * i) (2 * k + 1 + 1 + (2 * i + 1))
    (by omega) (by omega)).symm

/-- `Σ_{k<l} (−1)ᵏq^{−(k+1)²} = −(−1)ˡq^{−l²}ω_l`. -/
theorem n26_t75_sumA (hq0 : q ≠ 0) (l : ℕ) :
    ∑ k ∈ range l, (-1) ^ k * (q ^ ((k + 1) ^ 2))⁻¹ =
      -(-1) ^ l * (q ^ (l ^ 2))⁻¹ * V73.omg q l := by
  induction l with
  | zero => simp [V73.omg_zero]
  | succ l ih =>
    rw [sum_range_succ, ih, V73.omg_succ]
    have ez : q ^ ((l + 1) ^ 2) = q ^ (l ^ 2) * q ^ (2 * l + 1) := by
      rw [← pow_add]; congr 1; ring
    have h1 : q ^ (l ^ 2) ≠ 0 := pow_ne_zero _ hq0
    have h2 : q ^ (2 * l + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [ez, pow_succ (-1 : ℂ) l]
    field_simp
    ring

/-- Summation by parts in `𝔨` (v73, proof of Lemma P39): the series of `𝔨` converges and
`𝔨 = −Σ_l (−1)ˡq^{l²+l}ω_l/(q; q)_{2l+1}`, `ω_l = Σ_{j<l} (−1)ʲq^{2lj−j²}`. -/
theorem n26_t75_frk_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ (-1) ^ k * (q ^ ((k + 1) ^ 2))⁻¹ * n18_tau q (2 * k + 1)) ∧
    HasSum (fun l : ℕ ↦ (-1) ^ l * q ^ (l ^ 2 + l) * V73.omg q l / qPochhammer q q (2 * l + 1))
      (-n26_t75_frk q) := by
  set c : ℕ → ℂ := fun k ↦ (-1) ^ k * (q ^ ((k + 1) ^ 2))⁻¹ with hc
  set F : ℕ × ℕ → ℂ := fun x ↦ c x.1 * n26_t75_D q (x.1 + 1 + x.2) with hF
  have hδ := qPochhammerInf_norm_pos hq
  -- the double series converges absolutely
  have hFs : Summable F := by
    have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
    have hs := hg.mul_of_nonneg (hg.div_const (qPochhammerInf ‖q‖ ‖q‖))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hs fun x ↦ ?_
    obtain ⟨k, i⟩ := x
    have hk : q ^ ((k + 1) ^ 2) ≠ 0 := pow_ne_zero _ hq0
    have hP := qPochhammer_self_ne_zero hq (2 * (k + 1 + i) + 1)
    have hch : (2 * (k + 1 + i) + 1).choose 2 =
        (k + 1) ^ 2 + ((k + 1) ^ 2 + 2 * i ^ 2 + 4 * (k + 1) * i + (k + 1 + i)) := by
      rw [V73.choose_odd']; ring
    have e : F (k, i) = (-1) ^ k * q ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 4 * (k + 1) * i + (k + 1 + i)) /
        qPochhammer q q (2 * (k + 1 + i) + 1) := by
      simp only [hF, hc, n26_t75_D]
      rw [hch, pow_add]
      generalize q ^ ((k + 1) ^ 2) = A at hk ⊢
      generalize q ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 4 * (k + 1) * i + (k + 1 + i)) = B
      generalize qPochhammer q q (2 * (k + 1 + i) + 1) = P at hP ⊢
      field_simp
    rw [e, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq (2 * (k + 1 + i) + 1)
    have h3 : ‖q‖ ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 4 * (k + 1) * i + (k + 1 + i)) ≤
        ‖q‖ ^ k * ‖q‖ ^ i := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 4 * (k + 1) * i + (k + 1 + i)) /
          ‖qPochhammer q q (2 * (k + 1 + i) + 1)‖
        ≤ ‖q‖ ^ k * ‖q‖ ^ i / qPochhammerInf ‖q‖ ‖q‖ := by gcongr
      _ = ‖q‖ ^ k * (‖q‖ ^ i / qPochhammerInf ‖q‖ ‖q‖) := by ring
  -- rows
  have hR := hFs.hasSum.prod_fiberwise fun k ↦ (n26_t75_hasSum_tau hq k).mul_left (c k)
  -- antidiagonals
  have hA : HasSum (fun n : ℕ ↦ n26_t75_D q (n + 1) * ∑ k ∈ range (n + 1), c k) (∑' x, F x) := by
    have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hFs.hasSum
    have h3 := h2.sigma fun n ↦ hasSum_fintype _
    refine h3.congr_fun fun n ↦ ?_
    change _ = ∑ x : antidiagonal n, F x.1
    rw [Finset.sum_coe_sort (antidiagonal n) F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 + (n - k) = n + 1 := by
      have := mem_range.mp hk
      omega
    simp only [hF]
    rw [hkn]; ring
  have hfrk : n26_t75_frk q = ∑' x, F x := hR.tsum_eq
  refine ⟨hR.summable, ?_⟩
  set g : ℕ → ℂ := fun l ↦
    (-1) ^ l * q ^ (l ^ 2 + l) * V73.omg q l / qPochhammer q q (2 * l + 1) with hg
  have hA' : HasSum (fun n : ℕ ↦ g (n + 1)) (-n26_t75_frk q) := by
    rw [hfrk]
    refine hA.neg.congr_fun fun n ↦ ?_
    have hP := qPochhammer_self_ne_zero hq (2 * (n + 1) + 1)
    have hk : q ^ ((n + 1) ^ 2) ≠ 0 := pow_ne_zero _ hq0
    have hs2 : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    have hpw : q ^ (2 * (n + 1) + 1).choose 2 =
        q ^ ((n + 1) ^ 2) * q ^ ((n + 1) ^ 2 + (n + 1)) := by
      rw [← pow_add, V73.choose_odd']; congr 1; ring
    simp only [hg, hc]
    rw [n26_t75_sumA hq0 (n + 1), n26_t75_D, hpw]
    field_simp
  have h0 := HasSum.zero_add (f := g) hA'
  have hg0 : g 0 = 0 := by simp [hg, V73.omg_zero]
  rwa [hg0, zero_add] at h0

/-- `|ω_k| ≤ 1/(1 − |q|)`. -/
theorem n26_t75_norm_omg (hq : ‖q‖ < 1) (k : ℕ) : ‖V73.omg q k‖ ≤ (1 - ‖q‖)⁻¹ := by
  rw [V73.omg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ range k, ‖(-1 : ℂ) ^ l * q ^ (l * (2 * k - l))‖
      ≤ ∑ l ∈ range k, ‖q‖ ^ l := by
        refine sum_le_sum fun l hl ↦ ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
        have := mem_range.mp hl
        exact Nat.le_mul_of_pos_right l (by omega)
    _ ≤ (1 - ‖q‖)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
        exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
          fun _ _ ↦ by positivity

/-- **Lemma P39** of v73 over `ℂ`: `𝔨 = −(−q; q)∞·Λ` for `0 < |q| < 1`, with
`Λ = Σ_{j≥1} (−1)ʲq^{j²+j}/((q; q)_j(1 + qʲ))` (`T5.cLam`). -/
theorem n26_t75_lemmaP39 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n26_t75_frk q = -(qPochhammerInf (-q) q * T5.cLam q) := by
  have hq2 := T5.t5d_sq hq
  have hw := n26_t75_weighted hq (V73.omg q) (n26_t75_norm_omg hq)
  rw [(n26_t75_frk_eq hq0 hq).2.tsum_eq] at hw
  have h1 := (hasSum_nat_add_iff' 1).mpr hw
  have hΛ : T5.cLam q = qPochhammerInf q (q ^ 2) * -n26_t75_frk q := by
    rw [T5.cLam]
    refine (h1.congr_fun fun m ↦ ?_).tsum_eq.trans ?_
    · rw [V73.G_succ, V73.qPoch_sq_split,
        show qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) by
          rw [qPochhammer_succ']; ring]
      have hne : qPochhammer (-q) q m ≠ 0 := by
        intro h0
        apply qPochhammer_self_ne_zero hq2 m
        rw [V73.qPoch_sq_split, h0, mul_zero]
      have h3 := qPochhammer_self_ne_zero hq (m + 1)
      have h4 : (1 : ℂ) + q ^ (m + 1) ≠ 0 := by
        intro h0
        apply qPochhammer_self_ne_zero hq2 (m + 1)
        rw [V73.qPoch_sq_split, show qPochhammer (-q) q (m + 1) =
          qPochhammer (-q) q m * (1 + q ^ (m + 1)) by rw [qPochhammer_succ']; ring, h0]
        ring
      field_simp
    · simp [V73.omg_zero]
  have hOM := T5.t5d_qodd_mul hq
  linear_combination qPochhammerInf (-q) q * hΛ - n26_t75_frk q * hOM

/-! ### The identifications with the objects of `MockTheta.T5078d` -/

/-- `Ψ_i` of `MockTheta.N14T74a` is `Ψ_i` of `MockTheta.T5078`. -/
theorem n26_t75_Psi_eq (q : ℂ) (i : ℤ) : n14_Psi q i = T5.cPsi q i := by
  have ha : n14_alpha q = T5.calpha q := by
    funext n; simp [n14_alpha, T5.calpha, T5.t5_w]
  rw [n14_Psi, T5.cPsi, T5.t5_N]
  refine tsum_congr fun j ↦ ?_
  rw [n14_Psit, T5.t5_t, ha]

/-- `𝒮` of `MockTheta.T5078d` is `𝒮` of `MockTheta.N18T66`. -/
theorem n26_t75_cSS_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : T5.cSS q = n18_calS q := by
  have hs := (n18_theorem66 hq0 hq).2.2.2
  rw [n18_calS, hs.tsum_eq_zero_add, T5.cSS]
  simp only [n18_bt, range_zero, sum_empty, mul_zero, zero_div, zero_add]
  refine tsum_congr fun j ↦ ?_
  rw [V76C.cbeta_nat]
  have e : ∑ m ∈ range (j + 1), q ^ (-zTri (m : ℤ)) =
      ∑ m ∈ range (j + 1), (q ^ (m + 1).choose 2)⁻¹ := sum_congr rfl fun m _ ↦ by
    rw [V76C.zTri_nat, zpow_neg, zpow_natCast]
  rw [e]

/-! ### Theorem 75 (a) -/

variable {Q : ℂ}

/-- The identity from the proof of Theorem 65 of v73 over `ℂ`:
`(−Ψ₀, Q·Ψ₁) = 2(−Q; Q)∞·[(𝒮/(Q²; Q²)∞)·U₊ + Y·U₋]`. -/
theorem n26_t75_frame65 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (-n14_Psi Q 0, Q * n14_Psi Q 1) = (2 * qPochhammerInf (-Q) Q) •
      ((n18_calS Q / qPochhammerInf (Q ^ 2) (Q ^ 2)) • T5.cUp Q + n26_t75_Y Q • T5.cUm Q) := by
  have hM : qPochhammerInf (-Q) Q ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  set G : ℤ → ℂ := fun i ↦ -(-1) ^ i * Q ^ zChoose2 i *
    (T5.cPsi Q (-i) + 0 * V76C.cnu Q (-i) + 0 * V76C.cUps Q (-i)) /
      (2 * qPochhammerInf (-Q) Q) with hG
  have hF := T5.t5d_frame hQ0 hQ 0 0 G fun i ↦ rfl
  have hY : n26_t75_Y Q =
      qPochhammerInf (-Q) Q * (1 / 2 + T5.cLam Q) + 0 / 2 * qPochhammerInf Q Q := by
    rw [n26_t75_Y, n26_t75_lemmaP39 hQ0 hQ]; ring
  have hX : n18_calS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) =
      T5.cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - 0 / 2 * qPochhammerInf Q (Q ^ 2) ^ 2 := by
    rw [n26_t75_cSS_eq hQ0 hQ]; ring
  have hm1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  have e0 : G 0 = -n14_Psi Q 0 / (2 * qPochhammerInf (-Q) Q) := by
    simp only [hG]
    rw [show zChoose2 0 = 0 by decide, n26_t75_Psi_eq]
    simp only [neg_zero, zpow_zero]
    ring
  have e1 : G (-1) = Q * n14_Psi Q 1 / (2 * qPochhammerInf (-Q) Q) := by
    simp only [hG]
    rw [show zChoose2 (-1) = 1 by decide, n26_t75_Psi_eq, hm1]
    simp only [neg_neg, zpow_one]
    ring
  rw [hX, hY, ← hF, e0, e1, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  congr 1 <;> field_simp

/-- **Theorem 75 (a)** (v77), the second equality: with `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i` and `q = Q`,
`X·U₊ + Y·U₋ = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q; Q)∞)`.

Scope: `Q ∈ ℂ`, `0 < |Q| < 1`. `X = 𝔰 + (−Q; Q)∞·𝔐` is `n18_X` and `Y = −𝔨 + ½(−Q; Q)∞` is
`n26_t75_Y` (the sums of tails of v72 as `tsum`s; the series of `𝔨` converges, second clause);
`U₊ = (h_e, −Q^{3/4}h′_o)`, `U₋ = (Q^{1/4}h_o, Q·h′_e)` of v72 are written as series in `Q`
(`MockTheta.T5.cUp`, `MockTheta.T5.cUm`); `Ψ̂_i` is `n26_t75_PsiHat`. The first equality of (a),
`(Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋`, is Theorem 67 of v73 and is not part of this statement (`Ψ₁°`, `Ψ₀°`
are defined through kernel and state integrals). No hypotheses: Theorem 66 is `n18_theorem66`;
Lemmas P37, P38 (iii), P39 and Proposition U are used over `ℂ` (`T5.t5d_frame`,
`n26_t75_lemmaP39`).
[formalises: v77 Theorem 75 (a, second equality)] -/
theorem n26_theorem75_a (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    n18_X Q • T5.cUp Q + n26_t75_Y Q • T5.cUm Q =
      (-n26_t75_PsiHat Q 0 / (2 * qPochhammerInf (-Q) Q),
        Q * n26_t75_PsiHat Q 1 / (2 * qPochhammerInf (-Q) Q)) ∧
    Summable (fun k : ℕ ↦ (-1) ^ k * (Q ^ ((k + 1) ^ 2))⁻¹ * n18_tau Q (2 * k + 1)) := by
  refine ⟨?_, (n26_t75_frk_eq hQ0 hQ).1⟩
  set a : ℂ := -(n14_frakm Q - n26_t75_chat Q) with ha
  set G : ℤ → ℂ := fun i ↦ -(-1) ^ i * Q ^ zChoose2 i *
    (T5.cPsi Q (-i) + a * V76C.cnu Q (-i) + 0 * V76C.cUps Q (-i)) /
      (2 * qPochhammerInf (-Q) Q) with hG
  have hF := T5.t5d_frame hQ0 hQ a 0 G fun i ↦ rfl
  have hX : n18_X Q = T5.cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) -
      a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2 := by
    rw [(n18_theorem66 hQ0 hQ).1, n26_t75_cSS_eq hQ0 hQ, ha, n26_t75_chat]; ring
  have hY : n26_t75_Y Q =
      qPochhammerInf (-Q) Q * (1 / 2 + T5.cLam Q) + 0 / 2 * qPochhammerInf Q Q := by
    rw [n26_t75_Y, n26_t75_lemmaP39 hQ0 hQ]; ring
  have hm1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  have e0 : G 0 = -n26_t75_PsiHat Q 0 / (2 * qPochhammerInf (-Q) Q) := by
    simp only [hG]
    rw [show zChoose2 0 = 0 by decide, n26_t75_PsiHat, n26_t75_Psi_eq, ha]
    simp only [neg_zero, zpow_zero]
    ring
  have e1 : G (-1) = Q * n26_t75_PsiHat Q 1 / (2 * qPochhammerInf (-Q) Q) := by
    simp only [hG]
    rw [show zChoose2 (-1) = 1 by decide, n26_t75_PsiHat, n26_t75_Psi_eq, ha, hm1]
    simp only [neg_neg, zpow_one]
    ring
  rw [hX, hY, ← hF, e0, e1]

/-- **Theorem 75** (v77), without the first equality of (a): with `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i`,
`ĉ = φ_ev/(4J₁³)` and `q = Q`:

* (a) `X·U₊ + Y·U₋ = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q; Q)∞)`;
* (b) for `|q| < |z| < 1`: `Σ_i zⁱq^{i(i−1)/2}·Ψ̂_i = E(z)·[ĉ − (J₁³/(4ψ²))·T(z)²]
  = (q/z; q)∞·(J₁³/(4ψ²))·[T₊·j(−z; q) − j(z; q)²/j(−z; q)]`,
  `T₊ = ½[T(q^{1/2})² + T(−q^{1/2})²]`, and `𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})]`;
* (c) for all `i ∈ ℤ`: `q^{i(i−1)/2}·Ψ̂_i = ĉ·q^{i(i−1)/2}·ν_i − ((−1)ⁱ/(2ψ))·Λ_i`.

Scope: `q, z ∈ ℂ`, `0 < |q| < 1`; the statements and notation of `n26_theorem75_a`,
`n26_theorem75_b`, `n26_theorem75_c` (`q^{1/2}` is any `r` with `r² = q`; sums over `ℤ` as
`HasSum`; `U_±` of v72 as series in `Q`; `X`, `Y` with the sums of tails of v72 as `tsum`s). The
first equality of (a), `(Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋` (Theorem 67 of v73), is not part of this
statement; no hypotheses are assumed.
[formalises: v77 Theorem 75 (a second equality, b and c)] -/
theorem n26_theorem75 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℂ} (hrq : r ^ 2 = q) :
    (n18_X q • T5.cUp q + n26_t75_Y q • T5.cUm q =
        (-n26_t75_PsiHat q 0 / (2 * qPochhammerInf (-q) q),
          q * n26_t75_PsiHat q 1 / (2 * qPochhammerInf (-q) q)) ∧
      Summable (fun k : ℕ ↦ (-1) ^ k * (q ^ ((k + 1) ^ 2))⁻¹ * n18_tau q (2 * k + 1))) ∧
    ((∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * n26_t75_PsiHat q i)
        (qPochhammerInf (q / z) q * n14_j (-z) q * (n26_t75_chat q -
          qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2)) ∧
      qPochhammerInf (q / z) q * n14_j (-z) q * (n26_t75_chat q -
          qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2) =
        qPochhammerInf (q / z) q * (qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2)) *
          (1 / 2 * (n14_T q r ^ 2 + n14_T q (-r) ^ 2) * n14_j (-z) q -
            n14_j z q ^ 2 / n14_j (-z) q)) ∧
      n14_frakm q - n26_t75_chat q = 1 / 2 * (n14_m 1 q r + n14_m 1 q (-r))) ∧
    ∀ i : ℤ, q ^ zChoose2 i * n26_t75_PsiHat q i =
      n26_t75_chat q * q ^ zChoose2 i * V76C.cnu q i -
        (-1) ^ i / (2 * n14_psi q) * n14_Lambda q i :=
  ⟨n26_theorem75_a hq0 hq, n26_theorem75_b hq0 hq hrq, n26_theorem75_c hq0 hq⟩

end MockTheta.N26
