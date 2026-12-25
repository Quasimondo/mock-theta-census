module

public import MockTheta.K142P114
public import MockTheta.Durfee
import Mathlib.Tactic

/-!
# Lemma P115 of v142: the Durfee sum of the finitized characters `X_L(r, s)`

In `K⸨X⸩` with a base `q` (`v(q) = exp(−e)`, `e > 0`, `V73.IsBase`), for all integers `r, s`:

  `Σ_{L≥0, L≡r−s mod 2} q^{(L²−(r−s)²)/4}·X_L(r, s)/(q)_L = N(s, 2r)/(q)∞`,

`N(ρ, σ) = Σ_{n∈ℤ} [q^{n(45n+9ρ−5σ)} − q^{(5n+ρ)(9n+σ)}]`. This is the addendum's identity
divided by `Q^{(r−s)²/4}`, so that all exponents are integers.

The proof is the addendum's: the Durfee rectangle identity in the form `kf_cauchyZ`
(`Σ_L q^{(L²−d²)/4}[L; (L−d)/2]/(q)_L = 1/(q)∞` for every integer `d`, from `V152.cauchyQ`), and
the interchange of the sums over `L` and `k` in the summable double family `kf_DF`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73 MockTheta.V152

variable {K : Type*} [Field K] {q : K⸨X⸩} {e : ℤ}

/-! ## The Durfee sum for every integer `d` -/

lemma kf_v_gb (hB : IsBase q e) (L : ℕ) (j : ℤ) : Valued.v (kf_gb q L j) ≤ 1 := by
  unfold kf_gb
  split_ifs with h
  · rw [Int.toNat_natCast]
    rcases le_or_gt j.toNat L with hj | hj
    · have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hj
      have h1 := congrArg Valued.v hP
      rw [map_mul, map_mul, hB.v_poch, hB.v_poch, hB.v_poch, mul_one, mul_one] at h1
      exact h1.le
    · rw [qChoose_eq_zero_of_lt hj, map_zero]; exact zero_le
  · rw [map_zero]; exact zero_le

/-- `c_d(L) = q^{(L²−d²)/4}·[L; (L−d)/2]/(q)_L` for `L ≡ d mod 2`, and `0` otherwise. -/
noncomputable def kf_cz (q : K⸨X⸩) (d : ℤ) (L : ℕ) : K⸨X⸩ :=
  if (2 : ℤ) ∣ (L : ℤ) - d then
    q ^ (((L : ℤ) ^ 2 - d ^ 2) / 4) * kf_gb q L (((L : ℤ) - d) / 2) / (q; q)_L
  else 0

/-- The Durfee rectangle identity: `Σ_L c_d(L) = 1/(q)∞` for every integer `d`. -/
lemma kf_cauchyZ (hB : IsBase q e) (d : ℤ) : HasSum (kf_cz q d) (1 / (q; q)_∞) := by
  set N := d.natAbs with hN
  have hNd : (N : ℤ) = |d| := (Int.abs_eq_natAbs d).symm
  have hg : Injective (fun n : ℕ ↦ 2 * n + N) := fun a b h ↦ by simp at h; omega
  have hf : ∀ L ∉ Set.range (fun n : ℕ ↦ 2 * n + N), kf_cz q d L = 0 := by
    intro L hL
    unfold kf_cz
    split_ifs with h2
    · obtain ⟨t, ht⟩ := h2
      have : kf_gb q L (((L : ℤ) - d) / 2) = 0 := by
        by_contra hne
        have := kf_gb_ne_zero q hne
        refine hL ⟨(L - N) / 2, ?_⟩
        simp only
        rcases abs_cases d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      rw [this, mul_zero, zero_div]
    · rfl
  rw [← hg.hasSum_iff hf]
  convert cauchyQ hB N using 1
  funext n
  simp only [Function.comp_apply, kf_cz]
  have h2 : (2 : ℤ) ∣ ((2 * n + N : ℕ) : ℤ) - d := ⟨n + (N - d) / 2, by
    push_cast; rcases abs_cases d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩
  simp only [h2, ↓reduceIte]
  have hE : (((2 * n + N : ℕ) : ℤ) ^ 2 - d ^ 2) / 4 = ((n ^ 2 + n * N : ℕ) : ℤ) := by
    have hsq : d ^ 2 = (N : ℤ) ^ 2 := by rw [hNd, sq_abs]
    rw [hsq, show ((2 * n + N : ℕ) : ℤ) ^ 2 - (N : ℤ) ^ 2 = 4 * ((n ^ 2 + n * N : ℕ) : ℤ) by
      push_cast; ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  obtain ⟨a, ha, hab, hq⟩ : ∃ a, a ≤ 2 * n + N ∧
      ((a = n + N ∧ 2 * n + N - a = n) ∨ (a = n ∧ 2 * n + N - a = n + N)) ∧
      kf_gb q (2 * n + N : ℕ) ((((2 * n + N : ℕ) : ℤ) - d) / 2) = qChoose q (2 * n + N) a := by
    rcases le_or_gt 0 d with hd | hd
    · refine ⟨n, by omega, Or.inr ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) - d) / 2 = ((n : ℕ) : ℤ) by push_cast; omega, kf_gb_nat]
    · refine ⟨n + N, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) - d) / 2 = ((n + N : ℕ) : ℤ) by push_cast; omega,
        kf_gb_nat]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) ha
  have hc : qChoose q (2 * n + N) a ≠ 0 := fun h ↦
    hB.poch_ne_zero (2 * n + N) (by rw [← hP, h]; ring)
  rw [hE, zpow_natCast, hq, ← hP]
  have h1 := hB.poch_ne_zero n
  have h2 := hB.poch_ne_zero (n + N)
  rcases hab with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rw [h3] <;> field_simp

/-! ## The double family -/

/-- `q^{45k²+ck+c₀}·c_{c₁+10k}(L)`, the term `(L, k)` of the double sums of the proof. -/
noncomputable def kf_DF (q : K⸨X⸩) (c c₀ c₁ : ℤ) (p : ℕ × ℤ) : K⸨X⸩ :=
  q ^ (45 * p.2 ^ 2 + c * p.2 + c₀) * kf_cz q (c₁ + 10 * p.2) p.1

lemma kf_DF_col (hB : IsBase q e) (c c₀ c₁ k : ℤ) :
    HasSum (fun L : ℕ ↦ kf_DF q c c₀ c₁ (L, k)) (q ^ (45 * k ^ 2 + c * k + c₀) * (1 / (q; q)_∞)) :=
  (kf_cauchyZ hB (c₁ + 10 * k)).mul_left (q ^ (45 * k ^ 2 + c * k + c₀))

/-- The integer bound behind the summability: with `n₂ − n₁ = c₁ + 10k`, `n₁, n₂ ≥ 0`,
`45k² + ck + c₀ + n₁n₂ ≥ k² + n₁ + n₂ − C`. -/
lemma kf_bound (k n₁ n₂ c c₀ c₁ : ℤ) (h1 : 0 ≤ n₁) (h2 : 0 ≤ n₂) (hd : n₂ - n₁ = c₁ + 10 * k) :
    k ^ 2 + (n₁ + n₂) - (c ^ 2 + c₀ ^ 2 + c₁ ^ 2 + 30) ≤ 45 * k ^ 2 + c * k + c₀ + n₁ * n₂ := by
  have hc : 0 ≤ 43 * k ^ 2 + c * k + c ^ 2 := by nlinarith [sq_nonneg (c + 2 * k), sq_nonneg k]
  have hc₀ : -c₀ ≤ c₀ ^ 2 + 1 := by nlinarith [sq_nonneg (c₀ + 1)]
  have hk : 10 * k ≤ k ^ 2 + 25 := by nlinarith [sq_nonneg (k - 5)]
  have hk' : -(10 * k) ≤ k ^ 2 + 25 := by nlinarith [sq_nonneg (k + 5)]
  have hc₁ : c₁ ≤ c₁ ^ 2 + 1 := by nlinarith [sq_nonneg (c₁ - 1)]
  have hc₁' : -c₁ ≤ c₁ ^ 2 + 1 := by nlinarith [sq_nonneg (c₁ + 1)]
  have key : n₁ + n₂ - n₁ * n₂ ≤ c₁ ^ 2 + k ^ 2 + 27 := by
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; nlinarith
    rcases eq_or_lt_of_le h2 with h' | h'
    · subst h'; nlinarith
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ n₁ - 1 by omega) (show (0 : ℤ) ≤ n₂ - 1 by omega)]
  nlinarith

lemma kf_DF_summable (hB : IsBase q e) (c c₀ c₁ : ℤ) : Summable (kf_DF q c c₀ c₁) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set C : ℤ := c ^ 2 + c₀ ^ 2 + c₁ ^ 2 + 30
  set M : ℕ := (D.toNat + C).toNat
  have hfin : ((Set.Iic M) ×ˢ (Set.Icc (-(M : ℤ)) M) : Set (ℕ × ℤ)).Finite :=
    (Set.finite_Iic M).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  obtain ⟨L, k⟩ := p
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc, not_and_or, not_le] at hp
  unfold kf_DF kf_cz
  simp only
  split_ifs with h2
  swap
  · rw [mul_zero, map_zero]; exact zero_le
  by_cases hg : kf_gb q L (((L : ℤ) - (c₁ + 10 * k)) / 2) = 0
  · rw [hg, mul_zero, zero_div, mul_zero, map_zero]; exact zero_le
  have hr := kf_gb_ne_zero q hg
  obtain ⟨t, ht⟩ := h2
  set n₁ : ℤ := ((L : ℤ) - (c₁ + 10 * k)) / 2
  have hn₁ : n₁ = t := by omega
  have hE : ((L : ℤ) ^ 2 - (c₁ + 10 * k) ^ 2) / 4 = n₁ * (n₁ + (c₁ + 10 * k)) := by
    rw [show (L : ℤ) ^ 2 - (c₁ + 10 * k) ^ 2 = 4 * (n₁ * (n₁ + (c₁ + 10 * k))) by
      rw [show (L : ℤ) = 2 * n₁ + (c₁ + 10 * k) by omega]; ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb := kf_bound k n₁ (n₁ + (c₁ + 10 * k)) c c₀ c₁ (by omega) (by omega) (by ring)
  rw [map_mul, map_div₀, map_mul, hB.v_zpow, hB.v_zpow, hB.v_poch, div_one, hE]
  have hle : Valued.v (kf_gb q L n₁) ≤ 1 := kf_v_gb hB L n₁
  calc exp (-(e * (45 * k ^ 2 + c * k + c₀))) * (exp (-(e * (n₁ * (n₁ + (c₁ + 10 * k))))) *
        Valued.v (kf_gb q L n₁))
      ≤ exp (-(e * (45 * k ^ 2 + c * k + c₀))) * (exp (-(e * (n₁ * (n₁ + (c₁ + 10 * k))))) * 1) :=
        by gcongr
    _ ≤ exp (-D) := by
        rw [mul_one, ← exp_add, exp_le_exp]
        have hd := hB.1
        have hMC : (M : ℤ) = D.toNat + C := Int.toNat_of_nonneg (by positivity)
        have hEb : (D.toNat : ℤ) < 45 * k ^ 2 + c * k + c₀ + n₁ * (n₁ + (c₁ + 10 * k)) := by
          rcases hp with hp | hp | hp
          · have : (M : ℤ) < L := by exact_mod_cast hp
            nlinarith
          · nlinarith
          · nlinarith
        have hDt : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
        have h0 : (0 : ℤ) ≤ D.toNat := by positivity
        nlinarith

/-- Both orders of summation of `kf_DF`: with `θ = Σ_k q^{45k²+ck+c₀}`, the row sums `A L` of
`kf_DF` sum to `θ/(q)∞`. -/
lemma kf_DF_both (hB : IsBase q e) (c c₀ c₁ : ℤ) (A : ℕ → K⸨X⸩)
    (hA : ∀ L, HasSum (fun k ↦ kf_DF q c c₀ c₁ (L, k)) (A L)) :
    ∃ θ, HasSum (fun k : ℤ ↦ q ^ (45 * k ^ 2 + c * k + c₀)) θ ∧ HasSum A (θ / (q; q)_∞) := by
  have hS := (kf_DF_summable hB c c₀ c₁).hasSum
  have hne := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  have hT : HasSum (fun k : ℤ ↦ q ^ (45 * k ^ 2 + c * k + c₀) * (1 / (q; q)_∞))
      (∑' p, kf_DF q c c₀ c₁ p) :=
    ((Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hS).prod_fiberwise fun k ↦ kf_DF_col hB c c₀ c₁ k
  refine ⟨(q; q)_∞ * ∑' p, kf_DF q c c₀ c₁ p, ?_, ?_⟩
  · convert hT.mul_left ((q; q)_∞) using 1
    funext k
    field_simp
  · convert hS.prod_fiberwise hA using 1
    field_simp

lemma kf_hasSum_finsum {f : ℤ → K⸨X⸩} (hf : (support f).Finite) : HasSum f (∑ᶠ k, f k) := by
  rw [finsum_eq_sum f hf]
  exact hasSum_sum_of_ne_finset_zero fun b hb ↦ by simpa using hb

/-! ## Lemma P115 -/

/-- `N(ρ, σ) = Σ_{n∈ℤ} [q^{n(45n+9ρ−5σ)} − q^{(5n+ρ)(9n+σ)}]`, the numerator of the character
`χ_{ρ,σ}` of `M(5, 9)` (v141, v142). -/
noncomputable def kf_N (q : K⸨X⸩) (ρ σ : ℤ) : K⸨X⸩ :=
  ∑' n : ℤ, (q ^ (n * (45 * n + 9 * ρ - 5 * σ)) - q ^ ((5 * n + ρ) * (9 * n + σ)))

lemma kf_theta_summable (hB : IsBase q e) (c c₀ : ℤ) :
    Summable (fun k : ℤ ↦ q ^ (45 * k ^ 2 + c * k + c₀)) := by
  have hS := kf_DF_summable hB c c₀ 0
  obtain ⟨θ, h, -⟩ := kf_DF_both hB c c₀ 0 _ fun L ↦ (hS.prod_factor L).hasSum
  exact h.summable

/-- Both sums of `N(ρ, σ)` converge, for all integers `ρ, σ`. -/
lemma kf_N_hasSum (hB : IsBase q e) (ρ σ : ℤ) :
    HasSum (fun n : ℤ ↦ q ^ (n * (45 * n + 9 * ρ - 5 * σ)) - q ^ ((5 * n + ρ) * (9 * n + σ)))
      (kf_N q ρ σ) := by
  have h1 : Summable (fun n : ℤ ↦ q ^ (n * (45 * n + 9 * ρ - 5 * σ))) :=
    (kf_theta_summable hB (9 * ρ - 5 * σ) 0).congr fun n ↦ by congr 1; ring
  have h2 : Summable (fun n : ℤ ↦ q ^ ((5 * n + ρ) * (9 * n + σ))) :=
    (kf_theta_summable hB (5 * σ + 9 * ρ) (ρ * σ)).congr fun n ↦ by congr 1; ring
  exact (h1.sub h2).hasSum

/-- The term `L` of the sum of Lemma P115, divided by `q^{(r−s)²/4}`. -/
noncomputable def kf_P115t (q : K⸨X⸩) (r s : ℤ) (L : ℕ) : K⸨X⸩ :=
  if (2 : ℤ) ∣ (L : ℤ) - (r - s) then
    q ^ (((L : ℤ) ^ 2 - (r - s) ^ 2) / 4) * kf_X q L r s / (q; q)_L
  else 0

lemma kf_row1 (hB : IsBase q e) (r s : ℤ) (L : ℕ) :
    HasSum (fun k ↦ kf_DF q (10 * r - 9 * s) 0 (r - s) (L, k))
      (if (2 : ℤ) ∣ (L : ℤ) - (r - s) then q ^ (((L : ℤ) ^ 2 - (r - s) ^ 2) / 4) *
        kf_Y q L (5 * r - 4 * s) (((L : ℤ) - r + s) / 2) / (q; q)_L else 0) := by
  have hne := hB.ne_zero
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    rw [kf_Y, mul_finsum, div_eq_mul_inv, finsum_mul]
    refine (kf_hasSum_finsum ((kf_Y_fin q L (((L : ℤ) - r + s) / 2)
      fun k ↦ q ^ (20 * k ^ 2 + (5 * r - 4 * s) * k)).subset fun a ha ↦ ?_)).congr_fun fun k ↦ ?_
    · simp only [Function.mem_support] at ha ⊢
      intro h0; apply ha; simp [h0]
    · unfold kf_DF kf_cz
      simp only
      have hd : (2 : ℤ) ∣ (L : ℤ) - (r - s + 10 * k) := ⟨t - 5 * k, by omega⟩
      simp only [hd, ↓reduceIte]
      have h1 : ((L : ℤ) ^ 2 - (r - s + 10 * k) ^ 2) / 4 = (t - 5 * k) * (t + (r - s) + 5 * k) := by
        rw [show (L : ℤ) ^ 2 - (r - s + 10 * k) ^ 2 = 4 * ((t - 5 * k) * (t + (r - s) + 5 * k)) by
          rw [show (L : ℤ) = 2 * t + (r - s) by omega]; ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      have h2 : ((L : ℤ) ^ 2 - (r - s) ^ 2) / 4 = t * (t + (r - s)) := by
        rw [show (L : ℤ) ^ 2 - (r - s) ^ 2 = 4 * (t * (t + (r - s))) by
          rw [show (L : ℤ) = 2 * t + (r - s) by omega]; ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      have h3 : ((L : ℤ) - (r - s + 10 * k)) / 2 = ((L : ℤ) - r + s) / 2 - 5 * k := by omega
      have hq : q ^ (45 * k ^ 2 + (10 * r - 9 * s) * k + 0) * q ^ ((t - 5 * k) *
          (t + (r - s) + 5 * k)) =
          q ^ (t * (t + (r - s))) * q ^ (20 * k ^ 2 + (5 * r - 4 * s) * k) := by
        rw [← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1; ring
      rw [h1, h2, h3]
      linear_combination (kf_gb q L ((((L : ℤ) - r + s) / 2 - 5 * k)) / (q; q)_L) * hq
  · refine (hasSum_zero.congr_fun fun k ↦ ?_)
    unfold kf_DF kf_cz
    simp only
    have hd : ¬ (2 : ℤ) ∣ (L : ℤ) - (r - s + 10 * k) := by omega
    simp only [hd, ↓reduceIte, mul_zero]

lemma kf_row2 (hB : IsBase q e) (r s : ℤ) (L : ℕ) :
    HasSum (fun k ↦ kf_DF q (10 * r + 9 * s) (2 * (r * s)) (r + s) (L, k))
      (if (2 : ℤ) ∣ (L : ℤ) - (r - s) then q ^ (((L : ℤ) ^ 2 - (r - s) ^ 2) / 4) *
        (q ^ (r * s) * kf_Y q L (5 * r + 4 * s) (((L : ℤ) - r - s) / 2)) / (q; q)_L else 0) := by
  have hne := hB.ne_zero
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    rw [kf_Y, mul_finsum, mul_finsum, div_eq_mul_inv, finsum_mul]
    refine (kf_hasSum_finsum ((kf_Y_fin q L (((L : ℤ) - r - s) / 2)
      fun k ↦ q ^ (20 * k ^ 2 + (5 * r + 4 * s) * k)).subset fun a ha ↦ ?_)).congr_fun fun k ↦ ?_
    · simp only [Function.mem_support] at ha ⊢
      intro h0; apply ha; simp [h0]
    · unfold kf_DF kf_cz
      simp only
      have hd : (2 : ℤ) ∣ (L : ℤ) - (r + s + 10 * k) := ⟨t - s - 5 * k, by omega⟩
      simp only [hd, ↓reduceIte]
      have h1 : ((L : ℤ) ^ 2 - (r + s + 10 * k) ^ 2) / 4 = (t - s - 5 * k) * (t + r + 5 * k) := by
        rw [show (L : ℤ) ^ 2 - (r + s + 10 * k) ^ 2 = 4 * ((t - s - 5 * k) * (t + r + 5 * k)) by
          rw [show (L : ℤ) = 2 * t + (r - s) by omega]; ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      have h2 : ((L : ℤ) ^ 2 - (r - s) ^ 2) / 4 = t * (t + (r - s)) := by
        rw [show (L : ℤ) ^ 2 - (r - s) ^ 2 = 4 * (t * (t + (r - s))) by
          rw [show (L : ℤ) = 2 * t + (r - s) by omega]; ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      have h3 : ((L : ℤ) - (r + s + 10 * k)) / 2 = ((L : ℤ) - r - s) / 2 - 5 * k := by omega
      have hq : q ^ (45 * k ^ 2 + (10 * r + 9 * s) * k + 2 * (r * s)) *
          q ^ ((t - s - 5 * k) * (t + r + 5 * k)) =
          q ^ (t * (t + (r - s))) * (q ^ (r * s) * q ^ (20 * k ^ 2 + (5 * r + 4 * s) * k)) := by
        rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1; ring
      rw [h1, h2, h3]
      linear_combination (kf_gb q L ((((L : ℤ) - r - s) / 2 - 5 * k)) / (q; q)_L) * hq
  · refine (hasSum_zero.congr_fun fun k ↦ ?_)
    unfold kf_DF kf_cz
    simp only
    have hd : ¬ (2 : ℤ) ∣ (L : ℤ) - (r + s + 10 * k) := by omega
    simp only [hd, ↓reduceIte, mul_zero]

/-- **Lemma P115** (v142), divided by `q^{(r−s)²/4}`: for every base `q` and all integers `r, s`,
`Σ_{L≥0, L≡r−s mod 2} q^{(L²−(r−s)²)/4}·X_L(r, s)/(q)_L = N(s, 2r)/(q)∞`.

Scope: in `K⸨X⸩` for every base `q` (`v(q) = exp(−e)`, `e > 0`), which covers `ℚ((Q))`; the
addendum's statement in `ℚ((Q^{1/4}))` is this identity times `Q^{(r−s)²/4}`, whose exponent is
an integer when `r − s` is even and a quarter-integer common to all terms otherwise. The series
`N(s, 2r)` is part of the statement: both of its sums converge (`kf_N_hasSum`).

[formalises: v142 Lemma P115] -/
theorem kf_lemmaP115 (hB : IsBase q e) (r s : ℤ) :
    HasSum (kf_P115t q r s) (kf_N q s (2 * r) / (q; q)_∞) := by
  obtain ⟨θ₁, h1, hA1⟩ := kf_DF_both hB _ _ _ _ (kf_row1 hB r s)
  obtain ⟨θ₂, h2, hA2⟩ := kf_DF_both hB _ _ _ _ (kf_row2 hB r s)
  have hN : kf_N q s (2 * r) = θ₁ - θ₂ := by
    have h1' : HasSum (fun n : ℤ ↦ q ^ (n * (45 * n + 9 * s - 5 * (2 * r)))) θ₁ := by
      refine ((Equiv.neg ℤ).hasSum_iff.mpr h1).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, Equiv.neg_apply]
      congr 1; ring
    have h2' : HasSum (fun n : ℤ ↦ q ^ ((5 * n + s) * (9 * n + 2 * r))) θ₂ :=
      h2.congr_fun fun n ↦ by congr 1; ring
    exact (h1'.sub h2').tsum_eq
  rw [hN, sub_div]
  refine (hA1.sub hA2).congr_fun fun L ↦ ?_
  unfold kf_P115t kf_X
  split_ifs <;> ring

end MockTheta.K4
