module

public import MockTheta.N25JPairs
public import MockTheta.N25JNewton
public import MockTheta.N25JCone
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): `θ₄F₁` and `θ₄(F₀ − 1)` as single sums

In `K⸨X⸩` (`q = X`, any field `K`), with `θ₄ = (q; q)∞/(−q; q)∞` (`PropN.theta4`),
`F₁ = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}` (`n25_jF1`), `F₀ − 1` (`n25_jF0`) and
`W^c_m = Σ_{−m−1≤2j≤m} (−1)^j q^{−j(5j+c)}` (`n25_jW c m`):

  `θ₄F₁ = Σ_{m≥0} (1 − q^{m+1}) q^{m(3m+5)/2} W³_m`             (`n25_j_rsum_F1`),
  `θ₄(F₀ − 1) = −Σ_{m≥0} q(1 − q^{m+1}) q^{m(3m+5)/2} W¹_m`     (`n25_j_rsum_F0`).

`MockTheta/N25JCone.lean` turns the right sides into the sums over the cone of `5a² − 6b²`.

## Proof

The text gives no proof of Lemma P311 (b). Let `(α^{(t)}, β^{(t)})` be the Bailey pair relative to
`a = q` with `(1 − q)α^{(t)}_r = (−1)^j q^{−j²−tj}`, `j = ι(r)` (`n25_jα`, `n25_jβ`; `ι(2k) = k`,
`ι(2k+1) = −k−1`), and `δ_n = q^{n(n+3)/2}(−q; q)_n`.

1. (`MockTheta/N25JPairs.lean`) The Bailey chain maps `β^{(1)}`, `β^{(−1)}` to Slater-type pairs:
   `Σ_{j≤N} q^{j²+j}β^{(1)}_j/(q; q)_{N−j} = (−q; q)_N/(q; q)_{2N+1}` and the same for `β^{(−1)}`
   with the factor `q^N` on the right.
2. (`MockTheta/N25JNewton.lean`) Hence `c_n := q^{n(n+3)/2}β^{(1)}_n = Σ_{N≤n} e_{N,n−N}`
   (`n25_j_c_one`), where `q^{2N²+2N}(z²q²; q²)_N/(q; q)_{2N+1} = Σ_{k≤N} e_{N,k}(zq; q)_{N+k}` for
   all `z` (`n25_j_connection`), and `q^{n(n+3)/2}β^{(−1)}_n = qⁿc_n − c_{n−1}` (`n25_j_c_neg`).
3. (`n25_j_swap`) The double family `e_{N,k}(zq; q)_{N+k}` is summable for `v(z) ≤ 1`, so

     `Σ_n (zq; q)_n c_n = Σ_N q^{2N²+2N}(z²q²; q²)_N/(q; q)_{2N+1}`.

   At `z = −1` the right side is `F₁`, so `F₁ = Σ_n δ_nβ^{(1)}_n` (`n25_j_F1_sum`); with
   `z = −1` and `z = −q`, `F₀ − 1 = −q Σ_n δ_nβ^{(−1)}_n` (`n25_j_F0_sum`).
4. (`n25_j_lattice`, `n25_j_beta_lattice`) The telescoping
   `q^{r²+r}/((q)_{n−r}(q)_{n+r+1}) = Σ_{r≤m≤n} (1 − q^{2m+2})q^{m²+m}/((q)_{n−m}(q)_{n+m+2})`
   (a Bailey lattice step from `a = q` to `a = q²`) gives
   `β^{(t)}_n = Σ_{m≤n} (1 − q^{2m+2})q^{m²+m}W^{2+t}_m/((q)_{n−m}(q)_{n+m+2})`.
5. (`n25_j_transfer`, `n25_j_rsum`) Bailey's lemma with `a = q²`, `ρ₁ → ∞`, `ρ₂ = −q`:
   `Σ_{n≥m} qδ_n/((q)_{n−m}(q)_{n+m+2}) = q^{(m+1)(m+2)/2}/((1 + q^{m+1})θ₄)` (`T4.t4_gamma_ψ0`, the
   `q`-Gauss sum), so `θ₄ Σ_n δ_nβ^{(t)}_n = Σ_m (1 − q^{m+1})q^{m(3m+5)/2}W^{2+t}_m`.
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries PowerSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V104 MockTheta.V105 MockTheta.T2 MockTheta.T4

variable {K : Type*} [Field K]

/-! ## The interchanges of summation -/

/-- `v(e_{N,k}(zq; q)_{N+k}) ≤ e^{−(N+k)}` for `v(z) ≤ 1`. -/
lemma n25_j_v_e (z : K⸨X⸩) (hz : Valued.v z ≤ 1) (N k : ℕ) :
    Valued.v (n25_je (pp : K⸨X⸩) N k * (z * pp; pp)_(N + k)) ≤ exp (-((N + k : ℕ) : ℤ)) := by
  rw [n25_je]
  split_ifs with h
  · have h2 : ∀ n, Valued.v (((pp : K⸨X⸩) ^ 2; pp ^ 2)_n) = 1 := fun n ↦
      QSeries.Identities.valuation_qPochhammer
        (by rw [V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega)
        (by rw [V104.v_pp_pow, ← exp_zero, exp_le_exp]; omega) n
    have h3 : Valued.v ((z * pp; pp)_(N + k)) ≤ 1 :=
      QSeries.Identities.valuation_qPochhammer_le
        (by rw [map_mul]; exact mul_le_one' hz v_pp_lt_one.le) v_pp_lt_one.le _
    have h4 : Valued.v ((-1 : K⸨X⸩) ^ k * (pp : K⸨X⸩) ^ (N ^ 2 + 2 * N + (N - k).choose 2) *
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (pp; pp)_(N - k) *
        (pp; pp)_(2 * N + 1))) = exp (-((N ^ 2 + 2 * N + (N - k).choose 2 : ℕ) : ℤ)) := by
      simp [h2, v_poch_pp, V104.v_pp_pow]
    rw [map_mul, h4]
    calc _ ≤ exp (-((N ^ 2 + 2 * N + (N - k).choose 2 : ℕ) : ℤ)) * 1 := by gcongr
      _ ≤ _ := by
        rw [mul_one, exp_le_exp]
        push_cast
        nlinarith [sq_nonneg (N : ℤ), Int.natCast_nonneg ((N - k).choose 2)]
  · simp

/-- `Σ_n (zq; q)_n Σ_{N≤n} e_{N,n−N} = Σ_N q^{2N²+2N}(z²q²; q²)_N/(q; q)_{2N+1}` for `v(z) ≤ 1`:
both are sums of the summable double family `e_{N,k}(zq; q)_{N+k}`. -/
lemma n25_j_swap (z : K⸨X⸩) (hz : Valued.v z ≤ 1) :
    ∃ S, HasSum (fun N : ℕ ↦ (pp : K⸨X⸩) ^ (2 * N ^ 2 + 2 * N) / (pp; pp)_(2 * N + 1) *
        (z ^ 2 * pp ^ 2; pp ^ 2)_N) S ∧
      HasSum (fun n : ℕ ↦ (z * pp; pp)_n *
        ∑ N ∈ range (n + 1), n25_je (pp : K⸨X⸩) N (n - N)) S := by
  set G : ℕ × ℕ → K⸨X⸩ := fun x ↦ n25_je pp x.1 x.2 * (z * pp; pp)_(x.1 + x.2) with hG
  have hGs : Summable G := QSeries.Identities.summable_prod_of_valuation_le 0 fun x ↦ by
    rw [add_zero]
    exact n25_j_v_e z hz x.1 x.2
  refine ⟨_, hGs.hasSum.prod_fiberwise fun N ↦ ?_, ?_⟩
  · rw [← n25_j_connection Lovejoy.gen_pp z N]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [hG, n25_je]
      rw [ite_eq_right (by simpa using hk), zero_mul]
  · have hsig :=
      ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
        hGs.hasSum).sigma fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
    convert hsig using 1
    funext n
    refine Eq.trans ?_ (Finset.sum_coe_sort (antidiagonal n) G).symm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)), mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    simp only [hG]
    rw [show i + (n - i) = n by omega, mul_comm]

/-- Bailey's lemma as an interchange of summations, with a joint bound for `α_rδ_{r+s}`. -/
lemma n25_j_transfer {α δ u w γ : ℕ → K⸨X⸩} (hu : ∀ n, Valued.v (u n) ≤ 1)
    (hw : ∀ n, Valued.v (w n) ≤ 1) (B : ℤ)
    (hαδ : ∀ r s, Valued.v (α r * δ (r + s)) ≤ exp (-((r + s : ℕ) : ℤ) + B))
    (hγ : ∀ r, HasSum (fun s ↦ δ (r + s) * u s * w (2 * r + s)) (γ r)) :
    ∃ S, HasSum (fun n ↦ δ n * ∑ r ∈ range (n + 1), α r * u (n - r) * w (n + r)) S ∧
      HasSum (fun r ↦ α r * γ r) S := by
  set G : ℕ × ℕ → K⸨X⸩ := fun x ↦ α x.1 * (δ (x.1 + x.2) * u x.2 * w (2 * x.1 + x.2)) with hG
  have hGs : Summable G := QSeries.Identities.summable_prod_of_valuation_le B fun x ↦ by
    simp only [hG]
    rw [← mul_assoc, ← mul_assoc, map_mul, map_mul]
    calc Valued.v (α x.1 * δ (x.1 + x.2)) * Valued.v (u x.2) * Valued.v (w (2 * x.1 + x.2))
        ≤ exp (-((x.1 + x.2 : ℕ) : ℤ) + B) * 1 * 1 := by
          gcongr
          exacts [hαδ _ _, hu _, hw _]
      _ = _ := by rw [mul_one, mul_one]
  have hS := hGs.hasSum
  refine ⟨_, ?_, hS.prod_fiberwise fun r ↦ (hγ r).mul_left (α r)⟩
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  convert hsig using 1
  funext N
  refine Eq.trans ?_ (Finset.sum_coe_sort (antidiagonal N) G).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)), mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp only [hG]
  rw [show i + (N - i) = N by omega, show 2 * i + (N - i) = N + i by omega]
  ring

/-! ## The lattice step from `a = q` to `a = q²` -/

section field

variable {F : Type*} [Field F]

/-- The telescoping sum
`Σ_{i≤d} (1 − q^{2m+2})q^{m²+m}/((q)_{d−i}(q)_{2r+d+i+2}) = q^{r²+r}/((q)_d(q)_{2r+d+1})`,
`m = r + i`. -/
lemma n25_j_tele {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (d : ℕ) : ∀ r : ℕ,
    ∑ i ∈ range (d + 1), (1 - q ^ (2 * (r + i) + 2)) * q ^ ((r + i) ^ 2 + (r + i)) /
        ((q; q)_(d - i) * (q; q)_(2 * r + d + i + 2)) =
      q ^ (r ^ 2 + r) / ((q; q)_d * (q; q)_(2 * r + d + 1)) := by
  induction d with
  | zero =>
    intro r
    have h := qPochhammer_succ' (a := q) (q := q) (n := 2 * r + 1)
    have h1 := hq (2 * r + 1)
    have h2 := hq (2 * r + 1 + 1)
    rw [zero_add, range_one, sum_singleton, add_zero, add_zero, add_zero, Nat.sub_zero,
      qPochhammer_zero, one_mul, one_mul, show 2 * r + 2 = 2 * r + 1 + 1 by ring]
    rw [h] at h2 ⊢
    have h3 : (1 : F) - q * q ^ (2 * r + 1) ≠ 0 := right_ne_zero_of_mul h2
    rw [show q ^ (2 * r + 1 + 1) = q * q ^ (2 * r + 1) by ring]
    field_simp
  | succ d ih =>
    intro r
    rw [sum_range_succ']
    have e : ∀ i ∈ range (d + 1),
        (1 - q ^ (2 * (r + (i + 1)) + 2)) * q ^ ((r + (i + 1)) ^ 2 + (r + (i + 1))) /
          ((q; q)_(d + 1 - (i + 1)) * (q; q)_(2 * r + (d + 1) + (i + 1) + 2)) =
        (1 - q ^ (2 * (r + 1 + i) + 2)) * q ^ ((r + 1 + i) ^ 2 + (r + 1 + i)) /
          ((q; q)_(d - i) * (q; q)_(2 * (r + 1) + d + i + 2)) := fun i _ ↦ by
      rw [show r + (i + 1) = r + 1 + i by ring, show d + 1 - (i + 1) = d - i by omega,
        show 2 * r + (d + 1) + (i + 1) + 2 = 2 * (r + 1) + d + i + 2 by ring]
    rw [sum_congr rfl e, ih (r + 1), add_zero, add_zero, Nat.sub_zero,
      show 2 * (r + 1) + d + 1 = 2 * r + d + 2 + 1 by ring,
      show 2 * r + (d + 1) + 2 = 2 * r + d + 2 + 1 by ring,
      show 2 * r + (d + 1) + 1 = 2 * r + d + 2 by ring,
      qPochhammer_succ' (a := q) (q := q) (n := 2 * r + d + 2),
      qPochhammer_succ' (a := q) (q := q) (n := d)]
    have h1 := hq d
    have h2 := hq (2 * r + d + 2)
    have h3 := hq (d + 1)
    have h4 := hq (2 * r + d + 2 + 1)
    rw [qPochhammer_succ'] at h3 h4
    have h5 := right_ne_zero_of_mul h3
    have h6 := right_ne_zero_of_mul h4
    field_simp
    ring

/-- The lattice step from `a = q` to `a = q²`: `Σ_{r≤n} a_r/((q)_{n−r}(q)_{n+r+1}) =
Σ_{m≤n} (1 − q^{2m+2})q^{m²+m}(Σ_{r≤m} a_r q^{−r²−r})/((q)_{n−m}(q)_{n+m+2})`. -/
lemma n25_j_lattice {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (hq0 : q ≠ 0) (a : ℕ → F) (n : ℕ) :
    ∑ r ∈ range (n + 1), a r / ((q; q)_(n - r) * (q; q)_(n + r + 1)) =
      ∑ m ∈ range (n + 1), (1 - q ^ (2 * m + 2)) * q ^ (m ^ 2 + m) *
        (∑ r ∈ range (m + 1), a r / q ^ (r ^ 2 + r)) /
          ((q; q)_(n - m) * (q; q)_(n + m + 2)) := by
  have h1 : ∀ m ∈ range (n + 1), (1 - q ^ (2 * m + 2)) * q ^ (m ^ 2 + m) *
        (∑ r ∈ range (m + 1), a r / q ^ (r ^ 2 + r)) / ((q; q)_(n - m) * (q; q)_(n + m + 2)) =
      ∑ r ∈ range (m + 1), a r / q ^ (r ^ 2 + r) * ((1 - q ^ (2 * m + 2)) * q ^ (m ^ 2 + m) /
        ((q; q)_(n - m) * (q; q)_(n + m + 2))) := fun m _ ↦ by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [sum_congr rfl h1, sum_comm' (s' := fun r ↦ Ico r (n + 1)) (t' := range (n + 1))
    (by intro m r; simp only [mem_range, mem_Ico]; omega)]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mem_range] at hr
  rw [← mul_sum, sum_Ico_eq_sum_range]
  obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
  have e : ∀ i ∈ range (r + d + 1 - r),
      (1 - q ^ (2 * (r + i) + 2)) * q ^ ((r + i) ^ 2 + (r + i)) /
        ((q; q)_(r + d - (r + i)) * (q; q)_(r + d + (r + i) + 2)) =
      (1 - q ^ (2 * (r + i) + 2)) * q ^ ((r + i) ^ 2 + (r + i)) /
        ((q; q)_(d - i) * (q; q)_(2 * r + d + i + 2)) := fun i _ ↦ by
    rw [show r + d - (r + i) = d - i by omega,
      show r + d + (r + i) + 2 = 2 * r + d + i + 2 by ring]
  rw [sum_congr rfl e, show r + d + 1 - r = d + 1 by omega, n25_j_tele hq d r,
    show r + d - r = d by omega, show r + d + r + 1 = 2 * r + d + 1 by ring]
  have h2 := pow_ne_zero (r ^ 2 + r) hq0
  field_simp

end field

/-- `j(5j + c) ≤ 3m(m+1)/2 + 1` for `j = ι(r)`, `r ≤ m`, `c = 1, 3`. -/
lemma n25_j_ι_bound (c : ℤ) (hc : c = 1 ∨ c = 3) {r m : ℕ} (h : r ≤ m) :
    n25_jι r * (5 * n25_jι r + c) ≤ 3 * ((m + 1).choose 2 : ℕ) + 1 := by
  have h2 : (2 : ℤ) * ((m + 1).choose 2 : ℕ) = m ^ 2 + m := by
    have := n25_a_two_choose m
    rw [two_mul]
    exact_mod_cast this
  have hm : (r : ℤ) ≤ m := by exact_mod_cast h
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [n25_ja_ι_even]
    push_cast at hm
    rcases hc with rfl | rfl <;> nlinarith [mul_le_mul hm hm (by positivity) (by positivity)]
  · rw [n25_ja_ι_odd]
    push_cast at hm
    rcases hc with rfl | rfl <;> nlinarith [mul_le_mul hm hm (by positivity) (by positivity)]

/-- `β^{(t)}_n = Σ_{m≤n} (1 − q^{2m+2})q^{m²+m}W^{2+t}_m/((q)_{n−m}(q)_{n+m+2})`. -/
lemma n25_j_beta_lattice (t : ℤ) (n : ℕ) :
    n25_jβ (pp : K⸨X⸩) t n = ∑ m ∈ range (n + 1), (1 - pp ^ (2 * m + 2)) * pp ^ (m ^ 2 + m) *
      n25_jW (2 + t) m / ((pp; pp)_(n - m) * (pp; pp)_(n + m + 2)) := by
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  have h := n25_j_lattice (q := (pp : K⸨X⸩)) poch_ne pp_ne_zero
    (fun r ↦ (-1) ^ n25_jι r * pp ^ (-n25_jι r ^ 2 - t * n25_jι r)) n
  have e : ∀ m : ℕ, ∑ r ∈ range (m + 1), (-1 : K⸨X⸩) ^ n25_jι r *
      pp ^ (-n25_jι r ^ 2 - t * n25_jι r) / pp ^ (r ^ 2 + r) = n25_jW (2 + t) m := fun m ↦ by
    rw [n25_jW]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ pp_ne_zero]
    congr 2
    have := n25_ja_ι_sq r
    push_cast
    linarith
  simp only [e] at h
  rw [← h, n25_jβ]
  refine sum_congr rfl fun r _ ↦ ?_
  have h3 := poch_ne (K := K) (n + r + 1)
  rw [qPochhammer_succ] at h3 ⊢
  have h4 := right_ne_zero_of_mul h3
  have h5 := poch_ne (K := K) (n - r)
  rw [n25_jα]
  field_simp

/-! ## Bailey's lemma -/

lemma n25_j_v_W (c : ℤ) (hc : c = 1 ∨ c = 3) (m : ℕ) :
    Valued.v (n25_jW (K := K) c m) ≤ exp (3 * (((m + 1).choose 2 : ℕ) : ℤ) + 1) := by
  rw [n25_jW]
  refine Valuation.map_sum_le _ fun r hr ↦ ?_
  rw [mem_range] at hr
  rw [map_mul, map_zpow₀, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul, v_pp,
    ← exp_zsmul, exp_le_exp, smul_eq_mul]
  have := n25_j_ι_bound c hc (show r ≤ m by omega)
  linarith

/-- `m² + m + (m+1)(m+2)/2 = m(3m+5)/2 + 1`. -/
lemma n25_j_choose_E (m : ℕ) : m ^ 2 + m + (m + 2).choose 2 = m * (3 * m + 5) / 2 + 1 := by
  have h := n25_a_two_choose m
  have h1 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := t2_choose_succ (m + 1)
  have h2 : m * (3 * m + 5) = 2 * ((m + 1).choose 2 + m ^ 2 + 2 * m) := by
    have : m * (3 * m + 5) = 3 * m ^ 2 + 5 * m := by ring
    linarith
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num), h1]
  linarith

/-- Bailey's lemma (`a = q²`, `ρ₁ → ∞`, `ρ₂ = −q`) for the pair `(α^{(t)}, β^{(t)})`:
`θ₄ Σ_n q^{n(n+3)/2}(−q; q)_n β^{(t)}_n = Σ_m (1 − q^{m+1})q^{m(3m+5)/2}W^{2+t}_m`. -/
lemma n25_j_rsum (t : ℤ) (ht : t = 1 ∨ t = -1) :
    ∃ S : K⸨X⸩, HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1).choose 2 + n) * (-pp; pp)_n *
        n25_jβ pp t n) S ∧
      HasSum (fun m : ℕ ↦ (1 - (pp : K⸨X⸩) ^ (m + 1)) * pp ^ (m * (3 * m + 5) / 2) *
        n25_jW (2 + t) m) (theta4 * S) := by
  have hc : (2 + t = 1 ∨ 2 + t = 3) := by rcases ht with rfl | rfl <;> norm_num
  have hvm : ∀ n, Valued.v ((-(pp : K⸨X⸩); pp)_n) = 1 := fun n ↦
    QSeries.Identities.valuation_qPochhammer
      (by rw [Valuation.map_neg]; exact v_pp_lt_one) v_pp_lt_one.le n
  have hαδ : ∀ r s : ℕ, Valued.v (((1 - (pp : K⸨X⸩) ^ (2 * r + 2)) * pp ^ (r ^ 2 + r) *
      n25_jW (2 + t) r) * ((pp : K⸨X⸩) ^ (r + s + 2).choose 2 * (-pp; pp)_(r + s))) ≤
      exp (-((r + s : ℕ) : ℤ) + 0) := fun r s ↦ by
    have h1 := n25_a_two_choose r
    have h2 : (r + s + 2).choose 2 = (r + s + 1).choose 2 + (r + s + 1) :=
      t2_choose_succ (r + s + 1)
    have h3 : (r + 1).choose 2 ≤ (r + s + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [map_mul, map_mul, map_mul, map_mul, v_one_sub (by omega), V104.v_pp_pow,
      V104.v_pp_pow, hvm, one_mul, mul_one]
    calc exp (-((r ^ 2 + r : ℕ) : ℤ)) * Valued.v (n25_jW (K := K) (2 + t) r) *
          exp (-(((r + s + 2).choose 2 : ℕ) : ℤ))
        ≤ exp (-((r ^ 2 + r : ℕ) : ℤ)) * exp (3 * (((r + 1).choose 2 : ℕ) : ℤ) + 1) *
          exp (-(((r + s + 2).choose 2 : ℕ) : ℤ)) := by
          gcongr
          exact n25_j_v_W _ hc r
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        push_cast [← h1, h2]
        have : (((r + 1).choose 2 : ℕ) : ℤ) ≤ (((r + s + 1).choose 2 : ℕ) : ℤ) := by
          exact_mod_cast h3
        linarith
  have hγ : ∀ r : ℕ, HasSum (fun s ↦ (pp : K⸨X⸩) ^ (r + s + 2).choose 2 * (-pp; pp)_(r + s) *
      (1 / (pp; pp)_s) * (1 / (pp; pp)_(2 * r + s + 2)))
      ((pp : K⸨X⸩) ^ (r + 2).choose 2 * (-pp; pp)_∞ / ((1 + pp ^ (r + 1)) * (pp; pp)_∞)) :=
    fun r ↦ by
      convert t4_gamma_ψ0 (K := K) r using 1
      funext s
      rw [show r + 1 + s + 1 = r + s + 2 by ring, show r + 1 + s - 1 = r + s by omega,
        show 2 * (r + 1) + s = 2 * r + s + 2 by ring]
  obtain ⟨S, hβ, hα⟩ := n25_j_transfer
    (α := fun m ↦ (1 - (pp : K⸨X⸩) ^ (2 * m + 2)) * pp ^ (m ^ 2 + m) * n25_jW (2 + t) m)
    (δ := fun n ↦ (pp : K⸨X⸩) ^ (n + 2).choose 2 * (-pp; pp)_n)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ 1 / (pp; pp)_(s + 2))
    (γ := fun r ↦ (pp : K⸨X⸩) ^ (r + 2).choose 2 * (-pp; pp)_∞ /
      ((1 + pp ^ (r + 1)) * (pp; pp)_∞))
    v_inv_poch (fun s ↦ v_inv_poch (s + 2)) 0 hαδ hγ
  refine ⟨S / pp, ?_, ?_⟩
  · convert hβ.div_const (pp : K⸨X⸩) using 1
    funext n
    have e : (pp : K⸨X⸩) ^ (n + 2).choose 2 = pp * pp ^ ((n + 1).choose 2 + n) := by
      rw [t2_choose_succ (n + 1), ← pow_succ', add_assoc]
    rw [n25_j_beta_lattice, e, mul_assoc (pp : K⸨X⸩), mul_assoc (pp : K⸨X⸩),
      mul_div_cancel_left₀ _ pp_ne_zero]
    refine congrArg (HMul.hMul _) (sum_congr rfl fun r _ ↦ ?_)
    ring
  · convert hα.mul_left (theta4 / pp) using 1
    · funext m
      have e2 : (pp : K⸨X⸩) ^ (m ^ 2 + m) * pp ^ (m + 2).choose 2 =
          pp ^ (m * (3 * m + 5) / 2) * pp := by
        rw [← pow_add, n25_j_choose_E, pow_succ]
      have e3 : (pp : K⸨X⸩) ^ (2 * m + 2) = pp ^ (m + 1) * pp ^ (m + 1) := by ring
      have hM : (-(pp : K⸨X⸩); pp)_∞ ≠ 0 := by simpa [Mq] using Mq_ne_zero (K := K)
      have h1 : (1 : K⸨X⸩) + pp ^ (m + 1) ≠ 0 := by
        have := one_sub_ne (K := K) (2 * m + 2) (by omega)
        rw [e3, show (1 : K⸨X⸩) - pp ^ (m + 1) * pp ^ (m + 1) =
          (1 - pp ^ (m + 1)) * (1 + pp ^ (m + 1)) by ring] at this
        exact right_ne_zero_of_mul this
      rw [theta4, Mq, e3]
      field_simp [pochInf_ne, hM, pp_ne_zero]
      linear_combination (-(n25_jW (2 + t) m * (1 - ((pp : K⸨X⸩) ^ (m + 1)) ^ 2))) * e2
    · ring

/-! ## The two series as `Σ δ_nβ_n` -/

lemma n25_j_poch_sq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (q ^ 2; q ^ 2)_n = (q; q)_n * (-q; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih]
    ring

/-- `n² + n = C(n, 2) + (C(n+1, 2) + n)`. -/
lemma n25_j_choose_sq (n : ℕ) : n ^ 2 + n = n.choose 2 + ((n + 1).choose 2 + n) := by
  have h1 := n25_a_two_choose n
  have h2 := t2_choose_succ n
  linarith

/-- `c_n = Σ_{N≤n} e_{N,n−N} = q^{n(n+3)/2}β^{(1)}_n`. -/
lemma n25_j_c_one (n : ℕ) : ∑ N ∈ range (n + 1), n25_je (pp : K⸨X⸩) N (n - N) =
    pp ^ ((n + 1).choose 2 + n) * n25_jβ pp 1 n := by
  have h := n25_j_newton Lovejoy.gen_pp (fun j ↦ (pp : K⸨X⸩) ^ (j ^ 2 + j) * n25_jβ pp 1 j)
    (n25_j_chain_one Lovejoy.gen_pp) n
  rw [n25_j_choose_sq, pow_add, mul_assoc] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ pp_ne_zero) h).symm

/-- `q^{n(n+3)/2}β^{(−1)}_n = q^n c_n − c_{n−1}`. -/
lemma n25_j_c_neg :
    n25_jβ (pp : K⸨X⸩) (-1) 0 = n25_jβ pp 1 0 ∧
    ∀ n : ℕ, (pp : K⸨X⸩) ^ ((n + 2).choose 2 + (n + 1)) * n25_jβ pp (-1) (n + 1) =
      pp ^ (n + 1) * (pp ^ ((n + 2).choose 2 + (n + 1)) * n25_jβ pp 1 (n + 1)) -
        pp ^ ((n + 1).choose 2 + n) * n25_jβ pp 1 n := by
  obtain ⟨h0, h1⟩ := n25_j_chain_shift Lovejoy.gen_pp
    (fun j ↦ (pp : K⸨X⸩) ^ (j ^ 2 + j) * n25_jβ pp 1 j)
    (fun j ↦ (pp : K⸨X⸩) ^ (j ^ 2 + j) * n25_jβ pp (-1) j)
    (n25_j_chain_one Lovejoy.gen_pp) (n25_j_chain_neg Lovejoy.gen_pp)
  refine ⟨by simpa using h0, fun n ↦ ?_⟩
  have h := h1 n
  have e1 := n25_j_choose_sq (n + 1)
  have e2 := n25_j_choose_sq n
  have e3 : (n + 1).choose 2 = n.choose 2 + n := t2_choose_succ n
  have f1 : (pp : K⸨X⸩) ^ ((n + 1) ^ 2 + (n + 1)) =
      pp ^ (n.choose 2 + n) * pp ^ ((n + 2).choose 2 + (n + 1)) := by
    rw [← pow_add, e1, e3]
  have f2 : (pp : K⸨X⸩) ^ n * pp ^ (n ^ 2 + n) =
      pp ^ (n.choose 2 + n) * pp ^ ((n + 1).choose 2 + n) := by
    rw [← pow_add, ← pow_add, e2]
    congr 1
    ring
  have hp := pow_ne_zero (n.choose 2 + n) (pp_ne_zero (K := K))
  refine mul_left_cancel₀ hp ?_
  linear_combination h - (n25_jβ pp (-1) (n + 1) - pp ^ (n + 1) * n25_jβ pp 1 (n + 1)) * f1 -
    n25_jβ pp 1 n * f2

/-- `(−q; q)_n ≠ 0` in `K⸨X⸩`. -/
lemma n25_j_poch_neg_ne (n : ℕ) : (-(pp : K⸨X⸩); pp)_n ≠ 0 := fun h ↦
  poch_ne (K := K) (2 * n + 1) (by rw [n25_a_poch_odd, h, mul_zero])

/-- `F₁ = Σ_n q^{n(n+3)/2}(−q; q)_n β^{(1)}_n`. -/
lemma n25_j_F1_sum : HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1).choose 2 + n) * (-pp; pp)_n *
    n25_jβ pp 1 n) n25_jF1 := by
  obtain ⟨S, h1, h2⟩ := n25_j_swap (K := K) (-1) (by simp)
  have e1 : S = n25_jF1 := h1.unique (by
    convert n25_j_hasSum_F1 (K := K) using 1
    funext N
    have h3 := n25_j_poch_neg_ne (K := K) N
    have h4 := poch_ne (K := K) N
    have h5 := n25_a_poch_odd_ne (K := K) N
    rw [neg_one_sq, one_mul, n25_j_poch_sq, n25_a_poch_odd,
      show 2 * N ^ 2 + 2 * N = 2 * N * (N + 1) by ring]
    field_simp)
  rw [e1] at h2
  convert h2 using 1
  funext n
  rw [n25_j_c_one, neg_one_mul]
  ring

/-- `F₀ − 1 = −q Σ_n q^{n(n+3)/2}(−q; q)_n β^{(−1)}_n`. -/
lemma n25_j_F0_sum : HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1).choose 2 + n) * (-pp; pp)_n *
    n25_jβ pp (-1) n) (-n25_jF0 / pp) := by
  obtain ⟨S1, h1, HS1⟩ := n25_j_swap (K := K) (-1) (by simp)
  obtain ⟨R2, hR2, HS2⟩ := n25_j_swap (K := K) (-pp) (by
    rw [Valuation.map_neg]; exact v_pp_lt_one.le)
  have hF1 := n25_j_F1_sum (K := K)
  have hp := pp_ne_zero (K := K)
  -- `F₀ − 1 = F₁ − (1 − q²)R₂`
  have e0 : (n25_jF0 : K⸨X⸩) = n25_jF1 - (1 - pp ^ 2) * R2 := by
    have hsub := (n25_j_hasSum_F1 (K := K)).sub (hR2.mul_left (1 - (pp : K⸨X⸩) ^ 2))
    refine (n25_j_hasSum_F0 (K := K)).unique (hsub.congr_fun fun N ↦ ?_)
    have h3 := n25_j_poch_neg_ne (K := K) N
    have h4 := poch_ne (K := K) N
    have h5 := n25_a_poch_odd_ne (K := K) N
    have e : (1 - (pp : K⸨X⸩) ^ 2) * ((-pp) ^ 2 * pp ^ 2; pp ^ 2)_N =
        (pp; pp)_N * (-pp; pp)_N * (1 - pp ^ (2 * N + 2)) := by
      rw [show (-(pp : K⸨X⸩)) ^ 2 * pp ^ 2 = pp ^ 2 * pp ^ 2 by ring, ← qPochhammer_succ,
        qPochhammer_succ', n25_j_poch_sq]
      ring
    rw [mul_left_comm, e, n25_a_poch_odd]
    field_simp
    ring
  -- the three sums
  set c : ℕ → K⸨X⸩ := fun n ↦ (pp : K⸨X⸩) ^ ((n + 1).choose 2 + n) * n25_jβ pp 1 n with hc
  have HS1' : HasSum (fun n ↦ (-(pp : K⸨X⸩); pp)_n * c n) n25_jF1 := by
    convert hF1 using 1
    funext n
    simp only [hc]
    ring
  have HS2' : HasSum (fun n ↦ (-(pp : K⸨X⸩) * pp; pp)_n * c n) R2 := by
    convert HS2 using 1
    funext n
    rw [n25_j_c_one]
  have es : ∀ n, (1 + (pp : K⸨X⸩)) * (-pp * pp; pp)_n = (-pp; pp)_n * (1 + pp ^ (n + 1)) :=
    fun n ↦ by
      have := qPochhammer_succ (a := -(pp : K⸨X⸩)) (q := pp) (n := n)
      rw [qPochhammer_succ'] at this
      linear_combination -this
  have Hf : HasSum (fun n ↦ (-(pp : K⸨X⸩); pp)_n * pp ^ n * c n)
      (((1 + pp) * R2 - n25_jF1) / pp) := by
    convert ((HS2'.mul_left (1 + (pp : K⸨X⸩))).sub HS1').div_const (pp : K⸨X⸩) using 1
    funext n
    rw [eq_div_iff hp]
    linear_combination (-c n) * es n
  have Hg : HasSum (fun n ↦ if n = 0 then 0 else (-(pp : K⸨X⸩); pp)_n * c (n - 1))
      ((1 + pp) * R2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ite_true, sub_zero, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    convert HS2'.mul_left (1 + (pp : K⸨X⸩)) using 1
    funext n
    have := qPochhammer_succ (a := -(pp : K⸨X⸩)) (q := pp) (n := n)
    rw [this]
    ring
  obtain ⟨hb0, hb1⟩ := n25_j_c_neg (K := K)
  convert Hf.sub Hg using 1
  · funext n
    rcases n with _ | n
    · simp [hc, hb0]
    · simp only [hc, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have := hb1 n
      rw [show n + 1 + 1 = n + 2 from rfl]
      linear_combination (-(pp : K⸨X⸩); pp)_(n + 1) * this
  · rw [e0]
    field_simp
    ring

/-- `θ₄F₁ = Σ_m (1 − q^{m+1}) q^{m(3m+5)/2} W³_m`. -/
theorem n25_j_rsum_F1 : HasSum (fun m : ℕ ↦ (1 - (pp : K⸨X⸩) ^ (m + 1)) *
    pp ^ (m * (3 * m + 5) / 2) * n25_jW 3 m) (theta4 * n25_jF1) := by
  obtain ⟨S, h1, h2⟩ := n25_j_rsum (K := K) 1 (Or.inl rfl)
  rw [h1.unique n25_j_F1_sum, show (2 : ℤ) + 1 = 3 by norm_num] at h2
  exact h2

/-- `θ₄(F₀ − 1) = −Σ_m q(1 − q^{m+1}) q^{m(3m+5)/2} W¹_m`. -/
theorem n25_j_rsum_F0 : HasSum (fun m : ℕ ↦ -((pp : K⸨X⸩) * (1 - pp ^ (m + 1)) *
    pp ^ (m * (3 * m + 5) / 2) * n25_jW 1 m)) (theta4 * n25_jF0) := by
  obtain ⟨S, h1, h2⟩ := n25_j_rsum (K := K) (-1) (Or.inr rfl)
  rw [h1.unique n25_j_F0_sum, show (2 : ℤ) + -1 = 1 by norm_num] at h2
  convert h2.mul_left (-(pp : K⸨X⸩)) using 1
  · funext m
    ring
  · have hp := pp_ne_zero (K := K)
    field_simp

end MockTheta.N25
