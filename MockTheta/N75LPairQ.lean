module

public import MockTheta.LovejoyPairs
public import MockTheta.N6V251T278
public import QSeries.Identities.QBinomialDual
import Mathlib.Tactic

/-!
# BLR Lemma 3.1, the pair relative to `q`: Lovejoy's `β` is `H_n(k, ℓ; 0; q)`

Over a field `F` with `q ≠ 0` not a root of unity (`Lovejoy.Gen q`): Lovejoy's `β` of
`Lovejoy.lovejoy_i` (`βL q (k − ℓ) ℓ k`, the pair relative to `q` with `α = α2`) equals
`H_n(k, ℓ; 0; q)` (`N6.n6_t278_H q k ℓ 0 n`) for `1 ≤ ℓ ≤ k`.

Proof (a reorganisation of the computation in the proof of Lemma 3.1 of Bringmann–Lovejoy–Rolen
and §3 of Hikami–Lovejoy): `βL = C_q^k D Y_k` with `Y_t` the inner sequence at the base `q⁻¹`
(`n75_l_Y`) and `D Z_n = Z_n/q^{n²+n}`. Peeling off one outer chain `C_q` together with one inner
step at a time, `C_q^{j+1} D Y_k = K_j · D Y_{k−j−1}` with the kernel `K_j(n, i)` a chain sum of
`n6_t278_cs` type; each step is one application of the q-binomial theorem (`n75_l_core`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N75

open MockTheta.Lovejoy MockTheta.N6

/-! ### Appending a last entry to a chain -/

lemma n75_l_cs_snoc {R : Type*} [CommRing R] (fac : ℕ → ℕ → ℕ → R) (b ℓ N : ℕ)
    (g : ℕ → ℕ → R) (r i p c : ℕ) :
    n6_t278_cs fac b ℓ N g (r + 1) i p c =
      n6_t278_cs fac b ℓ N (fun m c ↦ ∑ p' ∈ Icc m N,
        if b ≤ c + 2 * p' + n6_t278_chi ℓ (i + r + 1) then
          fac m p' c * g p' (c + 2 * p' + n6_t278_chi ℓ (i + r + 1) - b) else 0) r i p c := by
  induction r generalizing i p c with
  | zero => simp [n6_t278_cs]
  | succ r ih =>
    rw [n6_t278_cs, n6_t278_cs]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs
    · rw [ih, show i + 1 + r + 1 = i + (r + 1) + 1 by omega]
    · rfl

variable {F : Type*} [Field F]

/-! ### The objects -/

/-- `D Z_n = Z_n/q^{n²+n}`. -/
def n75_l_D (q : F) (Z : ℕ → F) (n : ℕ) : F := Z n / q ^ (n ^ 2 + n)

/-- The inner sequences at the base `q⁻¹`: `Y_0 = δ`, `Y_{t+1} = q^{−n}C_{q⁻¹}Y_t` for `t < r`
(chain and Bressoud–Ismail–Stanton step) and `Y_{t+1} = C_{q⁻¹}Y_t` otherwise. -/
def n75_l_Y (q : F) (r : ℕ) : ℕ → ℕ → F
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | t + 1 => fun n ↦ (if t < r then q⁻¹ ^ n else 1) * ∑ j ∈ range (n + 1),
      (1 : F) ^ j * q⁻¹ ^ (j ^ 2) * bInv (q⁻¹; q⁻¹)_(n - j) * n75_l_Y q r t j

/-- The kernel of one inner step seen through `D`:
`(−1)^{m−i}q^{C(m−i+1,2)+i}/(q^{m²+m+em}(q)_{m−i})`. -/
def n75_l_dual (q : F) (e m i : ℕ) : F :=
  (-1) ^ (m - i) * q ^ ((m - i + 1).choose 2) * q ^ i / (q ^ (m ^ 2 + m + e * m) * (q; q)_(m - i))

/-- The kernel `K_j(n, i)`: chains `n₁ ≤ ⋯ ≤ n_j ≤ n − i` with the factors of `H_n(k, ℓ; 0; q)`
and the last factor `q^{i(c+1)}[n − i − n_j + c; n − i − n_j]`. -/
def n75_l_K (q : F) (ℓ j n i : ℕ) : F :=
  if i ≤ n then n6_t278_cs (n6_t278_facH q 0) 0 ℓ (n - i)
    (fun m c ↦ q ^ (i * (c + 1)) * qChoose q (n - i - m + c) (n - i - m)) j 0 0 0 else 0

lemma n75_l_Y_le (q : F) (r t : ℕ) (ht : t ≤ r) : n75_l_Y q r t = βR q⁻¹ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext n
    simp only [n75_l_Y, βR, ite_eq_left (show t < r by omega), ih (by omega)]

lemma n75_l_Y_add (q : F) (r s : ℕ) :
    n75_l_Y q r (r + s) = (chainβ 1 q⁻¹)^[s] (βR q⁻¹ r) := by
  induction s with
  | zero => exact n75_l_Y_le q r r le_rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext n
    rw [show r + (s + 1) = (r + s) + 1 by ring, n75_l_Y]
    simp only [ite_eq_right (show ¬ r + s < r by omega), one_mul]
    rfl

/-! ### The core identity (one q-binomial theorem) -/

lemma n75_l_core {q : F} (hq : Gen q) (e s p' i n : ℕ) (he : e ≤ 1)
    (hT : 1 ≤ 2 * p' + s + (1 - e)) (h : i + p' ≤ n) :
    ∑ m ∈ Icc i (n - p'), q ^ (p' + m) * q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        q ^ (m * s) * n75_l_dual q e m i =
      q ^ (p' ^ 2 + p') * q ^ (i * (2 * p' + s + (1 - e))) *
        qChoose q (n - p' - i + (2 * p' + s + (1 - e)) - 1) (n - p' - i) := by
  set T := 2 * p' + s + (1 - e) with hTdef
  set M := n - p' - i with hM
  have hq0 := hq.ne_zero
  have hp : ∀ k, (q; q)_k ≠ 0 := hq.poch_q
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show n - p' + 1 - i = M + 1 by omega,
    ← QSeries.Identities.QBinomialDual.poch_div_poch hp T M hT,
    ← QSeries.Identities.QBinomialDual.sum_div_poch hp, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdM : d ≤ M := by have := mem_range.1 hd; omega
  rw [bInv_of_ne (hp _), n75_l_dual, show i + d - i = d by omega,
    show n - (p' + (i + d)) = M - d by omega, show (d + 1).choose 2 = d.choose 2 + d by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring]
  have h1 := hp d
  have h2 := hp (M - d)
  rw [neg_pow]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · simp only [hTdef, Nat.sub_zero, zero_mul, add_zero]
    field_simp
    ring
  · simp only [hTdef, Nat.sub_self, one_mul, add_zero]
    field_simp
    ring

/-! ### One inner step through `D` -/

lemma n75_l_D_Y_succ {q : F} (hq : Gen q) (r t m : ℕ) :
    n75_l_D q (n75_l_Y q r (t + 1)) m = ∑ i ∈ range (m + 1),
      n75_l_dual q (if t < r then 1 else 0) m i * n75_l_D q (n75_l_Y q r t) i := by
  have hq0 := hq.ne_zero
  simp only [n75_l_D, n75_l_Y]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by have := mem_range.1 hi; omega⟩
  rw [bInv_of_ne (hq.inv.poch_q _), poch_inv hq, n75_l_dual, show i + d - i = d by omega,
    zpow_neg, zpow_natCast]
  have h1 := hq.poch_q d
  have h2 : ((-1 : F) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : ((-1 : F) ^ d)⁻¹ = (-1) ^ d := by rw [← inv_pow, inv_neg, inv_one]
  simp only [mul_inv, inv_inv, h4, inv_pow]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-! ### The kernel recursion -/

lemma n75_l_rearr (n : ℕ) (f : ℕ → F) (g h : ℕ → ℕ → F) (A : ℕ → F) :
    ∑ n' ∈ range (n + 1), f n' * ∑ m ∈ range (n' + 1), g n' m * ∑ i ∈ range (m + 1), h m i * A i =
      ∑ i ∈ range (n + 1), (∑ n' ∈ Icc i n, f n' * ∑ m ∈ Icc i n', g n' m * h m i) * A i := by
  have e1 : ∀ n', ∑ m ∈ range (n' + 1), g n' m * ∑ i ∈ range (m + 1), h m i * A i =
      ∑ i ∈ range (n' + 1), ∑ m ∈ Icc i n', g n' m * h m i * A i := fun n' ↦ by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := range (n' + 1)) (s' := fun i ↦ Icc i n') (fun m i ↦ by
      simp only [mem_range, mem_Icc]; omega)]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun m _ ↦ by ring
  simp_rw [e1, mul_sum]
  rw [sum_comm' (t' := range (n + 1)) (s' := fun i ↦ Icc i n) (fun n' i ↦ by
    simp only [mem_range, mem_Icc]; omega)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun n' _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun m _ ↦ by ring

lemma n75_l_point {q : F} (hq : Gen q) (e n i p c χ : ℕ) (he : e ≤ 1) (hχ : χ = 1 - e)
    (hi : i ≤ n) :
    ∑ n' ∈ Icc i n, ∑ m ∈ Icc i n', q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        n75_l_dual q e m i * (if p ≤ n' - m then
          q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p) else 0) =
      ∑ p' ∈ Icc p (n - i), (if 0 ≤ c + 2 * p' + χ then n6_t278_facH q 0 p p' c *
        (q ^ (i * (c + 2 * p' + χ - 0 + 1)) *
          qChoose q (n - i - p' + (c + 2 * p' + χ - 0)) (n - i - p')) else 0) := by
  rw [sum_comm' (t' := Icc i n) (s' := fun m ↦ Icc m n) (fun n' m ↦ by
    simp only [mem_Icc]; omega)]
  have e1 : ∀ m ∈ Icc i n, ∑ n' ∈ Icc m n, q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        n75_l_dual q e m i * (if p ≤ n' - m then
          q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p) else 0) =
      ∑ p' ∈ Icc p (n - m), q ^ (p' + m) * q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) *
        n75_l_dual q e m i * (q ^ (m * (c + 1)) * qChoose q (p' - p + c) (p' - p)) := by
    intro m hm
    have hm' := mem_Icc.1 hm
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    have hf : (range (n + 1 - m)).filter (fun x ↦ p ≤ m + x - m) = Icc p (n - m) := by
      ext x; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hf]
    refine sum_congr rfl fun p' _ ↦ ?_
    rw [show m + p' - m = p' by omega, add_comm m p']
  rw [sum_congr rfl e1, sum_comm' (t' := Icc p (n - i)) (s' := fun p' ↦ Icc i (n - p'))
    (fun m p' ↦ by simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun p' hp' ↦ ?_
  have hp'' := (mem_Icc.1 hp')
  rw [ite_eq_left (Nat.zero_le _), n6_t278_facH]
  have hc := n75_l_core hq e (c + 1) p' i n he (by omega) (by omega)
  have e2 : ∑ m ∈ Icc i (n - p'), q ^ (p' + m) * q ^ ((p' + m) ^ 2) *
      bInv (q; q)_(n - (p' + m)) * n75_l_dual q e m i *
        (q ^ (m * (c + 1)) * qChoose q (p' - p + c) (p' - p)) =
      qChoose q (p' - p + c) (p' - p) * ∑ m ∈ Icc i (n - p'), q ^ (p' + m) *
        q ^ ((p' + m) ^ 2) * bInv (q; q)_(n - (p' + m)) * q ^ (m * (c + 1)) *
          n75_l_dual q e m i := by
    rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
  rw [e2, hc, show 2 * p' + (c + 1) + (1 - e) = c + 2 * p' + χ - 0 + 1 by omega,
    show n - p' - i + (c + 2 * p' + χ - 0 + 1) - 1 = n - i - p' + (c + 2 * p' + χ - 0) by omega,
    show n - p' - i = n - i - p' by omega, show (1 - 0) * p' = p' by ring]
  ring

lemma n75_l_step {q : F} (hq : Gen q) (ℓ j e n i : ℕ) (he : e ≤ 1)
    (hχ : n6_t278_chi ℓ (j + 1) = 1 - e) (hi : i ≤ n) :
    ∑ n' ∈ Icc i n, q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
        ∑ m ∈ Icc i n', n75_l_K q ℓ j n' m * n75_l_dual q e m i = n75_l_K q ℓ (j + 1) n i := by
  have e1 : ∀ n' ∈ Icc i n, q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') *
      ∑ m ∈ Icc i n', n75_l_K q ℓ j n' m * n75_l_dual q e m i =
      ∑ m ∈ Icc i n', n6_t278_cs (n6_t278_facH q 0) 0 ℓ (n - i) (fun p c ↦
        q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') * n75_l_dual q e m i *
          (if p ≤ n' - m then q ^ (m * (c + 1)) * qChoose q (n' - m - p + c) (n' - m - p)
            else 0)) j 0 0 0 := by
    intro n' hn'
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' := mem_Icc.1 hm
    have hn'' := mem_Icc.1 hn'
    rw [n6_t278_cs_mul, n75_l_K, ite_eq_left hm'.2,
      ← n6_t278_cs_bound (n6_t278_facH q 0) 0 ℓ (n - i) _ (n' - m) (by omega) j 0 0 0
        (Nat.zero_le _)]
    ring
  rw [sum_congr rfl e1]
  simp_rw [← n6_t278_cs_sum]
  rw [n75_l_K, ite_eq_left hi, n75_l_cs_snoc, zero_add]
  congr 1
  funext p c
  rw [n75_l_point hq e n i p c _ he hχ hi]

/-! ### Peeling off the chains -/

lemma n75_l_base {q : F} (hq : Gen q) (ℓ n i : ℕ) (hi : i ≤ n) :
    ∑ n' ∈ Icc i n, q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n') * n75_l_dual q 0 n' i =
      n75_l_K q ℓ 0 n i := by
  have hc := n75_l_core hq 0 0 0 i n (by norm_num) (by omega) (by omega)
  simp only [zero_add, Nat.sub_zero, mul_zero, pow_zero, mul_one, add_zero] at hc
  rw [n75_l_K, ite_eq_left hi]
  simp only [n6_t278_cs, Nat.sub_zero, add_zero]
  rw [hc, show n - i + 1 - 1 = n - i by omega]
  simp

lemma n75_l_main {q : F} (hq : Gen q) (r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : ℕ) (hj : j + 1 ≤ r + ℓ)
    (n : ℕ) :
    (chainβ q q)^[j + 1] (n75_l_D q (n75_l_Y q r (r + ℓ))) n =
      ∑ i ∈ range (n + 1), n75_l_K q ℓ j n i * n75_l_D q (n75_l_Y q r (r + ℓ - (j + 1))) i := by
  induction j generalizing n with
  | zero =>
    rw [Function.iterate_one, chainβ, show r + ℓ = (r + ℓ - 1) + 1 by omega]
    simp_rw [n75_l_D_Y_succ hq r (r + ℓ - 1), ite_eq_right (show ¬ r + ℓ - 1 < r by omega),
      show r + ℓ - 1 + 1 - (0 + 1) = r + ℓ - 1 by omega]
    have := n75_l_rearr n (fun n' ↦ q ^ n' * q ^ (n' ^ 2) * bInv (q; q)_(n - n'))
      (fun n' m ↦ if m = n' then 1 else 0) (n75_l_dual q 0)
      (n75_l_D q (n75_l_Y q r (r + ℓ - 1)))
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, mem_Icc] at this
    rw [sum_congr rfl fun n' hn' ↦ by rw [ite_eq_left (by simp at hn'; omega)]] at this
    rw [this]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← n75_l_base hq ℓ n i (by simpa [Nat.lt_succ_iff] using hi)]
    congr 1
    refine sum_congr rfl fun n' hn' ↦ ?_
    rw [ite_eq_left ⟨(mem_Icc.1 hn').1, le_rfl⟩]
  | succ j ih =>
    rw [Function.iterate_succ_apply', chainβ]
    simp_rw [ih (by omega)]
    have ht : r + ℓ - (j + 1) = (r + ℓ - (j + 1 + 1)) + 1 := by omega
    simp_rw [ht, n75_l_D_Y_succ hq r (r + ℓ - (j + 1 + 1))]
    rw [n75_l_rearr]
    refine sum_congr rfl fun i hi ↦ ?_
    congr 1
    refine n75_l_step hq ℓ j _ n i (by split_ifs <;> omega) ?_
      (by simpa [Nat.lt_succ_iff] using hi)
    simp only [n6_t278_chi]
    split_ifs <;> omega

/-- **Lemma 3.1 of Bringmann–Lovejoy–Rolen, the `β` of the pair relative to `q`**: Lovejoy's `β`
(`βL`, Theorem 1.1 (i) of Lovejoy 2014 with `K = k`, `ℓ_L = k − ℓ`) is `H_n(k, ℓ; 0; q)`. -/
theorem n75_l_betaL_eq_H {q : F} (hq : Gen q) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n : ℕ) :
    βL q (k - ℓ) ℓ k n = n6_t278_H q k ℓ 0 n := by
  have hq0 := hq.ne_zero
  have e1 : (fun n : ℕ ↦ q ^ (-((n : ℤ) ^ 2 + n)) * (chainβ 1 q⁻¹)^[ℓ] (βR q⁻¹ (k - ℓ)) n) =
      n75_l_D q (n75_l_Y q (k - ℓ) (k - ℓ + ℓ)) := by
    funext m
    rw [n75_l_Y_add, n75_l_D, div_eq_inv_mul, zpow_neg, ← zpow_natCast]
    push_cast; rfl
  have hmain := n75_l_main hq (k - ℓ) ℓ hℓ1 (k - 1) (by omega) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), show k - ℓ + ℓ - k = 0 by omega] at hmain
  rw [βL, e1, hmain, sum_eq_single 0]
  · simp only [n75_l_D, n75_l_Y, ite_true, pow_zero, add_zero, n75_l_K,
      ite_eq_left (Nat.zero_le n), Nat.sub_zero, zero_mul, one_mul, n6_t278_H]
    simp
  · intro i _ hi
    simp [n75_l_D, n75_l_Y, hi]
  · simp

/-! ### The Bailey pair relative to `q` -/

/-- `α_n = ((1 − q^{2n+1})/(1 − q))q^{(k+1)n²+kn}Σ_{|ν|≤n}(−1)^ν q^{−(p′ν²+βν)/2}`, the `α` of
(3.3) of the paper (`p′ = 2k + 1`, `β = 2(k − ℓ) + 1`). -/
def n75_l_alpha (q : F) (k ℓ n : ℕ) : F :=
  (1 - q ^ (2 * n + 1)) / (1 - q) * q ^ ((k + 1) * n ^ 2 + k * n) *
    ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : F) ^ ν * q ^ (-V105.eν k ℓ ν)

lemma n75_l_alpha_eq {q : F} (_hq : Gen q) (k ℓ n : ℕ) (hℓ : ℓ ≤ k) :
    (q ^ n * q ^ (n ^ 2)) ^ k * (q ^ (n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) *
      ∑ ν ∈ Icc (-(n : ℤ)) n, gP q (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ))
        (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν) = n75_l_alpha q k ℓ n := by
  rw [n75_l_alpha]
  have hs : ∀ ν ∈ Icc (-(n : ℤ)) n, gP q (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ))
      (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν = (-1 : F) ^ ν * q ^ (-V105.eν k ℓ ν) := fun ν _ ↦ by
    rw [gP]
    congr 2
    have h1 := V105.two_eν k ℓ ν
    have h2 := two_PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1)) ν
      ⟨-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + ℓ), by ring⟩
    push_cast [hℓ] at h2 ⊢
    linarith
  rw [sum_congr rfl hs]
  have he : (q ^ n * q ^ (n ^ 2)) ^ k * q ^ (n ^ 2) = q ^ ((k + 1) * n ^ 2 + k * n) := by
    rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
  rw [← he]
  ring

/-- **Lemma 3.1 of Bringmann–Lovejoy–Rolen, (3.3)–(3.4)**: `(α_n, H_n(k, ℓ; 0; q))` is a Bailey
pair relative to `q`, `H_n(k, ℓ; 0; q) = Σ_{r≤n} α_r/((q)_{n−r}(q²; q)_{n+r})`, over any field in
which `q ≠ 0` is not a root of unity, for `1 ≤ ℓ ≤ k`. -/
theorem n75_l_pairQ {q : F} (hq : Gen q) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n : ℕ) :
    n6_t278_H q k ℓ 0 n = ∑ r ∈ range (n + 1),
      n75_l_alpha q k ℓ r / ((q; q)_(n - r) * (q * q; q)_(n + r)) := by
  have hp := lovejoy_i hq (k - ℓ) ℓ k
  rw [isBaileyPair_iff hq hq.poch_qq] at hp
  rw [← n75_l_betaL_eq_H hq k ℓ hℓ1 hℓ n, hp n]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [n75_l_alpha_eq hq k ℓ r hℓ]

end MockTheta.N75
