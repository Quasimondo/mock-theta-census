module

public import MockTheta.N77PT303
import Mathlib.Tactic

/-!
# v278 §1, §5: the odd-`k` amplitude `𝒲̃_{[h]}` and its block multiplier

Notation of v278: `c_n(p) = (−1)ⁿp^{n(n+1)}(p; p²)_n` (`N1.n1_c`, over any commutative ring),
`𝒲̃_{[h]}(T; p) = Σ_{n<h} c_n(p)Tⁿ` (`n77_o9_W`), and its coefficient polynomial
`Ã_h(T; p) = Σ_{n<h} c_n(p)Tⁿ ∈ R[T]` (`n77_o9_Apol`).

* `n77_o9_prod`: `Π_{j<h}(1 − cω^j) = 1 − c^h` for a primitive `h`-th root of unity `ω` in a domain;
* `n77_o9_c_add`: the block multiplier of Lemma P380 (1), `c_{n+h}(p) = −2c_n(p)` for a primitive
  `2h`-th root of unity `p` in a domain, hence `u_{n+h}(T; p) = (−2Tʰ)u_n(T; p)`;
* `n77_o9_W_mul`: `𝒲̃_{[Lr]}(T; p) = 𝒲̃_{[r]}(T; p)·Σ_{m<L}(−2T^r)^m` (`p` primitive of order `2r`);
* `n77_o9_W_eq_n1W`: `𝒲̃_{[h]}(T; p) = 𝒲_{[r]}(T; p)` if `p^r = 1`, `r` odd, `(r − 1)/2 < h`;
* `n77_o9_geom_char`: `Σ_{m<L}(−2Y)^m·(1 + 2Y) = (1 + 2Y)^L` in characteristic `ℓ`, `L = ℓ^a` odd.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z2

section Ring

variable {R : Type*} [CommRing R]

/-- `𝒲̃_{[h]}(T; p) = Σ_{n<h} c_n(p)Tⁿ` (v278, Notation). -/
def n77_o9_W (h : ℕ) (p T : R) : R := ∑ n ∈ range h, n1_c p n * T ^ n

/-- `Ã_h(T; p) = Σ_{n<h} c_n(p)Tⁿ` as a polynomial in `T`. -/
def n77_o9_Apol (h : ℕ) (p : R) : R[X] := ∑ n ∈ range h, C (n1_c p n) * X ^ n

lemma n77_o9_W_map {S : Type*} [CommRing S] (f : R →+* S) (h : ℕ) (p T : R) :
    f (n77_o9_W h p T) = n77_o9_W h (f p) (f T) := by
  simp [n77_o9_W, map_sum, n1_c_map]

lemma n77_o9_Apol_eval (h : ℕ) (p T : R) : (n77_o9_Apol h p).eval T = n77_o9_W h p T := by
  simp [n77_o9_Apol, n77_o9_W, eval_finsetSum]

lemma n77_o9_Apol_map {S : Type*} [CommRing S] (f : R →+* S) (h : ℕ) (p : R) :
    (n77_o9_Apol h p).map f = n77_o9_Apol h (f p) := by
  rw [n77_o9_Apol, n77_o9_Apol, Polynomial.map_sum]
  exact sum_congr rfl fun n _ ↦ by rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    n1_c_map]

lemma n77_o9_Apol_coeff (h : ℕ) (p : R) (n : ℕ) :
    (n77_o9_Apol h p).coeff n = if n < h then n1_c p n else 0 := by
  rw [n77_o9_Apol, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range]

lemma n77_o9_Apol_natDegree (h : ℕ) (p : R) : (n77_o9_Apol h p).natDegree ≤ h - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hn; omega)

/-- For `h ≥ 1`, `𝒲̃_{[h]} = 𝒲_{[2h−1]}` as sums (the cut of `𝒲` after `n = h − 1`). -/
lemma n77_o9_W_eq_n1 {h : ℕ} (hh : 0 < h) (p T : R) : n77_o9_W h p T = n1_W (2 * h - 1) p T := by
  rw [n77_o9_W, n1_W, show (2 * h - 1 - 1) / 2 + 1 = h by omega]

lemma n77_o9_Apol_eq {h : ℕ} (hh : 0 < h) (p : R) : n77_o9_Apol h p = zf_Apol (h - 1) p := by
  rw [n77_o9_Apol, zf_Apol, show h - 1 + 1 = h by omega]
  rfl

lemma n77_o9_c_zero (p : R) : n1_c p 0 = 1 := by simp [n1_c]

lemma n77_o9_c_succ (p : R) (n : ℕ) :
    n1_c p (n + 1) = -(p ^ (2 * n + 2) * (1 - p ^ (2 * n + 1))) * n1_c p n := by
  rw [n1_c, n1_c, qPochhammer, qPochhammer, prod_range_succ, ← pow_mul,
    show p * p ^ (2 * n) = p ^ (2 * n + 1) by ring,
    show (n + 1) * (n + 1 + 1) = n * (n + 1) + (2 * n + 2) by ring, pow_add, pow_succ (-1 : R)]
  ring

/-- `c_{n+m}(p) = (−1)^m p^{m(2n+m+1)} Π_{j<m}(1 − p^{2n+2j+1})·c_n(p)`. -/
lemma n77_o9_c_add_gen (p : R) (n m : ℕ) :
    n1_c p (n + m) = (-1) ^ m * p ^ (m * (2 * n + m + 1)) *
      (∏ j ∈ range m, (1 - p ^ (2 * n + 1) * (p ^ 2) ^ j)) * n1_c p n := by
  rw [n1_c, n1_c, qPochhammer, qPochhammer, prod_range_add]
  have e1 : ∀ j, 1 - p * (p ^ 2) ^ (n + j) = 1 - p ^ (2 * n + 1) * (p ^ 2) ^ j := fun j ↦ by
    rw [pow_add, ← pow_mul, ← pow_mul]; ring
  simp only [e1]
  rw [show (n + m) * (n + m + 1) = n * (n + 1) + m * (2 * n + m + 1) by ring, pow_add, pow_add]
  ring

/-- The sum of a geometric progression in blocks. -/
lemma n77_o9_W_blocks_gen {r : ℕ} {p : R} (hc : ∀ n, n1_c p (n + r) = -2 * n1_c p n)
    (L : ℕ) (T : R) :
    n77_o9_W (L * r) p T = n77_o9_W r p T * ∑ m ∈ range L, (-2 * T ^ r) ^ m := by
  have hblk : ∀ m s, n1_c p (m * r + s) = (-2) ^ m * n1_c p s := by
    intro m s
    induction m with
    | zero => simp
    | succ m ih => rw [show (m + 1) * r + s = m * r + s + r by ring, hc, ih, pow_succ]; ring
  induction L with
  | zero => simp [n77_o9_W]
  | succ L ih =>
    rw [show (L + 1) * r = L * r + r by ring, n77_o9_W, sum_range_add, ← n77_o9_W, ih,
      sum_range_succ, mul_add, n77_o9_W, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hblk, pow_add, mul_pow, ← pow_mul, mul_comm r L]
    ring

/-- `Ã_h(T; p) = 𝒲̃_{[h]}(T; C p)` in `R[T]`. -/
lemma n77_o9_Apol_eq_W (h : ℕ) (p : R) : n77_o9_Apol h p = n77_o9_W h (C p) X := by
  rw [n77_o9_Apol, n77_o9_W]
  exact sum_congr rfl fun n _ ↦ by rw [← n1_c_map C]

/-- `𝒲̃_{[h]} ≡ 𝒲_{[r]}` modulo `1 − p^r`, `r` odd, `(r − 1)/2 < h` (the coefficients `c_n`,
`n > (r − 1)/2`, contain the factor `1 − p^r`). -/
lemma n77_o9_W_sub_dvd (p T : R) {r h : ℕ} (hr : Odd r) (hrh : (r - 1) / 2 < h) :
    1 - p ^ r ∣ n77_o9_W h p T - n1_W r p T := by
  obtain ⟨d, rfl⟩ := hr
  have hd : (2 * d + 1 - 1) / 2 = d := by omega
  rw [hd] at hrh
  rw [n77_o9_W, n1_W, hd, ← sum_range_add_sum_Ico _ (show d + 1 ≤ h by omega),
    add_sub_cancel_left]
  exact dvd_sum fun n hn ↦ (n1_c_dvd p (by rw [mem_Ico] at hn; omega)).mul_right _

/-- `𝒲̃_{[h]}(T; p) = 𝒲_{[r]}(T; p)` if `p^r = 1`, `r` odd, `(r − 1)/2 < h`. -/
lemma n77_o9_W_eq_n1W {r h : ℕ} (hr : Odd r) (hrh : (r - 1) / 2 < h) {p : R} (hp : p ^ r = 1)
    (T : R) : n77_o9_W h p T = n1_W r p T := by
  obtain ⟨y, hy⟩ := n77_o9_W_sub_dvd p T hr hrh
  rw [hp, sub_self, zero_mul, sub_eq_zero] at hy
  exact hy

/-- In characteristic `ℓ`, `L = ℓ^a` odd: `Σ_{m<L}(−2Y)^m·(1 + 2Y) = (1 + 2Y)^L`. -/
lemma n77_o9_geom_char {ℓ a : ℕ} [Fact ℓ.Prime] [CharP R ℓ] (hodd : Odd (ℓ ^ a)) (Y : R) :
    (∑ m ∈ range (ℓ ^ a), (-2 * Y) ^ m) * (1 + 2 * Y) = (1 + 2 * Y) ^ ℓ ^ a := by
  calc (∑ m ∈ range (ℓ ^ a), (-2 * Y) ^ m) * (1 + 2 * Y) =
        -((∑ m ∈ range (ℓ ^ a), (-2 * Y) ^ m) * (-2 * Y - 1)) := by ring
    _ = -((-2 * Y) ^ ℓ ^ a - 1) := by rw [geom_sum_mul]
    _ = 1 + (2 * Y) ^ ℓ ^ a := by rw [show -2 * Y = -(2 * Y) by ring, hodd.neg_pow]; ring
    _ = (1 + 2 * Y) ^ ℓ ^ a := by rw [add_pow_char_pow, one_pow]

end Ring

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- `Π_{j<h}(1 − cω^j) = 1 − c^h` for a primitive `h`-th root of unity `ω`. -/
lemma n77_o9_prod {h : ℕ} (hh : 0 < h) {ω : K} (hω : IsPrimitiveRoot ω h) (c : K) :
    ∏ j ∈ range h, (1 - c * ω ^ j) = 1 - c ^ h := by
  classical
  have e := hω.pow_sub_pow_eq_prod_sub_mul (1 : K) c hh
  rw [one_pow] at e
  rw [e]
  have hinj : Set.InjOn (fun j : ℕ ↦ ω ^ j) (range h) := fun i hi j hj hij ↦
    hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have himg : (range h).image (fun j ↦ ω ^ j) = Polynomial.nthRootsFinset h (1 : K) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro μ hμ
      obtain ⟨j, -, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hh, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    · rw [card_image_of_injOn hinj, card_range, hω.card_nthRootsFinset]
  rw [← himg, prod_image hinj]
  exact prod_congr rfl fun j _ ↦ by ring

/-- `p^h = −1` for a primitive `2h`-th root of unity `p`. -/
lemma n77_o9_pow_half {h : ℕ} (hh : 0 < h) {p : K} (hp : IsPrimitiveRoot p (2 * h)) :
    p ^ h = -1 := by
  have h2 : IsPrimitiveRoot (p ^ h) 2 := by
    have := hp.pow_of_dvd hh.ne' (Dvd.intro_left 2 rfl)
    rwa [Nat.mul_div_cancel _ hh] at this
  exact h2.eq_neg_one_of_two_right

omit [IsDomain K] in
lemma n77_o9_sq_prim {h : ℕ} {p : K} (hp : IsPrimitiveRoot p (2 * h)) :
    IsPrimitiveRoot (p ^ 2) h := by
  have := hp.pow_of_dvd two_ne_zero (Dvd.intro h rfl)
  rwa [Nat.mul_div_cancel_left _ two_pos] at this

/-- **The block multiplier** (v278 Lemma P380 (1), `p`-side): `c_{n+h}(p) = −2c_n(p)` for a
primitive `2h`-th root of unity `p`. -/
lemma n77_o9_c_add {h : ℕ} (hh : 0 < h) {p : K} (hp : IsPrimitiveRoot p (2 * h)) (n : ℕ) :
    n1_c p (n + h) = -2 * n1_c p n := by
  have hph := n77_o9_pow_half hh hp
  rw [n77_o9_c_add_gen, n77_o9_prod hh (n77_o9_sq_prim hp)]
  have e1 : p ^ (h * (2 * n + h + 1)) = (-1) ^ (2 * n + h + 1) := by rw [pow_mul, hph]
  have e2 : (p ^ (2 * n + 1)) ^ h = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hph, Odd.neg_one_pow ⟨n, rfl⟩]
  rw [e1, e2, ← pow_add, show h + (2 * n + h + 1) = 2 * (n + h) + 1 by ring,
    pow_succ, pow_mul]
  norm_num

/-- `u_{n+h}(T; p) = (−2Tʰ)·u_n(T; p)`, `u_n(T; p) = c_n(p)Tⁿ`. -/
lemma n77_o9_u_add {h : ℕ} (hh : 0 < h) {p : K} (hp : IsPrimitiveRoot p (2 * h)) (T : K)
    (n : ℕ) : n1_c p (n + h) * T ^ (n + h) = -2 * T ^ h * (n1_c p n * T ^ n) := by
  rw [n77_o9_c_add hh hp, pow_add]; ring

/-- `𝒲̃_{[Lr]}(T; p) = 𝒲̃_{[r]}(T; p)·Σ_{m<L}(−2T^r)^m` for a primitive `2r`-th root `p`. -/
lemma n77_o9_W_mul {r : ℕ} (hr : 0 < r) {p : K} (hp : IsPrimitiveRoot p (2 * r)) (L : ℕ)
    (T : K) : n77_o9_W (L * r) p T = n77_o9_W r p T * ∑ m ∈ range L, (-2 * T ^ r) ^ m :=
  n77_o9_W_blocks_gen (n77_o9_c_add hr hp) L T

/-- The same in `K[T]`: `Ã_{Lr}(T; p) = Ã_r(T; p)·Σ_{m<L}(−2T^r)^m`. -/
lemma n77_o9_Apol_mul {r : ℕ} (hr : 0 < r) {p : K} (hp : IsPrimitiveRoot p (2 * r)) (L : ℕ) :
    n77_o9_Apol (L * r) p = n77_o9_Apol r p * ∑ m ∈ range L, (-2 * X ^ r) ^ m := by
  rw [n77_o9_Apol_eq_W, n77_o9_Apol_eq_W]
  refine n77_o9_W_blocks_gen (fun n ↦ ?_) L X
  rw [← n1_c_map C, ← n1_c_map C, n77_o9_c_add hr hp, map_mul, map_neg, map_ofNat]

end Domain

end MockTheta.N77
