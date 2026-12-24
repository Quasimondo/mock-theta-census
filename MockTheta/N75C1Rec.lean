module

public import MockTheta.LemmaP191
import Mathlib.Tactic

/-!
# v216 §4: the recipe (R_{N′})

The recipe of v216 §4, written over any type with `+`, `·`, `0`, `1` and rational constants, so
that the same definition can be evaluated in `ℂ` and in an exact model of a number field.

With `s = √τ` and `X = s·x`, the series
`𝒯(X, τ) = τ/8 + X/2 + X²/(2τ) + iũ₀X/τ + Σ_r [Li₂(z_r)/(2N′τ) + ½Li₁(z_r) +
Σ_{k≥1} B_{2k}(2N′τ)^{2k−1}Li_{2−2k}(z_r)/(2k)!]`, `z_r = w₀ξ^r e^{X − 2rτ}`, expanded by
`Li_n(x e^Y) = Σ_m Li_{n−m}(x)Y^m/m!`, is a series in `s` whose coefficients are polynomials in
`x`; the terms of positive weight (positive power of `s`) form `S`, and `S_n` (`n75_c1_S`) is the
coefficient of `s^n`. Only `Li_{−k}(x_r)`, `k ≥ 0`, occur in `S` (the argument `li r k`).
`e^S = Σ_n E_n s^n` (`n75_c1_Es`, `nE_n = Σ_{k=1}^n kS_kE_{n−k}`), and `c_j` is the coefficient of
`τ^j = s^{2j}` in `⟨e^S⟩` with `⟨X^{2m}⟩ = (2m − 1)!!(τ/Φ″)^m`, i.e. `⟨x^{2m}⟩ = (2m − 1)!!/Φ″^m`
(`n75_c1_recG`, with `ip = 1/Φ″`).

`n75_c1_map_recG`: a map that preserves `+`, `·`, `0`, `1` and the rational constants commutes
with the recipe. `n75_c1_rec` is the recipe in `ℂ`: `li r k = Li_{−k}(w₀ξ^r)` (`V190.Lneg`), the
Bernoulli numbers of Mathlib, and `Φ″ = −1 − (1/(2N′))Σ_r Li₀(w₀ξ^r)`; `n75_c1_frc` is the
constant `𝔠`.
-/

@[expose] public section

open Complex

namespace MockTheta.N75

section Gen

variable {α : Type*} [Add α] [Mul α] [Zero α] [One α] [RatCast α]

/-- `y^n`, by repeated multiplication. -/
def n75_c1_gpow (y : α) : ℕ → α
  | 0 => 1
  | n + 1 => n75_c1_gpow y n * y

/-- The sum of a list. -/
def n75_c1_lsum (l : List α) : α := l.foldr (· + ·) 0

/-- `Δ^i[xⁿ](1) = Σ_{k ≤ i} (−1)^{i−k}C(i, k)(1 + k)ⁿ`. -/
def n75_c1_dd (n i : ℕ) : ℤ :=
  ((List.range (i + 1)).map fun k ↦ (-1) ^ (i - k) * (i.choose k : ℤ) * ((1 + k : ℕ) : ℤ) ^ n).sum

/-- `Li_{−n}(x) = Σ_{i ≤ n} Δ^i[xⁿ](1)·y^{i+1}`, `y = x/(1 − x)`. -/
def n75_c1_pN (n : ℕ) (y : α) : α :=
  n75_c1_lsum ((List.range (n + 1)).map fun i ↦
    ((n75_c1_dd n i : ℚ) : α) * n75_c1_gpow y (i + 1))

/-- Sum of polynomials (coefficient lists). -/
def n75_c1_padd : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: n75_c1_padd p q

/-- A constant times a polynomial. -/
def n75_c1_pscale (c : α) (p : List α) : List α := p.map (c * ·)

/-- Product of polynomials. -/
def n75_c1_pmul : List α → List α → List α
  | [], _ => []
  | a :: p, q => n75_c1_padd (n75_c1_pscale a q) (0 :: n75_c1_pmul p q)

/-- The monomial `c·x^d`. -/
def n75_c1_mono (d : ℕ) (c : α) : List α := List.replicate d 0 ++ [c]

/-- Sum of a list of polynomials. -/
def n75_c1_psum (l : List (List α)) : List α := l.foldr n75_c1_padd []

/-- The terms `s^n` of `Li₂(z_r)/(2N′τ)`: `m + k = n + 2`, `2 ≤ m`, `k ≤ m`,
`Li_{2−m}(x_r)/m!·C(m, k)(−2r)^k x^{m−k}/(2N′)`. -/
def n75_c1_SLi2 (Np : ℕ) (li : ℕ → ℕ → α) (n r : ℕ) : List (List α) :=
  (List.range (n + 3)).flatMap fun m ↦
    if 2 ≤ m ∧ n + 2 - m ≤ m then
      [n75_c1_mono (m - (n + 2 - m))
        (((1 / (2 * Np) / m.factorial * (m.choose (n + 2 - m)) * (-2 * r) ^ (n + 2 - m) : ℚ) : α) *
          li r (m - 2))]
    else []

/-- The terms `s^n` of `½Li₁(z_r)`: `m + k = n`, `1 ≤ m`, `k ≤ m`. -/
def n75_c1_SLi1 (li : ℕ → ℕ → α) (n r : ℕ) : List (List α) :=
  (List.range (n + 1)).flatMap fun m ↦
    if 1 ≤ m ∧ n - m ≤ m then
      [n75_c1_mono (m - (n - m))
        (((1 / 2 / m.factorial * (m.choose (n - m)) * (-2 * r) ^ (n - m) : ℚ) : α) * li r (m - 1))]
    else []

/-- The terms `s^n` of `B_{2κ}(2N′τ)^{2κ−1}Li_{2−2κ}(z_r)/(2κ)!`, `1 ≤ κ`:
`m + k = n + 2 − 4κ`, `k ≤ m`. -/
def n75_c1_SBer (Np : ℕ) (li : ℕ → ℕ → α) (b : ℕ → ℚ) (n r : ℕ) : List (List α) :=
  (List.range (n + 1)).flatMap fun κ ↦ (List.range (n + 3)).flatMap fun m ↦
    if 1 ≤ κ ∧ m + 4 * κ ≤ n + 2 ∧ n + 2 - 4 * κ - m ≤ m then
      [n75_c1_mono (m - (n + 2 - 4 * κ - m))
        (((b (2 * κ) * (2 * Np) ^ (2 * κ - 1) / (2 * κ).factorial / m.factorial *
          (m.choose (n + 2 - 4 * κ - m)) * (-2 * r) ^ (n + 2 - 4 * κ - m) : ℚ) : α) *
          li r (2 * κ - 2 + m))]
    else []

/-- `S_n`, the coefficient of `s^n` (`n ≥ 1`) of the terms of positive weight of `𝒯`, as a
polynomial in `x`. -/
def n75_c1_S (Np : ℕ) (li : ℕ → ℕ → α) (b : ℕ → ℚ) (n : ℕ) : List α :=
  n75_c1_psum ((if n = 1 then [n75_c1_mono 1 ((1 / 2 : ℚ) : α)] else []) ++
    (if n = 2 then [n75_c1_mono 0 ((1 / 8 : ℚ) : α)] else []) ++
    (List.range Np).flatMap fun r ↦
      n75_c1_SLi2 Np li n r ++ n75_c1_SLi1 li n r ++ n75_c1_SBer Np li b n r)

/-- `E_n = (1/n)Σ_{k=1}^n k·S_k·E_{n−k}`, from the list `[E_0, …, E_{n−1}]`. -/
def n75_c1_Enext (S : ℕ → List α) (E : List (List α)) (n : ℕ) : List α :=
  n75_c1_pscale ((1 / n : ℚ) : α) (n75_c1_psum ((List.range n).map fun i ↦
    n75_c1_pscale (((i + 1 : ℕ) : ℚ) : α) (n75_c1_pmul (S (i + 1)) (E.getD (n - 1 - i) []))))

/-- `[E_0, …, E_n]`, `e^{Σ_{k≥1} S_k s^k} = Σ_n E_n s^n`. -/
def n75_c1_Es (S : ℕ → List α) : ℕ → List (List α)
  | 0 => [[1]]
  | n + 1 => n75_c1_Es S n ++ [n75_c1_Enext S (n75_c1_Es S n) (n + 1)]

/-- `⟨p(x)⟩` with `⟨x^{2m}⟩ = (2m − 1)!!·ip^m`, `⟨x^{2m+1}⟩ = 0`. -/
def n75_c1_gauss (ip : α) (p : List α) : α :=
  n75_c1_lsum ((List.range p.length).map fun d ↦
    if d % 2 = 0 then p.getD d 0 * (((d - 1).doubleFactorial : ℚ) : α) * n75_c1_gpow ip (d / 2)
    else 0)

/-- **The recipe (R_{N′})** of v216 §4: `c_j` is the coefficient of `τ^j` in `⟨e^S⟩`;
`li r k = Li_{−k}(w₀ξ^r)`, `b` the Bernoulli numbers, `ip = 1/Φ″`. -/
def n75_c1_recG (Np : ℕ) (li : ℕ → ℕ → α) (b : ℕ → ℚ) (ip : α) (j : ℕ) : α :=
  n75_c1_gauss ip ((n75_c1_Es (n75_c1_S Np li b) (2 * j)).getD (2 * j) [])

end Gen

/-! ### Maps that preserve the operations commute with the recipe -/

section Map

variable {α β : Type*} [Add α] [Mul α] [Zero α] [One α] [RatCast α]
  [Add β] [Mul β] [Zero β] [One β] [RatCast β] {f : α → β}

/-- `f` preserves `+`, `·`, `0`, `1` and the rational constants. -/
structure n75_c1_IsHom (f : α → β) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  mul : ∀ x y, f (x * y) = f x * f y
  zero : f 0 = 0
  one : f 1 = 1
  rat : ∀ q : ℚ, f (q : α) = (q : β)

lemma n75_c1_map_gpow (hf : n75_c1_IsHom f) (y : α) (n : ℕ) :
    f (n75_c1_gpow y n) = n75_c1_gpow (f y) n := by
  induction n with
  | zero => simp [n75_c1_gpow, hf.one]
  | succ n ih => simp [n75_c1_gpow, hf.mul, ih]

lemma n75_c1_map_lsum (hf : n75_c1_IsHom f) (l : List α) :
    f (n75_c1_lsum l) = n75_c1_lsum (l.map f) := by
  induction l with
  | nil => simp [n75_c1_lsum, hf.zero]
  | cons a l ih =>
    simp only [n75_c1_lsum, List.foldr_cons, List.map_cons] at ih ⊢; rw [hf.add, ih]

lemma n75_c1_map_pN (hf : n75_c1_IsHom f) (n : ℕ) (y : α) :
    f (n75_c1_pN n y) = n75_c1_pN n (f y) := by
  rw [n75_c1_pN, n75_c1_map_lsum hf, n75_c1_pN, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [hf.mul, hf.rat, n75_c1_map_gpow hf]

lemma n75_c1_map_padd (hf : n75_c1_IsHom f) (p q : List α) :
    (n75_c1_padd p q).map f = n75_c1_padd (p.map f) (q.map f) := by
  induction p generalizing q with
  | nil => simp [n75_c1_padd]
  | cons a p ih =>
    cases q with
    | nil => simp [n75_c1_padd]
    | cons b q => simp [n75_c1_padd, hf.add, ih]

lemma n75_c1_map_pscale (hf : n75_c1_IsHom f) (c : α) (p : List α) :
    (n75_c1_pscale c p).map f = n75_c1_pscale (f c) (p.map f) := by
  simp [n75_c1_pscale, hf.mul]

lemma n75_c1_map_pmul (hf : n75_c1_IsHom f) (p q : List α) :
    (n75_c1_pmul p q).map f = n75_c1_pmul (p.map f) (q.map f) := by
  induction p with
  | nil => simp [n75_c1_pmul]
  | cons a p ih =>
    simp only [n75_c1_pmul, List.map_cons]
    rw [n75_c1_map_padd hf, n75_c1_map_pscale hf, List.map_cons, ih, hf.zero]

lemma n75_c1_map_mono (hf : n75_c1_IsHom f) (d : ℕ) (c : α) :
    (n75_c1_mono d c).map f = n75_c1_mono d (f c) := by
  simp [n75_c1_mono, hf.zero]

lemma n75_c1_map_psum (hf : n75_c1_IsHom f) (l : List (List α)) :
    (n75_c1_psum l).map f = n75_c1_psum (l.map (List.map f)) := by
  induction l with
  | nil => simp [n75_c1_psum]
  | cons a l ih =>
    simp only [n75_c1_psum, List.foldr_cons, List.map_cons] at ih ⊢
    rw [n75_c1_map_padd hf, ih]

lemma n75_c1_map_S (hf : n75_c1_IsHom f) (Np : ℕ) (li : ℕ → ℕ → α) (b : ℕ → ℚ) (n : ℕ) :
    (n75_c1_S Np li b n).map f = n75_c1_S Np (fun r k ↦ f (li r k)) b n := by
  rw [n75_c1_S, n75_c1_map_psum hf, n75_c1_S]
  congr 1
  simp only [List.map_append, List.map_flatMap, n75_c1_SLi2, n75_c1_SLi1, n75_c1_SBer]
  congr 1
  · congr 1 <;> split_ifs <;> simp [n75_c1_map_mono hf, hf.rat]
  · refine List.flatMap_congr fun r _ ↦ ?_
    congr 1
    · congr 1 <;> refine List.flatMap_congr fun m _ ↦ ?_ <;> split_ifs <;>
        simp [n75_c1_map_mono hf, hf.mul, hf.rat]
    · refine List.flatMap_congr fun κ _ ↦ List.flatMap_congr fun m _ ↦ ?_
      split_ifs <;> simp [n75_c1_map_mono hf, hf.mul, hf.rat]

omit [Add α] [Mul α] [Zero α] [One α] [RatCast α] [Add β] [Mul β] [Zero β] [One β]
  [RatCast β] in
lemma n75_c1_map_getD (l : List (List α)) (i : ℕ) :
    ((l.map (List.map f)).getD i []) = (l.getD i []).map f := by
  rw [show ([] : List β) = List.map f [] from rfl, List.getD_map]

lemma n75_c1_map_Es (hf : n75_c1_IsHom f) (S : ℕ → List α) (n : ℕ) :
    (n75_c1_Es S n).map (List.map f) = n75_c1_Es (fun k ↦ (S k).map f) n := by
  induction n with
  | zero => simp [n75_c1_Es, hf.one]
  | succ n ih =>
    rw [n75_c1_Es, n75_c1_Es, List.map_append, ih, List.map_singleton]
    congr 2
    rw [n75_c1_Enext, n75_c1_Enext, n75_c1_map_pscale hf, n75_c1_map_psum hf, hf.rat,
      List.map_map]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [n75_c1_map_pscale hf, n75_c1_map_pmul hf, hf.rat, ← ih, n75_c1_map_getD]

lemma n75_c1_map_gauss (hf : n75_c1_IsHom f) (ip : α) (p : List α) :
    f (n75_c1_gauss ip p) = n75_c1_gauss (f ip) (p.map f) := by
  rw [n75_c1_gauss, n75_c1_map_lsum hf, n75_c1_gauss, List.map_map, List.length_map]
  congr 1
  refine List.map_congr_left fun d _ ↦ ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [hf.mul, hf.mul, hf.rat, n75_c1_map_gpow hf, ← hf.zero, List.getD_map]
  · exact hf.zero

theorem n75_c1_map_recG (hf : n75_c1_IsHom f) (Np : ℕ) (li : ℕ → ℕ → α) (b : ℕ → ℚ) (ip : α)
    (j : ℕ) :
    f (n75_c1_recG Np li b ip j) = n75_c1_recG Np (fun r k ↦ f (li r k)) b (f ip) j := by
  rw [n75_c1_recG, n75_c1_map_gauss hf, n75_c1_recG]
  congr 1
  have e : (fun k ↦ (n75_c1_S Np li b k).map f) = n75_c1_S Np (fun r k ↦ f (li r k)) b :=
    funext fun k ↦ n75_c1_map_S hf Np li b k
  rw [← e, ← n75_c1_map_Es hf, n75_c1_map_getD]

end Map

/-- `c_j` depends only on `li r i` for `r < N′`, `i ≤ 2j`, and on `B_{2κ}` for `4κ ≤ 2j + 2`. -/
lemma n75_c1_recG_congr {α : Type*} [Add α] [Mul α] [Zero α] [One α] [RatCast α]
    (Np : ℕ) {li li' : ℕ → ℕ → α} {b b' : ℕ → ℚ} (ip : α) (j : ℕ)
    (hli : ∀ r, r < Np → ∀ i, i ≤ 2 * j → li r i = li' r i)
    (hb : ∀ κ, 1 ≤ κ → 4 * κ ≤ 2 * j + 2 → b (2 * κ) = b' (2 * κ)) :
    n75_c1_recG Np li b ip j = n75_c1_recG Np li' b' ip j := by
  have hS : ∀ n, n ≤ 2 * j → n75_c1_S Np li b n = n75_c1_S Np li' b' n := fun n hn ↦ by
    simp only [n75_c1_S, n75_c1_SBer, n75_c1_SLi1, n75_c1_SLi2]
    congr 2
    refine List.flatMap_congr fun r hr ↦ ?_
    have hr' : r < Np := List.mem_range.1 hr
    congr 1
    · congr 1
      · refine List.flatMap_congr fun m hm ↦ ?_
        have := List.mem_range.1 hm
        split_ifs with h
        · rw [hli r hr' (m - 2) (by omega)]
        · rfl
      · refine List.flatMap_congr fun m hm ↦ ?_
        have := List.mem_range.1 hm
        split_ifs with h
        · rw [hli r hr' (m - 1) (by omega)]
        · rfl
    · refine List.flatMap_congr fun κ _ ↦ List.flatMap_congr fun m _ ↦ ?_
      split_ifs with h
      · rw [hb κ h.1 (by omega), hli r hr' (2 * κ - 2 + m) (by omega)]
      · rfl
  have hE : ∀ n, n ≤ 2 * j →
      n75_c1_Es (n75_c1_S Np li b) n = n75_c1_Es (n75_c1_S Np li' b') n := fun n ↦ by
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [n75_c1_Es, n75_c1_Es, ih (by omega), n75_c1_Enext, n75_c1_Enext]
      congr 4
      refine List.map_congr_left fun i hi ↦ ?_
      rw [hS (i + 1) (by simp at hi; omega)]
  rw [n75_c1_recG, n75_c1_recG, hE _ le_rfl]

/-! ### In `ℂ` -/

lemma n75_c1_lsum_range {β : Type*} [AddCommMonoid β] (g : ℕ → β) (n : ℕ) :
    n75_c1_lsum ((List.range n).map g) = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [n75_c1_lsum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, Finset.sum_range_succ, ← ih]
    simp only [n75_c1_lsum, List.foldr_append, List.map_singleton, List.foldr_cons,
      List.foldr_nil, add_zero]
    generalize (List.map g (List.range n)) = l
    induction l with
    | nil => simp
    | cons a l ihl => simp only [List.foldr_cons, ihl]; abel

lemma n75_c1_gpow_eq {β : Type*} [Monoid β] (y : β) (n : ℕ) : n75_c1_gpow y n = y ^ n := by
  induction n with
  | zero => rw [n75_c1_gpow, pow_zero]
  | succ n ih => rw [n75_c1_gpow, ih, pow_succ]

lemma n75_c1_list_sum_cast (g : ℕ → ℤ) (m : ℕ) :
    ((((List.range m).map g).sum : ℚ) : ℂ) = ∑ k ∈ Finset.range m, ((g k : ℤ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ← ih]
    push_cast; simp

lemma n75_c1_dd_cast (n i : ℕ) :
    ((n75_c1_dd n i : ℚ) : ℂ) = V190.DN i (fun x ↦ x ^ n) 1 := by
  rw [n75_c1_dd, n75_c1_list_sum_cast, V190.DN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; ring

/-- The polynomial form of `Li_{−n}` agrees with `V190.Lneg`. -/
lemma n75_c1_pN_eq_Lneg (n : ℕ) (z : ℂ) : n75_c1_pN n (z / (1 - z)) = V190.Lneg n z := by
  rw [n75_c1_pN, n75_c1_lsum_range, V190.Lneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [n75_c1_gpow_eq, n75_c1_dd_cast, mul_comm]

noncomputable section

/-- `Φ″ = −1 − (1/(2N′))·Σ_{r<N′} Li₀(w₀ξ^r)`. -/
def n75_c1_PhiPP (Np : ℕ) (ξ w0 : ℂ) : ℂ :=
  -1 - (∑ r ∈ Finset.range Np, V190.Lneg 0 (w0 * ξ ^ r)) / (2 * Np)

/-- **The recipe (R_{N′})** in `ℂ`: `c^{(N′)}_j(ξ, w₀)`. -/
def n75_c1_rec (Np : ℕ) (ξ w0 : ℂ) (j : ℕ) : ℂ :=
  n75_c1_recG Np (fun r k ↦ V190.Lneg k (w0 * ξ ^ r)) bernoulli (n75_c1_PhiPP Np ξ w0)⁻¹ j

/-- The constant `𝔠 = (−Φ″)^{−1/2}·e^{iũ₀/2}·Π_{r<N′} (1 − w₀ξ^r)^{r/N′−1/2}` (principal
powers). -/
def n75_c1_frc (Np : ℕ) (ξ w0 u0 : ℂ) : ℂ :=
  (-n75_c1_PhiPP Np ξ w0) ^ (-(1 / 2 : ℂ)) * cexp (I * u0 / 2) *
    ∏ r ∈ Finset.range Np, (1 - w0 * ξ ^ r) ^ ((r : ℂ) / Np - 1 / 2)

end

end MockTheta.N75
