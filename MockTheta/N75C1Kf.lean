module

public import MockTheta.N75C1Rec
import Mathlib.Tactic

/-!
# An exact model of `ℚ(φ^{1/3}, ω)` for the recipe at the order 3

`n75_c1_QA` is `ℚ[a]/(a⁶ − a³ − 1)` (`a = φ^{1/3}`, `a³ = φ`, `φ² = φ + 1`), with elements
`c₀ + c₁a + ⋯ + c₅a⁵`, and `n75_c1_KE` is `QA[ω]/(ω² + ω + 1)`, elements `u + vω`. Both are
plain data with computable operations, so identities between explicit elements are decided in
the kernel (`decide +kernel`). `n75_c1_evK A W` evaluates at `a = A`, `ω = W`; it preserves the
operations when `A⁶ = A³ + 1` and `W² + W + 1 = 0` (`n75_c1_isHom_evK`).

The elements: `y_j = ω^j a³(a² + aω^j + ω^{2j}) = x/(1 − x)` for `x = ω^j/a`; `t_k` (the three
terms of `d₀` up to a common factor, see `N75C1Cor78`); `γ`, a cube root of `y₁/y₂` (`y_j` here
`1 − ω^j/a`); the recipe `(R₃)` at `ξ = ω²`, `w₀ = ω^k/a` (`n75_c1_recK`). The identities
`n75_c1_K3`, `n75_c1_K4` (`γ`) and `N75C1Kr.n75_c1_K1`, `n75_c1_K2`
(`Σ_k t_k c_j(k) = (closed form)·Σ_k t_k` for `j = 1, 2`) are the exact computations behind
Corollary 78 of v216.
-/

@[expose] public section

namespace MockTheta.N75

/-- `c₀ + c₁a + ⋯ + c₅a⁵` in `ℚ[a]/(a⁶ − a³ − 1)`. -/
structure n75_c1_QA where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ

instance n75_c1_decQA : DecidableEq n75_c1_QA := fun x y ↦
  decidable_of_iff (x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 ∧ x.c3 = y.c3 ∧ x.c4 = y.c4 ∧
    x.c5 = y.c5) (by cases x; cases y; simp)

instance n75_c1_addQA : Add n75_c1_QA :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩

instance n75_c1_negQA : Neg n75_c1_QA :=
  ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩⟩

/-- The product, reduced by `a⁶ = a³ + 1`. -/
def n75_c1_QA.mul (x y : n75_c1_QA) : n75_c1_QA :=
  let e0 := x.c0 * y.c0
  let e1 := x.c0 * y.c1 + x.c1 * y.c0
  let e2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let e3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let e4 := x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0
  let e5 := x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0
  let e6 := x.c1 * y.c5 + x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2 + x.c5 * y.c1
  let e7 := x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2
  let e8 := x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  let e9 := x.c4 * y.c5 + x.c5 * y.c4
  let e10 := x.c5 * y.c5
  ⟨e0 + e6 + e9, e1 + e7 + e10, e2 + e8, e3 + e6 + 2 * e9, e4 + e7 + 2 * e10, e5 + e8⟩

instance n75_c1_mulQA : Mul n75_c1_QA := ⟨n75_c1_QA.mul⟩

instance n75_c1_ratQA : RatCast n75_c1_QA := ⟨fun q ↦ ⟨q, 0, 0, 0, 0, 0⟩⟩

instance n75_c1_zeroQA : Zero n75_c1_QA := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance n75_c1_oneQA : One n75_c1_QA := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩

/-- `u + vω` in `QA[ω]/(ω² + ω + 1)`. -/
structure n75_c1_KE where
  u : n75_c1_QA
  v : n75_c1_QA

instance n75_c1_decKE : DecidableEq n75_c1_KE := fun x y ↦
  decidable_of_iff (x.u = y.u ∧ x.v = y.v) (by cases x; cases y; simp)

instance n75_c1_addKE : Add n75_c1_KE := ⟨fun x y ↦ ⟨x.u + y.u, x.v + y.v⟩⟩

/-- `(u + vω)(u′ + v′ω) = (uu′ − vv′) + (uv′ + vu′ − vv′)ω`. -/
instance n75_c1_mulKE : Mul n75_c1_KE :=
  ⟨fun x y ↦ ⟨x.u * y.u + -(x.v * y.v), x.u * y.v + x.v * y.u + -(x.v * y.v)⟩⟩

instance n75_c1_ratKE : RatCast n75_c1_KE := ⟨fun q ↦ ⟨(q : n75_c1_QA), 0⟩⟩

instance n75_c1_zeroKE : Zero n75_c1_KE := ⟨⟨0, 0⟩⟩

instance n75_c1_oneKE : One n75_c1_KE := ⟨⟨1, 0⟩⟩

/-! ### Evaluation -/

/-- `c₀ + c₁A + ⋯ + c₅A⁵`. -/
noncomputable def n75_c1_evQA (A : ℂ) (x : n75_c1_QA) : ℂ :=
  x.c0 + x.c1 * A + x.c2 * A ^ 2 + x.c3 * A ^ 3 + x.c4 * A ^ 4 + x.c5 * A ^ 5

/-- `u(A) + v(A)·W`. -/
noncomputable def n75_c1_evK (A W : ℂ) (x : n75_c1_KE) : ℂ :=
  n75_c1_evQA A x.u + n75_c1_evQA A x.v * W

lemma n75_c1_polymul {A : ℂ} (hA : A ^ 6 = A ^ 3 + 1) (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℂ) :
    (x0 + x1 * A + x2 * A ^ 2 + x3 * A ^ 3 + x4 * A ^ 4 + x5 * A ^ 5) *
      (y0 + y1 * A + y2 * A ^ 2 + y3 * A ^ 3 + y4 * A ^ 4 + y5 * A ^ 5) =
    ((x0 * y0) + (x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1) + (x4 * y5 + x5 * y4)) +
    ((x0 * y1 + x1 * y0) + (x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2) + (x5 * y5)) * A +
    ((x0 * y2 + x1 * y1 + x2 * y0) + (x3 * y5 + x4 * y4 + x5 * y3)) * A ^ 2 +
    ((x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) + (x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1) +
      2 * (x4 * y5 + x5 * y4)) * A ^ 3 +
    ((x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) + (x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2) +
      2 * (x5 * y5)) * A ^ 4 +
    ((x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) +
      (x3 * y5 + x4 * y4 + x5 * y3)) * A ^ 5 := by
  linear_combination ((x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1) +
    (x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2) * A + (x3 * y5 + x4 * y4 + x5 * y3) * A ^ 2 +
    (x4 * y5 + x5 * y4) * (A ^ 3 + 1) + (x5 * y5) * A * (A ^ 3 + 1)) * hA

lemma n75_c1_evQA_mul {A : ℂ} (hA : A ^ 6 = A ^ 3 + 1) (x y : n75_c1_QA) :
    n75_c1_evQA A (x * y) = n75_c1_evQA A x * n75_c1_evQA A y := by
  rw [n75_c1_evQA, n75_c1_evQA, n75_c1_evQA, n75_c1_polymul hA,
    show x * y = n75_c1_QA.mul x y from rfl]
  dsimp only [n75_c1_QA.mul]
  push_cast
  ring

lemma n75_c1_evQA_add (A : ℂ) (x y : n75_c1_QA) :
    n75_c1_evQA A (x + y) = n75_c1_evQA A x + n75_c1_evQA A y := by
  rw [show x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4,
    x.c5 + y.c5⟩ from rfl]
  simp only [n75_c1_evQA]
  push_cast; ring

lemma n75_c1_evQA_neg (A : ℂ) (x : n75_c1_QA) : n75_c1_evQA A (-x) = -n75_c1_evQA A x := by
  rw [show -x = ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩ from rfl]
  simp only [n75_c1_evQA]
  push_cast; ring

lemma n75_c1_evQA_rat (A : ℂ) (q : ℚ) : n75_c1_evQA A (q : n75_c1_QA) = q := by
  rw [show (q : n75_c1_QA) = ⟨q, 0, 0, 0, 0, 0⟩ from rfl]
  simp only [n75_c1_evQA]
  push_cast; ring

lemma n75_c1_isHom_evK {A W : ℂ} (hA : A ^ 6 = A ^ 3 + 1) (hW : W ^ 2 + W + 1 = 0) :
    n75_c1_IsHom (n75_c1_evK A W) where
  add x y := by
    rw [show x + y = ⟨x.u + y.u, x.v + y.v⟩ from rfl]
    simp only [n75_c1_evK, n75_c1_evQA_add]; ring
  mul x y := by
    simp only [n75_c1_evK]
    change n75_c1_evQA A (x.u * y.u + -(x.v * y.v)) +
      n75_c1_evQA A (x.u * y.v + x.v * y.u + -(x.v * y.v)) * W = _
    simp only [n75_c1_evQA_add, n75_c1_evQA_neg, n75_c1_evQA_mul hA]
    linear_combination (-(n75_c1_evQA A x.v * n75_c1_evQA A y.v)) * hW
  zero := by
    change n75_c1_evQA A (0 : ℚ) + n75_c1_evQA A (0 : ℚ) * W = 0
    rw [n75_c1_evQA_rat]; simp
  one := by
    change n75_c1_evQA A (1 : ℚ) + n75_c1_evQA A (0 : ℚ) * W = 1
    rw [n75_c1_evQA_rat, n75_c1_evQA_rat]; simp
  rat q := by
    change n75_c1_evQA A (q : ℚ) + n75_c1_evQA A (0 : ℚ) * W = q
    rw [n75_c1_evQA_rat, n75_c1_evQA_rat]; simp

/-! ### The elements -/

/-- `a = φ^{1/3}`. -/
def n75_c1_aK : n75_c1_KE := ⟨⟨0, 1, 0, 0, 0, 0⟩, 0⟩

/-- `ω`. -/
def n75_c1_wK : n75_c1_KE := ⟨0, 1⟩

/-- `1/a = a⁵ − a²`. -/
def n75_c1_ainvK : n75_c1_KE :=
  n75_c1_gpow n75_c1_aK 5 + ((-1 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_aK 2

/-- `y_j = ω^j a³(a² + aω^j + ω^{2j})`, which is `x/(1 − x)` for `x = ω^j/a`. -/
def n75_c1_yK (j : ℕ) : n75_c1_KE :=
  n75_c1_gpow n75_c1_wK j * n75_c1_gpow n75_c1_aK 3 *
    (n75_c1_gpow n75_c1_aK 2 + n75_c1_aK * n75_c1_gpow n75_c1_wK j + n75_c1_gpow n75_c1_wK (2 * j))

/-- `1 − ω^j/a`. -/
def n75_c1_YK (j : ℕ) : n75_c1_KE :=
  1 + ((-1 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_wK j * n75_c1_ainvK

/-- The coefficients `a₀ = a₁ = (2 + ω)/3`, `a₂ = (1 + 2ω²)/3` of Lemma P261 (a). -/
def n75_c1_AcK (k : ℕ) : n75_c1_KE :=
  if k = 2 then ((1 / 3 : ℚ) : n75_c1_KE) * (1 + ((2 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_wK 2)
  else ((1 / 3 : ℚ) : n75_c1_KE) * (((2 : ℚ) : n75_c1_KE) + n75_c1_wK)

/-- `t₀ = a₀`, `t₁ = a₁a⁴(1 − 1/a)(1 − ω²/a)`, `t₂ = a₂a²(1 − 1/a)`. -/
def n75_c1_tK (k : ℕ) : n75_c1_KE :=
  if k = 0 then n75_c1_AcK 0
  else if k = 1 then n75_c1_AcK 1 * n75_c1_gpow n75_c1_aK 4 * n75_c1_YK 0 * n75_c1_YK 2
  else n75_c1_AcK 2 * n75_c1_gpow n75_c1_aK 2 * n75_c1_YK 0

/-- `t₀ + t₁ + t₂`. -/
def n75_c1_StK : n75_c1_KE := n75_c1_tK 0 + n75_c1_tK 1 + n75_c1_tK 2

/-- `1/Φ″ = −2(3 − φ)/5`. -/
def n75_c1_ipK : n75_c1_KE :=
  ((-6 / 5 : ℚ) : n75_c1_KE) + ((2 / 5 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_aK 3

/-- `−Φ″ = 1 + φ/2`. -/
def n75_c1_mPhiK : n75_c1_KE := 1 + ((1 / 2 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_aK 3

/-- `√5 = 2φ − 1`. -/
def n75_c1_s5K : n75_c1_KE :=
  ((2 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_aK 3 + ((-1 : ℚ) : n75_c1_KE)

/-- `i√3 = 2ω + 1`. -/
def n75_c1_is3K : n75_c1_KE := ((2 : ℚ) : n75_c1_KE) * n75_c1_wK + 1

/-- `3/2 − √5/10 + i(√3/2 + √15/10)`. -/
def n75_c1_cl0K : n75_c1_KE :=
  ((3 / 2 : ℚ) : n75_c1_KE) + ((-1 / 10 : ℚ) : n75_c1_KE) * n75_c1_s5K +
    ((1 / 2 : ℚ) : n75_c1_KE) * n75_c1_is3K + ((1 / 10 : ℚ) : n75_c1_KE) * n75_c1_is3K * n75_c1_s5K

/-- `−11√5/40 − i√3/20`. -/
def n75_c1_cl1K : n75_c1_KE :=
  ((-11 / 40 : ℚ) : n75_c1_KE) * n75_c1_s5K + ((-1 / 20 : ℚ) : n75_c1_KE) * n75_c1_is3K

/-- `4089/3200 + 17i√15/160`. -/
def n75_c1_cl2K : n75_c1_KE :=
  ((4089 / 3200 : ℚ) : n75_c1_KE) + ((17 / 160 : ℚ) : n75_c1_KE) * n75_c1_is3K * n75_c1_s5K

/-- `γ`, the cube root of `(1 − ω/a)/(1 − ω²/a)` near `e^{−0.318i}`. -/
def n75_c1_gK : n75_c1_KE :=
  ⟨⟨0, 1 / 3, -1 / 3, -1 / 3, 1 / 3, 1 / 3⟩, ⟨0, 2 / 3, -2 / 3, -2 / 3, -1 / 3, 2 / 3⟩⟩

/-- `Li_{−i}(w₀ξ^r)` for `ξ = ω²`, `w₀ = ω^k/a`: `p_i(y_{(k+2r) mod 3})`. -/
def n75_c1_liK (k r i : ℕ) : n75_c1_KE := n75_c1_pN i (n75_c1_yK ((k + 2 * r) % 3))

/-- The values `p_i(y_j)`, `j < 3`, `i ≤ 4` (checked in `n75_c1_liT_eq`). -/
def n75_c1_liT : ℕ → ℕ → n75_c1_KE
  | 0, 0 => ⟨⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | 0, 1 => ⟨⟨3, 3, 3, 6, 5, 4⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | 0, 2 => ⟨⟨45, 39, 33, 72, 61, 52⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | 0, 3 => ⟨⟨837, 711, 603, 1350, 1151, 982⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | 0, 4 => ⟨⟨20817, 17727, 15105, 33696, 28705, 24448⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | 1, 0 => ⟨⟨0, 0, 0, 1, (-1), 0⟩, ⟨0, 0, 0, 0, (-1), 1⟩⟩
  | 1, 1 => ⟨⟨3, (-3), 0, 6, (-5), 0⟩, ⟨0, (-3), 3, 0, (-5), 4⟩⟩
  | 1, 2 => ⟨⟨45, (-39), 0, 72, (-61), 0⟩, ⟨0, (-39), 33, 0, (-61), 52⟩⟩
  | 1, 3 => ⟨⟨837, (-711), 0, 1350, (-1151), 0⟩, ⟨0, (-711), 603, 0, (-1151), 982⟩⟩
  | 1, 4 => ⟨⟨20817, (-17727), 0, 33696, (-28705), 0⟩, ⟨0, (-17727), 15105, 0, (-28705), 24448⟩⟩
  | 2, 0 => ⟨⟨0, 0, 0, 1, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, (-1)⟩⟩
  | 2, 1 => ⟨⟨3, 0, (-3), 6, 0, (-4)⟩, ⟨0, 3, (-3), 0, 5, (-4)⟩⟩
  | 2, 2 => ⟨⟨45, 0, (-33), 72, 0, (-52)⟩, ⟨0, 39, (-33), 0, 61, (-52)⟩⟩
  | 2, 3 => ⟨⟨837, 0, (-603), 1350, 0, (-982)⟩, ⟨0, 711, (-603), 0, 1151, (-982)⟩⟩
  | 2, 4 => ⟨⟨20817, 0, (-15105), 33696, 0, (-24448)⟩, ⟨0, 17727, (-15105), 0, 28705, (-24448)⟩⟩
  | _, _ => 0

lemma n75_c1_liT_eq : ∀ j, j < 3 → ∀ i, i ≤ 4 → n75_c1_liT j i = n75_c1_pN i (n75_c1_yK j) := by
  decide +kernel

/-- The recipe `(R₃)` at `ξ = ω²`, `w₀ = ω^k/a`, with the table `n75_c1_liT` for `Li_{−i}` and
`B₂ = 1/6` in place of all Bernoulli numbers (only `i ≤ 4` and `B₂` enter `c₀, c₁, c₂`). -/
def n75_c1_recK (k j : ℕ) : n75_c1_KE :=
  n75_c1_recG 3 (fun r i ↦ n75_c1_liT ((k + 2 * r) % 3) i) (fun _ ↦ 1 / 6) n75_c1_ipK j

/-! ### The exact identities -/

lemma n75_c1_K0 : n75_c1_ainvK * n75_c1_aK = 1 := by decide +kernel

lemma n75_c1_K5 : n75_c1_yK 0 + n75_c1_yK 1 + n75_c1_yK 2 =
    ((3 : ℚ) : n75_c1_KE) * n75_c1_gpow n75_c1_aK 3 := by decide +kernel

lemma n75_c1_K3 : n75_c1_gK * n75_c1_StK * n75_c1_StK =
    n75_c1_cl0K * n75_c1_mPhiK * n75_c1_aK * n75_c1_YK 0 := by decide +kernel

lemma n75_c1_K4 : n75_c1_gK * n75_c1_gK * n75_c1_gK * n75_c1_YK 2 = n75_c1_YK 1 := by
  decide +kernel

end MockTheta.N75
