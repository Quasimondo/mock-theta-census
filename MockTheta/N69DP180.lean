module

public import MockTheta.N55CP180
import Mathlib.Tactic

/-!
# v185 Lemma P180, whole: the negative quadrant and the second line of Observation M63

`N_σ(q) = Σ_{t₁, t₂ ≤ −1} T_σ(t₁, t₂; q)` (indexed by `t_i = −1 − n_i`, `n_i ≥ 0`) and
`Ω♭_σ(q) = Σ_{n₁, n₂ ≥ 0}` (summand of the mirror saddle), both as `tsum` over `ℕ × ℕ`.
(a) `N_σ(q) = (−1)^{ρ₁+ρ₂}q^K·Ω♭_σ(q)` from the term-by-term identity `N55.n55c_lemmaP180a`;
at a root `η` of odd order `h` the factors `(η; η²)_k` vanish for `k > (h − 1)/2`, so both are
finite sums. (b) With Lemma P179 (c), (d) (`N55.n55c_lemmaP179`):
`4X·e^{λ♭X}·G♭·Ω♭_σ(η) = X·e^{λX}·G·N_σ(η)`, `η = e(X/2) = e^{πiX}`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.N55 MockTheta.V189 MockTheta.N49

/-- `N_σ(q) = Σ_{t₁,t₂ ≤ −1} T_σ(t₁, t₂; q)`, with `t_i = −1 − n_i`. -/
def n69_d_Nsig (q : ℂ) (a b c d e M N : ℤ) (ρ₁ ρ₂ : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, n55c_T q a b c d e M N ρ₁ ρ₂ (-1 - (p.1 : ℤ)) (-1 - (p.2 : ℤ))

/-- `Ω♭_σ(q) = Σ_{n₁,n₂ ≥ 0}` of the summand `n55c_Tb` (with `M′ = 2m′`, `N′ = 2n′`, `ρ′`). -/
def n69_d_Omb (q : ℂ) (a b c M N : ℤ) (ρ₁ ρ₂ : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, n55c_Tb q a b c M N ρ₁ ρ₂ p.1 p.2

/-- The integer `K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂` (with `M = 2m`, `N = 2n`). -/
def n69_d_K (a b c M N : ℤ) (ρ₁ ρ₂ : ℕ) : ℤ :=
  a + 2 * b + c + M + N - (1 - (ρ₁ : ℤ)) - (1 - (ρ₂ : ℤ))

/-- (a) for the sums: `N_σ(q) = (−1)^{ρ₁+ρ₂}q^K·Ω♭_σ(q)` (any `q ≠ 0`, as `tsum`s). -/
theorem n69_d_P180a_sum {q : ℂ} (hq : q ≠ 0) (a b c d e M N : ℤ) (hd : Odd d) (he : Odd e)
    {ρ₁ ρ₂ : ℕ} (hρ₁ : ρ₁ ≤ 1) (hρ₂ : ρ₂ ≤ 1) :
    n69_d_Nsig q a b c d e M N ρ₁ ρ₂ = (-1) ^ (ρ₁ + ρ₂) * q ^ n69_d_K a b c M N ρ₁ ρ₂ *
      n69_d_Omb q a b c (n55c_Mp a b M ρ₁ ρ₂) (n55c_Mp c b N ρ₂ ρ₁) (1 - ρ₁) (1 - ρ₂) := by
  rw [n69_d_Nsig, n69_d_Omb, ← tsum_mul_left]
  exact tsum_congr fun p ↦ n55c_lemmaP180a hq a b c d e M N hd he hρ₁ hρ₂ p.1 p.2

/-- At a root of odd order `2k + 1`: `(η; η²)_j = 0` for `j > k`. -/
lemma n69_d_P_zero {η : ℂ} {k : ℕ} (hη : η ^ (2 * k + 1) = 1) {j : ℕ} (hj : k < j) :
    n55c_P η j = 0 :=
  prod_eq_zero (mem_range.2 hj) (by rw [hη, sub_self])

/-- At a root of odd order `2k + 1` the summand of `Ω♭_σ` vanishes outside `[0, k]²`. -/
lemma n69_d_Tb_zero {η : ℂ} {k : ℕ} (hη : η ^ (2 * k + 1) = 1) (a b c M N : ℤ) (ρ₁ ρ₂ : ℕ)
    (p : ℕ × ℕ) (hp : p ∉ range (k + 1) ×ˢ range (k + 1)) :
    n55c_Tb η a b c M N ρ₁ ρ₂ p.1 p.2 = 0 := by
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
  rcases hp with h | h
  · simp [n55c_Tb, n69_d_P_zero hη (show k < p.1 + ρ₁ by omega)]
  · simp [n55c_Tb, n69_d_P_zero hη (show k < p.2 + ρ₂ by omega)]

/-- At a root of odd order both sums are finite sums over `n₁, n₂ ≤ (h − 1)/2`. -/
theorem n69_d_P180_finite {η : ℂ} {k : ℕ} (hη : η ^ (2 * k + 1) = 1) (a b c d e M N : ℤ)
    (hd : Odd d) (he : Odd e) {ρ₁ ρ₂ : ℕ} (hρ₁ : ρ₁ ≤ 1) (hρ₂ : ρ₂ ≤ 1) (a' b' c' M' N' : ℤ)
    (r₁ r₂ : ℕ) :
    n69_d_Omb η a' b' c' M' N' r₁ r₂ =
      ∑ p ∈ range (k + 1) ×ˢ range (k + 1), n55c_Tb η a' b' c' M' N' r₁ r₂ p.1 p.2 ∧
    n69_d_Nsig η a b c d e M N ρ₁ ρ₂ = ∑ p ∈ range (k + 1) ×ˢ range (k + 1),
      n55c_T η a b c d e M N ρ₁ ρ₂ (-1 - (p.1 : ℤ)) (-1 - (p.2 : ℤ)) := by
  have hq : η ≠ 0 := by rintro rfl; simp at hη
  refine ⟨tsum_eq_sum fun p hp ↦ n69_d_Tb_zero hη _ _ _ _ _ _ _ p hp,
    tsum_eq_sum fun p hp ↦ ?_⟩
  rw [n55c_lemmaP180a hq a b c d e M N hd he hρ₁ hρ₂ p.1 p.2,
    n69_d_Tb_zero hη _ _ _ _ _ _ _ p hp, mul_zero]

/-- (b): for a saddle `σ` of the odd form, `η = e^{πiX}`, odd `d`, `e`:
`4X·e^{λ♭X}·G♭·Ω♭_σ(η) = X·e^{λX}·G·N_σ(η)`. -/
theorem n69_d_P180b {a b c s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {ℓ₁ ℓ₂ m n : ℂ} (hσ : n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n) {M N : ℤ} (hM : (M : ℂ) = 2 * m)
    (hN : (N : ℂ) = 2 * n) {d e : ℤ} (hd : Odd d) (he : Odd e) (S X : ℂ) :
    4 * X * cexp (n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂)
          (n55c_mp a b m (n55c_rho ℓ₁) (n55c_rho ℓ₂)) (n55c_mp c b n (n55c_rho ℓ₂) (n55c_rho ℓ₁))
          * X) * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂) *
        n69_d_Omb (cexp (π * I * X)) a b c (n55c_Mp a b M (n55c_rho ℓ₁) (n55c_rho ℓ₂))
          (n55c_Mp c b N (n55c_rho ℓ₂) (n55c_rho ℓ₁)) (1 - n55c_rho ℓ₁) (1 - n55c_rho ℓ₂) =
      X * cexp (n55c_lam a b c ℓ₁ ℓ₂ m n * X) * n55c_Gs d e S ℓ₁ ℓ₂ *
        n69_d_Nsig (cexp (π * I * X)) a b c d e M N (n55c_rho ℓ₁) (n55c_rho ℓ₂) := by
  obtain ⟨-, -, hc, hG, -⟩ := n55c_lemmaP179 hs₁ hs₂ hσ
  rw [n69_d_P180a_sum (Complex.exp_ne_zero _) a b c d e M N hd he (n55c_rho_le ℓ₁)
    (n55c_rho_le ℓ₂), hG d e hd he S]
  set ρ₁ := n55c_rho ℓ₁
  set ρ₂ := n55c_rho ℓ₂
  set lb := n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂) (n55c_mp a b m ρ₁ ρ₂)
    (n55c_mp c b n ρ₂ ρ₁)
  have hK : ((n69_d_K a b c M N ρ₁ ρ₂ : ℤ) : ℂ) =
      a + 2 * b + c + 2 * m + 2 * n - (1 - (ρ₁ : ℂ)) - (1 - (ρ₂ : ℂ)) := by
    simp only [n69_d_K]; push_cast [hM, hN]; ring
  have hl : n55c_lam a b c ℓ₁ ℓ₂ m n = lb - π * I * (n69_d_K a b c M N ρ₁ ρ₂ : ℂ) := by
    rw [hK]; linear_combination hc
  have he1 : cexp (n55c_lam a b c ℓ₁ ℓ₂ m n * X) * cexp (π * I * X) ^ n69_d_K a b c M N ρ₁ ρ₂ =
      cexp (lb * X) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, hl]; congr 1; ring
  have hs : ((-1 : ℂ) ^ (ρ₁ + ρ₂)) * (-1) ^ (ρ₁ + ρ₂) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨ρ₁ + ρ₂, rfl⟩]
  linear_combination (-(4 : ℂ) * X * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂) *
    n69_d_Omb (cexp (π * I * X)) a b c (n55c_Mp a b M ρ₁ ρ₂) (n55c_Mp c b N ρ₂ ρ₁) (1 - ρ₁)
      (1 - ρ₂)) * (cexp (lb * X) * hs + (-1) ^ (ρ₁ + ρ₂) * (-1) ^ (ρ₁ + ρ₂) * he1)

/-- **v185 Lemma P180 (the negative quadrant).** Let `σ = (ℓ₁, ℓ₂; m, n)` be a saddle of the odd
form, `ρ_i = n55c_rho ℓ_i`, `ρ̄ = 1 − ρ`, `M = 2m`, `N = 2n`, `d`, `e` odd,
`K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂`. (a) Term by term
`T_σ(−1 − n₁, −1 − n₂) = (−1)^{ρ₁+ρ₂}q^K·(summand of Ω♭_σ at (n₁, n₂))`, hence
`N_σ(q) = (−1)^{ρ₁+ρ₂}q^K·Ω♭_σ(q)`; the summand is that of the mirror saddle (`ρ′ = ρ̄`,
`2m′`, `2n′` of Lemma P179 (b)); at a root `η` of odd order `2k + 1` both are finite sums over
`n₁, n₂ ≤ k`. (b) `4X·e^{λ♭X}·G♭·Ω♭_σ(η) = X·e^{λX}·G·N_σ(η)` for `η = e(X/2) = e^{πiX}`.

Scope: `N_σ`, `Ω♭_σ` are `tsum`s over `ℕ × ℕ` (`n69_d_Nsig`, `n69_d_Omb`; (a) holds as an
identity of `tsum`s for every `q ≠ 0`, convergent or not); `X` is any complex number; `λ`, `λ♭`,
`G`, `G♭` as in `N55.n55c_lemmaP179` (principal branches, the common factor `√μ₁√μ₂` an
arbitrary `S`). Not formalised: the asymptotic expansion of Observation M63 of v184 itself, of
which (b) identifies the leading coefficients (the text's "term of the saddle in φ(−h/p)").
[formalises: v185 Lemma P180] -/
theorem n69_d_lemmaP180 {a b c s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {ℓ₁ ℓ₂ m n : ℂ} (hσ : n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n) {M N : ℤ} (hM : (M : ℂ) = 2 * m)
    (hN : (N : ℂ) = 2 * n) {d e : ℤ} (hd : Odd d) (he : Odd e) :
    let ρ₁ := n55c_rho ℓ₁
    let ρ₂ := n55c_rho ℓ₂
    let M' := n55c_Mp a b M ρ₁ ρ₂
    let N' := n55c_Mp c b N ρ₂ ρ₁
    -- the parameters of `Ω♭_σ` are those of the mirror saddle
    (n55c_rho (n55c_mir ℓ₁) = 1 - ρ₁ ∧ n55c_rho (n55c_mir ℓ₂) = 1 - ρ₂ ∧
      (M' : ℂ) = 2 * n55c_mp a b m ρ₁ ρ₂ ∧ (N' : ℂ) = 2 * n55c_mp c b n ρ₂ ρ₁) ∧
    -- (a), term by term and for the sums
    (∀ q : ℂ, q ≠ 0 → (∀ n₁ n₂ : ℕ, n55c_T q a b c d e M N ρ₁ ρ₂ (-1 - n₁) (-1 - n₂) =
        (-1) ^ (ρ₁ + ρ₂) * q ^ n69_d_K a b c M N ρ₁ ρ₂ *
          n55c_Tb q a b c M' N' (1 - ρ₁) (1 - ρ₂) n₁ n₂) ∧
      n69_d_Nsig q a b c d e M N ρ₁ ρ₂ =
        (-1) ^ (ρ₁ + ρ₂) * q ^ n69_d_K a b c M N ρ₁ ρ₂ *
          n69_d_Omb q a b c M' N' (1 - ρ₁) (1 - ρ₂)) ∧
    -- (a), finite sums at the roots of odd order
    (∀ (η : ℂ) (k : ℕ), η ^ (2 * k + 1) = 1 →
      n69_d_Omb η a b c M' N' (1 - ρ₁) (1 - ρ₂) =
        ∑ p ∈ range (k + 1) ×ˢ range (k + 1), n55c_Tb η a b c M' N' (1 - ρ₁) (1 - ρ₂) p.1 p.2 ∧
      n69_d_Nsig η a b c d e M N ρ₁ ρ₂ = ∑ p ∈ range (k + 1) ×ˢ range (k + 1),
        n55c_T η a b c d e M N ρ₁ ρ₂ (-1 - (p.1 : ℤ)) (-1 - (p.2 : ℤ))) ∧
    -- (b)
    ∀ S X : ℂ,
      4 * X * cexp (n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂) (n55c_mp a b m ρ₁ ρ₂)
          (n55c_mp c b n ρ₂ ρ₁) * X) * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂) *
        n69_d_Omb (cexp (π * I * X)) a b c M' N' (1 - ρ₁) (1 - ρ₂) =
      X * cexp (n55c_lam a b c ℓ₁ ℓ₂ m n * X) * n55c_Gs d e S ℓ₁ ℓ₂ *
        n69_d_Nsig (cexp (π * I * X)) a b c d e M N ρ₁ ρ₂ := by
  intro ρ₁ ρ₂ M' N'
  obtain ⟨⟨r1, r2⟩, -⟩ := n55c_lemmaP179 hs₁ hs₂ hσ
  refine ⟨⟨r1, r2, n55c_Mp_eq a b M m hM ρ₁ ρ₂, n55c_Mp_eq c b N n hN ρ₂ ρ₁⟩,
    fun q hq ↦ ⟨fun n₁ n₂ ↦ n55c_lemmaP180a hq a b c d e M N hd he (n55c_rho_le ℓ₁)
      (n55c_rho_le ℓ₂) n₁ n₂, n69_d_P180a_sum hq a b c d e M N hd he (n55c_rho_le ℓ₁)
      (n55c_rho_le ℓ₂)⟩,
    fun η k hη ↦ n69_d_P180_finite hη a b c d e M N hd he (n55c_rho_le ℓ₁) (n55c_rho_le ℓ₂)
      a b c M' N' (1 - ρ₁) (1 - ρ₂),
    fun S X ↦ n69_d_P180b hs₁ hs₂ hσ hM hN hd he S X⟩

end MockTheta.N69
