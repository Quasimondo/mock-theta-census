module

public import MockTheta.N54DJ
public import MockTheta.N54DL
public import MockTheta.N21ARes
public import MockTheta.LemmaP284
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# v48 Proposition K and v49 Proposition K′: `𝒪(∓q)` by two state integrals and dual series

Notation of v43, v48, v49: `Im x > 0`, `b = x^{1/2}`, `q = e^{πix}`, `p = e^{−πi/x}` (`n21_p x`),
`p^α = e^{−πiα/x}` (`n73b_pp x α`; these are the text's half powers, not principal powers),
`u_k = b/2 + k/(2b)`, `J_k = e^{πiu_k²/2}·I(u_k)/c` the state integral of Proposition J
(`n73b_J x δ k`, on the line `e^{−iδ}ℝ`), and `G(s; q) = Σ_m sᵐq^{m(m+1)/2}/(q²; q²)_m`
(`n20_hh q s`), so `𝒪(q) = G(1; q)` (`V215.oeF`).

* `n73b_Jc_eq`: the coefficients of Proposition J are those of `G(−i·p^{(1−k)/2}; p)`;
* `n73b_J_split`: `J_k = ½[G(a) + G(−a)]·G(z_k; p) + ½[G(a) − G(−a)]·G(−z_k; p)`, `a = iᵏ`,
  `z_k = −i·p^{(1−k)/2}`, `G = G(·; q)`;
* `n73b_propositionK`: Proposition K of v48 (with the Wronskian of `G(·; p)` at `z = i`, the
  analytic form of Theorem 31 (b) of v41, `N20.n20_hh_wronskian`);
* `n73b_propositionK2`: Proposition K′ of v49 (with the Wronskian at `z = i·p^{−1/2}`, the
  analytic form of Theorem 32 (c) of v42).
-/

@[expose] public section

open Complex QSeries.Modular
open scoped QTheory Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N21 MockTheta.N27 MockTheta.N54 MockTheta.V215
  MockTheta.V224 MockTheta.V189

variable {x : ℂ}

/-- `p^α = e^{−πiα/x}` (`p = e^{−πi/x}`). -/
def n73b_pp (x α : ℂ) : ℂ := qOf (α * (-1 / x) / 2)

/-- The state integral `J_k = e^{πiu_k²/2}·I(u_k)/c` of Proposition J (v43). -/
def n73b_J (x : ℂ) (δ : ℝ) (k : ℤ) : ℂ :=
  cexp (π * I * n54_d_uk x k ^ 2 / 2) * n21_I x δ (n54_d_uk x k) / n21_c x

lemma n73b_pp_one (x : ℂ) : n73b_pp x 1 = n21_p x := by
  rw [n73b_pp, n21_p]; congr 1; ring

lemma n73b_p_sq (x : ℂ) : n21_p x ^ 2 = qOf (-1 / x) := by
  rw [n21_p, qOf_half_sq]

lemma n73b_pp_add (x α β : ℂ) : n73b_pp x (α + β) = n73b_pp x α * n73b_pp x β := by
  rw [n73b_pp, n73b_pp, n73b_pp, ← qOf_add]; congr 1; ring

lemma n73b_pp_nat (x α : ℂ) (n : ℕ) : n73b_pp x α ^ n = n73b_pp x (n * α) := by
  rw [n73b_pp, n73b_pp, qOf_pow]; congr 1; ring

/-- The coefficient of Proposition J: `(−1)ⁿiⁿp^{n²/2+n−kn/2}/(p²; p²)_n =
(−i·p^{(1−k)/2})ⁿ·p^{n(n+1)/2}/(p²; p²)_n`. -/
lemma n73b_Jc_eq (x : ℂ) (k : ℤ) (n : ℕ) :
    n54_d_Jc x k n = (-I * n73b_pp x ((1 - k) / 2)) ^ n * n21_p x ^ (n + 1).choose 2 /
      qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n := by
  have e : ((n : ℂ) ^ 2 / 2 + n - k * n / 2) * (-1 / x) / 2 =
      n * ((1 - k) / 2 * (-1 / x) / 2) + (((n + 1).choose 2 : ℕ) : ℂ) * (-1 / x / 2) := by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [n54_d_Jc, e, qOf_add, ← qOf_pow, ← qOf_pow, n73b_p_sq, n73b_pp, n21_p, mul_pow,
    neg_pow I n]
  ring

/-- Splitting `Σ c_n·F((−1)ⁿa)` by the parity of `n`. -/
lemma n73b_split {c : ℕ → ℂ} {F : ℂ → ℂ} {a J C₁ C₂ : ℂ}
    (hJ : HasSum (fun n ↦ c n * F ((-1) ^ n * a)) J) (h₁ : HasSum c C₁)
    (h₂ : HasSum (fun n ↦ (-1) ^ n * c n) C₂) :
    J = (F a + F (-a)) / 2 * C₁ + (F a - F (-a)) / 2 * C₂ := by
  refine hJ.unique ?_
  convert (h₁.mul_left ((F a + F (-a)) / 2)).add (h₂.mul_left ((F a - F (-a)) / 2)) using 1
  funext n
  rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h]
  · rw [one_mul]; ring
  · rw [neg_one_mul]; ring

lemma n73b_hasSum_hh {p : ℂ} (hp : ‖p‖ < 1) (z : ℂ) :
    HasSum (fun m : ℕ ↦ z ^ m * p ^ (m + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) m)
      (n20_hh p z) :=
  (n20_summable_hh hp z).hasSum

/-- `J_k = ½[G(iᵏ) + G(−iᵏ)]·G(z_k; p) + ½[G(iᵏ) − G(−iᵏ)]·G(−z_k; p)`, `z_k = −i·p^{(1−k)/2}`,
`G = G(·; q)`: Proposition J split by the parity of `n`. -/
theorem n73b_J_split (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (k : ℤ) :
    n73b_J x δ k =
      (n20_hh (cexp (π * I * x)) (I ^ k) + n20_hh (cexp (π * I * x)) (-I ^ k)) / 2 *
          n20_hh (n21_p x) (-I * n73b_pp x ((1 - k) / 2)) +
        (n20_hh (cexp (π * I * x)) (I ^ k) - n20_hh (cexp (π * I * x)) (-I ^ k)) / 2 *
          n20_hh (n21_p x) (-(-I * n73b_pp x ((1 - k) / 2))) := by
  have hp := n21_a_norm_p_lt_one hx
  have hJ := n54_d_propJ hx hδ hδ' k
  simp only [n73b_Jc_eq] at hJ
  refine n73b_split hJ (n73b_hasSum_hh hp _) ?_
  convert n73b_hasSum_hh hp (-(-I * n73b_pp x ((1 - k) / 2))) using 1
  funext n
  rw [neg_pow (-I * _) n]
  ring

/-- `G(s; q)` of Lemma P284 is `n20_hh q s`. -/
lemma n73b_Gs_eq (s q : ℂ) : Gs s q = n20_hh q s := by
  rw [Gs, n20_hh]
  refine tsum_congr fun m ↦ ?_
  have hc : m * (m + 1) / 2 = (m + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have hp : pochQ (q ^ 2) m = qPochhammer (q ^ 2) (q ^ 2) m := by
    rw [pochQ, qPochhammer]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']
  rw [hc, hp, div_eq_mul_inv]

/-- `𝒪(−q) = B₁(q)` for `|q| < 1`. -/
lemma n73b_oeF_neg {q : ℂ} (hq : ‖q‖ < 1) : oeF (-q) = n20_B1 q := by
  rw [(lemmaP284_c hq).2, n73b_Gs_eq, n73b_Gs_eq, n27_d_B1 hq]
  ring

/-- `𝒪(q) = G(1; q)`. -/
lemma n73b_oeF_eq (q : ℂ) : oeF q = n20_hh q 1 := by
  rw [← Gs_one, n73b_Gs_eq]

lemma n73b_norm_q (hx : 0 < x.im) : ‖cexp (π * I * x)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (π * I * x).re = -(π * x.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- **Proposition K** (v48). For `Im x > 0`, `q = e^{πix}`, `p = e^{−πi/x}`:
`𝒪(−q) = ½(1 + i)·J₁·A₃(p) + ½(1 − i)·J₋₁·B₁(p)`, with
`A₃(p) = Σ ε_n p^{n(n+3)/2}/(p²; p²)_n`, `ε = (+, +, −, −)`, and
`B₁(p) = Σ ε′_n p^{n(n+1)/2}/(p²; p²)_n`, `ε′ = (+, −, −, +)`. Moreover `B₁(p) = 𝒪(−p)`.

Scope: `J_k` is `n73b_J x δ k` (the state integral of v12 over `e^{−iδ}ℝ`, any
`0 < δ < π/2 − arg b`, as in `N54.n54_d_propJ`); `𝒪` is `V215.oeF`; `A₃`, `B₁` are `n54_d_A3`,
`n20_B1`. The proof is the text's, from Proposition J (`n54_d_propJ`); the determinant
`e₁e₂ − o₁o₂ = 1` is the Wronskian `G(i)G(−ip) + G(−i)G(ip) = 2` over `ℂ`
(`n20_hh_wronskian`, the analytic form of Theorem 31 (b) of v41 used in the text). The remarks
after the proof (the factor at `q = −1`, `q = ±i`) are not included.
[formalises: v48 Proposition K] -/
theorem n73b_propositionK (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    oeF (-cexp (π * I * x)) = (1 + I) / 2 * n73b_J x δ 1 * n54_d_A3 (n21_p x) +
        (1 - I) / 2 * n73b_J x δ (-1) * n20_B1 (n21_p x) ∧
      n20_B1 (n21_p x) = oeF (-n21_p x) := by
  have hp := n21_a_norm_p_lt_one hx
  refine ⟨?_, (n73b_oeF_neg hp).symm⟩
  have h1 := n73b_J_split hx hδ hδ' 1
  have h2 := n73b_J_split hx hδ hδ' (-1)
  have e1 : n73b_pp x ((1 - ((1 : ℤ) : ℂ)) / 2) = 1 := by
    rw [n73b_pp]; norm_num [qOf]
  have e2 : n73b_pp x ((1 - ((-1 : ℤ) : ℂ)) / 2) = n21_p x := by
    rw [← n73b_pp_one]; congr 1; push_cast; ring
  have ei : I ^ (-1 : ℤ) = -I := by rw [zpow_neg_one, Complex.inv_I]
  rw [e1, zpow_one, mul_one, neg_neg] at h1
  rw [e2, ei, neg_neg] at h2
  rw [n73b_oeF_neg (n73b_norm_q hx), n27_d_B1 (n73b_norm_q hx), n54_d_A3_eq hp, n27_d_B1 hp,
    h1, h2]
  have hW := n20_hh_wronskian hp I
  simp only [neg_mul] at hW h2 ⊢
  set a := n20_hh (cexp (π * I * x)) I
  set b := n20_hh (cexp (π * I * x)) (-I)
  linear_combination (norm := skip) (-(a + b) / 4 - I * (a - b) / 4) * hW
  ring_nf
  simp only [I_sq]
  ring


/-! ### Proposition K′ -/

/-- `E₂ = Σ_{n even} iⁿp^{n²/2}/(p²; p²)_n` (v49 §3). -/
def n73b_E2 (x : ℂ) : ℂ := ∑' n : ℕ, if Even n then
  I ^ n * n73b_pp x ((n : ℂ) ^ 2 / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0

/-- `O₂ = Σ_{n odd} iⁿp^{n²/2}/(p²; p²)_n` (v49 §3). -/
def n73b_O2 (x : ℂ) : ℂ := ∑' n : ℕ, if Odd n then
  I ^ n * n73b_pp x ((n : ℂ) ^ 2 / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0

/-- `E₀ = Σ_{n even} iⁿp^{n(n+2)/2}/(p²; p²)_n` (v49 §3). -/
def n73b_E0 (x : ℂ) : ℂ := ∑' n : ℕ, if Even n then
  I ^ n * n73b_pp x (n * (n + 2) / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0

/-- `O₀ = Σ_{n odd} iⁿp^{n(n+2)/2}/(p²; p²)_n` (v49 §3). -/
def n73b_O0 (x : ℂ) : ℂ := ∑' n : ℕ, if Odd n then
  I ^ n * n73b_pp x (n * (n + 2) / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0

/-- The even and odd parts of `Σ f_n`, given `Σ f_n = A` and `Σ (−1)ⁿf_n = B`. -/
lemma n73b_parity {f : ℕ → ℂ} {A B : ℂ} (hA : HasSum f A)
    (hB : HasSum (fun n ↦ (-1) ^ n * f n) B) :
    HasSum (fun n ↦ if Even n then f n else 0) ((A + B) / 2) ∧
      HasSum (fun n ↦ if Odd n then f n else 0) ((A - B) / 2) := by
  constructor
  · convert (hA.add hB).div_const 2 using 1
    funext n
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring
  · convert (hA.sub hB).div_const 2 using 1
    funext n
    rcases Nat.even_or_odd n with h | h
    · rw [if_neg (Nat.not_odd_iff_even.2 h), h.neg_one_pow]; ring
    · rw [if_pos h, h.neg_one_pow]; ring

/-- `(i·p^β)ⁿ·p^{n(n+1)/2} = iⁿ·p^{n(n+1)/2 + βn}`. -/
lemma n73b_term (x β : ℂ) (n : ℕ) :
    (I * n73b_pp x β) ^ n * n21_p x ^ (n + 1).choose 2 =
      I ^ n * n73b_pp x ((n : ℂ) * (n + 1) / 2 + n * β) := by
  rw [mul_pow, ← n73b_pp_one, n73b_pp_nat, n73b_pp_nat, mul_assoc, ← n73b_pp_add,
    Nat.cast_choose_two]
  congr 2
  push_cast
  ring

/-- The even/odd sums as halves of `G(±i·p^β; p)`. -/
lemma n73b_parity_hh (hx : 0 < x.im) (β : ℂ) (e : ℕ → ℂ)
    (he : ∀ n : ℕ, e n = (n : ℂ) * (n + 1) / 2 + n * β) :
    HasSum (fun n : ℕ ↦ if Even n then
        I ^ n * n73b_pp x (e n) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x β) + n20_hh (n21_p x) (-(I * n73b_pp x β))) / 2) ∧
    HasSum (fun n : ℕ ↦ if Odd n then
        I ^ n * n73b_pp x (e n) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x β) - n20_hh (n21_p x) (-(I * n73b_pp x β))) / 2) := by
  have hp := n21_a_norm_p_lt_one hx
  have hB : HasSum (fun n : ℕ ↦ (-1) ^ n * ((I * n73b_pp x β) ^ n * n21_p x ^ (n + 1).choose 2 /
      qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n)) (n20_hh (n21_p x) (-(I * n73b_pp x β))) := by
    convert n73b_hasSum_hh hp (-(I * n73b_pp x β)) using 1
    funext n
    rw [neg_pow (I * _) n]
    ring
  obtain ⟨h1, h2⟩ := n73b_parity (n73b_hasSum_hh hp (I * n73b_pp x β)) hB
  constructor
  · convert h1 using 1
    funext n
    split_ifs
    · rw [he, ← n73b_term]
    · rfl
  · convert h2 using 1
    funext n
    split_ifs
    · rw [he, ← n73b_term]
    · rfl

lemma n73b_E2_hasSum (hx : 0 < x.im) :
    HasSum (fun n : ℕ ↦ if Even n then
        I ^ n * n73b_pp x ((n : ℂ) ^ 2 / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x (-1 / 2)) +
        n20_hh (n21_p x) (-(I * n73b_pp x (-1 / 2)))) / 2) :=
  (n73b_parity_hh hx (-1 / 2) _ fun n ↦ by ring).1

lemma n73b_O2_hasSum (hx : 0 < x.im) :
    HasSum (fun n : ℕ ↦ if Odd n then
        I ^ n * n73b_pp x ((n : ℂ) ^ 2 / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x (-1 / 2)) -
        n20_hh (n21_p x) (-(I * n73b_pp x (-1 / 2)))) / 2) :=
  (n73b_parity_hh hx (-1 / 2) _ fun n ↦ by ring).2

lemma n73b_E0_hasSum (hx : 0 < x.im) :
    HasSum (fun n : ℕ ↦ if Even n then
        I ^ n * n73b_pp x (n * (n + 2) / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x (1 / 2)) +
        n20_hh (n21_p x) (-(I * n73b_pp x (1 / 2)))) / 2) :=
  (n73b_parity_hh hx (1 / 2) _ fun n ↦ by ring).1

lemma n73b_O0_hasSum (hx : 0 < x.im) :
    HasSum (fun n : ℕ ↦ if Odd n then
        I ^ n * n73b_pp x (n * (n + 2) / 2) / qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) n else 0)
      ((n20_hh (n21_p x) (I * n73b_pp x (1 / 2)) -
        n20_hh (n21_p x) (-(I * n73b_pp x (1 / 2)))) / 2) :=
  (n73b_parity_hh hx (1 / 2) _ fun n ↦ by ring).2

lemma n73b_P_pow (x : ℂ) (m : ℕ) : (n21_p x ^ 2) ^ m = n73b_pp x (((2 * m : ℕ) : ℂ) * 1) := by
  rw [← pow_mul, ← n73b_pp_one, n73b_pp_nat]

/-- `E₂ = A(P) = Σ_k (−1)ᵏP^{k²}/(P; P)_{2k}`, `P = p²`. -/
lemma n73b_E2_P (hx : 0 < x.im) :
    n73b_E2 x = ∑' k : ℕ, (-1) ^ k * (n21_p x ^ 2) ^ (k ^ 2) /
      qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) (2 * k) := by
  have h := n73b_E2_hasSum hx
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff] at h
  · rw [n73b_E2, (n73b_E2_hasSum hx).tsum_eq, ← h.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Function.comp, even_two_mul, if_true]
    rw [pow_mul, I_sq, n73b_P_pow,
      show (((2 * k : ℕ) : ℂ)) ^ 2 / 2 = ((2 * k ^ 2 : ℕ) : ℂ) * 1 by push_cast; ring]
  · intro n hn
    have : ¬ Even n := fun he ↦ by
      obtain ⟨r, hr⟩ := he
      exact hn ⟨r, by simp only; omega⟩
    rw [if_neg this]

/-- `O₀ = i·P^{3/4}·B(P)`, `B(P) = Σ_k (−1)ᵏP^{k(k+2)}/(P; P)_{2k+1}`, `P = p²`,
`P^{3/4} = p^{3/2}`. -/
lemma n73b_O0_P (hx : 0 < x.im) :
    n73b_O0 x = I * n73b_pp x (3 / 2) * ∑' k : ℕ, (-1) ^ k * (n21_p x ^ 2) ^ (k * (k + 2)) /
      qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) (2 * k + 1) := by
  have h := n73b_O0_hasSum hx
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff] at h
  · rw [n73b_O0, (n73b_O0_hasSum hx).tsum_eq, ← h.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have ho : Odd (2 * k + 1) := odd_two_mul_add_one k
    simp only [Function.comp, ho, if_true]
    rw [pow_succ, pow_mul, I_sq, n73b_P_pow]
    have e : n73b_pp x (((2 * k + 1 : ℕ) : ℂ) * (((2 * k + 1 : ℕ) : ℂ) + 2) / 2) =
        n73b_pp x (3 / 2) * n73b_pp x (((2 * (k * (k + 2)) : ℕ) : ℂ) * 1) := by
      rw [← n73b_pp_add]; congr 1; push_cast; ring
    rw [e]
    ring
  · intro n hn
    have : ¬ Odd n := fun ho ↦ by
      obtain ⟨r, hr⟩ := ho
      exact hn ⟨r, by simp only; omega⟩
    rw [if_neg this]

/-- **Proposition K′** (v49). For `Im x > 0`, `q = e^{πix}`, `p = e^{−πi/x}`, with `E₂`, `O₂`,
`E₀`, `O₀` the even and odd parts of `Σ iⁿp^{n²/2}/(p²; p²)_n` and of
`Σ iⁿp^{n(n+2)/2}/(p²; p²)_n`: `𝒪(q) = E₂·J₀ + O₀·J₂` and
`Σ_m (−1)ᵐq^{m(m+1)/2}/(q²; q²)_m = O₂·J₀ + E₀·J₂`. In the variable `P = p²`:
`E₂ = A(P) = Σ_k (−1)ᵏP^{k²}/(P; P)_{2k}` and `O₀ = i·P^{3/4}·B(P)`,
`B(P) = Σ_k (−1)ᵏP^{k(k+2)}/(P; P)_{2k+1}`.

Scope: `J_k` is `n73b_J x δ k` (any `0 < δ < π/2 − arg b`, as in `N54.n54_d_propJ`); `𝒪` is
`V215.oeF`; the second left side is `G(−1; q)` (`n20_hh q (−1)`); the half powers are
`p^α = e^{−πiα/x}` (`n73b_pp`, so `P^{3/4} = p^{3/2}` as in the text). The proof is the
text's; `E₀E₂ − O₀O₂ = 1` is the Wronskian of `G(·; p)` at `z = i·p^{−1/2}`
(`n20_hh_wronskian`, the analytic form of Theorem 32 (c) of v42 used in the text).
[formalises: v49 Proposition K′] -/
theorem n73b_propositionK2 (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    oeF (cexp (π * I * x)) = n73b_E2 x * n73b_J x δ 0 + n73b_O0 x * n73b_J x δ 2 ∧
      n20_hh (cexp (π * I * x)) (-1) = n73b_O2 x * n73b_J x δ 0 + n73b_E0 x * n73b_J x δ 2 ∧
      n73b_E2 x = ∑' k : ℕ, (-1) ^ k * (n21_p x ^ 2) ^ (k ^ 2) /
        qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) (2 * k) ∧
      n73b_O0 x = I * n73b_pp x (3 / 2) * ∑' k : ℕ, (-1) ^ k * (n21_p x ^ 2) ^ (k * (k + 2)) /
        qPochhammer (n21_p x ^ 2) (n21_p x ^ 2) (2 * k + 1) := by
  have hp := n21_a_norm_p_lt_one hx
  refine ⟨?_, ?_, n73b_E2_P hx, n73b_O0_P hx⟩ <;>
  · have h0 := n73b_J_split hx hδ hδ' 0
    have h2 := n73b_J_split hx hδ hδ' 2
    have e0 : n73b_pp x ((1 - ((0 : ℤ) : ℂ)) / 2) = n73b_pp x (1 / 2) := by
      congr 1; push_cast; ring
    have e2 : n73b_pp x ((1 - ((2 : ℤ) : ℂ)) / 2) = n73b_pp x (-1 / 2) := by
      congr 1; push_cast; ring
    have ei : I ^ (2 : ℤ) = -1 := by rw [zpow_two, ← sq, I_sq]
    rw [e0, zpow_zero] at h0
    rw [e2, ei, neg_neg] at h2
    have hwp : n73b_pp x (-1 / 2) * n21_p x = n73b_pp x (1 / 2) := by
      rw [← n73b_pp_one, ← n73b_pp_add]; congr 1; ring
    have hW := n20_hh_wronskian hp (I * n73b_pp x (-1 / 2))
    rw [show -(I * n73b_pp x (-1 / 2)) * n21_p x = -(I * (n73b_pp x (-1 / 2) * n21_p x)) by
      ring, show I * n73b_pp x (-1 / 2) * n21_p x = I * (n73b_pp x (-1 / 2) * n21_p x) by ring,
      hwp] at hW
    have hE2 : n73b_E2 x = _ := (n73b_E2_hasSum hx).tsum_eq
    have hO2 : n73b_O2 x = _ := (n73b_O2_hasSum hx).tsum_eq
    have hE0 : n73b_E0 x = _ := (n73b_E0_hasSum hx).tsum_eq
    have hO0 : n73b_O0 x = _ := (n73b_O0_hasSum hx).tsum_eq
    simp only [hE2, hO2, hE0, hO0, h0, h2]
    try rw [n73b_oeF_eq]
    simp only [neg_mul, neg_neg] at hW ⊢
    first
    | linear_combination (-(n20_hh (cexp (π * I * x)) 1) / 2) * hW
    | linear_combination (-(n20_hh (cexp (π * I * x)) (-1)) / 2) * hW

end MockTheta.N73
