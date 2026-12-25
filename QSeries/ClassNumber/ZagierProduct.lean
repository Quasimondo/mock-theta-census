module

public import QSeries.ClassNumber.ZagierLevel4
public import QSeries.ClassNumber.ZagierHat
public import QSeries.ClassNumber.KroneckerHurwitz
public import QSeries.Indefinite.ThetaLaws
import Mathlib.Tactic

/-!
# The identity `θ·Ĥ = Ê − Λ̂` (Zagier's `Ĥ` from the Kronecker–Hurwitz relations)

With `θ(τ) = Σ_n q^{n²}` (`th3`), Zagier's completed class number series `Ĥ` (`zagierHat`) and the
completed weight-2 series `Ê`, `Λ̂` of `QSeries.ClassNumber.ZagierLevel4`:

* `zagierHat_mul_th3`: **`Ĥ(τ)θ(τ) = Ê(τ) − Λ̂(τ)`** on `ℍ`, assuming the odd Kronecker–Hurwitz
  relation `KHOdd` (`Σ_s H(M − s²) = σ(M)/3 − λ(M)/2` for odd `M`); the relation for `4 ∣ M`
  is `classSum_four_mul`, and for `M ≡ 2 (4)` it is `classSum_eq_zero_of_mod_four`.

The proof splits both sides into holomorphic and non-holomorphic parts:

* `hasSum_classSum`: `(Σ H(n)qⁿ)·θ = Σ_M (Σ_s H(M − s²)) q^M`;
* `hasSum_holTerm`: `Σ_{(a,b)∈ℤ², ab>0} ½|a − b| q^{ab} = Σ_n (Σ_{d∣n} |d − n/d|) qⁿ`
  (`distSum`), and `hasSum_sigma_cexp`: `(1 − E₂)/24 = Σ σ(n)qⁿ`;
* `hol_identity`: the holomorphic parts agree, coefficientwise (`KHOdd`, `classSum_four_mul`,
  `2λ(n) + Σ_{d∣n}|d − n/d| = 2σ(n)`);
* `nonhol_identity`: the non-holomorphic parts agree, by reindexing `(x, k) ↦ (k + x, k − x)`:
  `(Ĥ − H)θ = Σ_{x,k} β(4πx²v)/(16π√v) q^{k²−x²}` runs over the pairs `(a, b)` with
  `a ≡ b (2)`, which split into `ab` odd and `(a, b) = (2a', 2b')`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.Indefinite QSeries.Modular ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace QSeries.ClassNumber

/-- **The odd Kronecker–Hurwitz relation**: `Σ_{s∈ℤ} H(M − s²) = σ(M)/3 − λ(M)/2` for odd `M`. -/
def KHOdd : Prop := ∀ M : ℕ, Odd M → classSum M = (σ 1 M : ℚ) / 3 - (lamMin M : ℚ) / 2

/-- `Σ_{d∣n} |d − n/d|`. -/
def distSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, ((d - n / d) + (n / d - d))

lemma two_mul_lamMin_add_distSum (n : ℕ) : 2 * lamMin n + distSum n = 2 * σ 1 n :=
  two_mul_lamMin_add_sum_dist n

/-- The holomorphic coefficient `½|a − b|·[ab > 0]` of `Ψ̂`. -/
def holCoef (a b : ℤ) : ℝ := if 0 < a * b then |(a : ℝ) - b| / 2 else 0

/-- The non-holomorphic coefficient `e^{−πvx²}/(2π√v) − ½|x|(1 − E(√v|x|)) = β(πx²v)/(4π√v)`
of `Ψ̂`. -/
def nhCoef (v x : ℝ) : ℝ :=
  rexp (-π * v * x ^ 2) / (2 * π * √v) - |x| / 2 * (1 - erfE (√v * |x|))

/-- `½|a − b|·[ab > 0]·q^{ab}`. -/
def holTerm (τ : ℂ) (p : ℤ × ℤ) : ℂ := (holCoef p.1 p.2 : ℂ) * qab τ p

/-- The non-holomorphic term of `Ψ̂`. -/
def nhTerm (τ : ℂ) (p : ℤ × ℤ) : ℂ := (nhCoef τ.im ((p.1 : ℝ) - p.2) : ℂ) * qab τ p

lemma psiTerm_eq (τ : ℂ) (p : ℤ × ℤ) : psiTerm τ p = holTerm τ p + nhTerm τ p := by
  rw [psiTerm, holTerm, nhTerm, ← add_mul, ← ofReal_add, psiCoef_eq]; rfl

lemma im_add_half (τ : ℂ) : (τ + 1 / 2).im = τ.im := by simp

lemma im_four_mul (τ : ℂ) : (4 * τ).im = 4 * τ.im := by simp

/-! ## Summability -/

lemma norm_holTerm_le (τ : ℂ) (hτ : 0 < τ.im) (p : ℤ × ℤ) :
    ‖holTerm τ p‖ ≤ gaugeAB (π * τ.im) p := by
  have hg : 0 ≤ gaugeAB (π * τ.im) p := by unfold gaugeAB; positivity
  rw [holTerm, holCoef, norm_mul, norm_qab]
  split_ifs with h
  · rw [norm_real, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (gaugeAB_ge _ p)
    have h1 := abs_add_abs_le_two_mul h
    have h2 : |(p.1 : ℝ) - p.2| ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := abs_sub _ _
    have hk : 0 < π * τ.im := mul_pos pi_pos hτ
    have h3 : rexp (-2 * π * τ.im * ((p.1 : ℝ) * p.2)) ≤
        rexp (-(π * τ.im) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) := by
      apply Real.exp_le_exp.2; nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]
    exact mul_le_mul (by linarith [abs_nonneg ((p.1 : ℝ) - p.2)]) h3 (exp_pos _).le
      (by positivity)
  · simpa using hg

theorem summable_norm_holTerm (τ : ℂ) (hτ : 0 < τ.im) : Summable fun p ↦ ‖holTerm τ p‖ :=
  (summable_gaugeAB (mul_pos pi_pos hτ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_holTerm_le τ hτ)

theorem summable_norm_nhTerm (τ : ℂ) (hτ : 0 < τ.im) : Summable fun p ↦ ‖nhTerm τ p‖ := by
  refine ((summable_norm_psiTerm τ hτ).add (summable_norm_holTerm τ hτ)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have : nhTerm τ p = psiTerm τ p - holTerm τ p := by rw [psiTerm_eq]; ring
  rw [this]; exact norm_sub_le _ _

lemma tsum_psiTerm_eq (τ : ℂ) (hτ : 0 < τ.im) :
    ∑' p, psiTerm τ p = (∑' p, holTerm τ p) + ∑' p, nhTerm τ p := by
  rw [← Summable.tsum_add (summable_norm_holTerm τ hτ).of_norm
    (summable_norm_nhTerm τ hτ).of_norm]
  exact tsum_congr fun p ↦ psiTerm_eq τ p

/-! ## `q`-power identities -/

lemma cexp_add_half (τ : ℂ) (n : ℕ) :
    cexp (2 * π * I * (τ + 1 / 2) * n) = (-1) ^ n * cexp (2 * π * I * τ * n) := by
  rw [show 2 * π * I * (τ + 1 / 2) * n = n * (π * I) + 2 * π * I * τ * n by ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma cexp_four_mul (τ : ℂ) (n : ℕ) :
    cexp (2 * π * I * (4 * τ) * n) = cexp (2 * π * I * τ * ((4 * n : ℕ) : ℂ)) := by
  push_cast; ring_nf

lemma qab_add_half (τ : ℂ) (p : ℤ × ℤ) :
    qab (τ + 1 / 2) p = (if Odd (p.1 * p.2) then -1 else 1) * qab τ p := by
  rw [qab, qab, show 2 * π * I * (τ + 1 / 2) * ((p.1 * p.2 : ℤ) : ℂ) =
    ((p.1 * p.2 : ℤ) : ℂ) * (π * I) + 2 * π * I * τ * ((p.1 * p.2 : ℤ) : ℂ) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  split_ifs with h
  · rw [h.neg_one_zpow]
  · rw [(Int.not_odd_iff_even.1 h).neg_one_zpow]

lemma qab_four_mul (τ : ℂ) (p : ℤ × ℤ) : qab (4 * τ) p = qab τ (2 * p.1, 2 * p.2) := by
  rw [qab, qab]; push_cast; ring_nf

/-- `(1 − E₂(τ))/24 = Σ_{n≥0} σ(n)qⁿ`. -/
theorem hasSum_sigma_cexp (τ : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ (σ 1 n : ℂ) * cexp (2 * π * I * τ * n)) ((1 - e2C τ) / 24) := by
  have h := EisensteinSeries.hasSum_qExpansion_E2 (z := ⟨τ, hτ⟩)
  have he : e2C τ = EisensteinSeries.E2 ⟨τ, hτ⟩ := e2C_coe ⟨τ, hτ⟩
  rw [he]
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  convert (h0.sub h).div_const 24 using 1
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [ite_eq_right hm, smul_eq_mul, ← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (2 * π * I * τ) = 2 * π * I * τ * m by ring]
    ring

/-! ## Regrouping the holomorphic part of `Ψ̂` -/

/-- `d ↦ (d, n/d)`. -/
def posEmb (n : ℕ) : ℕ ↪ ℤ × ℤ :=
  ⟨fun d ↦ ((d : ℤ), ((n / d : ℕ) : ℤ)), fun d e h ↦ by simpa using congrArg Prod.fst h⟩

/-- `d ↦ (−d, −n/d)`. -/
def negEmb (n : ℕ) : ℕ ↪ ℤ × ℤ :=
  ⟨fun d ↦ (-(d : ℤ), -((n / d : ℕ) : ℤ)), fun d e h ↦ by simpa using congrArg Prod.fst h⟩

lemma posEmb_apply (n d : ℕ) : posEmb n d = ((d : ℤ), ((n / d : ℕ) : ℤ)) := rfl

lemma negEmb_apply (n d : ℕ) : negEmb n d = (-(d : ℤ), -((n / d : ℕ) : ℤ)) := rfl

/-- The pairs `(a, b)` with `ab = n`, `a, b` of equal sign (for `n ≥ 1`). -/
def pairSet (n : ℕ) : Finset (ℤ × ℤ) := n.divisors.map (posEmb n) ∪ n.divisors.map (negEmb n)

lemma natCast_dist (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

lemma disjoint_pairSet (n : ℕ) :
    Disjoint (n.divisors.map (posEmb n)) (n.divisors.map (negEmb n)) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  rw [mem_map] at h1 h2
  obtain ⟨d, hd, rfl⟩ := h1
  obtain ⟨e, he, hde⟩ := h2
  have h1 := Nat.pos_of_mem_divisors hd
  have h2 := Nat.pos_of_mem_divisors he
  have := congrArg Prod.fst hde
  simp only [posEmb_apply, negEmb_apply] at this
  omega

lemma sum_pairSet_holTerm (τ : ℂ) (n : ℕ) :
    ∑ p ∈ pairSet n, holTerm τ p = (distSum n : ℂ) * cexp (2 * π * I * τ * n) := by
  rw [pairSet, sum_union (disjoint_pairSet n), sum_map, sum_map, ← sum_add_distrib, distSum,
    Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hn : n ≠ 0 := (Nat.mem_divisors.1 hd).2
  set e := n / d with he
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hmul; exact absurd hmul.symm hn
    · exact h
  simp only [posEmb_apply, negEmb_apply, holTerm, holCoef, qab, ← he]
  have e1 : (0 : ℤ) < (d : ℤ) * (e : ℤ) := by positivity
  have e2 : (0 : ℤ) < -(d : ℤ) * -(e : ℤ) := by rw [neg_mul_neg]; positivity
  rw [ite_eq_left e1, ite_eq_left e2]
  have q1 : (((d : ℤ) * (e : ℤ) : ℤ) : ℂ) = (n : ℂ) := by
    conv_rhs => rw [← hmul]
    push_cast; ring
  have q2 : ((-(d : ℤ) * -(e : ℤ) : ℤ) : ℂ) = (n : ℂ) := by
    conv_rhs => rw [← hmul]
    push_cast; ring
  rw [q1, q2]
  have a2 : |(((-(d : ℤ)) : ℤ) : ℝ) - ((-(e : ℤ) : ℤ) : ℝ)| = |(d : ℝ) - e| := by
    push_cast
    rw [show -(d : ℝ) - -(e : ℝ) = -((d : ℝ) - e) by ring, abs_neg]
  have a1 : (((d : ℤ) : ℝ) - ((e : ℤ) : ℝ)) = (d : ℝ) - e := by push_cast; ring
  rw [a1, a2, show (((d - e) + (e - d) : ℕ) : ℂ) = ((|(d : ℝ) - e| : ℝ) : ℂ) by
    rw [← natCast_dist]; norm_cast]
  push_cast
  ring

lemma mem_pairSet_of_pos {p : ℤ × ℤ} (hab : 0 < p.1 * p.2) : p ∈ pairSet (p.1 * p.2).toNat := by
  obtain ⟨a, b⟩ := p
  simp only at hab ⊢
  rw [pairSet, mem_union, mem_map, mem_map]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hb.le
    have hd : 0 < d := by exact_mod_cast ha
    have he : 0 < e := by exact_mod_cast hb
    rw [← Nat.cast_mul, Int.toNat_natCast]
    refine ⟨d, Nat.mem_divisors.2 ⟨dvd_mul_right d e, by positivity⟩, ?_⟩
    simp [posEmb_apply, Nat.mul_div_cancel_left e hd]
  · right
    obtain ⟨d, hd⟩ := Int.exists_eq_neg_ofNat ha.le
    obtain ⟨e, he⟩ := Int.exists_eq_neg_ofNat hb.le
    subst hd he
    have hd : 0 < d := by omega
    have he : 0 < e := by omega
    rw [neg_mul_neg, ← Nat.cast_mul, Int.toNat_natCast]
    refine ⟨d, Nat.mem_divisors.2 ⟨dvd_mul_right d e, by positivity⟩, ?_⟩
    simp [negEmb_apply, Nat.mul_div_cancel_left e hd]

lemma toNat_of_mem_pairSet {D : ℕ} {p : ℤ × ℤ} (hp : p ∈ pairSet D) : (p.1 * p.2).toNat = D := by
  rw [pairSet, mem_union, mem_map, mem_map] at hp
  rcases hp with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · simp only [posEmb_apply]
    rw [← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  · simp only [negEmb_apply]
    rw [neg_mul_neg, ← Nat.cast_mul, Int.toNat_natCast,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

/-- **The holomorphic part of `Ψ̂` as a `q`-series**:
`Σ_{(a,b), ab>0} ½|a − b| q^{ab} = Σ_n (Σ_{d∣n} |d − n/d|) qⁿ`. -/
theorem hasSum_holTerm (τ : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ (distSum n : ℂ) * cexp (2 * π * I * τ * n)) (∑' p, holTerm τ p) := by
  have hf := (summable_norm_holTerm τ hτ).of_norm.hasSum
  have h := hasSum_fiber_finset hf (fun p ↦ (p.1 * p.2).toNat) pairSet (fun p hp ↦ ?_)
    (fun D p hp ↦ toNat_of_mem_pairSet hp)
  · simpa only [sum_pairSet_holTerm] using h
  · apply mem_pairSet_of_pos
    by_contra h0
    exact hp (by simp [holTerm, holCoef, h0])

/-! ## The holomorphic product `(Σ H(n)qⁿ)·θ` -/

/-- `s ↦ (M − s², s)`. -/
def sqEmb (M : ℕ) : ℤ ↪ ℕ × ℤ :=
  ⟨fun s ↦ (M - s.natAbs ^ 2, s), fun s t h ↦ by simpa using congrArg Prod.snd h⟩

lemma sqEmb_apply (M : ℕ) (s : ℤ) : sqEmb M s = (M - s.natAbs ^ 2, s) := rfl

/-- The pairs `(M − s², s)`, `s² ≤ M`. -/
def sqFiber (M : ℕ) : Finset (ℕ × ℤ) := (Icc (-(M.sqrt : ℤ)) M.sqrt).map (sqEmb M)

lemma natAbs_sq_le_of_mem {M : ℕ} {s : ℤ} (hs : s ∈ Icc (-(M.sqrt : ℤ)) M.sqrt) :
    s.natAbs ^ 2 ≤ M := by
  rw [mem_Icc] at hs
  have : s.natAbs ≤ M.sqrt := by have := Int.natAbs_eq s; omega
  exact Nat.le_sqrt'.1 this

/-- **`(Σ H(n)qⁿ)·θ(τ) = Σ_M (Σ_s H(M − s²)) q^M`.** -/
theorem hasSum_classSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun M : ℕ ↦ (classSum M : ℂ) * cexp (2 * π * I * τ * M)) (zagierHol τ * th3 τ) := by
  have h1 := summable_norm_zagierHol hτ
  have h2 := summable_norm_th3Term τ hτ
  have hprod : HasSum (fun x : ℕ × ℤ ↦
      (hurwitzH x.1 : ℂ) * cexp (2 * π * I * τ * x.1) * th3Term τ x.2) (zagierHol τ * th3 τ) := by
    rw [zagierHol, th3, tsum_mul_tsum_of_summable_norm h1 h2]
    exact (summable_mul_of_summable_norm h1 h2).hasSum
  have key : ∀ M : ℕ, ∑ x ∈ sqFiber M,
      (hurwitzH x.1 : ℂ) * cexp (2 * π * I * τ * x.1) * th3Term τ x.2 =
      (classSum M : ℂ) * cexp (2 * π * I * τ * M) := by
    intro M
    rw [sqFiber, sum_map, classSum]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun s hs ↦ ?_
    have hle := natAbs_sq_le_of_mem hs
    simp only [sqEmb_apply, th3Term]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hsq : ((s.natAbs ^ 2 : ℕ) : ℂ) = (s : ℂ) ^ 2 := by
      have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq s
      rw [← Int.cast_natCast, this]; push_cast; ring
    rw [Nat.cast_sub hle, hsq]
    ring
  have h := hasSum_fiber_finset hprod (fun x ↦ x.1 + x.2.natAbs ^ 2) sqFiber (fun x _ ↦ ?_)
    (fun M x hx ↦ ?_)
  · simpa only [key] using h
  · rw [sqFiber, mem_map]
    refine ⟨x.2, ?_, ?_⟩
    · rw [mem_Icc]
      have : x.2.natAbs ≤ (x.1 + x.2.natAbs ^ 2).sqrt := Nat.le_sqrt'.2 (Nat.le_add_left _ _)
      have := Int.natAbs_eq x.2
      omega
    · simp [sqEmb_apply]
  · rw [sqFiber, mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [sqEmb_apply]
    exact Nat.sub_add_cancel (natAbs_sq_le_of_mem hs)

/-! ## The holomorphic identity -/

lemma classSum_zero : classSum 0 = -1 / 12 := by
  simp [classSum, hurwitzH_zero]

lemma distSum_zero : distSum 0 = 0 := by simp [distSum]

/-- **The holomorphic parts of `θĤ` and `Ê − Λ̂` agree** (under `KHOdd`):
`(Σ H(n)qⁿ)·θ = (E₂(τ) − E₂(τ + ½))/288 − E₂(4τ)/24 + (Ψ(τ) − Ψ(τ + ½))/8 + Ψ(4τ)/2 − 1/24`,
`Ψ = Σ_{ab>0} ½|a − b|q^{ab}`. -/
theorem hol_identity (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHol τ * th3 τ = (e2C τ - e2C (τ + 1 / 2)) / 288 - e2C (4 * τ) / 24 +
      ((∑' p, holTerm τ p) - ∑' p, holTerm (τ + 1 / 2) p) / 8 +
        (∑' p, holTerm (4 * τ) p) / 2 - 1 / 24 := by
  have hτh : 0 < (τ + 1 / 2).im := by rw [im_add_half]; exact hτ
  have hτ4 : 0 < (4 * τ).im := by rw [im_four_mul]; linarith
  have hA := hasSum_sigma_cexp τ hτ
  have hA' := hasSum_sigma_cexp (τ + 1 / 2) hτh
  simp only [cexp_add_half] at hA'
  have hA4 := hasSum_sigma_cexp (4 * τ) hτ4
  simp only [cexp_four_mul] at hA4
  have hC := hasSum_holTerm τ hτ
  have hC' := hasSum_holTerm (τ + 1 / 2) hτh
  simp only [cexp_add_half] at hC'
  have hC4 := hasSum_holTerm (4 * τ) hτ4
  simp only [cexp_four_mul] at hC4
  have hF := hA4.add (hC4.div_const 2)
  have hinj : Function.Injective (fun n : ℕ ↦ 4 * n) := fun a b h ↦ by simp only at h; omega
  have hF' : HasSum (fun M : ℕ ↦ if 4 ∣ M then
      ((σ 1 (M / 4) : ℂ) + (distSum (M / 4) : ℂ) / 2) * cexp (2 * π * I * τ * M) else 0)
      ((1 - e2C (4 * τ)) / 24 + (∑' p, holTerm (4 * τ) p) / 2) := by
    refine (hinj.hasSum_iff fun M hM ↦ ?_).1 ?_
    · rw [ite_eq_right]; rintro ⟨n, rfl⟩; exact hM ⟨n, rfl⟩
    · convert hF using 1
      funext n
      simp only [Function.comp_apply, dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left n (by norm_num : 0 < 4)]
      ring
  have hO := ((hC.sub hC').div_const 8).sub ((hA.sub hA').div_const 12)
  have h0 : HasSum (fun M : ℕ ↦ if M = 0 then (-1 / 12 : ℂ) else 0) (-1 / 12) :=
    hasSum_ite_eq 0 _
  have hall := (h0.add hO).add hF'
  have hL := hasSum_classSum hτ
  have hall' : HasSum (fun M : ℕ ↦ (classSum M : ℂ) * cexp (2 * π * I * τ * M))
      (-1 / 12 + (((∑' p, holTerm τ p) - ∑' p, holTerm (τ + 1 / 2) p) / 8 -
        ((1 - e2C τ) / 24 - (1 - e2C (τ + 1 / 2)) / 24) / 12) +
        ((1 - e2C (4 * τ)) / 24 + (∑' p, holTerm (4 * τ) p) / 2)) := by
    convert hall using 1
    funext M
    set q := cexp (2 * π * I * τ * M)
    rcases Nat.even_or_odd M with hM | hM
    · rw [hM.neg_one_pow]
      rcases eq_or_ne M 0 with rfl | hM0
      · simp [q, classSum_zero, distSum_zero]
      rw [ite_eq_right hM0]
      by_cases h4 : 4 ∣ M
      · obtain ⟨n, rfl⟩ := h4
        have hn : 0 < n := by omega
        rw [ite_eq_left (dvd_mul_right 4 n), Nat.mul_div_cancel_left n (by norm_num : 0 < 4)]
        have hc : (classSum (4 * n) : ℂ) = 2 * (σ 1 n : ℂ) - lamMin n := by
          exact_mod_cast classSum_four_mul hn
        have hrel : (2 : ℂ) * lamMin n + distSum n = 2 * σ 1 n := by
          exact_mod_cast two_mul_lamMin_add_distSum n
        rw [hc]
        linear_combination (-q / 2) * hrel
      · rw [ite_eq_right h4]
        have h2 : M % 4 = 2 := by obtain ⟨k, hk⟩ := hM; omega
        rw [classSum_eq_zero_of_mod_four h2]
        simp
    · rw [hM.neg_one_pow, ite_eq_right (by rintro rfl; simp at hM)]
      have h4 : ¬ 4 ∣ M := by obtain ⟨k, hk⟩ := hM; omega
      rw [ite_eq_right h4]
      have hc : (classSum M : ℂ) = (σ 1 M : ℂ) / 3 - (lamMin M : ℂ) / 2 := by
        rw [hKH M hM]; push_cast; ring
      have hrel : (2 : ℂ) * lamMin M + distSum M = 2 * σ 1 M := by
        exact_mod_cast two_mul_lamMin_add_distSum M
      rw [hc]
      linear_combination (-q / 4) * hrel
  rw [hL.unique hall']
  ring

/-! ## The non-holomorphic identity -/

lemma nhCoef_four {v : ℝ} (hv : 0 < v) (x : ℝ) : nhCoef (4 * v) x = nhCoef v (2 * x) / 2 := by
  have h4 : √(4 * v) = 2 * √v := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have ha : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  rw [nhCoef, nhCoef, h4, ha, show -π * (4 * v) * x ^ 2 = -π * v * (2 * x) ^ 2 by ring,
    show 2 * √v * |x| = √v * (2 * |x|) by ring]
  field_simp

lemma nhTerm_four_mul {τ : ℂ} (hτ : 0 < τ.im) (p : ℤ × ℤ) :
    nhTerm (4 * τ) p = nhTerm τ (2 * p.1, 2 * p.2) / 2 := by
  rw [nhTerm, nhTerm, im_four_mul, nhCoef_four hτ, qab_four_mul]
  push_cast
  rw [show 2 * ((p.1 : ℝ) - p.2) = 2 * p.1 - 2 * p.2 by ring]
  ring

lemma nhTerm_add_half (τ : ℂ) (p : ℤ × ℤ) :
    nhTerm (τ + 1 / 2) p = (if Odd (p.1 * p.2) then -1 else 1) * nhTerm τ p := by
  rw [nhTerm, nhTerm, im_add_half, qab_add_half]; ring

/-- The non-holomorphic summand of `Ĥ` through `nhCoef`:
`β(4πx²v)/(16π√v) q^{−x²} = ¼·nhCoef(v, 2x)·q^{−x²}`. -/
lemma zagierNonHolTerm_eq_nh {τ : ℂ} (hτ : 0 < τ.im) (x : ℤ) :
    zagierNonHolTerm τ x =
      ((nhCoef τ.im (2 * x) / 4 : ℝ) : ℂ) * cexp (-(2 * π * I * τ * (x : ℂ) ^ 2)) := by
  rw [zagierNonHolTerm]
  congr 2
  set v := τ.im
  have hs : 0 < √v := Real.sqrt_pos.2 hτ
  have ht : 0 ≤ 4 * π * (x : ℝ) ^ 2 * v := by positivity
  rw [betaZ_eq_erfE ht, nhCoef]
  have h1 : √(π * (4 * π * (x : ℝ) ^ 2 * v)) = 2 * π * |(x : ℝ)| * √v := by
    rw [show π * (4 * π * (x : ℝ) ^ 2 * v) = (2 * π * |(x : ℝ)|) ^ 2 * v by
      rw [mul_pow, mul_pow, sq_abs]; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have h2 : √(4 * π * (x : ℝ) ^ 2 * v / π) = √v * |2 * (x : ℝ)| := by
    rw [show 4 * π * (x : ℝ) ^ 2 * v / π = (2 * |(x : ℝ)|) ^ 2 * v by
      field_simp; rw [sq_abs]; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), abs_mul, abs_two]
    ring
  rw [h1, h2, abs_mul, abs_two, show -π * v * (2 * (x : ℝ)) ^ 2 = -(4 * π * (x : ℝ) ^ 2 * v) by
    ring]
  field_simp
  ring

/-- **Reindexing over `a ≡ b (2)`**: for a summable `N` on `ℤ²`,
`Σ_{(x,k)} N(k + x, k − x) = Σ_{ab odd} N(a, b) + Σ_{(a,b)} N(2a, 2b)`. -/
theorem tsum_parity_split {N : ℤ × ℤ → ℂ} (hN : Summable fun p ↦ ‖N p‖) :
    ∑' y : ℤ × ℤ, N (y.2 + y.1, y.2 - y.1) =
      (∑' p : ℤ × ℤ, if Odd (p.1 * p.2) then N p else 0) + ∑' p : ℤ × ℤ, N (2 * p.1, 2 * p.2) := by
  set φ : ℤ × ℤ → ℤ × ℤ := fun y ↦ (y.2 + y.1, y.2 - y.1) with hφ
  set ψ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1, 2 * p.2) with hψ
  have hφi : Function.Injective φ := by
    intro y z h
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  have hψi : Function.Injective ψ := by
    intro y z h
    simp only [hψ, Prod.mk.injEq] at h
    ext <;> omega
  set D : ℤ × ℤ → ℂ := fun p ↦ if Even (p.1 - p.2) then N p else 0 with hD
  set No : ℤ × ℤ → ℂ := fun p ↦ if Odd (p.1 * p.2) then N p else 0 with hNo
  set Ne : ℤ × ℤ → ℂ := fun p ↦ if Even p.1 ∧ Even p.2 then N p else 0 with hNe
  have bound : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P],
      Summable fun p ↦ (if P p then N p else 0) := by
    intro P _
    refine Summable.of_norm_bounded hN fun p ↦ ?_
    split_ifs <;> simp
  have e1 : ∑' y, N (φ y) = ∑' y, D (φ y) := by
    refine tsum_congr fun y ↦ ?_
    simp only [hD, hφ]
    rw [ite_eq_left ⟨y.1, by ring⟩]
  have e2 : ∑' y, D (φ y) = ∑' p, D p := by
    refine hφi.tsum_eq fun p hp ↦ ?_
    have hev : Even (p.1 - p.2) := by
      by_contra h; exact hp (by simp [hD, h])
    obtain ⟨r, hr⟩ := hev
    exact ⟨(r, p.2 + r), by simp only [hφ]; ext <;> simp; omega⟩
  have e3 : D = fun p ↦ No p + Ne p := by
    funext p
    simp only [hD, hNo, hNe]
    rcases Int.even_or_odd p.1 with ha | ha <;> rcases Int.even_or_odd p.2 with hb | hb
    · have : ¬ Odd (p.1 * p.2) := by
        rw [Int.odd_mul]; exact fun h ↦ (Int.not_odd_iff_even.2 ha) h.1
      rw [ite_eq_left (ha.sub hb), ite_eq_right this, ite_eq_left ⟨ha, hb⟩, zero_add]
    · have : ¬ Even (p.1 - p.2) := by
        rw [Int.even_sub]; exact fun h ↦ (Int.not_even_iff_odd.2 hb) (h.1 ha)
      have h' : ¬ Odd (p.1 * p.2) := by
        rw [Int.odd_mul]; exact fun h ↦ (Int.not_odd_iff_even.2 ha) h.1
      rw [ite_eq_right this, ite_eq_right h',
        ite_eq_right (fun h ↦ (Int.not_even_iff_odd.2 hb) h.2), add_zero]
    · have : ¬ Even (p.1 - p.2) := by
        rw [Int.even_sub]; exact fun h ↦ (Int.not_even_iff_odd.2 ha) (h.2 hb)
      have h' : ¬ Odd (p.1 * p.2) := by
        rw [Int.odd_mul]; exact fun h ↦ (Int.not_odd_iff_even.2 hb) h.2
      rw [ite_eq_right this, ite_eq_right h',
        ite_eq_right (fun h ↦ (Int.not_even_iff_odd.2 ha) h.1), add_zero]
    · rw [ite_eq_left (ha.sub_odd hb), ite_eq_left (Int.odd_mul.2 ⟨ha, hb⟩),
        ite_eq_right (fun h ↦ (Int.not_even_iff_odd.2 ha) h.1), add_zero]
  have e4 : ∑' p, Ne p = ∑' p, N (ψ p) := by
    rw [← hψi.tsum_eq (f := Ne) fun p hp ↦ ?_]
    · refine tsum_congr fun p ↦ ?_
      simp only [hNe, hψ]
      rw [ite_eq_left ⟨⟨p.1, by ring⟩, ⟨p.2, by ring⟩⟩]
    · have hev : Even p.1 ∧ Even p.2 := by
        by_contra h; exact hp (by simp [hNe, h])
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hev
      exact ⟨(r, s), by simp only [hψ]; ext <;> simp <;> omega⟩
  change ∑' y, N (φ y) = ∑' p, No p + ∑' p, N (ψ p)
  rw [e1, e2, e3, Summable.tsum_add (bound _) (bound _), e4]

/-- **The non-holomorphic parts of `θĤ` and `Ê − Λ̂` agree**:
`(Ĥ − H)·θ = (Ψ_nh(τ) − Ψ_nh(τ + ½))/8 + Ψ_nh(4τ)/2`, `Ψ_nh = Σ_{(a,b)} nhCoef(v, a − b)q^{ab}`. -/
theorem nonhol_identity {τ : ℂ} (hτ : 0 < τ.im) :
    zagierNonHol τ * th3 τ = ((∑' p, nhTerm τ p) - ∑' p, nhTerm (τ + 1 / 2) p) / 8 +
      (∑' p, nhTerm (4 * τ) p) / 2 := by
  have hN := summable_norm_nhTerm τ hτ
  have hNs := hN.of_norm
  -- left side as a sum over `ℤ²`
  have hL : zagierNonHol τ * th3 τ = (∑' y : ℤ × ℤ, nhTerm τ (y.2 + y.1, y.2 - y.1)) / 4 := by
    rw [zagierNonHol, th3, tsum_mul_tsum_of_summable_norm (summable_norm_zagierNonHol hτ)
      (summable_norm_th3Term τ hτ), ← tsum_div_const]
    refine tsum_congr fun y ↦ ?_
    rw [zagierNonHolTerm_eq_nh hτ, th3Term, nhTerm, qab]
    have ex : (((y.2 + y.1 : ℤ) : ℝ) - ((y.2 - y.1 : ℤ) : ℝ)) = 2 * (y.1 : ℝ) := by
      push_cast; ring
    rw [ex, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hL, tsum_parity_split hN]
  have h1 : ∑' p, nhTerm (τ + 1 / 2) p =
      ∑' p, (nhTerm τ p - 2 * (if Odd (p.1 * p.2) then nhTerm τ p else 0)) := by
    refine tsum_congr fun p ↦ ?_
    rw [nhTerm_add_half]
    split_ifs <;> ring
  have hodd : Summable fun p : ℤ × ℤ ↦ if Odd (p.1 * p.2) then nhTerm τ p else 0 := by
    refine Summable.of_norm_bounded hN fun p ↦ ?_
    split_ifs <;> simp
  rw [h1, Summable.tsum_sub hNs (hodd.mul_left 2), tsum_mul_left]
  have h2 : ∑' p, nhTerm (4 * τ) p = (∑' p : ℤ × ℤ, nhTerm τ (2 * p.1, 2 * p.2)) / 2 := by
    rw [← tsum_div_const]
    exact tsum_congr fun p ↦ nhTerm_four_mul hτ p
  rw [h2]
  ring

/-! ## The identity `θĤ = Ê − Λ̂` -/

/-- **`Ĥ(τ)θ(τ) = Ê(τ) − Λ̂(τ)`** on `ℍ`, given the odd Kronecker–Hurwitz relation. -/
theorem zagierHat_mul_th3 (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat τ * th3 τ = eHat τ - lamHat τ := by
  have hτh : 0 < (τ + 1 / 2).im := by rw [im_add_half]; exact hτ
  have hτ4 : 0 < (4 * τ).im := by rw [im_four_mul]; linarith
  rw [zagierHat, add_mul, hol_identity hKH hτ, nonhol_identity hτ]
  simp only [eHat, lamHat, lamHat1, e2Star, psiHat]
  rw [tsum_psiTerm_eq τ hτ, tsum_psiTerm_eq _ hτh, tsum_psiTerm_eq _ hτ4, im_add_half,
    im_four_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hv : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast
  field_simp
  ring

end QSeries.ClassNumber
