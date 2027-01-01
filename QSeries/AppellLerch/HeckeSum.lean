module

public import QSeries.AppellLerch.ThetaPairProduct
import Mathlib.Tactic

/-!
# Hecke-type double sums `f_{a,b,c}(x, y, q)`

The building block of Hickerson and Mortenson (*Hecke-type double sums, Appell–Lerch sums, and
mock theta functions, I*, Proc. LMS 109 (2014), Definition 0.2): for `x, y, q ∈ ℂ`,

`f_{a,b,c}(x, y, q) = Σ_{sg(r) = sg(s)} sg(r)(−1)^{r+s} x^r y^s q^{a·r(r−1)/2 + b·rs + c·s(s−1)/2}`,

`sg(r) = 1` for `r ≥ 0`, `−1` for `r < 0` (`heckeF`, a `tsum` over `ℤ × ℤ`).

* `summable_heckeTerm`, `hasSum_heckeF`: absolute convergence for `0 < ‖q‖ < 1`, `x, y ≠ 0`,
  `a, c ≥ 1`, `b ≥ 0`;
* `heckeF_shift_left`: `f(x, y) = −x·f(q^a x, q^b y) + j(y; q^c)` and `heckeF_shift_right`:
  `f(x, y) = −y·f(q^b x, q^c y) + j(x; q^a)` (H–M (5.3) with `(ℓ, k) = (1, 0)`, `(0, 1)`).

Not covered: the expansion of `f_{a,b,c}` in Appell–Lerch sums (H–M Theorems 0.3–0.11).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities

noncomputable section

/-- `sg(r) = 1` for `r ≥ 0`, `−1` for `r < 0`, cut off to the cone `sg(r) = sg(s)`. -/
def heckeCone (p : ℤ × ℤ) : ℂ := if (0 ≤ p.1 ↔ 0 ≤ p.2) then (if 0 ≤ p.1 then 1 else -1) else 0

/-- The uncut term `(−1)^{r+s} x^r y^s q^{a·r(r−1)/2 + b·rs + c·s(s−1)/2}`. -/
def heckeC (a b c : ℤ) (x y q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1) ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2 *
    q ^ (a * zChoose2 p.1 + b * (p.1 * p.2) + c * zChoose2 p.2)

/-- The terms `sg(r)(−1)^{r+s} x^r y^s q^{a·r(r−1)/2 + b·rs + c·s(s−1)/2}` on the cone. -/
def heckeTerm (a b c : ℤ) (x y q : ℂ) (p : ℤ × ℤ) : ℂ := heckeCone p * heckeC a b c x y q p

/-- The Hecke-type double sum `f_{a,b,c}(x, y, q)` of Hickerson–Mortenson. -/
def heckeF (a b c : ℤ) (x y q : ℂ) : ℂ := ∑' p : ℤ × ℤ, heckeTerm a b c x y q p

theorem zChoose2_nonneg (n : ℤ) : 0 ≤ zChoose2 n := by
  have h := zChoose2_mul_two n
  nlinarith [sq_nonneg (2 * n - 1)]

theorem norm_heckeCone_le (p : ℤ × ℤ) : ‖heckeCone p‖ ≤ 1 := by
  unfold heckeCone; split_ifs <;> simp

theorem heckeCone_eq_zero_of_mul_neg {p : ℤ × ℤ} (h : p.1 * p.2 < 0) : heckeCone p = 0 := by
  unfold heckeCone
  split_ifs with hc h1
  · exfalso; nlinarith [hc.mp h1]
  · exfalso
    have : p.2 < 0 := lt_of_not_ge fun h2 ↦ h1 (hc.mpr h2)
    nlinarith
  · rfl

/-- Absolute convergence of `f_{a,b,c}(x, y, q)` for `0 < ‖q‖ < 1`, `x, y ≠ 0`, `a, c ≥ 1`,
`b ≥ 0`. -/
theorem summable_heckeTerm {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Summable fun p ↦ heckeTerm a b c x y q p := by
  have hu := summable_norm_jTheta_term hq0 hq hx
  have hv := summable_norm_jTheta_term hq0 hq hy
  have hprod := summable_mul_of_summable_norm (f := fun n : ℤ ↦ ‖q ^ zChoose2 n * x ^ n‖)
    (g := fun n : ℤ ↦ ‖q ^ zChoose2 n * y ^ n‖) (by simpa using hu) (by simpa using hv)
  refine Summable.of_norm_bounded hprod fun p ↦ ?_
  obtain ⟨r, s⟩ := p
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  simp only [heckeTerm, norm_mul]
  by_cases hrs : r * s < 0
  · rw [heckeCone_eq_zero_of_mul_neg hrs]; simp only [norm_zero, zero_mul]; positivity
  replace hrs := not_lt.mp hrs
  have hE : zChoose2 r + zChoose2 s ≤ a * zChoose2 r + b * (r * s) + c * zChoose2 s := by
    have := zChoose2_nonneg r; have := zChoose2_nonneg s
    nlinarith [mul_nonneg hb hrs]
  have hq1 : ‖q ^ (a * zChoose2 r + b * (r * s) + c * zChoose2 s)‖ ≤
      ‖q‖ ^ zChoose2 r * ‖q‖ ^ zChoose2 s := by
    rw [norm_zpow, ← zpow_add₀ hqn.ne']
    exact zpow_le_zpow_right_of_le_one₀ hqn hq.le hE
  simp only [heckeC, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  calc ‖heckeCone (r, s)‖ * (‖x‖ ^ r * ‖y‖ ^ s * ‖q‖ ^ (a * zChoose2 r + b * (r * s) +
          c * zChoose2 s))
      ≤ 1 * (‖x‖ ^ r * ‖y‖ ^ s * (‖q‖ ^ zChoose2 r * ‖q‖ ^ zChoose2 s)) := by
        gcongr
        · exact norm_heckeCone_le _
        · rw [← norm_zpow]; exact hq1
    _ = ‖q‖ ^ zChoose2 r * ‖x‖ ^ r * (‖q‖ ^ zChoose2 s * ‖y‖ ^ s) := by ring

theorem hasSum_heckeF {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    HasSum (fun p ↦ heckeTerm a b c x y q p) (heckeF a b c x y q) :=
  (summable_heckeTerm ha hb hc hq0 hq hx hy).hasSum

theorem heckeCone_shift (r s : ℤ) :
    heckeCone (r + 1, s) = heckeCone (r, s) + if r = -1 then 1 else 0 := by
  unfold heckeCone
  simp only
  split_ifs <;> norm_num <;> omega

theorem heckeC_shift (a b c : ℤ) {x y q : ℂ} (hq0 : q ≠ 0) (hx : x ≠ 0) (r s : ℤ) :
    heckeC a b c x y q (r + 1, s) = -x * heckeC a b c (q ^ a * x) (q ^ b * y) q (r, s) := by
  unfold heckeC
  simp only
  have e1 : (-1 : ℂ) ^ (r + 1 + s) = -((-1) ^ (r + s)) := by
    rw [show r + 1 + s = (r + s) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have e3 : q ^ (a * zChoose2 (r + 1) + b * ((r + 1) * s) + c * zChoose2 s) =
      q ^ (a * r) * q ^ (b * s) * q ^ (a * zChoose2 r + b * (r * s) + c * zChoose2 s) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, zChoose2_add_one]; ring_nf
  rw [e1, e3, zpow_add_one₀ hx, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  ring

/-- **The shift in `r`** (H–M (5.3) with `ℓ = 1`, `k = 0`):
`f_{a,b,c}(x, y, q) = −x·f_{a,b,c}(q^a x, q^b y, q) + j(y; q^c)`. -/
theorem heckeF_shift_left {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeF a b c x y q = -x * heckeF a b c (q ^ a * x) (q ^ b * y) q + jTheta (q ^ c) y := by
  have hqa : q ^ a ≠ 0 := zpow_ne_zero _ hq0
  have hqb : q ^ b ≠ 0 := zpow_ne_zero _ hq0
  have hqc0 : q ^ c ≠ 0 := zpow_ne_zero _ hq0
  have hqc : ‖q ^ c‖ < 1 := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
    rw [zpow_natCast, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hF := hasSum_heckeF ha hb hc hq0 hq hx hy
  have hG := hasSum_heckeF ha hb hc hq0 hq (mul_ne_zero hqa hx) (mul_ne_zero hqb hy)
  -- the shift `(r, s) ↦ (r + 1, s)` as an equivalence
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
  have hFe : HasSum (fun p ↦ heckeTerm a b c x y q (e p)) (heckeF a b c x y q) :=
    (e.hasSum_iff).mpr hF
  -- the boundary terms on `r = −1`
  let δ : ℤ × ℤ → ℂ := fun p ↦ if p.1 = -1 then heckeC a b c x y q (p.1 + 1, p.2) else 0
  have hδ : HasSum δ (jTheta (q ^ c) y) := by
    have hinj : Function.Injective fun s : ℤ ↦ ((-1 : ℤ), s) := fun _ _ h ↦ by
      simpa using h
    have hsupp : ∀ p ∉ Set.range fun s : ℤ ↦ ((-1 : ℤ), s), δ p = 0 := by
      intro p hp
      simp only [δ]
      split_ifs with h1
      · exact absurd ⟨p.2, by ext <;> simp [h1]⟩ hp
      · rfl
    rw [← hinj.hasSum_iff hsupp]
    refine (hasSum_jTheta hqc0 hqc hy).congr_fun fun s ↦ ?_
    simp only [Function.comp_apply, δ, heckeC]
    rw [show (-1 : ℤ) + 1 = 0 by norm_num]
    simp only [zero_add, zpow_zero, mul_one, mul_zero, zero_mul, ← zpow_mul]
    unfold zChoose2
    simp [mul_comm]
    ring
  have key : (fun p ↦ heckeTerm a b c x y q (e p)) =
      fun p ↦ -x * heckeTerm a b c (q ^ a * x) (q ^ b * y) q p + δ p := by
    funext p
    obtain ⟨r, s⟩ := p
    simp only [e, Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map_apply,
      id_eq, heckeTerm, δ]
    rw [heckeCone_shift, heckeC_shift a b c hq0 hx]
    split_ifs <;> ring
  rw [key] at hFe
  exact hFe.unique ((hG.mul_left (-x)).add hδ)

theorem heckeTerm_swap (a b c : ℤ) (x y q : ℂ) (p : ℤ × ℤ) :
    heckeTerm a b c x y q p = heckeTerm c b a y x q p.swap := by
  obtain ⟨r, s⟩ := p
  simp only [heckeTerm, heckeCone, heckeC, Prod.swap_prod_mk]
  rw [show c * zChoose2 s + b * (s * r) + a * zChoose2 r =
    a * zChoose2 r + b * (r * s) + c * zChoose2 s by ring, add_comm s r]
  split_ifs <;> first | ring1 | omega

theorem heckeF_swap (a b c : ℤ) (x y q : ℂ) : heckeF a b c x y q = heckeF c b a y x q := by
  unfold heckeF
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun p ↦ heckeTerm c b a y x q p)]
  exact tsum_congr fun p ↦ (heckeTerm_swap a b c x y q p).trans rfl

/-- **The shift in `s`**: `f_{a,b,c}(x, y, q) = −y·f_{a,b,c}(q^b x, q^c y, q) + j(x; q^a)`. -/
theorem heckeF_shift_right {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeF a b c x y q = -y * heckeF a b c (q ^ b * x) (q ^ c * y) q + jTheta (q ^ a) x := by
  rw [heckeF_swap, heckeF_shift_left hc hb ha hq0 hq hy hx, heckeF_swap]

end

end QSeries.AppellLerch
