module

public import MockTheta.N73DWhole
public import MockTheta.N26T77
public import MockTheta.N26T75
public import MockTheta.N20T80
import Mathlib.Tactic

/-!
# Observation L1 of v80: the lattice values `Ψ°_k`

For `Im x < 0`, `a = ½ + kx` (`z = −q^k = −Q^{−k}`, `T = 1`):
`Ψ°_k = c_a·J(a/b) − c_a·I((a−1)/b)·G₁ + c_a·P⁻¹·I(a/b)·G₂` (with `G = n20_G (−P)` the canonical
solution of the pair at the nome `−P`) equals `F°(−q^k) = ½(f_{Q^{1/2}} + f_{−Q^{1/2}})(−q^k)`, by
Theorem 82 (`n73d_theorem82`, `n73d_Phi0_ca`) and Theorem 80 (`n20_theorem80`, `G = ½(g₋₁ + g_R)`);
and `F°(−q^k) = −(−1)ᵏQ^{k(k+1)/2}·Ψ̂_k/(2(−Q;Q)∞)` by Theorem 77 (b) (`n26_theorem77_b`) and
Theorem 75 (b) (`n26_theorem75_b`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N23 MockTheta.N26 MockTheta.N27
  MockTheta.N28 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.Z9 MockTheta.T5
  QSeries.AppellLerch QSeries.Identities

variable {x : ℂ}

lemma n73d_T_lat (hx0 : x ≠ 0) (k : ℤ) : n73e_T x (1 / 2 + k * x) = 1 := by
  rw [n73e_T, show π * I * (2 * (1 / 2 + k * x) - 1) / x = k * (2 * π * I) by field_simp; ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma n73d_z_lat (k : ℤ) : cexp (2 * π * I * (1 / 2 + k * x)) = -n73e_Q x ^ (-k) := by
  rw [n73e_Q, ← Complex.exp_int_mul, show 2 * π * I * (1 / 2 + k * x) =
    π * I + ((-k : ℤ) : ℂ) * -(2 * π * I * x) by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

lemma n73d_lat_notMem (hx : x.im < 0) (k : ℤ) {c : ℂ} (hc : c = x / 2 ∨ c = 1 / 2 + x / 2) :
    1 / 2 + k * x ∉ n73d_L x c := by
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  rcases hc with rfl | rfl <;> simp at him
  all_goals
    have : ((k : ℝ) - n - 1 / 2) * x.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have : (2 * k - 2 * n - 1 : ℤ) = 0 := by
        have : (2 : ℝ) * k - 2 * n - 1 = 0 := by linarith
        exact_mod_cast this
      omega
    · exact hx.ne h1

/-- `±Q^{1/2} ∉ Q^ℤ`. -/
lemma n73d_sqrt_ne_zpow {Q r : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hr : r ^ 2 = Q) (k : ℤ) :
    r ≠ Q ^ k := by
  intro h
  have h2 : Q ^ (2 * k) = Q ^ (1 : ℤ) := by
    rw [zpow_mul', zpow_two, ← h, ← sq, hr, zpow_one]
  have hn := congrArg norm h2
  simp only [norm_zpow] at hn
  have h0 : 0 < ‖Q‖ := norm_pos_iff.2 hQ0
  have := (zpow_right_strictAnti₀ h0 hQ).injective hn
  omega

lemma n73d_zChoose2_neg (k : ℤ) : zChoose2 (-k) = zTri k := by
  unfold zChoose2 zTri; congr 1; ring

/-- **Observation L1** (v80): for `Im x < 0`, a line admissible for the strip `0` at `c₀ = 0`
and every `k ∈ ℤ`, with `a = ½ + kx`:
`Ψ°_k = c_a·J(a/b) − c_a·I((a−1)/b)·G₁ + c_a·P⁻¹·I(a/b)·G₂ = F°(−q^k)
  = −(−1)ᵏQ^{k(k+1)/2}·Ψ̂_k/(2(−Q;Q)∞)`,
`F° = ½(f_{Q^{1/2}} + f_{−Q^{1/2}})` (sums of `(E_{Q,1})`), `−q^k = −Q^{−k}`.
Scope: `Q^{1/2} = e^{−πix}`; `G = (G₁, G₂) = n20_G (−P)` (`½𝔱V₋ + ½WV₊` at the nome `−P`);
`c_a = n27_ca`, `J = n39_J` along the given line, `I = n33_FI`; `Ψ̂_k = n26_t75_PsiHat`;
`k(k+1)/2 = zTri k`. Proved for all `k`, as in the text (not only `k = −3, …, 4`).
[formalises: v80 Observation L1] -/
theorem n73d_observationL1 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) (k : ℤ) :
    n27_ca x (1 / 2 + k * x) * n39_J δ h₀ x 0 ((1 / 2 + k * x) / z9_b x) -
        n27_ca x (1 / 2 + k * x) * n33_FI x ((1 / 2 + k * x - 1) / z9_b x) *
          (n20_G (-n73e_P x)).1 +
        n27_ca x (1 / 2 + k * x) * (n73e_P x)⁻¹ * n33_FI x ((1 / 2 + k * x) / z9_b x) *
          (n20_G (-n73e_P x)).2 =
      (n20_g (n73e_Q x) 1 (cexp (-(π * I * x))) (-n73e_Q x ^ (-k)) +
        n20_g (n73e_Q x) 1 (-cexp (-(π * I * x))) (-n73e_Q x ^ (-k))) / 2 ∧
    (n20_g (n73e_Q x) 1 (cexp (-(π * I * x))) (-n73e_Q x ^ (-k)) +
        n20_g (n73e_Q x) 1 (-cexp (-(π * I * x))) (-n73e_Q x ^ (-k))) / 2 =
      -(-1) ^ k * n73e_Q x ^ zTri k * n26_t75_PsiHat (n73e_Q x) k /
        (2 * qPochhammerInf (-n73e_Q x) (n73e_Q x)) := by
  have hx0 := n27_x_ne_zero hx
  have hQ0 := n73d_eQ_ne x
  have hQ := n73d_norm_Q hx
  have hP0 := n73e_P_ne (x := x)
  have hP2 := n73d_norm_P2 hx
  have hP : ‖n73e_P x‖ < 1 := by
    rw [norm_pow] at hP2; nlinarith [norm_nonneg (n73e_P x)]
  have hr : cexp (-(π * I * x)) ^ 2 = n73e_Q x := by
    rw [← Complex.exp_nat_mul, n73e_Q]; congr 1; push_cast; ring
  have hr' : (-cexp (-(π * I * x))) ^ 2 = n73e_Q x := by rw [neg_sq, hr]
  have hr0 : cexp (-(π * I * x)) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_, ?_⟩
  · have e1 : cexp (2 * π * I * (-x / 2)) = cexp (-(π * I * x)) := by congr 1; ring
    have e2 : cexp (2 * π * I * (-x / 2 + 1 / 2)) = -cexp (-(π * I * x)) := by
      rw [show 2 * π * I * (-x / 2 + 1 / 2) = -(π * I * x) + π * I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring
    have e3 : cexp (2 * π * I * (-x / 2) / x) = -1 := by
      rw [show 2 * π * I * (-x / 2) / x = -(π * I) by field_simp, Complex.exp_neg,
        Complex.exp_pi_mul_I]; norm_num
    have e4 : cexp (2 * π * I * (-x / 2 + 1 / 2) / x) = -n73e_P x := by
      rw [n73e_P, show 2 * π * I * (-x / 2 + 1 / 2) / x = π * I / x + -(π * I) by
        field_simp; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    have h82 := (n73d_theorem82 hx ha).2 (1 / 2 + k * x)
      (n73d_lat_notMem hx k (Or.inr (by ring))) (n73d_lat_notMem hx k (Or.inl (by ring)))
    rw [n73d_Phi0_ca (n33_lower_slit hx), n73d_T_lat hx0, e1, e2, e3, e4, n73d_z_lat] at h82
    beta_reduce at h82
    have h80 := (n20_theorem80 (t := -n73e_P x) (neg_ne_zero.2 hP0)
      (by rwa [norm_neg])).2.2.1
    rw [neg_sq] at h80
    have g1 := congrArg Prod.fst h80
    have g2 := congrArg Prod.snd h80
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at g1 g2
    rw [h82, g1, g2]
    ring_nf
  · have hb := fun μ (hμr : μ ^ 2 = n73e_Q x) (hμ0 : μ ≠ 0) ↦
      (n26_theorem77_b hQ0 hQ hμ0 (n73d_sqrt_ne_zpow hQ0 hQ hμr)).1 (-k)
    have b1 := hb _ hr hr0
    have b2 := hb _ hr' (neg_ne_zero.2 hr0)
    have hz : -n73e_Q x ^ (-k) ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ hQ0)
    rw [n26_t77_f_eq hQ0 hQ hr0 hz] at b1
    rw [n26_t77_f_eq hQ0 hQ (neg_ne_zero.2 hr0) hz] at b2
    rw [b1, b2, n26_t75_PsiHat, (n26_theorem75_b hQ0 hQ hr).2, n26_t77_Psi14_eq, neg_neg,
      t5_neg_one_zpow, n73d_zChoose2_neg]
    ring

end MockTheta.N73
