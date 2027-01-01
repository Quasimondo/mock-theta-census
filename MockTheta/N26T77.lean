module

public import MockTheta.N26T77Defs
public import MockTheta.N26T77P48
import Mathlib.Tactic

/-!
# Theorem 77 (v79): the `q`-Borel sums `f_μ` of the divergent series of the other half

Notation of `MockTheta.N26T77Defs` (base `Q`, `0 < |Q| < 1`, a direction `μ ∉ Q^ℤ`): `θ₁`,
`φ_∞`, `H_μ`, `f_μ(z) = z⁻¹H_μ(1/z)` (`n26_t77_theta`, `n26_t77_phi`, `n26_t77_H`,
`n26_t77_f`); `z_i = −Qⁱ`; `Ψ_i`, `ν_i`, `Υ_i` and the map `Ψ* ↦ G` of Theorem 76 (a) of v78
(`MockTheta.T5.cPsi`, `MockTheta.V76C.cnu`, `MockTheta.V76C.cUps`, `MockTheta.T5.PsiStar`);
`m`, `j`, `T`, `ψ` of v64, v77 (`n14_m`, `n14_j`, `n14_T`, `n14_psi`).

* `n26_theorem77_a`: `f_μ` is meromorphic on `ℂ ∖ {0}` with at most simple poles on
  `−μ⁻¹Q^ℤ`, and `f_μ(z) = 1 + (z/Q)·f_μ(z/Q) + (z/Q²)·f_μ(z/Q²)`;
* `n26_theorem77_b`: `f_μ(z_i) = G_i` for `Ψ* = Ψ − m(1, Q, μ)·ν`, and the generating function
  of `Ψ*` in its three closed forms;
* `n26_theorem77_c`: both expansions of Theorem 76, the constant `c·T(−μ)²`, the zeros of the
  generating function;
* `n26_theorem77`: the whole theorem.

`f_μ` is the sum `g_ν` of v81 at `s = 1` (`MockTheta.N20T78`). (a) is obtained from Theorem 78
of v81 in Lean (the proof of v79 with a parameter `s`). In (b) the lattice values come from
Theorem 79 of v82 in Lean (`MockTheta.N20T79`: through
`g_ν(z) = −Σ_j […]·m(−Qʲ/z, Q, −νz)/(z(−s; Q)∞)` and the shifts of `m` in `x`, not through
Kronecker's formula as in v79); the generating function of `Ψ` and `ν` is Theorem 74 (a) of v77
and Theorem 72 (a) of v76, as in the text, and its other forms are Lemma P48 (ii)
(`MockTheta.N26T77P48`). (c) is Theorem 76 (b)–(d) of v78 (`MockTheta.T5078`,
`MockTheta.T5078d`) and (b).
-/

@[expose] public section

namespace MockTheta.N26

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.N23 MockTheta.T5

variable {Q μ : ℂ}

/-! ### (a) -/

/-- **Theorem 77 (a)** (v79): for `μ ∉ Q^ℤ` the `q`-Borel sum `f_μ` is meromorphic on `ℂ ∖ {0}`,
with at most simple poles on `−μ⁻¹Q^ℤ`, and `f_μ(z) = 1 + (z/Q)·f_μ(z/Q) + (z/Q²)·f_μ(z/Q²)`.

Scope: `Q, μ ∈ ℂ`, `0 < |Q| < 1`, `μ ≠ 0`. `f_μ(z) = z⁻¹H_μ(1/z)` is `n26_t77_f`, with
`H_μ(x) = Σ_{n∈ℤ} φ_∞(μQ^{−n})/θ₁(μQ^{−n}/x)` (`n26_t77_H`), `θ₁(x) = Σ_n Q^{n(n−1)/2}xⁿ`
(`n26_t77_theta`; `= j(−x; Q)`, `n26_t77_hasSum_theta`) and `φ_∞` defined by its partial
fractions (`n26_t77_phi`). The first two clauses say that these are the objects of the text:
`Σ_n h_n Q^{n(n−1)/2}ξⁿ = φ_∞(ξ)` for `|ξ| < |Q|` (`h_n` is `MockTheta.T5.cH`), and the series
of `H_μ(x)` converges absolutely for every `x ≠ 0` (where `θ₁(μ/x) = 0` all its terms are `0`
by Lean's convention for division by zero, and the value of `n26_t77_f` at a pole is junk).
Then: `MeromorphicOn` on `ℂ ∖ {0}`; at every `z₀ ≠ 0`: `f_μ` is analytic at `z₀` if
`z₀ ∉ −μ⁻¹Q^ℤ`, and in every case `f_μ(z) = g(z)/(z − z₀)` on a punctured neighbourhood of `z₀`
with `g` analytic at `z₀`, so the order of `f_μ` at `z₀` is at least `−1` ("at most simple
poles"); the equation for `z ≠ 0`, `z ∉ −μ⁻¹Q^ℤ`. Proved from Theorem 78 of v81 at `s = 1`
(`MockTheta.N20T78`).
[formalises: v79 Theorem 77 (a)] -/
theorem n26_theorem77_a (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    (∀ ξ : ℂ, ‖ξ‖ < ‖Q‖ →
      HasSum (fun n : ℕ ↦ cH Q n * Q ^ n.choose 2 * ξ ^ n) (n26_t77_phi Q ξ)) ∧
    (∀ x : ℂ, x ≠ 0 → Summable fun n : ℤ ↦
      ‖n26_t77_phi Q (μ * Q ^ (-n)) / n26_t77_theta Q (μ * Q ^ (-n) / x)‖) ∧
    MeromorphicOn (n26_t77_f Q μ) {0}ᶜ ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 →
      ((∀ k : ℤ, z₀ ≠ -(μ⁻¹ * Q ^ k)) → AnalyticAt ℂ (n26_t77_f Q μ) z₀) ∧
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
        ∀ᶠ z in 𝓝[≠] z₀, n26_t77_f Q μ z = g z / (z - z₀)) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n26_t77_f Q μ) z₀) ∧
    ∀ z : ℂ, z ≠ 0 → (∀ k : ℤ, z ≠ -(μ⁻¹ * Q ^ k)) →
      n26_t77_f Q μ z =
        1 + z / Q * n26_t77_f Q μ (z / Q) + z / Q ^ 2 * n26_t77_f Q μ (z / Q ^ 2) := by
  refine ⟨fun ξ hξ ↦ n26_t77_hasSum_phi hQ0 hQ hξ,
    fun x hx ↦ n26_t77_summable_norm_H hQ0 hQ hμ0 hμ hx,
    fun z₀ hz₀ ↦ (n26_t77_order hQ0 hQ hμ0 hμ hz₀).2.1, fun z₀ hz₀ ↦ ?_, fun z hz hzk ↦ ?_⟩
  · obtain ⟨hg, -, ho⟩ := n26_t77_order hQ0 hQ hμ0 hμ hz₀
    exact ⟨fun h ↦ n26_t77_analyticAt_f hQ0 hQ hμ0 hμ hz₀ (n26_t77_theta_ne hQ0 hQ hμ0 hz₀ h),
      hg, ho⟩
  · have h := n20_g_feq hQ0 hQ (n20_Pinf_ne_zero hQ (n26_t77_one_add_ne hQ)) hμ0 hμ hz
      (n26_t77_theta_ne hQ0 hQ hμ0 hz hzk)
    rw [one_mul] at h
    rw [n26_t77_f_eq hQ0 hQ hμ0 hz, n26_t77_f_eq hQ0 hQ hμ0 (div_ne_zero hz hQ0),
      n26_t77_f_eq hQ0 hQ hμ0 (div_ne_zero hz (pow_ne_zero 2 hQ0))]
    exact h

/-! ### (b) -/

/-- The lattice values: `f_μ(z_i) = −(−1)ⁱQ^{i(i−1)/2}·Ψ*_{−i}/(2(−Q; Q)∞)` with
`Ψ* = Ψ − m(1, Q, μ)·ν`, in the form of Theorem 76 (a) of v78 (`a = −m(1, Q, μ)`, `b = 0`). -/
theorem n26_t77_lattice (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k)
    (i : ℤ) :
    n26_t77_f Q μ (-Q ^ i) = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + -n14_m 1 Q μ * MockTheta.V76C.cnu Q (-i) +
        0 * MockTheta.V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q) := by
  have h := (n20_g_lattice hQ0 hQ (n20_Pinf_ne_zero hQ (n26_t77_one_add_ne hQ)) hμ0 hμ (-i)).2
  have e : zTri (-i) = zChoose2 i := by
    have := n20_zChoose2_neg (-i)
    rw [neg_neg] at this
    exact this.symm
  rw [neg_neg, n26_t77_Psi_eq, n26_t77_nu_eq, n26_t77_qinf_neg_one hQ, t5_neg_one_zpow, e] at h
  rw [n26_t77_f_eq hQ0 hQ hμ0 (neg_ne_zero.mpr (zpow_ne_zero _ hQ0)), h]
  ring

/-- The generating function of `Ψ* = Ψ − m(1, Q, μ)·ν` in the annulus `|Q| < |z| < 1`. -/
theorem n26_t77_hasSum_gen (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (μ : ℂ) {z : ℂ} (hQz : ‖Q‖ < ‖z‖)
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℤ ↦ z ^ n * Q ^ zChoose2 n *
        (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n))
      (qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ)) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hQz)
  obtain ⟨h1, -, h1e⟩ := n14_theorem74_a hQ0 hQ hQz hz
  rw [h1e] at h1
  have h2 := ((MockTheta.V76C.theorem72_a_gen hQ0 hQ hz0).2).mul_left (n14_m 1 Q μ)
  rw [n14_ctheta_eq hQ0 hQ hz0] at h2
  convert h1.sub h2 using 1
  · funext n
    rw [n26_t77_Psi14_eq]
    ring
  · change _ = _ - appellLerch 1 Q μ * (_ * jTheta Q (-z))
    ring

/-- **Theorem 77 (b)** (v79): on the lattice `z_i = −Qⁱ`, `f_μ(z_i) = G_i` for
`Ψ* = Ψ − m(1, Q, μ)·ν` (the map `Ψ* ↦ G` of Theorem 76 (a) of v78). Equivalently, for
`|Q| < |z| < 1`,
`Σ_n zⁿQ^{n(n−1)/2}Ψ*_n = E(z)·[m(1, Q, −z) − m(1, Q, μ)] = E(z)·c·[T(−μ)² − T(z)²]
  = μ·(Q/z; Q)∞·J₁³·j(−zμ)·j(−z/μ)/(j(−z)·j(μ)²)`,
with `E(z) = (Q/z; Q)∞·j(−z)`, `c = J₁³/(4ψ²)`, `T(z) = j(z)/j(−z)`.

Scope: `Q, μ ∈ ℂ`, `0 < |Q| < 1`, `μ ≠ 0`; `f_μ` is `n26_t77_f`. The lattice values in the three
forms of Theorem 76 (a) of v78: `f_μ(z_i) = −(−1)ⁱQ^{i(i−1)/2}·Ψ*_{−i}/(2(−Q; Q)∞)` with
`Ψ* = Ψ + a·ν + b·Υ`, `a = −m(1, Q, μ)`, `b = 0` (the hypothesis of
`MockTheta.T5.theorem76_c`, `theorem76_d` in exactly that shape); `Ψ*_n =
−2(−Q; Q)∞(−1)ⁿQ^{−n(n+1)/2}f_μ(z_{−n})` (`MockTheta.T5.PsiStar`) equals `Ψ_n − m(1, Q, μ)ν_n`;
and `i ↦ f_μ(z_i)` solves (R). `Ψ_i`, `ν_i`, `Υ_i` are `MockTheta.T5.cPsi`,
`MockTheta.V76C.cnu`, `MockTheta.V76C.cUps`; `m` is `n14_m`, `j(x) = j(x; Q)` is `n14_j`, `T`
is `n14_T`, `ψ` is `n14_psi`; the sum over `ℤ` is a `HasSum`. "Equivalently" is covered by
proving both statements. The lattice values are obtained from Theorem 79 of v82 at `s = 1`
(`MockTheta.N20T79`: through `g_ν(z) = −Σ_j […]·m(−Qʲ/z, Q, −νz)/(z(−s; Q)∞)` and the shifts of
`m`, not through Kronecker's formula of Lemma P48 (i)); the generating function from Theorem
74 (a) of v77 and Theorem 72 (a) of v76 as in the text, its other forms from Lemma P48 (ii).
[formalises: v79 Theorem 77 (b)] -/
theorem n26_theorem77_b (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    (∀ i : ℤ, n26_t77_f Q μ (-Q ^ i) = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + -n14_m 1 Q μ * MockTheta.V76C.cnu Q (-i) +
        0 * MockTheta.V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) ∧
    (∀ n : ℤ, PsiStar Q (fun i ↦ n26_t77_f Q μ (-Q ^ i)) n =
      cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n) ∧
    (∀ i : ℤ, n26_t77_f Q μ (-Q ^ (i + 2)) + Q ^ (i + 1) * n26_t77_f Q μ (-Q ^ (i + 1)) +
      Q ^ i * n26_t77_f Q μ (-Q ^ i) = 1) ∧
    ∀ z : ℂ, ‖Q‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun n : ℤ ↦ z ^ n * Q ^ zChoose2 n *
          (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n))
        (qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ)) ∧
      qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) =
        qPochhammerInf (Q / z) Q * n14_j (-z) Q * (qPochhammerInf Q Q ^ 3 /
          (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2)) ∧
      qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) =
        μ * qPochhammerInf (Q / z) Q * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q *
          n14_j (-(z / μ)) Q / (n14_j (-z) Q * n14_j μ Q ^ 2) := by
  have hG := n26_t77_lattice hQ0 hQ hμ0 hμ
  refine ⟨hG, fun n ↦ ?_, ?_, fun z hQz hz ↦ ?_⟩
  · refine t5_PsiStar_eq hQ0 hQ _ (fun n ↦ cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n)
      (fun i ↦ ?_) n
    rw [hG i]
    ring
  · exact ((theorem76_a hQ0 hQ).2.2.2.2 fun i ↦ n26_t77_f Q μ (-Q ^ i)).mpr
      ⟨-n14_m 1 Q μ, 0, hG⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hQz)
    have hnz : ∀ k : ℤ, z ≠ -Q ^ k := fun k h ↦
      n14_neg_ne_zpow hQ0 hQ hQz hz k (by rw [h, neg_neg])
    obtain ⟨e1, e2⟩ := n26_t77_P48_ii hQ0 hQ hz0 hnz hμ0 hμ
    have hj : n14_j (-z) Q ≠ 0 :=
      jTheta_ne_zero hQ0 hQ (neg_ne_zero.mpr hz0) (n14_neg_ne_zpow hQ0 hQ hQz hz)
    refine ⟨n26_t77_hasSum_gen hQ0 hQ μ hQz hz, by rw [e1], ?_⟩
    rw [e2]
    field_simp

/-! ### (c) -/

/-- `T(−1/μ)² = T(−μ)²`. -/
theorem n26_t77_T_inv (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    n14_T Q (-μ⁻¹) ^ 2 = n14_T Q (-μ) ^ 2 := by
  have hj := jTheta_ne_zero hQ0 hQ hμ0 hμ
  have h1 : jTheta Q (-μ⁻¹) = jTheta Q (-μ) / μ := by
    rw [← inv_neg, jTheta_inv hQ (neg_ne_zero.mpr hμ0)]
    field_simp
  have h2 : jTheta Q μ⁻¹ = -(jTheta Q μ / μ) := jTheta_inv hQ hμ0
  simp only [n14_T, n14_j, neg_neg]
  rw [h1, h2]
  field_simp

/-- **Theorem 77 (c)** (v79): so `f_μ` has both expansions of Theorem 76 of v78 (`b = 0`), and
its constant in the sense of v77, v78 is `c·T(−μ)²`. The generating function vanishes at
`z = −μ` and `z = −1/μ`.

Scope: `Q, μ ∈ ℂ`, `0 < |Q| < 1`, `μ ≠ 0`. With `G_i = f_μ(z_i)`, `z_i = −Qⁱ` (by
`n26_theorem77_b` the solution of (R) with `a = −m(1, Q, μ)`, `b = 0`):

* the expansion of `F` at `z → 0`, `f_μ(z_i) = Σ_{n<N} c_n z_iⁿ + O(|Q|^{Ni})` (`i → +∞`), and
  of the other half at `z → ∞`, `z_{−I}f_μ(z_{−I}) = Σ_{n<N} h_n z_{−I}^{−n} + O(|Q|^{NI})`
  (`I → +∞`), for every `N`, with explicit constants for all `i, I ∈ ℕ` as in
  `MockTheta.T5.theorem76_b`, `theorem76_c` (`c_n`, `h_n` are `MockTheta.T5.cF`, `cH`);
* in addition (Theorem 76 (d), which the proof in v79 cites):
  `(f_μ(−1), f_μ(−1/Q)) = X_a·U₊ + Y·U₋` with `X_a = 𝒮/(Q²; Q²)∞ + ½m(1, Q, μ)(Q; Q²)²∞`,
  `Y = (−Q; Q)∞(½ + Λ)` (`cSS`, `cLam`, `cUp`, `cUm` of `MockTheta.T5078d`);
* the constant: in the sense of v77 (Theorem 75 (b)) and v78 (§1 Remark 3, Proposition V) it is
  the number `C` in `Σ_n zⁿQ^{n(n−1)/2}Ψ*_n = E(z)·[C − c·T(z)²]`, and `C = 𝔪 + a` for
  `Ψ* = Ψ + a·ν`; here `𝔪 − m(1, Q, μ) = c·T(−μ)²` (`𝔪 = m(1, Q, −1)`, `n14_frakm`) and the
  generating function is `E(z)·[c·T(−μ)² − c·T(z)²]` for `|Q| < |z| < 1`;
* the zeros: each of the three closed forms of the generating function in `n26_theorem77_b`
  (which agree for all `z ∉ −Q^ℤ`, `n26_t77_P48_ii`) is `0` at `z = −μ` and at `z = −1/μ`; and
  the series itself has the sum `0` at `z = −μ` if `|Q| < |μ| < 1`, at `z = −1/μ` if
  `|Q| < |1/μ| < 1` (the points need not lie in the annulus of convergence).

`c = J₁³/(4ψ²)`, `E(z) = (Q/z; Q)∞·j(−z)`, `T(z) = j(z)/j(−z)` (`n14_T`).
[formalises: v79 Theorem 77 (c)] -/
theorem n26_theorem77_c (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    ((∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ, ‖n26_t77_f Q μ (-Q ^ (i : ℤ)) -
        ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * n26_t77_f Q μ (-Q ^ (-(I : ℤ))) -
        ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ∧
    (n26_t77_f Q μ (-1), n26_t77_f Q μ (-Q⁻¹)) =
      (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) +
        n14_m 1 Q μ / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) • cUp Q +
      (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q)) • cUm Q ∧
    n14_frakm Q - n14_m 1 Q μ =
      qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q (-μ) ^ 2 ∧
    (∀ z : ℂ, ‖Q‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun n : ℤ ↦ z ^ n * Q ^ zChoose2 n *
          (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n))
        (qPochhammerInf (Q / z) Q * n14_j (-z) Q *
          (qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q (-μ) ^ 2 -
            qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q z ^ 2))) ∧
    (∀ z : ℂ, z = -μ ∨ z = -μ⁻¹ →
      qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) = 0 ∧
      qPochhammerInf (Q / z) Q * n14_j (-z) Q * (qPochhammerInf Q Q ^ 3 /
        (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2)) = 0 ∧
      μ * qPochhammerInf (Q / z) Q * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q *
        n14_j (-(z / μ)) Q / (n14_j (-z) Q * n14_j μ Q ^ 2) = 0) ∧
    (‖Q‖ < ‖μ‖ → ‖μ‖ < 1 → HasSum (fun n : ℤ ↦ (-μ) ^ n * Q ^ zChoose2 n *
      (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n)) 0) ∧
    (‖Q‖ < ‖μ⁻¹‖ → ‖μ⁻¹‖ < 1 → HasSum (fun n : ℤ ↦ (-μ⁻¹) ^ n * Q ^ zChoose2 n *
      (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n)) 0) := by
  have hG := n26_t77_lattice hQ0 hQ hμ0 hμ
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := theorem76_d hQ0 hQ (-n14_m 1 Q μ) 0
    (fun i ↦ n26_t77_f Q μ (-Q ^ i)) hG
  have hb2 := (n14_theorem74_b hQ0 hQ).2 (-μ) (neg_ne_zero.mpr hμ0)
    fun k h ↦ hμ k (neg_injective h)
  rw [neg_neg] at hb2
  have hinv : n14_m 1 Q μ⁻¹ = n14_m 1 Q μ := by
    have h := appellLerch_inv hQ0 hQ (one_ne_zero (α := ℂ)) hμ0
    rwa [inv_one, one_mul] at h
  have hzero : ∀ z : ℂ, z = -μ ∨ z = -μ⁻¹ →
      qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) = 0 := by
    rintro z (rfl | rfl)
    · rw [neg_neg, sub_self, mul_zero]
    · rw [neg_neg, hinv, sub_self, mul_zero]
  refine ⟨⟨h1, h2.mpr rfl⟩, ?_, ?_, fun z hQz hz ↦ ?_, fun z hzz ↦ ⟨hzero z hzz, ?_, ?_⟩,
    fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have h := h3 rfl
    simp only [zpow_zero, zpow_neg_one] at h
    rw [h]
    congr 2
    ring
  · change n14_m 1 Q (-1) - n14_m 1 Q μ = _
    rw [hb2]
    ring
  · obtain ⟨h, e, -⟩ := (n26_theorem77_b hQ0 hQ hμ0 hμ).2.2.2 z hQz hz
    rw [e] at h
    convert h using 2
    ring
  · rcases hzz with rfl | rfl
    · rw [sub_self, mul_zero, mul_zero]
    · rw [n26_t77_T_inv hQ0 hQ hμ0 hμ, sub_self, mul_zero, mul_zero]
  · have e : n14_j (-(z * μ)) Q * n14_j (-(z / μ)) Q = 0 := by
      rcases hzz with rfl | rfl
      · rw [show -(-μ / μ) = 1 by field_simp]
        change _ * jTheta Q 1 = 0
        rw [jTheta_one hQ, mul_zero]
      · rw [show -(-μ⁻¹ * μ) = 1 by field_simp]
        change jTheta Q 1 * _ = 0
        rw [jTheta_one hQ, zero_mul]
    rw [mul_assoc (μ * qPochhammerInf (Q / z) Q * qPochhammerInf Q Q ^ 3), e, mul_zero,
      zero_div]
  · have h := n26_t77_hasSum_gen hQ0 hQ μ (z := -μ) (by rwa [norm_neg]) (by rwa [norm_neg])
    rwa [hzero (-μ) (Or.inl rfl)] at h
  · have h := n26_t77_hasSum_gen hQ0 hQ μ (z := -μ⁻¹) (by rwa [norm_neg]) (by rwa [norm_neg])
    rwa [hzero (-μ⁻¹) (Or.inr rfl)] at h

/-! ### The whole theorem -/

/-- **Theorem 77** (v79). For `μ ∉ Q^ℤ`:
(a) `f_μ` is meromorphic on `ℂ ∖ {0}`, with at most simple poles on `−μ⁻¹Q^ℤ`, and
`f_μ(z) = 1 + (z/Q)·f_μ(z/Q) + (z/Q²)·f_μ(z/Q²)`.
(b) On the lattice, `f_μ(z_i) = G_i` for `Ψ* = Ψ − m(1, Q, μ)·ν` (`z_i = −Qⁱ`; the map
`Ψ* ↦ G` of Theorem 76 (a) of v78). Equivalently, for `|Q| < |z| < 1`,
`Σ_n zⁿQ^{n(n−1)/2}Ψ*_n = E(z)·[m(1, Q, −z) − m(1, Q, μ)] = E(z)·c·[T(−μ)² − T(z)²]
  = μ·(Q/z; Q)∞·J₁³·j(−zμ)·j(−z/μ)/(j(−z)·j(μ)²)`.
(c) So `f_μ` has both expansions of Theorem 76 (`b = 0`), and its constant in the sense of v77,
v78 is `c·T(−μ)²`. The generating function vanishes at `z = −μ` and `z = −1/μ`.
(`c = J₁³/(4ψ²)`, `E(z) = (Q/z; Q)∞·j(−z)`, `T(z) = j(z)/j(−z)`.)

Scope: `Q, μ ∈ ℂ`, `0 < |Q| < 1`, `μ ≠ 0`; the conjunction of `n26_theorem77_a`,
`n26_theorem77_b`, `n26_theorem77_c`, with their scopes. In short: `f_μ` is `n26_t77_f` (the
sum over `ℤ` of `φ_∞(μQ^{−n})/θ₁(μQ^{−n}/x)`, `φ_∞` by its partial fractions; the first two
clauses identify `φ_∞` with `Σ_n h_n Q^{n(n−1)/2}ξⁿ` for `|ξ| < |Q|` and give the absolute
convergence); (a) is `MeromorphicOn`, analyticity off `−μ⁻¹Q^ℤ`, the local form
`g(z)/(z − z₀)` with `g` analytic (order `≥ −1`) at every `z₀ ≠ 0`, and the equation off the
poles; (b) gives the lattice values in the shape of Theorem 76 (a) with `a = −m(1, Q, μ)`,
`b = 0`, the equality `Ψ* = Ψ − m(1, Q, μ)ν` for `MockTheta.T5.PsiStar`, (R), and the generating
function as a `HasSum` with its three closed forms; (c) gives the two expansions with explicit
constants (as in `MockTheta.T5.theorem76_b`, `theorem76_c`), the frame components of
`(f_μ(−1), f_μ(−1/Q))` (Theorem 76 (d)), the constant `𝔪 − m(1, Q, μ) = c·T(−μ)²` in
`E(z)·[C − c·T(z)²]`, and the zeros at `z = −μ`, `−1/μ` of the three closed forms and (when
the point lies in the annulus) of the series. No hypotheses beyond the addendum's.
[formalises: v79 Theorem 77] -/
theorem n26_theorem77 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    ((∀ ξ : ℂ, ‖ξ‖ < ‖Q‖ →
        HasSum (fun n : ℕ ↦ cH Q n * Q ^ n.choose 2 * ξ ^ n) (n26_t77_phi Q ξ)) ∧
      (∀ x : ℂ, x ≠ 0 → Summable fun n : ℤ ↦
        ‖n26_t77_phi Q (μ * Q ^ (-n)) / n26_t77_theta Q (μ * Q ^ (-n) / x)‖) ∧
      MeromorphicOn (n26_t77_f Q μ) {0}ᶜ ∧
      (∀ z₀ : ℂ, z₀ ≠ 0 →
        ((∀ k : ℤ, z₀ ≠ -(μ⁻¹ * Q ^ k)) → AnalyticAt ℂ (n26_t77_f Q μ) z₀) ∧
        (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
          ∀ᶠ z in 𝓝[≠] z₀, n26_t77_f Q μ z = g z / (z - z₀)) ∧
        ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n26_t77_f Q μ) z₀) ∧
      ∀ z : ℂ, z ≠ 0 → (∀ k : ℤ, z ≠ -(μ⁻¹ * Q ^ k)) →
        n26_t77_f Q μ z =
          1 + z / Q * n26_t77_f Q μ (z / Q) + z / Q ^ 2 * n26_t77_f Q μ (z / Q ^ 2)) ∧
    ((∀ i : ℤ, n26_t77_f Q μ (-Q ^ i) = -(-1) ^ i * Q ^ zChoose2 i *
        (cPsi Q (-i) + -n14_m 1 Q μ * MockTheta.V76C.cnu Q (-i) +
          0 * MockTheta.V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) ∧
      (∀ n : ℤ, PsiStar Q (fun i ↦ n26_t77_f Q μ (-Q ^ i)) n =
        cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n) ∧
      (∀ i : ℤ, n26_t77_f Q μ (-Q ^ (i + 2)) + Q ^ (i + 1) * n26_t77_f Q μ (-Q ^ (i + 1)) +
        Q ^ i * n26_t77_f Q μ (-Q ^ i) = 1) ∧
      ∀ z : ℂ, ‖Q‖ < ‖z‖ → ‖z‖ < 1 →
        HasSum (fun n : ℤ ↦ z ^ n * Q ^ zChoose2 n *
            (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n))
          (qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ)) ∧
        qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) =
          qPochhammerInf (Q / z) Q * n14_j (-z) Q * (qPochhammerInf Q Q ^ 3 /
            (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2)) ∧
        qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) =
          μ * qPochhammerInf (Q / z) Q * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q *
            n14_j (-(z / μ)) Q / (n14_j (-z) Q * n14_j μ Q ^ 2)) ∧
    (((∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ, ‖n26_t77_f Q μ (-Q ^ (i : ℤ)) -
          ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * n26_t77_f Q μ (-Q ^ (-(I : ℤ))) -
          ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ∧
      (n26_t77_f Q μ (-1), n26_t77_f Q μ (-Q⁻¹)) =
        (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) +
          n14_m 1 Q μ / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) • cUp Q +
        (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q)) • cUm Q ∧
      n14_frakm Q - n14_m 1 Q μ =
        qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q (-μ) ^ 2 ∧
      (∀ z : ℂ, ‖Q‖ < ‖z‖ → ‖z‖ < 1 →
        HasSum (fun n : ℤ ↦ z ^ n * Q ^ zChoose2 n *
            (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n))
          (qPochhammerInf (Q / z) Q * n14_j (-z) Q *
            (qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q (-μ) ^ 2 -
              qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * n14_T Q z ^ 2))) ∧
      (∀ z : ℂ, z = -μ ∨ z = -μ⁻¹ →
        qPochhammerInf (Q / z) Q * n14_j (-z) Q * (n14_m 1 Q (-z) - n14_m 1 Q μ) = 0 ∧
        qPochhammerInf (Q / z) Q * n14_j (-z) Q * (qPochhammerInf Q Q ^ 3 /
          (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2)) = 0 ∧
        μ * qPochhammerInf (Q / z) Q * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q *
          n14_j (-(z / μ)) Q / (n14_j (-z) Q * n14_j μ Q ^ 2) = 0) ∧
      (‖Q‖ < ‖μ‖ → ‖μ‖ < 1 → HasSum (fun n : ℤ ↦ (-μ) ^ n * Q ^ zChoose2 n *
        (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n)) 0) ∧
      (‖Q‖ < ‖μ⁻¹‖ → ‖μ⁻¹‖ < 1 → HasSum (fun n : ℤ ↦ (-μ⁻¹) ^ n * Q ^ zChoose2 n *
        (cPsi Q n - n14_m 1 Q μ * MockTheta.V76C.cnu Q n)) 0)) :=
  ⟨n26_theorem77_a hQ0 hQ hμ0 hμ, n26_theorem77_b hQ0 hQ hμ0 hμ,
    n26_theorem77_c hQ0 hQ hμ0 hμ⟩

end MockTheta.N26
