# addendum v269 (the growing integral at an angle, completed for 0.05 ≤ a ≤ 0.99 and 0 ≤ arg x ≤ 60°: contours for two windows of angles at small a, and the contour of v267 up to a = 0.99; the three-term law of F(z; q) inside the disc for these z)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Okay complete it"; read as: close the gaps left by v267 and v268 inside 0 ≤ arg x ≤ 60°, that is the second idea, windows of angles, for a < 0.30; the upper end a > 0.95 came out with the existing certificate and is included).

**Searched first**: as for v267 and v268, the same evening. Related: v267 (Lemma P362, Theorem 299, Corollary 134), v268 (Lemma P363, Theorem 300, Corollary 135; its §4 states the idea carried out here), v266 (Lemma P361 (ii), of which the window lemma below is the general form; Observation M110), v265 Corollaries 132, 133.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v268/check_v268.py`, run by `psi_star/v269/check_v269.py`, `run_log_check_v269.txt`, 4 checks, all pass, 50 seconds). Own code, except check 1, which reruns the certificates.

Read:
- **Lemma P364 (a)**: α + β = cos((ε′ + ε″)/2 − ε)/cos((ε″ − ε′)/2) ≥ 1, and H_τ − H_τ(w₀) = E_ε/cos ε.
- **(b), the window certificate** (`certify_window.py`, a diff against `certify_contour2.py`): both inequalities are tested after multiplication by e^{−iε′}, e^{−iε″}, an exact rotation of the enclosure. The conditions R > 0, cos ε″·η\* > c and cos ε″·μ ≥ c, which the two ray arguments need, are checked.
- **(c)**: `certify_high.py` runs v267's functions, read in the check of v267, on boxes of width 0.0025.
- **Theorem 301**: the sign carried from 15°, where Theorem 300 applies, through the two windows that share 30°.
- **Corollary 136**: arctan(a/γ) < ε + 40° < min(ε + 45°, 85°) on K₁.

**No gap found.**

Tested:
1. `certify_window.py` and `certify_high.py` rerun at 128 bits: CERTIFIED.
2. (b): `windows.json` sampled at 251 values of a, Im(e^{−iε}D)/min(d², d) at 13 angles in each window, not only at its ends: min 0.4465 ([15°, 30°]) and 0.1822 ([30°, 60°]). (c): `high.json` at 401 values of a: min Im D/min(d², d) = 0.0628, max Re D/min(d², d) = −0.407.
3. Theorem 301 with my own Faddeev function, G by quadrature: (G/T_grow − 1)/t converges to one complex number for all angles, over all three kinds of contour. At a = 0.08: 8° (v268), 25° (window 1), 50° (window 2), spread 5·10⁻⁴. At a = 0.18: 12°, 28°, 55°, spread 8·10⁻⁴. At a = 0.975: 15°, 40°, 58°, value 0.184 + 0.002i, spread 6·10⁻⁴. At 15° the contour of v268 and the first window contour give the same G (2·10⁻⁷).

Scripts and outputs: `psi_star/v269/certify_window.py` (2 s), `run_log_certify_window.txt`, `windows.json`; `certify_high.py` (seconds), `run_log_certify_high.txt`, `high.json`; `check_theorem3.py` (4 numerical checks, all pass, 14 s), `run_log_check.txt`.

## 0. Summary

Notation of v267. E_ε(w) = Re(i·e^{−iε}·D(w)) = −Im(e^{−iε}·D(w)) is the height at the angle ε relative to the saddle.

1. **Lemma P364 (proved; (b), (c) given the certificates).**
   - (a) *Windows.* If Im(e^{−iε′}·D) ≥ c·m and Im(e^{−iε″}·D) ≥ c·m at a point (m ≥ 0, 0 ≤ ε′ < ε″ ≤ 90°), then E_ε ≤ −c·m for every ε′ ≤ ε ≤ ε″. For ε′ = 0, ε″ = 90° this is Lemma P361 (ii).
   - (b) For 0.05 ≤ a ≤ 0.30 and each of the two windows [15°, 30°] and [30°, 60°] there is a contour of the shape of v268 (with the ray of zeros of the angle ε″) on which both inequalities of (a) hold with c = 0.05 and m = min(d², d).
   - (c) For 0.95 ≤ a ≤ 0.99 the contour of v267 (Lemma P362) has the properties stated there.
2. **Theorem 301 (proved, given Lemma P364 and Theorems 299, 300).** Uniformly for **0.05 ≤ a ≤ 0.99 and 0 ≤ arg x ≤ 60°**, as x → 0: **G = T_grow·(1 + O(|x|)).**
3. **Corollary 136 (proved, given Theorem 301 and v265 Corollary 132): F inside the disc.** For 0.05 ≤ a ≤ 0.99 and ε₀ ≤ arg x ≤ 60° (any ε₀ > 0), uniformly:

   **F(z; q) = T_grow·(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|),**

   with S = T_ker·(1 + O(|x|)) where arg x ≥ arctan(a/γ) − 40°, and S = p·T·T_ker·(1 + O(|x|)) where arg x ≤ arctan(a/γ) − 40°. This is the law of Observation M109 (v264), now proved on this range; M109 itself reaches a = 0.03 and 85°.
4. **Numerical checks (verified).** Smallest margins on the sampled window contours: 0.446 for [15°, 30°] and 0.182 for [30°, 60°] (both at a = 0.05, on the ray); for a ≥ 0.95: 0.063 (the rate η\* = 2π(1 − a) of the real axis). |G/T_grow − 1| between 0.18·|t| and 0.23·|t| at twenty points, the same at |x| = 1/40 and 1/80.
5. **What is left of the marker "the z-family at an angle inside the disc"**: a < 0.05 (the passage next to iπ closes as the volume tends to 0), a > 0.99 (the rate on the real axis tends to 0; the right-hand ray would have to go below the axis), and 60° < arg x < 90° (the bounds of v19 Lemma B stop at 60°).

## 1. The window lemma and the contours

**Lemma P364 (a) (proved).** Proof. For ε′ ≤ ε ≤ ε″: e^{−iε} = α·e^{−iε′} + β·e^{−iε″} with α = sin(ε″ − ε)/sin(ε″ − ε′) ≥ 0, β = sin(ε − ε′)/sin(ε″ − ε′) ≥ 0, and α + β = cos((ε′ + ε″)/2 − ε)/cos((ε″ − ε′)/2) ≥ 1. So Im(e^{−iε}·D) ≥ (α + β)·c·m ≥ c·m. ∎

Consequences used below: H_τ(w) − H_τ(w₀) = E_ε/cos ε ≤ −c·m (condition (L1)); at the saddle the admissible directions s are those with ε″ < arg(V″(w₀)·s²) < 180° + ε′, a sector of opening (180° − (ε″ − ε′))/2.

**Lemma P364 (b) (proved, given the certificate `certify_window.py`).** For a in a box of width 0.01 and a window [ε′, ε″], C_a is the contour of v268 §1 with e = i·e^{iε″}: left ray | ray of zeros from the height η_L down to Y = iπ + 0.15·e | Y → X = iπ + 0.04·e^{190°·i} | X → M(a) = w₀ + s₂d | core w₀ + s·d, −0.25 ≤ s ≤ s₂ | K(a) = w₀ − 0.25·d → R | real axis from R, with d the direction from w₀ (middle of the box) to X in all 50 boxes (`windows.json`). For 0.05 ≤ a ≤ 0.30 and both windows: *(Stress test 23b, 24 Dec 2026, a documentation gap without consequence: for a ≥ 0.25 the certificate data `windows.json` cap s₂ at 0.3, while the contour of v268 §1 has s₂ = half the distance to X (0.3016 … 0.3198 there). The independent rebuild certifies both versions.)*

- (i) Im(e^{−iε′}·D) and Im(e^{−iε″}·D) are ≥ 0.05·min(d², d) on C_a;
- (ii) the geometric facts of Lemma P363 (ii) with ε_m = ε″.

Proof. The certificate of Lemma P363 with the two inequalities of the window in place of Im D ≥ c·m, Re D ≤ 0: on the core Im(e^{−iε}·d²·V″) ≥ 0.1 for ε = ε′, ε″; on the segments the same mean value enclosures, tested after multiplication by e^{−iε′} and e^{−iε″}. The infinite rays: on the real axis d/dr Im(e^{−iε}D) = cos ε·η\* + sin ε·(r + log(1 + e^r)) ≥ cos ε″·η\* ≥ 0.05 for r ≥ R > 0; on the left ray d/dr Im(e^{−iε}D) = cos ε·Im V′ − sin ε·Re V′ ≤ −cos ε″·μ ≤ −0.05 (Im V′ ≤ −μ, Re V′ > 0 as in Lemma P362; the script checks cos ε″·μ ≥ 0.05 and cos ε″·η\* > 0.05). So the inequalities at the first points of the rays, which the script certifies in the form ≥ 0.05·d, extend along them. ∎

**Lemma P364 (c) (proved, given the certificate `certify_high.py`).** The statements of Lemma P362 hold for 0.95 ≤ a ≤ 0.99, with "|s| ≥ 0.09 on both sides" in (iii) (at a = 0.99 the line reaches the real axis at s = −0.10).

Proof. `certify_high.py` runs the functions of `psi_star/v267/certify_contour.py` unchanged on 16 boxes of width 0.0025 (with boxes of width 0.01 the enclosures of the geometry were too wide there). The line reaches the real axis at points R ≥ −0.391, above log(1/φ) = −0.481, and η\* ≥ 2π·0.01 = 0.063 ≥ 0.05, so the argument for the real axis in Lemma P362 applies. ∎

## 2. The theorem

**Theorem 301 (proved, given Lemma P364, Theorems 299 and 300, and the lemmas named in v267 §2).** There are x₁ > 0 and C such that |G/T_grow − 1| ≤ C·|x| for 0 < |x| ≤ x₁ and

- (a) 0.05 ≤ a ≤ 0.30, 15° ≤ arg x ≤ 60°;
- (b) 0.95 ≤ a ≤ 0.99, 0 ≤ arg x ≤ 60°.

With Theorem 299 (0.30 ≤ a ≤ 0.95) and Theorem 300 (0.05 ≤ a ≤ 0.30, arg x ≤ ε₁(a), ε₁ ≥ 15°): the bound holds for all 0.05 ≤ a ≤ 0.99 and 0 ≤ arg x ≤ 60°.

Proof. (b) is the proof of Theorem 299 word for word, with Lemma P364 (c). (a): for each window the proof of Theorem 300 with (L1) from Lemma P364 (a), (b); the pieces above the height π are outside the wedge of ε″, hence of every ε ≤ ε″. Lemma L gives G = ±T_grow·(1 + O(|x|)) with a sign that is constant on the window (both roots are continuous in ε, v267 §2). At the left end of the first window, ε = 15°, Theorem 300 applies for every a in [0.05, 0.30] and gives the sign +; the second window begins at 30°, the right end of the first. ∎

**Corollary 136 (proved, given Theorem 301 and v265 Corollary 132).** The statement of §0 item 3.

Proof. On [0.05, 0.99], arctan(a/γ) lies between 24.4° and 83.7°. The set K₁ of pairs (a, ε) with ε₀ ≤ ε ≤ 60° and ε ≥ arctan(a/γ) − 40° is compact, and on it arctan(a/γ) < min(ε + 45°, 85°): part (1) of Corollary 132 gives F = G·(1 + δ₁) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|). The set K₂ with ε ≤ arctan(a/γ) − 40° is compact, and on it arctan(a/γ) > ε: part (2) gives the same with p·T·K·(1 + δ₂). In both K = T_ker·(1 + O(t)), the δ are exponentially small, and G = T_grow·(1 + O(|x|)) by Theorem 301. ∎

## 3. Numerical checks (verified; `check_theorem3.py`, 14 s)

1. The window contours sampled (three values of a per box): the smallest value of Im(e^{−iε}D)/min(d², d) at the ends of the windows is 0.446 for [15°, 30°] and 0.182 for [30°, 60°] (a = 0.05, on the ray); at seven angles inside each window it is not smaller, as Lemma P364 (a) says.
2. The contours for 0.95 ≤ a ≤ 0.99 sampled: Im D/min(d², d) ≥ 0.063, Re D/min(d², d) ≤ −0.406.
3. G by quadrature over the contours against T_grow:

   | a, arg x | 0.05, 20° | 0.05, 45° | 0.05, 60° | 0.12, 35° | 0.20, 55° | 0.28, 60° | 0.97, 10° | 0.97, 60° | 0.99, 30° | 0.99, 60° |
   |---|---|---|---|---|---|---|---|---|---|---|
   | \|G/T_grow − 1\|/\|t\| at 1/40 | 0.185 | 0.186 | 0.187 | 0.192 | 0.208 | 0.231 | 0.184 | 0.186 | 0.185 | 0.186 |
   | at 1/80 | 0.185 | 0.186 | 0.186 | 0.192 | 0.206 | 0.228 | 0.183 | 0.185 | 0.184 | 0.185 |

   (At a = 0.05, 60°, |x| = 1/80 the size of T_grow is 5·10⁻⁵¹; the relative statement still holds.)
4. With the constant 0.5 the window certificate refuses the box [0.05, 0.06] of the window [30°, 60°], as it must.

## 4. Open

- **a < 0.05 and a > 0.99**, and a statement uniform up to z = 1 (for a → 1 compare v263, which has the real direction for every a). *(22 Dec 2026: for the growing integral a ≤ 1 is done in v270, Theorem 302; for F near z = 1 see Corollary 137 there.)*
- **60° < arg x < 90°**: needs bounds for Φ_b beyond v19 Lemma B.
- In the whole chain v265 to v269 the angle ε₀ > 0 in the law of F is fixed; the passage arg x → 0, where the dual series stop being small, is the subject of v256 to v263 at arg x = 0 only.
- The z-family draft v10 has no section on these results (v264 to v269).
