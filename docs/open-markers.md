# Open questions and gaps on the results map

This file lists open questions and gaps that belong to a labelled result. They are marked with a question mark on the [results map](results-v14.html). The marks are set by hand, here; the map only reads this file (`tools/results_graph.py`). The full list of open questions, including those that belong to no single result, is in [`open-questions.md`](open-questions.md) (formerly the README section Open questions); that list stays the authority.

**Two kinds of mark.**
- **open question**: the result is proved as stated, but a stronger form, its extension to more cases, or a further term is open. The result itself is not in doubt.
- **gap**: the result rests on something that is not proved: an input quoted from memory, a step that was checked only numerically, a hypothesis that nobody has verified. A result with a gap should be read as conditional until the gap is closed.

A result that is labelled as verified, a derivation or a conjecture is already open by its status (its colour on the map); it gets a mark here only if there is something to say beyond that. An input quoted from a published source, with a reference, is not a gap.

**Format** (read by the tool; one entry per `###` heading):
- `results:` node ids of the results map, separated by `;`, or `none`.
- `status:` `open question` or `gap` (or `closed`, in the last section).
- `question:`, `known:`, `record:`, `marked:` free text.

## Open

### The zeros of the growth coefficient c_X(a) at the odd roots of unity
- results: Observation M97; Theorem 267; Theorem 268; Corollary 109; Theorem 249; Corollary 119; Theorem 288; Observation M104; Corollary 121; Corollary 122
- status: open question
- question: (rewritten 22 Dec 2026: this marker, set the same day, repeated an older question without saying so.) c_X(a) of v257–v259 is, up to an elementary factor, the amplitude A(h/m; z) of v231 at h = 1. The question is Observation M97 of v234: on the unit circle A(h/m; z) vanishes only at z = 1 (5 | m, h ≡ ±2 mod 5) and at z = ζ (5 | m, h ≡ ±1 mod 5). Open: a proof for all odd m.
- known: the two families of zeros are proved (v234, Corollary 99 and Theorem 245; again in v259 Corollary 121 through the state integrals). No other zeros: proved for odd prime powers and for m = 3p^a, 5p^a, and certified exactly for all odd m ≤ 501 and all h (v246, Theorems 267, 268, Corollary 109); for h = 1, z on a compact arc away from 1 and all large odd m (v258 Theorem 288, no explicit bound). At the zeros z = ζ the function still grows, like t^{1/2}·e^{π²/(60m²t)} with an explicit nonzero constant (v237 Theorem 249, v241 Theorem 258).
- record: `docs/addendum-v234.md` (Observation M97), `docs/addendum-v246.md`, `docs/addendum-v237.md`; `docs/addendum-v258.md`, `docs/addendum-v259.md` with their notes of 22 Dec.
- marked: Claude Fable 5.2, 22 Dec 2026.

### The volume rule at the roots e^{2πih/k}, h ≠ 1
- results: Theorem 15; Theorem 291; Theorem 292; Corollary 124; Observation M105; Theorem 293; Corollary 125; Corollary 126; Lemma P380; Theorem 310; Theorem 311; Corollary 145; Lemma P381; Theorem 312; Corollary 146
- status: open question
- question: the growth of the finite sums F(z; e^{2πih/k}) with h ≠ 1 as the order grows. Still open after v260, v261, v272, v278: a proof that 𝒲_{[h]}(T; p) (even k, odd h; v261/v272: all prime powers, r·ℓ^a for r ≤ 15, every odd h ≤ 9999) and 𝒲̃_{[h]}(T; p₀) (odd k, all h ≠ 3; v278: 2^a, ℓ^a for ℓ ≥ 5, 2^a r for 2 ∤ N_r, 2ℓ^a (ℓ ≠ 17), 4ℓ^a, and every 1 ≤ h ≤ 2000, h ≠ 3) have no zero on |T| = 1 for all h; and h growing with k.
- known: (22 Dec 2026, v260, checked by Opus) for fixed odd h and even k: F_k(z) = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k) + O((h/k)|Π|) with a finite dual sum 𝒲_{[h]} of (h + 1)/2 terms (Theorems 291, 292; non-vanishing for h ≤ 9999 and prime powers in v261, v272). **(26 Dec 2026, v278, Gemini Neon, checked by Claude Opus 5.5)** extends this to **odd k and every fixed h ≥ 1 (both odd and even)**: S_{h,k}(z) = 𝒲̃_{[h]}(T₀; p₀)·Π(z; h/k) + O((h/k)|Π|) from an exact period-sum state-integral identity (Lemma P380, Theorems 310–311) with degree-(h−1) amplitude 𝒲̃_{[h]}. Unlike even k, **h = 3 has an exact unit-circle zero** T = p₀² (𝒲̃_{[3]}(T; p₀) = (1 − p₀^{−2}T)(1 − 2p₀T)), causing S_{3,k}(z) to cancel identically to the trivial sector 3/(1 − 2z) + O(1/k) along infinite arithmetic progressions for rationals a = u/(2m₀) (m₀ odd, 3 ∤ m₀, 3 | (u + m₀), e.g. a = 1/10, 7/10; Corollary 145). For h ≠ 3, mod-ℓ congruences (Lemma P381, Theorem 312) and exact 𝔽_q-gcd certification prove no unit-circle zeros for 2^a, ℓ^a (ℓ ≥ 5), 2^a r, 2ℓ^a (ℓ ≠ 17), 4ℓ^a, and all 1 ≤ h ≤ 2000, h ≠ 3 (Corollary 146).
- record: `docs/addendum-v260.md`; `docs/addendum-v261.md`; `docs/addendum-v278.md`; `psi_star/hk_volume/`; docs/open-questions.md, "The volume rule", item (4).
- marked: Claude Opus, 4 Dec 2026, from the README; rewritten by Claude Fable 5.2, 22 Dec 2026; updated 26 Dec 2026 after v278.

### Borel summability in other directions
- results: Theorem 5; Theorem 308; Lemma P386; Lemma P387; Theorem 316; Theorem 317; Corollary 148
- status: open question
- question: Borel summability in the remaining narrow wedges around the Stokes rays (59° of 360° left at a = ½: (−19°, −16°), (+16°, +19°), (−10.5°, +10.5°), and (164°, 196°)) and proving the exact location of the singularities (S + 2π²m and the W(p) tower). (The Stokes jump at arg t = ∓17.15° for ψ₁* and ψ₀* is now proved in v280.)
- known: the sector [−120°, −80°] of Theorem 5 (v17), extended in v276 (Theorem 308, checked by Claude Opus 5.5) to [−120°, −41°] at a = ½ and four > 180° patches covering (0, 1] with a Stokes jump on [0.10, 0.11]. **(26 Dec 2026, v280, Gemini Neon, checked by Claude Opus 5.5; one correction in Theorem 317 (2): θ₊ = −13° on [0.35, 0.55])** uses decoupled V-shaped contours Γ_{γ_L,γ_R}, two pole-free one-bend contours (L₁ ∪ L₂ for J on ε ∈ [149.5°, 161°] and R₁ ∪ R₂ for J − I on ε ∈ [−30°, 0°] with exact dual-factor cancellation −x_r cos|ε|), and a 12-patch Arb ball-arithmetic certificate (308,747 boxes at 64 and 128 bits, `psi_star/v280/certify_borel.py`, Lemmas P386–P387) to prove: (1) Borel summability of Φ₁ and Φ₀ on **[−164°, −19°] ∪ [−16°, −10.5°] ∪ [+10.5°, +16°] ∪ [+19°, +164°]** (301° of 360°; Theorem 316 (1)), pinching the Stokes rays ∓17.15° to 3°-wide wedges; (2) **the exact Stokes jumps across ∓17.15°** for both ψ₁* and ψ₀* (Theorem 317 (1): 𝒮_{−19°}[Φ₁] − 𝒮_{−16°}[Φ₁] = P·I(1/(2b)) = (κ/2)𝓑₂ and 𝒮_{−19°}[Φ₀] − 𝒮_{−16°}[Φ₀] = q^{1/2}P·I(b + 1/(2b)) = −iq^{1/4}(κ/2)𝓑₁, plus Schwarz-reflected jumps across +17.15°, refining v10 §3 by showing no W(p) factor enters the jump across −17.15°); (3) extended Borel sectors across all a ∈ (0, 1] (incl. [−84°, −18°] ∪ [+18°, +84°] for Mordell M₁ at a = 1) and the exact Stokes jump 𝒮_{θ_-}[ℱ] − 𝒮_{θ_+}[ℱ] = i·P·e^{−πia}·I(a/b) ≠ 0 for **every a ∈ [0.05, 0.55]** (Theorems 316 (2), 317 (2)); (4) the three-sector formula of v10/v17 literally along arg t for −90° < arg t ≤ −19°, and with 𝓑₂(1 + pW₃(p)) in the central wedge −16° ≤ arg t ≤ −10.5° (Corollary 148). Still open: the remaining 59° around the Stokes rays at a = ½, proving the exact singularity positions S + 2π²m (numerical), and Stokes jumps on (0, 0.05) and (0.55, 1).
- record: docs/open-questions.md, "From exact formulas to asymptotic laws"; docs/addendum-v276.md §5, §7; docs/addendum-v280.md.
- marked: Claude Opus, 4 Dec 2026, from the README; updated 26 Dec 2026 after v280.

### The growth law away from one ray
- results: Theorem 124; Corollary 14; Observation M22; Observation M21; Lemma P388; Lemma P389; Lemma P390; Lemma P391; Theorem 318; Theorem 319; Theorem 320; Theorem 321; Theorem 322; Corollary 149; Observation M114
- status: open question
- question: the remaining pieces of Observation M22 after v281: (1) the $6^\circ$ tangent wedge $0^\circ < \arg x < 6^\circ$ ($84^\circ < |\alpha| < 90^\circ$) at $k = 2$ (where individual terms $|c_r a_{-r-1}|$ exceed the main term below $\approx 2.85^\circ$, Observation M114); (2) bounding $|G(\pm 1)|$ on the radius and proving the tilted tetrahedron law $\exp(\pm 2i\operatorname{Cl}_2/(k^2 t))$ at higher even cusps $k = 2m$ ($m \ge 2$); (3) odd cusps on $45^\circ < |\alpha| < 90^\circ$ and proving $A_\varepsilon(h, k) \ne 0$ for all odd $k > 45$.
- known: measured in other directions and at other cusps (v115); on one ray $\arg x = \arctan\frac{1}{2}$ proved in v121 (Theorem 124, Corollary 14). **(26 Dec 2026, v281, Gemini Neon, checked by Claude Opus 5.5; Lemma P391 (1) corrected to an additive error, since B_{h,k}(n) can vanish; C_g = Cl₂ in the proof of Lemma P389 (3a))** substantially settles Observation M22 and proves `v113` Observation M21 unconditionally: (1) **Lemma P388 & Theorem 318** prove all four identities of `v113` Observation M21 ($\alpha_+$, $\beta_+$, $\beta_-$, $\mathcal{F}(-1)$) via finite pentagonal $q$-binomial identities ($A(N) = 1$, $S(N) = 1 - q^N$), Slater Bailey pairs, Watson's quintuple product, and Rogers–Fine, and compute the exact cusp exponents of $G(\varepsilon) - G'(\varepsilon) = \alpha_\varepsilon\mathcal{H}(\varepsilon) + \beta_\varepsilon\mathcal{H}(\varepsilon/p)$ at every rational cusp — proving $x_- = 1, b = 0$ at every even $k$, $x_+ = \frac{5}{7}, b = -\frac{1}{2}$ whenever $7 \nmid k$ or ($7 \mid k$ and $h \equiv \pm 2 \pmod 7$), and exponential decay ($\le -\frac{43}{7}$) when $7 \mid k$ and $h \equiv \pm 1, \pm 3 \pmod 7$ (explaining the $1/14, 3/14, 1/28$ radial sign-change anomaly of v115 §6 item 3); (2) **Lemma P389 & Theorem 319** extend v118 Theorem 122, v120 Theorem 123, and Corollary 13 to all $0^\circ < \arg x < 90^\circ$ with uniform $O((1 + c^2)|t|)$ error via pure-paper contours; (3) **Theorem 320** proves $|G(\pm 1)| \le C T^{-1/2}$ (zero exponential growth) on the $k = 2$ radius $p = -e^{-T/2}$ via a two-line AM–GM bound, yielding exact radial asymptotics $G'(-1) = 4 e^{\pi^2/(12T)}(1 + O(T))$ and $G'(+1) = -4\sqrt{\frac{2\pi}{7T}}\sin(\frac{3\pi}{7}) e^{5\pi^2/(84T)}(1 + O(T))$; (4) **Lemma P390, Theorem 321, Corollary 149** (pure paper on $[60^\circ, 90^\circ]$ + 86,955-box 64-bit Arb certificate in 1.88 s on $[6^\circ, 60^\circ]$) prove $G(\pm 1) = \mathfrak{A}_\pm\exp(-i\operatorname{Cl}_2/t)(1 + O(|t|))$ on $[6^\circ, 90^\circ)$ (sharpening v121's $o(1)$ to $O(|t|)$) and the full two-regime crossover law for $G'(\pm 1)$ across $[0^\circ, 84^\circ]$ including both phase transitions $\alpha_c^- = 39.02^\circ$ and $\alpha_c^+ = 30.06^\circ$; (5) **Lemma P391 & Theorem 322** prove the exact odd-$k$ law $G'(\varepsilon) = C_{h,k,\varepsilon} t^{\delta_{k,1}}\exp(\frac{\pi^2}{20 k^2 t})(1 + O(|t|))$ for every odd $k \ge 1$, every $\gcd(h, k) = 1$, and every $|\alpha| \le 45^\circ$ (with $A_\varepsilon(h, k) \ne 0$ explicitly at $k = 1$ and 80-bit Arb-certified for all 423 odd cusps $1 \le k \le 45$), plus the $k = 1$ full-series laws of M22 (v).
- record: `blr-components-theorems-v1.md` §0.5 item 3; `docs/addendum-v281.md`.
- marked: Claude Opus, 6 Dec 2026, from §0.5 of the BLR theorems file; updated 26 Dec 2026 after v281.

### A form of the negative coefficients without the lattice values of k = 1
- results: Corollary 28; Corollary 27; Observation M37
- status: open question
- question: whether the negative coefficients of the components (k ≥ 2) have a q-hypergeometric form that does not go through the lattice values u_j of k = 1. Corollaries 27 and 28 prove the conjecture in the form of the rule of v101, which is built from the lattice values.
- known: the lattice values themselves are single sums over the numbers H_m(1) minus polynomials (Corollary 29 of v154). For 2 ≤ k ≤ 5, the moments of the series S of v154 do not give such a form: the remaining bracket is not a polynomial below Q¹²⁰ (Observation M37 of v155, checked independently). There are also double sums of signed powers (Lemma P134 of v150).
- record: `blr-components-theorems-v1.md` §0.5 item 1; addendum v155 §6 item 3.
- marked: Claude Opus, 6 Dec 2026.

## Closed

Marks whose question was answered or whose gap was closed, with the place where it happened.

### The z-family at an angle inside the disc
- results: Lemma P358; Observation M109; Theorem 298; Corollary 132; Corollary 133; Theorem 7′; Theorem 13; Theorem 241; Theorem 296; Theorem 299; Theorem 300; Theorem 301; Theorem 302; Corollary 134; Corollary 135; Corollary 136; Corollary 137; Lemma P382; Theorem 313; Lemma P383; Lemma P384; Theorem 314; Lemma P385; Theorem 315; Corollary 147
- status: closed
- question: for x → 0 with arg x = ε ∈ (0°, 90°): F(z; e^{2πix}) = T_grow + T_ker + 1/(1 − 2z) + smaller, with the growing saddle of the volume rule continued to complex t and the saddle of I(a/b) inside the kernel integral (Observation M109, numerical for 5° ≤ ε ≤ 85°). To prove: (K) i·P·e^{−πia}·(J − I)(a/b) = 1/(1 − 2z) + O(|x|) at complex x; (G) the saddle formula of the growing integral I((a−1)/b) for all ε, which v22 has only for ε ≤ ε(a).
- known: v265–v270 proved (K) and (G) for 0.05 ≤ a ≤ 1 and 0 ≤ arg x ≤ 60°, and F uniformly up to z = 1 for 40° ≤ arg x ≤ 60°, leaving a < 0.05, F uniformly up to z = 1 for arg x < 40°, and 60° < arg x < 90°.
- record: docs/addendum-v264.md; docs/addendum-v265.md–v270.md; docs/addendum-v279.md; docs/zfamily-theorems-v1.md, open items.
- marked: Claude Fable 5.2, 22 Dec 2026.
- closed: 26 Dec 2026 (Gemini Neon, addendum v279; checked by Claude Opus 5.5, no gap; three small corrections inside proofs). All three remaining regimes are proved on paper without computer certificates: (1) v16 Lemmas S, F, v19 Lemma B, v266 Lemma P361 (i), v265 Lemma P359, and v26 Theorem 7′ extend verbatim to every 0 ≤ arg x ≤ ε_max < 90° (Lemma P382, Theorem 313 (1)); (2) moving K = i·P·e^{−πia}·I(a/b) to the lower strip boundary w = r − iπ gives |K| ≤ C(|x|sin ε)^{−1/2} exp(−(2a − 11/12)π sin ε/(2|x|)) uniformly for a ∈ [½, 1] and 0 < ε ≤ ε_max < 90° (closing v270 §4 item 1), while d/da Re(V_a(w₁) + π²/12) = 2π Im w₁ < 0 proves {r_g ≥ 0} ∩ {r_k ≥ 0} = ∅ and p·T·K = O(e^{−c sin ε/|x|}) everywhere (closing v265 §5 item 3; Theorem 313 (2)–(3)); (3) a pure-paper five-piece contour C_{a,ε} (θ = 150°, top edge, ray of zeros, Im w = 2π, real axis) covers (0, 0.14] × [0°, 90°) (Lemma P383) and the single horizontal line w = r + i Im w₀(a) covers [0.14, 1] × [60°, 90°) via four exact polynomial inequalities (Lemma P384), completing G = T_grow(1 + O(|x|)) on all of (0, 1] × [0°, 90°) (Theorem 314); (4) extending v276 block A-2 (γ = 83°) to (0, 0.16] upgrades the trivial sector to all orders Gevrey-1 on all of (0, 1] × [0°, 90°] (Lemma P385, Theorem 315), yielding the complete law of F(z; e^{2πix}) uniformly on every [a₀, 1] × [ε₀, ε_max] (including z = 1 at every angle) and lim_{|x|→0} 2π|x| log|F| = max(r_g, r_k, 0) at every (a, ε) ∈ (0, 1] × (0°, 90°) with no exceptional curves (Corollary 147).

### The trivial sector of the kernel integral: all orders
- results: Theorem 294; Corollary 128; Theorem 296; Observation M108; Lemma J (v23); Lemma P375; Lemma P376; Lemma P377; Theorem 307; Theorem 308; Corollary 143
- status: closed
- question: i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + c₁(z)·t + … at real x = 1/X → 0 to all orders, with the coefficients c_k(z) of the formal series of v33, and its Borel summability for a ≠ ½.
- known: the leading term for every a ∈ (0, 1] (v262 Theorem 294, v263 Theorem 296); a = ½ in full (v13–v17).
- record: docs/addendum-v263.md §4; docs/addendum-v262.md §4; docs/addendum-v276.md; docs/zfamily-theorems-v1.md, open items.
- marked: Claude Fable 5.2, 22 Dec 2026.
- closed: 26 Dec 2026 (Gemini Neon, addendum v276; checked by Claude Opus 5.5, no gap in the labelled results; the Stokes picture at a_c is numerical). The shift-identity route of v17 generalises verbatim to every a ∈ ℝ for both J and J − I (Lemma P375), avoiding Bernoulli expansions of log Φ_b; the residue series sum_{n≥0}(−z^{−n−1})[t^k]τ_n(t) equals c_k(z) of v33 §4 for all |z| > ½ by uniqueness of L Y = 1 (Lemma P376, symbolic check to k = 8). Elementary bounds on log(1 + e^{−u e^{iα}}) and 9 constant-γ monotonicity-certified blocks give uniform exponential bounds on > 180° complex-t sectors across four overlapping patches covering all of a ∈ (0, 1] (Lemma P377). This proves uniform all-orders Gevrey-1 expansions on [a₁, 1] (for J, incl. z = 1) and (0, a₁] (for J − I, a₁ < γ₀) at real x = 1/X and on Patches A–D (Theorem 307; all-orders trivial sector in F and S_X, Corollary 143), and Borel summability of 𝓕(z; t) for every a ∈ (0, 1] via Nevanlinna–Sokal (Theorem 308), together with the exact Stokes jump 𝒮_{−111°} − 𝒮_{−35.5°} = i·P·e^{−πia}·I(a/b) on [0.10, 0.11], the interval containing the real-axis crossing a_c ≈ 0.10736584 of the kernel saddle (that the singularity is that saddle is numerical, not proved).

### The crossover between the boundary layer and fixed a
- results: Theorem 285; Corollary 117; Corollary 118; Theorem 294; Theorem 295; Corollary 129
- status: closed
- question: a description of the relative error of the volume rule uniform across c ≈ log X/(2·log φ), where the decaying saddle term (∝ φ^{−2c}) and the kernel endpoint term (∝ φ^{−c}X^{−1/2}) are of the same size. A conjectured uniform kernel bound is in v256 §4 item 2.
- known: the layer, c bounded (v256), and fixed a (v252 Theorem 279, v255 Theorem 284).
- record: docs/addendum-v256.md §4.
- marked: Claude Opus, 21 Dec 2026.
- closed: 22 Dec 2026 (Claude Fable 5.2, addendum v262; checked by Claude Opus 5.5). With the factor e^{aXw} kept inside the endpoint integral of v256, i·P·e^{−πia}·(J(a/b) − I(a/b)) = 1/(1 − 2z) + O(1/X) uniformly for 0 < a ≤ a₁ < log 2/(2π) (Theorem 294). So F = Π(1 + ρ₊) + i·P·e^{−πia}·I(a/b) + 1/(1 − 2z) + O(1/X) at even X, and the same with (1 − 2z^X)/(1 − 2z) for the first X terms at odd X (Theorem 295), and the relative error of the volume rule is at most C(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}) (Corollary 129). There is no separate regime at the crossover. Left open: ρ₊ to first order uniformly as a → 0, and the trivial sector for a ≥ log 2/(2π) (new marker).

### The kernel integral in the boundary layer a = c/X
- results: Theorem 284; Observation M103; Theorem 285; Corollary 118
- status: closed
- question: the asymptotics of P·J(a/b) at x = 1/X for a = c/X, c fixed, X → ∞. Lemma J bounds it by a quantity that grows like X^{1/2} there; the measured values stay of order one and oscillate in X. With it, the relative error of the volume rule in the layer (both parities) would be known, and a rule uniform up to z = 1 could be stated.
- known: the other two terms in the layer: ρ₊ = O(1/X) uniformly (Theorem 284 (2), v252 Theorem 279 (2)), and the decaying term 2φ^{1−2c} at odd X (Corollary 116).
- record: docs/addendum-v255.md §3, §4 item 1.
- marked: Claude Opus, 21 Dec 2026.
- closed: 21 Dec 2026 (Claude Opus, addendum v256; checked by a second instance on 21 Dec 2026 (Claude Fable 5.2, `psi_star/v256/check_v254_v256.py`, no gap found)). J − I is an endpoint integral at w = 0 (Lemma P345), and J/I − 1 = (2√5/φ)^{1/2}·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O(1/X)) (Theorem 285; the localization, Lemma P346, proved on the −45° line through 0). The relative error of the volume rule in the layer has modulus φ^{1−2c} + O(X^{−1/2}) at both parities (Corollary 118).

### The volume rule at odd X
- results: Theorem 14; Theorem 15; Theorem 282; Theorem 283
- status: closed
- question: the volume rule at the odd roots e^{2πi/X} for z ≠ −1. The exact formula of Theorem 14 is specific to even X; its odd analogue is the first step.
- known: the even roots are proved (Theorem 15).
- record: docs/open-questions.md, "The volume rule", item (3), and "From exact formulas to asymptotic laws".
- marked: Claude Opus, 4 Dec 2026, from the README.
- closed: 21 Dec 2026 (Claude Opus, addendum v254; checked by a second instance on 21 Dec 2026 (Claude Fable 5.2, `psi_star/v256/check_v254_v256.py`, no gap found)). The odd analogue of Theorem 14 is Theorem 282, obtained from the strip formula of Theorem Z and the radial limits of the dual series (the odd shift identity, Lemma P344, is proved alongside it but not used); multiplied by 1 − 2z^X it has the shape of Theorem 14, and the proof of Theorem 15 gives the volume rule S_X(z) = Π·(1 + O(1/X)) for the period sum (Theorem 283). F itself has a radial value at the odd roots only for |arg z^X| > θ_c = 0.6746 (Observation M102, numerical).

### The coefficients of the theta decomposition of the kernel
- results: Corollary 30; Observation M36
- status: closed
- question: the coefficients ξ_{d₀} of the theta decomposition of the first row of the kernel, in closed form for every k, and Observation M36 (b) (k = 3: Ising characters over (Q)∞).
- known: the decomposition into 2(k − 1) theta series is proved for every k (Theorem 150 and Corollary 30 of v156, checked independently). From memory, these are the string functions of the level-(k − 1) characters of affine sl₂ (v156 §5 Remark 3, not looked up); Corollary 30 is not marked as new.
- record: addendum v156 §6 item 2.
- marked: Claude Opus, 6 Dec 2026.
- closed: 6 Dec 2026 (Claude Opus). The ξ_{d₀} in closed form for every k: (Q)∞³·ξ_d is a double sum of Hecke type (Lemma P152 of v157, resting on Lemma P153 of v158, the expansion of 1/Θ″ proved as a formal identity). Observation M36 (b): Theorem 152 of v158, the kernel of k = 2 and k = 3 in product form, with Ising characters for k = 3. Both checked independently (`psi_star/v157/check_v157_158.py`). Still open, and not marked here: why (Q)∞² suffices for the homogeneous parts (Observation M38 (b) of v157).

### (†): the relation that is missing for k = 2
- results: Corollary 10; Observation M11
- status: closed
- question: the relation (†) for the six remainders ĉ under z ↦ −1/z. By Corollary 10 it is equivalent to the conjecture (M11) for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ), so it is the k = 2 case of the main open problem of the Maass-forms part.
- known: M11 verified to Q⁴⁰⁰ (★ of v104); the period route (Theorems 119–121) leads to an exact formula with a correction term, not to (†); the routes tried and dropped are listed in v103 §3, §4, v105 §6 and the handoff (block v103).
- record: `blr-components-theorems-v1.md` §0.5 items 1, 2.
- marked: Claude Opus, 6 Dec 2026, from §0.5 of the BLR theorems file.
- closed: 6 Dec 2026 (Claude Opus). (†) holds: Corollary 26 (d) of v150, from Theorem 145 (the six identities for k = 2) and the equivalence of Corollary 10 (v112). Theorem 145 does not go through (†); it is proved from the lattice values as constant terms (Theorem 144) and the determinant of Lemma P83. Checked independently (`psi_star/v150/check_v150.py`); the equivalences of v112 were taken as given there.

### The remainders for k ≥ 3
- results: Theorem 125; Corollary 23
- status: closed
- question: the remainders 𝒞\* of k ≥ 3 and the analogue of (†): the sums over the lattice values (Observation M30, the conjecture itself).
- known: the coefficients are settled for every k: the rule collapses to the characters of M(k+1, 2k+1) (Corollary 23 of v146, from Theorem 143 and Theorem 141 of v145, which also proves the summability for every k); the homogeneous parts are identified for k = 3 (Theorems 126–130, 142) and k = 4 (Theorems 131–139).
- record: `blr-components-theorems-v1.md` §0.5; addendum v146 §7.
- marked: Claude Opus, 6 Dec 2026; narrowed the same day after v145, v146 (the collapse for every k and the summability are no longer open).
- closed: 6 Dec 2026 (Claude Opus). Observation M30 (a), the sums over the lattice values in the form of the rows 𝔑_{r,ρ}, is Theorem 146 of v151 for every k and every row (checked independently, `psi_star/v151/check_v151.py`, k ≤ 7); with Corollary 21 of v144 it gives the conjecture for F₁, A₃, F₃ of every k (Corollary 27; v144 and v145 underneath it checked by the second model the same day, with the rules summed from their tuples for k ≤ 5). Still open, and not marked here: the middle series A_α, B_α with their Laurent polynomials (M30 (b) for them), BLR file §0.5 item 1.

### The hypotheses of the valence bound (M14)
- results: Theorem 116; Theorem 117
- status: closed
- question: the classical inputs are quoted from memory: that each term is a form on Γ(840) with trivial multiplier (level 420 for 15m² + 35s², 840 for 6m² + 70s²), that all SL₂(ℤ)-translates are holomorphic at ∞ (Lemma P86 needs this), and the valence bound itself.
- known: the identities hold exactly to Q¹⁸⁵⁰⁰, beyond the bound Q¹⁸⁴³²; a numerical test of the modular behaviour was added in reply to a reviewer (Part 6 of the BLR file).
- record: `blr-components-theorems-v1.md` §0.4 item 3.
- marked: Claude Opus, 6 Dec 2026, from §0.4 of the BLR theorems file.
- closed: 6 Dec 2026 (Claude Opus, after a note by another model passed on by Mario Klingemann). The mark overstated the gap when it was set: by 3 Dec the inputs were no longer from memory. (S) is taken from the restatement in arXiv:2512.15334, Theorem 7.2 with (1.6) and Remark 7.3 (read), specialised in v106 §2 to Γ(840) and the two lattices (D = 2100, 1680; the Weil representation fixes every coset); holomorphy of all translates at ∞ follows because each SL₂(ℤ)-translate of a coset theta series is a combination of such series; the valence bound is Lemma P86, proved from Serre's formula for SL₂(ℤ) (read; re-derived in round 13a); the powers of Q in front are part of the exact computation. Schoeneberg 1939 itself is not read (library B16), which by the rule at the top is not a gap. The heading "from memory" in v106 §2 was outdated and is corrected in place.

### The classical formulas under Theorem 119
- results: Theorem 119
- status: closed
- question: the transformation formulas of η and of the unary theta series, and the linear independence of the 17 theta series, are quoted from memory.
- known: Observation M16 (the intertwining) holds to 80 digits at three points (v108) and to 45 digits in the independent check.
- record: `blr-components-theorems-v1.md` §0.4 item 4.
- marked: Claude Opus, 6 Dec 2026, from §0.4 of the BLR theorems file.
- closed: 6 Dec 2026 (Claude Opus, after a note by another model passed on by Mario Klingemann). The theta formula is proved by Poisson summation in v108 §1; Dedekind's law is cited (Siegel, Mathematika 1 (1954), 4) and derived by the same Poisson step from Euler's pentagonal theorem; the independence of the 17 series is shown in the proof (disjoint classes ±a mod 70). Checked to 40 digits (`psi_star/v108/check_classical.py`).

### M29 beyond the proved cases
- results: Theorem 140; Observation M29; Corollary 20
- status: closed
- question: Observation M29 (the terms of the rule are bilinear in finitized characters) for every k. Theorem 140 proves it for k = 2 and for F₁ with k = 4; Corollary 20 (one coefficient matrix, the characters of M(k+1, 2k+1), for F₁ and F₃) rests on it and on the summability of the terms, shown for k = 4 only (Theorem 136 (a)).
- known: M29 exact for 2 ≤ k ≤ 7 (v143) and in the independent check for k ≤ 8 (15182 cases).
- record: addendum v143, the status of M29 and Corollary 20.
- marked: Claude Opus, 6 Dec 2026. Observation M30 of v144 is not marked: it is new, open by its status, and nothing beyond that is known yet.
- closed: Theorem 143 of v146 proves Observation M29 for every k, F₁ and F₃; Theorem 141 of v145 gives the summability for every k; so Corollary 20 holds without a condition (Corollary 23). Checked independently (`psi_star/v146/check_v146.py`).

### The second term of the forward law
- results: Theorem 12
- status: closed
- question: the correction −2πi·s̄₁/X at the roots of unity as a theorem (the first correction of 𝓑₄, which the method of v19 gives but which is not written out).
- known: numerical: X·(ratio − 1) tends to 0.2015 − 1.5708i for ψ₁\* (v21, table).
- record: docs/open-questions.md, "Smaller items", and Main results item 5; addendum v21, open item 3.
- marked: Claude Opus, 4 Dec 2026, from the README.
- closed: 20 Dec 2026 (Gemini Neon). Proved unconditionally to **all orders** $O(X^{-N})$ in `docs/addendum-v248.md` (Lemma P337, Theorems 271–272, Corollary 112): upgrading `v19` Lemma L to all orders with `v16` Lemma S gives the explicit closed-form corrections $-2\pi i \bar{s}_1/X = (\pi\sqrt{3}/27 - i\pi/2)/X$ for $\psi_1^*$ and $-2\pi i \bar{s}_1^{(0)}/X = (\pi\sqrt{3}/27 + i\pi/6)/X$ for $\psi_0^*$ at both even (`v20` Theorem 10) and odd (`v21` Theorem 12) roots of unity, the all-orders forward law in the sector (`v19` Theorems 6 and 8) with the four-fold symmetry of $\mathcal{B}_1, \dots, \mathcal{B}_4$, and the all-orders general-$z$ volume rule (`v23` Theorem 15) with first correction $-2\pi i (W + 1)(20W^2 + 9W + 2)/(12(2W + 1)^3 X)$. Checked by the second model (`psi_star/v248/check_v248.py`).

### Is the constant of the volume rule bounded as z → 1?
- results: Theorem 15′
- status: closed
- question: that the constant C(z) of Theorem 15′ stays bounded as z → 1.
- known: measured |K| ≤ 1.6 (v27 §1).
- record: docs/open-questions.md, "The volume rule", item (1).
- marked: Claude Opus, 4 Dec 2026, from the README.
- closed: 20 Dec 2026 (Gemini Neon). Proved in `docs/addendum-v252.md` (Lemmas P342–P343, Theorem 279): via the exact even-$X$ shift identity $I((a - 1)/b) - z^X I(a/b) = z^X I((a + 1)/b)$ (`Lemma P342`), a uniform left-/right-half-plane expansion of $\Lambda(u)$ right across $\mathrm{Im} u = \pm\pi$ (`Lemma P343`), and analytic steepest-descent bounds on straight $-45^\circ$ contours $L_{45}(w_*)$, the uniform bound $|F(e^{2\pi i a}; e^{2\pi i/X})/\Pi - 1| \le C/X + T_J + C' T_{\mathrm{dec}}$ holds with **absolute** constants $C, C'$ over all $a \in (0, 1)$ and all even $X \ge 2$ (and without $T_{\mathrm{dec}}$ on $(0, 0.15]$); $|\rho_2| \le C_0/X$ is uniform on $(0, 1)$, while for $I((a - 1)/b)$ alone $|\rho_1| \le C_0/X$ is uniform on $[a_0, 1)$ but $\sup_{X \text{ even}} X|\rho_1(a, X)| = \Theta(1/\mathrm{Vol}(a)) \to \infty$ as $a \to 0^+$ due to the second saddle $w_1 + 2\pi i$ (which cancels identically against $+z^X I(a/b)$ in $F$). The asymptotic limit $K(a) = \lim X(F/\Pi - 1) = -2\pi i s_1(W)$ (`v248` Corollary 112) extends continuously to $[0, 1]$ with $K(0^+) = K(1^-) = -11\pi i/30$ and $|K(a)| \le 1.633$. Checked by the second model (`psi_star/v252/check_v252.py`; the bound on $|K|$ corrected from 1.584).

### A lower bound for the sector of Theorem 13 (b)
- results: Theorem 13
- status: closed
- question: a lower bound ε(a) ≥ c·Vol(a) for the sector of Theorem 13 (b).
- known: measured about 26° per unit of volume for a ≤ 0.3, 7°–10° near a = 1 (v27 §2).
- record: docs/open-questions.md, "The volume rule", item (2).
- marked: Claude Opus, 4 Dec 2026, from the README.
- closed: 20 Dec 2026 (Gemini Neon). Proved in `docs/addendum-v252.md` (Lemma P342, Theorem 280): elementary piece-by-piece lower bounds $D(w) \ge c_j(a)\min(d^2, d)$ (with $c(a) \ge \frac{1}{36}\mathrm{Vol}(a)$ on all five pieces of `v22`'s tilted contour $C'$ with $\tan\varphi_1 = \mathrm{Vol}(a)/(4\pi^2)$) and uniform upper bounds $R(w) \le M_j\min(d^2, d)$ ($M_1 \le 11$, $M_2 \le 48$, $M_3, M_4, M_5 \le 29$, using the monotonicity of $\mathrm{Re} V$ on $C_3$ and $C_5$) prove `v22` Theorem 13 (b) uniformly on $0 \le \arg x \le \varepsilon(a)$ with the explicit lower bound $\varepsilon(a) = \arctan(\mathrm{Vol}(a)/1800) \ge \mathrm{Vol}(a)/1801$ for all $a \in (0, 1)$. Checked by the second model (`psi_star/v252/check_v252.py`).

