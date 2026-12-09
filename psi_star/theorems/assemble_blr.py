"""Builds docs/blr-components-theorems-v1.md: the hand-written overview (overview_blr.md, section 0) followed by the
proofs for the Maass forms of Bringmann, Lovejoy and Rolen (two q-series for every component; the negative halves
for k = 2), taken unchanged from docs/addendum-v101.md, -v103 ... -v122, -v125 and -v128 in logical order. Same conventions as
assemble.py and assemble_zfamily.py: headings of the inherited sections are demoted by one level and prefixed with
their source, e.g. "[v105 §1]"; an entry ("note", text) puts a paragraph between two blocks.
Usage (from anywhere):  python3 psi_star/theorems/assemble_blr.py            writes docs/blr-components-theorems-v1.md
                        python3 psi_star/theorems/assemble_blr.py --check    only reports whether it is up to date"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lean_marks
D = os.path.join(HERE, "..", "..", "docs") + os.sep
NAME = "blr-components-theorems-v1.md"
OUT = os.path.join(D, NAME)
GRABBED = set()
def grab(n, start, end):
    GRABBED.add(n)
    lines = open(D + f"addendum-v{n}.md", encoding="utf-8").read().split("\n")
    i = next(k for k, l in enumerate(lines) if re.match(start, l))
    j = len(lines) if end is None else next(k for k, l in enumerate(lines) if k > i and re.match(end, l))
    out = []
    for l in lines[i:j]:
        m = re.match(r"^(#{2,3}) (\d+(?:\.\d+)*)\.? (.*)$", l)
        if m: l = "#" + m.group(1) + f" [v{n} §{m.group(2)}] " + m.group(3)
        elif l.startswith("### "): l = "####" + l[3:]
        elif l.startswith("## "): l = "###" + l[2:]
        out.append(l)
    while out and out[-1].strip() in ("", "---"): out.pop()
    return "\n".join(out)
def src(n, what): return f"*From `docs/addendum-v{n}.md`, {what}; text unchanged.*\n\n"
parts = [open(os.path.join(HERE, "overview_blr.md"), encoding="utf-8").read()]
def part(title, intro, blocks):
    s = f"## {title}\n\n{intro}\n\n"
    for b in blocks:
        if b[0] == "note": s += b[1].strip() + "\n\n"
        else:
            n, what, a, e = b
            s += src(n, what) + grab(n, a, e) + "\n\n"
    parts.append(s + "---\n")
part("Part 1. The setting: the rule and the split (v101 §1, v103 §1)",
     "The formulas of the rule for F₁ and F₃ are a computation and are used by Theorem 111. Observation M11 is the case of the forms of the paper of the conjecture of §0.2 B. The split u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ is proved; Observation M14, stated here as it was found, is Theorem 116 of Part 6. The notation u_j, T_{k,ℓ}, R_{k,ℓ} is explained in §0.1 and §0.8; Theorem 103 of v96 and the contour integral of v102, which the remarks mention, are not in this document.",
     [(101, "§1", r"^## 1\. ", r"^## 2\. "), (103, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 2. Two q-series for every component; the conjecture (Theorem 113, Corollary 9, Lemma P104, Observation M15)",
     "For all k. Theorem 113 and Corollary 9 are proved, given Lemma 3.1 of the paper and Bailey's lemma; the details (D1)–(D4) were added after a review. Observation M15 is the conjecture: verified, not proved.",
     [(105, "notation", r"^Notation\. p = 2k \+ 3", r"^---"), (105, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      ("note", "*Added with v128:* the polynomials φ_α, ψ_m of Theorem 113 in closed form."),
      (128, "notation", r"^Notation of `docs/blr-components-theorems-v1.md` §0\.2 A", r"^---"), (128, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 3. k = 2: the collapse (Theorem 111, Lemma P83, the form (★))",
     "Proved. The components with α = 3 (Theorem 114) follow in Part 5 with their pairings.",
     [(104, "notation", r"^Notation of v101 to v103", r"^---"), (104, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 4. The classical identities, proved (Lemmas P87, P88, Theorem 118)",
     "Schur's polynomial identities and Rogers' four identities in the form (Q)∞z = T_a, by Pascal's rule; only Cauchy's summation is quoted. Parts 5 and 6 were written before this part and cite these identities as classical; §4 here says what rests on what now.",
     [(107, "notation", r"^Notation\. \[L; m\]", r"^---"), (107, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 5. k = 2: the pairings are characters of M(5,7) (Lemmas P82, P84, Theorems 112, 114, 115, Corollary 8)",
     "Proved, given Cauchy's summation (with Lemma P88 of Part 4 for the identities called \"Schur's identities, classical\" in the text, and Theorem 118 for Rogers' identities). \"Observation M14 in this form\" at the end of [v104 §4] is proved in Part 6.",
     [(104, "§3–§4", r"^## 3\. ", r"^## 5\. "), (105, "§3", r"^## 3\. ", r"^## 4\. ")])
part("Part 6. k = 2: the coefficients are theta series of modulus 35 (Lemma P86, Theorems 116, 117)",
     "Proved, given the theorem on theta series of lattice cosets, Serre's valence formula and the exact computation of [v106 §3]. Where the text uses Rogers' identities and the quintuple product identity to write (Q)∞z as T_a, Theorem 118 of Part 4 gives this directly.",
     [(106, "notation", r"^Notation of v103, v104", r"^---"), (106, "§1–§3", r"^## 1\. ", r"^## 4\. ")])
part("Part 7. k = 2: the transformation of the homogeneous part, the remaining relation (†), and what was tried (Theorems 119–124, Corollaries 10–14, Lemmas P85, P89–P103, Observations M16–M25)",
     "Theorem 119 is proved by an exact computation. (†) is a derivation and is not proved. [v105 §4–§6] and [v109 §1–§3] record the attempts: one ternary space for the two cones (Lemma P85, proved), the list of what was tried for (★), a test that turned out to carry no information, and the kernel ω as a block of a state integral (Observation M17, verified; Lemma P89, proved). [v110 §1–§4] proves M17 (Lemma P90, Theorem 120) and computes the same integral with the off-lattice solutions of k = 1 inserted: the rule term plus a correction (Lemma P91, Theorem 121; Observation M18 verified); its §4 is the assessment of the route. [v111 §1–§4] finds the values of u at which this integral meets k = 2 (Lemma P92) and the series of the corrections there: tenth order mock theta functions and false theta functions in the dual nome (Lemma P93, Observation M19); and the averages of the regularised sums (Observation M20). The first version of v110 took these series for new; v111 §4 item 2 corrects that, and v110 is corrected in place. [v113 §1–§3] analyses the series in Q that v111 left open: products of modulus 14 times third order mock theta functions and false theta functions, plus remainders (Lemma P94, Observation M21). [v114 §1–§2] defines the second solution of the recurrence of v113 and rewrites those series as a modular part plus one double sum (Lemma P95). [v115 §1–§3] simplifies the double sum (Lemma P96), measures its growth at roots of unity (Observation M22, verified) and concludes that it is not a mock modular object (Corollary 11, a derivation from the measured law). [v116 §1–§4] finds where that growth comes from: the blocks are values of ω at imaginary argument, with a saddle point at a sixth root of unity (Lemma P97 proved; the asymptotic formulas with amplitudes are Observation M23, verified), and says what a proof still needs. [v117 §1–§3] is the two-variable function F(T, Y) of which G′(±1) are values, with its equations and poles (Lemma P98, proved; the statements are from notes by another model and were checked here). [v118 §1–§4] is the first step of a proof of that growth: the integral of Theorem 120 at the imaginary arguments by Laplace's method (Theorem 122), a Wronskian identity (Lemma P99), a proved lower bound for the growing blocks at the rate of the tetrahedron (Corollary 12), and a correction to Observation M23 (a). [v119 §1–§2] gives the series U, V of Lemma P98 explicitly (Lemma P100, after a note by another model) and finds that they grow with the tetrahedron themselves (Observation M24, verified). [v120 §1–§3] proves the asymptotics of the growing block (Theorem 123: a shift of the variable turns the integral with the other parity into that of Theorem 122 with a kernel, and Laplace's method applies at the second saddle point) and with it the asymptotics of both blocks on rays (Corollary 13); what remains for the growth law of the double sums is the passage from the single blocks to the infinite sums. [v121 §1–§6] makes that passage on one ray (Theorem 124, given two inequalities verified on grids), shows by a lemma of Phragmén–Lindelöf type that one ray and a bound on the radius are enough (Lemma P101), and concludes that S_± and G′(±1) are not modular, mock modular or false theta objects (Corollary 14); it also records where the bound by absolute values fails (Observation M25). [v122 §1] certifies the two inequalities with interval arithmetic (Lemma P103).",
     [(108, "notation", r"^Notation\. z in the upper", r"^---"), (108, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      ("note", "*Added with v112:* the last sentence of [v108 §2] before its remarks is superseded by Corollary 10, which follows here."),
      (112, "notation", r"^Notation of v108: Im z > 0", r"^---"), (112, "§1", r"^## 1\. ", r"^## 2\. "),
      (105, "§4–§6", r"^## 4\. ", r"^## 7\. "),
      (109, "notation", r"^Notation\. ω\(Y; q\)", r"^---"), (109, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (110, "notation", r"^Notation\. Im x > 0, b = √x", r"^---"), (110, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (111, "notation", r"^Notation of v110: Im x > 0", r"^---"), (111, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (113, "notation", r"^Notation\. p = Q\^\{1/2\}", r"^---"), (113, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (114, "notation", r"^Notation of v113: p = Q", r"^---"), (114, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (115, "notation", r"^Notation of v113, v114: p = Q", r"^---"), (115, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (116, "notation", r"^Notation of v115: p = Q", r"^---"), (116, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (117, "notation", r"^Notation of v115: q = p²", r"^---"), (117, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (118, "notation", r"^Notation\. Im x > 0, ε = arg x", r"^---"), (118, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (119, "notation", r"^Notation of v117: q = p²", r"^---"), (119, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (120, "notation", r"^Notation of v118: Im x > 0", r"^---"), (120, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (121, "notation", r"^Notation of v118, v120: Im x > 0", r"^---"), (121, "§1–§6", r"^## 1\. ", r"^## 7\. "),
      (122, "notation", r"^Notation of v121 on the ray", r"^---"), (122, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 8. k = 3 and k = 4: the collapse, the matrix and the homogeneous parts (Theorems 125 to 152, Lemmas P107 to P154, Corollaries 15 to 31, Observations M26 to M38)",
     "Theorem 125 and the equivalence with (★₃) are proved, and so is det 𝐙 = −1 (Theorem 126, from a proof by another model; it is part (a) of Observation M26). The theta formulas of Observation M26 (b) for Z_ℓ are Theorem 127 (v132, joint work with another model) with the Bailey pair of Theorem 128 (v133); those for ζ_ℓ are Theorem 129 (v134, joint work with another model). Part (c), the pairings, is Theorem 130 (v135, joint work with another model; given Lemma P82 and the q-Gauss sum). Part (d) of Observation M26 is Corollary 23 of v146 for every k. For k = 4 it was first proved term by term (Observation M27 of v136 with Theorems 131 to 136 of v137 to v141, joint work with another model through v140): the rule is a combination of four single sums over the lattice values with explicit weights, and the sixteen coefficient series are the characters of the minimal model M(5,9), with determinant Q⁻¹ (Observation M28 of v141, proved in v142: the coefficients are finitized characters of M(4,5), Theorem 137; the series follow by the Durfee rectangle identity, Theorem 138; the determinant by the Macdonald identity of type C₄, Theorem 139). For every k the terms of the rules for F₁ and F₃ are bilinear forms in finitized characters of M(k, k+1) at Q and at 1/Q (Observation M29 of v143, proved in v146: Theorem 143, by a bijection between paths in strips of k and k − 1 heights, which is the path transform of Foda and Welsh, arXiv:math/9811156, found again from the rule; before that Theorem 140 for k = 2 and for F₁ with k = 4), so that the coefficient matrix is that of the characters of M(k+1, 2k+1) for both, and the collapse is a theorem for every k and every component (Corollary 23). For all components of the vector and 2 ≤ k ≤ 8 one formula gives the negative coefficients, as power series to Q¹⁵⁰: that matrix times single sums over the lattice values weighted by the row r of the finitized characters at 1/Q (Observation M30 of v144). The terms of all these rules are summable for every k (Theorem 141 of v145); for k = 3 the collapse of Theorem 125 is this formula, with the characters of M(4,7) as coefficients (Theorem 142), and for k = 2 Rogers' series are the characters of M(3,5) (Corollary 22). The homogeneous parts for k = 3, 4, 5 are not theta series over (Q)∞ (Observation M31). The lattice values of k = 1 themselves: their dual sequence is (Q)∞ times a sum with an indefinite form, up to a turn of the exponents (Observation M32 of v147), and their generating function against the q-Hermite polynomials is a product times the even part of a series of Lambert type (Observation M34 of v148, found numerically; its part (a) is Theorem 144 of v149), which writes every lattice value as a double sum over a, b ≥ 0 (Corollary 24). With it the conjecture is proved for k = 2 (Theorem 145 of v150): the six single sums become double sums over a, b ≥ 0, the determinant of the collapse reduces their theta coefficients to signed powers of Q, and folding the quadrant along a = b gives the negative cone sums; this last step holds for every k (Lemma P134). For every k the conjecture is proved for F₁, A₃, F₃ (Theorem 146 and Corollary 27 of v151): the finitized characters paired with Θ give the numerator of the Weyl–Kac character of level k − 1 (Lemma P135), and the sum over the characters of M(k+1, 2k+1) is the product of two theta series (Lemma P136); no determinant is needed. The series B_α with their Laurent polynomials follow for every k (Theorem 147 of v152): at q = 1/Q multiplication by the weight ψ_r is multiplication by the character U_{r−1} up to the three-term relation, whose constants give the polynomial. The series A_α follow in the same way with the index of the q-Hermite polynomials raised, which is the adjoint of a divided difference (Theorem 148 of v153); so Observation M15 holds for every k (Corollary 28). [v125 §4] says what this means for k = 2.",
     [(125, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (125, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (131, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (131, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (132, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (132, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (133, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (133, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (134, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (134, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (135, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (135, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (136, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (136, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (137, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (137, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (138, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (138, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (139, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (139, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (140, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (140, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (141, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (141, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (142, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (142, "§1–§6", r"^## 1\. ", r"^## 7\. "),
      (143, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (143, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (144, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (144, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (145, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (145, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (146, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (146, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (147, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (147, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (148, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (148, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (149, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (149, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (150, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (150, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (151, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (151, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (152, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (152, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (153, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (153, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (154, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (154, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (155, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (155, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (156, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (156, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (157, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (157, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (158, "notation", r"^Notation of `docs/blr-components-theorems-v1.md`", r"^---"), (158, "§1–§3", r"^## 1\. ", r"^## 4\. ")])
<<<<<<< Updated upstream
sys.path.insert(0, HERE)
import lean_badges
parts = lean_badges.with_section(parts)       # the Lean section after the overview (generated; see lean_badges.py)
=======
LEAN = sorted((r for r in lean_marks.load().values() if r["v"] in GRABBED), key=lambda r: (r["v"], r["kind"], r["label"]))
s = ("## Lean status of the results of this document\n\n"
     "*Generated by `psi_star/theorems/assemble_blr.py` from `lean/lean-status.json`, for the results of the addenda "
     "assembled above; run it again after a Lean commit.* " + lean_marks.EXPLAIN + "\n\n"
     "| result | addendum | Lean | files |\n|---|---|---|---|\n")
for r in LEAN:
    s += "| %s %s | v%d | %s | %s |\n" % (r["kind"], r["label"], r["v"], lean_marks.cell(r), lean_marks.files(r))
parts.append(s)
>>>>>>> Stashed changes
out = "\n".join(parts).rstrip() + "\n"
if "--check" in sys.argv:
    same = os.path.exists(OUT) and open(OUT, encoding="utf-8").read() == out
    print("docs/" + NAME + " is", "up to date" if same else "NOT up to date")
    sys.exit(0 if same else 1)
open(OUT, "w", encoding="utf-8").write(out)
print(len(out), "characters;", out.count("\n"), "lines written to docs/" + NAME)
