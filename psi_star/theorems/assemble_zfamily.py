"""Builds docs/zfamily-theorems-v1.md: the hand-written overview (overview_zfamily.md, section 0) followed by the
proofs for the z-family, taken unchanged from docs/addendum-v*.md in logical order. Same conventions as assemble.py:
headings of the inherited sections are demoted by one level and prefixed with their source, e.g. "[v22 §2]".
Long parts are divided into numbered sections (Part 8: 8.1-8.3, Part 11: 11.1-11.7): an entry ("sec", number, title, intro)
in the list of blocks starts a section; in such a part the inherited headings are demoted by two levels, so that they sit
below the section headings, and the part begins with a list of its sections. An entry ("note", text) puts a paragraph or
a heading between two blocks. Sections 11.5-11.7 begin with a hand-written introduction (sec_11_5.md, sec_11_6.md,
sec_11_7.md: setting, the results in logical order, a reading guide); their blocks are in logical, not chronological, order.
Usage (from anywhere):  python3 psi_star/theorems/assemble_zfamily.py            writes docs/zfamily-theorems-v1.md
                        python3 psi_star/theorems/assemble_zfamily.py --check    only reports whether it is up to date"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, "..", "..", "docs") + os.sep
OUT = os.path.join(D, "zfamily-theorems-v1.md")
def grab(n, start, end, extra=0):
    lines = open(D + f"addendum-v{n}.md").read().split("\n")
    i = next(k for k, l in enumerate(lines) if re.match(start, l))
    j = len(lines) if end is None else next(k for k, l in enumerate(lines) if k > i and re.match(end, l))
    out = []; x = "#"*extra
    for l in lines[i:j]:
        m = re.match(r"^(#{2,3}) (\d+(?:\.\d+)*)\.? (.*)$", l)
        if m: l = x + "#" + m.group(1) + f" [v{n} §{m.group(2)}] " + m.group(3)
        elif l.startswith("### "): l = x + "####" + l[3:]
        elif l.startswith("## "): l = x + "###" + l[2:]
        out.append(l)
    while out and out[-1].strip() in ("", "---"): out.pop()
    return "\n".join(out)
def layer(name): return open(os.path.join(HERE, name)).read()
def src(n, what): return f"*From `docs/addendum-v{n}.md`, {what}; text unchanged.*\n\n"
parts = [open(os.path.join(HERE, "overview_zfamily.md")).read()]
def part(title, intro, blocks):
    secs = [b for b in blocks if b[0] == "sec"]
    s = f"## {title}\n\n{intro}\n\n"
    if secs:
        s += "Sections of this part:\n\n" + "".join(f"- [{num} {t}](#sec-{num.replace('.', '-')})\n" for _, num, t, _ in secs) + "\n"
    for b in blocks:
        if b[0] == "sec":
            _, num, t, sintro = b
            s += f'<a id="sec-{num.replace(".", "-")}"></a>\n\n### {num} {t}\n\n' + (sintro.strip() + "\n\n" if sintro else "")
        elif b[0] == "note":
            s += b[1].strip() + "\n\n"
        else:
            n, what, a, e = b
            s += src(n, what) + grab(n, a, e, 1 if secs else 0) + "\n\n"
    parts.append(s + "---\n")
part("Part 1. The exact formula (Theorem Z)", "Uses Theorems A–C of v12, Part 1 of `docs/psi-star-theorems-v1.md`.",
     [(18, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 2. Saddles and the volume", "The identity for Im V is proved here; the selection of the saddle was found numerically in this section and is proved by Parts 4 and 6.",
     [(18, "§2.1–§2.3", r"^### 2\.1 ", r"^### 2\.4 ")])
part("Part 3. The decaying state integral (Theorem 7′)", "Lemmas B and L are in Part 2 of `docs/psi-star-theorems-v1.md` (v19 §2, completed in v26 §2). The statements of v19 §3 include Theorem 6 (z = −1) for reference.",
     [(19, "§3–§4", r"^## 3\. ", r"^## 5\. "), (26, "§3 (Lemma V, Theorem 7′)", r"^## 3\. ", r"^## 4\. ")])
part("Part 4. The growing state integral (Theorem 13)", "",
     [(22, "§1–§3", r"^## 1\. ", r"^## 4\. "), (22, "§5", r"^## 5\. ", r"^## 6\. ")])
part("Part 5. The kernel integral at real x (Lemmas U, J)", "",
     [(23, "§1", r"^## 1\. ", r"^## 2\. "), (27, "§3", r"^## 3\. ", r"^## 4\. ")])
part("Part 6. Even roots of unity: the exact formula and the volume rule (Theorems 14, 15, 15′)", "Lemmas R1–R3′ are in Part 7 of `docs/psi-star-theorems-v1.md`.",
     [(22, "§4", r"^## 4\. ", r"^## 5\. "), (23, "§2", r"^## 2\. ", r"^## 3\. "), (27, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 7. z = 1 and z = q: the fifth-order mock theta functions (Proposition M, Theorems 16, 17)", "v30 §1 proves the series identities (R3), (R4) that v24 uses.",
     [(18, "§3.1", r"^### 3\.1 ", r"^### 3\.2 "), (24, "§1–§4", r"^## 1\. ", r"^## 5\. "), (27, "§5", r"^## 5\. ", r"^## 6\. "), (30, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 8. Remarks and complements (v18 §3.2–§4; Theorem 19 and Proposition N of v28; the Casoratians of v29)",
     "Three complements to Parts 1–7. The remarks of v18 are inference and are not used by any theorem. Theorem 19 concerns the member z = −1 and uses Theorem 8 of `docs/psi-star-theorems-v1.md`. Of v29, the recursion of §3 in the shift a → a + 1 is used in Part 9; the rest is not used later. (Part 8 keeps its number so that the numbers of the later parts, cited elsewhere, stay stable.)",
     [("sec", "8.1", "Remarks on Theorem Z (v18; inference)", ""),
      (18, "§3.2–§4", r"^### 3\.2 ", r"^## 5\. "),
      ("sec", "8.2", "What kind of object f\\* is: not mock modular, a one-sided Nahm sum (v28; Theorem 19, Proposition N)", "§1 and §2 are proved (Theorem 19 given standard growth bounds). §3 is interpretation; one sentence of it is corrected in v29 §4, which follows in 8.3."),
      (28, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      ("sec", "8.3", "The Casoratians on the q-side and on the dual side (v29)", "Proved. The trivial series F and its dual 𝒲 against the homogeneous solutions; the kernel integral and the Casoratian K as a pair of solutions of one first-order equation."),
      (29, "notation", r"^Notation: L·y\(z\)", r"^(\*\*Later remarks|---)"), (29, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 9. The matrix of state integrals and Γ₀(2) (Theorems 20–25, Proposition T)",
     "Uses Theorem Z (Part 1), Theorem C of v12 (Part 1 of `docs/psi-star-theorems-v1.md`) and, for the dual shift, the recursion of v29 §3. The notation paragraph is that of v30. v30 §5 (numerical observations across (−½, 0)) is superseded by v31, v32 and is not included; the numerical tables of v30–v33 are in the addenda. Two names repeat earlier ones: Lemma U here is v31's uniqueness lemma, not Lemma U of Part 5 (|Φ_b| = 1, v23); Lemma B here is v33's monodromy lemma, not Lemma B of the ψ\\* document (v19).",
     [(30, "notation", r"^Notation as in v18 and v29", r"^(\*\*Later remarks|---)"), (30, "§2–§4", r"^## 2\. ", r"^## 5\. "), (30, "§6", r"^## 6\. ", r"^## 7\. "),
      (31, "§1–§5", r"^## 1\. ", r"^## 6\. "), (32, "§1", r"^## 1\. ", r"^## 2\. "), (33, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 10. Two Jacobi variables and the full modular group (Theorems Y, Y′, 26–30)",
     "The second variable y of 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ. With it the dual series of Theorem Z is the same function at the dual point, and S and T act on one frame. Uses Theorem Z (Part 1), Theorem C of v12, the Mordell integrals of v24 (Part 7) and, for Theorem 30, Lemma U of v31 (Part 9). v35 §4 lists what v35 changes in v34. The numerical tables are in the addenda.",
     [(34, "§1–§4", r"^## 1\. ", r"^## 5\. "), (35, "§1–§4", r"^## 1\. ", r"^## 5\. "), (36, "§1–§2", r"^## 1\. ", r"^## 3\. "), (37, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 11. The other side of the real axis (Propositions X, H, P7, Theorems 31, 33–35, 37–85, 88, 89)",
     "Below the real axis |q| > 1: the q-series of the family do not converge, but the laws and the integrals of the exact formula continue. This part follows what they give there, in seven sections. The numerical tables are in the addenda. Comparison with the literature (Jagadale; Costin–Dunne–Saraeb; Cheng et al.) is in `docs/related-dual-false-theta.md`.",
     [("sec", "11.1", "Uniqueness below the axis (v38; Proposition X)", "Below the axis the law of Theorem 28 has exactly one solution. The kernel integrals turn the mock theta pair (φ₀, φ₁) into a pair of false theta functions; in v38 this identification is numerical, and it is proved in 11.3."),
      (38, "§1–§5", r"^## 1\. ", r"^## 6\. "), ("sec", "11.2", "The sign twist at the fixed point: half free, half rigid (v39–v41; Propositions H, T, Theorem 31)", "The pair u, v of the sign twist (z = −1, y = −q^{1/2}). The doubled matrix of its law is an involution with trace 0, so one direction is free and one rigid, on both sides of the axis. Theorem 31 writes the pair as two single sums."),
      (39, "§1–§4", r"^## 1\. ", r"^## 5\. "), (40, "§1–§3", r"^## 1\. ", r"^## 4\. "), (41, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      ("sec", "11.3", "The period integrals: the other side is the Eichler integral of the shadow (v51–v53; Theorems 33–35, Proposition P7)", "Proved, given Theorem 28 (ii) (v51) and Theorems 16, 17 (v52). The kernel integrals are period integrals of weight-3/2 theta functions; this proves the false theta pair of 11.1 and gives the other sides of ψ₀, ψ₁, χ₀, χ₁, F₀, F₁, f₀, f₁. Not included: v54 (order 3, and the comparison with q-series outside the disc)."),
      (51, "notation", r"^Notation of v36, v38", r"^---"), (51, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (52, "notation", r"^Notation of v24, v38, v51", r"^---"), (52, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (53, "notation", r"^Notation of v52\.", r"^---"), (53, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      ("sec", "11.4", "General z and general y below the axis (v55, v56; Theorems 37, 38)", "The kernel integral and the state integrals below the axis as Nahm-type sums in 1/q times series in 1/p, with Mordell integrals in the Jacobi variable. Proved for the integrals along the line on which the q-side variable has modulus 1."),
      (55, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (56, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      ("sec", "11.5", "The sign twist below the axis: the rigid half, the free half and its second-order mock theta function (v57–v66; Theorems 39–52, Propositions B, M, M₂)", layer("sec_11_5.md")),
      ("note", "#### 11.5.4 The proofs"),
      (57, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (59, "notation", r"^Notation of v57, v58\.", r"^---"), (59, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (60, "notation", r"^Notation of v59 \(variable t;", r"^---"), (60, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (61, "notation", r"^Notation of v59, v60\.", r"^---"), (61, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (64, "notation", r"^Notation of v59–v63, in the base p", r"^---"), (64, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (65, "notation", r"^Notation of v57–v64\. Im τ < 0", r"^---"), (65, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (66, "notation", r"^Notation of v57, v58, v64, v65\. Im u > 0", r"^---"), (66, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      ("note", "#### 11.5.5 Earlier forms\n\nNot needed for items 1–7 of 11.5.2. v58 identifies the mock partner from a formula of the literature (Theorem 39; superseded by Theorem 51, see item 8). v62 and v63 give intermediate forms of the fifth identity of v59 and the identity (B) for McIntosh's function B, which Theorem 48 (3) uses."),
      (58, "notation", r"^Notation\. In §1–§2 u is", r"^---"), (58, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (62, "§1", r"^## 1\. ", r"^## 2\. "), (63, "notation", r"^Notation of v59–v62: variable t;", r"^---"), (63, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      ("sec", "11.6", "All solutions: freedom and uniqueness; laws on the theta group; growth rates (v67–v71; Theorems 53–62, Proposition W)", layer("sec_11_6.md")),
      ("note", "#### 11.6.3 The proofs"),
      (67, "notation", r"^Notation of v57–v66\. Im u > 0", r"^---"), (67, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (68, "notation", r"^Notation of v67\. Im τ > 0", r"^---"), (68, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (69, "notation", r"^Notation of v36, v67, v68\.", r"^---"), (69, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (70, "notation", r"^Notation of v24, v69\.", r"^---"), (70, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (71, "notation", r"^Notation of v57, v64, v66, v67\.", r"^---"), (71, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      ("sec", "11.7", "The cusp 1: ψ₁\\*, ψ₀\\* below the axis; W at R = −1; the other halves; a theta quotient; q-Borel sums (v72–v84, v87, v88; Theorems 63–85, 88, 89, Propositions L, U, V)", layer("sec_11_7.md")),
      ("note", "#### 11.7.4 The proofs"),
      (72, "notation", r"^Notation\. Im x < 0, b = √x", r"^---"), (72, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (73, "notation", r"^Notation of v72\. Im x < 0", r"^---"), (73, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (76, "notation", r"^Notation\. \|q\| < 1\.", r"^---"), (76, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (72, "§4", r"^## 4\. ", r"^## 5\. "),
      (74, "notation", r"^Notation of v71–v73\. ε > 0", r"^---"), (74, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (75, "notation", r"^Notation of v39–v41 and v72, v73\.", r"^---"), (75, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (77, "notation", r"^Notation of v76 \(base q", r"^---"), (77, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (78, "notation", r"^Notation of v76, v77 \(q = Q", r"^---"), (78, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (79, "notation", r"^Notation of v76–v78 \(q = Q", r"^---"), (79, "§1", r"^## 1\. ", r"^## 2\. "),
      (81, "notation", r"^Notation of v72, v79, v80\.", r"^---"), (81, "§1", r"^## 1\. ", r"^## 2\. "),
      (82, "notation", r"^Notation of v76–v81\.", r"^---"), (82, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (83, "notation", r"^Notation of v79–v82\.", r"^---"), (83, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (84, "notation", r"^Notation of v67, v72–v83\.", r"^---"), (84, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (87, "notation", r"^Notation of v67, v81–v84\.", r"^---"), (87, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (88, "notation", r"^Notation of v34, v35, v56 and v81–v87\.", r"^---"), (88, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      ("note", "#### 11.7.5 The observations of v72 as they were found\n\nKept for the remarks and for the record of how the series were found. The two observations are Theorems 67 and 64."),
      (72, "§3", r"^## 3\. ", r"^## 4\. ")])
part("Part 12. The single-sum formula for the whole family (Theorem 32)",
     "Every 𝔉(z, y; q) as the even part of a Nahm-type sum times theta-weighted partial sums; the companion of an identity on page 27 of Ramanujan's Lost Notebook; the classical points φ₀, φ₁, ψ₀, ψ₁. v42 §8 records what was found after reading Dixit–Kumar in full.",
     [(42, "§1–§4", r"^## 1\. ", r"^## 5\. "), (42, "§8", r"^## 8\. ", None)])
part("Part 13. An application: the odd-even partitions of Andrews (Propositions J, K; the counts; the theta-weighted sums; all roots of unity)",
     "Proposition J is proved; the formulas for OE(n) are derived without error bounds and checked against exact counts (conjectures with strong numerical evidence). The readings of Andrews 1984 (v46) and of Folsom–Males–Rolen–Storzer (v47) follow, with the second conjecture, for the theta-weighted sums (v47 §3). Then v48: the expansion at every root of unity, the sum over roots of unity for OE(n), and the dual terms with Proposition K. Then v49: the corrections after stress test round 5, and the point q = 1 with Proposition K′. The standalone account is `docs/odd-even-partitions-note-v3.md`.",
     [(43, "§1", r"^## 1\. ", r"^## 2\. "), (43, "§3", r"^## 3\. ", r"^## 4\. "), (44, "§1", r"^## 1\. ", r"^## 2\. "), (45, "§1", r"^## 1\. ", r"^## 2\. "), (45, "§3–§4", r"^## 3\. ", r"^## 5\. "),
      (46, "§1–§2", r"^## 1\. ", r"^## 3\. "), (47, "§1–§3", r"^## 1\. ", r"^## 4\. "), (48, "§1–§7", r"^## 1\. ", r"^## 8\. "), (49, "§1–§6", r"^## 1\. ", r"^## 7\. ")])
sys.path.insert(0, HERE)
import lean_badges
parts = lean_badges.with_section(parts)       # the Lean section after the overview (generated; see lean_badges.py)
out = "\n".join(parts).rstrip() + "\n"
if "--check" in sys.argv:
    same = os.path.exists(OUT) and open(OUT).read() == out
    print("docs/zfamily-theorems-v1.md is", "up to date" if same else "NOT up to date")
    sys.exit(0 if same else 1)
open(OUT, "w").write(out)
print(len(out), "characters;", out.count("\n"), "lines written to docs/zfamily-theorems-v1.md")
