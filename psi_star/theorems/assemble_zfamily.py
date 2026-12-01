"""Builds docs/zfamily-theorems-v1.md: the hand-written overview (overview_zfamily.md, section 0) followed by the
proofs for the z-family, taken unchanged from docs/addendum-v*.md in logical order. Same conventions as assemble.py:
headings of the inherited sections are demoted by one level and prefixed with their source, e.g. "[v22 §2]".
Usage (from anywhere):  python3 psi_star/theorems/assemble_zfamily.py            writes docs/zfamily-theorems-v1.md
                        python3 psi_star/theorems/assemble_zfamily.py --check    only reports whether it is up to date"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, "..", "..", "docs") + os.sep
OUT = os.path.join(D, "zfamily-theorems-v1.md")
def grab(n, start, end):
    lines = open(D + f"addendum-v{n}.md").read().split("\n")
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
parts = [open(os.path.join(HERE, "overview_zfamily.md")).read()]
def part(title, intro, blocks):
    s = f"## {title}\n\n{intro}\n\n"
    for n, what, a, b in blocks:
        s += src(n, what) + grab(n, a, b) + "\n\n"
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
part("Part 8. Remarks (inference)", "Not used by the theorems above. (Kept as Part 8 so that the numbers of the later parts, cited elsewhere, stay stable.)",
     [(18, "§3.2–§4", r"^### 3\.2 ", r"^## 5\. ")])
part("Part 9. The matrix of state integrals and Γ₀(2) (Theorems 20–25, Proposition T)",
     "Uses Theorem Z (Part 1), Theorem C of v12 (Part 1 of `docs/psi-star-theorems-v1.md`) and, for the dual shift, the recursion of v29 §3. The notation paragraph is that of v30. v30 §5 (numerical observations across (−½, 0)) is superseded by v31, v32 and is not included; the numerical tables of v30–v33 are in the addenda. Two names repeat earlier ones: Lemma U here is v31's uniqueness lemma, not Lemma U of Part 5 (|Φ_b| = 1, v23); Lemma B here is v33's monodromy lemma, not Lemma B of the ψ\\* document (v19).",
     [(30, "notation", r"^Notation as in v18 and v29", r"^(\*\*Later remarks|---)"), (30, "§2–§4", r"^## 2\. ", r"^## 5\. "), (30, "§6", r"^## 6\. ", r"^## 7\. "),
      (31, "§1–§5", r"^## 1\. ", r"^## 6\. "), (32, "§1", r"^## 1\. ", r"^## 2\. "), (33, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 10. Two Jacobi variables and the full modular group (Theorems Y, Y′, 26–30)",
     "The second variable y of 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ. With it the dual series of Theorem Z is the same function at the dual point, and S and T act on one frame. Uses Theorem Z (Part 1), Theorem C of v12, the Mordell integrals of v24 (Part 7) and, for Theorem 30, Lemma U of v31 (Part 9). v35 §4 lists what v35 changes in v34. The numerical tables are in the addenda.",
     [(34, "§1–§4", r"^## 1\. ", r"^## 5\. "), (35, "§1–§4", r"^## 1\. ", r"^## 5\. "), (36, "§1–§2", r"^## 1\. ", r"^## 3\. "), (37, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 11. The other side of the real axis (Proposition X; the sign twist at the fixed point, Propositions H, G′, Theorem 31; the period integrals, Theorems 33–35, Proposition P7; general z below the axis, Theorems 37, 38; the sign twist below the axis and its second-order mock theta function, Theorems 39–69, Propositions B, M, M₂, W, L, U)",
     "Below the real axis the kernel integrals turn the mock theta pair (φ₀, φ₁) into a pair of false theta functions (v38: the uniqueness proved, the identification numerical there; it is proved in v51, at the end of this part, where the kernel integrals are shown to be the period integral of a weight-3/2 theta pair, given Theorem 28 (ii)). The identification for ψ₀, ψ₁ (Observation F2) is proved in v52, given Theorems 16, 17: there the kernel integral below the axis is the period integral on its second sheet. v53 states the principle once (Proposition P7: the other side is the Eichler integral of the shadow) and gives the other sides of χ₀, χ₁, F₀, F₁, f₀, f₁. Not included here: v54, which applies the principle at order 3 (f ↦ 2ψ(1/q), equal to the outside value of the q-series f⋆) and compares with the q-series outside of χ₀, χ₁ (2 − A, −Q·B: 2/3 of the law's values). v55 and v56 evaluate the kernel integrals of all types and the state integrals below the axis for general z. v57, at the end of this part, uses these entries for the sign twist at the fixed point: an explicit rigid half and a free half that is the mock partner of a false theta function (numerical); v58 identifies the partner as the second-order mock theta function ¼μ(−R) − A(R) (Theorem 39); v59 reduces the two observations of v57 to five identities between power series (Theorems 40, 41), v60 and v61 prove four of them (Theorems 42–44), and with them the rigid half of v57 and the solvability statement of v39 are theorems and the law has a proved q-series solution (Theorems 45, 46); the fifth identity is verified, not proved (v62 gives it a simpler form and the solution in the form 𝐪₀/(−R;R²)∞ + ½Ω₀V₊). For the sign twist at the fixed point the law is half free and half rigid on both sides (v39–v41). v72 and v73, at the end, treat the cusp 1: ψ₁\\*, ψ₀\\* below the axis as explicit series in Q (Theorems 63–67, proved in v73 given Theorems 20, 37 and Proposition Q), and v74 the growth of W at R = −1 (Theorems 68, 69: the constant and the asymptotic series). Comparison with the literature (Jagadale; Costin–Dunne–Saraeb; Cheng et al.) is in `docs/related-dual-false-theta.md`.",
     [(38, "§1–§5", r"^## 1\. ", r"^## 6\. "), (39, "§1–§4", r"^## 1\. ", r"^## 5\. "), (40, "§1–§3", r"^## 1\. ", r"^## 4\. "), (41, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (51, "notation", r"^Notation of v36, v38", r"^---"), (51, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (52, "notation", r"^Notation of v24, v38, v51", r"^---"), (52, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (53, "notation", r"^Notation of v52\.", r"^---"), (53, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (55, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (56, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (57, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (58, "notation", r"^Notation\. In §1–§2 u is", r"^---"), (58, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (59, "notation", r"^Notation of v57, v58\.", r"^---"), (59, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (60, "notation", r"^Notation of v59 \(variable t;", r"^---"), (60, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (61, "notation", r"^Notation of v59, v60\.", r"^---"), (61, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (62, "§1", r"^## 1\. ", r"^## 2\. "), (63, "notation", r"^Notation of v59–v62: variable t;", r"^---"), (63, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (64, "notation", r"^Notation of v59–v63, in the base p", r"^---"), (64, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (65, "notation", r"^Notation of v57–v64\. Im τ < 0", r"^---"), (65, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (66, "notation", r"^Notation of v57, v58, v64, v65\. Im u > 0", r"^---"), (66, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (67, "notation", r"^Notation of v57–v66\. Im u > 0", r"^---"), (67, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (68, "notation", r"^Notation of v67\. Im τ > 0", r"^---"), (68, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (69, "notation", r"^Notation of v36, v67, v68\.", r"^---"), (69, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (70, "notation", r"^Notation of v24, v69\.", r"^---"), (70, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (71, "notation", r"^Notation of v57, v64, v66, v67\.", r"^---"), (71, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (72, "notation", r"^Notation\. Im x < 0, b = √x", r"^---"), (72, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (73, "notation", r"^Notation of v72\. Im x < 0", r"^---"), (73, "§1–§4", r"^## 1\. ", r"^## 5\. "),
      (74, "notation", r"^Notation of v71–v73\. ε > 0", r"^---"), (74, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 12. The single-sum formula for the whole family (Theorem 32)",
     "Every 𝔉(z, y; q) as the even part of a Nahm-type sum times theta-weighted partial sums; the companion of an identity on page 27 of Ramanujan's Lost Notebook; the classical points φ₀, φ₁, ψ₀, ψ₁. v42 §8 records what was found after reading Dixit–Kumar in full.",
     [(42, "§1–§4", r"^## 1\. ", r"^## 5\. "), (42, "§8", r"^## 8\. ", None)])
part("Part 13. An application: the odd-even partitions of Andrews (Propositions J, K; the counts; the theta-weighted sums; all roots of unity)",
     "Proposition J is proved; the formulas for OE(n) are derived without error bounds and checked against exact counts (conjectures with strong numerical evidence). The readings of Andrews 1984 (v46) and of Folsom–Males–Rolen–Storzer (v47) follow, with the second conjecture, for the theta-weighted sums (v47 §3). Then v48: the expansion at every root of unity, the sum over roots of unity for OE(n), and the dual terms with Proposition K. Then v49: the corrections after stress test round 5, and the point q = 1 with Proposition K′. The standalone account is `docs/odd-even-partitions-note-v3.md`.",
     [(43, "§1", r"^## 1\. ", r"^## 2\. "), (43, "§3", r"^## 3\. ", r"^## 4\. "), (44, "§1", r"^## 1\. ", r"^## 2\. "), (45, "§1", r"^## 1\. ", r"^## 2\. "), (45, "§3–§4", r"^## 3\. ", r"^## 5\. "),
      (46, "§1–§2", r"^## 1\. ", r"^## 3\. "), (47, "§1–§3", r"^## 1\. ", r"^## 4\. "), (48, "§1–§7", r"^## 1\. ", r"^## 8\. "), (49, "§1–§6", r"^## 1\. ", r"^## 7\. ")])
out = "\n".join(parts).rstrip() + "\n"
if "--check" in sys.argv:
    same = os.path.exists(OUT) and open(OUT).read() == out
    print("docs/zfamily-theorems-v1.md is", "up to date" if same else "NOT up to date")
    sys.exit(0 if same else 1)
open(OUT, "w").write(out)
print(len(out), "characters;", out.count("\n"), "lines written to docs/zfamily-theorems-v1.md")
