"""Builds docs/census2-classes-theorems-v1.md: the hand-written overview (overview_classes.md, section 0) followed by the
proofs on the four classes of the rank-2 census without saddle volume, taken unchanged from docs/addendum-v159.md ...
-v172.md and -v175.md in logical order. Same conventions as assemble.py: headings of the inherited sections are demoted by one level
and prefixed with their source, e.g. "[v167 §2]".
Usage (from anywhere):  python3 psi_star/theorems/assemble_classes.py            writes docs/census2-classes-theorems-v1.md
                        python3 psi_star/theorems/assemble_classes.py --check    only reports whether it is up to date"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, "..", "..", "docs") + os.sep
NAME = "census2-classes-theorems-v1.md"
OUT = os.path.join(D, NAME)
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
parts = [open(os.path.join(HERE, "overview_classes.md")).read()]
def part(title, intro, blocks):
    s = f"## {title}\n\n{intro}\n\n"
    for n, what, a, e in blocks:
        s += src(n, what) + grab(n, a, e) + "\n\n"
    parts.append(s + "---\n")
NOT = r"^---"
part("Part 1. Roots of odd order: the value and the radial limit (Lemma P155, Theorem 156)",
     "The sums of the census, their value at a root of odd order, and the proof that it is the radial limit for two factors 1/(−q).",
     [(159, "notation", r"^Notation of `docs/blr-components-theorems-v1\.md`", NOT), (159, "§1", r"^## 1\. ", r"^## 2\. "),
      (165, "notation", r"^Notation of v159:", NOT), (165, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 2. The census: the volume rule and the 24 exceptions (Observations M39 to M41; numerical)",
     "Numerical findings that define the question. Nothing in the later parts depends on them.",
     [(159, "§2–§4", r"^## 2\. ", r"^## 5\. "), (160, "notation", r"^Notation of v159:", NOT), (160, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 3. Relations inside a class; the class of d1151 exactly (Lemmas P156, P157, Corollary 32, Theorem 153)",
     "The contiguity relations hold for every class. For the class of d1151 they leave two functions, d1151 and d1243.",
     [(161, "notation", r"^Notation of v159 and v160\.", NOT), (161, "§2–§3", r"^## 2\. ", r"^## 4\. "),
      (162, "notation", r"^Notation: \(−q\)_n", NOT), (162, "§1", r"^## 1\. ", r"^## 2\. ")])
part("Part 4. The classes (1, 1, 2) and (1, −1, 2) as single sums (Lemmas P158, P159, Theorems 154, 155, 157)",
     "v163 writes both classes with the functions σ and π and remainders; v166 replaces this, for the class (1, −1, 2), by a convergent sum over the shifted fifth-order functions.",
     [(163, "notation", r"^Notation of v161:", NOT), (163, "§1–§3", r"^## 1\. ", r"^## 4\. "),
      (166, "notation", r"^Notation of v161 and v163\.", NOT), (166, "§1–§2", r"^## 1\. ", r"^## 3\. ")])
part("Part 5. q = −1: the expansion, f₁/f₀ → −φ, and the twelve constants (Lemmas P160, P161, Theorems 158, 159, Corollaries 33, 34)",
     "The simplest case of the method. Part 6 repeats it at every root of even order.",
     [(166, "§3–§4", r"^## 3\. ", r"^## 5\. "), (167, "notation", r"^Notation of v166:", NOT), (167, "§1–§3", r"^## 1\. ", r"^## 4\. ")])
part("Part 6. Every root of even order: the expansion, the limits Λ_e(ζ), the monodromy, and Schur's polynomials (Lemmas P162 to P164, Theorems 160 to 162, 164, Corollaries 35, 37)",
     "v168: the bounds and the limits. v169 §1–§2: the limits form an eigenvector of a matrix over ℤ[ζ]. v170: the closed form, from Lemma P88 of v107.",
     [(168, "notation", r"^Notation of v166, v167:", NOT), (168, "§1–§5", r"^## 1\. ", r"^## 6\. "),
      (169, "notation", r"^Notation of v166 to v168:", NOT), (169, "§1–§2", r"^## 1\. ", r"^## 3\. "),
      (170, "notation", r"^Notation of v168, v169:", NOT), (170, "§1–§3", r"^## 1\. ", r"^## 4\. ")])
part("Part 7. The class with (−q)_m: roots of even order, q = 1, and roots of odd order (Corollary 36, Theorems 163, 166)",
     "For v169: notation of Part 6. v172 repeats the argument of Theorem 163 at every root of odd order.",
     [(169, "§3–§4", r"^## 3\. ", r"^## 5\. "), (172, "notation", r"^Notation of v169:", NOT), (172, "§1–§3", r"^## 1\. ", r"^## 4\. ")])
part("Part 8. The class of d1151 at the roots of even order (Lemma P165, Theorem 165, Corollary 38, Observation M47)",
     "The window argument of Parts 5 and 6 in two variables.",
     [(171, "notation", r"^Notation\. 𝔉\(d, e\)", NOT), (171, "§1–§4", r"^## 1\. ", r"^## 5\. ")])
part("Part 9. The class of d1151: the identities on the half-plane d + e ≤ 0, all constants in closed form, and d1243 at q = −1 (Lemma P169, Theorems 172, 173, 174, Corollary 40, Observation M51)",
     "No new estimate: the contiguity relations of Part 3, the limits of Part 8, and one character sum.",
     [(175, "notation", r"^Notation of v171:", NOT), (175, "§1–§5", r"^## 1\. ", r"^## 6\. ")])
sys.path.insert(0, HERE)
import lean_badges
parts = lean_badges.with_section(parts)       # the Lean section after the overview (generated; see lean_badges.py)
out = "\n".join(parts).rstrip() + "\n"
if "--check" in sys.argv:
    same = os.path.exists(OUT) and open(OUT).read() == out
    print(f"docs/{NAME} is", "up to date" if same else "NOT up to date")
    sys.exit(0 if same else 1)
open(OUT, "w").write(out)
print(len(out), "characters;", out.count("\n"), "lines written to docs/" + NAME)
