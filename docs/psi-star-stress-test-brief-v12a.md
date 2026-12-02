# Brief: stress test, round 12a: the foundations under the proof of M8 and M9 (v35, v87, v88)

Written 2 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 12 is split into two briefs, to run in parallel:
- **12a, this one:** the results that the proof of M8 and M9 (v96 §4) rests on, and that round 11 used without re-reading them.
- **12b** (`docs/psi-star-stress-test-brief-v12b.md`): the old leftovers.

Every round so far has finished Priority 1 and dropped the rest. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It did not check v35, v87, v88 beyond what is in their check notes (v35 was checked at the time it appeared; v87, v88 were never checked by the second instance).

## 1. Why these items

Round 11 (`docs/psi-star-stress-test-v11.md`) confirmed the chain of v96 §4 link by link, numerically and by reading. Its readings leaned on results it did not re-read; they are listed under "Not tested" there. These now carry the project's main result:

- **Theorem Y′ of v35, with Lemma L (i), (iii) and Proposition M (iii) of v35.** The law of the family above the axis on parallel lines; the holomorphy of J₀ in c₀; ν·J₀ meromorphic with poles at most those of ν. Theorem 100 of v96 takes its limit at c₀ = ½, and Theorem 102 (c) needs Proposition M (iii).
- **Theorem 89 of v88 with its inputs.** The law below the axis for every member. The lattice law of v90 §0 item 2 rests on it, and with it the period relation (B) of v96. Round 11 read Lemma P60 and steps 2–4 of the proof, not steps 0–1. Those rest on Theorem 78 of v81, Lemmas P51 (v84), P56, P57, P59 (v88), and Proposition Q (i) of v30.
- **Theorem 88 of v87.** The law of the pair off the lattice, direction by direction. Its statement that the other sign of the pairing fails by 0.3 to 4 is also the test of Theorem 84's pairing that round 9 found to be blind at z = −1, −1/R² (round 9, 1.14).

## 2. Rules

As in rounds 1–11 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v30`, `v34`, `v35`, `v55`, `v79`–`v99`, including the check scripts of the other instance there.

Your own code from rounds 4–11 (`psi_star/stress4/` … `stress11/`) may be reused:
- your quadratures of J, I (round 4 above the axis, round 6 below);
- your Theorems 37, 38;
- your sums with a direction (round 9);
- `law_up.py` (round 10);
- the round 11 scripts.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

All of §3 of the briefs for rounds 6–11 applies. New:

- **Theorem Y′ near the sector Σ(x).** The excluded sector is closed. Test κ just outside it (distance 10⁻³ … 10⁻¹) and, as a control, inside it. Inside, the formula should fail for the full series and hold for the tail Σ_{n≥k} with a line k poles higher.
- **Members near the boundary of Theorem 89:** κ̂ → −½, and y → qⁿ. Both sides have nearly coinciding poles there. Work at enough digits to separate them, and report the distance.
- **The pairing of directions.** μ = e^{2πiα} ↔ ν = e^{2πiα/x}. The wrong pairing (ν ↦ 1/ν, or α ↦ −α/x) is the control, and it must be tested at points z where it can fail. At z = −1, −1/R² it cannot (round 9, 1.14).

## 4. What to test, in order of priority

**Priority 1: v35 and v88 (the inputs of Theorem 100 and of the law below the axis).**

- **Theorem Y′ of v35.**
  - Read the proof, including Lemma L (i), (iii), the parallel lines, and the sector Σ(x) = −(x + 1)/2 + cone(ib, −1, −x).
  - Numerically: three x of the upper half-plane (one with |x| > 2, one with Re x < 0); κ outside Σ(x) at distances 10⁻¹ … 10⁻³ from its boundary; κ inside with the full series (control: should fail) and with the tail.
  - Point c₀ = ½, the case Theorem 100 uses: confirm numerically that κ = (x + 1)/2 lies outside Σ(x) for the x tested, and that the formula holds approaching it.
- **Proposition M (iii) of v35** (ν·J₀ meromorphic in x with poles at most those of ν). Read it. Test the continuation of J₀ in x along two paths around a pole of ν, and check that the poles of ν·J₀ are the predicted ones and no others.
- **Theorem 89 of v88, steps 0–1, and its inputs.**
  - Read steps 0–1 of the proof.
  - Read and test numerically:
    - Theorem 78 of v81;
    - Lemma P51 of v84;
    - Lemmas P56 and P57 of v88: the shift of the line across one kernel pole, at a point v88 did not use;
    - Lemma P59 of v88 (κ_y), against the closed form of v91;
    - Lemma P58 of v88 (the lines of v55, v56 are the continuations): at a new x.
  - Proposition Q (i) of v30: one test below the axis, if not covered above.
- **Theorem 89 at new members.** Four members not among the seven of v88 §5:
  - two with κ̂ within 0.05 of −½;
  - one with y within 10⁻² of q;
  - one with y within 10⁻² of q².

  Two x below the axis, generic directions α. Control: the wrong pairing.

**Priority 2: v87 and the pairing.**

- **Theorem 88 of v87:**
  - the law of the pair off the lattice, direction by direction, at four z off the lattice and three α;
  - the wrong sign of the pairing must fail (v87: by 0.3 to 4);
  - report the smallest failure margin you find.
- **Theorem 84's pairing**, at those z (round 9 could test only z = −1, −1/R²). If Theorem 88 holds there with the right pairing and fails with the wrong one, Theorem 84's pairing is settled.
- **v87's continued relation of the kernel integral** (the one v88 later proved as Lemma P56): one more x.

**Priority 3 (only if time remains): Zwegers 2012.** If you can reach S. Zwegers, *Mock Maass theta functions*, Q. J. Math. 63 (2012) 753–770, compare the definition of Φ_{a,b} and the transformation formula with their quotation in Bringmann–Lovejoy–Rolen §2.3 (arXiv:1603.01783). If you cannot, say so; do not spend time searching.

## 5. Deliverables

- `psi_star/stress12a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v12a.md` in the format of round 11, with a separate section **Readings**.
- Work on a branch `stress-test-v12a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v30.md` (Proposition Q), `v34.md`, `v35.md` (Theorems Y, Y′, Lemma L, Proposition M);
- v79–v84 (sums with a direction; Theorem 78 in v81, Lemma P51 in v84), `v87.md`, `v88.md`, `v90.md` §0 item 2, `v91.md` (κ_y in closed form), `v96.md` §4 (the chain);
- the reports of rounds 9 and 11 (`docs/psi-star-stress-test-v9.md` 1.14, `-v11.md` "Readings" and "Not tested").
