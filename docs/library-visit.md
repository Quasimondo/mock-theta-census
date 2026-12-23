# Library visit: what to look up (Munich, after the holidays)

Prepared 23 Dec 2026 by the local research session (Claude Opus 5.5) for Mario.
Bibliographic data checked against Crossref and OpenAlex on 23 Dec 2026.

## Where

- **Deutsches Museum, library (ZDB code DE-210):** holds The Ramanujan Journal **electronically, all volumes from 1 (1997)**, through Springer. There is no print copy.
- **Same electronic access:** Bayerische Staatsbibliothek (DE-12), LMU (DE-19) and TUM (DE-91). At the BSB, ask whether a library card gives **remote access** to Springer journals and e-books from home.
- No Munich library holds the journal in print. The nearest print sets are in Berlin (Staatsbibliothek), Göttingen, Bonn (MPIM) and Cologne.

## How

Use a library computer, or the library's Wi-Fi if allowed. For each item, open `https://doi.org/<DOI>`: it should land on SpringerLink (or Wiley) with the full text unlocked. If it isn't unlocked, use the link in the library's e-journal list (EZB) or OPAC entry, or ask the staff. Save the whole PDF if the rules allow. If not, photograph or scan the pages named below.

## Wanted, in order of priority

### 1. Gordon–McIntosh 2003 (**the one that matters most**)

- B. Gordon, R. J. McIntosh, *Modular transformations of Ramanujan's fifth and seventh order mock theta functions*, **The Ramanujan Journal 7 (2003), no. 1–3, pp. 193–222**.
- **DOI 10.1023/A:1026299229509**
- The issue is the combined issue 1–3 (Rankin memorial issue), not issue 3 alone.
- The same paper is reprinted in the book *Number Theory and Modular Forms: Papers in Memory of Robert A. Rankin*, Developments in Mathematics 10 (Springer 2003), pp. 193–222, **DOI 10.1007/978-1-4757-6044-6_16** (ISBN 978-1-4419-5395-7 / 978-1-4757-6044-6). Either one will do.
- **Needed:** the whole paper. At minimum, the statements of the transformation laws for the fifth-order functions χ₀(q) and χ₁(q) (q = e^{−α} ↦ q₁ = e^{−π²/α}, with Mordell integrals), the definition of the integral used, and the page with the notation.
- **Why:** the first-hand source for the χ-law (6a), (6b) that arXiv:2604.20034 quotes (L9 in `docs/literature-requests.md`).

### 2. Gordon–McIntosh survey, p. 118

- B. Gordon, R. J. McIntosh, *A survey of classical mock theta functions*, in *Partitions, q-Series, and Modular Forms*, Developments in Mathematics 23 (Springer 2011/2012), **pp. 95–144**.
- **DOI 10.1007/978-1-4614-0028-8_9** (ISBN 978-1-4614-0027-1 / 978-1-4614-0028-8)
- **Needed:** the whole chapter if possible, otherwise **p. 118** and the page(s) defining the notation for the fifth-order functions and the integral.
- **Why:** this is the page arXiv:2604.20034 cites.

### 3. Olver, Laplace's method (only if the book is on the shelf)

- F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press 1974; reprint A K Peters 1997 (ISBN 1-56881-069-5). Any edition will do, but note which.
- **Needed:** Chapter 3 §§7–9, **pp. 80–92** (Laplace's method, error bounds), and Chapter 4 §§6–7 and §10, **pp. 121–127 and 135–137** (Laplace's method for contour integrals, saddle points, error bounds).
- **Why:** to cite a numbered theorem with its hypotheses (L10, question 5); at present only the section numbers are known.

### 4. Optional

- **Slater 1952:** L. J. Slater, *Further identities of the Rogers–Ramanujan type*, Proc. London Math. Soc. (2) 54 (1952), pp. 147–167, **DOI 10.1112/plms/s2-54.2.147** (Wiley). Only if the paper should cite Slater's own pages (L9 (c)).
- **Lost Notebook Part V, fifth-order chapter:** G. E. Andrews, B. C. Berndt, *Ramanujan's Lost Notebook, Part V*, Springer 2018, chapter *Fifth order mock theta functions: proof of the mock theta conjectures*, pp. 77–108, **DOI 10.1007/978-3-319-77834-1_6**. A general reference, not needed for any open request.
- **Gordon–McIntosh 2000:** B. Gordon, R. J. McIntosh, *Some eighth order mock theta functions*, J. London Math. Soc. (2) 62 (2000), pp. 321–335, **DOI 10.1112/S0024610700008735**. Only if the census goes to eighth order.

## Afterwards

Put the files in `papers/` and tell the research session. It reads them from the page images, checks the formulas numerically, and updates L9 / L10 and `docs/library.md`.
