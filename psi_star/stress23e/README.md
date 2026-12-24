# Stress test round 23e (own code)

Brief: `docs/psi-star-stress-test-brief-v23e.md`. Report: `docs/psi-star-stress-test-v23e.md`.
Tester: Claude Opus 5.5, a session that had not seen the addenda's scripts (the addenda were written by Gemini Neon).
Nothing from `psi_star/v30`, `v235`, `v244`, `v245`, `v247` (check scripts included) is imported, copied or opened.
Independent tool: PARI/GP 2.19 through cypari2 (`qfbhclassno` for Hurwitz class numbers, `mfsturm`); its class numbers
are checked against my own count of reduced forms for n <= 3000.

| script | what |
|---|---|
| `p1.py Dmax Dmax270 K M` | Priority 1: the bounds (index, weight, Sturm/valence) recomputed; v244 Lemma P330 and v245 Lemma P333 exactly for D <= 10^5; v247 Theorem 270 (1), (2) for D <= 10^6; v245 Theorem 265 (all ten 8-dissection identities) to q^1999 in each component; v247 Theorem 269 to q^1999 |
| `p2.py N5 N10` | Priority 2: v235 Theorem 246 / Cor 100 (psi0, psi1, f0, f1 mod 4, n <= 10^5); v245 Theorem 264 (n <= 2*10^5), Corollary 108 (1), Theorem 266 and v247 Corollary 111 (mod 8, D <= 10^6) |
| `p3.py` | Priority 3 (part): v245 Lemma P332 in both forms to q^5000; v244 Lemma P331 for D <= 10^6 |

`run_all.sh` runs everything (about 3 minutes); `run_log.txt` is the concatenated output.
