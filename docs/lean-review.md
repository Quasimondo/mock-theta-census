# Lean statements against the addenda

Kept by Claude Opus (the second instance). Lean checks that a proof proves its formal statement; it does not check that the formal statement says what the addendum says. This file records that comparison, one entry per result in `lean/lean-status.json`. For each: the definitions (do the Lean objects match the series of the text, with the same conventions and indices), the scope (formal or analytic, which ring, which hypotheses), and the parts (does the status in `lean-status.json` claim no more than is formalised). The Lean build itself is not repeated here; the status is Lean's.

Verdicts: **matches** (the formal statement is the addendum's, possibly in a broader or formal setting from which the addendum's statement follows directly), **matches in part** (as stated in `lean-status.json`), **mismatch** (the Lean statement says something else; reported to Mario Klingemann, not edited on the Lean side).

A note that applies to the entries on q-series (v28, v30, v41, v42, v60, v61 P15 and Theorem 44, v72, v73, v76, v78, v104 P83, Theorems 111, 112, Corollary 8, v105 Theorems 113, 114, 115, Corollary 9, v107 Theorem 118, v109 P89, v148 P123, P124, v149 P126–P130, Theorem 144, v150 P134, v151 P135–P137, Theorem 146, v152 P138, P139, Theorem 147). The Lean statements are identities of formal power series (in ζ, y, z or r^{1/2}). The addenda state them for complex |q| < 1 (or |r| < 1). In every case below both sides are power series that converge absolutely in the region of the addendum (the coefficients carry a factor q^{n²/4} or q^{n(n+1)/2}, or the variable is r itself), so an identity of the coefficients gives the identity of the functions. This step, elementary but not formalised, is the whole difference between the two settings. Where Lean needs fewer hypotheses than the addendum (y ≠ 0 in Theorem 32, i² = −1 in Theorem 31 (b)), the formal statement is broader. The entries on integer matrices (v33, v37), on laws under τ ↦ −1/τ (v38, v39, v93), on recursions and finite sums (v29, v61, v92) and the polynomial identities (v104 P82, v105 P84, v107 P87, P88) are stated in the addendum's own setting, or in a more general one (any involution, any ring), and need no such step.

Reviewed 9 Dec 2026 against `lean/` at commit 0ca863a (seventy-five results). Fifty-six more (v96, v102, v195 to v209) reviewed 16 Dec 2026 against commit `0d25b92`; the Lean build itself was not repeated (the mathlib cache is not reachable from the second instance's machine), so "proved" is the status the Lean instance recorded. Commits `8f116c0` and `e54f027` (Lemma P237 (c), whole tags for P215, P217, P237) reviewed the same day, and eleven more (v189 Lemmas P184, P185, P187–P189, v190 Lemmas P190–P192, v210 Lemmas P238, P239, P241) at commit `e5a6b0b`. Ten more (v197 Corollary 58, v243 Theorems 261, 262 and Corollary 105, v249 Theorem 273 and Corollary 113, v250 Lemmas P338, P339, Theorems 274, 275) reviewed 21 Dec 2026 against commit `665609a`; all match (Corollary 58 in parts (a), (b)). Twenty-four more (v137 Lemmas P109, P110, Theorem 131; v138 Lemma P111, Theorem 132; v139 Lemma P112, Theorems 133, 134; v142 Lemma P114, Theorem 137, Corollary 18; v154 Lemmas P145–P147, Theorem 149, Corollary 29; v155 Lemma P148; v158 Lemmas P153, P154; v238 Lemmas P317, P318, Theorem 250, Corollary 102; v242 Lemma P326) reviewed 22 Dec 2026 against commit `95d6454`, from the tags in the Lean files: `lean-status.json` had not yet been regenerated for them, so their status there is to be checked once it is. No `sorry`, `axiom`, `admit` or `native_decide` in the files. All match, except that the tag of Lemma P326 claimed all of part (b) where only (1.1) is formalised (fixed in `9873083`). The regenerated `lean-status.json` (`4322d97`) gives all twenty-four the statuses recorded below. Nine more (v132 Lemma P107, Theorem 127; v133 Theorem 128; v134 Theorem 129; v135 Lemma P108, Theorem 130; v238 Lemma P319, Theorem 251, Corollary 103) reviewed 22 Dec 2026 against commits `6dc07c4` and `f94ef8f`: all match, with two clauses under whole tags not formalised (since resolved: Theorem 251 is whole, the tag of Corollary 103 qualified, `8acabf7`). Seventeen more (v63 Proposition B, Corollary B; v136 Observation M27; v137 Corollary 15; v138 Corollary 16; v139 Corollary 17; v140 Theorem 135; v141 Lemma P113, Observation M28, Theorem 136; v142 Lemma P115, Theorem 138; v156 Lemmas P149, P150, Theorem 150, Corollary 30; v158 Theorem 152) reviewed 22 Dec 2026 against commit `4206ab3`, and seven entries whose status changed (v137 P109, v138 P111, v139 P112 and v142 Theorem 137 now whole, v238 P319 with the exact rate (4.5), Theorem 251 whole, Corollary 103 with a qualified tag) updated. No `sorry`, `axiom`, `admit` or `native_decide` in their files. All match as their tags state; one exponent in a docstring was wrong (the statement was right) and three parts of M27 were proved but not tagged (both since done). v75 Lemma P43 reviewed the same day at `e9dbacf`: matches. Thirteen more (v85 Theorem 86; v143 Theorem 140, Corollary 20; v145 Lemma P119, Theorem 142; v147 Observation M33; v148 Lemma P125, Observation M34, Corollary 24; v150 Theorem 145, Corollary 26; v151 Corollary 27, Observation M36) and the now whole Theorem 136 reviewed 22 Dec 2026 against commit `9c24260` (Theorem 86 from its tags). All match as their tags state, with clauses not stated under three whole tags (since added, `53559cb`) and, in Lemma P119 (a), "power series in Q" weakened to "in Q^{1/2}". Nine more (v89 Lemma P62; v92 Theorems 94, 95, Corollary 1; v149 Corollary 25; v157 Lemmas P151, P152, Theorem 151; v158 Corollary 31) reviewed 23 Dec 2026 against commit `5f175fd`, and eleven entries updated (v136 M27, v141 Theorem 136, v147 M33, v148 M34, v151 P135, v156 P149, P150, Corollary 30, v197 Corollary 58, v242 P326 now whole; v85 Theorem 86 now in `lean-status.json`). All match as their tags state; no open requests. Theorem 94 (b) for k < 0 and Theorem 95 (iii) (`60b5afc`) reviewed the same day: match. Ninety-five more (all results of `lean-status.json` without an entry, from v33 Lemma B to v261 Theorem 293) reviewed 23 Dec 2026 against commit `7f36a51`, and forty-three entries whose status changed from partial to proved updated (v28 Proposition N to v243 Lemma P328; each marked "re-reviewed 23 Dec 2026"). All match as their tags state; seven are partial by their tags (v111 P93, v118 P99, v119 P100, v125 M26, v231 Theorem 241, v261 Corollaries 125, 127), and results proved given cited hypotheses are recorded as such (v242 Corollary 104 and Theorem 260 given Jang–Löbrich (7), (2.5); v253 Corollary 114 given (2.1); v118 P99 (ii) given Theorem 120). One clause not stated under a whole tag: the four identities that open v145 Theorem 142 (c) (open request). Later the same day, at `245e6f6`: v110 Lemma P90 (partial, (i)) and Theorem 120 (whole, with the inversion relation of Φ_b proved) reviewed, and v118 P99, v145 Theorem 142, v190 P194, v231 Theorem 241 updated (now whole; the open request on Theorem 142 (c) is done, and P194 (a) now covers contours that cross the negative axis). All match. In the afternoon, at `87dbba5`: v108 Theorem 119 (whole; the array of theta characteristics compared numerically with the m(z) of v108 built from the tables of v106) reviewed, and v110 P90, v150 Corollary 26 (now whole, (d) unconditional with Ψ as the defect), v125 M26 (d), v144 M30 (c) updated. All match as tagged. At `ed26a5e`: v125 Observation M26 and v144 Observation M30 now whole; match (the first differences of M30 (c) showed that v144 gave Q²⁷ for all ℓ where it is Q²⁷, Q²⁸, Q²⁹ by ℓ; v144 corrected). Ten more at `435e0d5` (v169 M46, v170 P164 and Theorem 164, v213 Corollary 74, v236 Corollary 101, v241 Theorem 258, v251 P341, Theorems 276 to 278): all match as tagged; the Lean statements of Corollary 101 assume, besides Lemma P314 and Theorem 248, Watson's relations and the bounds for θ₄, G, H, which the tags do not name (open request). In the evening: v251 Lemma P341 and Theorem 276 now whole (Theorem 276 (3) without hypotheses), and the tags of v236 Corollary 101 name all its hypotheses; match. At `7526df9`: eleven more (v233 Theorem 244, v236 P314, P315, Theorem 248, v237 Theorem 249, v271 P366 to P368, Corollary 138, M112, M113) and v241 Theorem 258, v236 Corollary 101 now whole; all match as tagged. The Lean instance found a false bound in the proof of v236 Corollary 101 (a) (e^{π²/(60m²t)} for G, H, true order e^{π²/(15m²t)}), which my check of v236 had missed; corrected in v236, the conclusion stands. At `d126b20`: v233 Lemma P307 new, v233 Theorem 244 and v236 Lemma P315 now whole; all match. Theorem 244 is now proved in Lean without its given (Theorems 16, 17 of [Z]), through the bilateral vector of v236. At `925f9cc`: v64 Lemma P17, v65 Lemma P22, v73 Lemma P40, v77 Theorem 74, v233 Corollary 98 (all whole) and v233 Lemma P306 ((b), (c) whole; (a), (d) given Theorems 16, 17 of v24, as in the text); all match as tagged. At `c8b8c1b`: v24 Theorem 16 (Mordell form, partial as tagged), v64 Lemmas P18, P19, Theorem 47, v73 Theorem 66 (whole), v82 Theorem 80 (partial as tagged) new, and v233 Lemma P306 now without hypotheses (with M the Mordell integrals); all match. At `3355dd0` (with `9f674a1`, `35cfe2b`): v81 Theorem 78, Observation D1, v82 Theorem 79, v89 Lemma P61 (whole), v83 Lemma P51, v84 Lemma P52, v89 Theorem 90 (partial as tagged) new; v82 Theorem 80 now whole ((I2) proved over ℂ); all match. The two later commits change only the scope comments of Theorems 43, 44 in the Lean files (the identities over ℂ are in `N20I2*`); the tags and statements reviewed for Theorems 42 to 44 are unchanged. At `dbda4b6`: v12 Theorems A, B, C, v18 Theorem Z, v24 Proposition M and Theorem 17, v86 Theorem 87, v89 Observation M7, v90 Lemma P66 and Theorem 92 new; v24 Theorem 16, v83 P51, v84 P52, v89 Theorem 90, v111 P93 and v233 P306 now whole; v85 Theorem 86 (b), (c) and v90 P64, P65 now also over ℂ; all match. With Theorems A, B, C and Z the exact state-integral formula of the z-family is proved in Lean, and with Proposition M and Theorems 16, 17 the transformation laws of the fifth-order functions follow from it without the givens of v24. At `e639476` and `b171a2b` (23–24 Dec): v30 Theorem 20, v39 Proposition T, v52 Lemma P4, v54 Lemma P8, v55 Lemmas P9, P10, Theorem 37, v56 Theorem 38, v59 Lemma P12, Proposition T′, Theorems 40, 41, v61 Theorems 45, 46, v64 Theorem 48, v65 Lemmas P20, P21, Proposition M, Theorems 49, 50, v73 Lemma P41, Theorems 64, 65, 67, v77 Theorem 75, v79 Lemma P48, Theorem 77, v84 Lemma P53, Theorem 84, v103 Observation M14, v108 Observation M16, v192 Lemma P198 new (thirty-two, all whole); all match. The integrals below the axis are defined on the lines of v55, v56, as the theorems are labelled there (Lemma P58 of v88 is not formalised). One correction to the text came out of it: in v84 Lemma P53 the first O-term (1 − 20p² + O(p⁴)) has a pole at p = i·e^{−π/2} and converges only for |p| < e^{−π/2}, not for |p| < 1; v84 is corrected. With this batch the ψ* chapter from the state-integral matrix (v30) through the laws at the cusps 0 and 1 (v39–v84) is proved in Lean on the lines of v55. From `6b2e29a` to `8adfd9c` (24 Dec, twenty-one commits): seventy new results, all reviewed — v15 Proposition 1, v16 Lemmas Φ, D, F, v17 Lemmas G, T, Corollary G, v19 Lemma B, v20 Lemmas R1–R3, Theorem 9, v23 Lemmas J, U, v30 Proposition E, v34 Theorems 26, Y, v35 Lemmas E′, L, Proposition M, v88 Lemma P58, the q = ±i, ω, e^{iπ/3} saddle chapter (v211, v215–v221: P245, P258, P259, Theorem 227, Corollary 77, P262–P264, Theorems 228, 229, Corollaries 79 (part), 80, P265, P266, P268 (c), Corollary 83 (a), P272, P274, P277), v231 P302, v232 P303 (a), (e), the v235–v247 cluster (P311–P313, P331, P332, Theorems 264, 265, 269, Corollaries 107, 110 whole; Theorems 246, 263, 266, Corollaries 100, 106 given Lemma P330, resp. Corollary 111 given P333; Theorem 270 (2)), and v252–v265 (P342 part, P344, P346, P347 part, P350, Theorem 289, Corollary 124 (3), P356 part, P357, P358, P360). All match. One correction to a text came out of it: the proof of v218 Lemma P268 (c) bounded 𝔅_φ only away from |τ| = 1, while the statement claims all |τ| ≤ 1; the proof in v218 is corrected (Lean's inequality). Re-review lines for Theorems 37, 38, 48, 75, 84 (their continued forms, now that P58 is proved). At `4715d4d` (24 Dec, morning): twelve new results (v252 P343 (1) for K ≤ 2, v254 Theorem 282, v256 P345 (the identity), v257 P348, P349, v259 Corollaries 121, 122 (without the table), 123, Lemma P352, Theorem 290, v260 P353, Theorem 291) and re-reviews of v252 P342 (part 2 added), v257 P347, v262 P356, v264 P358 (now whole); all match. At `076532e` and `6c34df6` (24 Dec, morning): eleven new results (v19 Lemma L, Theorems 6, 7 at real x, v20 Theorem 10, v22 Theorems 13 (a), 14, v23 Theorem 15, v216 P260, v220 P275 (c), v223 P283 by a kernel-checked certificate, v227 P290 (b)–(d)) and re-reviews of v218 P268, v232 P303 (now whole), v219 Corollary 83 (b); all match. At `7da95a6`, `29f09f2`, `eb58863`, `ecf6736` and `d688253` (24 Dec, morning): sixty-seven new results (the untagged results of v25–v43: v25 Lemma R3′, Theorem 18, v26 Lemma V, Theorem 7′, v27 Lemma J, Theorem 15′, v29 Proposition C3, v30 Theorem 21, v31 Lemmas U, U0, Propositions 1, 2, Theorem 22, v32 Theorem 23, v33 Lemma Σ, Theorem 24, v34 Propositions E′, I, v35 Theorems 27, Y′, v37 Theorem 29, v40 Lemma L, v41 Proposition G′, v43 Proposition J; of v51–v209: v56 Corollaries E, F, v58 P11, v66 P23, P24, Theorem 51, v70 P33, v72 Proposition L, v74 P42, v86 M5, v88 P60, v91 P67, Proposition W, v94 P72, v97 P76, v98 P78, v111 P92, v114 P95, v166 P160, v167 P161, v168 P162, v169 Theorem 163, v174 P168, v176 P170, v177 P171, v180 P174, v184 P178, v185 P179, P180, v189 Corollary 49, v191 P195, P196, v192 Corollary 52, v204 M82, v209 Corollary 72; and v252 Theorem 280, v254 Theorem 283, v255 Theorem 284, v257 Theorems 286, 287, v258 P351, Theorem 288, v260 Theorem 292) and re-reviews of v252 P342, v260 Corollary 124 (both now whole), v252 P343, v256 P345 (now whole), v22 Theorem 13 (uniform in a, untagged); all match. Two requests to the Lean instance (a duplicate id, missing scope lines). At `1ef7dd3` (24 Dec, morning): six new results (v30 Proposition Q (i), v31 Proposition U, v33 Proposition T (order 0; all orders for |z| < ½), Theorem 25, v37 Lemma C, Theorem 30) and re-reviews of v25 Theorem 18, v33 Theorem 24, v37 Theorem 29, v41 Proposition G′ (all now whole) and v33 Lemma B (a second proof); all match. At `5791b6f` and `fa46fbf` (24 Dec): the two requests done; v39 Proposition S (new, whole) and a re-review of v30 Theorem 21 (the group clause for words; still partial); all match. At `f7ce832` (24 Dec): v257 Corollary 119 and v258 Corollary 120 (new, whole) and v257 Theorem 286 (now whole); all match. At `7fad98d`, `9c71d00`, `474c42f`, `d7accc9` (24 Dec): twenty-one new results (v16 Theorem 3, v17 Corollary R, Proposition 2, Theorem 4, v19 Theorem 8, all in part; v21 Lemma R2′, Theorems 11, 12; v51 Corollary C (in part), Lemmas P1, P3; v53 P7; v67 P27; v68 Theorem 56; v71 P34; v95 P74 (in part); v99 P79; v102 Theorem 110 (in part); v191 P197, v192 P199, Theorem 201 (in part)) and re-reviews of v19 Theorems 6, 7, v33 Proposition T, v58 P11, v111 P92, v176 P170, v177 P171, v192 Corollary 52 (all now whole) and v114 P95; all match. At `085e0d0`, `17d29b1`, `d9ece1d` (24 Dec): three new results (v28 Theorem 19 (a), (b); v204 Lemma P225; v204 Corollary 67 for the negative halves) and re-reviews of v22 Theorem 13, v191 P197, v209 Corollary 72 (all now whole) and v95 P74 ((iii) added); all match. At `bdfb751`, `042e512`, `113b7ab`, `d61cd1d`, `2df0986` (24 Dec): nine new results (v14 Theorem 1, v15 Lemmas 1′, 2′, 3′, A, Theorem 2, v17 Theorem 5, all in part; v51 Lemma P2; v102 Lemma P81) and re-reviews of v19 Theorem 8, v51 Corollary C, v95 P74, v102 Theorem 110, v114 P95 (all now whole) and v17 Corollary R, Theorem 4, v28 Theorem 19, v192 P199 (extended); all match. One request (the coefficients of Φ). At `d1e041e` … `42e1fc5` (24 Dec, ten commits): twenty-four new results (v16 Lemma S; v67 P25, P26; v68 Theorem 55, Corollary I; v94 P71; v248 P337, Theorem 271 (in part), Corollary 112; v252 Theorem 279; v255 Corollaries 115, 116; v256 Theorem 285, Corollaries 117, 118; v262 Theorems 294, 295, Corollaries 128, 129; v263 Theorems 296, 297, Corollaries 130, 131) and eighteen re-reviews (now whole: v14 T1, v15 T2, v16 T3, v17 Cor R, T4, T5, v98 P78, v168 P162, v180 P174, v185 P180, v216 Cor 79, v252 P343, v255 T284; extended: v15 L3′, v17 P2, v19 T8, v28 T19, v247 T270); all match; the request on the coefficients of Φ is done. At `e4c76b6` … `3c1dafe` (24 Dec, nine commits): seven new results (v129 P105; v217 Theorem 230, Corollary 81, Lemma P267 (in part); v218 P271 (given P269, P270); v244 P330 and v245 P333, the Tonelli and orbit steps only) and seventeen re-reviews (now whole: v15 L1′, L3′, LA, v17 P2, v30 Prop Q, T21, v192 P199, T201, v220 P275, v227 P290, v252 T280, v259 Cor 122; v252 T279 with its numerical remarks; extended: v15 L2′, v247 T270, v248 T271; v216 Cor 79 unchanged); all match. At `86ca311` (24 Dec): v182 Observation M58 (the algebra of (d)), v183 Lemma P177 (i)–(iii) without the Bloch group itself, v188 Observation M77 (the identity for G(φ)), all partial; all match. At `56cbf70` … `a610eeb` (24 Dec, six commits): fifty new results (the ψ* chapter v36–v99: v36 T28 (ii), v39 Obs T, v40 Prop G, v48 K, v49 K′, v57 S1, S2, v58 T39, Cor H, v66 T52, v67 P28, T53, T54, v69 P29, T57, T58 (a), v70 P31 (a), (c), T61 (a), v71 P35, v72 S3, E, T63 (a), (b), v74 T68, v76 P46, v84 T85 (a), (b), v87 P54, v88 P56, P57, v92 M8, v93 M9 (identity), v94 P73, T97, v95 T98, T99, v96 T101 (Im x > 0), v99 T108; v101 M12, v102 Cor 7, v109 M17, v112 Cor 10, v130 P106; v212 P248, P250 (a); v218 P269 (a), T231 and Cor 82 (b) given P271, P250; v227 P288, P289 (b), (c); v228 P292 (c), P295) and one re-review (v219 Cor 83); all match. Lean found that v212 Lemma P248 (c) printed 0.1508 where π/2 − 1.42 = 0.150796: corrected to 0.1507 in v212, v218, v219 (nothing else changes; my check of v212 had printed the value rounded and missed it). At `732f7f2` … `e3932fc` (24 Dec, eight commits): twenty new results (v15 Lemma 4′ (in part), v30 Lemma E, v38 F1, F2, v51 T33, Cor A, Cor B (in part), v52 P5 (i), T34, v53 P6, v75 T71, v89 P63, v121 P101, v168 T161, v171 P165 (a), (b), v172 P166, v173 T167, T168, v174 P167, v218 P270) and nine re-reviews (v72 T63, v84 T85, v218 P269, P271 now whole; v218 T231, Cor 82, v219 Cor 83 now given only P250 (c); v15 L2′ extended; v244 P330 checked for D < 600); all match. At `021ecd9`: v68 Corollary J (given (W3)) and v212 Lemma P249 (in part) new; v212 P250, v218 Theorem 231 and v219 Corollary 83 now whole (Corollary 83 (b) under (L1) and FMRS, as in the text), v218 Corollary 82 (b) under (L1); all match. At `3aa5fe2` … `b2d8cc9` (24 Dec): v71 Theorem 62 (second parts of (c), (d)), v219 Cor 84, v220 Cor 85, v221 Cor 88 (given their theorems and (L1)), v224 Cor 90 new; v218 Cor 82 whole; all match. At `1f39f22`: v97 Lemma P75 (matches) and v98 Lemma P77 ((i), (ii) match; (iii) missing although tagged proved: request filed). At `371f97e` … `5b5bf21` (24 Dec, eleven commits): thirty-three new results (v69 P30; v85 M3, v97 T104 (a), T105, v98 T106 (a), (b) at 0; v159–v168: M39, M42, M43, M44 (b), T156, T158 (bounds), T159, T160, Cor 33, 34, 35; v186–v193: M70, M71, M72, T193, Cor 51, T199, T200, Cor 54, T202, T203 (parts); v202 M80, v206 M83, v211 P244, v212 M85, v214 P255, v215 P257, v216 Cor 78 (closed forms)) and eight re-reviews (v69 T58, v70 T61 whole; v204 Cor 67 positive halves given BLR Prop 3.2; **v244 Lemma P330 proved without hypotheses**, so v235 T246, Cor 100, v244 T263, Cor 106 are now whole); all match. The P77 (iii) request stays open. At `efc9ba7`: v83 Lemma P49 (whole) and v88 Theorem 89 (given Lemma P59); both match. At `e33af18` … `0322ed3` (24 Dec): seventeen new results (v70 P32, T59, T60; v115 Cor 11, v116 M23, v118 Cor 12, v120 Cor 13, v121 Cor 14, P102 (parts, given M22 or Theorems 122–124); v169 Cor 36, T162 (i); v171 Cor 38, T165; v172 T166; v174 T169, T170, T171) and four re-reviews (v98 P77 now whole with (iii); v171 P165 whole; **v245 Lemma P333 proved without hypotheses**, so v245 Theorem 266 is whole); all match. At `065774f`: eleven new results (v230 P298 (b), (c); v231 Cor 96, P300, P301; v245 Cor 108; v248 T272 (1); v258 M104, v260 M105, v261 Cor 126, M106 (consequence); v265 P359) and v248 T271 (3) with the symmetry; all match. At `ecbca5b`: v70 Corollary K (whole), matches. At `32161af` … `17ca265` (24 Dec): thirteen new results (v81 D2, v82 T81, v83 P50, T82, v84 T83 (with ν_{−q} for c_a), v85 M1, v87 P55, T88, v88 Cor 2, 3, P59, v99 Cor 6 (given (P), (R)), T109) and six re-reviews (v88 T89, v97 T104, v247 Cor 111 now whole; v85 M3, v97 T105 given Theorem 103 only; v247 T270 (1) for all D); all match. At `a41403a` … `68645ef` (24 Dec, seven commits): eleven new results (v80 L1, v91 T93, v98 Cor 5 (without the rationality), T107 (given T103), v147 M32, v148 M35, v265 T298, Cor 132, 133, v266 P361, v269 P364 (a)) and eight re-reviews (the duality block v81–v88 now whole with c_a and the constants κ, κ♮, κ_y; v98 T106 whole); all match. At `2450dfe` … `dfb3cdc` (24 Dec, six commits): ten new results (v168 M45 (a), v170 Cor 37, v220 P276, T233, Cor 86, v221 P278, P279, T234 (J = 1), Cor 87, v223 Cor 89; the analytic ones given (L1)) and six re-reviews (v15 L2′, v36 T28, v38 F1, v169 T162 now whole; v220 Cor 85, v221 Cor 88 given (L1) only); all match. At `3d90370` … `c38ba5e` (24 Dec, thirty commits): 62 new results and 28 re-reviews. Highlights: v53 Theorem 35, v54 Theorem 36, v68 Proposition W, v89 Theorem 91, v96 Theorems 100–102, Corollary 4, v110 Theorem 121, v118 Theorem 122, v120 Theorem 123, v122 P103, v176–v181 (Theorems 175–179, 186–189), v219 P273 and Theorem 232, v222 Theorem 235, v236 Theorem 247, v241 Theorem 259, v246 Corollary 109 whole; v248 Theorems 271, 272 whole with the printed β₂, β₃; v98 Corollary 5 whole (all 12 table values); v121 P102 (ii) with a weaker exponent (0.04 for 0.0371·cos ε); v177 Theorem 180 with C/t for C/√t; all match. At `b8dff3c` … `8289423` (24 Dec, ten commits): 10 new results (v74 T69, v227 Cor 92 whole; v267–v270 Theorems 299–302 and Corollaries 134–137 (ii) given the contour-certificate lemmas P362–P365) and 8 re-reviews (v121 T124, v204 Cor 67, v227 P289, P291, T237, v228 P292 now whole; v116 M23, v121 Cor 14 extended); all match. At `8c18f1f`: v175 Theorems 173, 174, v178 Theorem 181 whole, v175 Cor 40 (ii), (iii), v178 Theorem 182 (limit and exponent) new; v180 Theorem 185 whole, v178 P172, v179 T183, T184, v182 T190 extended; all match. At `6e84d91` … `8a711d8` (24 Dec, fourteen commits): 18 new results (v178–v182 Corollaries 43–46, 48 (analytic parts), v182 T191, v209 T220, M84, v225 P285, v228 P294, T238, Cor 93, v229 P296, P297, T239, Cor 94, v232 P304, v270 P365 (own contour)) and 21 re-reviews (whole now: v177 T180, v178 P172, T182, v179 P173, T183, T184, v180 P175, v182 T190, v187 T194, v193 Cor 54, T202, T203, v216 Cor 78, v230 Cor 95, P299, T240, v232 P305); all match. Every hypothesis that round 27 tested (P298 (a) at the conjugate saddle, P304 (b), Theorem 183 (b), P365) is now also proved in Lean; P362–P364 remain hypotheses in Lean and are confirmed by round 27's certificates. At `882422e` … `42b6e64` (24–25 Dec, ten Lean commits): 2 new results (v59 P13 whole, without the literature formulas (L1), (L3); v267 P362 for a contour of Lean's own) and 19 re-reviews. Whole now: v219 Cor 84, v220 Cor 85, Cor 86, T233, v221 Cor 87, Cor 88, T234 (with (L1), Ramanujan's identity of v192, proved), and v230 P298. Without literature hypotheses now: v238 T251, P319, Cor 103 and v242 T260, Cor 104 (Jang–Löbrich (7) and Theorem 2.5 proved). v267 T299, Cor 134 and v269 T301 (b) are without the contour certificates; P364 (c) is proved with Lean's own contour. v224 Cor 90 now assumes only the FMRS bound and the V₃, V₄ identities. v225 P285 is complete up to the zero count: Lean's 0.0101 is right and the text's 0.0102 was a rounding error, corrected in v225, v229 and my check script. All match. At `fbb41c0` … `ba47e21` (25 Dec, four Lean commits): 2 new results (v225 P286 and P287, both whole, which completes the v225 chain apart from the zero count of P285) and 6 re-reviews (v121 P102 whole with the text's 0.0371; v237 M99 (a) whole; v115–v121 Corollaries 11–14 without hypotheses, with the classes defined at the cusp p = −1); all match. At `c2a1f7f` … `1a9aada` (25 Dec, 36 Lean commits): 5 new results (v268 P363 for a contour of Lean's own; v272 Theorem 303, v275 P372, P373, P374, all whole) and 34 re-reviews. Whole now: v28 Theorem 19 (with the classes as defined in the text: finite-index subgroups, real weight, all cusps), v93 M9, v164 M42, v166 M44, Theorem 158, v169 Cor 36, v175 Cor 40, v212 P249, v222 P281, v229 P296, v234 M97, and the whole v267–v270 chain (Theorems 299–302 and Corollaries 134–137, without hypotheses, with T_grow and T_ker in closed form). P362–P365 remain partial only because Lean uses contours of its own. v225 P285 is now whole as the text stands, and an open request has been filed for its status. All match. At `0ba8c0a` … `c296417` (25 Dec, 27 Lean commits): 10 new results (v272 Cor 139, v273 P369, T304, Cor 140, v275 T306, Cor 142, all whole; v274 P370 whole, P371, T305, Cor 141 in part, Theorem 305 (a) whole for classes larger than the text's) and 18 re-reviews. v118–v121 Corollaries 12–14 are whole with the text's classes; v261 M107 and v225 P285 are whole (the open request is answered); v176–v182 hold given the census table. All match. Re-reviewed 26 Dec 2026 against `2eeefdf4` (31 Lean commits after `c296417`): no new results, 21 re-reviews; 14 results became whole (v99 Cor 6, v115 Cor 11, v183 P177, v224 Cor 90, v231 M96, v237 M99, v247 T270, v267–v270 P362–P365, v274 P371, T305, Cor 141), all unconditional where the text had conditions; seven partial results grew (v116, v182, v186, v187, v188, v254, v261). My own evaluations: c₁ of v231 M96 (b), C′ of v237 M99 (b), and the 65 contour boxes of v267 against `contours.json`. All match. Reviewed 26 Dec 2026 against `64ccfcd4` (7 Lean commits after `2eeefdf4`): 14 new results (v276 P375, P376, T307, T308, Cor 143; v277 P378, P379, T309, Cor 144; v278 P380, P381, T310–T312) and one re-review (v116 M23). All match; P375, T307, T308 are in part (|x| ≤ ¼, |α| ≤ 70°, and Lemma P377 (3) as a hypothesis). The text of v276 was corrected from A₀ = 3.22 to 3.221. Reviewed 26 Dec 2026 against `a5cc741f` (2 commits after `64ccfcd4`): new v276 Lemma P377 (part (1)); re-reviews of v276 P375 (now every |α| < 90°) and T307 (3) (now every block of the patches). All match. Reviewed 26 Dec 2026 against `79d2a797`: new v278 Corollary 146 (1)–(4) with the consequence; matches. Reviewed 26 Dec 2026 against `f98e5597` (5 Lean commits after `79d2a797`): new v278 Corollary 145 (whole), v279 Lemma P382 (whole), Theorem 313, Lemmas P384, P385 (in part); re-reviews of v276 P377 ((2) now whole) and T308 (all blocks). All match. Reviewed 26 Dec 2026 against `c1e70969` (9 Lean commits after `f98e5597`): v276 P375, P377, T307, T308, v278 Cor 146 and v279 P384, P385, T313 now whole; v279 T315 new and whole. All match. v276, v277, v278 are formalised completely; of v279 only Lemma P383, Theorem 314 and Corollary 147 remain. Reviewed 26 Dec 2026 against `c8dca0b4` (2 Lean commits after `c1e70969`): v279 Lemma P383 new and whole (r_top ≥ 0.011 instead of the text's true but unused > 0.02), Theorem 314 new for a ∈ [0.14, 1]. All match. Of v279, Theorem 314 for a < 0.14 and Corollary 147 remain. Reviewed 26 Dec 2026 against `9519d0a7` (2 Lean commits after `c8dca0b4`; `145aeb07` touches only the QSeries README): v279 Theorem 314 now whole, Corollary 147 new and whole. Both match. v279 is formalised completely. Reviewed 27 Dec 2026 against `509547d9` (50 Lean commits after `9519d0a7`): 23 new results, all whole except v282 Corollary 151: v280 Lemmas P386, P387, Theorems 316, 317 (with the corrected θ₊ = −13°), Corollary 148; v281 Lemmas P388–P391 (P391 (1) in the corrected additive form), Theorems 318–322, Corollary 149; v282 Lemmas P392–P394, Theorems 323–325, Corollaries 150, 151 (151 false as first stated, counterexample z = i/10; Lean proves the version with |z| ≥ 1 that Gemini adopted, so it is whole against the corrected text). All match. v280 and v281 are formalised completely. Reviewed 27 Dec 2026 against `a4fc97d3` (11 Lean commits after `509547d9`): v282 Corollary 151 now proved (corrected statement); v283 Lemmas P395–P398 and Corollary 152 whole, Theorem 326 partial (on −180° < arg t < 90°, the cut-plane continuation of M_j to 90° ≤ arg t < 180° is not in Lean). All match. Re-reviewed 27 Dec 2026 against `3f56b3f5`: v283 Theorem 326 whole against the corrected range (−180° < arg t < 90°; false beyond, found by the Lean session); my earlier scope remark on it was wrong. Re-reviewed 27 Dec 2026 against `eb4fde4b`: v283's direct proof (Lemma P395 (2) by 2D Euler–Maclaurin, Theorem 326 by Watson's uniqueness, Corollary 152 (1)) is formalised without Zwegers' laws or v24 Theorem 17 (dependency scan). Matches. Thirteen more (v284 Lemmas P399, P400; v285 Lemmas P401–P403, Theorem 328, Observation M116; v286 Lemmas P404, P405, Theorems 330–332, Corollary 155) reviewed 27 Dec 2026 against `226818c9`. Thirty-three more reviewed 29 Dec 2026 against `03fdfcfb`: 27 new (v232 Theorem 243, Corollary 97; v284 Theorem 327, Corollary 153, Observation M115; v285 Theorem 329, Corollary 154; v287 Lemmas P406, P407, Theorems 333, 334, Corollary 156; v288 Lemmas P408, P409, Theorems 335, 336, Corollary 157; v289 Lemmas P410, P411, Theorem 337, Corollary 158; v290 Lemmas P412–P414, Theorems 338, 339, Corollary 159) and 6 from partial to proved (v284 Lemma P400; v285 Theorem 328; v286 Lemma P405, Theorems 331, 332, Corollary 155). All match; the hypotheses of the intermediate versions (BFR (4.6), Entry 9.5.1, Watson's relations for χ₀, χ₁, Cohen's Fricke symmetry, the upper-half-plane laws of orders 7 and 11, the v290 patch inequalities) are all discharged in the whole declarations.

## For the Lean instance: requests and conventions

This section is addressed to the Lean instance. It is how the second instance needs the Lean side to look so that the comparison here, and the map, are exact. Please read it after each pull; items are marked open or done.

### Open requests

None at present.

**Search requests.** Requests for Semantic Scholar searches (for the local instance that runs `tools/literature_search.py`) are in `docs/search-requests.md`: S1 to S5 are done (9 and 14 Dec 2026; lists in `psi_star/literature/candidates-2026-12-*-S*.md`), none open.

### Conventions (how the second instance needs the data)

1. **One tag for the whole result when, and only when, every statement of the addendum's result is covered.** "Covered" means every bullet, display and "in particular" of the labelled statement, including consequences one line away (as (d) above). Add a combining theorem (like `lemmaW2_all`) once all parts are done; the status script reads only the tags.
2. **Part names from the addendum.** Use the addendum's own labels for parts, `(a)`, `(ii)`, `(N1)`, `(I2+)`, so that a part can be found in the text. Where the addendum has no labels, name the piece by what it states (`(finite identity)`, `(limit, formal bounds)`), as now.
3. **A scope line in every tagged docstring** that says, in one sentence each: (i) the setting (formal power series in which variable, over which ring or field; or the half-plane, the type, the group); (ii) hypotheses that differ from the addendum's, dropped or added (e.g. "y = 0 allowed", "c_m with v(c_m) ≤ 1 in place of |c_m| ≤ C·K^m"); (iii) what of the statement is not formalised (e.g. "the analytic statement for |q| < 1 follows by absolute convergence; not formalised"; "holomorphy not formalised"). The map shows this line under "what Lean states", so it should be readable on its own.
4. **Definitions next to the addendum's notation.** Each definition that stands for an object of the addendum gets a docstring with the addendum's formula in its notation and, where Lean writes it differently, the identity between the two (as `partialT` = yⁿTₙ, `thetaJ` = 1 + 2Σ, `psiS n` = ψ_{n−1}). A changed index or sign convention must be said there.
5. **Hypotheses stated, not hidden.** Nonvanishing conditions ((q;q)ₘ ≠ 0, p ≠ 0, 2 ≠ 0) and growth conditions appear as explicit hypotheses of the tagged theorem, not inside a definition or a `variable` that the reader of the docstring does not see.
6. **New tags are reviewed here.** After a push with new or changed tags the second instance adds or updates the entry below. A verdict "mismatch" comes with what the addendum says, what Lean states and what would fix it; such items are listed under "Open requests" above until done.

### Done

- (24 Dec 2026) v98 Lemma P77 (iii) (`3dbc21e`): the combined theorem is now tagged (i and ii), status partial, (iii) named as not yet formalised.
- (24 Dec 2026) The coefficients of Φ (`d1e041e`): `n67_c_phi` (the closed formula of v13) and the proof that it equals v17's ã_k; v14 Theorem 1, v15 Theorem 2, v16 Theorem 3, v17 Theorems 4, 5 and v19 Theorem 8 restated with them.
- (24 Dec 2026) The requests of 24 Dec (`5791b6f`): v31 Proposition 1 now has the id `Proposition 1 (v31)`; the tag lines of 18 docstrings (v260 Corollary 124, v74 P42, v174 P168, v169 Theorem 163, v254 Theorem 283, v258 Theorem 288, v260 Theorem 292 and others) moved to the end, so that the statement or the Scope line comes first.
- **v236 Corollary 101** (23 Dec 2026, `435e0d5`): `n6_c101_a`, `n6_c101_b` take as hypotheses Watson's relations of v30 §1 (named in the label) and the bounds |θ₄(0, ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)}, |G|, |H| ≤ Ce^{π²/(60m²t)} (called standard in the proof); the tags say only "given Lemma P314" (and Theorem 248). Either name all givens in the tags, or prove the bounds (the θ₄ bound is the S-transformation of θ₄; the G, H bounds follow from the modular law (Q1) of Rogers–Ramanujan). **Done** (`5bb7042`, 23 Dec 2026): the tags name all hypotheses.
- **v145 Theorem 142 (c)** (23 Dec 2026, `7f36a51`): `theorem142_c` and the whole `theorem142` state the collapse R_{3,ℓ} = Σ_ρC_{ℓ,ρ}𝔐_ρ, R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρC_{ℓ,ρ}𝔐³_ρ, but not the four identities with which (c) opens, 𝔘 = 𝔐₁ + r·𝔐₃, 𝔘° = r·𝔐₂, 𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃, 𝔙° = Q·𝔐³₂ (𝔘, 𝔘°, 𝔙, 𝔙° as in v135, `bp_U` etc.). Either state them or tag (c) as "c, the collapse". **Done** (`3733b0b`, 23 Dec 2026): `MockTheta.N2.theorem142_c` states the four identities.
- (23 Dec 2026) The requests of 22 Dec: the docstring of `kf_lemmaP111b_sum` (2m+4, `9c24260`); v136 Observation M27 whole (`kf_M27`); the clauses of v141 Theorem 136 (`kf_thm136c_h`, `kf_thm136d_dim`), v147 Observation M33 and v148 Observation M34 now stated (`53559cb`).
- (22 Dec 2026) v238 Theorem 251 and Corollary 103: `theorem251_3k` states the corrected naive formula (3.1) as the limit for 3 ∣ k′, and `theorem251` is now `theorem251_main ∧ theorem251_3k`; the tag of `corollary103` is `(limits; modularity of M^± cited, not formalised)` (`8acabf7`).
- (22 Dec 2026) v242 Lemma P326: the tag of `lemmaP326_b_11` is now `(b, identities (1.1))` (`9873083`); `lean-status.json` lists the part as `b, identities (1.1)`.

- **(21 Dec 2026) Whole tag for v250 Theorem 275.** Done in `98a24e3`: `theorem275` is the conjunction of `theorem275_1`, `theorem275_2`, `theorem275_3` (statements unchanged, `type_of%`), tagged `[formalises: v250 Theorem 275]`; `lean-status.json` now shows the result as proved.

- Whole tags for Lemma P215 (v200) and Lemma P217 (v201) (request 10, 16 Dec 2026): combining theorems `lemmaP215` (`Theorem209.lean`, (a) with v200's γ̃ and (b)) and `lemmaP217` (`Theorem103.lean`, (a) and (b), 2 ≠ 0 for (a)); status proved. Done in `8f116c0`.
- The scope line of `lemmaP237_d` (request 9, 16 Dec 2026) now points to `MockTheta.LemmaP237e` for part (e). Done in `8f116c0`.
- The grouped coefficients of F₃ (request 8, 9 Dec 2026): T³_ℓ[s, κ] is defined as the coefficient of u_{−κ} in the terms of R^{(3)} with j = s (`T3`, with the expansion `R3_hasSum`), `Tgen_eq_T3` gives the normalisation, and `m29b_T3` is M29 (b) in the text's form. Done in `d5d7f9f`.
- Lemma P140 (v152) as a whole (request 7, 9 Dec 2026): `MockTheta.V152.lemmaP140` combines (i) and (ii) with the whole tag; status proved. Done in `689105b`.
- Lemma P104 (v128), part names (request 5, 8 Dec 2026): the two tags are now `(φ_α)` and `(ψ_m)`. Done in `5c72f30`.
- Theorem 113 (v105) as a whole (request 4, 8 Dec 2026): `MockTheta.V105.theorem113` combines (i) and (ii) with the whole tag; its scope line says "given Lemma 3.1 of the paper, as in the addendum". Done in `6dd0f39`, status "proved".
- Lemma P83 (v104) for all x (request 2, 8 Dec 2026): `MockTheta.V104.lemmaP83_whole` with the whole tag; `lemmaP83` now tagged `(at x = 1)`. Done in `91a0176`.
- Corollary 8 (v104) parts (request 3, 8 Dec 2026): `corollary8` tagged `(table)`, `corollary8_products` tagged `(products)`; status partial, since "modular functions" is not formalised. Done in `91a0176`.
- Lemma P16 (v61) as a whole (request 1, 8 Dec 2026): `MockTheta.V61.lemmaP16` with (a)–(d), and (d) also alone as `lemmaP16_display`; done in `d0e1905`, status "proved". Scope lines were added to the tagged theorems of v28, v60 and v61 in the same commit (convention 3).
- Proposition H (v39) (iii): the converse (G + D is a solution for every D = M·D′) is part of `propositionH` (requested in the first version of this review; done in `cb92115`).

## v28 Proposition N

- **Lean:** `MockTheta.PropN.propN_N1`, `propN_N2` (`lean/MockTheta/PropN.lean`), `propN_N4`, `propN_N5` (`PropN45.lean`), and now `MockTheta.K2N3.propN_N3` ("N3") and the whole `propN_whole` (`K2N3.lean`); status proved.
- **Definitions:** M = (−q;q)∞, θ₄ = (q;q)∞/(−q;q)∞ (with θ₄ = Σ(−1)ⁿq^{n²} proved, Gauss), f_s* = Σ (−1)ⁿq^{n²+sn}/(−q;q)ₙ, R_s = Σ (−1)ⁿq^{n²+sn}/(q;q)ₙ, Q_s(n, k) = n² + sn + nk + k(k+1)/2, ψ₁* = Σ (−1)ⁿq^{n(n+1)/2}(−q;q)ₙ: as in v28 §2 and v2.
- **Statements:** (N1) M·f_s* = Σ_{n,k≥0} (−1)ⁿq^{Q_s}/(q;q)ₖ and (N2) M·θ₄·R_s = Σ_{n,k≥0} (−1)^{n+k}q^{Q_s}/(q;q)ₖ for s = 0, 1; (N4) with n over ℤ, −θ₄·Σ(−1)ᵐq^{m²+m}/(q;q)_{2m+1} for Q₁ and +θ₄·Σ(−1)ᵐq^{m²+m}/(q;q)_{2m} for Q₀; (N5) ψ₁* = (q²;q²)∞·Σ_{n,j≥0} (−1)ⁿq^{n(n+1)/2+2nj+2j}/((q;q)ₙ(q²;q²)ⱼ). Signs and exponents as in v28. The double sums are unordered sums (over ℤ × ℕ for (N4)) in the X-adic topology.
- **Not formalised:** (N3) (it needs the identities (I), (II) of v2).
- **Re-review (23 Dec 2026, `7f36a51`):** (N3) is now stated: M·ψ₁\* is the part of (N1) (s = 1) with k even and M·ψ₀\* the part of (N1) for Q₀ (s = 0) with k odd, Q_s(n, k) = n² + sn + nk + k(k+1)/2. It is proved through the identities (I), (II) of v2, which are formalised, as in the addendum's proof.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v29 Proposition C1

- **Lean:** `MockTheta.propositionC1` (`lean/MockTheta/Stage1.lean`), proved.
- **Definitions:** L·y = y − zq·σy − zq²·σ²y with σ the shift z ↦ zq, D_h = h·σF − σh·F. The addendum's L (notation line of v29) and D_h(z) = h(z)F(zq) − h(zq)F(z) are the same.
- **Scope:** any commutative ring, any ring endomorphism σ, z and q elements of the ring; the hypotheses are L·h = 0 and L·F = 1 at the point z. The addendum's proof uses exactly these two equations at z (it inserts zq²F(zq²) and zq²h(zq²)), so nothing about the action of σ on z is needed, and the functions of the addendum are an instance.
- **Verdict:** matches.

## v29 Proposition C2

- **Lean:** `MockTheta.propositionC2_i` (part (i)), and now `MockTheta.Z2C2.propositionC2_formal` ("i, ii and iii"), `propositionC2_iv` ("iv") and the whole `propositionC2` (`lean/MockTheta/Z2V29.lean`); status proved.
- **Part (i):** D_B = G·σF − σG·F for B = F + G: the Lean statement is this identity with σ a ring endomorphism. Matches.
- **Not formalised:** (ii) the Laurent series with the partial sums sₙ, (iii) the sum over shifts, (iv) the tails and Rogers' false theta identity. These are the substance of the proposition; (i) is a line of algebra.
- **Re-review (23 Dec 2026, `7f36a51`):** (i)–(iii) are stated for the Laurent coefficients d_n of D(z) = B(z)F(zq) − B(zq)F(z), each a convergent sum: (i) d_n is also the coefficient of G(z)F(zq) − G(zq)F(z); (ii) d_n = −(−1)ⁿq^{n(n+3)/2}s_n, with (−q; q)_{−m} = q^{m(m−1)/2}/(2(−q; q)_{m−1}); (iii) d_n is the coefficient of zⁿ in −Σ_k(−1)^kz^kq^{k(k+3)/2}B(zq^{k+1}). (iv) for n < 0 the series s_n converges and equals −½ times the tail of σ₋, s₋₁ = −½σ₋, σ₋ = Σq^{n(3n+1)/2}(1 − q^{2n+1}) (Rogers' false theta identity, proved in QSeries), and s_{2m} → L₀, s_{2m+1} → L₁ with L₀ − L₁ = (−q; q)∞ ≠ 0, so s_n does not converge. Coefficientwise in z is the addendum's identity of Laurent series on z ≠ 0.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v30 Lemma W

- **Lean:** `MockTheta.lemmaW_v30`, proved.
- **Definitions:** H(y) = Σ yᵐ r^{m²/4}/(r;r)ₘ with r = p⁴ (`nahmH p`, coefficient p^{m²}/(p⁴;p⁴)ₘ): the H of v30 (v6 §1). y·r^{1/4} is `C p * X`, y·r^{1/2} is `rescale (p^2)`, y ↦ −y is `rescale (-1)`.
- **Statement:** both identities of the lemma, H(y) − H(yr) = y·r^{1/4}·H(y·r^{1/2}) and H(y)·H(−y·r^{1/2}) + H(−y)·H(y·r^{1/2}) = 2. The equivalent form with the even and odd parts, H_e(y)H_e(y·r^{1/2}) − H_o(y)H_o(y·r^{1/2}) = 1, is not stated separately; it follows from the second identity by splitting into even and odd parts.
- **Scope:** power series in y over a field with p ≠ 0 and (r;r)ₘ ≠ 0; the addendum's "fixed choice of r^{1/4}" is the choice of p.
- **Verdict:** matches.

## v33 Lemma W

- **Lean:** `MockTheta.lemmaW_v33` (the step), `lemmaW_v33_word` (the iteration), together `lemmaW_v33_all` (`lean/MockTheta/Words.lean`), proved.
- **Definitions:** T = (1 1; 0 1), Σ_m = S·T^{2m}·S = (−1 0; 2m −1) (checked in `Sigma_eq`); n = ⌊a/c⌋ + 1, c₁, d₁, m = ⌈c/(2c₁)⌉, c₂, d₂, g′ exactly as in v33.
- **The step:** for g = (a b; c d) with ad − bc = 1, c > 0 even: 0 < c₁ < c, m ≥ 1, 0 ≤ c₂ < c, c₂ even, det g′ = 1, g = Tⁿ·Σ_m·g′, T^{−n}g = (−c₁, −d₁; c, d), c₂ = 0 ⇒ g′ = T^{d₁}, and cx + d > 0 ⇒ c₁x + d₁ > 0 and c₂x + d₂ > 0 for real x. These are the four bullets of the lemma; the moduli ξ, ξ′ of the last bullet are read off g′ and T^{−n}g, and the Lean statement gives those two matrices.
- **The iteration:** g = T^{n_k}·Σ_{m_k}·T^{n_{k−1}} ⋯ Σ_{m_1}·T^{n₀} with all m_j ≥ 1 (`wordSigma` of a nonempty list of pairs (n_j, m_j) and n₀), as in the sentence after the bullets.
- **Verdict:** matches.

## v37 Lemma W2

- **Lean:** `MockTheta.lemmaW2` (the step), `lemmaW2_word` (the iteration), together `lemmaW2_all`, proved.
- **The step:** for g = (A B; C D) ∈ SL₂(ℤ), C > 0, n = ⌈A/C⌉, g′ = (C, D; nC − A, nD − B): g = Tⁿ·S·g′, det g′ = 1, 0 ≤ nC − A < C, both rows of g′ positive for x > −D/C, and nC − A = 0 ⇒ C = 1 and g′ = T^D. As in v37.
- **The iteration:** g = `wordS` [n_k, …, n₀] = T^{n_k}·S ⋯ S·T^{n₀} with n_k = ⌈A/C⌉ and n_j ≥ 1 for 1 ≤ j ≤ k − 1 (the middle of the list), and for every proper tail [n_{j−1}, …, n₀] of the list, that is for every partial product g_j, j = 1, …, k, both rows are positive wherever Cx + D > 0, i.e. for x > x₀. As in the paragraph after the bullets.
- **Verdict:** matches.

## v38 Proposition X

- **Lean:** `MockTheta.propositionX` with parts (i)–(iii) (`lean/MockTheta/Law.lean`), proved.
- **Definitions:** c(τ) = e^{πi/4}·τ^{−1/2} with the principal root (`cX`): v38's c. The half-planes are subtypes of ℂ, τ ↦ −1/τ is an involution of each (`halfInv`); 𝒮 is any complex square matrix with 𝒮² = 1, N and G any vector-valued functions.
- **(i):** c(τ)·c(−1/τ) = +1 above and −1 below the axis, for complex τ. Matches.
- **(ii):** Lean proves: if the law G = c·𝒮·G′ + N has a solution on the upper half-plane, then N + c·𝒮·N′ = 0; and adding any D = c·𝒮·D′ to a solution gives a solution. The addendum states N + c·𝒮·N′ = 0 for its particular N as a fact from v36; Lean gives it as a consequence of the existence of a solution (for the N of v36 a solution exists, Φ̃, so the two agree in that case). The statement that the law does not determine G matches.
- **(iii):** exactly one solution among all functions on the lower half-plane, G = ½(N + c·𝒮·N′). Matches; "it is holomorphic" is not formalised (it needs N holomorphic, an analytic input of v35).
- **Verdict:** matches, with the two scope notes in (ii) and (iii).

## v39 Proposition H

- **Lean:** `MockTheta.propositionH` with `propH_i` … `propH_iv_pos`, proved.
- **Setting:** any type with an involution σ (for τ ↦ −1/τ), M with values in any ring A acting on a vector space V over a field of characteristic 0, N and G with values in V, G′ = G∘σ. The addendum's N is a vector and M an invertible matrix with E² = 1, E = M·M′.
- **Statements:** (i) (1 − E)G = N + M·N′ for every solution, without E² = 1. (ii) under E² = 1: a solution exists iff (1 + E)(N + M·N′) = 0, and then G_c = ¾N + ¼E·N + ½M·N′ is one (`lawGc`, as in v39). (iii) two solutions differ by D with D = M·D′ and D = E·D, and conversely G + D is a solution for every solution G and every D = M·D′ (the converse was added to the combined statement `propositionH` after the first version of this review). (iv) E = −1: the solution exists, is unique and is ½(N + M·N′); E = +1: a solution exists iff N + M·N′ = 0, and then ½N is one.
- **Scope:** broader than the addendum: M need not be invertible, and (i), (iii) hold without E² = 1.
- **Verdict:** matches.

## v41 Theorem 31

- **Lean:** `MockTheta.Theorem31.theorem31_a` (second equality of (a)), `theorem31_b` ("b"), and now `theorem31_a_whole` ("a") and `theorem31_c` ("c", `lean/MockTheta/Z2V41.lean`); status proved.
- **Definitions:** G(x) = Σ xᵐ r^{m(m+1)/2}/(r²;r²)ₘ, U(z) = Σ zᵏ r^{k²+k}(−r;r²)ₖ with u = U(−1) = U₀ and v = U(−r²) = U₁, Tₙ = Σ_{m≤n} (−r)ᵐ/(r²;r²)ₘ, 𝒯(x) = Σ xⁿ r^{n(n+1)/2}Tₙ: the definitions of v41 §1 (U_j = Σ (−1)ᵏ r^{k²+k+2jk}(−r;r²)ₖ = U(−r^{2j})).
- **Statements:** (a), second equality: G(ir)·u − i·r·G(i)·v = 𝒯(−i), with i any element of the field with i² = −1. (b): G(i·r^J)·G(−i·r^{J+1}) + G(i·r^{J+1})·G(−i·r^J) = 2 for every J ≥ 0, for every i (broader). Both as they are in v41.
- **Scope:** r is formal: Laurent series in r^{1/2} over a field of characteristic ≠ 2 (for (a)), with the series of the text as infinite sums in the X-adic topology. The identity of formal power series in r gives the identity for complex |r| < 1 (all series converge there), as noted above.
- **Not formalised:** the first equality of (a), with Σ_{j≥0} (−i)ʲ r^{j(j+1)/2} G(i·r^{j+1}); and (c), the real form with μ₊, μ₋, A₁, A₂, A₃, B₁.
- **Re-review (23 Dec 2026, `7f36a51`):** (a) now with both equalities, G(ir)u − irG(i)v = Σ_{j≥0}(−i)^jr^{j(j+1)/2}G(ir^{j+1}) = 𝒯(−i); (c) with A₁, A₃, B₁, A₂ the weighted sums of v41 and μ₊ = A₃u − rB₁v, μ₋ = A₂u + rA₁v: μ₊ = Σε′_nr^{n(n+1)/2}T_n, μ₋ = Σε_nr^{n(n+1)/2}T_n, A₁A₃ + A₂B₁ = 2, 2u = μ₊A₁ + μ₋B₁, 2rv = μ₋A₃ − μ₊A₂ (for i ∈ K with i² = −1, 2 ≠ 0).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v42 Theorem 32

- **Lean:** `MockTheta.theorem32` (all four parts) and `theorem32_a` … `theorem32_d`, proved.
- **Definitions:** with q = p⁴: H(ζ) = Σ ζᵐ q^{m²/4}/(q;q)ₘ (`nahmH`); Tₙ(y) = Σ_{m≤n} (q/y)ᵐ/(q;q)ₘ enters as yⁿTₙ(y) = Σ_j y^{n−j}qʲ/(q;q)ⱼ (`partialT`), so y ≠ 0 is not needed; 𝒯_y(ζ) = Σ (ζy)ⁿ q^{n(n−2)/4}Tₙ(y) (`calT`, with q^{n(n−2)/4} = p^{n²}/(p²)ⁿ); 𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2}(y;q)ₙ (`fam`), and `famZeta` is 𝔉 at z = −ζ²y/q (checked in `coeff_famZeta`: the coefficient of ζ^{2n} is (−y/q)ⁿ times that of zⁿ). ζ′ = ζq^{1/2} is `rescale (p^2)`, ζ ↦ −ζ is `rescale (-1)`, c = ζ·y·q^{−1/4} is `C (y * p⁻¹) * X`, and 𝔉(zq) is `famZeta` at ζ′ (z(ζ′) = zq). All as in v42 §1.
- **Statements:** (a) is stated as 2𝔉 = H(−ζ)𝒯_y(ζ) + H(ζ)𝒯_y(−ζ) (the ½ moved to the left, fine over a field; (a) itself does not need 2 ≠ 0 in this form); (b), (c), (d) literally.
- **Scope:** formal power series in ζ over a field with p ≠ 0, (q;q)ₘ ≠ 0, and 2 ≠ 0 for (b). For complex 0 < |q| < 1 every series is entire in ζ, so the analytic statement of v42 follows. The proof of (c) replaces v42's limit j → ∞ by a finite identity (the coefficient of ζ^{2n} vanishes by a factor 1 − q⁰): a different proof of the same statement.
- **Verdict:** matches (broader: y = 0 allowed).

## v60 Lemma P14

- **Lean:** `MockTheta.PropN.lemmaP14` (`LemmaP14.lean`, tag "(formal series, bounded coefficients)"), and now the whole `MockTheta.V60C.lemmaP14` over ℂ (`V60P14C.lean`); status proved.
- **Statement:** (−p;p)∞·Σ c_m p^{m(m+1)/2}/(p²;p²)_m = Σ_N p^{N(N+1)/2}·G_N/(p;p)_N with G_N = Σ_{m≤N} [N; m]c_m (`qChoose`), as in v60.
- **Scope:** p formal; the c_m are Laurent series with v(c_m) ≤ 1, that is without negative powers of p (constants, or polynomials in p as in the application to Theorem 42). The addendum's hypothesis is |c_m| ≤ C·K^m for complex numbers at complex |p| < 1; for constants c_m this follows from the formal identity by absolute convergence, as noted above. Coefficients c_m that are functions of p with poles, or numbers with faster growth, are outside both versions.
- **Re-review (23 Dec 2026, `7f36a51`):** over ℂ, for |p| < 1 and |c_m| ≤ CR^m: Σc_mp^{m(m+1)/2}/(p²; p²)_m converges, and (−p; p)∞ times it is Σ_Np^{N(N+1)/2}G_N/(p; p)_N with G_N = Σ[N; m]c_m. That is the addendum's analytic statement (the coefficients of exponential growth cover every use).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v60 Theorem 42

- **Lean:** `MockTheta.PropN.theorem42` (`lean/MockTheta/Theorem42.lean`), proved.
- **Statement:** −Σ_{n≥0} p^{−n(n+1)/2}·Σ_{m>n} (−1)^m p^{m²}/(p²;p²)_m = (p;p²)∞·Σ_{k≥0} p^{2k²+3k+1}/((p²;p²)_k·(1 − p^{2k+1})), the identity of v60 (that is (I3) of v59 in the base p = −t), with the inner sum written over all m with a condition m > n and n(n+1)/2 as a binomial coefficient. The negative powers of p live in the field of Laurent series.
- **Scope:** p formal; for complex |p| < 1 the double series converges absolutely (v60's first line of the proof), so the analytic statement follows.
- **Verdict:** matches.

## v61 Lemma P15

- **Lean:** `MockTheta.V61.lemmaP15` with (i)–(iii) (`lean/MockTheta/Theorem44.lean`), proved.
- **Definitions:** θ_j = Σ_{|n|≤j} (−1)ⁿp^{−n²} (`thetaJ`, written 1 + 2Σ), ψ_j = Σ_{n≤j} (−1)ⁿp^{−n(n+1)} with ψ₋₁ = 0 (`psiS n` = ψ_{n−1}), N_i[g] = Σ p^{2j²+(2i+1)j}g_j/(Q;Q)_j with Q = p², n_i = N_i[1], Υ_i = N_i[θ_j], Ψ_i = N_i[ψ_{j+i−1}], Π = (p;p²)∞: the notation of v61 (base p).
- **Statements:** L(n)_i = 0, L(Υ)_i = −2p^{2i+2}(Q;Q)∞/(Q;Q)_{i+1}, L(Ψ)_i = −(−1)ⁱp^{−i(i+1)}Π, with L(Y)_i = Y_i − Y_{i+1} − p^{2i+3}Y_{i+2}. As in v61.
- **Verdict:** matches.

## v61 Lemma P16

- **Lean:** `MockTheta.V61.lemmaP16` (`lean/MockTheta/Theorem44.lean`, the whole lemma), with the pieces `MockTheta.lemmaP16_step`, `lemmaP16_finite` (`lean/MockTheta/Stage3Finite.lean`), `MockTheta.V61.lemmaP16_limit` and `lemmaP16_display`, proved.
- **Statements:** with Y_i = Y_{i+1} + p^{2i+3}Y_{i+2} + r_i and Ψ_i = Ψ_{i+1} + p^{2i+3}Ψ_{i+2} + σ_i (that is L(Y) = r, L(Ψ) = σ): (a) the recursion of W_i = Y_iΨ_{i+1} − Y_{i+1}Ψ_i, (b) the iterated identity for W₀ for every I, (c) the limit W₀ = Σ_i (−1)ⁱp^{i²+2i}[r_iΨ_{i+1} − σ_iY_{i+1}], (d) for σ_i = −(−1)ⁱp^{−i(i+1)}Π, W₀ = Π·Σ pⁱY_{i+1} + Σ (−1)ⁱp^{i²+2i}r_iΨ_{i+1}. The bounds v(Y_i) ≤ 1 and v(Ψ_i) ≤ exp(i² − i) are the formal form of v61's "Y bounded" and |Ψ_I| ≤ C·I·|p|^{−I(I−1)}.
- **A detail:** in the combined theorem the two bounds are hypotheses of all four parts, though (a) and (b) do not need them; the pieces `lemmaP16_step` and `lemmaP16_finite` state (a) and (b) without them, in any commutative ring. Nothing is lost.
- **Verdict:** matches.

## v61 Theorem 44

- **Lean:** `MockTheta.V61.theorem44` with `theorem44_minus` (I2−) and `theorem44_plus` (I2+), proved.
- **Statements:** (I2−) n₀Ψ₁ − n₁Ψ₀ = Π·Σ_k p^{2k²+3k}/((Q;Q)_k(1 − p^{2k+1})); (I2+) N₀[θ_j]Ψ₁ − N₁[θ_{j+1}]Ψ₀ = Π·Σ_k p^{2k²+3k}θ_k/((Q;Q)_k(1 − p^{2k+1})). As in v61.
- **Scope:** p formal, in the field of Laurent series (θ_j and ψ_j have negative powers of p); for complex |p| < 1 the analytic statement follows by absolute convergence, as noted above (v61's bounds on θ_j, ψ_j are what make the sums converge there).
- **Verdict:** matches.

## v72 Lemma P36

- **Lean:** `MockTheta.V72.lemmaP36` with `lemmaP36_i`, `lemmaP36_ii`, `lemmaP36_iii` (`lean/MockTheta/LemmaP36.lean`), proved.
- **Definitions:** in the variable P = Q^{1/4} (`pp`, Q = P⁴): H_Q(w) = Σ wᵐQ^{m²/4}/(Q;Q)ₘ; h′_e, h′_o, h_e, h_o the even and odd parts of H_Q(i) and H_Q(iQ^{1/2}) (checked against v72 §2: h_e = Σ(−1)ᵏQ^{k²+k}/(Q;Q)_{2k}, h_o with the exponent ((2k+1)² + 2(2k+1))/4); τ_n, 𝔰, 𝔨, 𝔰′, 𝔨′, (−Q;Q)∞ as in v72. U₊ = (h_e, −Q^{3/4}h′_o), U₋ = (Q^{1/4}h_o, Q·h′_e).
- **(i):** h_e·h′_e + h_o·h′_o = 1 and det[U₊, U₋] = Q, with I² = −1 and 2 ≠ 0 in K (the proof evaluates H_Q at i, by Theorem 32 (c) as in v72). Matches.
- **(ii):** 𝔰 − 𝔰′ = h′_e − (−Q;Q)∞ and −𝔨 − 𝔨′ = Q^{−1/4}h′_o. Matches.
- **(iii):** for arbitrary X, Y: the two identities with H_Q(±iQ^{1/2}) and H_Q(±i), stated doubled (2·(X·U₊ + Y·U₋)_j in place of ½[…]; equivalent since 2 ≠ 0); and for X = 𝔰 + (−Q;Q)∞𝔐, Y = −𝔨 + ½(−Q;Q)∞ and s = ±i the expansions of 𝒯₁(s) and 𝒯₀(s), with Σ(−s)ⁿ = Σ(∓i)ⁿ. Signs checked term by term against v72. Matches.
- **Verdict:** matches.

## v73 Lemma P37

- **Lean:** `MockTheta.V73.lemmaP37` (`lean/MockTheta/LemmaP37.lean`), with the core `nu_eq` and the finite identity (RS) `sum_qChoose_sq_pow`, proved.
- **Definitions:** ν_i = N_i[1] = Σ (−1)ʲQ^{j²+ij}/(Q;Q)_j as in v73; h_e, h′_o, U₊ from v72 (the definitions of Lemma P36).
- **Statement:** ν₀ = (Q;Q²)∞·h_e, ν₁ = (Q;Q²)∞·Q^{−1/4}h′_o, and 𝐧 = (ν₀, −Qν₁) = (Q;Q²)∞·U₊. As in v73. The core identity is proved for any Q with v(Q) ≤ exp(−1), broader than needed.
- **Verdict:** matches.

## v73 Lemma P38

- **Lean:** `MockTheta.V73.lemmaP38` (`lean/MockTheta/LemmaP38.lean`), proved.
- **Definitions:** N_i[g] = Σ (−1)ʲQ^{j²+ij}g_j/(Q;Q)_j, ν_i = N_i[1], α_n, β_n the partial sums of v73 (`wS Q ε n` = Σ_{m<n} εᵐQ^{−m(m+1)/2}, so `wS Q (−1) n` = α_{n−1}, `wS Q 1 n` = β_{n−1}, with α₋₁ = β₋₁ = 0), Υ_i = N_i[β_{j+i−1}], Ψ_i = N_i[α_{j+i−1}], Λ, 𝒮: as in v73.
- **Statements:** (i) L(ν) = 0, L(Υ) = 0, L(Ψ)_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞ with L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}; (ii) the three limits, stated as explicit X-adic error bounds that imply them (the limits for Υ and Ψ written at I + 1: Q^{I(I+1)/2}Υ_{I+1} → (Q;Q)∞, Q^{I(I+1)/2}Ψ_{I+1} → (−1)^I(−Q;Q)∞, the addendum's statements shifted by one); (iii) the three Casoratians. As in v73.
- **Scope:** any base Q with v(Q) = exp(−d), d > 0 (broader than Q = P⁴); the O(n|Q|ⁿ) estimates of the addendum's analytic proof are replaced by the formal bounds.
- **Verdict:** matches.

## v73 Lemma P39

- **Lean:** `MockTheta.V73.lemmaP39` (`lean/MockTheta/LemmaP39.lean`), proved.
- **Statement:** 𝔨 = −(−Q;Q)∞·Λ, ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞ − 2𝔨, and, with 2 ≠ 0, = 2Y for Y = −𝔨 + ½(−Q;Q)∞ of v72. As in v73, with 𝔨 of Lemma P36 and ν, Ψ, Λ of Lemma P38 at Q = P⁴.
- **Verdict:** matches.

## v73 Theorem 66

- **Lean:** `MockTheta.N18.n18_theorem66`, `lean/MockTheta/N18T66.lean`; status proved.
- **Definitions:** as in v72, v73:
  - τ_n = Σ_{m>n}q^{m(m+1)/2}/(q; q)_m and 𝔰 = −Σ_k(−1)^k q^{−k(k+1)}τ_{2k}.
  - 𝔐 = −2[Σ_{n≥0}(−1)ⁿq^{(n+1)²}/(1 − q^{2n+1})]/θ₄(q), as in v72 §0, and X = 𝔰 + (−q; q)∞𝔐.
  - β_{j−1} = Σ_{m<j}q^{−m(m+1)/2} and 𝒮 = Σ_{j≥1}(−1)^j q^{j²+j}β_{j−1}/((q; q)_j(1 + q^j)).
  - φ_ev(q) = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴]. Lean proves it does not depend on the square root.
- **Statement:**
  - X = 𝒮/(q²; q²)∞ + ½(q; q²)∞²[𝔪(q) − φ_ev(q)/(4(q; q)∞³)].
  - X = Σ_k(−1)^k q^{k²}m(q^{2k}, q², q)/(q; q)_{2k}, as a convergent sum.
  - The defining series converge.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v76 Theorem 72

- **Lean:** `MockTheta.V76.theorem72_a_nu`, `theorem72_b_nu` (`Theorem72.lean`), and now `theorem72_b` ("b", for Υ and ν, `V76T72U.lean`), `theorem72_d_formal` ("d", formal), `MockTheta.V76C.theorem72_a` ("a", `V76T72aC.lean`), `theorem72_c` ("c"), `theorem72_d` ("d") over ℂ; status proved.
- **Definitions:** ν_i = Σ_j (−1)ʲq^{j²+ij}/(q;q)_j for every i ∈ ℤ (`nuZ`; for i < 0 the first terms have negative exponents), 1/(q;q)_n = 0 for n < 0 (`invPoch`): as in v76.
- **Statements:** for every i ∈ ℤ, ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_{k∈ℤ} (−1)ᵏq^{k²+k}/(q;q)_{i+2k}, and L(ν)_i = 0. As in v76 (a), second statement, and (b) for ν. The proof is different: by the recurrence and Lemma P37 at i = 0, 1, not by the generating function.
- **Not formalised:** the generating function of (a) (Σ zⁱq^{i(i−1)/2}ν_i = (q/z;q)∞·j(−z;q)), everything for Υ ((b) for Υ, (c), (d)), and so Proposition U of v73, which is (d) at i = 0, 1.
- **Re-review (23 Dec 2026, `7f36a51`):** (a) the generating function Σ_izⁱq^{i(i−1)/2}ν_i = (q/z; q)∞j(−z; q) for z ≠ 0 and the closed form of ν_i; (b) L(Υ) = L(ν) = 0; (c) Σ_izⁱq^{i(i−1)/2}Υ_i = z(q/z; q)∞B(z) = (q²; q²)∞zj(qz²; q²)/(z; q)∞ for |q| < |z| < 1; (d) Υ_i = (q²; q²)∞q^{−i(i−1)/2}Σ_k(−1)^kq^{k²}/(q; q)_{i−1+2k} for all i, over ℂ and formally. Proposition U is (d) at i = 0, 1 and is formalised too.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v12 Theorem A

- **Lean:** `MockTheta.N21.n21_thmA`, `lean/MockTheta/N21Z.lean`; status proved.
- **Definitions:** as in v12 §1, `N21Defs.lean`:
  - Im x > 0, b = √x, q = e(x), p = e(−1/(2x)) = e^{−πi/x};
  - Φ_b by its product formula (`Z9.z9_Phi`, reviewed with Theorem 120 of v110);
  - g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y), I(u) = ∫_L g_u and J(u) = ∫_L g_u/(1 + e^{2πy/b}) over L = e^{−iδ}ℝ, 0 < δ < π/2 − arg b;
  - Ψ = F and Ψ̌ = F̌ the one-sided series.
- **Statement:** (A↑) and (A↓), with both sums over m absolutely convergent, as in v12 §1.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v12 Theorem B

- **Lean:** `MockTheta.N21.n21_thmB`, `lean/MockTheta/N21Z.lean`; status proved.
- **Definitions:** as for Theorem A, and 𝒲(t) = Σ(−t)^k p^{k²+k}(p; p²)_k, 𝒢₀, 𝒢₁, F_a, F_b, W, W₃ as in v12 §1 (`n21_W`, `n21_G0`, `n21_G1`, `n21_Fa`, `n21_Fb`).
- **Statement:** (B1) both three-term relations; (B2) the two dual sums with t = p·e^{2πiu/b}; (B3) the case t = 1.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v12 Theorem C

- **Lean:** `MockTheta.N21.n21_thmC` (part "the formula for I, without the four special values", `N21Z.lean`), `MockTheta.N24.n24_thmC_special` (part "the four special values and the constant") and the whole `n24_thmC` (`N24C.lean`); status proved.
- **Definitions:**
  - D(u) = Σ_{k,n}(−1)^{kn+n}e^{πiu(bk+n/b)}q^{k²/4}p^{n²/2+n}/((q; q)_k(p²; p²)_n), with p^{n²/2} = e^{−πin²/(2x)} as v12 says (v26 §4).
  - c = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}.
  - 𝓑₁ … 𝓑₄ from N₀, N₁, X, Y, E±, E′± as in v6 §§1, 2 (E₊ = H(−Q^{1/4}; Q), E₋ = H(−Q^{3/4}; Q) with Q = p², checked against the Lean series).
  - κ = θ₄(q)(p; p²)∞/(2iq^{1/4}(−q; q)∞ψ(p)) as in v10 §1, and P as in v12.
- **Statement:** I(u) = c·e^{−πiu²/2}·D(u) for every u; the four values I(±1/(2b)), I(b ± 1/(2b)) in terms of 𝓑₁ … 𝓑₄; and c·p^{1/8} = κ/(2P).
- **Scope:** the whole theorem. In Lean the formula is proved on the lines parallel to ib and carried to L.
- **Verdict:** matches.

## v18 Theorem Z

- **Lean:** `MockTheta.N21.n21_thmZ`, `lean/MockTheta/N21Z.lean`; status proved.
- **Definitions:** as in v18:
  - z = e^{2πia}, u = a/b, ζ = e^{πia}, ζ̃ = e^{πia/x}, z̃ = ζ̃², T = p·z̃;
  - F and F̌ the one-sided series; H(y; q) = Σy^m q^{m²/4}/(q; q)_m with its even and odd parts.
- **Statement:**
  - (Z↑), (Z↓) and the strip form of F(z);
  - I(a/b) = c·e^{−πia²/(2x)}·D(a/b) with D(a/b) = H_e(ζ; q)H(−ζ̃p; p²) + H_o(ζ; q)H(ζ̃p; p²);
  - the effect of a → a ± 1.
- **Scope:** the whole theorem, for every a ∈ ℂ. The exact formula of the z-family, on which the whole first chapter of the repository rests, is now proved in Lean.
- **Verdict:** matches.

## v24 Proposition M

- **Lean:** `MockTheta.N21.n21_propM`, `lean/MockTheta/N21Thm17.lean`; status proved.
- **Statement:** the four values I(0), I(1/b), I(b), I(b + 1/b) = (±)ε(2/√5)s_{1,2}·q^{…}p^{…}, with ε = e^{−πi/4}, as in v24 §0 item 1 (exponents −1/60, 1/30; −1/60, 19/30; −19/60, 1/30; −19/60, 19/30; signs and s₁, s₂ as in the text). I checked the Lean exponents against the text term by term.
- **Scope:** the whole proposition, for Im x > 0. The text has "proved, given classical identities"; Lean proves it without givens.
- **Verdict:** matches.

## v24 Theorem 17

- **Lean:** `MockTheta.N21.n21_thm17`, `lean/MockTheta/N21Thm17.lean`; status proved.
- **Statement:** for Re t > 0, M₁ = (60t/π)^{1/2}L(2/5, 10t) and M₀ = (60t/π)^{1/2}L(1/5, 10t), with M₁, M₀ the kernel integrals of Theorem 16 and L the Mordell integral (`N16.n16_L`, the kernel checked against v24's in the entry for v233 P306). Equivalently, the two formulas for J(1/b) and J(b + 1/b).
- **Scope:** the whole theorem. The text has "proved, given in addition the known transformation law of χ₀, χ₁ and four relations of Ramanujan's last letter", and open item 6 of v24 asked for a proof inside the framework. Lean proves it without these givens.
- **Verdict:** matches.

## v24 Theorem 16

- **Lean:** `MockTheta.N19.n19_thm16` (part "with the Mordell integrals of Theorem 17 as M₁, M₀"), `lean/MockTheta/N19P306.lean`; status partial.
- **Definitions:**
  - q = e(x), t = −2πix, p = e(−1/(2x)), and c± = (π(5 ± √5)/(10t))^{1/2}, as in v24 §0 (principal roots).
  - The powers p^{−1/120}, p^{71/120}, p^{−49/120} are written as e(1/(240x)), e(−71/(240x)), e(49/(240x)). I checked each one.
  - f₀, f₁, ψ₀, ψ₁, φ₀, φ₁, F₀, F₁ are the series of the Corollary 101 entries. M₁ = (60t/π)^{1/2}L(2/5, 10t) and M₀ = (60t/π)^{1/2}L(1/5, 10t) (`N16.n16_M`; the kernel is v24's, see the entry for v233 P306).
- **Statement:** the four laws of v24 §0 item 2, term by term, for f₁, ψ₁, f₀ and ψ₀ in that order.
- **Scope:** the text defines M₁, M₀ by the kernel integrals J of the z-family, M₁ = 2i·q^{11/60}·P·J(1/b), and Theorem 17 identifies them with the Mordell integrals. Lean states the laws with the Mordell integrals, which is Theorem 16 and Theorem 17 together: the classical transformation laws of the fifth-order functions. The state-integral form of M (J) is not formalised. Hence partial, as tagged.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. `MockTheta.N21.n21_thm16` (`N21Thm17.lean`) states the four laws with M₁ = 2i·q^{11/60}·P·J(1/b) and M₀ = 2i·q^{29/60}·P·J(b + 1/b), the kernel integrals of the z-family, as the text defines them. With `n21_thm17` (Theorem 17 below) this is the text's Theorem 16 itself, not only the Mordell form. Matches, whole.

## v64 Lemma P17

- **Lean:** `MockTheta.N14.n14_lemmaP17`, `lean/MockTheta/N14AppellLerch.lean`; status proved.
- **Definitions:**
  - m(x, q, z) = −z·j(z; q)⁻¹·Σ_r (−1)^r q^{r(r+1)/2}z^r/(1 − xzq^r), with j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞. This is `n14_m`, the library's `appellLerch`; `n14_m_eq` proves the defining series. As in v64 §0.
  - σ_M = Σ_{n<M}(−1)ⁿp^{−n(n+1)/2} and θ_j = Σ_{|n|≤j}(−1)ⁿp^{−n²}, as in v64 §0.
- **Statement:**
  1. m(p^M, p, z) = (−1)^M p^{M(M−1)/2}[m(1, p, z) − σ_M] for M ≥ 0 and z ∉ p^ℤ.
  2. m(p, p², −1) = ½.
  3. θ_j = 2(−1)^j p^{−j²}m(p^{2j+1}, p², −1) for j ≥ 0.

  All for 0 < |p| < 1 and z ≠ 0.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v64 Lemma P18

- **Lean:** `MockTheta.N18.n18_lemmaP18`, `lean/MockTheta/N18P19.lean`; status proved.
- **Definitions:**
  - 𝒜(ζ) = Σ_r(−1)^rQ^{r(r+1)/2}ζ^r/((1 − ζQ^r)(ζpQ^r; Q)∞) and a(ζ) = −ζ𝒜(ζ)/j(ζ; Q), with Q = p² (`n18_A`, `n18_a`). As in v64 §3.
- **Statement:**
  1. a(Qζ) = a(ζ).
  2. a is meromorphic on ℂ∖{0}, with order ≥ −2 at the points of Q^ℤ, order ≥ −1 at the points of p⁻¹Q^ℤ, and analytic elsewhere.
  3. (1 − ζ)²a(ζ) → −1/(Π(Q; Q)∞³) as ζ → 1, with Π = (p; Q)∞.
- **Scope:** the whole lemma. Parts 2 and 3 are proved from the closed form of a (`n18_a_eq`), not from the series.
- **Verdict:** matches.

## v64 Lemma P19

- **Lean:** `MockTheta.N18.n18_lemmaP19`, `lean/MockTheta/N18P19.lean`; status proved.
- **Statement:**
  - There are C, β with a(ζ) = C + P(ζ)/(Π(Q; Q)∞³) + β(L(ζ) − L(pζ)) for ζ ∉ Q^ℤ and pζ ∉ Q^ℤ. This is the text's ζ ∉ Q^ℤ ∪ p⁻¹Q^ℤ. P and L are the one-sided series of v64 §3.
  - a(−1/p) − a(−1) = −φ(−p)⁴/(4Π(Q; Q)∞³) = −e₁⁷/(4e₂⁶).
- **Scope:** the whole lemma. The proof is not the residue argument of the text. The explicit β of the text's remark is used as a definition (`n18_beta`).
- **Verdict:** matches.

## v64 Theorem 47

- **Lean:** `MockTheta.N18.n18_theorem47`, `lean/MockTheta/N18T47.lean`; status proved.
- **Definitions:**
  - s₀ = −Σ_{M≥1}(−1)^M p^{M²}σ_M/(Q; Q)_M, with σ_M as in Lemma P17.
  - Δ = S[θ]/(Π(Q; Q)∞), with S[θ] = −Σ_j p^{2j²+3j+1}θ_j/((Q; Q)_j(1 − p^{2j+1})).
  - Π = (p; Q)∞ and e_k = (p^k; p^k)∞.
  - All as in v64 §0.
- **Statement:** s₀ − Δ = −Π𝔪(p) + 2𝔪(p²)/Π² − e₁⁶/(4e₂⁵). In the variable t = −p: s₀ − Δ = −Π𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²; t²)∞, with Π = (−t; t²)∞.
- **Scope:** the whole theorem, both forms.
- **Verdict:** matches.

## v65 Lemma P22

- **Lean:** `MockTheta.N14.n14_lemmaP22`, `lean/MockTheta/N14P22.lean`; status proved.
- **Definitions:**
  - P(ζ; q) = −Σ_{k≥0}ζq^k/(1 − ζq^k)² − Σ_{k≥1}(q^k/ζ)/(1 − q^k/ζ)². This is `n14_P`, the P of v64 §3. Lean also proves that it is the library's Weierstrass function.
  - φ(r) = Σ_{n∈ℤ} r^{n²}.
  - 𝔪(q) = m(1, q, −1).
- **Statement:**
  - m(1, q, ζ) = 𝔪(q) + [P(ζ; q) − P(−1; q)]/(q; q)∞³ for ζ ∉ q^ℤ.
  - m(1, r², r) = 𝔪(r²) − φ(r)⁴/(4(r²; r²)∞³) for every r with 0 < |r| < 1. This is the text's q^{1/2} = r, for either root.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v73 Lemma P40

- **Lean:** `MockTheta.N14.n14_lemmaP40`, `lean/MockTheta/N14AppellLerch.lean`; status proved.
- **Statement:** m(−1, q, −z) = −m(−1, q, z) for 0 < |q| < 1, z ≠ 0 and z ∉ ±q^ℤ.
- **Scope:** the whole lemma. The proof is by the change of z in m, not the residue argument of the text.
- **Verdict:** matches.

## v77 Theorem 74

- **Lean:** `MockTheta.N14.n14_theorem74_a` (`N14T74a.lean`), `n14_theorem74_b` (`N14AppellLerch.lean`), `n14_theorem74_c`, `n14_theorem74_d` and the whole `n14_theorem74` (`N14T74c.lean`); status proved.
- **Definitions:** as in v76 and v77 §0:
  - α_n = Σ_{m=0}^{n}(−1)^m q^{−m(m+1)/2} for n ≥ −1 (α₋₁ = 0), and α_{−n−2} = α_n.
  - Ψ_i = Σ_{j≥0}(−1)^j q^{j²+ij}α_{j+i−1}/(q; q)_j.
  - ν_i = Σ_{j≥0}(−1)^j q^{j²+ij}/(q; q)_j (`V76C.cnu`).
  - ρ_n = Σ_{j≥0} q^{j²+nj}/(q; q)_j.
  - Λ_i is the series of v77 §0 item 1.
  - ψ(q) = Σ_{n≥0} q^{n(n+1)/2}.
  - T(z) = j(z; q)/j(−z; q), J₁ = (q; q)∞, E(z) = (q/z; q)∞·j(−z; q).
  - 𝔪 = m(1, q, −1).
- **Statement:**
  - (a) For |q| < |z| < 1: Σ_i z^i q^{i(i−1)/2}Ψ_i converges to z(q/z; q)∞Σ_r z^r q^{r(r+1)/2}/(1 + zq^r), which equals E(z)·m(1, q, −z).
  - (b) m(1, q, −1) equals the Lambert series [1 + 4Σ_{n≥1}q^{n(n+1)/2}/(1 + qⁿ)]/(4ψ), and m(1, q, −z) = 𝔪 − [J₁³/(4ψ²)]T(z)² for z ∉ −q^ℤ.
  - (c) T(z) = (2ψ/J₁³)[½ + Σ_{k≥1}(−1)^k(z^k + q^k z^{−k})/(1 + q^k)] for |q| < |z| < 1.
  - (d) (q/z; q)∞j(z; q) = Σ_n(−1)ⁿq^{n(n−1)/2}ρ_n zⁿ for z ≠ 0, and q^{i(i−1)/2}(Ψ_i − 𝔪ν_i) = −((−1)^i/(2ψ))Λ_i for all i ∈ ℤ.
- **Scope:** the whole theorem.
  - (b) writes the Lambert series of 𝔪 with 4ψ in the denominator, where v64 has 4(−q; q)∞²(q; q)∞. The two agree, since j(−1; q) = 2ψ is proved (`n14_psi_eq`).
  - (b) is proved by the change of z in m, not the residue argument of the text.
- **Verdict:** matches.

## v78 Lemma P47

- **Lean:** `MockTheta.lemmaP47_whole` (the whole lemma) with `lemmaP47` ("(F)") and `lemmaP47_O` (`lean/MockTheta/Stage1.lean`), proved.
- **Definitions:** F(z) = Σ zⁿq^{n(n+1)/2}(−q;q)ₙ, F̌(v) = Σ vⁿq^{n²+n}/(−q;q)ₙ, O(z) = −F̌(1/z)/(2z) as a power series in w = 1/z (`otherHalf` = −½·w·F̌(w)), zq^k·O(zq^k) = −½F̌(w/q^k) (`otherHalfShift`); F − O through its coefficients over ℤ (`bilatCoeff`: q^{n(n+1)/2}(−q;q)ₙ at zⁿ, n ≥ 0, and ½q^{m²+m}/(−q;q)_m at z^{−m−1}), since the bilateral sum is not an element of a ring of formal series. Checked against v75, v78.
- **Statements:** F(z) = 1 + zq·F(zq) + zq²·F(zq²); O(z) = 1 + zq·O(zq) + zq²·O(zq²); the coefficients a_n of F − O satisfy a_n = qⁿ(1 + qⁿ)a_{n−1} for every n ∈ ℤ, which is the homogeneous equation coefficient by coefficient. As in v78.
- **Scope:** for O and F − O the hypotheses q ≠ 0, (−q;q)ₙ ≠ 0 and 2 ≠ 0 are explicit; the statement for complex |q| < 1 and all z (z ≠ 0 for O) follows by convergence (F entire in z, F̌ entire in 1/z), not formalised.
- **Verdict:** matches.

## v92 Lemma P68

- **Lean:** `MockTheta.lemmaP68` (`lean/MockTheta/Stage3Finite.lean`), proved.
- **Statement:** for N ≤ L, Σ_{m+j≤L} (−1)ʲQ^{m(N+1)+j(j+1)/2}/((Q)_m(Q)_j) = (Q)_N, over a field with Q ≠ 0 and (Q)_m ≠ 0; the sum over m + j ≤ L is written as a sum over the antidiagonals n ≤ L. As in v92. (The proof is different in form: the antidiagonal sums are evaluated as (Q^{−N};Q)_n-type products that vanish for n > N, in place of the generating function in x.)
- **Verdict:** matches.

## v92 Lemma P69

- **Lean:** `MockTheta.lemmaP69`, proved.
- **Statement:** R₁, R₂ as in v92; both involutions; their action on (X, Y) = (10n + 3, 6ν + 1); 3X² − 5Y² preserved; the parity of n + ν preserved; fixed points X = −Y and X = Y; the sign of Y preserved on 5Y² > 3X²; the open cone |X| < |Y| mapped to |X′| > |Y′|. Every clause of the lemma. That the maps preserve the summand of P follows from the preserved form and parity (the exponent of Q is (5Y² − 3X² + 22)/120); this consequence is not stated in Lean.
- **Verdict:** matches.

## v93 Lemma P70

- **Lean:** `MockTheta.lemmaP70`, proved.
- **Statement:** N a constant complex matrix with N² = 1, g and ψ vector-valued functions on the lower half-plane with g(x) = x⁻¹·N·g(−1/x) + ψ(x): then 2g(x) = ψ(x) + x⁻¹·N·ψ(−1/x), and ψ = 0 forces g = 0. As in v93 (the case E = −1 of Proposition H, since x⁻¹·(−1/x)⁻¹ = −1).
- **Verdict:** matches.

## v104 Lemma P82

- **Lean:** `MockTheta.V107.lemmaP82` (`lean/MockTheta/SchurForms.lean`), proved.
- **Definitions:** e_κ, D_κ by y_{κ+2} = y_{κ+1} + q^κy_κ with (e₀, e₁) = (1, 0), (D₀, D₁) = (0, 1) (`ySeq`); a_κ = q^κe_κ (`aSeq`), b_κ = q^{κ−1}D_κ (`bSeq`, b₀ = 0); [L; c] the Gaussian binomial, 0 unless 0 ≤ c ≤ L (`gb`). Lean takes a_κ, b_κ as defined by these formulas, which is v104's identification ("so a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ"); that v103's a_κ, b_κ (the coefficients in u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ) satisfy the same recurrence with these initial values is not formalised (one line in v103).
- **Statements:** (E1), (E2), (O1), (O2) for every i ≥ 0, sums over j ∈ ℤ. As in v104.
- **Scope:** polynomial identities in a field with q ≠ 0; the version in ℤ[q] (take K = ℚ(q)) is not formalised. Proved from Lemma P88, as in v104.
- **Verdict:** matches.

## v105 Lemma P84

- **Lean:** `MockTheta.V107.lemmaP84` (`lean/MockTheta/SchurForms.lean`), proved.
- **Statements:** (E1′), (E2′), (O1′), (O2′) for every i ≥ 0, with e_κ, D_κ as in Lemma P82, sums over n ∈ ℤ. Exponents and the indices of the Gaussian binomials as in v105.
- **Scope:** as Lemma P82.
- **Verdict:** matches.

## v104 Lemma P83

- **Lean:** `MockTheta.V104.lemmaP83_whole` (whole tag) and `MockTheta.V104.lemmaP83` (part "at x = 1"), both in `lean/MockTheta/LemmaP83.lean`; status proved.
- **Definitions:** Rogers' series z₀₀ = Σ Q^{j²}/(Q)_{2j}, z₀₁ = Σ Q^{j²+j}/(Q)_{2j+1}, z₁₀ = Σ Q^{j²+j}/(Q)_{2j}, z₁₁ = Σ Q^{j²+2j}/(Q)_{2j+1} (`zR a b`): as in v104 and v107. For the general identity, e(y) = Σ Q^{j²}y^j/(Q)_{2j} and o(y) = Σ Q^{j²+j}y^j/(Q)_{2j+1}, power series in y over Laurent series in Q.
- **Statement:** `lemmaP83_whole`: e(y)·e(Qy) − Qy·o(y)·o(Qy) = 1 in y = x². With E(x) = e(x²), O(x) = Q^{1/4}x·o(x²) and O(rx) = Q^{3/4}x·o(Qx²) (r = Q^{1/2}) this is E(x)E(rx) − O(x)O(rx) = 1, the lemma's first statement; Lean avoids the half-integer powers of Q by working in y. `lemmaP83`: z₀₀z₁₀ − Q·z₀₁z₁₁ = 1, the value at x = 1.
- **Verdict:** matches.

## v104 Theorem 111

- **Lean:** `MockTheta.V104.theorem111` (`lean/MockTheta/Theorem111.lean`), proved.
- **Definitions:** R_{2,ℓ}, R^{(3)}_{2,ℓ} (`R1 u χ`, `R3 u χ`, χ = ℓ − 1) are the double sums of v101 §1 for k = 2. Checked against v101: for F₁ the exponent m² + (χ − 1)m outside and j(j+1)/2 − mj inside (v101 writes j(j−1)/2 + (1 − m)j), c = 2m + χ, u_{j−c}; for F₃ the outer exponent mc − m² with c = 2m + χ − 1 ≥ 0 (Lean counts m from 1 − χ, written M = m + 1 − χ), the inner j(j−1)/2 + (2 − m)j − c − 1, u_{j−c−1}, and the sign −. 𝔲_±, 𝔳_± as in v104; u κ stands for u_{−κ}.
- **Statement:** the four collapsed formulas of v104 §0 item 1 (the third sum written with i + 1 in place of i), for any sequence u of power series (v(u_κ) ≤ 1); v104 states them for the lattice values, which are power series, so the formal statement is broader.
- **Verdict:** matches.

## v104 Theorem 112

- **Lean:** `MockTheta.V104.theorem112` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** the eight evaluations of the table, with a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ, N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}); the third row written with i + 1 in place of i. Every entry and every power of Q checked against v104.
- **Scope:** Laurent series over any field; the theorem's words "characters of the Virasoro minimal model M(5,7)" name the N(r, s)/(Q)∞ (the Rocha-Caridi formula, from memory in v104); Lean states the formulas, not the name.
- **Verdict:** matches.

## v104 Corollary 8

- **Lean:** `MockTheta.V104.corollary8` ("table"), `corollary8_products` ("products", `Theorem111.lean`), `MockTheta.M2.corollary8_modular` ("modular functions of finite-index level", `M2Cor8Modular.lean`) and the whole `MockTheta.M3.corollary8_whole` (`M3Cor8Congruence.lean`); status proved.
- **Statements:** the table: the eight entries (Q)∞·𝒜* and (Q)∞·ℬ* for F₁ and F₃, ℓ = 1, 2, with 𝒜* = R(a), ℬ* = R(b); every entry checked against v104. The products: (Q)∞²·𝒜* and (Q)∞²·ℬ* as combinations of the T_a·N(r, s), obtained from the table by Theorem 118 (z = T/(Q)∞); this is the corollary's "sums of two products (theta series)·(theta series)".
- **Not formalised:** "hence modular functions" (needs modular forms).
- **Re-review (23 Dec 2026, `7f36a51`):** "hence modular functions" is now stated: for each of the eight series Y = 𝒜\*, ℬ\*, F(τ) = q^cY(q) (c as listed, −4/105 … 104/105) converges absolutely on ℍ, is holomorphic, has moderate growth at every cusp, and is invariant under the congruence subgroup Γ(N) with N = 128·210²·(30·70·3·3); an earlier version had only invariance of F²⁴ and a finite-index subgroup. Theta multipliers via Gauss sums; Schur's and Rogers' identities (the label's givens) are formalised.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v105 Theorem 113

- **Lean:** `MockTheta.V105.theorem113` (whole tag, the conjunction of the two parts), `MockTheta.V105.theorem113_i` (part "i") and `MockTheta.V105.theorem113_ii` (part "ii"), `lean/MockTheta/Theorem113.lean`; status proved. Also `theorem113_A1`, `theorem113_B1` (untagged): the end cases φ₁ = x, ψ₁ = 1.
- **Definitions:** α_n of both pairs (`α1`, `α2`) as in v105 §1 ("The pairs"): −q^{(k+1)n²−n}(1 − q^{2n})Σ_{ν=−n}^{n−1}(−1)^ν q^{−(p′ν²+βν)/2} relative to 1, ((1 − q^{2n+1})/(1 − q))q^{(k+1)n²+kn}Σ_{|ν|≤n} relative to q. β_n (`β1`, `β2`) is defined from α_n by the Bailey relation, Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r}) with a = 1 and a = q; β₀ = 0 relative to 1, as in v105. The bases x, x^{−j}(x)_{j+1} and x^{−j}(qx)_j and the maps 𝒯₁, 𝒯₂ (`T1val`, `T2val`) are those of v105 §1. A[φ] (summed over n + 1, n ≥ 0) and B[ψ] as in v105. Exponents (`E1`, `E2`) are pn²/2 ∓ αn/2 − (p′ν² + βν)/2 with p = 2k + 3, p′ = 2k + 1, β = 2(k − ℓ) + 1, α = 2a + 1 in (i) and α = p − 2m in (ii); ν over [−n, n − 1] in (i) and [−n, n] in (ii). All as in v105.
- **Statements:** (i) for every φ with 𝒯₁φ = x^{1−a}(1 + x^α)/(1 + x) at the points x = qⁿ, n ≥ 1 (α = 2a + 1; a = j + 1 in v105's notation, so a = 0 is α = 1), A[φ] equals the Hecke sum of (i). (ii) for every ψ with 𝒯₂ψ = x^{1−m}(1 − q^mx^{2m})/(1 − qx²) at x = qⁿ, n ≥ 0, B[ψ] equals the Hecke sum of (ii). φ_α and ψ_m of v105 satisfy these hypotheses by definition, so (i) and (ii) follow for A_α and B_α once β_n = H_n.
- **Scope:** Laurent series over any field, q = X, X-adic sums; 0 ≤ ℓ ≤ k and m ≥ 0 allowed (broader than 1 ≤ ℓ ≤ k, m ≥ 1). Bailey's lemma at ρ₁ = q^{1+j} and ρ₁ → 1, ρ₂ → ∞ (the γ-identities of (D1)) is proved, by one summation (`hasSum_T`), so the "given Bailey's lemma" of v105 is discharged. Not formalised: Lemma 3.1 of the paper (β_n = H_n(k, ℓ; 1; q) and H_n(k, ℓ; 0; q)), so the link to A_α, B_α as defined with H_n; the existence of φ_α, ψ_m (D2), which the statement does not need, is now supplied by Lemma P104 (`MockTheta.V128.theorem113_closed`, the theorem with the closed forms of v128 as weights and no hypothesis on them, also tagged with the whole theorem; checked: it is `theorem113` applied to `lemmaP104_φ`, `lemmaP104_ψ`); the analytic step for |q| < 1. Lemma 3.1 was checked numerically for k = 2 (`check_v107.py`, part D) and traced to Lovejoy 2014 and Hikami–Lovejoy (v105, note of 6 Dec 2026).
- **Verdict:** matches, given Lemma 3.1 of the paper, which is the addendum's own proviso. Both bullets are covered; the whole tag (request 4) is justified, with the proviso in its scope line.

## v105 Corollary 9

- **Lean:** `MockTheta.V105.corollary9` (whole tag), `corollary9_A` (part "A_α"), `corollary9_B` (part "B_α"), `lean/MockTheta/Corollary9.lean`; status proved.
- **Definitions:** α = 2a + 1 with 0 ≤ a ≤ k (so 1 ≤ α ≤ 2k + 1), β = 2(k − ℓ) + 1, p = 2k + 3, p′ = 2k + 1. 𝒩⁺ (`Nplus`) is the sum over (n, ν) ∈ ℤ² in the cone p′|X| > p|Y|, X = 2pn + α, Y = 2p′ν + β, of (−1)^{n+ν}q^{(pn² + αn)/2 − (p′ν² + βν)/2}; this exponent is X²/(8p) − Y²/(8p′) − Q(a) (checked by expanding the squares). A_α and B_α are A[φ] and B[ψ] of Theorem 113 with ψ for m = k + 1 − a (α = p − 2m). d = (α − β)/2 = a + ℓ − k, e = (β − α)/2 = k − ℓ − a.
- **Statements:** A_α = −𝒩⁺ − Σ_{i∈[1, d−1]} q^{−i(d−i)} (`Ico 1 (a + ℓ − k)`, empty for d ≤ 1, with natural subtraction also for d < 0) and B_α = 𝒩⁺ + Σ_{i∈[0, e]} q^{−i(e−i)} (`range (k + 1 − (a + ℓ))`, empty for e < 0). As in §0 item 3 and the corollary of v105 §1.
- **Scope:** Laurent series over any field, q = X, X-adic sums; 𝒩⁺ as an unconditional sum over ℤ². Rests on Theorem 113 as formalised, so it holds given Lemma 3.1 of the paper, as the addendum's "proved, given Theorem 113" does. The comparison of the Hecke domains with the cone (the case analysis of the proof, (D4)) is proved for all k (`cone_iff_A`, `cone_iff_B`). `corollary9_B` does not need ℓ ≥ 1 (broader). Not formalised: |q| < 1, and (D2) as for Theorem 113. The remarks after the corollary (F₁ = −A_{2k+1} − …, roots of unity) are not part of it.
- **Verdict:** matches.

## v105 Theorem 114

- **Lean:** `MockTheta.V105.theorem114` (`lean/MockTheta/Theorem114.lean`), proved.
- **Definitions:** 𝔴₊ = Σ Q^{i²−2i}u_{−2i}/(Q)_{2i}, 𝔴₋ = Σ Q^{i²−i}u_{−2i−1}/(Q)_{2i+1} (`wP`, `wM`), as in v105 §0 item 5. rule(A₃(2, ℓ)) (`RA3`) is the double sum R^{(3)}_{2,ℓ} of Theorem 111 with u_{−κ} replaced by Q·u_{−κ+1}. This is the first step of v105's proof ("where the rule for F₃ gives Q^{j−1}u_{j−1} it now gives Q^j u_j", so rule(A₃) = Q·Σ_{κ≥0} h⁽³⁾_{κ+1}u_{−κ}); Lean takes it as the definition, in the same way as Theorem 111 takes the double sum of v101 §1 as rule(F₃). That A₃ is the series of F₃ with qⁿ removed, and what the rule does to it, are not formalised.
- **Statement:** rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ and rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋, for any sequence u with v(u_κ) ≤ 1, derived from Theorem 111 (𝔳_± of the shifted sequence are Q·𝔴₋ and Q²·𝔴₊). As in v105. The addendum's application with the lattice values and M15 (𝒩⁻ of the components (3, 3), (3, 1)) is not part of the theorem.
- **Verdict:** matches.

## v105 Theorem 115

- **Lean:** `MockTheta.V104.theorem115` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** the four sums Σ Q^{i²−2i}a_{2i}/(Q)_{2i} = N(1,2)/(Q)∞, Σ Q^{i²−2i}b_{2i}/(Q)_{2i} = N(3,2)/(Q)∞, Σ Q^{i²−i}a_{2i+1}/(Q)_{2i+1} = Q³N(4,2)/(Q)∞, Σ Q^{i²−i}b_{2i+1}/(Q)_{2i+1} = N(2,2)/(Q)∞. As in v105. Cauchy's summation, which v105 takes as given, is proved in Lean.
- **Verdict:** matches.

## v107 Lemma P87

- **Lean:** `MockTheta.V107.lemmaP87` with `lemmaP87_a`, `lemmaP87_R00`, `_R01`, `_R10`, `_R11` (`lean/MockTheta/Schur.lean`), proved.
- **Statements:** (a) P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N − 3λ)/2⌋] = 1 for N ≥ 0 (integer division ⌊·/2⌋ is Lean's `Int` division, which rounds down for the divisor 2); (b) (R00), (R01), (R10), (R11) for j ≥ 0, exponents and indices as in v107 §1.
- **Scope:** polynomial identities in a field with q ≠ 0 (ℤ[q] not formalised).
- **Verdict:** matches.

## v107 Lemma P88

- **Lean:** `MockTheta.V107.lemmaP88` (`lean/MockTheta/Schur.lean`), proved.
- **Statement:** D_{κ+1} = Σ_n (−1)ⁿq^{n(5n+1)/2}[κ; ⌊(κ − 5n)/2⌋] and e_{κ+1} = Σ_n (−1)ⁿq^{n(5n−3)/2}[κ; ⌊(κ − 5n)/2⌋ + 1] for κ ≥ 0, that is Schur's identities for κ ≥ 1 with the index shifted by one; the exponent n(5n−3)/2 written as n(5n+1)/2 − 2n.
- **Scope:** as Lemma P87.
- **Verdict:** matches.

## v107 Theorem 118

- **Lean:** `MockTheta.V104.theorem118` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄ with T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}) (v106 §1). As in v107. The proof is v107's (Lemma P87 (b) and Cauchy's summation), with Cauchy's summation now proved.
- **Verdict:** matches.

## v109 Lemma P89

- **Lean:** `MockTheta.V109.lemmaP89` (`lean/MockTheta/LemmaP89.lean`), proved.
- **Definitions:** H_n(2, ℓ; 0; q) = Σ_{m≤n} q^{m²+m}[n+m+χ; 2m+χ], χ = ℓ − 1 (`H2`), the form of the proof; `H2_symm` gives Σ_m q^{m²+m}[n+m+χ; n−m], which is (1.1) of the paper for k = 2, b = 0 (one factor, n₁ = m, c₁ = 2m + χ). The step from (1.1) is one line and not formalised. E and Õ (`omE`, `omO`) are the even part of ω and the odd part without its factor q^{1/4}.
- **Statement:** H_n(2, 1; 0) = z₁₀·E(−q^{n+1}) + q·z₁₁·Õ(−q^{n+1}) and H_n(2, 2; 0) = z₀₁·E(−q^{n+1}) + z₀₀·Õ(−q^{n+1}), for all n ≥ 0. With E(r) = z₁₀, O(r) = q^{3/4}z₁₁, E(1) = z₀₀, O(1) = q^{1/4}z₀₁ and O = q^{1/4}Õ (checked by hand from the definition of ω), these are the two identities of v109 §0 item 3: the quarter powers multiply to q in the first and cancel in the second.
- **Scope:** Laurent series over any field, X-adic sums.
- **Verdict:** matches.

## v128 Lemma P104

- **Lean:** `MockTheta.V128.lemmaP104_φ` ("φ_α"), `lemmaP104_ψ` ("ψ_m") (`LemmaP104.lean`), and now the whole `MockTheta.K2P104.lemmaP104_whole` (`K2P104.lean`); status proved.
- **Definitions:** the coefficients `Aφ q a r` = q^{−(r+1)(a−1−r)}[a + r + 1; 2r + 2] and `Bψ q m r` = q^{−r(m−1−r)}[m + r; 2r + 1]; with a = j + 1 (α = 2a + 1 = 2j + 3) these are the coefficients of v128 §0 item 1, q^{−(r+1)(j−r)}[j + r + 2; 2r + 2] for r ≤ j, and q^{−r(m−1−r)}[m + r; 2r + 1] for r < m. φ_α = x + Σ_r Aφ·x^{−r}(x)_{r+1} (a = 0 gives φ₁ = x) and ψ_m = Σ_r Bψ·x^{−r}(qx)_r. The bases and 𝒯₁, 𝒯₂ are those of v105 (`T1val`, `T2val`), as in the entry on Theorem 113.
- **Statements:** 𝒯₁φ_α = x^{1−a}(1 + x^α)/(1 + x) and 𝒯₂ψ_m = x^{1−m}(1 − q^mx^{2m})/(1 − qx²), at the points x = qⁿ (n ≥ 1 for φ) in Laurent series at q = X, and as polynomial identities after clearing denominators for every x ≠ 0. This is the first sentence of the lemma (the two formulas hold).
- **Not formalised:** the second sentence, the uniqueness of φ_α and ψ_m (Step 3 of v128); the docstrings say so.
- **Re-review (23 Dec 2026, `7f36a51`):** the uniqueness (the second sentence) is now stated: an element cx + Σ_{j<J}c_jx^{−j}(x)_{j+1} of the domain of 𝒯₁ with image x^{1−a}(1 + x^{2a+1})/(1 + x) has c = 1 and c_j = A_{a−1,j} (zero for j ≥ a), and the same for 𝒯₂ and ψ_m; so φ_{2a+1}, ψ_m are the only such elements.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v148 Lemma P123

- **Lean:** `MockTheta.ZS.lemmaP123_i` (part "i") and `MockTheta.ZS.lemmaP123_ii` (part "ii"), `lean/MockTheta/LemmaP123.lean`; status proved since commit `149e506` (both parts (i), (ii) tagged and proved).
- **Definitions:** E = 1/((sz; Q)∞(s/z; Q)∞) (`E`), θ_N = CT[Θ(z)E(z)z^N] (`θN`), τ(N) = (−1)^{⌊N/3⌋}s^{N(N+2)/3} = (−1)^{⌊N/3⌋}Q^{N(N+2)/6} for N ≢ 2 mod 3 and 0 otherwise (`τ`; Lean's integer division and remainder are the floor and the nonnegative remainder, so N = −1 gives 0, as it should). The two theta series have the coefficients (−1)^mQ^{m²−m} (`c1`, written s^{4·m(m−1)/2}) and s^{l²} (`c2`). All as in v148.
- **Statements:** (i) (Q²; Q²)∞·Θ(z)E(z) = (1 − z⁻²)·S₁·S₂ (the division by (Q²; Q²)∞ written as a product); (ii) θ_N = τ(N) − τ(N − 2) for every integer N, and θ_{−N} = θ_N. As in v148.
- **Not formalised:** the list of values θ₀ = 2, …, θ₅ = s⁵ (a direct evaluation of (ii); the docstring says so). Not a lettered part, so the generator counts the lemma as proved; it is a direct evaluation of (ii).
- **Verdict:** matches ((i), (ii); the list of six values is an evaluation of (ii), not stated).

## v148 Lemma P124

- **Lean:** `MockTheta.ZS.lemmaP124_i` ("i, recurrence", `MomentsK1.lean`), and now the whole `MockTheta.K2P124.lemmaP124` (`K2P124.lean`); status proved.
- **Definitions:** γ_n = Σ_{j<n} Q^{j(n−1−j)} (`γ`, γ₀ = 0), in K[[s]] with Q = s². As in v148/v149.
- **Statement:** γ₁ = 1, γ₂ = 2, γ_{n+2} = Qⁿγ_n + 2 for every n ≥ 0 (v148 writes it for n ≥ 3 as γ_n = Q^{n−2}γ_{n−2} + 2; v149 uses it for every n ≥ 0).
- At the first review the equivalent form and (ii) (Kronecker's identity) were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (i) with the equivalent form L(x) = x²L(Qx) + x(1 + x)/(1 − x); (ii) Kronecker's identity for Q < |x| < 1, L(x) − L(Q/x) = x(Q)∞²(x²; Q)∞(Q/x²; Q)∞/((x; Q)∞(Q/x; Q)∞)², and at x = sz, L(sz) − L(s/z) = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z). Both are now proved, not quoted.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v149 Lemma P126

- **Lean:** `hasSum_Θ` ("i"), `CT_Θ_H` ("ii, j ≥ 0"), `CT_Θ_H_neg`, `CT_Θ_H_odd`, `lemmaP126_iii` (`ZSeries.lean`, `MomentsK1.lean`), and now the whole `MockTheta.ZS.lemmaP126` (`BlrP126.lean`); status proved.
- **Definitions:** the ring ℚ[z, z⁻¹][[s]] of v148–v153 is K[z, z⁻¹][[s]] over any field K with the topology of coefficientwise convergence, Q = s². Θ = (Q)∞(z²; Q)∞(z⁻²; Q)∞ (`Θ`), CT the constant term in z coefficient by coefficient in s (`CT`), H_m = Σ_i [m; i]_Q z^{m−2i} (`H`), e_{m,j} = (Q^j; Q)_m + Q^j(Q^{j+1}; Q)_m (`eC`). All as in v149.
- **Statements:** (i) Θ(z) = Σ_k (−1)ᵏ(Q^{k(k+1)/2} + Q^{k(k−1)/2})z^{2k}, which is (−1)ᵏQ^{k(k−1)/2}(1 + Qᵏ)z^{2k} of v149; from the Jacobi triple product of the library, as in v149. (ii) CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j} for j ≥ 0; = 0 for −m < j < 0 (the formula there, since e_{m,j} = 0); CT[Θ·H_m·z^N] = 0 for N ≢ m mod 2. (iii) e_{m,j}(Q)_j = (1 − Q^{m+2j})(Q)_{m+j−1} for j ≥ 1 (written with j + 1, as a product in place of the quotient), e_{m,0} = (Q)_m for m ≥ 1, e_{0,0} = 2.
- **Not formalised** (the docstrings say so): (ii) for j ≤ −m, where v149's "every integer j" also claims the formula (the value is not zero there; it is not used later); (iii) for −m < j < 0 as a statement about e_{m,j} (its only use, the vanishing of the constant terms, is `CT_Θ_H_neg`).
- **Re-review (23 Dec 2026, `7f36a51`):** (ii) for every integer j, with e_{m,j} (`bla_eL`) in K⸨s⸩ and the quotient by (Q)_j a division there, and (iii) with e_{m,j} = 0 for −m < j < 0 as a statement about e_{m,j}. These were the two omissions recorded above. For j ≤ −m the value e_{m,j} is whatever (ii) makes it, as in the text.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v149 Lemma P127

- **Lean:** `MockTheta.ZS.lemmaP127` (whole), with `hasSum_xm` ((i)), `lemmaP127_ii` ((ii)), `lemmaP127_iii` ((iii)), `lean/MockTheta/MomentsK1.lean`; status proved. (Reviewed 9 Dec 2026; the whole tag added in `0ca863a`.)
- **Definitions:** x_m = Q^{m/2}·CT[Θ(z)H_m(z)L(sz)] (`xm`, with Q^{m/2} = s^m), L(sz) = Σ_n γ_n sⁿzⁿ (`Lsz`), φ_m(1) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}[m + j; j] (`φ1`). As in v149.
- **Statements:** (i) x_m = Q^m·Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}e_{m,j}γ_{m+2j}; (ii) x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_mφ_m(1) for every m ≥ 0; (iii) Σ_{m≥i} [m; i]Q^mφ_m(1) = Qⁱ for every i ≥ 0. All three as in v149.
- **Scope:** K[[s]], Q = s², any field K. The clause of (i) "a power series in Q with integer coefficients" is not stated, as the docstring says. I accept the whole tag: the clause is read off the formula of (i) term by term (e_{m,j} and γ_n are polynomials in Q with integer coefficients, and the sum converges Q-adically), the "one line away" of convention 1, and Theorem 144 does not use it.
- **Verdict:** matches.

## v149 Lemma P128

- **Lean:** `MockTheta.ZS.lemmaP128_ii` ("ii", `LemmaP129.lean`), and now `MockTheta.ZS.bla_mehler` ("i", `BlrP128.lean`); status proved.
- **Definitions:** ỹ_κ = Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)] (`yt`, with Q^{κ/2} = s^κ); G_i = Σ_κ [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}ỹ_κ (`Bt yt i`, summed over j = i − κ; checked term by term), 1/(Q)_l (`Pinv`).
- **Statement:** (ii) G_i = Σ_{l≥0} x_{i+l}/(Q)_l, as in v149.
- At the first review (i), the q-Mehler formula, was not formalised; it is now (below). The Lean proof uses only its coefficient of w^κ, E(z)·s^κH_κ(z) = Σ_i [κ; i]Q^{κ−i}A_i, proved directly (`E_mul_H`); that is all (ii) needs.
- **Re-review (23 Dec 2026, `7f36a51`):** (i), the q-Mehler formula Σ_κH_κ(z)h_κ(t, u)/(Q)_κ = (tu; Q)∞/((tz)∞(t/z)∞(uz)∞(u/z)∞) with h_κ(t, u) = Σ_i[κ; i]tⁱu^{κ−i}, as in the addendum.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v149 Lemma P129

- **Lean:** `MockTheta.ZS.lemmaP129` (`lean/MockTheta/LemmaP129.lean`), proved, whole tag.
- **Statement:** for any power series v_κ and c, with B_i as above (`Bt v i`): v_κ = Σ_i [κ; i]Q^{κ−i}B_i (`cc κ i` = [κ; i]Q^{κ−i}), and the recurrence v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1} for all κ holds if and only if B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i for all i. As in v149, by the operators D, T of its proof.
- **Scope:** power series in s over any field (v149: power series in Q; broader).
- **Verdict:** matches.

## v149 Lemma P130

- **Lean:** `MockTheta.ZS.lemmaP130` (whole tag), `lemmaP130_α` (part "α"), `lemmaP130_β` (part "β"), `lean/MockTheta/LemmaP130.lean`; status proved.
- **Definitions:** the negative cone sums of k = 1 (`Nminus α₀ β₀`): the sum over (ν, n′) ∈ ℤ² with |X| ≤ |Y|, X = 10n′ + α₀, Y = 6ν + β₀, of w·(−1)^{ν+n′}Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120}, w = ½ on |X| = |Y|; the exponent is written in s = Q^{1/2} as ν(3ν + β₀) − n′(5n′ + α₀) (`coneE`, with the identity 60·coneE = 5Y² − 3X² + 3α₀² − 5β₀²; checked by expanding). On the cone this exponent is ≥ 0 for (3, 1) and (1, 1), so the truncation to ℕ in Lean changes nothing. P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}, as in `docs/blr-components-theorems-v1.md` §0.2 and v149. θ_n and ỹ_κ as in the entries on Lemma P123 and Lemma P128.
- **Statements:** (α) Σ_{a,b≥0} Q^{ab+n/2}θ_n = 2P₁ and ỹ₀ = 2P₁; (β) Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1}) = 2Q·P₃ and ỹ₁ = 2Q·P₃; n = a + b + 1, the double sums as sums over ℕ × ℕ. As in v149.
- **Scope:** power series in s over a field with 2 ≠ 0 (for the weight ½). The proof folds the double sum onto the cone by an explicit injection, as v149 does with its table.
- **Verdict:** matches.

## v149 Theorem 144

- **Lean:** `MockTheta.ZS.theorem144` (whole tag) and `theorem144_γ` (part "γ"), `lean/MockTheta/LemmaP129.lean`, `LemmaP130.lean`; status proved.
- **Definitions:** the lattice values u_{−κ} (`uK`) by u₀ = −P₁, u₋₁ = −Q·P₃ and u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}, with the cone sums of the entry on Lemma P130: the definition in the statement of Theorem 144. ỹ_κ = Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)] (`yt`).
- **Statements:** for every κ ≥ 0, u_{−κ} = −½·ỹ_κ; and (γ) ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}, from Lemmas P127 (ii), (iii), P128 (ii) and P129 with c = −2. The whole theorem by induction from (γ) and Lemma P130, as in v149 §4.
- **Scope:** over a field with 2 ≠ 0. That these u_{−κ} are the lattice values of (F2) (Theorems 94, 103 of v92, v96) is how v149 defines them and is not part of the statement.
- **Verdict:** matches. With Lemma P130 the whole chain of v148–v149 from the cone sums to the constant terms is formal, except Lemma P124 (ii) and Lemma P128 (i), which the proof does not use.

## v150 Lemma P134

- **Lean:** `MockTheta.RS.lemmaP134` (`lean/MockTheta/LemmaP134.lean`), proved, whole tag.
- **Definitions:** the negative cone sum (`NminusG k α β`) with p = 2k + 3, p′ = P = 2k + 1: the sum over (ν, n′) ∈ ℤ², |X| ≤ |Y|, X = 2pn′ + α, Y = 2Pν + β, of w·(−1)^{ν+n′}Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}, w = ½ on the edge; the exponent in s = Q^{1/2} is ν(Pν + β) − n′(pn′ + α) (`coneEg`, with the identity times 4pP). For k = 1 it is the cone sum of Lemma P130 (`NminusG_one`). b_β(m) (`bβ`) = (−1)^{⌊m/P⌋}Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)} for m + 1 ≡ ±ℓ mod P, β = P − 2ℓ, else 0; Lean writes the exponent of s as ((m + 1)² − ℓ²)/P + ℓ − 1, and I checked that the two are equal: (P − 2)² − (P − 2ℓ)² = 4(ℓ − 1)(P − 1 − ℓ). The truncation of exponents to ℕ in Lean changes nothing: the b_β exponent is ≥ ℓ − 1 ≥ 0, and the cone exponent is ≥ 0 at every cone point (checked for k ≤ 7, all j, ℓ, |ν|, |n′| ≤ 60; it also follows from the one-to-one matching with the double sum).
- **Statement:** for 0 ≤ j ≤ k and 1 ≤ ℓ ≤ k (that is α = P − 2j, β odd with 1 ≤ β ≤ P − 2): 2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)), n = a + b + 1. As in v150, for every k.
- **Scope:** power series in s over a field with 2 ≠ 0. Remark 3 of v150 (the quadratic form) is not a statement.
- **Verdict:** matches. This is the folding step of Theorem 145 for every k; with Theorem 144 it is the formal base of the k = 2 proof and of v151–v153.

## v151 Lemma P135

- **Lean:** `MockTheta.RS.lemmaP135_i`, `lemmaP135_ii`, `lemmaP135_iii` (`LemmaP135.lean`), `lemmaP135_iv` ("iv, the bound", `LemmaP135iv.lean`), `km_Θ_Xk` ("iv, Θ·𝒳 = G", `K158X.lean`), and now `lemmaP135_iv_whole` ("iv") and the whole `lemmaP135_whole` (`K157U.lean`); status proved.
- **Definitions:** X̃_κ(r, ρ) (`Xt`), Y_κ(r, ρ) (`Y`), ϑ_ρ, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), μ_{N,κ} = CT[Θ·z^N·H_κ], [κ; (κ + t)/2], 1/(Q)_κ: all as in v151 §0 and v143 (reviewed 9 Dec).
- **Statements:** (i) Q^{(κ² − (ρ−r)²)/4}X̃_κ(r, ρ) = Y_κ(r, ρ) ∈ ℤ[Q]; (ii) the properties of μ_{N,κ} and Σ_κ[κ; (κ + t)/2]μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}; (iii) the coefficients of G_{r,ρ} and G(1/z) = G(z); (iv) ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2, 𝒳_{r,ρ} converges coefficient by coefficient with the coefficient of z^d of order ≥ (|d| − |r| − 5k − 2)/2, Θ·𝒳_{r,ρ} = G_{r,ρ}, and 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ} for r ≥ 1 (𝒳_{0,ρ} = 0).
- **Scope:** over a field with 2 ≠ 0 for (ii)–(iv), any field for (i); the bound for |ρ| ≤ k.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part": the rest of (iv) is now formalised).

## v151 Lemma P136

- **Lean:** `MockTheta.RS.lemmaP136` (`lean/MockTheta/LemmaP136.lean`), proved, whole tag.
- **Definitions:** N^{(k)}(ρ, σ) = Σ_n (Q^{n((k+1)(2k+1)n + (2k+1)ρ − (k+1)σ)} − Q^{((k+1)n + ρ)((2k+1)n + σ)}) (`Nk`, exponents `e1`, `e2`), the numerators of v142–v144; the coefficients (−1)^{ℓ−ρ}Q^{((ℓ−ρ)² + ℓ − 1)/2}N^{(k)}(ρ, 2ℓ) (`Cco`) and C_{ℓ,ρ} = Cco/(Q)∞ (`Cm`), the matrix of v144; J(z) = Σ_n (−1)ⁿQ^{n²/2}zⁿ (`J`), B_β(z) = Σ_m b_β(m)z^{−m} (`Bβ`, with b_β of the entry on Lemma P134). The truncation of the exponents of N^{(k)}(ρ, 2ℓ) to ℕ changes nothing: both exponents are ≥ 0 for 1 ≤ ρ, ℓ ≤ k (Lean proves the first is ≥ |n|; the second is a product of two factors of the same sign).
- **Statements:** Σ_{ρ=1}^k Cco_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹J(z)B_β(z); J·E = (Q)∞ (the triple product, in Lean's form of J = (Q)∞/E); E(z)·Σ_ρ C_{ℓ,ρ}G_{r,ρ}(z) = (z^{r−1} − z^{−r−1})B_β(z) for every integer r. As in v151.
- **Scope:** K[z, z⁻¹][[s]] over any field. The proof compares the coefficients of z^d in the classes of d mod 2(k + 1), as v151 does with its sums S(c).
- **Verdict:** matches.

## v151 Lemma P137

- **Lean:** `MockTheta.RS.lemmaP137` (whole tag) with `lemmaP137_i`, `lemmaP137_ii`, `lemmaP137_iii` (parts "i", "ii", "iii"), `lean/MockTheta/LemmaP137.lean`; status proved.
- **Definitions:** 𝔑_{r,ρ} = Σ_κ Q^{(κ² − 2κ − (ρ−r)²)/4}X̃_κ(r, ρ)u_{−κ}/(Q)_κ (`frakN`, terms `frakT`, in K((s)); the exponent as a power of s, (κ² − 2κ − (ρ−r)²)/2, an integer whenever X̃_κ ≠ 0), with the lattice values u_{−κ} of k = 1 (`uK`, the definition of Theorem 144). As in v144 and v151.
- **Statements:** (i) 𝔑_{r,ρ} converges in K((s)) and equals −½Σ_{n≥1} γ_n sⁿ CT[zⁿE(z)G_{r,ρ}(z)]; (ii) Σ_ρ C_{ℓ,ρ}CT[zⁿE(z)G_{r,ρ}(z)] = b_β(n + r − 1) − b_β(n − r − 1) for every integer n; (iii) Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −½Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + r − 1) − b_β(n − r − 1)). As in v151, for every integer r.
- **Scope:** over a field with 2 ≠ 0. The docstring notes that the order bound of Lemma P119 (a), which v151 cites for the convergence in (i), is not needed: Theorem 144 already gives u_{−κ} as s^κ times a power series. So the proviso "given Lemma P119 (a)" of v151 is not used in the formal proof.
- **Verdict:** matches.

## v151 Theorem 146

- **Lean:** `MockTheta.RS.theorem146` (`lean/MockTheta/LemmaP137.lean`), proved, whole tag.
- **Statement:** for k ≥ 1, 1 ≤ r ≤ k + 1, 1 ≤ ℓ ≤ k: Σ_{ρ=1}^k C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)} in K((s)) (Q^{(r−1)/2} = s^{r−1}; 𝒩⁻ is `NminusG` of Lemma P134 with α = P − 2(r − 1)). From Lemma P137 (iii) and Lemma P134 with j = r − 1, as in v151 §4.
- **Scope:** over a field with 2 ≠ 0. All the inputs v151 names (Theorem 144, Lemma P134, Lemma P126, the triple product) are themselves formal, and Lemma P119 (a) is not needed.
- **Verdict:** matches. The collapse of v144 is thereby a formal theorem for every k, every row 1 ≤ r ≤ k + 1 and every column ℓ.

## v152 Lemma P138

- **Lean:** `MockTheta.V152.lemmaP138` (whole tag), `lemmaP138_i`, `lemmaP138_ii` (parts "i", "ii"), `lean/MockTheta/LemmaP138.lean`; status proved.
- **Definitions:** ψ̃_r (`psiT`): the closed form of Lemma P104 (v128) at q = 1/Q, the same coefficients as the formalised Lemma P104, evaluated at x.
- **Statements:** (i) ψ̃₀ = 0, ψ̃₁ = 1 and ψ̃_{r+1}(x) = (x⁻¹ + x/Q)ψ̃_r(x) + (1 − x/Q)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x) for r ≥ 1; (ii) ψ̃_r(1) = Σ_{i<r} Q^{i(r−1−i)} = γ_r for every r (both sides 0 at r = 0). As in v152.
- **Scope:** Q ≠ 0, x ≠ 0 in any field (so as identities over ℤ[Q, Q⁻¹] by taking rational functions). The proof of (ii) takes the generating function of the values from the recurrence of the coefficients of Lemma P104 instead of from the values ψ̃_r(Q^{−n}), and reproves the recurrence of γ_n: Lemma P124, which v152 cites, is not used.
- **Verdict:** matches.

## v152 Lemma P139

- **Lean:** `MockTheta.V152.lemmaP139` (whole tag), `lemmaP139_i` (`LemmaP139.lean`), `lemmaP139_ii`, `lemmaP139_iii` (`Theorem147.lean`, `LemmaP139.lean`); status proved.
- **Definitions:** V = R[x, x⁻¹], η and F ↦ F(x/Q) as substitutions (`sb`), 𝒟 (`Dop`), 𝐙 (`Zop`), Λ_v (`Lam`, Λ_v[x^e] = v_{−e}), the solutions v of the three-term relation for every j (`IsSol`); Sym in the basis H_κ, with τ(H_κ) = s^{−κ}x^κ (`tau`), ζ (`zeta`), 𝒰_r (`calU`), P_r (`Pop`). As in v152 §0.
- **Statements:** (i) the operator identity and Λ_v[𝒟G] = G(1); (ii) τ(ζf) = 𝐙τ(f), ζ is multiplication by z + 1/z on the H_κ of v149, and (τf)(x = Q) = ½CT[Θ·E·f] for f = Σ b_λH_λ; (iii) Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r·f))(x = Q) for every solution v, r ≥ 0, f in Sym. As in v152.
- **Scope:** (i), (iii) over any field with s a unit, Q = s²; (ii)'s second statement in K((s)) with 2 ≠ 0 and coefficients b_λ in K[[s]].
- **Verdict:** matches.

## v152 Theorem 147

- **Lean:** `MockTheta.V152.theorem147` (`lean/MockTheta/Theorem147.lean`), whole tag; status proved.
- **Definitions:** 𝔐_ρ[ψ_r] (`frakM`, terms `frakMt`): the sum of v144 for 𝔐_ρ = 𝔑_{1,ρ} with u_{−κ} replaced by Λ_u[x^κψ̃_r] = Σ_i ψ̃_{r,i}u_{−κ−i}, the definition of 𝔐_ρ[w] in v144 §0 with w = ψ_r; the lattice values u_j of positive index from the three-term relation (`uZ`), those of nonpositive index from Theorem 144 (`uK`); ψ̃_r from Lemma P104 at q = 1/Q (`psiV`; the factor x^{−n}(x/Q; 1/Q)_n is (qx; q)_n at q = 1/Q).
- **Statement:** for k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1: Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)} + γ_{r−ℓ}, with γ_{r−ℓ} = Σ_{i=0}^{e} Q^{i(e−i)}, e = r − ℓ − 1 (γ₀ = 0, and ℕ-subtraction gives γ₀ for r ≤ ℓ, the empty sum).
- **Scope:** K((s)) over a field with 2 ≠ 0; k ≥ 1 (v152: k ≥ 2; broader). The statement is about Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r], not about rule(B_α) itself: the identification rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r] (Corollary 21 (a) of v144) is not formalised, and the docstring says so. Since v152 states the theorem "given Corollary 21 of v144", the whole tag is justified with that proviso, as for Theorem 113 given Lemma 3.1. Of the other inputs v152 names, all are formal (Theorem 144, Lemmas P135–P137, Theorem 146, Lemma P104).
- **Update (commit `7b9a30a`):** Corollary 21 (a) is now formalised (`corollary21_a_B`, from M29 (a) proved in `d4c1718`), and `observationM15` combines the two: the statement about rule(B_α) itself is in Lean without a proviso.
- **Verdict:** matches.

## v152 Lemma P140

- **Lean:** `MockTheta.V152.lemmaP140` (whole tag, added in `689105b`), `lemmaP140_i` (part "i"), `lemmaP140_ii` (part "ii"), `lean/MockTheta/LemmaP140.lean`; status proved.
- **Definitions:** m_j(x′) through the closed form of Lemma P104 (`mV`, `mV_phiV`: m_j = φ̃_{2j+3}(x′)/x′ with q = 1/Q, x′ = x/Q, m₋₂ = 1); τ″ (`tau2`, τ″(H_λ) = x′^{λ+1}), M″_v = Λ_v∘τ″, Σ(f) = f(Y = 1) (the sum of the coefficients in the basis H_λ), U_n (`UopA`, `Ud`), the solutions v (`IsSol`). As in v152 §4.
- **Statements:** (i) m₋₂ = m₋₁ = 1, m₀ = 1/x′, and m_j(x′) = (x′⁻¹ + x′)m_{j−1}(x′) + (1 − x′)m_{j−1}(x′/Q) − m_{j−2}(x′) for j ≥ 0 (the starting values are the definitions of v152); (ii) Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] + Σ_{i=−1}^{j−1} m_i(1/Q)·Σ(U_{j−1−i}·f) for every solution v, j ≥ −1 and f in Sym. As in v152.
- **Scope:** any field with q = 1/Q a unit, in R[x′, x′⁻¹]. v152 states the lemma "given Lemma P104 of v128"; in Lean the m_j are defined from P104's closed form (P104 itself is formalised, reviewed above), so the proviso is the definition, as the docstring says.
- **Verdict:** matches.

## v153 Lemma P141

- **Lean:** `MockTheta.V152.lemmaP141` (`lean/MockTheta/LemmaP141.lean`), whole tag; status proved.
- **Definitions:** H_κ in F[z, z⁻¹] (`HL`), g(z) ↦ g(z/s), g(sz) (`sb s⁻¹`, `sb s`); 𝐓 (`Traise`) on the coefficient vectors in the basis H_λ; CT[Θ·g·f] (`pairL`); Σ(f) = b(1); E, U_{N−1} (`Uz`).
- **Statements:** (i) H_κ(z/s) − H_κ(sz) = (z − z⁻¹)s^{−κ}(1 − Q^κ)H_{κ−1}(z) (for κ ≥ 1; both sides 0 at κ = 0); (ii) CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)CT[Θ·U_{N−1}·f] for N ≥ 1, at N = 0, and the evenness in N, which together give every integer N (U_{−N−1} = −U_{N−1}); (iii) Σ(f) = ½CT[Θ·E·𝐓f]. As in v153.
- **Scope:** (i) over any field with s a unit, Q = s²; (ii), (iii) in K((s)) with 2 ≠ 0, f = Σ b_λH_λ with b_λ in K((s)). The generating function of the q-Hermite polynomials, which v153 quotes as classical, is not used: (i) is proved from the definition of H_κ.
- **Verdict:** matches.

## v153 Lemma P142

- **Lean:** `MockTheta.V152.lemmaP142` (whole tag), `lemmaP142_i`, `lemmaP142_ii`, `lemmaP142_iii`, `lemmaP142_sums` (parts "i", "ii", "iii", "the sums over ρ"), `lean/MockTheta/LemmaP142.lean`; status proved.
- **Definitions:** R_c(ρ′), S_c(ρ′) from their definitions in v153 §2 (the terms Y_κ(1, ρ′)/(Q)_κ·M″[U_cH_κ] and Y_κ(1, ρ′)/(Q)_κ·Σ(U_cH_κ)); E_i = CT[E·z^{−i}] (`Ec`); a_{c,ρ′}(N) = CT[U_{N−1}G_{c+1,ρ′}], in Lean 2·`ud`, twice the coefficient of z^N in U_c(ϑ_{ρ′} − ϑ_{−ρ′}), with the identity `CT_G_Uz`; w_c(n), C_{ℓ,ρ} as in v153.
- **Statements:** (i) the two series for R_c(ρ′), S_c(ρ′), with all families summable (the summability is proved with Lemma P135 (iv), which is now formal); (ii) s^{−ρ}(ϑ_{ρ′} − ϑ_{−ρ′})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s), coefficient by coefficient; (iii) for c ≥ 0 and every integer n, ½Σ_ρ C_{ℓ,ρ}s^{−ρ}Σ_i E_i(s^{−(n+i)} − s^{n+i})a_{c,ρ′}(n + i) = w_c(n); and the two sums over ρ of the "Hence". As in v153.
- **Scope:** K((s)), K a field with 2 ≠ 0, Q = s², 1 ≤ ℓ ≤ k, c ≥ 0; the sum over n ≥ 1 written over n ≥ 0 with γ₀ = 0.
- **Verdict:** matches.

## v153 Lemma P143

- **Lean:** `MockTheta.V152.lemmaP143` (whole tag), `lemmaP143_i` to `lemmaP143_iv` (parts "i" to "iv"), `lean/MockTheta/LemmaP143.lean`; status proved.
- **Definitions:** b_β (`bβ`), c(m) (`cβ`, c(m) = s^{−m}b_β(m)), 𝒲(a) (`Wβ`), w_c (`wβ`), γ_n, 𝒩⁻_{(α,β)}, P = 2k + 1; as in v153.
- **Statements:** (i), (ii), (iii) as in v153; (iv) Σ_{n≥1} γ_n sⁿw_c(n) = s⁻¹Σ_{i=0}^{c} 𝒲(k − c + 2i) for every c ≥ 0 (v153: 0 ≤ c ≤ k; broader, and the docstring says so), and w_c(0) = 2s⁻¹[c ≥ k − ℓ] for 0 ≤ c ≤ k − 1.
- **Scope:** K((s)), K a field with 2 ≠ 0 (any field for (iv)), 1 ≤ ℓ ≤ k. v153 states the lemma given Lemma P134 of v150, which is formalised (reviewed above).
- **Verdict:** matches.

## v153 Lemma P144

- **Lean:** `MockTheta.V152.lemmaP144` (`lean/MockTheta/LemmaP144.lean`), whole tag; status proved.
- **Definitions:** m_i as in Lemma P140 (m_i = `mV (1/Q) (i + 2)`), evaluation at x′ = 1/Q (`evU`), γ_r = Σ_{i<r} Q^{i(r−1−i)} (`γR`).
- **Statements:** for n ≥ 0, m_n(1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n and Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1}. v153 states the sum also for n = −1, where it is m₋₁ = 1 = 1 + Q⁰γ₀ by the definitions.
- **Scope:** Q a unit of any field. The functional equation of the generating function is proved through the column generating functions of the A_{a,r} of Lemma P104 and a telescoping in R((w)); Lemma P124 of v148, which v153 cites, is not used.
- **Verdict:** matches.

## v153 Theorem 148

- **Lean:** `MockTheta.V152.theorem148` (`lean/MockTheta/Theorem148.lean`), whole tag; status proved.
- **Definitions:** 𝔐³_ρ[φ_α] (`frakM3`): the sum of v144 over κ = λ + 1 with Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i} written as Λ_u[Q·x^λ·φ̃_α(x/Q)], φ̃_α from the closed form of Lemma P104 at q = 1/Q (`phiV`), lattice values of positive index from the three-term relation (`uZ`); C_{ℓ,ρ} (`Cm`); 𝒩⁻ (`NminusG`, as in v151).
- **Statement:** for 1 ≤ ℓ ≤ k and α = 2n + 1, 0 ≤ n ≤ k, β = 2k + 1 − 2ℓ, d = ℓ − k + n: −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α] = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} (the sum written as Σ_{i ∈ [1, d)} s^{2i(d−i)} with d the natural number ℓ + n − k, so empty for d ≤ 1, as in the text).
- **Scope:** K((s)), K a field with 2 ≠ 0, Q = s²; k ≥ 1 (v153: k ≥ 2; broader). As for Theorem 147, the statement is about −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]; the identification with rule(A_α) (Corollary 21 (a) of v144) is not formalised, and the docstring says so. v153 states the theorem given Corollary 21 of v144, so the whole tag is justified with that proviso. The other inputs v153 names (Theorem 144, Lemmas P134, P135, P136, P140, P124) are formal or, for P124, not used (Lemma P144 is proved without it).
- **Update (commit `7b9a30a`):** Corollary 21 (a) is now formalised (`corollary21_a`), and `observationM15` gives the statement about rule(A_α) itself.
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v145 Theorem 141

- **Lean:** `MockTheta.V152.theorem141` (whole, `lean/MockTheta/Corollary23.lean`), with the parts `theorem141_a` ((a), `e18929a` and earlier), `theorem141_b` ((b)), `theorem141_c_B` and `theorem141_c_A` ((c)); status proved. (Reviewed 9 Dec 2026, commits up to `0ca863a`; the earlier reviews of the parts are summarised here.)
- **Definitions:** the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} and rule(A_α), rule(B_α) as tuple sums (`MockTheta.Rule`: the sum of v101 §1 with the polynomial [n − m + c; n − m]_q in x = qⁿ and the values u_j, Q^{j−1}u_{j−1}), for every Laurent polynomial weight W; k = K′ + 2; R^{(3)} is `R3`, the rule of A₁ = F₃.
- **Statement:** (a) the exponent of a term is −2E with E = Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m²/2 − m + (p − m)²/2 + p/2 + χ_{k−1}m (p the j of the text), E ≥ 0, each term has order at least E, and the terms of rule(A_α), rule(B_α) are summable for every weight; (b) 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔑_{r,ρ}[w] converge (every integer r, 0 ≤ ρ ≤ k + 1; broader than v145), and 𝔐³_ρ[w] in the form Q^{−(k+1)/2}𝔑_{k+1,ρ}[w], identified with 𝔐³_ρ by Lemma P118 (now formalised); (c) given M29 (a), R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]; given M29 (b), R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ and rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]. M29 enters as a hypothesis, as in v145, and is itself proved (entry v143 Observation M29).
- **Scope:** K((s)), Q = s², K a field with 2 ≠ 0 (used for A_α in (c)). Two differences, both stated in the docstrings: the formula for e₀ = e₀′ alone is not stated (it is the part of the exponent without the coefficient of xʲ), and the factorisation "Q^E times an element of ℚ[[Q]]" is replaced by the order bound, which is what the summability uses.
- **Verdict:** matches.

## v143 Lemma P117

- **Lean:** `MockTheta.V152.lemmaP117` (part "1 ≤ r, s ≤ k", `Theorem141c.lean`), and now the whole `MockTheta.K2P117.lemmaP117_all` (`K2P117.lean`); status proved.
- **Statement:** with α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s, Σ_s α_ρ(s) = C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, for 1 ≤ ℓ, ρ ≤ k. This is Lemma P117 of v143 at (r, s) = (ℓ, ρ) multiplied by (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+2ℓ−2)/4}; the exponents agree: s²/4 + ((ℓ−1)(ℓ+3−2ρ) + (ρ−1)²)/4 = s²/4 + ((ℓ−ρ)²+2ℓ−2)/4, and the sign (−1)ˢ = (−1)^{ℓ−ρ} on the terms that occur (s ≡ ℓ − ρ mod 2).
- **Scope:** K((s)), Q = s², any field; k ≥ 1 and 1 ≤ r, s ≤ k only (v143: all integers r, s). The Durfee rectangle identity, which v143 quotes as classical, is proved in Lean from Cauchy's summation.
- **Not formalised:** the lemma for r or s outside 1 … k (used in v143 for the rows r = k + 1 through Lemma P118, and for the general statement of Theorem 139).
- **Re-review (23 Dec 2026, `7f36a51`):** for every k ≥ 1 and all integers r, s: Σ_LQ^{(L²−(r−s)²)/4}X_L(r, s)/(Q)_L = N^{(k)}(s, 2r)/(Q)∞, the addendum's identity divided by Q^{(r−s)²/4}, with X_L(r, s) = 0 for L ≢ r − s mod 2.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v143 Lemma P116

- **Lean:** `MockTheta.Paths.lemmaP116` (whole, `lean/MockTheta/LemmaP116.lean`), with the parts `XX_succ` ((b)), `XX_zero_L` ((c)), `XX_zero_r`, `XX_top`; status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `aa2db66`.)
- **Definitions:** X_L(r, ρ) is `XX`, the defining sum of v143 over |j| ≤ L + |r| + |ρ| (as in the entry for Lemma P117).
- **Statement:** at Q = t², for all integers r, s and every L: (a) X_L(−r, −s) = X_L(r, s), X_L(r, −s) = −Q^{−rs}X_L(r, s), X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, k + 1) = 0; (b) the recursion, stated at L + 1; (c) X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ k; (d) X_L(1, s) = X_{L−1}(k − 1, k + 1 − s) and X_L(k, s) = Q^{(L−k+s)/2}X_{L−1}(k − 1, s); (e) for k = 2, X_L(1, s) = 1 and X_L(2, s) = Q^{(L−2+s)/2}. As printed (the text has "L ≡ r − s mod 2"; for the other parity both sides are 0).
- **Scope:** any field, Q = t², t ≠ 0. As in the text.
- **Verdict:** matches.

## v143 Observation M29

- **Lean:** `MockTheta.V152.observationM29` (whole), with `m29a` ((a)) in `lean/MockTheta/M29.lean` and `m29b_T3` ((b)) in `lean/MockTheta/Corollary23.lean`; status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `d5d7f9f`, `0ca863a`.) The same theorems carry the tag of Theorem 143 (b) of v146.
- **Definitions:** T_ℓ[s, κ] is the coefficient grouped from the tuples of the rule for F₁ (`Tgen ℓ 0`), as in the hypothesis `M29a` reviewed under Theorem 141. T³_ℓ[s, κ] (κ ≥ 1) is `T3`: the coefficient of u_{−κ} in the terms of R^{(3)} with j = s, defined as −Q^{−κ}·`Tgen ℓ 1 (s + κ − 1) (κ − 1)` because the rule gives Λ[−x⁻¹·x·x^{κ−1}] = −Q^{−κ}u_{−κ}, and `R3_hasSum` proves R^{(3)} = Σ_{s≥0, κ≥1} T³_ℓ[s, κ]·u_{−κ}. That is v143's definition (the terms with j = s and c − j + 1 = κ).
- **Statement:** (a) (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ) for s, κ ≥ 0; (b) (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−6κ+ℓ²+2ℓ−2ℓρ+2(k−1)ρ−k²+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ) for κ ≥ 1 (written at κ + 1). Both as printed; the terms of the wrong parity are 0 (`XX_odd`).
- **Scope:** K((s)), Q = s², any field K; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k. As in the text.
- **Verdict:** matches. (Request 8 is done: the earlier proviso on Tgen ℓ 1 against T³ is gone.)

## v144 Corollary 21

- **Lean:** `MockTheta.V152.corollary21` (whole, `lean/MockTheta/Corollary23.lean`), with `corollary21_a` ((a), `M29.lean`), `corollary21_a_B` (the half for B_α over any field) and `corollary21_b` ((b)); status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `013b071`.)
- **Statement:** (a) for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] for every r and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] for every α = 2n + 1; (b) rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ} (weights ψ₁ = 1, φ₃ = 1, φ₁ = x at q = 1/Q). Both as printed; (a) is Theorem 141 (c) with M29 proved, (b) is (a) with Lemma P118.
- **Scope:** K((s)), Q = s², a field K with 2 ≠ 0 (for the convergence of 𝔐³_ρ[φ_α] and of the row sums). 𝔐³_ρ[φ_α] in the form of Theorem 148.
- **Verdict:** matches.

## v146 Lemma P120

- **Lean:** `MockTheta.Paths.lemmaP120_paths`, `lean/MockTheta/LemmaP120.lean`; status proved. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Definitions:** a path is a list of Booleans (U, D) that stays in [1, k] (`isP`); S(g) with the tail g_{L+1} = U is `sWt true 1 g` (the sum of the positions u in [1, L] with g_u = g_{u+1}); Y_L(r, ρ) is `Ypath`; X_L is `XX`.
- **Statement:** Y_L(r, ρ) = Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ), as printed, written t^{(r−ρ)(r−ρ+1)/2} with Q = t².
- **Scope:** any field, t ≠ 0; 0 ≤ r ≤ k (the text: 1 ≤ r ≤ k; r = 0 gives 0 = 0), 1 ≤ ρ ≤ k, every L (the text: L ≡ r − ρ mod 2; for the other parity both sides are 0). Broader. The forms (F), (B), (B′) are separate lemmas (`tW_rev`, `formB`, `formB'`), untagged and used in Theorem 143 (b).
- **Verdict:** matches.

## v146 Lemma P121

- **Lean:** `MockTheta.Paths.cnt_eq` (the generating function, `Paths.lean`), and now the whole `MockTheta.K3.lemmaP121` (`K3P121.lean`); status proved.
- **Definitions:** a cutting is the list of block lengths (`cnt`, the first block of the letter D); W(h) is `tW` (the sum of the positions of the turning vertices, the vertex 0 judged against a down-step before the word), E(h) is `tE`.
- **Statement:** Σ_r Q^{(t₁+⋯+t_{R−1})/2} = Q^{W(h)/2}·[C + 𝔡; C] with 𝔡 = (R − 1 − E(h))/2, zero for 𝔡 < 0: the display of the lemma.
- **Scope:** any field, Q = t²; every word h including the empty one (the text treats it in a sentence), every R with R − 1 − E(h) even. As in the text.
- **Not formalised:** the bijection r ↦ d and the formula Σ_j t_j = W(h) + 2Σ_v v·d_v as separate statements; the proof is an induction on h.
- **Re-review (23 Dec 2026, `7f36a51`):** the bijection r ↦ d = (m − ε(h))/2 onto the d ∈ ℕ^{C+1} with Σd_v = 𝔡, the relations m_v = ε_v(h) + 2d_v, m_C = 2d_C, Σ_jt_j = W(h) + 2Σ_vv·d_v, the generating function, and the case of the empty word, are now stated.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v146 Lemma P122

- **Lean:** `MockTheta.Paths.contraction` (the summed form, `Paths.lean`), and now the whole `MockTheta.K3.lemmaP122` (`K3P121.lean`); status proved.
- **Statement:** for w ≥ 1, σ ∈ {0, 1}, 1 ≤ a ≤ w (a = w if σ = 1) and R = R′ + 1 factors: Σ_g t^{W(g)} over the paths g in [1, w+1] from a + σ with R factors and C + σ + R′ steps equals t^{R′σ + R′(R′−1)/2}·Σ_h (number of cuttings of h into R blocks, weighted by t^{Σt_j}) over the paths h in [1, w] from a with C steps. This is (ii) and (iii) summed: with R − 1 = R′, (iii) gives W(g) = Σt_j + R′σ + R′(R′ − 1)/2, and the lengths agree with (i), |g| = |h| + σ + R − 1.
- **Scope:** any field, Q = t². The end β′ = E of h may be any 1 ≤ E ≤ w, with β = E or E + 1 by the parity of R (the text: E = 1 for odd R and E = w for even R). Broader.
- **Not formalised:** (i) and the bijection of (ii) as statements of their own.
- **Re-review (23 Dec 2026, `7f36a51`):** (i) ρ₁ ≥ σ and h(g) is a path in [1, w] from a to β′ of length |g| − σ − (R − 1); (ii) g ↦ (h(g), r(g)) is a bijection onto the pairs of the statement; with the canonical form of a path defined and shown unique (`k3_canon`).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v146 Theorem 143

- **Lean:** `MockTheta.V152.theorem143` (whole, `lean/MockTheta/Corollary23.lean`), with `theorem143_a` ((a), `M29.lean`) and `observationM29` ((b)); status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `0ca863a`.)
- **Definitions:** Φ_{k−1} is `PhiR`, defined by the recursion (R) of §3 from Φ₀ = δ; that the tuple sums of the rule (the Φ of §0) satisfy (R) is proved separately (`LamT_eq`). W(g) is `tW false 0 g`, n(g) is `nU false g` (the number of runs of U), the path sum is `pS`.
- **Statement:** (a) Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2} over the paths of N steps in [1, k] from ℓ to 1 with n(g) = m, and Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2} over those from ℓ to k, with Q^{x/4} written t^{x/2} (integer division of the exponent; exact wherever the path sum is not 0, as the docstring says); (b) Observation M29 (a), (b) as printed (entry v143 Observation M29).
- **Scope:** any field (K((s)) for (b)), Q = t², t ≠ 0; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, all m, N. As in the text.
- **Verdict:** matches.

## v146 Corollary 23

- **Lean:** `MockTheta.V152.corollary23_a_whole` ("a", with `corollary23_a` and `corollary23_a_rows`), and now `MockTheta.K2C23.corollary23_b` ("b"), `corollary23_c` ("c") and the whole `corollary23` (`K2C23.lean`); status proved.
- **Statement:** all of (a): R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ, R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ, rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r], rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α], rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}; exponents and signs as printed. R^{(3)}_{k,ℓ} is `R3`, the rule of A₁ = F₃ (weight φ₁ = x), with the expansion `R3_hasSum`.
- **Scope:** K((s)), Q = s², a field with 2 ≠ 0; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k.
- **Not formalised:** (b) (det C and the ranks) and (c).
- **Re-review (23 Dec 2026, `7f36a51`):** (b) det C = Q^{k(k−1)/4} ≠ 0 (exactly, stronger than the addendum's Q^{k(k−1)/4}(1 + O(Q^{1/2}))), and the spans of the coefficient sequences have dimension ⌈k/2⌉ and ⌊k/2⌋ for each parity, for R and for R^{(3)} (with the parity of κ + k); (c) M15 for B_α, A_α is the identity of the collapsed sums with the right side, for F₁, A₃, F₃ the rows r = 1, k, k + 1 of M30 (a), and M11 for F₁ (resp. F₃) is equivalent to 𝔐_ρ = −Σ_ℓ(C⁻¹)_{ρ,ℓ}𝒩⁻_{(2k+1,2k+1−2ℓ)} (resp. the same for 𝔐³ with any right side T_ℓ).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((a) whole)").

## v105 Observation M15

- **Lean:** `MockTheta.V152.observationM15`, `lean/MockTheta/Corollary28.lean`; status proved. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ: rule(B_α) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)} for α = 2k + 3 − 2r, 1 ≤ r ≤ k + 1, e = r − ℓ − 1 (`γ (r − ℓ)` = Σ_{j<r−ℓ} Q^{j(r−ℓ−1−j)}, empty for r ≤ ℓ); rule(A_α) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} for α = 2n + 1, 0 ≤ n ≤ k, d = ℓ + n − k (as a natural number; for d ≤ 1 the sum is empty, as in the text). With v105's d = (α − β)/2 = n − k + ℓ and e = (β − α)/2 = r − ℓ − 1 these are the two displays of M15 for every odd 1 ≤ α ≤ 2k + 1.
- **Definitions:** the rule is that of v101 as formalised in `Rule.lean` (reviewed under Theorem 141), the weights ψ_r, φ_α of Lemma P104 at q = 1/Q, 𝒩⁻ is `NminusG` of v151.
- **Scope:** K((s)), Q = s², K a field with 2 ≠ 0; k ≥ 2 (the text says "every k", proved there for k ≥ 2; k = 1 is Theorem 145 of v150 and the earlier addenda).
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v144 Observation M30

- **Lean:** `MockTheta.V152.corollary28` ("a, b", `Corollary28.lean`), `MockTheta.N3.n3_m30c_bounds` ("c, the bounds", `N3M30c.lean`), and now `MockTheta.N5.n5_m30c_first` ("c, the first differences"), `n5_m30c` ("c") and the whole `n5_m30` (`N5M30cRes.lean`); status proved. (First reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** (a) Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r,β)} for 1 ≤ r ≤ k + 1 (written −𝓛(X^{r−1}·𝒩⁻) with X = s); (b) Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)} and −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = 𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)}. These are (a) and (b) as printed, with d, e as in the entry for M15; they are Theorems 146, 147, 148 (reviewed earlier) put together.
- **Scope:** K((s)), 2 ≠ 0, k ≥ 2 (v144: 2 ≤ k ≤ 8 verified, every k proved given Theorems 146 to 148). 𝔐³_ρ[φ_α] in the form of Theorem 148.
- **Not formalised at the first review:** (c), a numerical statement for k = 5 (now formalised, below).
- **Re-review (23 Dec 2026, `87dbba5`):** (c) for k = 5, every ℓ, β = 11 − 2ℓ, in K((s)), Q = s²: the rule summed with the cut s ≤ 26, κ ≤ 30 equals −𝒩⁻_{(11,β)} + O(Q⁷⁶) (F₁) and, with 1 ≤ κ ≤ 30, +𝒩⁻_{(1,β)} + O(Q⁵⁶) (F₃); plus the smaller cut s ≤ 18, κ ≤ 16 (below Q²⁷, Q¹⁶). That is all of (c) as printed in v144 §0, so "c, the bounds" could be tagged "c"; the status stays partial only if (a), (b) for every k beyond `corollary28` are counted, which the tag "a, b" does not claim.
- **Re-review (23 Dec 2026, `ed26a5e`):** the last sentence of (c) ("with the cut s ≤ 18, κ ≤ 16 the agreement ends at Q²⁷ and Q¹⁶, so the first differences come from the cut") is now stated as: the difference vanishes below s^{N₁(ℓ)} with N₁ = 54, 54, 56, 56, 58 and has the coefficient −c₁(ℓ)/2 ≠ 0 there (c₁ = 33, −33, 66, −33, 33), and for F₃ below s³² with −c₃(ℓ)/2 ≠ 0. **So for the smaller cut the agreement ends at Q²⁷ only for ℓ = 1, 2, at Q²⁸ for ℓ = 3, 4 and at Q²⁹ for ℓ = 5**; the text of v144 gave Q²⁷ for all ℓ. I corrected the sentence in v144 (23 Dec). The F₃ value Q¹⁶ is right for all ℓ. "So the first differences come from the cut" is the reading, not stated; the formal statement gives the exact first differences, which is what that reading rests on.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part"); the Lean statement corrected one number of the text.

## v153 Corollary 28

- **Lean:** `MockTheta.V152.corollary28`, `lean/MockTheta/Corollary28.lean`; status proved. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** for every k ≥ 2 and 1 ≤ ℓ ≤ k, Observation M15 for all the series A_α(k, ℓ), B_α(k, ℓ) (the statement of `observationM15`), and Observation M30 (a), (b) of v144 for every component: the corollary as printed.
- **Scope:** as for Observation M15. The sentence after the corollary ("what the whole chain is") and the pairs (series, rule) with Theorem 113 and Corollary 9 of v105 are commentary, not part of the statement.
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v144 Lemma P118

- **Lean:** `MockTheta.V152.lemmaP118` (whole, `lean/MockTheta/Corollary23.lean`), with `MockTheta.Paths.lemmaP118_X` (the identity for X_L, any field), `frakN_top` (the row k + 1), `frakN_k` (the row k); status proved. (Reviewed 9 Dec 2026, commits `d5d7f9f`, `013b071`.)
- **Statement:** for 1 ≤ s ≤ k and L ≥ 1, X_L(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s), and X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}; for 1 ≤ ρ ≤ k, 𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ and 𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1]; for k = 1, X^{(1)}_L(1, 1) = δ_{L,0}, 𝔑_{1,1} = u₀, 𝔑_{2,1} = Q^{−1/2}u₋₁. As printed.
- **Scope:** K((s)), Q = s², 2 ≠ 0 (convergence of the row sums); every k; no parity condition on L (the text: L ≡ k + 1 − s mod 2; for the other parity both sides are 0). The closing remark of the lemma (M30 (a) at k = 1) is Theorem 146 at k = 1 and is not restated.
- **Verdict:** matches.

## v96 Theorem 103

- **Lean:** `MockTheta.ZS.theorem103_v96`, `MockTheta.ZS.theorem103`, `lean/MockTheta/LemmaP80.lean`, `lean/MockTheta/Theorem103.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** P₁ = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} and P₃ = −Q⁻¹Ĝ(−1/Q) with P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} the cone sums of (5, 3) (`Nminus`, weight ½ on the edge as in the text); in `theorem103` the second as 2P₃ = −A′₋₁, in `theorem103_v96` in v96's own form with the double sums of Theorem 94 (b) of v92 (`G0`, `G1`, `G2`), joined by `lemmaP80`.
- **Scope:** K[[s]], Q = s², 2 ≠ 0, both identities times 2. The proof formalised is v201's (Theorem 213), not v96's analytic one; the statement is the same.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_theorem103_an` adds the statement as an identity of analytic functions on 0 < |Q| < 1 (u₀ = −P₁, u₋₁ = −QP₃), used by Theorems 105, 107 and Observation M3, which are now unconditional. Status proved; matches.

## v102 Lemma P80

- **Lean:** `MockTheta.ZS.lemmaP80` (part "k = 0, −1", `LemmaP80.lean`), and now the whole `MockTheta.V92.lemmaP80_all` (`V102P80.lean`); status proved.
- **Statement:** u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1} at k = 0 and k = −1 only, with u_k the double sums of Theorem 94 (b) of v92, times 2.
- **Scope:** K[[s]], any field. That these double sums are Ĝ(−Q^k) defined through the rule of v85 is Theorem 94 (b) of v92 (analytic) and is not formalised; the lemma as printed is stated for the double sums, so nothing is assumed.
- **Re-review (23 Dec 2026, `7f36a51`):** `lemmaP80_all` states the lemma for every k ∈ ℤ: u_k = ½Q^{−k}(Q)∞[Σ_{a,B≥1}s_k(a, B) − Σ_{a,B≤0}s_k(a, B)], both sums convergent, the second with only terms with 1 + k ≤ a + B ≤ 0 (empty for k ≥ 0, finite for k < 0). The u_k are the lattice values (Theorem 94 (b) of v92 is now formalised for all k too).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v195 Corollary 56

- **Lean:** `MockTheta.ZS.corollary56`, `lean/MockTheta/Corollary64.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1 with G = Gm 0, H = Gm 1, 𝔭 = Σ_κ Q^κp_κ (`frakp`, `pS`).
- **Scope:** K[[s]], any field. The second sentence of the corollary (given Theorem 103: H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭) is Corollary 64 of v201 (`corollary64`, reviewed below), one line away with `theorem103`; it is not under this tag.
- **Verdict:** matches.

## v195 Lemma P207

- **Lean:** `MockTheta.ZS.lemmaP207_iii` ("iii", `LemmaP207iii.lean`), `lemmaP207_ii` ("ii, j ≤ −1", `Theorem213.lean`), and now the whole `MockTheta.ZS.lemmaP207` (`BlrP207.lean`); status proved.
- **Statement:** (ii) A′_{−κ−2} = A′_{−κ−1} + Q^κA′_{−κ} − 2 for κ ≥ 0, which is A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2) for j ≤ −1 multiplied by Q^{−j−1}; (iii) A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1}), the error an explicit multiple.
- **Scope:** K[[s]], any field. At the first review (ii) for j ≥ 0 and (iv) except k = 0, −1 were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** all four parts: (i) the recurrence of Ω′, (ii) A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2) for every integer j, (iii), (iv) Ĝ(−Q^k) = ½Q^{−k}A′_k for every k and A′₀ = 𝔐.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v196 Corollary 57

- **Lean:** `MockTheta.ZS.corollary57_a` ("a", `Corollary57.lean`), and now the whole `MockTheta.ZS.corollary57` (`Z2V196.lean`); status proved.
- **Statement:** (a): 𝒜₀ = −σ*(Q²), 𝒜₋₁ = −σ(−Q), and the closed forms of 𝒜_{−2κ}, 𝒜_{−2κ−1} for κ ≥ 1 with the sums over i shifted to start at 0 (checked: Π_κ/Π_i = (−Q^{2i}; Q²)_{κ−i}, resp. (−Q^{2i+1}; Q²)_{κ−i}, as in the proof).
- **Scope:** K[[s]], Q = s², any field; σ*, σ as their q-series (`sigmaStar`, `sigmaQ`). (b), (c) were not formalised at the first review; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (b) Ramanujan's identity Σ_n[(−Q)∞ − 1/(Q; Q²)_{n+1}] = (−Q)∞(−½ + 𝔇(Q²)) + ½σ(Q), with the sum of tails; (c) given Theorem 103 of v96, P₁ = −½Σ_nQ^{n+1}(Q)_nΣ_k[n; k], the given as in the addendum.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v196 Lemma P208

- **Lean:** `MockTheta.ZS.lemmaP208_i` ("i"), `lemmaP208_ii2` ("ii, d_k power series", `Corollary57.lean`), and now `MockTheta.Z4.lemmaP208_ii` ("ii") and the whole `MockTheta.Z4.lemmaP208` (`Z4P208.lean`); status proved.
- **Statement:** (i) Σ_{N>k} Q^{(k+1)N}(Q^{N+1})∞ = Q^{k(k+1)}Σ_{n≥k} Q^{n+1}(Q)_n[n; k]; (ii) the exchanged double sum in base p = Q² for any sequence d_k = c_{k+1}p^{k(k+1)} of power series.
- **Scope:** K[[s]], any field; both sides as one `HasSum` value. (ii) is stated for the d_k that are power series, which covers the uses in v196 (Theorem 206 (a), (c)) but not a c_m with c_m·p^{mN} a Laurent series for small N.
- **Re-review (23 Dec 2026, `7f36a51`):** (ii) for c_m ∈ K((s)) with the orders of c_mQ^{mN}, m ≤ N, tending to infinity uniformly in m, which is the addendum's hypothesis without the restriction to power series.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches (i); (ii) for power series").

## v196 Lemma P209

- **Lean:** `MockTheta.ZS.lemmaP209_i` ("i, j ≤ −2"), `lemmaP209_iii` ("iii", `LatticeA.lean`), and now the whole `MockTheta.ZS.lemmaP209` (`Z2V196.lean`); status proved.
- **Statement:** (i) for j ≤ −2: 𝒜_{−κ−2} = (1 + Q^κ)𝒜_{−κ} − 2; (iii) −𝒜_{−κ} = κ − 2𝔇(Q²) + O(Q^{κ−1}) for every κ ≥ 1, which at κ = 2κ′ + 1 is the text's 𝒜_{−2κ′−1} = −2κ′ − 1 + 2𝔇(Q²) + O(Q^{2κ′}).
- **Scope:** K[[s]], any field; the even κ in (iii) are an extension. (i) for j ≥ −1 (negative powers of Q) and (ii) not stated.
- **Re-review (23 Dec 2026, `7f36a51`):** (i) for every integer j, (ii) 𝒜_{2i}(Q) = A_i(Q²), (iii) as in the addendum.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v196 Observation M78

- **Lean:** `MockTheta.V152.corollary63` (part "k ≥ 2"), `MockTheta.V152.corollary63_one` (part "k = 1"), `MockTheta.V152.corollary63_whole`, `lean/MockTheta/Corollary63.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** rule(F₂(k, ℓ)) = −½𝒩⁻_{(2k,β)} and rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)} for every k ≥ 1 (the observation is for k ≤ 4); k = 1 as V₀ and −2Q⁻¹V₋₁ (no tuples).
- **Scope:** K((s)), 2 ≠ 0. The rules are the tuple sums of `Rule.lean` (reviewed under Theorem 141) with the lattice values V_j = ½Q^{−j}𝒜_j; the identification of rule(F₂), rule(F₄) with these tuple sums is the one of v196 §4, as for v105.
- **Verdict:** matches (for every k, so broader than the observation).

## v196 Theorem 206

- **Lean:** `MockTheta.ZS.theorem206_a` ("a, x = 1"), `Acal_neg_one` ("c, second form", `Corollary57.lean`), and now the whole `MockTheta.ZS.theorem206` (`Z2V196.lean`); status proved.
- **Statement:** (a) at x = 1 in the variable p = Q²: Σ_N (p^{N+1}; p)∞Σ_{m=1}^{N} p^{m(2N+1−m)/2} = Σ_n p^{n+1}(p²; p²)_n; (c) second form: 𝒜₋₁ = −σ(−Q).
- **Scope:** K[[s]], any field. At the first review (a) for general x, (b) and the first form of (c) were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) for general x, (b) with h_n(x), and both forms of (c), σ(Q) = Σ_N(Q^{2N+2}; Q²)∞w_N and 𝒜₋₁ = −σ(−Q), as in §0 of v196.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v197 Corollary 58

- **Lean:** `MockTheta.BlrRadial.corollary58` ("a", "b", `BlrCor58.lean`), `corollary58_c` ("c") and the whole `corollary58_whole` (`K197C58.lean`); status proved.
- **Statement:** (a) A′₀ = 𝔖₀, A′₋₁ = 𝔖₁ − 1, A′_j = a_j𝔖₀ + b_j𝔖₁ + c_j with explicit Laurent polynomials from the three-term relation, and the lattice values with the factor Q^{j+c_j} cleared (reviewed 21 Dec). (b) 2P₁ = −𝔖₀, 2P₃ = 1 − 𝔖₁. (c) every negative cone sum 𝒩⁻_{(2k+1,β)}, 𝒩⁻_{(3,β)}, 𝒩⁻_{(1,β)} of the first family is 𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠, where 𝔞, 𝔟, 𝔠 are the rules of F₁, A₃, F₃ taken with the sequences u^a, u^b, u^c in place of the lattice values (so multiple sums of Gaussian binomials), through Corollary 27 of v151 (−rule(F₁), rule(A₃), rule(F₃)), as in the addendum's proof.
- **Scope:** K((s)) / K[[s]], Q = s², 2 ≠ 0.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches (parts (a) and (b))").

## v198 Lemma P211

- **Lean:** `MockTheta.ZS.lemmaP211_P3` (part "P = 3"), `MockTheta.RS.lemmaP211`, `lean/MockTheta/LemmaP211.lean`, `lean/MockTheta/LemmaP211g.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Q^{j/2}𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}(b_β(n + j) − b_β(n − j − 2)), n = a + b + 1, α = P − 1 − 2j, for P = 2k + 1 ≥ 3, 0 ≤ j ≤ k, 1 ≤ ℓ ≤ k; the exponent ab + b(b+1)/2 + n/2 appears as s^{2ab + b(b+1) + n}, j/2 as s^j. `lemmaP211_P3` is the case P = 3 with its own cone sum `Nminus2`.
- **Scope:** K[[s]], any field (no point on the edge of the cone, so the weight ½ is never used). `NminusS`, `bβ` as reviewed under v151.
- **Verdict:** matches.

## v198 Theorem 208

- **Lean:** `MockTheta.V152.corollary63_whole`, `MockTheta.RS.theorem208_rows` (part "the row sums"), `lean/MockTheta/Corollary63.lean`, `lean/MockTheta/Theorem208.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[V] = −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)} for 1 ≤ r ≤ k + 1 (`theorem208_rows`), and with `corollary63_whole` the rules of F₂, F₄ (r = 1, r = k + 1).
- **Scope:** K((s)), 2 ≠ 0. The hypothesis of the theorem in v198 (Observation M79) is Theorem 211 of v200, proved, so the Lean statement has none: broader than the text.
- **Verdict:** matches.

## v199 Lemma P212

- **Lean:** `MockTheta.ZS.lemmaP212`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** x̃_{m+2} = Q^{m+2}x̃_m − Q·x̃_{m+1} + 2Q^{m+2}(Q)_mφ_m(1) for every m ≥ 0, x̃_m = s^m·CT[Θ·H_m·L̃(sz)].
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v199 Lemma P213

- **Lean:** `MockTheta.ZS.lemmaP213`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** G̃_{i+2} + (Q + Q^{i+2})G̃_{i+1} − Q^{i+2}G̃_i = 2Q^{i+2}(Q)_i, G̃_i = Σ_l x̃_{i+l}/(Q)_l.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v199 Theorem 209

- **Lean:** `MockTheta.ZS.theorem209`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** ỹ_{κ+2} = (Q² + Q^{κ+2})ỹ_κ + 2Q^{κ+2}, ỹ_κ = s^κ·CT[Θ·E·H_κ·L̃(sz)].
- **Scope:** K[[s]], any field; constant terms in K[z, z⁻¹][[s]].
- **Verdict:** matches.

## v200 Corollary 62

- **Lean:** `MockTheta.ZS.corollary62`, `lean/MockTheta/Corollary57.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** 𝒩⁻_{(2,1)} = σ*(Q²) and 𝒩⁻_{(0,1)} = σ(−Q) for (p, P) = (4, 3).
- **Scope:** K[[s]], 2 ≠ 0; σ*, σ their q-series. The explicit cone sums of the text are the definition of `Nminus2` (reviewed under Lemma P211).
- **Verdict:** matches.

## v200 Corollary 63

- **Lean:** `MockTheta.V152.corollary63` (part "k ≥ 2"), `MockTheta.V152.corollary63_one` (part "k = 1"), `MockTheta.V152.corollary63_whole`, `MockTheta.RS.theorem208_rows` (part "the row sums"), `lean/MockTheta/Corollary63.lean`, `lean/MockTheta/Theorem208.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** for every k ≥ 1, 1 ≤ ℓ ≤ k: rule(F₂) = −½𝒩⁻_{(2k,β)}, rule(F₄) = 𝒩⁻_{(0,β)}, and the row sums of Theorem 208.
- **Scope:** K((s)), 2 ≠ 0; the rules as for Observation M78 above.
- **Verdict:** matches.

## v200 Lemma P214

- **Lean:** `MockTheta.ZS.lemmaP214_ii_iii` (part "ii, iii"), `MockTheta.ZS.lemmaP214_iv` (part "iv"), `MockTheta.ZS.lemmaP214`, `MockTheta.ZS.lemmaP214_i` (part "i"), `lean/MockTheta/LemmaP214.lean`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) E_i = E_{−i} = s^{|i|}S(|i|)/(Q)∞²; (ii) φ(N) = N + R + O(Q^N), N ≥ 1; (iii) ψ(N) = R + O(Q^{N+2}), N ≥ 0; (iv) R = 𝔇(Q) − 𝔇(Q²) = Σ Qⁿ/(1 − Q^{2n}).
- **Scope:** K[z, z⁻¹][[s]], any field; errors as explicit multiples, R as a double sum (`Rv`).
- **Verdict:** matches.

## v200 Lemma P215

- **Lean:** `MockTheta.ZS.lemmaP215` (whole, `lean/MockTheta/Theorem209.lean`, added in `8f116c0`), with `MockTheta.ZS.lemmaP215_b` (part "b"), `MockTheta.ZS.lemmaP215_a` (part "a, with L"), `MockTheta.ZS.lemmaP215_aG` (part "a"), `lean/MockTheta/EulerDeriv.lean`, `lean/MockTheta/LemmaP215a.lean`, `lean/MockTheta/Theorem210.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a) for κ ≥ 1, (Q)∞²η_κ = Σ_j (−1)ʲQ^{j(j+1)/2}e_{κ,j}(φ(κ + 2j) + ψ(κ + 2j)), for any coefficient sequence in place of γ̃ (`lemmaP215_aG`), and the variant with L (`lemmaP215_a`); (b) the two sums with Euler's product and its derivative at x = 1.
- **Scope:** K[[s]], any field; (a) divided by (Q)∞² and multiplied by Q^κ.
- **Verdict:** matches. (Partial until the whole tag of `8f116c0`.)

## v200 Theorem 210

- **Lean:** `MockTheta.ZS.theorem210`, `lean/MockTheta/Theorem210.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** η_κ = Q^{−κ}ỹ_κ = κ − 2𝔇(Q²) + O(Q^κ) for κ ≥ 1, multiplied by Q^κ, the error an explicit multiple.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v200 Theorem 211

- **Lean:** `MockTheta.ZS.theorem211`, `lean/MockTheta/LatticeA.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** ỹ_κ = −Q^κ𝒜_{−κ} = −2V_{−κ} for every κ ≥ 0.
- **Scope:** K[[s]], 2 ≠ 0 (the factor 1 + Q⁰ at κ = 0).
- **Verdict:** matches.

## v201 Corollary 64

- **Lean:** `MockTheta.ZS.corollary64`, `lean/MockTheta/Corollary64.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭, times 2, with P₁, P₃ the cone sums.
- **Scope:** K[[s]], 2 ≠ 0.
- **Verdict:** matches.

## v201 Lemma P216

- **Lean:** `MockTheta.ZS.lemmaP216`, `lean/MockTheta/Kronecker.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Θ(z)E(z)² = (z⁻¹ − z)(L(sz) − L(s/z))/(s(Q)∞), multiplied by s(Q)∞.
- **Scope:** K[z, z⁻¹][[s]], 2 ≠ 0; formal proof (my check of 15 Dec read the same argument, note 5 of v201).
- **Verdict:** matches.

## v201 Lemma P217

- **Lean:** `MockTheta.ZS.lemmaP217` (whole, `lean/MockTheta/Theorem103.lean`, added in `8f116c0`), with `MockTheta.ZS.lemmaP217_a` (part "a"), `MockTheta.ZS.lemmaP217_b` (part "b"), `lean/MockTheta/Kronecker.lean`, `lean/MockTheta/LemmaP217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a) Σ_κ y_κ/(Q)_κ = 0; (b) Σ_κ Q^κA′_{−κ}/(Q)_κ = 0.
- **Scope:** K[[s]]; (a) with 2 ≠ 0, (b) any field.
- **Verdict:** matches. (Partial until the whole tag of `8f116c0`.)

## v201 Lemma P218

- **Lean:** `MockTheta.ZS.lemmaP218`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** φ_L(N) = 2N − 1 + 𝔇 + O(Q^{N−1}) for N ≥ 1, ψ_L(N) = 𝔇 + O(Q^{N+2}) for N ≥ 0.
- **Scope:** K[[s]], any field; errors as explicit multiples.
- **Verdict:** matches.

## v201 Theorem 212

- **Lean:** `MockTheta.ZS.theorem212`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Q^{−κ}y_κ = 2κ − 1 − 2𝔇 + O(Q^{κ−1}) for κ ≥ 1, multiplied by Q^κ.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v201 Theorem 213

- **Lean:** `MockTheta.ZS.theorem213`, `lean/MockTheta/Kronecker.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** y_κ = −Q^κA′_{−κ} for every κ ≥ 0, y_κ = Q^{κ/2}CT[Θ·E·H_κ·L(sz)].
- **Scope:** K[[s]], 2 ≠ 0.
- **Verdict:** matches.

## v202 Lemma P220

- **Lean:** `MockTheta.V152.lemmaP220`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Λ_v[m·𝐙F] = Λ_v[(𝒵̃m)·F] − s·m(1)·F(Q) for every solution v of (R₂) and Laurent polynomials m, F.
- **Scope:** any field with s a unit.
- **Verdict:** matches.

## v202 Lemma P221

- **Lean:** `MockTheta.V152.lemmaP221`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) ψ̃_r has only the powers x^{−i}, 0 ≤ i ≤ r − 1, i ≡ r − 1 (2); (ii) ψ̃_r(1) = γ̃_r.
- **Scope:** any field with s a unit; coefficients in R (the text: ℤ[Q, Q⁻¹]).
- **Verdict:** matches.

## v202 Lemma P222

- **Lean:** `MockTheta.V152.lemmaP222`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P̃_r·f))(x = Q) for every solution v of (R₂), r ≥ 0, f ∈ Sym.
- **Scope:** any field with s a unit; Sym in the basis H_κ as in `LemmaP139.lean` (reviewed under v152).
- **Verdict:** matches.

## v202 Theorem 214

- **Lean:** `MockTheta.V152.theorem214` (part "k ≥ 2"), `MockTheta.V152.theorem214_one` (part "k = 1"), `MockTheta.V152.theorem214_whole`, `lean/MockTheta/Theorem214.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** rule(B²_r(k, ℓ)) = −½𝒩⁻_{(2k+2−2r,β)} + γ̃_{r−ℓ} for k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1.
- **Scope:** K((s)), 2 ≠ 0. rule(B²_r) is the tuple sum with the weight ψ̃_r and the lattice values V_j extended to j > 0 by (R₂); that this is the rule of the series B²_r is the identification of v202 §0, not derived from the series (as the docstring says).
- **Verdict:** matches.

## v203 Corollary 65

- **Lean:** `MockTheta.V152.corollary65`, `lean/MockTheta/LemmaP224.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** 𝒯ψ_r = D_r = x^{1−r}Σ_{t<r}(qx²)ᵗ for every r.
- **Scope:** a field with q ≠ 0 and 1 + q^{n+1} ≠ 0; ψ_r by the recurrence of v203 in y = 1/x.
- **Verdict:** matches.

## v203 Corollary 66

- **Lean:** `MockTheta.V152.corollary66`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_t (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²} = γ̃_r = Σ_{b<r} Q^{b(2r−1−b)/2}.
- **Scope:** any field, Q = s² for any s.
- **Verdict:** matches.

## v203 Lemma P223

- **Lean:** `MockTheta.V152.lemmaP223`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** the closed form of ψ̃_r satisfies ψ̃₀ = 0, ψ̃₁ = 1 and the recurrence of v202.
- **Scope:** any field with s a unit, in R[x, x⁻¹].
- **Verdict:** matches.

## v203 Lemma P224

- **Lean:** `MockTheta.V152.lemmaP224`, `lean/MockTheta/LemmaP224.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) 𝒯W_{j,j′} = I_{j,j′} for all j, j′, and every linear map with this property is 𝒯; (ii) 𝒯(𝒵_qψ) = (1/x + qx)·𝒯ψ.
- **Scope:** a field with q ≠ 0 and 1 + q^{n+1} ≠ 0 (so that c_J is defined); Laurent polynomials in 1/x as polynomials in y = 1/x. (i) is the text's "exactly one linear map".
- **Verdict:** matches.

## v203 Observation M81

- **Lean:** `MockTheta.ZS.observationM81`, `lean/MockTheta/Theorem215.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** h_{κ+2} = (Q² + Q^{κ+2})h_κ.
- **Scope:** as Theorem 215 of v205.
- **Verdict:** matches.

## v205 Corollary 68

- **Lean:** `MockTheta.RS.corollary68` (part "first form"), `MockTheta.RS.corollary68_ii` (part "second form"), `MockTheta.RS.corollary68_whole`, `lean/MockTheta/Corollary68.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[h] = Σ_n Q^{n²/2}(b_β(n + r − 1) − b_β(n − r − 1)) = Σ_t Σ_{ε=±1} ε(−1)ᵗQ^{((Pt+εℓ)²−ℓ²)/(2P)+(ℓ−1)/2}(Q^{(Pt+εℓ−r)²/2} − Q^{(Pt+εℓ+r)²/2}) for k ≥ 1, 1 ≤ ℓ ≤ k, every integer r. 𝔑_{r,ρ}[h] (`frakNh`) has the terms s^{(κ²−2κ−(ρ−r)²)/2}X̃_κ(r, ρ)h_κ/(Q)_κ, the v144 form of Q^{−κ/2}Y_κh_κ/(Q)_κ. In the second form I checked the sign: for ε = −1, ⌊(Pt − ℓ − 1)/P⌋ = t − 1, so (−1)^{⌊m/P⌋} = ε(−1)ᵗ; and the exponent of s, ((Pt+εℓ)² − ℓ²)/P + ℓ − 1, is a nonnegative integer (|2ℓ| < P), so the truncation `toNat` does nothing.
- **Scope:** K((s)), Q = s², 2 ≠ 0.
- **Verdict:** matches.

## v205 Lemma P226

- **Lean:** `MockTheta.ZS.lemmaP226` ("β = −Q^j, t = s", `Theorem215.lean`), and now `MockTheta.ZS.lemmaP226_formal` ("left side as its two q-binomial series", `Z2V205.lean`) and the whole `MockTheta.Z4.lemmaP226` (`Z4P226.lean`); status proved.
- **Statement:** at t = s and β = −Q^j (j ≥ 0): (−Q^jsz)∞(−Q^js/z)∞E(z) = Σ_κ c_{j,κ}s^κH_κ/(Q)_κ with c_{j,κ} = Σ_k Q^{jk+k(k−1)/2+k}(−Q^j)_{κ+k}/(Q)_k; this is the lemma's c_κ(β) at these values ((−β)ᵏ = Q^{jk}, t^{2k} = Qᵏ).
- **Scope:** K[z, z⁻¹][[s]], any field. Formal β and t were not formalised at the first review; they are now (below). The case used by Theorem 215 is j = 0.
- **Re-review (23 Dec 2026, `7f36a51`):** for formal β and t (power series in t over K[z, z⁻¹][[s]][β]), with the left side as the product of its two q-binomial series; and in a complete ring for a unit z, any β, and Q, tz, t/z topologically nilpotent, with the left side as the quotient of infinite products. Both are the lemma as printed.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v205 Theorem 215

- **Lean:** `MockTheta.ZS.theorem215` (part "closed form"), `MockTheta.ZS.theorem215_special` (part "special forms"), `MockTheta.ZS.theorem215_whole`, `lean/MockTheta/Theorem215.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** h_κ = 2(Q²; Q²)∞Q^κ(−1; Q)_κ(−Q^{κ+1}; Q²)∞ for κ ≥ 0, with h_κ = s^κCT[Θ·E·H_κ·ϑ] (`hh`); the recurrence and the special forms h₀ = 2(−Q; −Q)∞, h_{2m} = 4Q^{2m}(−Q²; Q²)_{m−1}(−Q; −Q)∞ (m ≥ 1), h_{2m+1} = 4Q^{2m+1}(−Q; Q²)_m(Q⁴; Q⁴)∞.
- **Scope:** K[[s]], Q = s², any field (no 2 ≠ 0, unlike Lemma P135 (ii)).
- **Verdict:** matches.

## v206 Corollary 69

- **Lean:** `MockTheta.V206.corollary69`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** A₀ = −2W₂(Q), B₀ = 2L(Q), B₁ = −2W₂ − 2L, A₁ = Q(2 + 2W₂ + 4L), with A_j = Σ_N w_NΩ(N + j), B_j = Σ_N τ_NΩ(N + j) as in the notation of v206.
- **Scope:** K[[Q]], any field; W₂ and L as their q-series (`W2`, `Lq`, as in the notation). The reading rule(W₁) = ½A₀ = −W₂, rule(LL) = −½B₀ = −L is the definition of the rule (v206 §3) applied to these values; S_N is defined by S₀ = 0, S_{N+1} = Q^{N+1}(S_N + 1) (Lemma P202 of v195) in place of the closed form, and Ω(M) for M < 0 by the orientation Ω(M + 1) = Q^{M+1}(Ω(M) + 2) (I checked Ω(−1) = −2, Ω(−2) = −2 − 2Q against the recursion of `Ωneg`).
- **Verdict:** matches.

## v206 Lemma P227

- **Lean:** `MockTheta.V206.lemmaP227`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (1 + Q^l)T_l = T_{l−1} − Q^l(Q)_{l−1} for l ≥ 1, and T₀ = −σ*(Q)/2 (as σ* = −2T₀).
- **Scope:** K[[Q]], any field.
- **Verdict:** matches.

## v206 Lemma P228

- **Lean:** `MockTheta.V206.lemmaP228`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (1 − a)R(a) = R(aQ²) − aQ/(1 − aQ) for every a in K[[Q]].
- **Scope:** K[[Q]], any field; a formal a is not formalised (the text states the lemma without saying which; the proof of Theorem 216 uses it coefficientwise in a, which `theorem216` replaces by a uniqueness argument).
- **Verdict:** matches.

## v206 Lemma P229

- **Lean:** `MockTheta.V206.lemmaP229`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** W₂(Q) = −2R(−1).
- **Scope:** K[[Q]], any field.
- **Verdict:** matches.

## v206 Lemma P230

- **Lean:** `MockTheta.V206.lemmaP230`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** for every integer j: (I) B_j + B_{j+1} = A_j; (II) A_{j+1} = Q^{j+1}(2 + B_j − B_{j+1}), multiplied by Q^{max(0,−j−1)}.
- **Scope:** K[[Q]], any field; Ω oriented for M < 0 as above.
- **Verdict:** matches.

## v206 Theorem 216

- **Lean:** `MockTheta.V206.theorem216` ("Φ(a) = R(a), for every a"), `theorem216_tails`, `theorem216_two_tails` (`Theorem216.lean`), and now the whole `MockTheta.V206.theorem216_whole` (`Z2V206.lean`); status proved.
- **Statement:** Φ(a) = R(a) and R(a) = Σ_l Φ_la^l for every a in K[[Q]]; the sum-of-tails form for every a with 1 − a a unit; the two sums of tails of §0 item 5.
- **Scope:** K[[Q]]; the second sum of tails needs 2 ≠ 0. The identity for a formal a was not formalised at the first review; it is now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** Φ(a) = R(a) = ΣΦ_laˡ for every a ∈ K[[Q]] and for a formal a; the sum-of-tails form whenever (a; Q²)∞ is invertible and for a formal a; and the two sums of tails.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v207 Corollary 70

- **Lean:** `MockTheta.V207.corollary70_plus` (part "M₃ = ½𝒩⁺, given (2.16)"), `MockTheta.V207.corollary70_term` (part "M₃ at q = 1/Q, term by term"), `MockTheta.V207.corollary70`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** given Lovejoy's (2.16) as a hypothesis (`h216`, the sum over 1 ≤ n, −n < j ≤ n): Σ_{ℤ²} 2w(n, j)(−1)^{n+j+1}q^{3n²−j²} = 4M₃ with 2w = 2, 1, 0 for |j| < |n|, |j| = |n| ≠ 0, otherwise; and the summand of M₃ at q = 1/Q is the summand of −N₃(Q), in any field with qQ = 1, with Theorem 217 for −N₃ = −½𝒩⁻.
- **Scope:** K[[q]], any field; (2.16) is literature in the addendum too ("proved, given …"). The second statement is the termwise reading, which is all the corollary claims.
- **Verdict:** matches.

## v207 Lemma P231

- **Lean:** `MockTheta.V207.lemmaP231_A` (part "A"), `MockTheta.V207.lemmaP231_B` (part "B"), `MockTheta.V207.lemmaP231_C` (part "C"), `MockTheta.V207.lemmaP231_D` (part "D"), `MockTheta.V207.lemmaP231`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (A)–(D) for U_n, W_n of the notation (U with the summation index shifted by one, which I checked against the definition); in (D) the negative exponents absorbed: U_{2n} = −2Σ_{j<n} x^{3n²−2n−j²−j}, U_{2n+1} = x^{3n²+n} + 2Σ_{j<n} x^{3n²+n−(j+1)²}.
- **Scope:** any commutative ring. I also checked (D) in this indexing against the definition of U for n ≤ 5 (`psi_star/v208/check_lean_reindex.py`, sympy, exact).
- **Verdict:** matches.

## v207 Lemma P232

- **Lean:** `MockTheta.V207.lemmaP232`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** β_n = (x)_n/(x)_{2n}, α₀ = 1, α_n = 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)x^{2n−2}U_{n−1} is a Bailey pair relative to 1.
- **Scope:** any commutative ring with every (x; x)_k a unit; the inversion of Bailey pairs is proved.
- **Verdict:** matches.

## v207 Lemma P233

- **Lean:** `MockTheta.V207.lemmaP233_i` (part "i"), `MockTheta.V207.lemmaP233_ii` (part "ii"), `MockTheta.V207.lemmaP233_iii` (part "iii"), `MockTheta.V207.lemmaP233`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) Σ_{n≥1}(Q; p)_nQⁿ/((p; p)_n(1 − pⁿ)) = Λ; (ii) Λ + 2Σ(−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ(−1)^{m+1}Q^{m²}; (iii) the Bailey sum for any pair relative to 1 in base Q² with α₀ = 1. Λ is written as Σ_i [Q^{2i+1}/(1 − Q^{2i+1}) − Q^{2i+2}/(1 − Q^{2i+2})], the notation's Σ(−1)^{m+1}Q^m/(1 − Q^m) grouped in pairs.
- **Scope:** K[[Q]], any field; (iii) without the hypothesis ord α_n → ∞ (not needed), so broader.
- **Verdict:** matches.

## v207 Theorem 217

- **Lean:** `MockTheta.V207.theorem217_first` (part "first form"), `MockTheta.V207.theorem217_second` (part "second form"), `MockTheta.V207.theorem217`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** first form as θ = N₃ + Σ_{(a,b)} E_{a,b} with θ = Σ(−1)^{m+1}Q^{m²} and E_{a,b} = (−1)^aQ^{(3a²−b²)/2} on |b| ≤ a − 2, b ≡ a (2); second form Σ_{ℤ²} 2w(n, j)(−1)^{n+j+1}Q^{j²−3n²} = 4N₃ with 2w = 2, 1, 0 for |j| > 3|n|, |j| = 3|n| ≠ 0, otherwise.
- **Scope:** K[[Q]], any field (integer weights, so no 2 ≠ 0).
- **Verdict:** matches.

## v208 Corollary 71

- **Lean:** `MockTheta.V208.corollary71_G0`, `corollary71_G1`, `corollary71_G2` (`Theorem218.lean`), and now the whole `MockTheta.Z5.corollary71` (`Z5C71.lean`); status proved.
- **Statement:** −G₀ = Σ x^{−N(γ)} over the domain of Lemma P236 (i); G₂ = Σ x^{(N(γ)−1)/5} and −G₁ = Σ x^{(N(γ)+1)/5} over the domain of Lemma P236 (ii) with N(γ) ≡ 1, resp. 4 (5); γ = m + aφ as (m, a), N = m² + ma − a².
- **Scope:** K[[X]], any field. At the first review the passage to ideals, the forms with r(m), the Lambert series and the 5-dissection were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** with O_K = ℤ[φ] (a principal ideal domain, units ±φ^k, #{𝔞 : N𝔞 = M} = Σ_{d∣M}χ₅(d), proved in QSeries): G₀ = −Σ_𝔞x^{N𝔞} = −Σr(m)x^m = −Σχ₅(d)x^d/(1 − x^d); G₁ = −Σ_{N𝔞≡4}x^{(N𝔞+1)/5} = −Σr(5m − 1)x^m; G₂ = Σ_{N𝔞≡1}x^{(N𝔞−1)/5} = Σr(5m + 1)x^m; and the 5-dissection G₀(x) = G₀(x⁵) + x⁻¹G₁(x⁵) − xG₂(x⁵) (multiplied by x). That ℤ[φ] is the ring of integers of ℚ(√5) is Mathlib's.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v208 Lemma P234

- **Lean:** `MockTheta.V208.lemmaP234_i` (part "i"), `MockTheta.V208.lemmaP234_ii` (part "ii"), `MockTheta.V208.lemmaP234`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) α₀ = 0, α_n = (1 − x^{2n})U_n, β₀ = 0, β_n = (x)_{n−1}/(x)_{2n−1}, relative to 1; (ii) α_n = (U_{n+1} − x^{2n}U_n)/(1 − x), β_n = (x)_n/(x)_{2n+1}, relative to x.
- **Scope:** any commutative ring with every (x; x)_k a unit; the inversion for general a is proved.
- **Verdict:** matches.

## v208 Lemma P235

- **Lean:** `MockTheta.V208.lemmaP235_i` (part "i"), `MockTheta.V208.lemmaP235_ii` (part "ii"), `MockTheta.V208.lemmaP235`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) Σ(−1)ⁿx^{n(n+1)/2}(x)_nβ_n = (1 − x)Σ(−1)ⁿx^{n(n+1)/2}α_n for a pair relative to x; (ii) Σ_{n≥1}(−1)ⁿx^{n(n+1)/2}(x)_{n−1}β_n = −α₀𝔇 + Σ_{n≥1}(−1)ⁿx^{n(n+1)/2}α_n/(1 − xⁿ) for a pair relative to 1.
- **Scope:** K[[X]], any field, every Bailey pair of power series (the convergence condition of the text holds X-adically).
- **Verdict:** matches.

## v208 Lemma P236

- **Lean:** `MockTheta.V208.lemmaP236_i` (part "i"), `MockTheta.V208.lemmaP236_ii` (part "ii"), `MockTheta.V208.lemmaP236`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** every γ = m + aφ with N(γ) ≠ 0 has exactly one associate ±εʲγ in the domain (i) N < 0, a ≥ 1, −a ≤ b < a (b = 2m + a), and exactly one in the domain (ii) N > 0, c ≥ 1, −c/5 ≤ b < c/5 (c = 2m + a, b = a).
- **Scope:** elements of ℤ[φ] in coordinates; the statement about ideals needs O_K principal with units ±εᵏ (classical, as the addendum says: "proved, from these facts"), not formalised. The whole tag has the hypothesis γ ≠ 0, the parts N(γ) ≠ 0; the same, the norm form being anisotropic.
- **Verdict:** matches.

## v208 Theorem 218

- **Lean:** `MockTheta.V208.theorem218_G2` (part "G₂ with U_n"), `MockTheta.V208.theorem218_G1` (part "G₁ with U_n"), `MockTheta.V208.theorem218_G0` (part "G₀ with U_n"), `MockTheta.V208.theorem218_G2_double` (part "G₂ as a double sum"), `MockTheta.V208.theorem218_G1_double` (part "G₁ as a double sum"), `MockTheta.V208.theorem218_G0_double` (part "G₀ as a double sum"), `MockTheta.V208.theorem218`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** G₂, G₁, G₀ with U_n and as double sums with 5n² − b², indexed by m = n − 1 and (n − 1, c), b = n − 1 − 2c. G₀ termwise: −x^{(m+1)²} + (−1)^mx^{C(m+2,2)+2m}U_m, the text's (−1)ⁿx^{n(n+7)/2+1}U_n with n = m (the term n = 0 is U₀ = 0).
- **Scope:** K[[X]], any field. G₀, G₁, G₂ as in the notation of v208 (checked). The termwise forms of G₀ and G₁ in this indexing agree with the series below x⁴⁰ (`psi_star/v208/check_lean_reindex.py`, sympy, exact).
- **Verdict:** matches.

## v209 Lemma P237

- **Lean:** `MockTheta.V209.lemmaP237` (whole) and `lemmaP237_c` ((c)), `lean/MockTheta/LemmaP237c.lean` (`e54f027`, reviewed 16 Dec 2026), with `MockTheta.V209.lemmaP237_e_full` (part "e"), `MockTheta.V209.lemmaP237_e` (part "e, the hypotheses of the criterion"), `MockTheta.V209.lemmaP237_a` (part "a"), `MockTheta.V209.lemmaP237_b` (part "b"), `MockTheta.V209.lemmaP237_d` (part "d"), `lean/MockTheta/LemmaP237e.lean`, `lean/MockTheta/Theorem219.lean`, `lean/MockTheta/Theorem219Analytic.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a), (b) for Φ̂ of (2.7) along any continuous symmetric path on Q(c) = −1 (`ZPath`), for every x ∈ ℝ² in (a); (d) both displays and the cosine forms, with the formula (S) proved (`ZwegersS.Phihat_S`) rather than quoted; (e) Û_a = U_a for all integers α and odd β, Û_y = U_y, V̂_y = V_y for the odd classes, along the hyperbola c(x) = (sinh x/√p, −cosh x/√p′) from c(−T) to c(T), T = arsinh √p′, with the paper's criterion proved for this path. U, V are the K₀-series of (c) (`Uk`, `Vk`); their weight ρ_A + ρ_A^⊥ is the definition quoted in v95 §1, and `wt_eq` shows it is the weight w of (c) decided by the signs of α = r₁ + r₂, β = r₂ − r₁ and γ, δ (I read the case analysis). The classes: N1 = 2p, N2 = 2p′, so `ev k α β` = (α/(2p), β/(2p′)), `od k j l` = (j/(4p), l/(4p′)), b = (1/(4p), 1/(4p′)), B = diag(2p, −2p′).
- **Scope:** every k ≥ 1 (k = 0 allowed), τ in the upper half-plane; broader than the text in (a) and (e) (all x, all α). (c) in `lemmaP237_c`: with X = 4p·r₁, Y = 4p′·r₂ (`Xr` = 2·N1·r₁, `Yr` = 2·N2·r₂, checked), ρ_A = [p′|X| > p|Y|] + ½[=] and ρ_A^⊥ = [|X| < |Y|] + ½[=] as in the text; Q ≠ 0 on every class (X₀/(4p), Y₀/(4p′)) not in ℤ² (not in ℤ² is ¬(8k + 8 | X₀ ∧ 8k + 4 | Y₀), checked); U, V as the series with the weight w(X, Y); no tie p′|X| = p|Y| for X₀ odd (the text: odd classes, X₀ and Y₀ odd; broader) and for the even classes with β odd, 0 ≤ α ≤ p − 1; |X| = |Y| on an even class only if α ≡ β (2); absolute convergence for v > 0; |U|, |V| ≤ Ce^{−δv} for v ≥ 1; and for the coefficient: at most 4√(8|m|) + 2 lattice points of the support with Q(r) = m, for every x, so a coefficient sum of weights times signs is at most 8√(8|m|) + 4. The regrouping of the series by frequency is not stated; with absolute convergence it is a rearrangement. That the K₀-series is Zwegers' Φ_{x,b} is the definition quoted from the paper (v95 §1), as in the addendum.
- **Verdict:** matches. (Partial until (c) and the whole tag of `e54f027`; the stale sentence in `lemmaP237_d` was fixed in `8f116c0`.)

## v209 Theorem 219

- **Lean:** `MockTheta.V209.theorem219_a` (part "a"), `MockTheta.V209.theorem219_b_full` (part "b"), `MockTheta.V209.theorem219_c_full` (part "c"), `MockTheta.V209.theorem219_d` (part "d"), `MockTheta.V209.theorem219_e` (part "e"), `MockTheta.V209.theorem219`, `MockTheta.V209.theorem219_b` (part "b, the matrices"), `MockTheta.V209.theorem219_c` (part "c, the matrices"), `MockTheta.V209.theorem219_a_hat` (part "a, for Û, V̂"), `MockTheta.V209.theorem219_b_hat` (part "b, the law for Û, V̂"), `MockTheta.V209.theorem219_c_hat` (part "c, the law for Û"), `MockTheta.V209.theorem219_d_hat` (part "d, for Û, V̂"), `lean/MockTheta/LemmaP237e.lean`, `lean/MockTheta/Theorem219.lean`, `lean/MockTheta/Theorem219Analytic.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a)–(e) for the blocks u_{α,β} = U_a (0 ≤ α ≤ p − 1, β = 2b + 1 ≤ 2k − 1), 𝔳_{j,l} = V_{j,l} − V_{j,2p′−l}, 𝔴_{j,l} = U_{j,l} − (−1)^{(p′−l)/2}U_{j,2p′−l} (j = 2i + 1 ≤ 2p − 1, l = 2t + 1 ≤ 2k − 1; I checked 2p′ − l = 4k − 2t + 1 and (−1)^{(p′−l)/2} = (−1)^{k−t}); the matrices C, C⁻¹, K and S² = 1; the frequencies. Also the same laws for Û, V̂ along any symmetric path (`theorem219_a_hat` …).
- **Scope:** every k, τ in the upper half-plane, with U, V the K₀-series as in Lemma P237. The addendum's "given Lemma P237" is discharged: (a), (b), (d), (e) of the lemma are proved, and (c) enters only as the definition of U, V.
- **Verdict:** matches.

## v189 Lemma P184

- **Lean:** `MockTheta.V189.lemmaP184`, `lean/MockTheta/LemmaP184.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du for Re τ > 0, |c| = 1, Q = e^{−2τ}, principal root; and the remark (the integrand at ũ = u + iτ/2 is e^{τ/8}e^{iũ/2}e^{−ũ²/(2τ)}/(ce^{iũ}; Q)_∞), pointwise.
- **Scope:** g_c the series Σ cⁿe^{−τn(n+1)/2}/(Q; Q)_n of the notation of v189; the product as a `tprod`. The remark is stated for the integrands, not as the shifted line integral; with the first statement it is a change of variable.
- **Verdict:** matches.

## v189 Lemma P185

- **Lean:** `MockTheta.V189.lemmaP185_a` (part "a"), `MockTheta.V189.lemmaP185_b` (part "b"), `MockTheta.V189.lemmaP185`, `lean/MockTheta/LemmaP185.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) (z; Q)_∞ = exp(−Σ_{m≥1} z^m/(m(1 − Q^m))) for |z|, |Q| < 1, and log|1/(z; Q)_∞| ≤ S(t, β) for |z| = e^{−t/2}, Q = e^{−2t+iβ}, S as in the text; (b) for τ ∈ 𝒮 = {t(1 + iσ): |σ| ≤ √15}: the formula with R(z, τ) = Σ z^m r(2mτ)/m, for |z| < 1 as a sum and for |z| ≤ 1, z ≠ 1 as the limit of the partial sums (by summation by parts), and the two bounds with the explicit constant C = 16/3.
- **Scope:** complex z, τ; the identity on |z| = 1 as a product equal to exp(−(…)) with the principal logarithm, which is what the text's log 1/(z; Q)_∞ means there.
- **Verdict:** matches (explicit constants; broader than the text).

## v189 Lemma P187

- **Lean:** `MockTheta.V189.lemmaP187_c` ("c", `LemmaP187c.lean`), and now `lemmaP187_a` ("a"), `lemmaP187_b` ("b"), `lemmaP187_d` ("d", `LemmaP187.lean`); status proved.
- **Statement:** (c) only: for |s| ≤ 1 and real v the three bounds for F = Re Φ₁(v + iL) − s·Im Φ₁(v + iL), Φ₁(iL) = π²/20, Φ₁′(iL) = 0, and Φ₁″(iL) = −(1 + φ/2) as the derivative at iL of the explicit Φ₁′(u) = −u − (i/2)log(1 − e^{iu}) (I checked that this is Φ₁′, and that its derivative at iL is −1 − ½·e^{−L}/(1 − e^{−L}) = −1 − φ/2).
- **Scope:** Φ₁(ũ) = −ũ²/2 + ½Li₂(e^{iũ}). Li₂(1/φ) = π²/10 − L² is proved (`Dilog.lean`), not quoted. (a), (b), (d) were not formalised at the first review; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) Re Φ_i(u) ≤ −(3/8)(u + π/6)² with equality on [−π/2, 3π/2], Im Φ_i(u) = Cl₂(u + π/2)/2 with |Im| ≤ V/2, Φ_i(−π/6) = iV/2, Φ_i′(−π/6) = 0, Φ_i″(−π/6) = −(√3/2)e^{iπ/6} (as the derivative of Φ_i′); (b) Re Φ_i − s·Im Φ_i ≤ (1 + s²)V/8 for 0 ≤ s ≤ √15; (d) the bound 0.483(1 + s²) for 1 ≤ |s| ≤ √15 and −u²/4 for |u| ≥ 2π, |s| ≤ √15. λ = √15 as in v189.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v189 Lemma P188

- **Lean:** `MockTheta.V189.lemmaP188`, `lean/MockTheta/LemmaP188.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** Laplace's method with a complex parameter as in the text: for τ → 0 in T, ∫_{−δ}^{δ}A·e^{Ψ/τ}dv = (2πτ/β)^{1/2}(a(0) + O(|τ|)), the root with positive real part.
- **Scope:** Ψ, a : ℂ → ℂ analytic at 0 and continuous on [−δ, δ]. The hypothesis β ≠ 0 is dropped (it follows from the others), so broader. The proof differs from the text's (pointwise comparison on the whole line), which does not change the statement.
- **Verdict:** matches.

## v189 Lemma P189

- **Lean:** `MockTheta.V189.lemmaP189_c` ("c", `LemmaP189c.lean`), and now `lemmaP189_a` ("a", `LemmaP189a.lean`), `lemmaP189_b`, `lemmaP189_d` ("b", "d", `LemmaP189bd.lean`); status proved.
- **Statement:** (c) only: g₁(τ) = e^{π²/(20τ)}((2/√5)^{1/2} + ε), |ε| ≤ Ct, for τ = t(1 + iσ), |σ| ≤ 1, 0 < t ≤ t₀ with t₀ = 1/2 explicit.
- **Scope:** g₁ the series of Lemma P184 at c = 1. (a), (b), (d) were not formalised at the first review; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) with t₀ = 1/20: g_i(τ) = e^{iV/(2τ)}((2/√3)^{1/2} + ε), ‖ε‖ ≤ Ct for 0 ≤ σ ≤ √15; (b), (d) with t₀ = 1/2 and the explicit power t^{−2}: |g_i(τ)| ≤ Ct^{−2}e^{V/(8t)} for −√15 ≤ σ ≤ 0, |g₁(τ)| ≤ Ct^{−2}e^{0.483/t} for 1 ≤ |σ| ≤ √15. The addendum's "C·t^{−C}" is met with C ≥ 2 (t ≤ 1/2).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v190 Lemma P190

- **Lean:** `MockTheta.V190.lemmaP190`, `lean/MockTheta/LemmaP190.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** Laplace's method to every order: ∫A·e^{Ψ/τ} = (2πτ/β)^{1/2}(Σ_{j<J} c_jτ^j + O(|τ|^J)), with c_j the text's sum over p/2 + k − l = j, written over the finite range k ≤ j, l ≤ 2j, p ≤ 6j (the text's own remark that the other terms vanish).
- **Scope:** as Lemma P188; β ≠ 0 not assumed. The truncations of the proof differ from the text's; the statement is the same.
- **Verdict:** matches.

## v190 Lemma P191

- **Lean:** `MockTheta.V190.lemmaP191`, `lean/MockTheta/LemmaP191.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! + R_K, for |z| < 1 as an identity of `logPoch` and for |z| ≤ 1, z ≠ 1 as a product; |R_K| ≤ C|τ|^{2K−1}/|1 − z|^{2K−1}, hence ≤ C|τ|^{2K−1}/δ₀^{2K−1} when |1 − z| ≥ δ₀. The index j = k − 1 (`bc (j + 1)`, `Lneg (2j)` = Li_{−2j}), checked against the text's k.
- **Scope:** τ ∈ 𝒮 (|σ| ≤ √15), with C depending on K only. Broader than the text: the restriction |τ| ≤ 1/(4K) and δ₀ ≤ 1 are not needed. Li_{−n} is defined as the rational function and shown equal to Σ mⁿz^m for |z| < 1.
- **Verdict:** matches.

## v190 Lemma P192

- **Lean:** `MockTheta.V190.lemmaP192_b` ("b", `LemmaP192b.lean`), and now `lemmaP192_a` ("a", `LemmaP192a.lean`) and the recipe identifications `aP_eq_cR`, `bP_eq_cR` (`RecipeR.lean`); status proved.
- **Statement:** (b) only: g₁(τ) = e^{π²/(20τ)}(2/√5)^{1/2}(Σ_{j<J} a_jτ^j + ε), |ε| ≤ Ct^J (≤ C|τ|^J, so slightly stronger), for |σ| ≤ 1 and 0 < t ≤ 1/2, every J. a_j = c_j/c₀ with the c_j of Lemma P190 for this Ψ and amplitude, a₀ = 1; that is how the text defines them in its proof.
- **Scope:** the identification of the a_j with the recipe (R) of Lemma P193 is not part of P192 and not formalised. (a) was not formalised at the first review; it is now (below), and so is the recipe.
- **Re-review (23 Dec 2026, `7f36a51`):** (a) for every J, with t₀ = 1/20: g_i(τ) = e^{iV/(2τ)}(2/√3)^{1/2}(Σ_{j<J}b_jτ^j + ε), ‖ε‖ ≤ Ct^J for 0 ≤ σ ≤ √15 (t^J and |τ|^J agree up to (1 + σ²)^{J/2}, bounded). The coefficients are tied to the recipe (R) of Lemma P193: a_j = c_j(φ), b_j = c_j(e^{2πi/3}).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v210 Lemma P238

- **Lean:** `MockTheta.V210.lemmaP238_b` (part "b"), `MockTheta.V210.lemmaP238_a` (part "a"), `MockTheta.V210.lemmaP238`, `lean/MockTheta/LemmaP238.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) the product (z; Q)_∞ = exp(−Σ z^m/(m(1 − Q^m))) and log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + ∫₀^∞ e^{−s/τ}ρ̂(z, s) ds for |z| < 1, Re τ > 0, with |ρ̂| ≤ |z|/(6(1 − |z|)) (for every real s, broader); (b) (u, s) ↦ ρ̂(e^{iu}, s) holomorphic on Ω ⊂ ℂ², even in s, bounded on compact subsets.
- **Scope:** ρ̂ as the series of the notation of v210 (`rhoTerm`, checked: 1/(2π²n²)·[y(ze^{is/(πn)}) + y(ze^{−is/(πn)})]). "Analytic" as complex-differentiable on the open set Ω, which in two variables is the same (Hartogs/Osgood, classical; the docstring says so).
- **Verdict:** matches.

## v210 Lemma P239

- **Lean:** `MockTheta.V210.lemmaP239_b` (part "b"), `MockTheta.V210.lemmaP239_a` (part "a"), `MockTheta.V210.lemmaP239`, `lean/MockTheta/LemmaP239.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) E = Σ_{k≥1}ρ̂^{∗k}/k! holomorphic on Ω, and |E(u, s)| ≤ c·e^{2(c|s|)^{1/2}} when |ρ̂| ≤ c on the segment [0, s] (for all (u, s), broader); (b) for Im u > 0, Re τ > 0: 1/(z; Q)_∞ = (1 − z)^{−1/2}e^{Li₂(z)/(2τ)}[1 + ∫₀^∞ e^{−s/τ}E ds], with the bound exp(|z|/(6(1 − |z|)ϰ)), ϰ = Re(1/τ).
- **Scope:** ρ̂^{∗k} by the recursion of the convolution along the segment (the simplex integral unfolded); principal power (1 − z)^{−1/2}.
- **Verdict:** matches.

## v210 Lemma P241

- **Lean:** `MockTheta.V210.lemmaP241_a` (part "a"), `lean/MockTheta/LemmaP241.lean` (reviewed 16 Dec 2026, commit `e5a6b0b`); `MockTheta.V210.lemmaP241_b` (part "b"), `lean/MockTheta/LemmaP241bFinal.lean` (reviewed 17 Dec 2026, commit `a4d19d9`).
- **Statement:** (a): t·Re(Φ(u)/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ H(u) = (|Φ| + Re Φ)/2, τ = t(1 + iσ), for every real σ and every u. (b): for u = `uL`, the function of Lemma P240 below, and u₁ = u(𝗌₁), 𝗌₁ = 2^{−1/2} (so 𝗌₁²/2 = σ₁ = ¼, as in the text): `Hyp241b uL`, i.e. H(u₁ + x) ≤ 0.2445 for all x ≥ 0 and Re(Φ(u₁ + x)/τ) ≤ −(Re(u₁ + x))²/(64t) for Re(u₁ + x) ≥ 8, |σ| ≤ λ, t > 0; and |u₁ − (0.53995962 + 0.43208402i)| < 10⁻⁸.
- **Scope:** Φ(u) = −u²/2 + Li₂(e^{iu})/2 with Li₂ the series; in (a) the inequality holds for any complex value in place of Φ(u). (b) is the text's (b) word for word (the fields of `Hyp241b`, compared with the text under Lemma P242), with the point u₁ given as u(𝗌₁) for the Lean function, which is the text's u (see Lemma P240); the proof is not the text's: u₁ is enclosed by f(u₁) = ¼ and a Lipschitz bound for f′ instead of the winding number, H is certified on 1201 cells up to Re(u₁ + x) = 3 (the text: a grid up to 3.5) and beyond by |Li₂(z)| ≤ |z| + |z|²/(4(1 − |z|)) (the text: |δ| ≤ Li₂(e^{−y₁})/2). That u₁ lies on the path of steepest descent is said in the text's proof, not in the statement, and is not formalised.
- **Verdict:** matches; (a) and (b) complete.

## v210 Lemma P242

- **Lean:** `MockTheta.V210.lemmaP242_b` (part "b"), `MockTheta.V210.lemmaP242_a` (part "a"), `lean/MockTheta/LemmaP242.lean`; status proved since commit `149e506`. (Reviewed 16 Dec 2026, commit `de0a786`; updated 20 Dec.)
- **Statement:** (a) 𝔟 analytic and bounded on |σ| ≤ ρ = 0.26, 𝔟(0) = √2·φ^{1/2}(1 + φ/2)^{−1/2}, 𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}; (b) the Laplace form of g₁ with |ε₁| ≤ Ct·e^{−σ₁ϰ}, |ε₂| ≤ Ct^{−1/2}e^{0.2445/t}, for 0 < t ≤ 1/2 (t₀ explicit), |σ| ≤ √15.
- **Scope:** given the hypotheses `Hyp240` and `Hyp241b`, which are the certified computations of Lemmas P240 (b), (c) and P241 (b), as the text says ("proved, given Lemmas P239, P240, P241"). I compared the hypotheses with the text: `Hyp240` is P240 (b) (u analytic on the disc |𝗌| < (2ρ_G)^{1/2} with values in G, Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀, u′(0) > 0), the symmetry only at 𝗌₁ (weaker than the text's for all 𝗌, so the Lean statement is stronger) and P240 (c); `Hyp241b` is P241 (b) word for word. Lemmas P184, P238, P239, P241 (a) are used as formalised. 𝔟 is written in the variable ϑ = y², the same function.
- **Verdict:** matches. The declarations still take `Hyp240 u`, `Hyp241b u` as hypotheses, but both are now proved for the function `uL` of Lemma P240 (`hyp240_uL`, `hyp241b_uL`, as used in `Corollary73Final.lean`), so (a) and (b) hold for it without hypotheses. The docstrings still call the two inputs "certified computations, not formalised"; that is out of date.

## v210 Lemma P243

- **Lean:** `MockTheta.V210.lemmaP243_a` (part "a"), `MockTheta.V210.lemmaP243_b` (part "b"), `lean/MockTheta/LemmaP243.lean`; status proved since commit `149e506`. (Reviewed 16 Dec 2026, commit `7dfe100`; updated 20 Dec.)
- **Statement:** (a) the identity of formal series (2/√5)^{1/2}Σa_jτ^j = (2π)^{−1/2}e^{τ/8}Σ𝔟_jΓ(j + ½)τ^j, coefficientwise as (2/√5)^{1/2}a_j = Σ_{i+m=j} c_i/(8^m m!), c_i = (2π)^{−1/2}𝔟_iΓ(i + ½) (the coefficient of τ^j of the product, checked), and |a_j| ≤ K·j!·ρ^{−j}, ρ = 0.26; (b) the bound for g₁ minus the cut series with 𝔐_J as in the text, σ₁ = 1/4, for 0 < t ≤ 1/2, |σ| ≤ √15, every J ≥ 1, with one constant C for all J.
- **Scope:** a_j are the coefficients of Lemma P192 (b) of v190 as formalised (`aP`), 𝔟_j the Taylor coefficients of 𝔟 of Lemma P242. Given the hypotheses `Hyp240`, `Hyp241b` of Lemma P242 (the certified Lemmas P240 (b), (c), P241 (b); reviewed there), as in the text ("proved, given Lemma P242").
- **Verdict:** matches. As for Lemma P242: the hypotheses `Hyp240`, `Hyp241b` are proved for `uL` (`hyp240_uL`, `hyp241b_uL`), so the statements hold without hypotheses.

## v189 Lemma P186

- **Lean:** `MockTheta.V189.lemmaP186_a` (part "a"), `MockTheta.V189.lemmaP186_b` (part "b"), `MockTheta.V189.lemmaP186_c` (part "c"), `MockTheta.V189.lemmaP186`, `lean/MockTheta/LemmaP186.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** (a) k ≥ 2: S(t, β) ≤ π²/(12k²t) + C·t^{−1/2}log(1/t); (b) k = 1: S ≤ π²/(6|2t − iβ₀|) + C·t^{−1/2}log(1/t); (c) |𝒪(q)| ≤ 2t^{−1/2}exp(π²/(48t) + C·t^{−1/2}log(1/t)) for λt ≤ |θ| ≤ π − λt; with the Dirichlet data of the text and C = 20 explicit.
- **Scope:** S the majorant of Lemma P185 (a) (`Smaj`, reviewed there); 𝒪(e^{−t+iθ}) = g₁(t − iθ).
- **Verdict:** matches (explicit constant).

## v189 Theorem 195

- **Lean:** `MockTheta.V210.theorem195`, `lean/MockTheta/Theorem195.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 1 of v189 in its three parts: OE(n) = M\*(n) + (−1)ⁿW\*(n) + O(e^{0.912√n}); W\* = C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8) + O(n^{−5/4}e^{√(Vn)}); and the combination. OE is defined as a partition count and its generating function is proved to be 𝒪.
- **Scope:** the O as ∃ C, N; V = Cl₂(π/3) as the Clausen series with V ≤ 1.01496 proved (needed for 0.912).
- **Verdict:** matches.

## v189 Theorem 196

- **Lean:** `MockTheta.V210.theorem196`, `lean/MockTheta/Theorem196.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** M\*(n) = e^{π√(n/5)}/(2√5·n^{3/4}) + O(n^{−5/4}e^{π√(n/5)}), the text's (1 + O(n^{−1/2})) form.
- **Scope:** the contour moved by a rectangle in place of the text's two rays (same estimates, Lemmas P186 (c), P188, P189 (c), (d)); constants not explicit.
- **Verdict:** matches.

## v190 Lemma P194

- **Lean:** `MockTheta.V210.lemmaP194_b`, `lemmaP194_c` (`LemmaP194.lean`), `MockTheta.Z7.lemmaP194_a`, `MockTheta.Z7.lemmaP194` (`Z7P194.lean`), `MockTheta.N1.lemmaP194_a_gen` ("a, for contours in the slit plane"), `MockTheta.N1.lemmaP194` (`N1P194.lean`), and now `MockTheta.N2.lemmaP194_a` ("a") and the whole `MockTheta.N2.lemmaP194` (`N2P194.lean`); status proved.
- **Statement:** (b) and (c) only, in a modified form: the integral over the whole segment from t(1 − iλ) to t(1 + iλ) (the text: its upper half Γ⁺; on the lower half |e^{A₁/τ}| ≤ 1) equals 𝔅_j(A₁, n) + O(e^{0.75√(Vn)}) with the constant 4^{j+1} (the text: 0.7421); (c) with 1.054 (the text: 1.0538) and 2^{j+1}. 𝔅_j is the circle integral, which is the text's first form of 𝔅_j.
- **Scope:** (a) was not formalised at the first review; it is now (below), with 𝔅_j as its series. The weaker exponents are what the circles through the ends of the segment give; they are still below the exponents the proofs of Theorems 197, 198 need (1 and π/√5).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) for every A ∈ ℂ, real n > 0 (text n ≥ 1) and j: (1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n) = Σ_mA^{m+j+1}nᵐ/(m!(m + j + 1)!) for every contour H in the slit plane ℂ ∖ (−∞, 0], from −∞ to −∞ once around 0 positively, piecewise C¹ (derivative off a countable set), with absolutely convergent integral. The Bessel form I_ν is not stated (Mathlib has none); the series is its definition. Contours crossing the negative axis are not covered; the integrand is single-valued, so nothing is lost for integer j, but the reading is narrower than "every contour". (b), (c) as before, with 0.75 and 1.054.
- **Re-review (23 Dec 2026, `245e6f6`):** (a) now for contours in ℂ ∖ {0} that may cross the negative real axis: piecewise C¹ (derivative off a countable set), Re γ → −∞ at both ends, "once around 0 in the positive sense" as a continuous logarithm with Im ℓ ∈ (−3π/2, −π/2) near −∞ and (π/2, 3π/2) near +∞, and absolutely convergent integral. This is "every contour from −∞ to −∞ once around 0" of the text; the slit-plane form is a special case. The restriction recorded this morning is gone. (b), (c) unchanged (exponents 0.75, 1.054).
- **Verdict:** matches (re-reviewed 23 Dec 2026, twice; (a) now for all contours winding once around 0), with the weaker exponents of (b), (c) noted above.

## v190 Theorem 197

- **Lean:** `MockTheta.V210.theorem197`, `lean/MockTheta/Theorem197.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 1 of v190: for every J, |OE(n) − M\*(n) − (−1)ⁿW_J(n)| ≤ C·n^{−3/4−J/2}e^{√(Vn)} for n ≥ N, W_J with the coefficients b_j of Lemma P192 (a) and 𝔅_j the circle integral.
- **Scope:** the Bessel form of 𝔅_j (Lemma P194 (a)) and the identification of the b_j with the recipe (R) are not formalised; with them, this is the text's statement. Proved from the formalised Theorem 195, not assumed.
- **Verdict:** matches.

## v190 Theorem 198

- **Lean:** `MockTheta.V210.theorem198`, `lean/MockTheta/Theorem198.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 2 of v190: for every J ≥ 1, M\*(n) = (2/√5)^{1/2}Σ_{j<J}a_jB_j(A₀, n) + O(n^{−3/4−J/2}e^{π√(n/5)}).
- **Scope:** B_j the circle integral, a_j of Lemma P192 (b); the rectangle in place of the rays as in Theorem 196.
- **Verdict:** matches.

## v210 Corollary 73

- **Lean:** `MockTheta.V210.corollary73_a` (part "a"), `MockTheta.V210.corollary73_b` (part "b"), `MockTheta.V210.corollary73_c` (part "c"), `MockTheta.V210.corollary73_a_OE` (part "a"), `MockTheta.V210.corollary73_b_OE` (part "b"), `MockTheta.V210.corollary73_c_OE` (part "c"), `lean/MockTheta/Corollary73.lean`, `lean/MockTheta/Corollary73OE.lean` (reviewed 17 Dec 2026, commit `47e7677`); `MockTheta.V210.corollary73_a_final`, `corollary73_b_final`, `corollary73_c_final`, `lean/MockTheta/Corollary73Final.lean` (reviewed 17 Dec 2026, commit `a4d19d9`).
- **Statement:** (a), (b), (c) as in the text, with B_j(A, n) the circle integral in (b) (the text writes its Bessel form; they agree by Lemma P194 (a) of v190, not formalised) and the error of (c) written outside the bracket. Three versions: `corollary73_*` with Theorems 195, 197 as hypotheses; `corollary73_*_OE` with them proved, given `Hyp240`, `Hyp241b`; and `corollary73_*_final`, the same statements without hypotheses, obtained by applying `corollary73_*_OE` to `hyp240_uL`, `hyp241b_uL` for one and the same function `uL` (checked: the three proofs are one line each, and the statements are those of `corollary73_*_OE`, reviewed before).
- **Scope:** V as the Clausen series with 1 ≤ V ≤ 1.025 proved, which gives c₁ < 0.994; the coefficients b_j of (b) are those of Lemma P192 (a) of v190 (the identification with the recipe (R) not formalised), a_j those of Lemma P192 (b).
- **Verdict:** matches; without hypotheses since commit `a4d19d9`.

## v210 Theorem 221

- **Lean:** `MockTheta.V210.theorem221`, `lean/MockTheta/Theorem221.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** M\*(n) = M_{J(n)}(n) + O(n^{3/2}e^{c₁√n}), c₁ = √V/2 + A₀/√V, J(n) = ⌊0.26/t_n⌋, for every V > 0 (broader), with B_j the circle integral.
- **Scope:** given `Hyp240`, `Hyp241b` (the text: given Lemmas P242, P243, which rest on the same two certified lemmas); the decimal c₁ = 0.99355 and the Bessel form are not formalised; n^C is n^{3/2}.
- **Verdict:** matches, given the two certified lemmas.

## v210 Lemma P240

- **Lean:** `MockTheta.V210.lemmaP240` (parts "b", "c", `LemmaP240Final.lean`), and now `MockTheta.Z6.lemmaP240a` ("a", `Z6P240a.lean`), `lemmaP240bc` ("b and c") and the whole `lemmaP240_whole` (`Z6P240bc.lean`); status proved.
- **Statement:** ∃ u, `Hyp240 u`: u analytic on the disc |𝗌| < (2ρ_G)^{1/2}, ρ_G = 0.27, with values in G = {|Re u| < 0.8, 0.005 < Im u < 1.3}, Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀ = i·log φ, u′(0) > 0, u(−𝗌₁) = −\overline{u(𝗌₁)}, and |𝗌|²/2 + π|u(𝗌)| > ρ = 0.26 for |𝗌|²/2 ≤ ρ.
- **Scope:** (b) without the injectivity of 𝗌 on a subdomain of G and without the sign of Re u(𝗌) for real 𝗌; the symmetry at 𝗌₁ only (the fields of `Hyp240`, compared with the text under Lemma P242); (c) without its second sentence (the compact subset of Ω, which Lemma P242 proves from the first); (a) not formalised and not needed. The function is constructed differently: as the limit of a contraction whose conditions are certified on a circle |𝗌| = 12043/16384 > (2ρ_G)^{1/2} (4432 cells) and near u = 0 (298 cells), not by the argument principle. It is the text's u: an analytic u with Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀ and u′(0) > 0 is the local inverse of the text's 𝗌 near 0, and by uniqueness of analytic continuation on the disc the two agree. Standard axioms only (as recorded in the commit).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) f = A₀ − Φ analytic on a neighbourhood of Ḡ, |f′| ≤ 6 on Ḡ, |f| > 0.27 on ∂G, u₀ = i log φ the only zero in Ḡ and a double one, f″(u₀) = 1 + φ⁻¹/(2(1 − φ⁻¹)); (b), (c) with all clauses, including the injectivity of 𝗌 on the subdomain u(D), the symmetry u(−𝗌̄) = −conj u(𝗌) on all of D, the sign of Re u(𝗌) for real 𝗌, and the second sentence of (c). These were the omissions recorded above.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((b), (c) as used by Lemma P242)").

## v190 Corollary 50

- **Lean:** `MockTheta.V213.corollary50`, `lean/MockTheta/Corollary75.lean`; status proved. (Reviewed 18 Dec 2026, commit `042db20`.)
- **Statement:** For every J: Σ(−1)ⁿOE(n)e^{−nt} = (2/√3)^{1/2}Re[(1 + i)e^{iV/(2t)}Σ_{j<J} b_jt^j] + O(t^J) and Σ OE(n)e^{−nt} = (2/√5)^{1/2}e^{π²/(20t)}(Σ_{j<J} a_jt^j + O(t^J)).
- **Scope:** The O for 0 < t ≤ 1/20 with one constant (the text: as t → 0+); the sums as `HasSum`; a_j, b_j those of Lemma P192 (`aP`, `bP`).
- **Verdict:** matches.

## v211 Lemma P246

- **Lean:** `MockTheta.V211.lemmaP246_b` ("b", `MinusLaplaceB.lean`), `MockTheta.Z4.lemmaP246` ("a and b, with unspecified radii", `Z4P246.lean`), and now the whole `MockTheta.Z6.lemmaP246` (`Z6P246.lean`); status proved.
- **Statement:** (b) only, soft: there are û analytic on |𝗌| < R with Φ̂(û(𝗌)) = A₁ − 𝗌²/2, 0 < r < R and t₀, κ₀ > 0, C with g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{r²/2} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + ε], |ε| ≤ C t^{−1}e^{−κ₀ϰ}, for 0 < t ≤ t₀, 0 ≤ σ ≤ √15.
- **Scope:** The text has the explicit ρ_i = 0.28, σ₁ = 0.2 and κ₀ from certified computations (Lemmas P244, P245); here û comes from the holomorphic Morse lemma at the saddle π/3 and r, κ₀, t₀ are only shown to exist. û is the text's inverse u (the same local inverse of 𝗌 at the saddle), so 𝔟_i = e^{−iπ/4}·bB û is the text's 𝔟_i on the smaller disc. The error t^{−1} is the text's t^{−C} with C = 1. (a) (𝔟_i analytic and bounded on |σ| ≤ ρ_i, the value 𝔟_i(0)) is not formalised as such; holomorphy on |σ| < R²/2 is.
- **Re-review (23 Dec 2026, `7f36a51`):** with the radii of v211: the certified Morse map û on |𝗌| < 𝗌₀ = 0.70, every σ₁ ∈ (0, 0.158] and every ρ_i with σ₁ < ρ_i < min(𝗌₀²/2, 1), as in the text ("fix σ₁ as in Lemma P245 (c) and ρ_i with σ₁ < ρ_i < min(𝗌₀²/2, 1)"); (a) as printed; (b) with |ε| ≤ Ct^{−1}e^{−0.8σ₁ϰ}, which is the text's κ₀ = min(0.8σ₁, (3/8)δ²) where 0.8σ₁ is the smaller (for σ₁ ≤ 0.158, (3/8)δ² ≥ 0.157 by the table of v211 at σ₁ = 0.2, and δ grows as σ₁ shrinks). The text's example σ₁ = 0.2 lies outside the formal range; any admissible σ₁ serves the later proofs.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part, soft form"), for σ₁ ≤ 0.158.

## v211 Lemma P247

- **Lean:** `MockTheta.V211.lemmaP247_a`, `lemmaP247_b` (`MinusP247.lean`, soft), `MockTheta.Z4.lemmaP247` (soft, `Z4P246.lean`), and now the whole `MockTheta.Z6.lemmaP247` (`Z6P246.lean`); status proved.
- **Statement:** (a) soft: for the 𝔟_i of Lemma P246 (b) (soft), (2/√3)^{1/2}b_j equals the j-th coefficient of (2π)^{−1/2}e^{τ/8}Σ𝔟_{i,j}Γ(j + ½)τ^j, and |b_j| ≤ K·j!·ρ^{−j}. (b) soft: |g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C t^{−2}|e^{A₁/τ}|(e^{−κ₁ϰ} + J·𝔐_J(ϰ)) for 0 < t ≤ t₀, 0 ≤ σ ≤ √15, J ≥ 1.
- **Scope:** The radius ρ is not explicit (the text: ρ_i = 0.28); t^{−2} for the text's t^{−C}; κ₁ = min(κ₀, σ₁) for the text's κ₀; 𝔐_J as in v210. b_j are the coefficients of Lemma P192 (a) of v190 as formalised.
- **Re-review (23 Dec 2026, `7f36a51`):** for the 𝔟_i, σ₁, ρ_i of `Z6.lemmaP246`: (a) as printed, |b_j| ≤ K·j!·ρ_i^{−j}; (b) with C·t^{−2} and e^{−0.8σ₁ϰ} in place of C·t^{−C} and e^{−κ₀ϰ}, as for P246.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches, soft form").

## v211 Theorem 222

- **Lean:** `MockTheta.V211.theorem222`, `lean/MockTheta/Theorem222.lean`; status proved. (Reviewed 18 Dec 2026, commit `005ba2d`.)
- **Statement:** There is κ* > 0 such that for every 0 < κ ≤ κ* there are c₂ < √V and C with |W*(n) − W_{J′(n)}(n)| ≤ C·e^{c₂√n}, J′(n) = ⌊κ(4n/V)^{1/2}⌋.
- **Scope:** Soft: κ* = min(ρ/16, 1) with the non-explicit ρ of Lemma P247 (soft), so the range of κ is not the text's κ* = min(0.28/16, 1); c₂ not explicit (nor in the text). B_j the circle integral (the Bessel form not formalised, as in v210).
- **Verdict:** matches, soft form (κ* not explicit).

## v211 Theorem 223

- **Lean:** `MockTheta.V211.theorem223`, `lean/MockTheta/Theorem222.lean`; status proved. (Reviewed 18 Dec 2026, commit `005ba2d`.)
- **Statement:** There is κ* > 0 such that for every 0 < κ ≤ κ* there is c < √V with |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{c√n}, J(n) = ⌊0.26(4n/V)^{1/2}⌋, J′(n) = ⌊κ(4n/V)^{1/2}⌋.
- **Scope:** Soft as Theorem 222; the series in circle-integral form (the text writes the Bessel form; they agree by Lemma P194 (a) of v190, not formalised); the coefficients are those of the recipe (R), identified with the note's by Theorem 226 (formalised, see below).
- **Verdict:** matches, soft form (κ* not explicit).

## v213 Lemma P251

- **Lean:** `MockTheta.V213.P251.lemmaP251`, `lean/MockTheta/LemmaP251.lean`; status proved. (Reviewed 18 Dec 2026, commit `696943b`.)
- **Statement:** For 0 < w₀ < 1, L = −½log(1 − w₀), s = w₀e^L, y₀ = w₀/(1 − w₀) and every J: g_s(t) = e^{(L² + Li₂(w₀))/(2t)}(1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}(Σ_{j<J} c_j(y₀)t^j + ε), |ε| ≤ Ct^J for 0 < t ≤ 1.
- **Scope:** Parametrised by w₀ ∈ (0, 1) (s = w₀e^L, equivalent to w₀² = s²(1 − w₀)), which covers every s > 0, broader than the text's 0 < s ≤ 1; the O for 0 < t ≤ 1 with one constant. c_j the recipe (R).
- **Verdict:** matches (broader).

## v213 Lemma P252

- **Lean:** `MockTheta.V213.P252.lemmaP252_half` ("b, the case A = ½, B = ¼", `LemmaP252f.lean`), and now the whole `MockTheta.Z5.lemmaP252` (`Z5P252.lean`); status proved.
- **Statement:** (b) for A = ½, B = ¼ only: for 0 < w₀ < 1, s = w₀e^L, y = (1 − w₀)/w₀: g_s(h/2) = e^{Ψ*/h}·K·(Σ_{j<J} a_j(½, ¼; y)h^j + ε), |ε| ≤ Ch^J for 0 < h ≤ h₀.
- **Scope:** The constant is kept as K = e^{g(0)}/√D (nonzero), not in the closed form X^B(X + A(1 − X))^{−1/2}; that it agrees with the constant of Lemma P251 is not needed, because Theorem 226 compares the coefficients after dividing by the leading term (the proof of Theorem 226 in Lean uses holomorphy, see there). At the first review only the case needed for Theorem 226 was formalised; general A, B, the closed constant and (a) are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (a) for every real A, B, s > 0, h > 0, m ≥ 0; (b) for s > 0, A ≥ 0 (s < 1 if A = 0), real B: the root X ∈ (0, 1) of 1 − X = sX^A exists and is unique, and for every J, F_s(e^{−h}) = e^{Ψ(μ\*)/h}X^B(X + A(1 − X))^{−1/2}(Σ_{j<J}a_j(A, B; y)h^j + O(h^J)), with the constant now in the closed form of the addendum.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((b) at A = ½, B = ¼)").

## v213 Lemma P254

- **Lean:** `MockTheta.V213.lemmaP254`, `lean/MockTheta/RecipeS.lean`; status proved. (Reviewed 18 Dec 2026, commit `e5a33da`.)
- **Statement:** a_j(1 − A, ½ − B; −1 − y) = (−1)^j·a_j(A, B; y) for all A, B, y and every j.
- **Scope:** The text assumes A + y ≠ 0; at A + y = 0 both sides are values of the formula with x/0 = 0, so the statement there is a convention, harmless.
- **Verdict:** matches.

## v213 Theorem 226

- **Lean:** `MockTheta.V213.theorem226`, `lean/MockTheta/Theorem226.lean`; status proved. (Reviewed 18 Dec 2026, commit `042db20`.)
- **Statement:** c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀) for every j and every y₀ ≠ 0, −2.
- **Scope:** The text: as rational functions; here as functions on ℂ ∖ {0, −2}, which is the same identity (both sides are rational with poles only there). The continuation is by the identity theorem instead of rational functions. "In particular a_j = α_j, b_j = β_j" is Corollary 75.
- **Verdict:** matches.

## v213 Corollary 75

- **Lean:** `MockTheta.V213.corollary75_a`, `corollary75_b`, `corollary75_c`, `corollary75_b_soft`, `corollary75` (`Corollary75.lean`, `Corollary75Soft.lean`, `Theorem226.lean`), and now `corollary75_b_explicit` ("b, for Theorems 224 and 225", `Corollary75X.lean`) and the whole `MockTheta.Z4.corollary75_whole` (`Z4C75.lean`); status proved.
- **Statement:** (a) a_j = α_j and b_j = β_j for every j (`aP = alphaN`, `bP = betaN`), with α_j = 2^j a_j(½, ¼; (√5 − 1)/2), β_j = 2^j a_j(½, ¼; e^{−2πi/3}); (b) Theorems 197, 198 of v190, Theorem 221 and Corollary 73 of v210 (without hypotheses) restated with the series of the note, and Theorems 222, 223 of v211 in their soft forms; (c) Corollary 50 of v190 with α_j, β_j.
- **Scope:** α_j, β_j in the form of v213's notation paragraph (through the recipe (S)), not as the output of `psi_star/v45/formal.py`; the identity of the two is what v213 asserts in that paragraph and was checked numerically there. (b) for Theorems 224, 225 of v212 was not formalised at the first review; it is now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (b) now includes Theorems 224, 225 of v212 with the series M and W, and the "in particular" of Theorem 225, |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{⌊√n/4⌋}(n)| ≤ Ce^{0.994√n}; (a), (c) as before.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((b) without v212)").

## v213 Corollary 76

- **Lean:** `MockTheta.V213.corollary76_fields` (part "the fields of α_j and β_j"), `MockTheta.V213.corollary76_full`, `MockTheta.V213.corollary76` (part "the two identities"), `lean/MockTheta/Corollary76.lean`, `lean/MockTheta/Theorem226.lean`; status proved. (Reviewed 18 Dec 2026, commit `46fb8f9`, `042db20`.)
- **Statement:** a_j(½, ¼; −1 − y) = (−1)^j a_j(½, ¼; y); c_j(−y₀/(1 + y₀)) = (−1)^j c_j(y₀) for y₀ ≠ 0, −1, −2; α_j = a_j ∈ ℚ for even j and ∈ ℚ·√5 for odd j, β_j = b_j ∈ ℚ for even j and ∈ ℚ·i√3 for odd j.
- **Scope:** The poles of the second identity left out (the text states it without exceptions, as rational functions). The fields by conjugate pairs (c + er, c − er) instead of Galois conjugation, the same argument.
- **Verdict:** matches.

## v215 Lemma P256

- **Lean:** `MockTheta.V215.lemmaP256_a` (part "a"), `MockTheta.V215.lemmaP256_b` (part "b"), `MockTheta.V215.lemmaP256_c` (part "c"), `MockTheta.V215.lemmaP256_d` (part "d"), `lean/MockTheta/LemmaP256.lean`; status proved since commit `149e506`. (Reviewed 18 Dec 2026, commit `ff90008`.)
- **Statement:** (a) i^{m(m+1)/2} = z^{3m} (m even), z^{m+1} (m odd), z = e^{iπ/4}; (b) 𝒪(ie^{−τ}) = ½[zG_z + G_{z³} − zG_{−z} + G_{−z³}](τ), Re τ > 0; (c) the integral representation of G_c, |c| = 1, and the shifted form; (d) the conjugation identities.
- **Scope:** In (c) the second form is stated as the identity of the integrands under ũ = u + iτ/2 (dũ = du), which gives the text's integral over ℝ + iτ/2. All four parts are formalised; status proved since commit `149e506` (before, partial for want of a whole tag).
- **Verdict:** matches.

## v216 Lemma P261

- **Lean:** `MockTheta.V216.lemmaP261_a` (part "a"), `MockTheta.V216.lemmaP261_b` (part "b"), `MockTheta.V216.lemmaP261_c` (part "c"), `MockTheta.V216.lemmaP261_d` (part "d"), `lean/MockTheta/LemmaP261.lean`; status proved since commit `149e506`. (Reviewed 18 Dec 2026, commit `ff90008`.)
- **Statement:** (a) order 3: ω^{m(m+1)/2} = Σ_k a_kω^{km} and 𝒪(ωe^{−τ}) = Σ_k a_kG^{ω²}_{ω^k}(τ); (b) order 6: the expansion of ζ^{m(m+1)/2}, ζ = e^{iπ/3} = −ω², and 𝒪(ζe^{−τ}) = ½(1 − i)Σa′_kG^ω_{−iω^k} + ½(1 + i)Σa′_kG^ω_{iω^k}; (c) the integral representation of G^ξ_c for a root of unity ξ and |c| = 1; (d) the conjugations.
- **Scope:** (c) for every root of unity ξ (the proof works for |ξ| ≤ 1), the second form as in Lemma P256 (c); (d) for every ζ (the text: ζ = e^{iπ/3}). All four parts formalised; status proved since commit `149e506`.
- **Verdict:** matches.

## v221 Lemma P280

- **Lean:** `MockTheta.V221.lemmaP280`, `lean/MockTheta/LemmaP280.lean`; status proved. (Reviewed 18 Dec 2026, commit `8614be9`.)
- **Statement:** For Re τ > 0, θ₄(ζe^{−τ}) = (π/τ)^{1/2}Σ_j â_je^{−π²j²/(9τ)}, â₀ = −i/√3, |â_j| ≤ 1; for |σ| ≤ √15 and 0 < t ≤ 1/30 the rest after â₀ is at most 3e^{−π²/(144t)}; Σ_{k<6}(−1)^kω^{k²} = 0.
- **Scope:** t₀ = 1/30 explicit (the text: some t₀). "θ₄ is exponentially small at the third roots" is formalised only as the vanishing mean value, as the scope says.
- **Verdict:** matches.

## v224 Lemma P284

- **Lean:** `MockTheta.V224.lemmaP284_a` ("a"), `lemmaP284_c` ("c", `LemmaP284.lean`), and now `lemmaP284_b` ("b", `Z2V224.lean`); status proved.
- **Statement:** (a) the term identity (1/q)^{m(m+1)/2}/(q^{−2}; q^{−2})_m = (−1)^m q^{m(m+1)/2}/(q²; q²)_m, for q ≠ 0 with (q²; q²)_m ≠ 0; (c) G(−1; −q) and 𝒪(−q) as combinations of G(±i; q).
- **Scope:** (c) as functions on |q| < 1 (the text: as power series), equivalent. (b), the partition interpretation, was not formalised at the first review; it is now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (b) g(n) = E(n) − O(n), with g(n) the coefficient of qⁿ in G(−1; q) and E, O counting the partitions into parts alternating in parity, smallest part odd, with an even and an odd number of parts.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((a), (c))").

## v231 Theorem 242

- **Lean:** `MockTheta.V231.theorem242`, `lean/MockTheta/Theorem242.lean`; status proved. (Reviewed 18 Dec 2026, commit `18f79be`.)
- **Statement:** For even m there are t₀ > 0 and C such that for every h coprime to m, |z| = 1 and 0 < t ≤ t₀: |F(z; ζe^{−t}) − Σ_{n<m/2} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n| ≤ C·t.
- **Scope:** Word for word; t₀, C chosen before h (the text: depending on m only, which is the same since only h mod m matters).
- **Verdict:** matches.

## v212 Theorem 224

- **Lean:** `MockTheta.V211.theorem224`, `lean/MockTheta/Theorem224.lean`; status proved. (Reviewed 20 Dec 2026, commit `dcd59b6`; earlier review of 18 Dec, commit `0227d2a`, was of the weaker form with exponent 0.994 in `Theorem225.lean`.)
- **Statement:** there are C, N with |W*(n) − W_{J′(n)}(n)| ≤ C·n³·e^{0.9√V√n} for n ≥ N, J′(n) = ⌊√n/4⌋.
- **Scope:** the text's exponent 0.9·√V = 0.9067 and its cut ⌊√n/4⌋ (= ⌊κ/t_n⌋ with κ = √V/8); the text's power n^C is n³ here. W*, W_J and b_j as in Theorem 222 (circle-integral form of B_j). The Morse map is the certified one of `MinusMorseY.lean` (ρ = 0.244, κ₁ ≥ 0.1142) in place of the computer-assisted Lemma P248, which the text cites. C, N not explicit (nor in the text).
- **Verdict:** matches.

## v212 Theorem 225

- **Lean:** `MockTheta.V211.theorem225`, `lean/MockTheta/Theorem225.lean`; status proved. (Reviewed 18 Dec 2026, commit `0227d2a`.)
- **Statement:** |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{0.994√n} for n ≥ N, with J(n) = ⌊0.26(4n/V)^{1/2}⌋ and J′(n) = ⌊√n/4⌋.
- **Scope:** the cuts are the text's (J(n) is the text's own definition; its ⌊0.5162√n⌋ is the rounded form, as the text says); the exponent 0.994 as in the text. The two series in circle-integral form (the text writes the Bessel form; they agree by Lemma P194 (a) of v190, not formalised); the coefficients those of the recipe (R), equal to α_j, β_j of the note by Theorem 226 (formalised, reviewed 18 Dec). Proof: `corollary73_a_final` and `wstar_cut`, so no hypotheses.
- **Verdict:** matches.

## v239 Lemma P321

- **Lean:** `MockTheta.V239.criterion`, `lean/MockTheta/IrrCriterion.lean` (part (c)); `MockTheta.V239.cyc_pow_dvd_Ap_Bp`, `lean/MockTheta/IrrPade.lean` (part (a) at δ = 1, a = 0); `MockTheta.V239.cyc_pow_dvd_A2_B2`, `lean/MockTheta/IrrPade2.lean` (part (a) at δ = 2, a = 0); `MockTheta.V239.cyc_pow_dvd_AA_BA`, `lean/MockTheta/IrrPadeA.lean` (part (a) at δ = 2, a = −q^s); `MockTheta.V239.abs_logb_cyc_prod_le`, `lean/MockTheta/IrrLemmas239.lean` (part (b), commit `e92aa5f`). (Part (c) reviewed 20 Dec 2026 at commit `b18afa8`; part (a) at δ = 1 at commit `e56e285`, at δ = 2, a = 0 at commit `b0e06dd`, at a = −q^s at commit `36af2ee`.)
- **Statement:** (c) if a_M → ∞, a_{M+1} ≤ (1 + ε)a_M eventually for every ε > 0, (P_M, Q_M) ∈ ℤ² with 𝓛_M = Q_Mξ − P_M ≠ 0 eventually, |Q_M| ≤ e^{(α+ε)a_M} and e^{−(β+ε)a_M} ≤ |𝓛_M| ≤ e^{−(β−ε)a_M} eventually for every ε > 0, with α ≥ 0, β > 0, then ξ is irrational and μ(ξ) ≤ 1 + α/β, where μ(ξ) ≤ m means: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all p and all large q. (a) For d ≥ 1 and N ≤ min(⌊k/d⌋, ⌊(M+1)/d⌋ + ⌊M/d⌋), Φ_d^N divides B_{M,k} = Q_M(z_k)V_k and A_{M,k} = W_kP_M(z_k) − Q_M(z_k)U_k in ℤ[X], with W, U, V by the recursion of §2 at δ = 1 (W_{i+1} = X^{i+2}W_i, U_{i+1} = W_i − (1 − X^{i+1})U_i, V_{i+1} = −(1 − X^{i+1})V_i), z_k = X^{k+1}, and Q_M, P_M the Padé pair of Lemma P320 at a = 0, Q = X. At δ = 2: for odd d and N ≤ min(⌊(2k + d − 1)/(2d)⌋, ⌊(M+1)/d⌋ + ⌊M/d⌋), Φ_d^N divides B_{M,k} and A_{M,k} built the same way with Q = X², z_i = X^{2i+1} (W_{i+1} = X^{2i+3}W_i, U_{i+1} = W_i − (1 − X^{2i+1})U_i, V_{i+1} = −(1 − X^{2i+1})V_i). (b) for every natural b ≥ 2 and g = ∏_{d∈S} Φ_d^{n_d} (S finite): |log_b |g(b)| − deg g| ≤ C_b Σ n_d, with C_b = Σ_{m≥1} |log_b(1 − b^{−m})| (the m = 0 term of the Lean tsum is log_b 0 = 0; its summability is proved, `summable_log_one_sub`). At a = −q^s (s ≥ 2): the same divisibility for odd d, with b = −X^{s−2} and W_{i+1} = (b − z_{i+1})W_i, the recursion of §2 for a = −q^s.
- **Scope:** (c): the text's limit hypotheses written as eventual bounds for each ε (equivalent, since α ≥ 0 makes log max(1, |q_M|) and log|q_M| interchangeable in the bound); only the upper half of a_M/a_{M−1} → 1 is assumed, so the Lean statement is slightly stronger. (a): only a = 0, at δ = 1 (Euler's product), where ν_d(k) = ⌊k/d⌋, and at δ = 2 (σ*), where ⌊(2k + d − 1)/(2d)⌋ = ⌊k/d + ½⌋ = ν_d(k) for odd d (2k + d is odd, so never a multiple of 2d) and equals #{0 ≤ i < k : d | 2i + 1}; divisibility by Φ_d^N for every N ≤ N_d is the same as by Φ_d^{N_d}. At a = −q^s the Lean statement allows every s ≥ 2 (v239: s ≥ 3). (b) as in v239.
- **Verdict:** matches (parts (b), (c), and (a) in all three cases δ = 1, a = 0; δ = 2, a = 0; δ = 2, a = −q^s).

## v239 Lemma P322

- **Lean:** `MockTheta.V239.natDegree_pA_le`, `lean/MockTheta/IrrMaassDegree.lean` (part (a)); `MockTheta.V239.g0_dvd_AA_BA`, `lean/MockTheta/IrrMaassWindow.lean` (part (b), divisibility); `MockTheta.V239.isCoprime_g0_gM2`, `lean/MockTheta/IrrMaass.lean` (part (b), coprimality). (Reviewed 20 Dec 2026, commit `36af2ee`; the coprimality at commit `e92aa5f`.)
- **Statement:** (a) at Q = X², a = −X^s, s ≥ 3, 0 ≤ m ≤ M: deg p_m ≤ 4M² + 2(s − 1)M − m(m + s − 1). (b) for s ∈ {3, 4}: g_M^{(0)} = ∏_{1≤p≤M, p ≡ s (mod 2)} Φ_{2p}^{n₀(p)}, n₀(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 2), divides A_{M,M} and B_{M,M} in ℤ[X]; and g_M^{(0)} is coprime over ℚ to gM2(M, M) = ∏_{d ≤ M odd} Φ_d^{min(ν_d(M), 2⌊M/d⌋)}.
- **Scope:** (a): the degree bound on p_m, for every s ≥ 3 (v239: s ∈ {3, 4}); the consequence deg B_{M,M}, deg A_{M,M} ≤ D_s(M) is used in the assembly of Theorem 254, not stated separately; the proof differs from v239's (q-adic divisibility plus a mirror symmetry). (b): the divisibility of A_{M,M} and B_{M,M}, which is what Theorem 254 uses; that g_M^{(0)} divides every e_j and p_m is not stated. The coprimality is stated for the odd divisor gM2(M, M) that the Lean proof of Theorem 254 uses, which runs over d ≤ M with exponent min(ν_d(M), 2⌊M/d⌋), a divisor of v239's g_M^{(1)} (d ≤ 2M + 1, exponent min(ν_d, ⌊(M+1)/d⌋ + ⌊M/d⌋)); for coprimality this makes no difference (all indices odd against all even), and the degrees differ by O(M), which does not change the exponent. g_M^{(0)} is v239's: odd r ≤ M for s = 3, even e with 2 ≤ e ≤ M for s = 4, and ⌊2M/p⌋ − 2 truncated at 0 changes nothing inside the max.
- **Verdict:** matches ((a), and in (b) the divisibility of A_{M,M}, B_{M,M} and the coprimality).

## v239 Theorem 254

- **Lean:** `MockTheta.V239.theorem254`, `lean/MockTheta/IrrMaass.lean`. (Reviewed 20 Dec 2026, commit `36af2ee`.)
- **Statement:** for every integer b ≥ 2, W₂(1/b) and L(1/b) are irrational and μ ≤ 54π²/(21π² − 134) for both, where W₂(q) = Σ_{n≥1} (−1; q²)_n (−q)ⁿ/(q; q²)_n and L(q) = Σ_{n≥1} (q²; q²)_{n−1} qⁿ/(−q²; q²)_n (`W2s`, `Ls` in `IrrMaassDefs.lean`, real tsums), and μ(ξ) ≤ m in the sense of `IrrExpLe`.
- **Scope:** as in v239: b ≥ 2 (v243's negative bases are not included here), the definitions of v206 as quoted in v239 §1, and the bound of v239 (v240 later lowers it to 6.5585…, not formalised). (The docstring first printed the value as 3.5807…; corrected to 7.2747… at commit `8307996`.)
- **Verdict:** matches.

## v239 Theorem 252

- **Lean:** `MockTheta.V239.theorem252`, `lean/MockTheta/IrrSigma.lean`. (Reviewed 20 Dec 2026, commit `b0e06dd`.)
- **Statement:** for every integer b with |b| ≥ 2, σ*(1/b) is irrational and μ(σ*(1/b)) ≤ 1025π²/(525π² − 1622), where σ*(q) = 2 Σ_{n≥1} (−1)ⁿ q^{n²}/(q; q²)_n (`sigmaStar` in `IrrSigmaSeries.lean`, a real tsum with (q; q²)_n = ∏_{i<n}(1 − q^{2i+1})), and μ(ξ) ≤ m in the sense of `IrrExpLe`: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all integers p and all large natural q.
- **Scope:** v239 states the theorem for b ≥ 2; the negative bases b ≤ −2 are added by v243 (Theorem 261 (f)). The Lean statement covers both, so it is the v239 statement together with its v243 extension. The definition of σ* is that of v239 §1 (and v101); since the conclusion includes irrationality, a non-summable tsum (value 0) could not satisfy it, so the statement is not vacuous.
- **Verdict:** matches (with the extension of v243).

## v239 Theorem 253

- **Lean:** `MockTheta.V239.theorem253`, `lean/MockTheta/IrrEuler.lean`. (Reviewed 20 Dec 2026 at commit `e56e285` for b ≥ 2; updated at commit `d22ee11`, now for every integer b with |b| ≥ 2.)
- **Statement:** for every integer b with |b| ≥ 2 there is a real ξ_E that is the limit of the partial products ∏_{n<N}(1 − b^{−(n+1)}), is irrational, and satisfies μ(ξ_E) ≤ 41π²/(21π² − 30), with μ(ξ) ≤ m in the sense of `IrrExpLe`: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all integers p and all large natural q.
- **Scope:** v239 states the theorem for b ≥ 2; the negative bases b ≤ −2 are added by v243 (Theorem 261 (f)), and the Hexagon paper states both signs. The Lean statement covers both, so it is the v239 statement together with its v243 extension. The value (1/b; 1/b)_∞ is given as the limit of the partial products. Only the standard axioms (propext, Classical.choice, Quot.sound).
- **Verdict:** matches (with the extension of v243).

## v239 Lemma P320

- **Lean:** `MockTheta.V239.Gser_func`, `lean/MockTheta/IrrLemmas239.lean` (part (a)); `MockTheta.V239.Sc_eq`, `lean/MockTheta/IrrQBin.lean` (part (b) at a = 0); `MockTheta.V239.rA_eq`, `lean/MockTheta/IrrPadeA.lean` (part (b) for general a). (`Sc_eq` reviewed 20 Dec 2026 at commit `b18afa8`; `rA_eq` at commit `36af2ee`; `Gser_func` at commit `e92aa5f`.)
- **Statement:** `Gser_func`: over any field K with Q ≠ 0 and 1 − aQ^i ≠ 0 for all i, the formal power series G_a(z; Q) = Σ (Q; Q)_n/(a; Q)_n zⁿ satisfies (1 − z)G_a(z; Q) = (1 − a/Q) + (a/Q − Qz)G_a(Qz; Q). `Sc_eq`: in every commutative ring, with e_j = (−1)^j x^{C(j,2)} [M; j]_x (x^{M+2−j}; x)_j, the coefficient Σ_{j≤M} e_j (x; x)_{m−j} of z^m in Q_M(z)G_0(z; x) is 0 for M < m ≤ 2M and equals x^{M(M+1)}(x; x)_{m−M}(x^{m−2M}; x)_M for m ≥ 2M + 1. `rA_eq`: in every commutative ring, for a = Qb and m ≥ M, Σ_{j≤M} ê_j (Q; Q)_{m−j} (aQ^M; Q)_{M−j} (aQ^{m−j}; Q)_j = (b; Q)_M · Sc_M(m), with ê_j the a = 0 coefficient above; the left side is (aQ^M; Q)_{m−M}·r_m, since e_j = ê_j (a; Q)_{2M−j}, c_n = (Q; Q)_n/(a; Q)_n and (a; Q)_{2M−j}(a; Q)_m/((a; Q)_{m−j}(a; Q)_M) = (aQ^M; Q)_{M−j}(aQ^{m−j}; Q)_j.
- **Scope:** with (b; Q)_M = Q^{−1}(Q − a)(a; Q)_{M−1} and (Q^{m−2M}; Q)_M = (Q; Q)_{m−M−1}/(Q; Q)_{m−2M−1} this is v239's r_m of (b), multiplied by (aQ^M; Q)_{m−M} so that it is a statement about polynomials (the division is made where it is used). The proof is by a q-difference equation in b, not by q-Pfaff–Saalschütz. Part (a) is stated over any field where the denominators do not vanish, which contains v239's setting ℚ(a, Q). The coefficients m ≤ M (which define P_M) need no statement of their own.
- **Verdict:** matches (parts (a) and (b)).

## v240 Lemma P323

- **Lean:** `MockTheta.V239.Hser_func` (part "a, the q-difference equation") and `rH_eq` (part "a"), `lean/MockTheta/IrrMockPade.lean`; `natDegree_AH_le` (part "b1, degrees"), `lean/MockTheta/IrrMockDegree.lean`; `irr_of_H` (part "b1"), `lean/MockTheta/IrrMockThm.lean`; `lemmaP323b` (part "b"), `lean/MockTheta/IrrMockThm255.lean`; `AH_BH_eq_zero_quasi` (part "b2"), `lean/MockTheta/IrrMockB2.lean`. (Reviewed 20 Dec 2026, commits `559d4e7`, `568951c`, `7ec699f`.)
- **Statement:** (a) over any commutative ring, (1 − z)H_u(z; Q) = 1 − uzH_u(Qz; Q) as formal power series, and for m > M the coefficient r_m = Σ_{j≤M} e_j (u; Q)_{m−j} of z^m in Q_M H_u is 0 for m ≤ 2M and u^M Q^{M²}(Q^{m−2M}; Q)_M (u; Q)_{m−M} for m ≥ 2M + 1, with e_j = (−1)^j Q^{C(j,2)}[M; j]_Q (uQ^{M+1−j}; Q)_j and p_m = Σ_{j≤m} e_j (u; Q)_{m−j} as in v240. (b) `lemmaP323b`, at Q = q², u₀ = ±q^{u_p}, z₀ = ±q^{z_p}, u_p, z_p ∈ {1, 2}, M ≥ 1: deg A_{M,M}, deg B_{M,M} ≤ D(M) = 5M² + (2u_p + 2z_p − 1)M; for every real x ∈ (0, ½], B ξ − A = W_M R_M(q^{2M}z₀) at q = x with |B| ≤ 4096(M + 1) and x^{E(M)}/64 ≤ |W_M R_M| ≤ 64x^{E(M)}, E(M) = 7M² + (2u_p + 3z_p + 1)M + z_p; and Φ_d^{⌊M/p⌋} divides A_{M,M} and B_{M,M} whenever d | 2p and Φ_d | (z₀; q²)_p. `AH_BH_eq_zero_quasi` is (b2) over any commutative ring (ε^N = 0, ε | Q^p − 1, ε | (z₀; Q)_p, u, z₀ units ⇒ A = B = 0 for N ≤ ⌊M/p⌋), of which the ℤ[q] statement is the case ℤ[q]/(Φ_d^N).
- **Scope:** W, U, V, A, B are those of v240 (W_{i+1} = u₀q^{2i}z₀W_i, U_{i+1} = W_i − (1 − q^{2i}z₀)U_i, V_{i+1} = −(1 − q^{2i}z₀)V_i). The sizes of (b1) are stated with explicit constants, uniformly in x ∈ (0, ½], which is stronger than O_b(M) and Θ_b(b^{−E}) at x = 1/b. `irr_of_H` is the assembly of the irrationality criterion for ξ = H_{u₀}(z₀; q²) with a given family of monic divisors; it is a consequence of (b1) and Lemma P321 (c) of v239, not a statement of the lemma, so its tag "b1" is generous but harmless (the part is carried by `lemmaP323b` and `natDegree_AH_le`).
- **Verdict:** matches ((a), (b1), (b2)).

## v240 Lemma P324

- **Lean:** `MockTheta.V239.g0s_dvd_eA` and `g0s_dvd_pA`, `lean/MockTheta/IrrMaassSharp.lean`. (Reviewed 20 Dec 2026, commit `bb0a23f`.)
- **Statement:** for s ∈ {3, 4}, the sharp window divisor g_M^{(0,♯)} = ∏_{1≤p≤M, p ≡ s (mod 2)} Φ_{2p}^{n₀^♯(p)}, n₀^♯(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 1), divides every e_j (j ≤ M) and every p_m (m ≤ M) of the Padé approximant at Q = X², a = −X^s, in ℤ[X].
- **Scope:** the divisor is v240's (odd r ≤ M for s = 3, even e with 2 ≤ e ≤ M for s = 4). The consequences "hence divides B_{M,M} and A_{M,M}" and "coprime to g_M^{(1)}" are not stated as separate declarations; they are immediate (B, A are combinations of the e_j, p_m with polynomial coefficients; even against odd cyclotomic indices) and are used inside the proof of Theorem 257.
- **Verdict:** matches.

## v240 Theorem 255

- **Lean:** `MockTheta.V239.theorem255`, `lean/MockTheta/IrrMockThm255.lean`. (Reviewed 20 Dec 2026, commit `7ec699f`.)
- **Statement:** for every integer b ≥ 2, the six values ψ(±1/b), φ(±1/b), ν(±1/b) are irrational with μ ≤ 3, where ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n, φ(q) = Σ_{n≥0} q^{n²}/(−q²; q²)_n, ν(q) = Σ_{n≥0} q^{n(n+1)}/(−q; q²)_{n+1} (`psi3`, `phi3`, `nu3` in `IrrMockDefs.lean`, real tsums), and μ in the sense of `IrrExpLe`.
- **Scope:** the definitions are those of v240 §1; b ≥ 2 as in v240 (the bases q = ±1/b are both covered, as the theorem states). Since irrationality is part of the conclusion, a non-summable tsum could not satisfy it.
- **Verdict:** matches.

## v240 Theorem 256

- **Lean:** `MockTheta.V239.theorem256`, `lean/MockTheta/IrrMockThm.lean`. (Reviewed 20 Dec 2026, commit `568951c`.)
- **Statement:** for every integer b ≥ 2, Ψ₃(1/b) = Σ_{k≥0} (−1)^k (b^{−k(3k+2)} + b^{−(k+1)(3k+1)}) (`Psi3`) is irrational and μ(Ψ₃(1/b)) ≤ 7/3.
- **Scope:** the first of v240's three forms of Ψ₃ is the definition; the other two are used in the proof. As in v240.
- **Verdict:** matches.

## v240 Theorem 257

- **Lean:** `MockTheta.V239.theorem257`, `lean/MockTheta/IrrMaassSharpThm.lean`. (Reviewed 20 Dec 2026, commit `bb0a23f`.)
- **Statement:** for every integer b ≥ 2, W₂(1/b) and L(1/b) (`W2s`, `Ls`, as in Theorem 254 of v239) are irrational with μ ≤ 18π²/(7(π² − 6)) = 6.5585….
- **Scope:** as in v240; the improvement 6.5038… of v243 (Theorem 261, κ ≠ 1) is not formalised.
- **Verdict:** matches.

## v243 Lemma P328

- **Lean:** `MockTheta.V239.lemmaP328a2` ("a2", `IrrV243.lean`), and now `crit243_P328a1`, `crit243_P328a1_int`, `crit243_P328a1_eis` ("a1", `IrrV243Crit.lean`), `MockTheta.V243.QF_Fser_sub_PF`, `rF_eq` ("b", `IrrV243Pade.lean`), `natDegree_AF_le` ("b1, degrees", `IrrV243Deg.lean`), `BF_Fs_sub_AF`, `WF_RF_bounds`, `norm_BF_le` ("b1, remainder", `IrrV243Real.lean`), `lemmaP328b2` ("b2", `IrrV243Opt.lean`), `fe243_P328c`, `fe243_P328c_coprime`, `fe243_P328c_complex` ("c", `IrrV243Eis.lean`); status proved.
- **Statement:** (a2) for every integer b with |b| ≥ 2 there is C > 0 with |log_{|b|}|Φ_d(b)| − φ(d)| ≤ C for every d ≥ 1.
- **Scope:** (a2) as in v243. At the first review (a1), (b), (b1), (b2) and (c) were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (a1) over any subring 𝒪 ⊆ ℂ whose nonzero elements have norm ≥ 1, with the bounds as "for every ε eventually", and for ℤ and ℤ[ω₃] (ξ′ = a₁/d₀ + (a₂/d₀)ξ real): ξ′ irrational with μ(ξ′) ≤ 1 + α/β. (b) the Padé remainder, r_m^{full} = 0 for M < m ≤ 2M and the closed form for m ≥ 2M + 1, over any commutative ring with the (c; Q)_n invertible. (b1) deg A_{M,k} ≤ δ(2M² + M(k − M)⁺ + C(k, 2) + 4M + 2k), which is D(κ)M² + O(M) at k = ⌊κM⌋ in both ranges of κ; B_{M,k}F_c − A_{M,k} = W_kR_M(Q^kz) for c = aQ; and at ‖Q‖ = r^δ, ‖a‖ = r^{δ−1}, ‖z‖ = r, 0 < r ≤ 1/2 (q = 1/b, units ε_c, ε_z): r^E/96 ≤ ‖W_kR_M(Q^kz)‖ ≤ 96r^E with E = (2δ − 1)M + δ(C(M, 2) + M²) + (δk + 1)(2M + 1) + (δ − 1)k = δ(3/2 + 2κ)M² + O(M), and ‖B_{M,k}‖ ≤ 576(M + 1). (b2) κ = 1 admissible, μ(1) = (7/2)/(1 + c₀), and the unique strict global minimum. (c) the two divisibilities, with the paper's coprimality hypothesis (`fe243_P328c_coprime`), and in a stronger form (`fe243_P328c`: only c ≠ 1 for P_M, and 3 ∤ d not needed).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches (part (a2))").

## v243 Theorem 261

- **Lean:** `MockTheta.V243.theorem261a`–`theorem261d` (`lean/MockTheta/IrrV243Thm261.lean`) and `theorem261e_abs` (`IrrV243MaassNeg.lean`) for the bounds; `kap243_thm261a`–`kap243_thm261e` (`IrrV243Kappa.lean`) for the optimisation over κ; the steps of (e) separately (`mk243_g_dvd`, `mk243_natDegree_BA_le`, `mk243_natDegree_AA_le`, `mk243_WA_RA_bounds`, `mk243_abs_BA_le`, `mk243_irr_of_GA`); `theorem256_neg` for the negative bases of (d). (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2:
  - (a) (1/b; 1/b)_∞ is irrational with μ ≤ 41π²/(21π² − 30);
  - (b) σ*(1/b) with μ ≤ 1025π²/(525π² − 1622);
  - (c) ψ, φ, ν at 1/b with μ ≤ 3;
  - (d) Ψ₃(1/b) with μ ≤ 7/3;
  - (e) W₂(1/b), L(1/b) with μ ≤ 4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3)).

  In each part, μ(κ) = E(κ)/β(κ) has its unique minimum over {κ > 0, β(κ) > 0} at κ* = 3/2, 3/2, 1, 1 and (−1 + √((35π² + 96)/(3(π² + 8))))/2 respectively, with the stated value there.
- **Scope:** E, D and C are defined as in v243. For C, the Lean side takes the closed forms the addendum derives: C₁(κ) = (3/π²)Σ_{m≥1} min(⌈m/2⌉⁻², κ²m⁻²) (`kap243_C1`, with `kap243_ceil m` = ⌈(m+1)/2⌉), C₂ = (2/π²)Σ x_m⁻², C = min(1, κ)²/3 in (c), and C₀ + C₂ with C₀ = 4/3 − 8/π² in (e). The step from the counts N_d to these series (the density of Σφ(d)) is the addendum's derivation; the Lean statement starts from the series. So the optimality statements are about the same functions μ(κ) as in v243. The irrationality bounds are proved for the constructions at κ*.
- **Verdict:** matches.

## v243 Theorem 262

- **Lean:** `MockTheta.V243.theorem262` (`lean/MockTheta/IrrV243Cor105.lean`), from `theorem262_f_ω` (`IrrV243Thm262.lean`) and `theorem262_χ_ρ` (`IrrV243Thm262Chi.lean`); the steps of the proof are tagged separately: Step 1 (`mtf_eq`, `mtω_eq`, `mtχ_eq`, `mtρ_eq`), the window divisors and their degrees for f, ω (`gF_dvd_apoch`, `gZp_dvd_apoch_w`, `gF_dvd_BF_AF`, `gZp_dvd_BF_AF`, `tendsto_gF`), the divisors and degrees for χ, ρ (`gχ_dvd_BA`, `gρ_dvd_BA`, `tendsto_gχ0`, …, `tendsto_gρ`). (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2, f(1/b), ω(1/b) are irrational with μ ≤ 3, and χ(1/b), ρ(1/b) are irrational with μ ≤ 168/53. The definitions `mtf`, `mtω`, `mtχ`, `mtρ` are v243's four series (`apoch c Q 0 n` = (c; Q)_n); μ in the sense of `IrrExpLe`.
- **Scope:** as in v243; b negative is included, so both ±1/b are covered. The steps:
  - Step 1 is proved for real |q| ≤ ½, where v243 states it for |q| < 1; that is all the theorem uses (q = 1/b).
  - The degree limits are those of v243 (1/24, 1/16, 1/12, 1/8, 5/48, 5/24 for χ, ρ; 1/6 for f).
  - One difference inside the proof: for χ the Lean side uses the approximant with k = M + 1 (`gχ_dvd_BA` divides B_{M,M+1}, A_{M,M+1}), where v243 writes B_{M,M}, A_{M,M}. This does not touch the statement: the exponent 168/53 comes out the same (`theorem262_χ_ρ`).
- **Verdict:** matches.

## v243 Corollary 105

- **Lean:** `MockTheta.V243.corollary105`, `lean/MockTheta/IrrV243Cor105.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2, all seven third-order mock theta functions f, φ, ψ, ν, ω, χ, ρ at 1/b are irrational, μ ≤ 3 for f, φ, ψ, ν, ω and μ ≤ 168/53 for χ, ρ (`phi3`, `psi3`, `nu3` as in the v240 Theorem 255 entry).
- **Scope:** as in v243. The comparison with Matala-aho–Väänänen in the addendum is a remark, not part of the statement.
- **Verdict:** matches.

## v249 Theorem 273

- **Lean:** `MockTheta.BlrRoots.theorem273`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every M ≥ 0, (a) Σ_{n<M} (q)_n(q^{n+1}h_n − q^{−n(n+1)}) = −(q)_M Σ_{j<M} q^{−j(j+1)}H_{M−1−j}(q^{−j}); (b) Σ_{n=1}^{M} (q)_{n−1}(qⁿh_n − q^{−n²}) = 1 − (q)_M Σ_{j≤M} q^{−j²}H_{M−j}(q^{−j}), with H the Rogers–Szegő polynomial (`blc_H`) and h_n = H_n(1).
- **Scope:** in every commutative ring with q·q⁻¹ = 1 (`qi`), which contains ℤ[q, q⁻¹]; (b) with the index shifted n ↦ n + 1. Broader than the addendum's ℤ[q, q⁻¹].
- **Verdict:** matches.

## v249 Corollary 113

- **Lean:** `MockTheta.BlrRoots.corollary113`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (i) for ζ in a field with 2 ≠ 0, ζ^N = 1, N ≥ 1 and every L ≥ N: F₁(ζ⁻¹) = −2P₁(ζ) and F₃(ζ⁻¹) = 2P₃(ζ), all four sums truncated at L, and the truncations do not depend on L ≥ N; (ii) in ℤ[q, q⁻¹], for every M ≤ L, (q)_M divides Σ_{n<L} (q)_n(q^{n+1}h_n − q^{−n(n+1)}) and Σ_{n=1}^{L} (q)_{n−1}(qⁿh_n − q^{−n²}) − 1.
- **Scope:** P₁ = −½Σ(ζ)_nζ^{n+1}h_n(ζ) and P₃ = ½(1 − Σ_{n≥1}(ζ)_{n−1}ζⁿh_n(ζ)) are v249's definitions (§1). ζ need not be primitive. The Habiro-ring form is stated, as the docstring says, through its defining congruences modulo every (q)_M. That is what "equality in the completion" means.
- **Verdict:** matches.

## v250 Lemma P338

- **Lean:** `MockTheta.BlrRoots.lemmaP338`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (1) S₁(0, M) = 1 − (q)_M and S₁(i, M) = (1 − qⁱ)q^{−2i}S₁(i − 1, M) − (q)_M q^{−i}[M; i] for i ≥ 1; (2) S₁(i, M) = (q)_i q^{−i(i+1)} − (q)_M R₁(i, M); (3) S₂(i, M) = qⁱS₁(i, M) + S₁(i − 1, M) = (q)_{i−1}q^{−i²} − (q)_M R₂(i, M) for i ≥ 1; S₁, S₂, R₁, R₂ as in v250.
- **Scope:** in every commutative ring with q·q⁻¹ = 1, and for every i (the addendum's 0 ≤ i ≤ M is not needed: S₁(i, M) = 0 for i ≥ M from [n; i] = 0, which also gives the addendum's convention S₁(M, M) = 0). Broader.
- **Verdict:** matches.

## v250 Theorem 274

- **Lean:** `MockTheta.BlrRoots.theorem274`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (1) the two expansions of Σ_{n<M} (q)_n q^{n+1}H_n(x) and Σ_{n=1}^{M} (q)_{n−1}qⁿH_n(x) with the remainders −(q)_M Σ R₁(i, M)xⁱ and −(q)_M(1 + Σ R₂(i, M)xⁱ), in every commutative ring with q·q⁻¹ = 1 and any x; (2) the two quotient identities in ℤ[T, T⁻¹].
- **Scope:** (1) for every M (the addendum has M ≥ 1; M = 0 is trivial), with the sums over 1 ≤ n, i ≤ M shifted by one; the congruence form "≡ … mod (q)_M" follows from the displayed equality. The specialisation x = 1 of part 2 of the addendum (recovering v249) is `theorem273`, `corollary113`.
- **Verdict:** matches.

## v250 Lemma P339

- **Lean:** `MockTheta.BlrRadial.lemmaP339`, `lean/MockTheta/BlrRadialP339.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for ζ a primitive m-th root of unity, Q = ζe^{−t}: (1) log|(Qⁿ; Q)_∞| ≤ −e^{−mnt}/(m²t) + (1_{m≥2}/c_m)·log(1/(1 − e^{−nt})) for n ≥ 1, t > 0, with c_m = 1 for m ≤ 4 and sin(2π/m) for m ≥ 5; (2) there is t₀ > 0 such that for 0 < t ≤ t₀ the three regimes A, B, C hold with the addendum's bounds and ranges (S₀(t) = (1/(mt))·log(1/(3m²t·log(1/t)))).
- **Scope:** as in v250; (Qⁿ; Q)_∞ is the convergent product `bld_pinf`. Regime C is stated for every natural n > S₀(t), without n ≥ 1; for small t, S₀(t) > 0, so this is the addendum's statement.
- **Verdict:** matches.

## v250 Theorem 275

- **Lean:** `MockTheta.BlrRadial.theorem275` (whole tag since `98a24e3`: the conjunction of the three parts) and `theorem275_1`, `theorem275_2`, `theorem275_3` (parts "1", "2", "3"), `lean/MockTheta/BlrRadialThm275.lean`; status proved. (Reviewed 21 Dec 2026, commits `665609a` and `98a24e3`.)
- **Statement:**
  - (1) for |Q| < 1, |x| ≤ 1: absolute convergence of G₁, G₃; the double sums and the forms with (Q)_∞ in front; G₃(x) = G₁(Qx) + xG₁(x); and for a ≥ 1 the row sums R_a^{(1)}, R_a^{(3)} as single sums and in closed form (the latter for Q ≠ 0).
  - (2) the radial limits at a primitive m-th root for |x| < 1, with both expressions of each limit.
  - (3) at x = 1: the limits 2F₁(ζ⁻¹) and 2F₃(ζ⁻¹); P₁, P₃ → −F₁(ζ⁻¹) = 2P₁^term(ζ) and F₃(ζ⁻¹) = 2P₃^term(ζ); and the two tails.
- **Scope:** as in v250.
  - In (3), P₁, P₃ are the analytic sums of the coefficient series of G₁(1; X), G₃(1; X) in ℤ⟦X⟧, shown to converge to −½G₁(1; Q) and ½(1 − G₃(1; Q)). They are identified with the cone sums `Nminus 3 1`, `Nminus 1 1` of Theorem 103 through `corollary58_b`. This is the addendum's P₁, P₃ (the series of negative coefficients of v201 Theorem 213).
  - The double sums are tsums over ℕ² with a − 1, b − 1 as indices. The proof avoids Euler's identity and the q-binomial theorem (a common recursion, `bld_S_eq_row`), which does not change the statement.
- **Verdict:** matches.

## v137 Lemma P109

- **Lean:** the coefficientwise and truncated parts as before (`kf_lemmaP109a`, `kf_lemmaP109b`, `kf_lemmaP109c`, `kf_lemmaP109d`, `K137T131.lean`), and now the forms with the infinite sums, `kf_lemmaP109a_sum`, `kf_lemmaP109c_sum`, `kf_lemmaP109d_sum` and the whole `kf_lemmaP109` (`lean/MockTheta/K137Series.lean`); status proved.
- **Definitions:** `kf_R`, `kf_S` are R_d = Σ Q^{2a²}[d; 2a]wᵃ and S_d = −Σ Q^{2a²−2a+1}[d; 2a−1]wᵃ; `kf_psi d` = 1/((Qw; Q)_{2d}(1 − z)). `kf_Fs Q j c` = Σ_{d≥0} Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z)) as an X-adic sum (`HasSum` of the terms `kf_Ft`), which is F_m/(1 − z) at (j, c) = (m, 2m + 1). `kf_Hs` is the same with S_d, H_m/(1 − z) at (m, 2m + 2).
- **Statement:** (a) the sums converge and their coefficient of zⁱ is K(i, m), resp. J(i, m), for every i (both vanish for i < −m, which is the addendum's Σ_{i≥−m}). (b) as before, with the index of (R) shifted by one. (c) Q·F_m − (1 + Q)F_{m+1} + F_{m+2} = wᵐ(Q − w)(1 − w) + Q^{2m+2}(F_m − H_m) and Q·H_m − (1 + Q)H_{m+1} + H_{m+2} = Q^{2m+3}(H_m − Q·F_{m+1}), all divided by 1 − z: the addendum's two relations rearranged (Q(1 − w/Q) = Q − w). (d) (A) F₁ = F₀ − H₀ − (1 − w), (B) H₁ = (1 + Q)H₀ − Q²F₀, divided by 1 − z.
- **Scope:** Laurent series in z over a field with Q ≠ 0; every relation divided by 1 − z, which is injective, so the relations for F_m, H_m themselves follow.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").

## v137 Lemma P110

- **Lean:** `kf_C1`, `kf_C2`, `kf_C3` (`K137P110.lean`), `kf_C4` and the whole `kf_lemmaP110` (`K139.lean`); status proved.
- **Definitions:** `kf_P Q ε δ M κ` = Σ_{a,d ≤ M} Q^E·[d + ε; 2a + ε]·[M + a + ε + δ; 2d + ε + δ] with E = 2(a² − ad + d²) + (ε − δ)a + (ε + 2δ − κ)d (`kf_E`), [n; k] = 0 outside 0 ≤ k ≤ n (`kf_gb`). The range a, d ≤ M contains every nonzero term (2a ≤ d and 2d ≤ M + a give d ≤ 2M/3), and for M < 0 only a = d = 0 remains, where the second binomial vanishes.
- **Statement:** (C1) for M ≥ −ε − δ, (C2), (C3) with the extra term [M + δ; δ], and (C4) for i ≥ 0, as in v137 §4.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); Lean has (C1) for all integers ε, broader than the addendum's ε ∈ {0, 1}.
- **Verdict:** matches.

## v137 Theorem 131

- **Lean:** `kf_thm131a`, `kf_thm131b`, `kf_thm131c`, `kf_thm131d_all`, `kf_thm131e` and the whole `kf_theorem131`, `lean/MockTheta/K137T131.lean`; status proved.
- **Definitions:** K(i, m) = `kf_P Q 0 0 (i + m) (2i)`, J(i, m) = P − L (`kf_J`, L with [d + 1; 2a]). `kf_seq` is the system of (b), and a, c, b, e are its components with the addendum's initial values (1, 0), (1, −Q²) and (0, 1), (−1, 1 + Q).
- **Statement:** (a) (A) for i ≠ −1, (B) for all i, (a) for i ≥ −m, (b) for all i: the addendum's ranges. (b) for i ≥ 0. (c) a_m = C_m, b_m = C_m − D_m, J(i, 0) = −v_i, the rank-two formula, and the minor K(0, 0)K(1, 1) − K(0, 1)K(1, 0) = 1. (d) K(i, m)(Q) = K(m, i)(Q⁻¹) and the symmetric form. (e).
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); "rank exactly 2" is the formula with the nonzero minor (no `Matrix.rank`), which is what the addendum proves.
- **Verdict:** matches.

## v138 Lemma P111

- **Lean:** the coefficientwise and truncated parts as before (`K138.lean`), and now `kf_lemmaP111a_sum`, `kf_lemmaP111b_sum`, `kf_lemmaP111d_sum` and the whole `kf_lemmaP111` (`lean/MockTheta/K137Series.lean`); status proved.
- **Definitions:** ℱ_m/(1 − z), ℋ_m/(1 − z) are the X-adic sums `kf_Fs (m + 1) (2m + 2)`, `kf_Hs (m + 1) (2m + 3)`. `kf_TO` is T_d with the four terms c₁Q^{2d}R_d, c₂wQ^{4d}R_d, c₃Q^{3d}S_d, c₄wQ^{5d}S_d, and `kf_GO e` is G_{e+1} (index shifted by one).
- **Statement:** (a) the sums converge, with coefficients K°(i, m), J°(i, m) for all i. (b) Qℱ_m − (1 + Q)ℱ_{m+1} + ℱ_{m+2} = w^{m+1}(Q − w)(1 − w) + Q^{2m+3}(ℱ_m − ℋ_m) and Qℋ_m − (1 + Q)ℋ_{m+1} + ℋ_{m+2} = Q^{2m+4}(ℋ_m − Qℱ_{m+1}), divided by 1 − z. This is the addendum's system rearranged: ℋ_{m+2} = (1 + Q)ℋ_{m+1} − Q(1 − Q^{2m+3})ℋ_m − Q^{2m+5}ℱ_{m+1} gives Q^{2m+4}ℋ_m − Q^{2m+5}ℱ_{m+1} on the right. The formal statement has the right exponent 2m + 4; The docstring of `kf_lemmaP111b_sum` said Q^{2m+5}(ℋ_m − Q·ℱ_{m+1}), a slip; corrected in `9c24260` at my request. (c) T_{d+1} = G_{d+2} − G_{d+1} for all c₃, c₄. (d) (A°) and (B°) for the infinite sums, with ℱ₀, ℱ₁, ℋ₀, ℋ₁ as `kf_Fs 1 2`, `kf_Fs 2 4`, `kf_Hs 1 3`, `kf_Hs 2 5`; the right sides as in the addendum.
- **Scope:** Laurent series in z over a field with Q ≠ 0; all divided by 1 − z.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part"); the docstring exponent is corrected (`9c24260`).

## v138 Theorem 132

- **Lean:** `kf_thm132a` to `kf_thm132d` and the whole `kf_theorem132`, `lean/MockTheta/K138.lean`; status proved.
- **Definitions:** K°(i, m) = `kf_P Q 0 0 (i + m + 1) (2i + 1)`, J° = `kf_J` at the same indices. `kf_seqO` has the recurrences of (b) (Q^{2m+2}, Q^{2m+3}, Q^{2m+6}), and A, c°, B, e° have the initial values (1, 1 + Q − Q²), (0, 1 + Q − Q⁴) and (0, −1), (1, −1 − Q²).
- **Statement:** (a) with (A°), (B°) for i ≠ −1, −2, (a°) for i ≥ −m − 1, (b°) for all i. (b) for i ≥ 0. (c) the four values, the determinant 1, A_m = V₁K°(0, m) − V₀K°(1, m), B_m = K°(1, m) − U₁K°(0, m). (d) the reflection.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); rank as in Theorem 131.
- **Verdict:** matches.

## v139 Lemma P112

- **Lean:** the three coefficientwise parts as before (`K139.lean`) and now the whole `kf_lemmaP112_whole` (`lean/MockTheta/K137Series.lean`); status proved.
- **Statement:** ℋ₋₁/(1 − z) = `kf_Hs Q 0 1` = Σ_{d≥0} Q^dS_d/((Qw; Q)_{2d}(1 − z)) converges, its coefficient of z^N is J°(N, −1), which vanishes for N < 0 (the addendum's Σ_{i≥0}); ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w), divided by 1 − z; and J°(i, −1) = J°(i, 0) + Q·U_i for i ≥ 0.
- **Scope:** over a field `K` with Q ≠ 0 (the addendum: Laurent polynomials in Q, the case K = ℚ(Q)); added hypothesis Q ≠ 1, used in the proof as in the addendum's (division by Q(1 − Q)). An identity for all Q ∉ {0, 1} in every field gives the identity of Laurent polynomials.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").

## v139 Theorem 133

- **Lean:** `kf_thm133a`, `kf_thm133b`, `kf_thm133c` and the whole `kf_theorem133`, `lean/MockTheta/K139.lean`; status proved.
- **Definitions:** g_m = Q^{−m−2}(c_m − c_{m+1}) and h_m likewise (`kf_g`, `kf_h`). g°₀ = 1, h°₀ = 0 and g°_{m+1} = Q^{−m−3}(c°_m − c°_{m+1}) (`kf_go`, `kf_ho`), as in v139.
- **Statement:** (a) (E) and (O) for all integers i, with J°(i, m − 1) = J_{i+m,2i+1}, also at m = 0. (b) for i ≥ 0, with (O₀). (c) the minors at i, m ∈ {0, 1}: P_{0,0}P_{2,2} − P_{1,0}P_{1,2} = Q² (even κ) and P_{0,1}P_{2,3} − P_{1,1}P_{1,3} = 1 (odd κ), for P = P^{(1,0)}. These are the entries (i, m) of the two arrays.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); added hypothesis Q ≠ 1 (through Lemma P112), harmless as above.
- **Verdict:** matches.

## v139 Theorem 134

- **Lean:** `kf_thm134a`, `kf_thm134b`, `kf_thm134c` and the whole `kf_theorem134`, `lean/MockTheta/K139.lean`; status proved.
- **Definitions:** G_n, H_n, G°_n, H°_n are `kf_G`, `kf_H`, `kf_Go`, `kf_Ho` at n′ = n + 1. Checked: Q^{−n−3} = Q^{−n′−2}, g_{n+2} − g_{n+1} = g_{n′+1} − g_{n′}, a_{n+2} = a_{n′+1}; and for the odd case Q^{−n−2} = Q^{−n′−1}, A_{n+1} = A_{n′}.
- **Statement:** (a) (★) for all κ and M ≥ 0. (b) for i ≥ 0, n′ ≥ 0. (c) the minors Q⁴ − Q² − Q and −Q at the right entries.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); Q ≠ 1 for odd κ, through Theorem 133 (b).
- **Verdict:** matches.

## v142 Lemma P114

- **Lean:** `kf_lemmaP114a` to `kf_lemmaP114f` (with `kf_R1` for (c)) and the whole `kf_lemmaP114`, `lean/MockTheta/K142P114.lean`; status proved.
- **Definitions:** Y_L(u, v) = Σᶠ_k Q^{20k²+uk}[L; v − 5k] (`kf_Y`, a finite sum) and X_L(r, s) as in §1 (`kf_X`, with integer division, so it is defined for all L, r, s).
- **Statement:** (a) to (f) as in v142 §1. Where the addendum defines X_L(r, s) only for L ≡ r − s mod 2, that congruence is an explicit hypothesis: in (b) for X_L(−r, −s) and X_L(0, s), in (c), (e), (f), and in (d) for X₀(r, s) = δ_{rs}. The other claims are stated without it, which is broader.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`).
- **Verdict:** matches.

## v142 Theorem 137

- **Lean:** `kf_thm137a`, `kf_thm137b`, `kf_thm137d` (`lean/MockTheta/K142T137.lean`) and now `kf_thm137c` (`K142T137c.lean`); status proved.
- **Definitions:** `kf_rho` is ρ₁, …, ρ₄ = 1, 3, 2, 4. `kf_eta` is the table of η_{ℓ,j} of v142 §0, entry by entry. `kf_gab Q ℓ s` is the table (g, α, β) of Theorem 136 (b), which I checked row by row against v141, with n′ = n + 1 for G, H, G°, H°: for example ℓ = 4, s = 2n + 3 gives s/2 = n′ and g = n² + 4n + 6 = n′² + 2n′ + 3, and ℓ = 3, s = 2n + 1 (n ≥ 0) gives G°_n = `kf_Go (s/2 + 1)`. `kf_coef` is coef_{ℓ,j}(s): α, β in the column "even κ" (s + ℓ odd), α + (1 + Q)β, β in the column "odd κ" (s + ℓ even), 0 outside.
- **Statement:** (a), (b), (d) as before. (c) for ℓ, j = 1, …, 4 and every s ≥ 0, (−1)ˢQ^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j) when s ≡ ℓ − ρ_j mod 2, and 0 otherwise. The condition s ≡ ℓ − ρ_j is the column of j (ρ_j odd for j = 1, 2), and on it the exponent is an integer, so the integer division in Lean is exact.
- **Scope:** over a field `K` with Q ≠ 0 (the addendum: Laurent polynomials in Q). The vanishing outside the column is added (true by the definition of coef).
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part (a, b, d)").

## v142 Corollary 18

- **Lean:** `kf_cor18`, `lean/MockTheta/K142T137.lean`; status proved.
- **Statement:** both first-order relations for i, m ≥ 0, with Q^{2m+1} (even) and Q^{2m+2} (odd).
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`).
- **Verdict:** matches.

## v154 Lemma P145

- **Lean:** `lemmaP145`, `lean/MockTheta/K154Moments.lean`; status proved.
- **Definitions:** `km_y (n + 1) κ` = 2y^{(n)}_κ = Q^{κ/2}CT[Θ·H_κ·𝓔_n], `km_En m` = E·`km_D m`, ρ_n = (Q)∞·(1/(Q)_n)² (`km_ρ`). H_m(1) = Σ_j[m; j] and h_m = Σ_j[m; j]Qʲ (`km_Hn`, `km_h`).
- **Statement:** (i), (ii), (iii) doubled, with X^{2(2n+1)} = Q^{2n+1} and so on. At κ = 0 the term with κ − 1 carries the factor 1 − Q⁰ = 0. Lean adds the case n = 0, y^{(0)}_κ = Q⁻¹(1 − (Q)∞h_κ), the constant of Step C of the proof.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology.
- **Verdict:** matches (one conjunct more than the addendum).

## v154 Lemma P146

- **Lean:** `lemmaP146`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** (i) s^κ·CT[Θ·H_κ·E·S] = 2v_κ, and v_κ = Σ_l Q^κ(Q)_lQ^{l+1}H_{κ+l}(1) as a `HasSum`. (ii) the recurrence of v_κ.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology.
- **Verdict:** matches.

## v154 Lemma P147

- **Lean:** `lemmaP147`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** v₀ = 2u₀ and v₁ = 2u₋₁ + Q, with u₀ = −P₁, u₋₁ = −Q·P₃ from the cone sums (`uK 0`, `uK 1`). Lemma P80 enters as Theorem 103.
- **Scope:** in `K[[s]]`, `2 ≠ 0`.
- **Verdict:** matches.

## v154 Theorem 149

- **Lean:** `theorem149`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** ½·s^κ·CT[Θ·H_κ·E·S] = 2u_{−κ} + π_κ for every κ. π_κ (`km_π`) has π₀ = 0, π₁ = Q and the recurrence with Q^{κ+2}(1 + h_κ).
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology, `2 ≠ 0`.
- **Verdict:** matches.

## v154 Corollary 29

- **Lean:** `corollary29_a`, `corollary29_c` (`K154Cor29.lean`, with the uniqueness from moments `km_unique` in `K154Uniq.lean`), `corollary29_b` (`K154Thm.lean`) and the whole `corollary29`; status proved (whole tag since `10c1614`).
- **Statement:** (a) Σ_κ H_κ·s^{−κ}π_κ/(Q)_κ = E·(S + L(sz) + L(s/z)), with `km_πs κ` = s^{−κ}π_κ. (b) 2u_{−κ} + π_κ = Σ_l Q^κ(Q)_lQ^{l+1}H_{κ+l}(1), and the two sums for −2P₁ (with 1/((Q)_i(Q)_j)) and 1 − 2P₃. (c) E·S = Σ_κ H_κ·s^κ/(Q)_κ·w_κ.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology, `2 ≠ 0`.
- **Verdict:** matches.

## v155 Lemma P148

- **Lean:** `lemmaP148`, `lean/MockTheta/K155P148.lean`; status proved.
- **Statement:** for k ≥ 1, 1 ≤ ℓ ≤ k, every integer r and f in the cone: Σ_κ Σ_ρ C_{ℓ,ρ}·Y_κ(r, ρ)·CT[Θ·H_κ·E·f]/(Q)_κ = CT[f·(z^r − z^{−r})·z⁻¹·B_β]. This is the addendum's identity doubled on both sides, with Q^{−κ/2}·Q^{κ/2} cancelled and ½·s^{r−1}⟨f⟩_r = ½·CT[f·θ_r].
- **Scope:** `K[z, z⁻¹][[s]]`, `2 ≠ 0`. "Symmetric series" is `IsCone f` (the coefficient of zᴺ has order ≥ |N| in s), which is the addendum's degree condition; the symmetry z ↦ 1/z is not needed. ⟨f⟩_r is not introduced.
- **Verdict:** matches.

## v158 Lemma P153

- **Lean:** `lemmaP153_i`, `lemmaP153_ii` and the whole `lemmaP153`, `lean/MockTheta/K158P153.lean`; status proved.
- **Definitions:** h(μ) = Σ(−1)ⁿQ^{n(n+1)/2+nμ} (`km_hh`). r_{−μ} = h(μ), and r_m = Q^m·h(m) for m ≥ 1 (`km_rr`), which is the addendum's −Σ_{n≥1}(−1)ⁿQ^{n(n−1)/2+nm} after n ↦ n + 1. T_c = (−1)^cQ^{c(c+1)/2}.
- **Statement:** (i) Q^m r_m + Q·r_{m−1} = Q^m in K((s)), for every integer m. (ii) Σ_c T_c·r_{N−c} = (Q)∞³ for N = 0 and 0 otherwise. Jacobi's identity is taken from the RogersRamanujan library, so nothing is assumed.
- **Scope:** `K` any field, `Q = s²`.
- **Verdict:** matches.

## v158 Lemma P154

- **Lean:** `lemmaP154_i` to `lemmaP154_iv` and the whole `lemmaP154`, `lean/MockTheta/K158P154.lean`, `K158P154iv.lean`; status proved.
- **Definitions:** t_i(n) = (Q)_nQ^{n+1}/((Q)_{n−i}(Q)_{n+i+1}) for n ≥ i, else 0; G_i(n) as in (i), with G_i(i) = 0; σ_i = Σ_n t_i(n); w_i = (−1)ⁱQ^{i(i+1)/2}σ_i; 𝒫_i = Σ_{|m|≤i}(−1)^mQ^{m(3m−1)/2}.
- **Statement:** (i), (ii) (with σ₀ = 1/(Q)∞ − 1), and (iii) multiplied by Q^{3i(i+1)/2} and Q^{i(i+1)}. (iv) the coefficient of z^N of S is s^{|N|}Σ w_iQ^{i|N|}, and S = Σ w_i·(1/(1 − sQⁱz) + 1/(1 − sQⁱ/z) − 1). The latter is the addendum's Σ w_i(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)).
- **Scope:** `K` any field, `Q = s²`; (i)–(iii) in `K⟦s⟧`, (iv) in `K[z, z⁻¹][[s]]`.
- **Verdict:** matches.

## v238 Lemma P317

- **Lean:** `lemmaP317_a`, `lemmaP317_b_pt`, `lemmaP317_b`, `lemmaP317_b_ratFunc` (all tagged "b"), `lemmaP317_c` and the whole `lemmaP317`, `lean/MockTheta/G3Shift.lean`, `G3RatFunc.lean`; status proved.
- **Definitions:** N_m = Σ_j (−1)^j x^{3j−2}q^{−(3j+1)j/2}(q^j + x), via c_{j+1} = −c_jq^{−(3j+2)}, and G_m = (1 + x^{3m})⁻¹N_m.
- **Statement:** (a) (−1)^m q^{−3m(m+1)/2} = −1 for primitive q. (b) in K(X), f solves (1.1) ⟺ f = G_m. There is also a pointwise form along orbits, and one in any field with a substitution σ. (c) G_m(x) + G_m(ζ₃x) + G_m(ζ₃²x) = 0, for arbitrary q (broader).
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case), m ≥ 1.
- **Verdict:** matches.

## v238 Lemma P318

- **Lean:** `lemmaP318_a`, `lemmaP318_b` and the whole `lemmaP318`, `lean/MockTheta/G3Unify.lean`; status proved.
- **Statement:** (a) and (b) as in v238, for nonzero x, q in a field and m ≥ 1. The addendum has indeterminates, the case K = ℚ(x, q).
- **Verdict:** matches.

## v238 Theorem 250

- **Lean:** `theorem250_pt`, `theorem250_ratFunc`, `theorem250_dvd` and the whole `theorem250`, `lean/MockTheta/G3Unify.lean`, `G3RatFunc.lean`; status proved.
- **Statement:** G_m = F^tail = F^Sch = F^fwd in K(X). Pointwise also at every x ≠ 0 with 1 + x^{3m} ≠ 0, and x^m ≠ 1 for F^fwd, whose definition divides by Δ_m. (1 + X^m) divides N_m in K[X]. The "only poles" clause is the reduced form G_m = −T_m^♯/(1 − X^m + X^{2m}) with a polynomial T_m^♯.
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case), m ≥ 1.
- **Verdict:** matches.

## v238 Corollary 102

- **Lean:** `corollary102_a`, `corollary102_b`, `corollary102_c` and the whole `corollary102`, `lean/MockTheta/G3Cor102.lean`; status proved.
- **Statement:** (a) (3.1) pointwise where 1 + x^{9k} ≠ 0, and in K(X). (b) (∃n, (x; q)_n(q/x; q)_n = 0) ⟺ x^m = 1 for x ≠ 0; (3.3) for every m; (3.2) for m = 3k, where 1 − x^{3k} + x^{6k} = 1. (c) the printed version equals the corrected one at k = 1 for all q, x. At k = 2, q = x = ζ₆, the right side is −1 and the printed left side is −1 − ζ₆ ≠ −1.
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case) with 2 ≠ 0. (x, q/x; q)_∞ = 0 is read as the vanishing of a finite product, which is the meaning at a root of unity.
- **Verdict:** matches.

## v242 Lemma P326

- **Lean:** `lemmaP326_a` ("a", `G3Fermat.lean`), `lemmaP326_b_11` ("b, identities (1.1)", `G3P326.lean`), `lemmaP326_b_12` ("b, identity (1.2)"), `lemmaP326_b` ("b") and the whole `lemmaP326` (`G3FermatDeriv.lean`); status proved.
- **Statement:** (a) for m ≥ 1, q₀ a primitive m-th root of unity and (x₁, x₂) ∈ (ℂ^×)² with (1 − x₁^m)(1 − x₂^m) = 1: T_m^m·P_m = C_m(q₀)x₁^{m(m−3)/2}x₂^{m(m+1)/2} with C_m(q₀) = (−1)^{m(m+1)/2}q₀^{m(m+1)(2m+1)/6}Π_{i=1}^{m−1}(1 − q₀^i)^i, and |C_m(q₀)| = m^{m/2}: the addendum's formula and constant. (b) (1.1) as reviewed before (S_fwd where Δ_m(X₀Y, X₀⁻¹Y) ≠ 0, the cofinite set where both sides are defined, which is "identically in Y" for rational functions); Δ_m(X₀, X₀⁻¹) = 1 for X₀^m = ½ + σi√3/2; (1.2): the expansion G_m(X₀e^u; q₀) = R/u + C₀ + o(1) exists, and for every such R, C₀ and every A ∈ ℤ, B ∈ ℤ_{>0}, identity (1.2) holds, with Y d/dY(S_fwd + S_tail)|_{Y=1} as `deriv … 1`.
- **Scope:** over ℂ. The addendum writes O(u) for the remainder; Lean quantifies over every expansion with remainder o(1), which determines the same R, C₀. s_A, s_B and D₊ enter only through (1.2), as in the addendum. (a) is proved algebraically (invariance under w ↦ qw on w^m = 1 + z^m and the orders at the two points at infinity), not as in the addendum; the statement is the same.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches as a statement of (1.1)").

## v132 Lemma P107

- **Lean:** `MockTheta.Bailey13.lemmaP107`, `lean/MockTheta/Bailey13.lean`; status proved.
- **Definitions:** B_n(γ) = Σ_{j≤n} γ_j[2n; n−j] (`bp_B`). T_n = `bp_S Q γ (n + 1)`. (Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}, with T_{−1} = 0 (`bp_L`).
- **Statement:** (Lα)₀ = α₀, and B_n(Lα) = Qⁿ·B_n(α) for all n.
- **Scope:** a field with Q ≠ 0 (the addendum: any commutative ring containing ℤ[Q, Q⁻¹]). The lemma is applied only in ℚ(r) and in series rings, which are covered.
- **Verdict:** matches.

## v132 Theorem 127

- **Lean:** `theorem127_i` (`Bailey13.lean`), `theorem127_ii`, `theorem127_iii`, `theorem127_iv` (`Bailey13Series.lean`) and the whole `theorem127`; status proved.
- **Definitions:** α′, u_m, α″ as in (i) (`bp_α₁`, `bp_u`, `bp_α₂`). β_n = (−r; Q)_n/(Q)_{2n}, S_c = Σ Q^{n²+cn}β_n. A, B, C with exponents (7n² − n)/2, (7n² − 5n)/2, (7n² + 3n)/2. Z₁, Z₂, Z₃ as in §0.2 G of the consolidated document; Z₂ is written with t + 1 for t, which gives r^{2t²−2t} and (Q)_{2t−1}.
- **Statement:** (i) B_n(α′) = Qⁿ(−r; Q)_n, B_n(α″) = Q^{2n}(−r; Q)_n; (ii) the three sums; (iii) (Q)∞Z_ℓ = A, B, C; (iv) the three product forms with nome r²⁸.
- **Scope:** (i) over a field in which r is nonzero and not a root of unity; these are polynomial identities in r, so the case ℚ(r) is included. (ii)–(iv) in K⸨X⸩ with r = X, Q = X²; the analytic statement for |Q| < 1 follows by absolute convergence and is not formalised.
- **Verdict:** matches.

## v133 Theorem 128

- **Lean:** `theorem128`, `lean/MockTheta/Bailey13.lean`; status proved.
- **Statement:** Σ_{j≤n} α_j[2n; n−j]_{r²} = (−r; r²)_n with α₀ = 1, α_n = s_n r^{n(3n−1)/2} − s_{n−1}r^{n(3n+1)/2} (`bp_αR`), s_m = (−1)^{⌊m/2⌋}.
- **Scope:** every commutative ring and every r, which is broader than the addendum. It is proved over a field with r generic and transferred through ℤ[X].
- **Verdict:** matches.

## v134 Theorem 129

- **Lean:** `theorem129_i`, `theorem129_ii` (`Bailey13.lean`), `theorem129_iii`, `theorem129_iv` (`Bailey13Series.lean`) and the whole `theorem129`; status proved.
- **Definitions:** η as in v134 (`bp_η`, with `bp_η_spec`); η′ = Lη, η″ = L²η. G_c = Σ Q^{n²+cn}(−Q; Q)_n/(Q)_{2n}. Θ_a = Σ(−1)ʲQ^{7j²+aj}. ζ₁, ζ₂, ζ₃ as in §0.2 G.
- **Statement:** (i) the closed forms, including η″_{2j} = (1 + 2Q − Q^{2j+1} − Q^{1−2j})η_{2j}; (ii) the three pairs; (iii) the three sums; (iv) Rogers' identities of modulus 14, with each Θ_a also as a triple product. In (iv) Lean uses Qζ₁ = (1 + Q)G₁ − G₂ termwise, in place of the function C of v131; the statement is the same.
- **Scope:** (i) for Q ≠ 0; (ii) for Q not a root of unity (polynomial identities); (iii), (iv) in K⸨X⸩ with Q = X.
- **Verdict:** matches.

## v135 Lemma P108

- **Lean:** `lemmaP108`, `lean/MockTheta/Bailey135.lean`; status proved.
- **Definitions:** 1/(Q)_m = 0 for m < 0 (`bp_ι`), as in v135; Π_r, Π_Q; the six summands.
- **Statement:** (D), (V), (H), (S), (E), (K) as `HasSum`s for every integer a, and the two differences H_a − H_{a+1}, K_a − K_{a+1}. Half-integer powers of Q are written as powers of r = X, e.g. Q^{a(a+1)/2} = X^{a(a+1)} and Q⁻¹ = X⁻².
- **Scope:** K⸨X⸩, r = X, Q = X². The q-Gauss sum, an input in the addendum, is proved here (`bp_phi11`), so Lean needs less than the addendum.
- **Verdict:** matches.

## v238 Lemma P319

- **Lean:** `lemmaP319_a_decomp` ("a, (4.3)"), `lemmaP319_a_decay` ("a, (4.5)"), `lemmaP319_b` ("b"), and the combinations `lemmaP319_a`, `lemmaP319` (whole), `lean/MockTheta/G3Radial.lean`, with the estimate in `G3RadialExact.lean`; status proved.
- **Statement:** (4.3) for every t > 0. (4.5) now with the exact rate: there are C, t₀ > 0 with |AL| ≤ C·exp(−(2π²/(k′²Bt))(1/6 − ‖α‖)) for 0 < t ≤ t₀, and AL → 0; the factor e^{K/√t} of the earlier version is gone. ‖α‖ is min(α, 1 − α), as in the addendum. (4.6) the limit of the tail.
- **Scope:** as before: a, A, h ∈ ℤ and b, B, k ∈ ℕ positive, (a, b) = 1, (h, k) = 1, B ∤ A if b = 1, ‖α‖ < 1/6; the definitions checked against §4 of v238; the identity of Jang–Löbrich used in (4.3) is the explicit hypothesis `g3_JL7` (not needed for (4.5)). O(·) as t → 0⁺ is stated with explicit C and t₀. The proof avoids modular transformations (σ = Σ xⁿ/(n(1 − Qⁿ)), Mittag-Leffler, Re Li₂(e(θ)) = π²B₂(θ)); that changes nothing in the statement.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`3288bbd`) `n77_lemmaP319_a_decomp`, `n77_lemmaP319_a` and `n77_lemmaP319`: (4.3) without the hypothesis `g3_JL7`, which is now proved; (4.5) and (b) are as before. Matches.

## v238 Theorem 251

- **Lean:** `theorem251` = `theorem251_main` ∧ `theorem251_3k`, `lean/MockTheta/G3Radial.lean`; status proved.
- **Statement:** g₃(ζ_b^a q^A, q^B) − M^ε(q) → G_{k′}(X₀; Q₀) as t → 0⁺; G_{k′} = F^tail = F^Sch at (X₀; Q₀), and = F^fwd when α ≠ 0 (at α = 0, Δ_{k′}(X₀) = 0 sits in a denominator of F^fwd, so the addendum's F^fwd there can only mean the value of the reduced rational function, which is the identity of Theorem 250 in K(X)). New: `theorem251_3k`, for k′ = 3ℓ, the same limit equals (1 − X₀^{3ℓ} + X₀^{6ℓ})⁻¹·M_ℓ(X₀; Q₀) with `g3_M` the sum of (3.1) (I compared `g3_M` with (3.1) term by term, with j = i + 1). It is `corollary102_a` at X₀, with 1 + X₀^{9ℓ} ≠ 0 from ‖α‖ < 1/6, as I had suggested.
- **Scope:** as before (‖α‖ < 1/6, the identity of Jang–Löbrich as the hypothesis `g3_JL7`, the modularity of M^ε not part of the statement).
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `8acabf7`; the closing clause is now formalised).
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`3288bbd`) `MockTheta.N77.n77_theorem251`: (4.8) and its identification for 3 ∣ k′, with Jang–Löbrich (7) proved (`n77_g3_JL7`). Matches; now without literature hypotheses.

## v238 Corollary 103

- **Lean:** `corollary103` (`g3_corollary103`, `g3_corollary103_G`, `G3Radial.lean`), and now `MockTheta.M1.corollary103_modular` (`M1G3Modular.lean`); status proved.
- **Statement:** for α ∉ {1/6, 5/6} there is M ∈ {0, M⁺, M⁻}, independent of h, k, with g₃ − M → F^Sch_{k′}(X₀; Q₀), and → G_{k′}(X₀; Q₀) when α ≠ 1/2. Lean's `g3_G` is the unreduced quotient with 1 + x^{3k′} in the denominator, which vanishes at α = 1/2; the addendum's G_{k′} is the rational function, whose value there is F^Sch. So the two statements say the same.
- **Scope:** as before. Jang–Löbrich's eq. (7) and Theorem 2.5 are the hypotheses `g3_JL7` and `g3_JL25`. **Not formalised**, and now said in the tag: that M^± are weakly holomorphic modular forms (Jang–Löbrich Lemma 3.1, cited in the addendum), and the remark on Rhoades' question.
- **Re-review (23 Dec 2026, `7f36a51`):** the modularity of M^± is now proved rather than cited: on the ray τ = h/k + it/(2π), M^± = q^{B(3α²−3α+1/12)/2}H with H = G/η(Bτ) a weakly holomorphic modular form of weight ½ for Γ(8B³b²) (G of weight 1, trivial multiplier; η's multiplier). The limits are still given Jang–Löbrich's eq. (7) and Theorem 2.5 (`g3_JL7`, `g3_JL25`), as the label says; the limit is G_{k′} when moreover α ≠ ½ (F^{Sch}_{k′} otherwise), as recorded above. The remark on Rhoades' question is commentary.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (the limits)"), given the cited results of Jang–Löbrich.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`3288bbd`, `e47a452`) `n77_corollary103` and `n77_corollary103_modular` instantiate the earlier declarations with `n77_g3_JL7` (the identity (7) of Jang–Löbrich) and `n77_g3_JL25` (their Theorem 2.5), which are now proved in Lean, so the two cited hypotheses are gone. Matches; the statement is unchanged and now without literature hypotheses.

## v135 Theorem 130

- **Lean:** `theorem130`, `lean/MockTheta/Bailey135T130.lean`; status proved (`fc8ed51`).
- **Definitions:** 𝔘, 𝔘°, 𝔙, 𝔙° as in v135 (`bp_U`, `bp_Uo`, `bp_Vs`, `bp_Vo`). Their exponents are written in r = X: r^{i²−2i}, Q^{i(i−1)/2} = X^{i²−i}, r^{i²−4i}, and Q^{(i²−5i)/2} = X^{i²−5i} with i = m + 1, (−Q; Q)_m, (Q)_{2m+1}. a_κ = Q^κ·e_κ and b_κ = Q^{κ−1}·D_κ (`aSeq`, `bSeq` of `SchurForms.lean`, v103). N(ρ, σ) as in v135 (`bp_N`).
- **Statement:** all eight entries of the table, with the prefactors Π_r, Π_Q and the monomials r, Q³, r³, Q⁻¹ in their places.
- **Scope:** K⸨X⸩ over any field, r = X, Q = X². Lemma P82 and the q-Gauss sum are both formalised, so there are no hypotheses; the addendum's |Q| < 1 follows by absolute convergence and is not formalised.
- **Verdict:** matches.

## v63 Proposition B

- **Lean:** `propositionB`, `lean/MockTheta/V63PropB.lean`; status proved.
- **Definitions:** `ve_mu`, `ve_A`, `ve_B` are McIntosh's μ, A, B with the series of v57/v59 (μ(q) = Σ(−1)ⁿq^{n²}(q; q²)_n/(−q²; q²)_n², A(q) = Σ q^{(n+1)²}(−q; q²)_n/(q; q²)²_{n+1}, B(q) = Σ q^{n(n+1)}(−q²; q²)_n/(q; q²)²_{n+1}). `ve_Be q` = B_e(q²) = (B(q) + B(−q))/2 and `ve_Bo q` = B_o(q²) = (B(q) − B(−q))/(2q), so B(q) = B_e(q²) + qB_o(q²), the addendum's definition. `ve_K5` is (K5) with e₈ in the numerator, as corrected in v63 Summary 2.
- **Statement:** with t = q²: μ(t²) + 2t·B_o(t) = ½(−t; t²)⁸∞(t²; t²)∞ + ½(t²; t⁴)⁵∞(t⁴; t⁴)∞ and B_e(t) = (t²; t²)⁵∞/(t; t)⁴∞. The addendum states the second for a variable x; as an identity of power series in t it is the same.
- **Scope:** K⸨X⸩ over a field with 2 ≠ 0, a base q ≠ 0 with v(q) < 1. Hypothesis (K5) at q and at −q; the addendum uses (K5) once and splits it into its even and odd parts, which is the same as using it at ±q (and (K5) at −q is (K5) at q with q ↦ −q, as an identity of power series). The theta identities φ, ψ are proved, not assumed.
- **Verdict:** matches (given (K5), as in the addendum).

## v63 Corollary B

- **Lean:** `corollaryB`, `lean/MockTheta/V63PropB.lean`; status proved.
- **Definitions:** `ve_Omega0 q` = Ω₀ = [μ(t²) − 4A(−t²) − 4tB_o(t)]/(4Π²), the definition in the notation line of v63; Π = (−t; t²)∞ = `(-q ^ 2; (q ^ 2) ^ 2)_∞`. `ve_Andrews q` is μ(q) + 4A(−q) = (q; q²)⁵∞(q²; q²)∞.
- **Statement:** 1. 4tB_o(t) = Π⁸(t²; t²)∞ − μ(t²) + 4A(−t²). 2. Ω₀ = μ(t²)/Π² − ½(t²; t⁴)⁵∞(t⁴; t⁴)∞/Π² − ¼Π⁶(t²; t²)∞. 3. for all s₀, Δ: s₀ + Π(¼μ(−t) − A(t)) − Δ = Ω₀ if and only if s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²; t⁴)⁵∞(t⁴; t⁴)∞/Π². Item 3 is the equivalence of (I4) (W − Δ = Ω₀) and (I4′) for arbitrary s₀, Δ, which contains the case of the tail series and Δ = S[θ]/(Π(t²; t²)∞) of v59.
- **Scope:** as Proposition B; hypotheses (K5) at ±q and Andrews' relation at t² and at −t, the two places where the addendum's proof uses it.
- **Verdict:** matches (given (K5) and Andrews' relation, as in the addendum).

## v136 Observation M27

- **Lean:** `kf_M27` = (a) `kf_theorem135` ∧ (b) `kf_M27b` ∧ (c) `kf_M27c` ∧ (d) `kf_thm136` (`lean/MockTheta/K136M27.lean`); status proved.
- **Statement:** (a) as Theorem 135 of v140 (entry below). (b) for each parity of κ, every row (T_ℓ[s, κ])_κ is a combination of w, w′ (κ = 2i) or v, v′ (κ = 2i + 1), these four sequences are rows themselves (T₁[0, ·], T₁[2, ·], T₁[1, ·], T₁[3, ·]), and each pair is linearly independent: dimension exactly 2, stated as spanning plus independence. (c) T_ℓ[s, 2i] = A_{ℓ,s}w_i + B_{ℓ,s}w′_i and T_ℓ[s, 2i+1] = A°_{ℓ,s}v_i + B°_{ℓ,s}v′_i with coefficients in K⸨X⸩ (rational functions of Q, explicit in `kf_cor17`, but the statement says only that they exist). (d) is Theorem 136 (c) in the basis 𝔏₁, …, 𝔏₄, which is an invertible change of basis from the sums Σw_iu_{−2i}, Σw′_iu_{−2i}, Σv_iu_{−2i−1}, Σv′_iu_{−2i−1} of the addendum (K(i, 1) = K(i, 0) − J(i, 0), V_i = (V_i − (1 + Q)U_i) + (1 + Q)U_i), with λ_ℓ, λ′_ℓ, μ_ℓ, μ′_ℓ the corresponding combinations of the Λ_{ℓ,j}.
- **Scope:** K⸨X⸩ over any field, Q = X².
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (a)"; the request of 22 Dec is done).

## v137 Corollary 15

- **Lean:** `kf_cor15`, `lean/MockTheta/K140C17.lean`; status proved.
- **Definitions:** `kf_T ℓ s κ` = T_ℓ[s, κ], the grouped coefficient `Tgen ℓ 0 2 (s + κ) κ` of the rule of v101 for k = 4 (as in Theorem 135). `kf_wt i` = w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}, `kf_wt' i` = w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂). With K(i, m) = P_{i+m,2i} (v137 §0) these are the weights of v136 §0 item 2 (w_i = Q^{i²−i}P_{i,2i}/(Q)_{2i}, w′_i = Q^{i²−i+1}P_{i+1,2i}/((Q)_{2i}(Q)₂)).
- **Statement:** T₁[2m, 2i] = A_m·w_i + B_m·w′_i with A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m}, B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}, C_m = K(0, m), D_m = K(1, m), for all i, m ≥ 0.
- **Scope:** K⸨X⸩ over a field, Q = X²; T from the rule itself, so Theorem 135 and Theorem 131 (c) are used, not assumed.
- **Verdict:** matches.

## v138 Corollary 16

- **Lean:** `kf_cor16`, `lean/MockTheta/K140C17.lean`; status proved.
- **Definitions:** `kf_vt i` = v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁), `kf_vt' i` = v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃), U_i = K°(i, 0) = P_{i+1,2i+1}, V_i = K°(i, 1) = P_{i+2,2i+1}, the weights of v136. `kf_A`, `kf_B` are A_m, B_m of Theorem 132 (b), by their recurrences and initial values.
- **Statement:** T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i with A°_m = Q^{m²+m}(Q)₁A_m/(Q)_{2m+1}, B°_m = Q^{m²+m−2}(Q)₃B_m/(Q)_{2m+1}, for all i, m ≥ 0.
- **Scope:** as Corollary 15.
- **Verdict:** matches.

## v139 Corollary 17

- **Lean:** `kf_cor17`, `lean/MockTheta/K140C17.lean`; status proved.
- **Statement:** for ℓ = 1, …, 4 and every s ≥ 0 there are A, B with T_ℓ[s, 2i] = A·w_i + B·w′_i for all i ≥ 0, and A°, B° with T_ℓ[s, 2i+1] = A°·v_i + B°·v′_i for all i ≥ 0.
- **Scope:** K⸨X⸩, Q = X². The coefficients are elements of K⸨X⸩, existentially quantified; the addendum says "rational functions of Q". The proof constructs them (`kf_even_row`, `kf_odd_row`: the sequences of Theorems 131 to 134, which are Laurent polynomials in Q, times a power of Q and (−1)ˢ/(Q)_s, or 0), so they are rational, but the statement does not say so. The dimension 2 in the closing sentence is cited from Theorems 131 (c), 132 (c), as in the addendum.
- **Verdict:** matches, except that the coefficients are not stated to be rational functions of Q.

## v140 Theorem 135

- **Lean:** `kf_theorem135`, `lean/MockTheta/K140T135.lean`; status proved.
- **Definitions:** `kf_F135` is F of the addendum with χ₁, χ₂, χ₃ = `chi ℓ 0`, `chi ℓ 1`, `chi ℓ 2` = [ℓ > 1], [ℓ > 2], [ℓ > 3], χ = their sum (`kf_chi`). P^{(ℓ)}_{M,κ} is `kf_P Q χ₁ χ₂ M κ` = Σ Q^E·[d + χ₁; 2a + χ₁]·[M + a + χ₁ + χ₂; 2d + χ₁ + χ₂], E = 2(a² − ad + d²) + (χ₁ − χ₂)a + (χ₁ + 2χ₂ − κ)d. I checked that this is the addendum's sum with a = n₁, d = n₁ + n₂: the binomials by [n; k] = [n; n − k] ([n₁ + n₂ + χ₁; n₂ − n₁] = [d + χ₁; 2a + χ₁], and the second likewise), the quadratic part 2n₁² + 2n₁n₂ + 2n₂² = 2(a² − ad + d²), the linear part (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂ = (χ₁ − χ₂)a + (χ₁ + 2χ₂ − κ)d, and the range 0 ≤ n₁ ≤ n₂, n₁ + 2n₂ ≤ M is where the binomials are nonzero.
- **Statement:** (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^F·P^{(ℓ)}_{M,κ} with M = (s + κ − χ)/2 when s + κ − χ is even and ≥ 0, and 0 otherwise.
- **Scope:** K⸨X⸩ over any field, Q = X²; every ℓ (the addendum: 1 ≤ ℓ ≤ 4). T_ℓ[s, κ] is the grouped coefficient of the rule (`Tgen`), as in Observation M29.
- **Verdict:** matches.

## v141 Lemma P113

- **Lean:** `kf_lemmaP113a` ("a"), `kf_lemmaP113b` ("b"), `lean/MockTheta/K141P113.lean`; status proved.
- **Statement:** (a) for ℓ = 1, …, 4, s ≥ 0, with (g, α, β) = `kf_gab` (checked under Theorem 137): v(q^g·α), v(q^g·β) ≤ exp(−e·c) for every integer c with 4c ≤ s² − 4s − 20, that is ord ≥ c for every integer c ≤ s²/4 − s − 5. (b) ord(q^{i²−i}K(i, 0)), ord(q^{i²−i}K(i, 1)) ≥ c for integers c with 3c ≤ i² − 3i, and ord(q^{i²}U_i), ord(q^{i²}V_i) ≥ c for 6c ≤ 2i² − 4i − 1.
- **Scope:** K⸨X⸩ for every base q (v(q) = exp(−e)), which covers ℚ((Q)). "ord ≥ c for every integer c ≤ bound" is ord ≥ ⌊bound⌋; for q = Q the orders are integers, so this is the addendum's bound. (b) is stated without the degree bounds for K(0, m), K(1, m), K°(0, m), K°(1, m) of the addendum's first sentence of (b), from which it argues by the reflections; Lean proves the order bounds from the double sums directly. The degree bounds are the reflected form of the same estimate, and only the order bounds are used (Theorem 136 (c)).
- **Verdict:** matches; the degree bounds in (b) are not stated separately.

## v141 Theorem 136

- **Lean:** `kf_thm136a` ("a"), `kf_thm136b_even`, `kf_thm136b_odd`, `kf_thm136b` ("b"), `kf_thm136c` ("c"), `kf_thm136d` ("d") and the whole `kf_thm136`, which now also contains `kf_thm136c_h` and `kf_thm136d_dim` (`lean/MockTheta/K141T136.lean`, `K141T136d.lean`); status proved.
- **Definitions:** `kf_gab` is the table of (b), checked row by row under Theorem 137. `kf_Lam Q ℓ j` = Λ_{ℓ,j}, `kf_frakL` = 𝔏_j, `ruleB 2 ℓ 1` = R_{4,ℓ}, `kf_hk ℓ κ` = h_κ(ℓ).
- **Statement:** (a) E ≥ 0, summability, R_{4,ℓ} = Σ_{s,κ} T_ℓ[s, κ]u_{−κ}. (b) the two columns of the table, and 0 for the other parity of s. (c) the Λ_{ℓ,j}, 𝔏_j converge and R_{4,ℓ} = Σ_j Λ_{ℓ,j}𝔏_j; and now also R_{4,ℓ} = Σ_κ h_κ(ℓ)u_{−κ} as a `HasSum` (`kf_thm136c_h`). (d) the minors are 1 + O(Q) and −1 + O(Q); and now (`kf_thm136d_dim`) for each parity every h_{2i}(ℓ) (h_{2i+1}(ℓ)) is Λ_{ℓ,1}x_i + Λ_{ℓ,2}y_i (Λ_{ℓ,3}x°_i + Λ_{ℓ,4}y°_i) with x, y independent, and the rows ℓ = 1, 2 are independent: dimension exactly 2.
- **Scope:** K⸨X⸩, Q = X². (d) through Theorem 138, not by the addendum's computation; the statement is the same.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; the two consequences named on 22 Dec are now stated).

## v141 Observation M28

- **Lean:** (a) `kf_theorem138` (`K142T138.lean`), (b) `kf_theorem139` and the whole `MockTheta.K4.kf_observationM28` (`K142T139.lean`); status proved.
- **Statement:** (a) as Theorem 138 (entry below); the table of M28 (a) is the table of η_{ℓ,j} of v142 with N(ρ_j, 2ℓ), ρ_j = 1, 3, 2, 4.
- **Scope:** (b), det Λ = Q⁻¹, is Theorem 139 of v142 (Macdonald identity of type C₄), formalised since this entry was first written (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (b) det Λ = Q⁻¹ is Theorem 139, now formalised (the Macdonald identity of type C_n is proved in QSeries), characteristic 0.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a)").

## v142 Lemma P115

- **Lean:** `kf_lemmaP115`, `lean/MockTheta/K142P115.lean`; status proved.
- **Definitions:** `kf_X Q L r s` = X_L(r, s) = Y_L(5r − 4s, (L − r + s)/2) − Q^{rs}Y_L(5r + 4s, (L − r − s)/2), Y_L(u, v) = Σ_k Q^{20k²+uk}[L; v − 5k] (Lemma P114, reviewed). `kf_N q ρ σ` = N(ρ, σ) = Σ_n [q^{n(45n+9ρ−5σ)} − q^{(5n+ρ)(9n+σ)}], as in v142 §0. `kf_P115t q r s L` = q^{(L²−(r−s)²)/4}X_L(r, s)/(q)_L for L ≡ r − s mod 2, and 0 otherwise.
- **Statement:** Σ_L `kf_P115t` = N(s, 2r)/(q)∞ for all integers r, s: the addendum's identity divided by Q^{(r−s)²/4}, with the same range L ≡ r − s mod 2.
- **Scope:** K⸨X⸩ for every base q, which covers ℚ((Q)); the addendum works in ℚ((Q^{1/4})), and its identity is this one times Q^{(r−s)²/4}, a power common to all terms. The convergence of N is part of the statement.
- **Verdict:** matches.

## v142 Theorem 138

- **Lean:** `kf_theorem138`, `lean/MockTheta/K142T138.lean`; status proved.
- **Statement:** (q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ) for ℓ, j = 1, …, 4, with `kf_eta`, `kf_rho` checked under Theorem 137 and Λ_{ℓ,j} = `kf_Lam`, the series of Theorem 136 (c).
- **Scope:** K⸨X⸩ for every base q, which covers ℚ((Q)).
- **Verdict:** matches.

## v156 Lemma P149

- **Lean:** `lemmaP149_i` (`K156P149.lean`), `lemmaP149_ii` (`K156N.lean`), `lemmaP149_iii` (`K156P149iii.lean`) and the whole `lemmaP149`; status proved.
- **Definitions:** `km_IsG A` is the Gaussian class 𝒢 coefficientwise: ord_s A_d ≥ (d² − C)/α for some C and α ≥ 1, which is ord_Q A_d ≥ a·d² − C′ with a = 1/(2α); since a smaller a is a weaker condition, this is the addendum's class (some a > 0). `km_Nn k ρ` = N = z⁻¹(ϑ_ρ − ϑ_{−ρ}).
- **Statement:** (i) for A ∈ 𝒢 with A(s^{−m}) = A(−s^{−m}) = 0 (as `HasSum … 0`): B_d = Σ_{n≥0}Q^{mn}A_{d−2n} converges, B ∈ 𝒢 and B_d − Q^mB_{d−2} = A_d, that is (1 − Q^mz²)B = A; and the mirrored statement. (ii) N(±s^m) = 0 for every m. (iii) there is N₂ ∈ 𝒢 with N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)N₂.
- **Scope:** (i) for sequences A : ℤ → K((s)), K a field with 2 ≠ 0, Q = s²: coefficientwise, since B_d may have negative order (the addendum's 𝒢 has coefficients in ℤ((s))); (ii) for k ≥ 0 and |ρ| ≤ k, broader than 1 ≤ ρ ≤ k.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (ii)").

## v156 Lemma P150

- **Lean:** `lemmaP150` (tagged `(without the expansion of Λ₂)`, `K156P150.lean`) and now the whole `lemmaP150_whole` (`K156Lam.lean`); status proved.
- **Definitions:** as before: `km_Xk k 1 ρ` = 𝒳_{1,ρ}, ξ_d its coefficients; Θ₀ = Θ″; `km_Lam` = L = (Q)∞(Q²z⁻²; Q)∞(Q²z²; Q)∞; `km_N2 k ρ` = N₂ = L·𝒳_{1,ρ}.
- **Statement:** Θ″·𝒳_{1,ρ} = N; Θ″ = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)L; Λ₂L = 1 with coefficients of Λ₂ of order ≥ |N| at z^N; 𝒳_{1,ρ} = Λ₂N₂, N = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)N₂; ord_Q ξ_d ≥ |d| − C with C = 4k + 4; and now the expansion (Q)∞Λ₂ = Σ_{a,b≥0}Q^{2(a+b)}z^{2(a−b)}/((Q)_a(Q)_b) as a `HasSum` over ℕ², which is the addendum's formula multiplied by (Q)∞.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k. The addendum's N₂ comes from Lemma P149 (iii) with N₂ ∈ 𝒢; Lean's N₂ is L·𝒳, the same element (N determines N₂, since the factor is not a zero divisor).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part").

## v156 Theorem 150

- **Lean:** `theorem150`, `lean/MockTheta/K156T150.lean`; status proved.
- **Statement:** ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d in K((s)) (the power may be negative), ξ_{−d} = ξ_d, and ξ_d = 0 unless d ≡ ρ − 1 mod 2, for every integer d.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k. The proof uses shifted series in place of σ±, possible by the bound of Lemma P150; the statement is the addendum's.
- **Verdict:** matches.

## v156 Corollary 30

- **Lean:** `corollary30` ((a), (b), (c), `K156Cor30.lean`), `corollary30_d` ((d)) and the whole `corollary30_whole` (`K156Cor30d.lean`); status proved.
- **Statement:** (a), (b), (c) and 𝒳_{1,1} = 1 for k = 1 as before (ξ_d = Q^{(k−1)n²+d₀n}ξ_{d₀}, ξ_{2(k−1)−d₀} = Q^{k−1−d₀}ξ_{d₀}, the valuations). (d), for k ≥ 2: given lower bounds m(d₀) for ord_s ξ_{d₀} (0 ≤ d₀ < 2(k − 1)) and an integer C′ ≥ d₀² − 2(k−1)m(d₀), s^e divides ξ_d whenever 2(k−1)e ≤ d² − C′, and s^e divides Y_κ(r, ρ) whenever 2(k−1)e ≤ (κ − r + 1)² − C′ (r ≥ 1, κ ≥ r − 1). With C′ = 4(k−1)C and ord_Q = ord_s/2 this is ord ξ_d ≥ d²/(4(k−1)) − C and ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k−1)) − C, with C as in the addendum (the restriction to ξ_{d₀} ≠ 0 is that m(d₀) is free when ξ_{d₀} = 0).
- **Scope:** K[[s]], K a field with 2 ≠ 0, Q = s². In (d) C′ is an integer, so the addendum's C is used rounded up to a multiple of 1/(4(k − 1)); since the orders are in ½ℤ (in Q) the conclusions for the integer powers e are those of the addendum. The remark in (b) on the ξ_{d₀} with 0 ≤ d₀ ≤ k − 1 is (b) with Theorem 150, not stated separately.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (a, b, c)").

## v158 Theorem 152

- **Lean:** `theorem152` = `theorem152_k2` (`lean/MockTheta/K158T152b.lean`) ∧ `theorem152_k3` (`K158T152.lean`); status proved.
- **Definitions:** `km_thp`, `km_thm` are ϑ± = Σ_m (±1)^m Q^{m²/2}z^{2m} (Q^{m²/2} = s^{m²}); `km_tht` = Σ_m Q^{m(m+1)/2}z^{2m+1}; (±X; Q)∞ = (±s; Q)∞.
- **Statement:** k = 2: (Q)∞·𝒳_{1,ρ} = Σ_n Q^{n²+(ρ−1)n}z^{2n+ρ−1} for ρ = 1, 2 (the exponent is ≥ 0, so `toNat` is harmless). k = 3: 2(Q)∞𝒳_{1,1} = (−s; Q)∞ϑ₊ + (s; Q)∞ϑ₋, 2s(Q)∞𝒳_{1,3} = (−s; Q)∞ϑ₊ − (s; Q)∞ϑ₋, (Q)∞𝒳_{1,2} = (−Q; Q)∞Σ_m Q^{m(m+1)/2}z^{2m+1}. These are the formulas of v158 §0 item 3 multiplied by their denominators.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s². The proof for k = 2 is not the addendum's (a three-step recurrence and Euler's pentagonal theorem, without Corollary 30); the statement is. The list of coefficients for k = 3 that follows the formulas in §0 item 3 ("So for k = 3 the coefficients are …") and their identification with the Ising characters (classical) are not stated; the list is the expansion of the formulas.
- **Verdict:** matches.

## v75 Lemma P43

- **Lean:** `lemmaP43`, `lean/MockTheta/V75P43.lean`; status proved (`e9dbacf`).
- **Definitions:** `ve_bU z` = 𝒰(z) = Σ_{n∈ℤ} zⁿr^{n(n+1)}(−r; r²)_n, with `ve_P n` = (−r; r²)_n and, for n = −m < 0, r^{m²}/(−r; r²)_m, which is (−r; r²)_{−m} = 1/(−r^{1−2m}; r²)_m (I checked the power: Π_{j=1}^{m}(1 + r^{1−2j}) = r^{−m²}(−r; r²)_m). `ve_vth` = ϑ̂ = (r; r²)∞(r⁴; r⁴)∞/(−r; r²)∞. `ve_A1`, `ve_A2` are A₁, A₂ of v39 with ε = (+, +, −, −), ε′ = (+, −, −, +) of period 4 and the exponents m(m+1)/2, m(m+1)/2 + m = m(m+3)/2.
- **Statement:** 𝒰(−1) = ϑ̂·A₁ and 𝒰(−r²) = −ϑ̂·A₂/r.
- **Scope:** K⸨X⸩ in X = r^{1/2} over a field with 2 ≠ 0 containing i with i² = −1, which enters only the proof; no hypotheses. The addendum's |r| < 1 follows by absolute convergence (the note at the top of this file). The Weber form, ϑ̂·r^{1/12}/(r²; r²)∞ = 𝔣^{−2} and so 𝔟 = 𝔣^{−2}D₊, needs r^{1/24}, which K⸨X⸩ does not contain; its content, ϑ̂ = (r²; r²)∞/(−r; r²)²∞, is the proved lemma `ve_vth_weber`, outside the tagged statement.
- **Verdict:** matches.

## v85 Theorem 86

- **Lean:** `theorem86_a`, `theorem86_b`, `theorem86_c` and the whole `theorem86`, `lean/MockTheta/V85T86.lean` (`6949cfa`); status proved (`lean-status.json` regenerated since: parts a, b, c).
- **Definitions:** Q = X⁴, so Q^{1/4} = X (`pp`). `ve_Hi` = Hi(ζ) = Σ(−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)_n, `ve_t n` = t_n = Σ_{j>n}(−1)ʲQ^{j(j+1)/2}/(Q; Q)_j, `ve_Tt` = Tt(ζ) = Σζⁿ Q^{−n(n+2)/4}t_n, `ve_Theta` = Θ(ζ) = Σζⁿ Q^{−n(n+2)/4} (formal), `ve_To` = 𝒯° = (Q; Q)∞Θ − Tt: all as in the notation of v85. `ve_lhs` is Σ(−z)ⁿQ^{−n(n+1)}(Q; Q)_n at z = −ζ². ζ′ = ζQ^{−1/2} is `rescale` by X⁻², c = ζQ^{−3/4} is X⁻³ times the variable ζ.
- **Statement:** (a) 2·lhs = Hi(−ζ)𝒯°(ζ) + Hi(ζ)𝒯°(−ζ), as power series in ζ. (b) Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2, Tt(ζ) − c·Tt(ζ′) = (Q; Q)∞ − Hi(ζ′), Θ(ζ) − c·Θ(ζ′) = 1. (c) for Λ ⊂ K⸨X⸩ closed under ζ ↦ −ζ and ζ ↦ ζQ^{−1/2}, and Θr with Θr(ζ) − c·Θr(ζ′) = 1 on Λ: Ĝ(ζ) = 1 + (z/Q)Ĝ(ζQ^{−1/2}) − (z/Q²)Ĝ(ζQ^{−1}) with z = −ζ², where Ĝ is evaluated at the ζ that give z/Q and z/Q², as in the addendum.
- **Scope:** (a), (b) are power series in ζ over K⸨X⸩, which is the addendum's "as formal power series in ζ"; the addendum's 0 < |Q| < 1 for (b) follows by absolute convergence (Hi and Tt are entire in ζ). (c) is stated for ζ in a subset of K⸨X⸩, where Hi and Tt converge for every ζ, in place of a subset of ℂ^×; the complex statement is not formalised, but its proof is the same algebra from (b), at points where the series converge.
- **Verdict:** matches (for (c) in the formal setting).
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** (b) and (c) are now also stated over ℂ (`MockTheta.N23.n23_theorem86_b`, `_c`, `N23T86.lean`), for 0 < |Q| < 1 and every ζ (for (c), ζ in a set Λ as in the text). This removes the restriction to the formal setting noted above. Matches.

## v143 Theorem 140

- **Lean:** `theorem140_a` ("a", `K143T140.lean`), and now `MockTheta.V152.kf_theorem140_b` ("b, M29 (a) for k = 4 and the four weights", `K143T140b.lean`) and the whole `MockTheta.K2T140.theorem140` (`K2T140.lean`); status proved.
- **Statement:** for k = 2 (K′ = 0) and ℓ = 1, 2: M29 (a) in the form `M29a` (reviewed with Observation M29), and M29 (b) for all s and κ ≥ 1 (written κ + 1): (−1)^{s+1}(Q)_s(Q)_{κ}T³_ℓ[s, κ+1] = Σ_{ρ=1,2} s^{2E₃}X_s(ℓ, ρ)X̃_κ(1, 3 − ρ). I checked the exponent: with k = 2, 2(k − 1)ρ − k² + 1 = 2ρ − 3, which is Lean's 2ρ − 4 + 1, and k + 1 − ρ = 3 − ρ.
- **Scope:** K((s)), Q = s², any field. Proved as the case k = 2 of Theorem 143 (M29 for every k), not by the monomial computation of v143; the statement is the same. (b), the case k = 4 with the identification of K(i, 0), J(i, 0), U_i, V_i − (1 + Q)U_i as X̃ and the formulas for η_{ℓ,j}, is not tagged.
- **Re-review (23 Dec 2026, `7f36a51`):** (b) for k = 4: M29 (a) for all ℓ, s, κ; K(i, 0) = X̃_{2i}(1, 1), J(i, 0) = −X̃_{2i}(1, 3), U_i = X̃_{2i+1}(1, 2), V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4) for all i ≥ 0; and the monomials η_{ℓ,j} of M28 with the four closed forms of the addendum (ρ_j = 1, 3, 2, 4).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a)").

## v143 Corollary 20

- **Lean:** `corollary20_collapse` ("collapse", `K143T140.lean`), and now `MockTheta.V152.corollary20_det` ("det") and the whole `corollary20_whole` (`K143Det.lean`); status proved.
- **Statement:** for k = K′ + 2 and 1 ≤ ℓ ≤ k: R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ, with C_{ℓ,ρ} = `Cm`, 𝔐_ρ = `frakN k 1 ρ`, 𝔐³_ρ = `frakM3 k 0 ρ` (the definitions reviewed with Corollary 23 and Theorem 148: 𝔑_{1,ρ} is 𝔐_ρ of v143, and the weight φ₁ = x gives 𝔐³_ρ).
- **Scope:** K((s)), Q = s², 2 ≠ 0. det C = Q^{k(k−1)/4} was not formalised at the first review; it is now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** det C = Q^{k(k−1)/4} for every k, from the Macdonald identity of type C_n (proved in QSeries).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (the collapse)").

## v145 Lemma P119

- **Lean:** `lemmaP119_a` (`K145Misc.lean`), and now `MockTheta.V152.kf_lemmaP119_a` ("a"), `lemmaP119_b` ("b", `K145P119b.lean`) and the whole `lemmaP119` (`K145P119.lean`); status proved.
- **Statement:** s^{2κ} divides u_{−κ} (`uK κ`), that is ord_Q u_{−κ} ≥ κ; and every u_j (`uZ j`) is a power series in s.
- **Scope:** K((s)), Q = s², any field. The second claim is weaker than the addendum's u_j ∈ ℚ[[Q]]: Lean does not say that only even powers of s occur (the docstring says so). For the use made of (a), orders and convergence, the weaker form is enough. (b), the integrality and the degree bound of X_L(r, s), is not formalised.
- **Re-review (23 Dec 2026, `7f36a51`):** (a) now with "power series in Q": ord u_{−κ} ≥ κ, u_{−κ} ∈ K[[Q]] and u_j ∈ K[[Q]] for every j, which removes the weakening noted above. (b) X_L(r, s) ∈ ℤ[Q] for 1 ≤ r, s ≤ k, and deg X_L(r, s) ≤ (L² − (r − s)²)/4 for every integer r and 1 ≤ s ≤ k.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a), with 'a power series in Q' weakened").

## v145 Theorem 142

- **Lean:** `MockTheta.Paths.theorem142_a` ("a", `K145T142.lean`), `MockTheta.Bailey13.theorem142_b` ("b"), `MockTheta.V152.theorem142_c` ("c, the collapse"), `theorem142` ("a, b, and the collapse in c", `K145T142b.lean`), and now `MockTheta.N2.theorem142_c` ("c") and the whole `MockTheta.N2.theorem142` (`N2T142c.lean`); status proved.
- **Statement:** the six identities of (a) for all i ≥ 0, with Q = t², r = t and `XX` = X_L(r, s) for k = 3: X_{2i}(1, 1) + rX_{2i}(1, 3) = (−r; Q)_i, X_{2i+1}(1, 2) = X_{2i}(2, 2) = (−Q; Q)_i, X_{2i+1}(2, 3) + rX_{2i+1}(2, 1) = (−r; Q)_{i+1}, Q^{−i}X_{2i}(3, 3) + rQ^{1−i}X_{2i}(3, 1) = (−r; Q)_i, X_{2i+1}(3, 2) = Qⁱ(−Q; Q)_i.
- **Scope:** any field, t ≠ 0. r = Q^{1/2} is the addendum's convention in this section (v145 §3, "In this section r = Q^{1/2}"). (b), the six series as characters, and (c), the collapse for k = 3, are not tagged.
- **Re-review (23 Dec 2026, `7f36a51`):** (b) the six identities (Q)∞Z₁ = N(1, 2) + rQN(3, 2), (Q)∞Z₂ = rN(3, 4) + QN(1, 4), (Q)∞Z₃ = rN(3, 6) + Q³N(1, 6), (Q)∞ζ₁ = N(2, 2), (Q)∞ζ₂ = N(2, 4), (Q)∞ζ₃ = QN(2, 6) with N = N^{(3)} as in the statement; (c) R_{3,ℓ} = Σ_ρC_{ℓ,ρ}𝔐_ρ and R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρC_{ℓ,ρ}𝔐³_ρ. **Not stated:** the four identities 𝔘 = 𝔐₁ + r𝔐₃, 𝔘° = r𝔐₂, 𝔙 = r⁴𝔐³₁ + r⁵𝔐³₃, 𝔙° = Q𝔐³₂ that open (c) (the collapse is proved through Corollaries 20, 21 instead), although the tag is whole (open request above).
- **Re-review (23 Dec 2026, `245e6f6`):** the four identities 𝔘 = 𝔐₁ + r𝔐₃, 𝔘° = r𝔐₂, 𝔙 = r⁴𝔐³₁ + r⁵𝔐³₃, 𝔙° = Q𝔐³₂ are now stated, for every sequence x in place of the lattice values (𝔘[x] etc. of v135, 𝔐_ρ[x] of v143 with x_κ for u_{−κ}), hence in particular at x_κ = u_{−κ}; with the collapse at the lattice values. The open request of this morning is done; the tags were first narrowed to "c, the collapse" (`cb9ac1b`).
- **Verdict:** matches (re-reviewed 23 Dec 2026, twice; the four identities of (c) now stated).

## v147 Observation M33

- **Lean:** `kf_observationM33`, tagged whole, `lean/MockTheta/K147M33.lean`; status proved.
- **Definitions:** `km_S` = S(z); `km_π κ` = π_κ by the recurrence of the text, the image of a polynomial `kf_πP κ` ∈ ℤ[s] under the map ℤ → K (`kf_φ`); `kf_IsZ f`: f is the image of a series with integer coefficients under Q ↦ s².
- **Statement:** for every κ, u′_{−κ} = ½s^κCT[Θ·H_κ·E·S] has integer coefficients in Q (`kf_IsZ`), and u′_{−κ} = 2u_{−κ} + π_κ; π₂ = 3Q², π₃ = 5Q³ + 2Q⁴, π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶; π_κ = image of `kf_πP κ`, whose value at s = 1 is 2^κ − 1 (π_κ(1) = 2^κ − 1, since Q = 1 at s = 1); CT[½ΘES] = 2u₀ = −2P₁; H₁ = z + z⁻¹ and s·CT[½ΘES(z + z⁻¹)] = 2u₋₁ + Q = −2QP₃ + Q.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0. "A power series in Q with integer coefficients" is the image of a series in ℤ[[Q]], which is the addendum's claim. All clauses are now stated (the commit message mentions a qualification about powers of Q = s²; the formal statement `kf_IsZ` already says "a series in Q", i.e. only even powers of s).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; three clauses were missing on 22 Dec).

## v148 Lemma P125

- **Lean:** `lemmaP125_i`, `lemmaP125_ii` and the whole `lemmaP125`, `lean/MockTheta/K148P125.lean`; status proved.
- **Statement:** (i) for every w and y_κ = CT[wH_κ]: y_{κ+2} − s·y_{κ+1} − Q^{κ+1}y_κ = CT[w((z + z⁻¹ − s)H_{κ+1} − H_κ)]. (ii) M34 (a) for every κ ⟺ (α) P₁ = ½CT[ΘE·L(sz)], (β) QP₃ = ½s·CT[ΘE(z + z⁻¹)L(sz)], (γ) CT[ΘE·L(sz)((z + z⁻¹ − s)H_{κ+1} − H_κ)] = 2Q·s^κ for every κ ≥ 0. P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}.
- **Scope:** K[z, z⁻¹][[s]], Q = s²; (i) over any field (the addendum: w over ℚ), (ii) with 2 ≠ 0. Both sides of (ii) are proved in Lean, so the equivalence carries no information beyond them; it is still the addendum's statement.
- **Verdict:** matches.

## v148 Observation M34

- **Lean:** `kf_M34_a`, `kf_M34_b` (with `kf_M34_b_coeff`) and the whole `observationM34`, `lean/MockTheta/K148M34.lean`; status proved.
- **Statement:** (a) for every κ, u_{−κ} = −½s^κCT[ΘE·H_κ·L(sz)] = ¼s^κCT[ΘE·H_κ·g], g = −(L(sz) + L(s/z)) (`kf_g`). (b) Σ_κ H_κQ^{−κ/2}π_κ/(Q)_κ = E(S + L(sz) + L(s/z)) = E(S − g), so the coefficient of z^r in S − Π/E is that of g; and the coefficients g_r = CT(g·z^{−r}) = −Σ_{j<r} s^{r+2j(r−1−j)} for r ≥ 1, g_{−r} = g_r, g₀ = 0, with g₁, …, g₅ as listed.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; (a) for every κ (the text verified κ ≤ 60), (b) for every r (the text verified |r| ≤ 12).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; the two clauses missing on 22 Dec are now stated).

## v148 Corollary 24

- **Lean:** `MockTheta.ZS.corollary24_i` ("i", `K148C24.lean`), and now `corollary24_ii` ("ii") and the whole `corollary24` (`K148C24b.lean`); status proved.
- **Statement:** for every κ ≥ 0: for each m the double sum Σ_{a,b≥0} s^{2ab+n}θ_{n+κ−2m} (n = a + b + 1) converges to CT[ΘE·z^{κ−2m}·L(sz)], and u_{−κ} = −½s^κΣ_{m=0}^{κ}[κ; m]·CT[ΘE·z^{κ−2m}L(sz)]; in particular Σ s^{2ab+n}θ_n = 2P₁ and Σ s^{2ab+n+1}(θ_{n+1} + θ_{n−1}) = 2Q·P₃. These are the addendum's formulas with Q^{ab+n/2} = s^{2ab+n}.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; θ_N of Lemma P123 (`θN`), [κ; m] at Q. (ii) was not formalised at the first review; it is now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** (ii) with the dual sequence defined by Q^{−⌊κ/2⌋}u_{−κ} = Σ_{r≡κ}û_r[κ; (κ − r)/2] (v147 §1): û₀ = −½Σ_{a,b}Q^{ab+n/2}θ_n and û_r = −½Q^{[r odd]/2}Σ_{a,b}Q^{ab+n/2}(θ_{n+r} + θ_{n−r}) for r ≥ 1.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (i)").

## v150 Theorem 145

- **Lean:** `theorem145`, `lean/MockTheta/K145Misc.lean`; status proved.
- **Statement:** for k = 2, ℓ = 1, 2, β = 5 − 2ℓ: rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)}, rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}, with the rules of `Rule.lean` at the weights ψ₁ = 1, φ₃ = 1, φ₁ = x and q = 1/Q.
- **Scope:** K((s)), Q = s², 2 ≠ 0; the addendum's "as power series in Q". Proved as the case k = 2 of Corollary 27, not by the route of v150 (Rogers' identities and Lemma P83); the statement is the same.
- **Verdict:** matches.

## v150 Corollary 26

- **Lean:** `corollary26_a` ("a"), `corollary26_c` ("c", `K145Misc.lean`), `corollary26_b` ("b, (★) for 𝔲±", `K150Bridge.lean`), `corollary26_b_whole` ("b", `K150W.lean`), and now `MockTheta.M6.corollary26_d` ("d") and the whole `MockTheta.M6.corollary26` (`M6Cor26.lean`); status proved.
- **Statement:** (a) R_{2,ℓ} = −𝒩⁻_{(5,β)} and R^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}, which is M11 for k = 2 with T_{2,ℓ} = −𝒩⁻_{(5,β)}, T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)} (§0.8 of the theorems document, as in the addendum's proof). (c) Σ_{ρ=1,2}C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)} for r = 1, 2, 3, which is M30 (a) of v144 at k = 2 (α = 2k + 3 − 2r = 7 − 2r).
- **Scope:** K((s)), Q = s², 2 ≠ 0. (c) is proved as the case k = 2 of Theorem 146, not through Corollary 22 of v145. (b), (★) and its analogues, and (d), the relation (†) in the upper half plane, are not tagged.
- **Re-review (23 Dec 2026, `87dbba5`):** (b) with (★) of v104 and both analogues, (★₃) for 𝔴± and the one for 𝔳± (the F₃ rules of Theorem 111 solved for 𝔳±). (d) for every z with Im z > 0: N⁻ and the six rules applied to the remainders converge at e(z) (so ĉ(z) is defined), and ĉ(z) + z⁻¹W₂ĉ(−1/z) = m(z)Ψ₁(−z) − Ψ₂(−z) with Ψ_k(x) = F(x) − x⁻¹W_kF(−1/x), F(x) = −N_k(−x), the period function of v99 by its definition, m(z) as in Theorem 119 (below). The proof is the derivation of v108 §2 from N₂ = mN₁ + ĉ and Theorem 119, so the formal statement does not need the givens of the label (Theorem 108 (c) of v99, Theorem 103 of v96): with Ψ defined as the defect, they enter only to make Ψ an integral holomorphic on the cut plane, which (d) does not state.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a, c)").

## v151 Corollary 27

- **Lean:** `corollary27`, `lean/MockTheta/K151C27.lean`; status proved.
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ: (a) rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}, rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}. (b) R_{k,ℓ} = −𝒩⁻_{(2k+1,β)}, R^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}. (c) the collapsed forms Σ_ρ C_{ℓ,ρ}𝔐_ρ (weight 1), −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ with the weights φ₃ = 1 and φ₁ = x equal the same three cone sums: M30 (b) for these rows. M15 for the three series says that the rule equals the cone sum plus a Laurent polynomial; with the polynomial 0 this is (a).
- **Scope:** K((s)), Q = s², 2 ≠ 0. T_{k,ℓ}, T^{(3)}_{k,ℓ} are not separate definitions; they are the cone sums by §0.8, as in the addendum's proof, so (b) is stated with these right sides. The remark that (b) contains Observation M13 of v102 (k = 4, 5) is contained in the statement for every k.
- **Verdict:** matches.

## v151 Observation M36

- **Lean:** `MockTheta.KM.observationM36_a` ("a", `K151M36.lean`), and now `observationM36_b` ("b") and the whole `observationM36` (`K151M36b.lean`); status proved.
- **Statement:** (a) ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d for every integer d, the first relation of Theorem 150 of v156 (entry above).
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; every k ≥ 1 with 1 ≤ ρ ≤ k. The interpretation "theta functions of degree 2(k − 1)" is not stated. (b), the Ising table for k = 3, is Theorem 152 of v158 with the characters, and is not tagged here; the identification of χ₊, χ₋, (−Q; Q)∞ with the Ising characters is classical and not formalised.
- **Re-review (23 Dec 2026, `7f36a51`):** (b) for k = 3: (Q)∞ξ^{(1,ρ)}_d is Q^{d²/8}χ_{1,1} (d ≡ 0 mod 4) or Q^{(d²+4)/8}χ_{1,3} (d ≡ 2) for ρ = 1; Q^{(d²−1)/8}χ_{1,2} (d odd) for ρ = 2; Q^{d²/8}χ_{1,3} or Q^{(d²−4)/8}χ_{1,1} for ρ = 3; the other ξ_d vanish; χ the Ising characters of M(3, 4) normalised to begin with 1. "Theta functions of degree 2(k − 1)" in (a) remains an interpretation of the quasi-periodicity, which is stated.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a)").

## v89 Lemma P62

- **Lean:** `lemmaP62`, `lean/MockTheta/V89P62.lean`; status proved.
- **Definitions:** `ve_L B u z` = L₋₁u(z) = u(z) − (z/B)u(z/B) + (z/B²)u(z/B²), the operator of v89 (σu(z) = u(z/B)).
- **Statement:** if L₋₁u = 0 on an open U with U/B ⊆ U, u holomorphic on U, and ℓ(z/B) = ℓ(z) + 1 on U, then L₋₁[(z∂_z + ℓ)u] = (z/B²)u(z/B²) on U.
- **Scope:** broader than the addendum: ℓ is any function with σℓ = ℓ + 1, of which λ(−cz) with (λ1) is the case of v89 (the proof uses only (λ1)). u holomorphic on an open set stable under z ↦ z/B is the setting where z∂_z and σ commute; the addendum's u is meromorphic, and its identity is this one off the poles. The openness is needed to differentiate L₋₁u = 0.
- **Verdict:** matches.

## v92 Theorem 94

- **Lean:** `theorem94_a` ("a"), `theorem94_b_nonneg` ("b, k ≥ 0"), `theorem94_b_neg` ("b, k < 0"), `theorem94_b` ("b") (`V92T94b.lean`), `theorem94_c1`, `theorem94_c2`, `theorem94_c` ("c"), `lean/MockTheta/V92T94.lean`, and the whole `theorem94`; status proved.
- **Definitions:** Q = X⁴, Q^{1/4} = X (`pp`); Hi, Tt, Θ, Ĝ (`ve_Ghat`) as in V85T86 (reviewed under Theorem 86); `ve_C2` = 2C(ζ) = Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ), v92's definition of C times 2; `ve_M` = 𝔐 = (Q)∞Σ_{a,b≥1}Q^{ab}/(Q)_{a+b−1}, `ve_D` = 𝔇 = (Q)∞Σ_{a≥1}Q^{a²}/(Q)_{2a−1}; `ve_Zk k a b` = Q^{k(a−1)+ab}/(Q)_{a+b−1} with 1/(Q)_n = 0 for n < 0.
- **Statement:** (a) 2C(ζ) = −2(Q)∞Σ_{b≥a≥1}ζ^{2(a−1)}Q^{ab}/(Q)_{a+b−1} as power series in ζ. (b) for k ≥ 0, ε = ±1 and any Θr with Θr(±1) = ∓½Q^{1/4} and Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1 on the lattice ±Q^{j/2}: Ĝ at ζ = εQ^{k/2} (z = −Qᵏ) equals ½(Q)∞Σ_{a≥1}[Σ_{b≥a} + Σ_{b≥a+1−2k}]Q^{k(a−1)+ab}/(Q)_{a+b−1}. (c) Hi(−1)Tt(1) + Hi(1)Tt(−1) = −(𝔐 + 𝔇), that is C(1) = −½(𝔐 + 𝔇), and Ĝ(−1) = ½𝔐 for the rule at ±1.
- **Scope:** K⸨X⸩ in place of 0 < |Q| < 1, 2 ≠ 0 in K; (a) as power series in ζ (both sides converge for every ζ ∈ K⸨X⸩, so the values agree too; the addendum's "for all ζ ∈ ℂ" follows by absolute convergence, not formalised). In (b) the rule is a hypothesis on Θr, as in v85 §4 ("the rule" defines Ĝ on the lattice), and at ζ = ±Q^{k/2} both signs are covered. For k < 0 (`theorem94_b_neg`, k = −(j + 1)): Ĝ(−Qᵏ) = (Q)∞Σ_{a≥1}Σ_{b≥a}Q^{k(a−1)+ab}/(Q)_{a+b−1} − ½(Q)∞Σ_{a∈ℤ}Σ_{i=0}^{−2k}Q^{k(a−1)+a(a+i)}/(Q)_{2a+i−1}, the addendum's inner sum b = a, …, a − 2k written with b = a + i (range 2j + 3).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `f5255d5`; (b) for k < 0 added in `60b5afc`).

## v92 Theorem 95

- **Lean:** `theorem95_i` ("i", `V92T94.lean`), `theorem95_ii`, `theorem95_iii`, `theorem95_iv_M`, `theorem95_iv_D`, `theorem95_iv_C`, `theorem95_iv` (`V92T95.lean`), `theorem95_v_of` ("v, given the last clause of Theorem 96 (d)", `V92T96cd.lean`), `MockTheta.V92C.theorem95_v` ("v", over ℂ) and the whole `theorem95` (`V92T95W.lean`); status proved.
- **Statement:** (i) 𝔐 = Σ_{n≥0}Q^{−n(n+1)}[(Q)_n − (Q)∞Σ_{N=0}^{n}Q^{(n+1)N}/(Q)_N] as an X-adically convergent sum. (iii) 𝔐 = Σ_{j≥0}h_jD_j with h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j and D_j = Σ_{A,B>j}Q^{AB} (`ve_Dj`, A = a + 1 + j, B = b + 1 + j), as in v92 §0.
- **Scope:** K⸨X⸩, Q = X⁴, in place of 0 < |Q| < 1. The other three series were not formalised at the first review; they are now (below).
- **Re-review (23 Dec 2026, `7f36a51`):** now all five forms: (ii) 𝔐 = Σ_{m≥1}w_mΦ_{m−1}, w_m = (Q)∞Q^{m²}/(Q)_m², Σw_m = 1; (iv) 𝔐 = ΣQ^{A²}(1 + Q^A)/(1 − Q^A)H_{A−1}, 𝔇 = ΣQ^{A²}H_{A−1}, C(1) = −ΣQ^{A²}H_{A−1}/(1 − Q^A) (stated for 2C(1) = Hi(−1)Tt(1) + Hi(1)Tt(−1)); (v) 𝔐 = (Q)∞⁻¹ΣQ^{m²}J_m/(Q)_m, formally given 𝔐 = F̃′(1)/(Q)∞², and over ℂ unconditionally (Theorem 96 (d) is formalised).
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (i, iii)").

## v92 Corollary 1

- **Lean:** `corollary1`, `lean/MockTheta/V92T94.lean`; status proved.
- **Definitions:** `ve_ct (n, ν)` = (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}; `ve_O`, `ve_Bd` the sums over the open cone |10n + 3| < |6ν + 1| and over its boundary, as X-adic sums.
- **Statement:** (2C(1) = 2·open cone) ⟺ open cone = −½(𝔐 + 𝔇); and if the boundary sum is 𝔇, then (2C(1) = 2·open cone ∧ 𝔇 = boundary) ⟺ open cone + ½·boundary = −½𝔐. The first is Observation M2 (i) of v85 ⟺ the cone statement; the second is "M2 ⟺ P = −½𝔐", P = open cone + ½·boundary (the weights of P in v92 §0).
- **Scope:** K⸨X⸩, Q = X⁴, 2 ≠ 0. The second sentence takes the boundary identity as hypothesis, as the addendum's "if" does (it is Theorem 118 of v107).
- **Verdict:** matches.

## v149 Corollary 25

- **Lean:** `corollary25`, `lean/MockTheta/K149C25.lean`; status proved.
- **Statement:** for every κ ≥ 0, Q^κ(Q)∞Σ_{n≥1}γ_n(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ = −Q^{κ/2}Σ_{m=0}^{κ}[κ; m]Σ_{n≥1}γ_nQ^{n/2}θ_{n+κ−2m}, with 1/(Q)_N = 0 for N < 0, the sums over n as `HasSum`s; and for κ = 0, (Q)∞Σγ_nQⁿ/(Q)_n = −Σγ_nQ^{n/2}θ_n = −2P₁.
- **Scope:** K[[s]], Q = s², 2 ≠ 0; θ_N of Lemma P123, P₁ = 𝒩⁻_{(3,1)}. The proof goes through Theorem 213 of v201 instead of Lemma P80 of v102; the statement is the addendum's.
- **Verdict:** matches.

## v157 Lemma P151

- **Lean:** `lemmaP151`, `lean/MockTheta/K157P151.lean`; status proved.
- **Definitions:** `km_𝒜` = 𝒜 = Σ_jQ^{10j²+2j}(z^{−10j} − z^{−10j−2}) + s³Σ_jQ^{10j²+8j}(z^{−10j−3} − z^{−10j−5}) and `km_sℬ` = s·ℬ, ℬ = Σ_jQ^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + s⁻¹Σ_jQ^{10j²+4j}(z^{−10j−1} − z^{−10j−3}). I checked the four exponents in s (20j² + 4j, 20j² + 16j + 3, 20j² + 12j + 1, 20j² + 8j) and the shifts against v157 §0. `aSeq`, `bSeq` are a_κ, b_κ of v104 (x_{κ+2} = Q^{κ+2}x_κ + Qx_{κ+1}, (1, 0), (0, 1)).
- **Statement:** a_κ = s^κCT[𝒜H_κ] and b_κ = s^{κ−1}CT[(sℬ)H_κ] = s^κCT[ℬH_κ] for every κ ≥ 0.
- **Scope:** K((s)), any field, Q = s²; ℬ is written as s⁻¹·(sℬ) because of its term s⁻¹.
- **Verdict:** matches.

## v157 Lemma P152

- **Lean:** `lemmaP152`, `lean/MockTheta/K157P152.lean`; status proved.
- **Definitions:** `km_rr m` = r_m of v158: r_{−μ} = h(μ) = Σ_{n≥0}(−1)ⁿQ^{n(n+1)/2+nμ} for μ ≥ 0 and r_m = Q^mh(m) for m ≥ 1. The addendum's h(x) for negative x is r_{−x}: by the triple product Σ_{n∈ℤ}(−1)ⁿQ^{n(n+1)/2+nμ} = 0, so h(−m) = −Σ_{n≥1}(−1)ⁿQ^{n(n−1)/2+nm} = r_m (I checked this identity).
- **Statement:** for d = ρ − 1 + 2u: (Q)∞³ξ_d = Σ_iN_{d+2i}r_{−i} (the addendum's Σ_eN_eh((e − d)/2) with e = d + 2i) = Σ_j(Q^{(k+1)j²−ρj}r_{u+(k+1)j} − Q^{(k+1)j²+ρj}r_{u+ρ+(k+1)j}). With d = ρ − 1 + 2u the addendum's arguments are −(u + (k+1)j) and −(u + ρ − (k+1)j); the second family is indexed by −j.
- **Scope:** K[[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k; Lemma P153 of v158 is proved, not assumed.
- **Verdict:** matches.

## v157 Theorem 151

- **Lean:** `theorem151`, `lean/MockTheta/K157T151.lean`; status proved.
- **Statement:** (i) 𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_dξ^{(r)}_dα(d), ξ^{(r)}_d = Σ_{i<r}ξ_{d−(r−1)+2i}, and the same for b with s⁻¹·(sℬ). (ii) for k ≥ 2 and F = 𝒜 or sℬ: CT[F·𝒳_{r,ρ}] = Σ_{d₀<2k−2}T_{d₀} with T_{d₀} = Σ_nξ_{d₀}Q^{(k−1)n²+d₀n}Σ_{i<r}[z^{−(d₀+2(k−1)n+r−1−2i)}]F, which is ξ_{d₀}𝔞_{r,d₀}. (iii) Σ_ρC_{ℓ,ρ}𝔑_{r,ρ}[a] = CT[𝒜·U_{r−1}·𝒟_ℓ], the same for b, and [z^{d+2(k−1)}]𝒟_ℓ = Q^{d+k−1}[z^d]𝒟_ℓ, which is 𝒟_ℓ(Qz) = Q^{1−k}z^{−2(k−1)}𝒟_ℓ(z) coefficientwise.
- **Scope:** K((s)), 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k, every r (r = 0 included); 𝔑_{r,ρ}[x] = Σ_κs^{−κ}Y_κ(r, ρ)x_κ/(Q)_κ (`km_Nx`), the definition of v157 §0; C_{ℓ,ρ} = `Cm`.
- **Verdict:** matches.

## v158 Corollary 31

- **Lean:** `corollary31`, `lean/MockTheta/K158Cor31.lean`; status proved.
- **Statement:** (a) k = 2, ρ = 1, 2: (Q)∞ξ_{ρ−1} = 1, and (Q)∞·CT[F·𝒳_{r,ρ}] = Σ_nQ^{n²+(ρ−1)n}Σ_{i<r}[z^{−(ρ−1+2n+r−1−2i)}]F for F = 𝒜, sℬ, that is 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞ and likewise for b. (b) k = 3: 2(Q)∞ξ₀ = (−s; Q)∞ + (s; Q)∞ and 2(Q)∞ξ₂ = s((−s; Q)∞ − (s; Q)∞) for ρ = 1, which are ξ₀ = χ₊/(Q)∞, ξ₂ = Qχ₋/(Q)∞; the corresponding values for ρ = 2, 3; the other ξ_{d₀} vanish; and the expansion of Theorem 151 (ii) with these values.
- **Scope:** K((s)) and K[[s]], 2 ≠ 0, Q = s², every r ≥ 0; χ± enter through their definitions in (−s; Q)∞, (s; Q)∞. The remark that this covers rows 2 and 3 of k = 3 is not a statement.
- **Verdict:** matches.

## v33 Lemma B

- **Lean:** `MockTheta.T4.lemmaB`, `lean/MockTheta/T4033.lean`; status proved.
- **Definitions:** x₀ = −h/k (`t4_lbx`), A(z; q) = [0, 1/(zq²); 1, −1/q] (`t4_lbA`), C_b(a, x) = [p, −p/T; −1, 0] with p = e^{−πi/x}, T = e^{πi(2a−1)/x} (`t4_lbC`, `t4_lbp`, `t4_lbT`), as in v33.
- **Statement:** for coprime h, k ≥ 1 there is no B̂ : ℂ → GL₂(ℂ) with B̂(a + x₀) = B̂(a)·A(e^{2πia}; e^{2πix₀}) and B̂(a + 1) = C_b(a, x₀)·B̂(a) for all a.
- **Scope:** over ℂ, as in the addendum. The paragraph after the proof (x₀ = +h/k, numerics) is not part of the statement.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `1ef7dd3`):** a second proof, `n58_lemmaB`, for all integers h, k ≥ 1 (coprimality not needed). Matches.

## v38 Observation W

- **Lean:** `MockTheta.T2.observationW`, `lean/MockTheta/T2V38.lean`; status proved.
- **Definitions:** M = (√(2/60)·sin(πab/60))_{1≤a,b≤59} (`t2_M`), u₁, u₇ the sign vectors of the characters χ₁, χ₇ (`t2_u1`, `t2_u7`), 𝒮 = (2/√5)[s₂, s₁; s₁, −s₂] (`t2_SS`).
- **Statement:** for every coordinate b: M u₁ = −(𝒮₁₁u₁ + 𝒮₂₁(−u₇)) and M(−u₇) = −(𝒮₁₂u₁ + 𝒮₂₂(−u₇)): M maps span(u₁, u₇) to itself and is −𝒮 in the basis (u₁, −u₇).
- **Scope:** over ℝ, exact. The remarks after the statement (the uniqueness of u₁ among the 128 sign patterns, found by a search; the interpretation as a Weil-type S-matrix) are not stated; they are commentary, not part of the bold statement.
- **Verdict:** matches.

## v60 Theorem 43

- **Lean:** `MockTheta.T2.theorem43`, `lean/MockTheta/T2V76.lean`; status proved.
- **Definitions:** Θ₁, Θ₂, B₀, B₁, φ = Σt^{n²}, Π = (−t; t²)∞ as in v59/v60, with t the variable `Q` of K⸨X⸩.
- **Statement:** Θ₁ = φB₁/Π and Θ₂ = φB₀/Π, the identities (I1).
- **Scope:** formal, over a field with 2 ≠ 0 and a base Q; the addendum's power series convergent in |t| < 1 are these series. The proof is v76's (Theorem 73), not v60's modular argument, as the addendum's note of 1 Dec allows.
- **Verdict:** matches.

## v73 Proposition U

- **Lean:** `MockTheta.V76.propositionU_formal` (formal, `V76T72F.lean`) and `MockTheta.V76C.propositionU` (tagged "over ℂ, not as series in Q", `V76T72e.lean`); status proved.
- **Statement:** Υ₀ = −(Q²; Q²)∞Σ_k(−1)ᵏQ^{(k+1)²}/(Q; Q)_{2k+1} and Υ₁ = (Q²; Q²)∞Σ_k(−1)ᵏQ^{k²}/(Q; Q)_{2k}, formally and for complex 0 < |q| < 1. With the frame of v72, Q^{1/4}h_o and h′_e are these two sums (v76, Corollary to Theorem 72), so this is Υ₀ = −(Q²; Q²)∞Q^{1/4}h_o, Υ₁ = (Q²; Q²)∞h′_e.
- **Scope:** Υ_i are the lattice sums of v73/v76. The first form, 𝐯₁ = −iQ^{−1/8}(Q²; Q²)∞U₋, is the addendum's restatement in the integral picture and is not stated.
- **Verdict:** matches.

## v76 Lemma P45

- **Lean:** `lemmaP45_a` (on the annulus, `V76T72c.lean`), `lemmaP45_a_whole` ("a"), `lemmaP45_b` ("b", `V76P45b.lean`) and the whole `lemmaP45`; status proved.
- **Statement:** for 0 < |t| < 1, q = t², z ≠ 0 off q^ℤ: the Appell–Lerch series B(z) converges to (q; q)∞(q²; q²)∞j(qz²; q²)/j(z; q), and K(z) to c_Kj(−z; q)j(tz; q)/j(z; q), with j(z; q) ≠ 0.
- **Scope:** over ℂ; "as meromorphic functions of z ∈ ℂ ∖ {0}" is read as equality off the poles z ∈ q^ℤ, where both sides are defined.
- **Verdict:** matches.

## v76 Theorem 73

- **Lean:** `MockTheta.T2.theorem73_a` ("a, second statement"), `theorem73_c` ("c") (`T2V76.lean`), `MockTheta.V76C.theorem73_a` ("a"), `theorem73_b` ("b") and the whole `theorem73` (`V76T73C.lean`); status proved.
- **Statement:** (a) Σ_Iz^It^{I²}𝔑_I = (q/z; q)∞j(−tz; q) for complex 0 < |t| < 1, z ≠ 0, and the closed form of 𝔑(t^{2I+1}) for all I ∈ ℤ (formal); (b) Σ_Iz^It^{I²}Θ^{(I)} = (q/z; q)∞K(z) for |q| < |z| < 1; (c) the closed form of Θ^{(I)} for all I (formal).
- **Scope:** the closed forms in K⸨X⸩ (any field, 2 ≠ 0 for (c)); the generating functions over ℂ.
- **Verdict:** matches.

## v78 Proposition V

- **Lean:** `MockTheta.T2.propositionV`, `lean/MockTheta/T2V78.lean`; status proved.
- **Definitions:** σ^h (`t2_σh`) and ĉ (`t2_chat`) are the series of v77/v78 in K[[X]], with Q = X² in the products.
- **Statement:** 2(−Q; Q)²∞σ^h = −4ĉ, and for every E, ĉ − 2(−Q; Q)²∞·E·σ^h = ĉ(1 + 4E), which is the "hence" (the constant of Theorem 75 (b) for the solution W + E·s^h).
- **Scope:** formal, 2 ≠ 0; E an arbitrary series, which covers E(Z).
- **Verdict:** matches.

## v78 Theorem 76

- **Lean:** `theorem76_a`, `theorem76_b`, `theorem76_c`, `theorem76_d_first` (`T5078.lean`), `theorem76_d` and the whole `theorem76` (`T5078d.lean`); status proved.
- **Definitions:** ν_i, Υ_i, Ψ_i the lattice sums of v76 over ℂ (`cnu`, `cUps`, `cPsi`), σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q; Q)∞, (R): G_{i+2} + Q^{i+1}G_{i+1} + QⁱG_i = 1, c_n, h_n the coefficients of the two divergent series (`cF`, `cH`), U±, 𝒮, Λ as in v72–v78.
- **Statement:** for 0 < |Q| < 1: (a) ν, Υ solve the homogeneous equation and Ψ the inhomogeneous one, their Casoratian is (Q; Q)∞Q^{−i(i+1)/2} ≠ 0, G solves (R) iff Ψ\* solves L(Ψ\*) = σ, the solutions of the latter are Ψ + aν + bΥ, and so the solutions of (R) are the G_i of §0 item 2 (a). (b) every solution has G_i = Σ_{n<N}c_nz_iⁿ + O(|Q|^{Ni}), z_i = −Qⁱ, with one constant for all i ≥ 0. (c) z_{−I}G_{−I} = −½ + (−1)^I bJ₁/(2(−Q; Q)∞) + O(|Q|^I); for b = 0 the expansion Σh_nz^{−n} to every order; for b ≠ 0 the sequence z_{−I}G_{−I} has no limit, so no expansion in powers of 1/z. (d) both expansions hold iff b = 0, and (G₀, G₋₁) = X_aU₊ + YU₋ with Y = (−Q; Q)∞(½ + Λ), X_a = 𝒮/(Q²; Q²)∞ − ½a(Q; Q²)²∞ (and, for general b, Y + ½b(Q; Q)∞).
- **Scope:** over ℂ, as in the addendum.
- **Verdict:** matches.

## v86 Theorem 87

- **Lean:** `MockTheta.N23.n23_theorem87_a`, `_b`, `_c` and the whole `n23_theorem87`, `lean/MockTheta/N23T87Mero.lean`; status proved.
- **Statement:** for a direction d ∉ B^ℤ, B = Q^{1/2}:
  - (a) Θ_d(ζ) − ζQ^{−3/4}Θ_d(ζQ^{−1/2}) = 1, so Ĝ_d is a meromorphic solution of the equation of 𝒢 at 1/q, with poles at most on −d^{−2}Q^{ℤ+1/2};
  - (b) Θ_d(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²Θ_{1/d}(1/ζ) = 0, and the values ∓½Q^{1/4} at ζ = ±1;
  - (c) 𝒯̂_d as a Nahm sum with Appell–Lerch weights.
  - As in v86 §0 item 1.
- **Scope:** the whole theorem, over ℂ. The text has "given three classical properties of m"; these are proved in the Appell–Lerch library (`QSeries.AppellLerch`).
- **Verdict:** matches.

## v89 Observation M7

- **Lean:** `MockTheta.N23.n23_obsM7` (`N23T92.lean`) and `n23_obsM7_tau` (part "the statements about tau", `N23Tau.lean`); status proved.
- **Statement:**
  - Ĝ_d = 𝒰_μ + τ(d)R_μ, with μ = d²Q^{1/2} and τ(d) = λ_{Q^{1/2}}(d) − ½ − λ_Q(μ);
  - τ is elliptic in d for the base Q^{1/2}, τ(1/d) = −τ(d), τ(−1) = 0, τ(±i) ≠ 0.
  - As in v89 §0 item 3.
- **Scope:** the whole observation (numerical in v89, proved in v90 as Theorem 92).
- **Verdict:** matches.

## v90 Lemma P66

- **Lean:** `MockTheta.N23.n23_lemmaP66`, `lean/MockTheta/N23P66.lean`; status proved.
- **Statement:** D(d, z) holomorphic on {d, z ≠ 0, d²rz ∉ −Q^ℤ}, with D(rd, z) = D(d, z) and L₋₁D = 0 in z, is 0. As in v90 §0 item 3.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v90 Theorem 92

- **Lean:** `MockTheta.N23.n23_theorem92`, `lean/MockTheta/N23T92.lean`; status proved.
- **Statement:** for d ∉ r^ℤ with μ = d²r ∉ Q^ℤ: Ĝ_d(z) = 𝒰_μ(z) + τ(d)R_μ(z), τ(d) = λ_r(d) − ½ − λ(μ); equivalently Ĝ_d = K₁ − (z∂_z + λ(−μz) − λ_r(d) + 1)R_μ. As in v90 §0 item 1.
- **Scope:** the whole theorem. The consequences listed in v90 §0 item 2 are not separate results.
- **Verdict:** matches.

## v90 Lemma P64

- **Lean:** `MockTheta.V90.lemmaP64`, `lean/MockTheta/V90P64.lean`; status proved.
- **Definitions:** R_μ = K(z; μ, −1)/J with K(z; μ, E) = z⁻¹Σ_nφ̂_E(μQ^{−n})/θ₁(μQ^{−n}z) as in v89 (`ve_RA`), Ψ(μ, x) the bilateral series of v90 (`ve_Ψ`), θ₁(x) = j(−x) (`jacobiThetaOne`).
- **Statement:** R_μ(z) = −μΨ(μ, μz)/(θ₁(μz)(μ; Q)∞).
- **Scope:** in K⸨X⸩ with μ = m, z = c constants of K, m ≠ 0, 1, c ≠ 0, mc ≠ −1 (so that (μ; Q)∞ and θ₁(μz) are nonzero). The addendum's identity of functions of (μ, z) is stated for constant μ, z, as identities of series in Q; Lemma P65, where μ = Q^{1/2}, is proved separately.
- **Verdict:** matches (for μ, z independent of Q).
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** now also over ℂ (`MockTheta.N23.n23_lemmaP64`, `N23P64.lean`): R_μ(z) = −μΨ(μ, μz)/(θ₁(μz)(μ; Q)∞) as functions of complex μ, z, with the absolute convergence of the bilateral Ψ for every w ≠ 0. This removes the restriction to μ, z independent of Q. Matches.

## v90 Lemma P65

- **Lean:** `MockTheta.V90.lemmaP65`, `lean/MockTheta/V90P65.lean`; status proved.
- **Statement:** with Q = X⁴, r = Q^{1/2} = X², z = −ζ²: R_r(z) = ½J[Hi(−ζ)/j_r(−ζQ^{−1/4}) + Hi(ζ)/j_r(ζQ^{−1/4})], the formula of §0 item 4.
- **Scope:** K⸨X⸩, 2 ≠ 0, ζ of valuation 1 (for example ζ ∈ K^×), the case where all the series converge X-adically; the addendum's identity of Laurent series in ζ² after clearing denominators is this one at every such ζ.
- **Verdict:** matches.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** now also over ℂ (`MockTheta.N23.n23_lemmaP65`, `N23P65.lean`), the connection formula at μ = Q^{1/2} for complex Q and ζ. Matches.

## v92 Theorem 96

- **Lean:** formal parts `MockTheta.V92.theorem96_a` ("a"), `theorem96_b` ("b") (`V92T96.lean`), `theorem96_c_formal`, `theorem96_d_formal` (`V92T96cd.lean`); over ℂ `MockTheta.V92C.theorem96_c` ("c"), `theorem96_d` (without the meromorphy), `theorem96_d_whole` ("d") and the whole `theorem96` (`V92CT.lean`, `V92CM.lean`); status proved.
- **Definitions:** F(x) = Σ_{a,b≥1}x^{a−b}Q^{ab}(Q^{a+b}; Q)∞ (`cF`, `ve_F`), F̃ = (1/x; Q)∞(xQ; Q)∞F (`cFtl`), its extension G = Σf_k(xᵏ − x^{−k−1}) (`cG`) with f_k as in (c), 𝔐, 𝔇, H_i as in v92; `cFm` is the meromorphic continuation of F (G divided by the two products).
- **Statement:** over ℂ, 0 < |q| < 1: (a) absolute convergence on the annulus, F(1/x) = F(x), F(1) = 𝔐, constant term 𝔇; (b) the functional equation for 1 < |x| < |q|⁻¹; (c) G is holomorphic on ℂ ∖ {0}, equals F̃ on the annulus, is the sum of its series at every x ≠ 0, and satisfies the two functional equations; (d) F (as `cFm`, which equals F on the annulus off x = 1) is meromorphic on ℂ ∖ {0}, analytic off q^{±i}, with at most simple poles there; G(qⁱ) = (−1)ⁱq^{i(i−1)/2}(q)∞²H_{i−1}; F̃′(1) = (q)∞²𝔐; Σ(2k + 1)f_k = (q)∞²𝔐. The formal versions in K⸨X⸩ state (a)–(c) for x of valuation e^t, |t| ≤ 3, and the values in (d).
- **Scope:** over ℂ as in the addendum, plus the formal analogues.
- **Verdict:** matches.

## v101 Observation M11

- **Lean:** `MockTheta.V152.observationM11`, `lean/MockTheta/K101M11.lean`; status proved.
- **Definitions:** `kf_M11 K K′`: for k = K′ + 2 and all 1 ≤ ℓ ≤ k, R_{k,ℓ} = −𝒩⁻_{(2k+1,β)} and R^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}, β = 2k + 1 − 2ℓ, that is R = T and R^{(3)} = T^{(3)} with the cone sums of §0.8 (as reviewed under Corollary 27).
- **Statement:** `kf_M11 K 0 ∧ kf_M11 K 1`: the ten identities for k = 2, 3.
- **Scope:** K((s)), Q = s², 2 ≠ 0; from Corollary 27 of v151, as the addendum's label says. The remarks are not statements.
- **Verdict:** matches.

## v102 Observation M13

- **Lean:** `MockTheta.V152.observationM13`, `lean/MockTheta/K101M11.lean`; status proved.
- **Statement:** `kf_M11 K 2 ∧ kf_M11 K 3`: R_{k,ℓ} = T_{k,ℓ}, R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ} for k = 4, 5 and 1 ≤ ℓ ≤ k.
- **Scope:** as Observation M11.
- **Verdict:** matches.

## v105 Lemma P85

- **Lean:** `MockTheta.K105.lemmaP85`, `lean/MockTheta/K105P85.lean`; status proved.
- **Statement:** over ℚ, with the map (M, Y, X) ↦ (S, Y′, X′) of the addendum: 14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′² and Y − X = −(Y′ + X′); the inverse map is the addendum's, and the matrix has determinant −1.
- **Scope:** exact over ℚ. The consequences in the text after the statement (equivalence over ℚ, the axis on the wall) and the box verification are not stated; the first is the identity itself.
- **Verdict:** matches.

## v106 Lemma P86

- **Lean:** `MockTheta.M3.lemmaP86` (tagged "with the SL₂(ℤ)-index m in place of 2μ", `M3Valence.lean`) and `MockTheta.M4.lemmaP86_exact` (`M4Valence.lean`); status proved.
- **Statement:** for N ≥ 3, k ≥ 0 and f ≠ 0 a modular form of weight k on Γ(N) (Mathlib's `ModularForm`, holomorphic on the upper half plane and at all cusps, which is the addendum's hypothesis on every f|_kδ): [SL₂(ℤ) : Γ(N)] = 2μ with μ = [PSL₂(ℤ) : Γ̄(N)], and ord_∞ f ≤ kμ/(12N). The first version states 2N·ord_∞ f ≤ ⌊km/12⌋, slightly stronger.
- **Scope:** k ≥ 0 in place of k ≥ 1 (broader). Serre's valence formula is Mathlib's, not cited.
- **Verdict:** matches.

## v106 Theorem 116

- **Lean:** `MockTheta.M4.theorem116`, `lean/MockTheta/M4Theorem116.lean`; status proved.
- **Definitions:** with Q = `pp`: T_a (`Tser a`), N(r, s) (`NRS r s`) and f(a) (`fser a`) are the unary theta series of v106 §1 (with the powers Q^{−c} of the completed squares dropped, as in the table); R₁, R₃ the rule sums with the sequences a, b of v104.
- **Statement:** the eight identities of the table of §2, row by row (I compared each row, with the order of the two terms on the left changed in rows 3 and 7), and the table of §0 item 2: (Q)∞𝒜\*, (Q)∞ℬ\* for F₁, F₃ and ℓ = 1, 2, which is Observation M14 ("Hence Observation M14 holds").
- **Scope:** formal. The proof checks the identities through the valence bound of Lemma P86 and Schoeneberg's theorem, both formalised, and a kernel computation, so (S) and (V) are no longer inputs; Corollary 8 and Theorem 118 are formalised too.
- **Verdict:** matches.

## v106 Theorem 117

- **Lean:** `MockTheta.M4.theorem117`, `lean/MockTheta/M4Theorem116.lean`; status proved.
- **Statement:** (Q)∞𝒜\*, (Q)∞ℬ\* for the components with α = 3 (rule(A₃(2, ℓ)), `RA3`): ℓ = 1: f(9) + Qf(19), −Q⁻¹f(5); ℓ = 2: −f(5), Qf(23) + Q³f(33). This is the table of §0 item 2.
- **Scope:** formal; as Theorem 116.
- **Verdict:** matches.

## v111 Lemma P93

- **Lean:** `MockTheta.V111.lemmaP93_k2` ("k = 2, series identities"), `lemmaP93_k3` ("k = 3, values of Φ₊"), `lemmaP93_k1` ("k = 1, values of Φ₋") and `lemmaP93` ("series identities"), `lean/MockTheta/V111P93.lean`; status partial.
- **Statement:** with Q̃ = X⁴, p = Q̃^{1/2} = X² and i ∈ K with i² = −1: (k = 2) 𝔇(±Ỹ₀) = D_e ∓ i(−1)ʲD_o for Ỹ₀ = −i(−1)ʲQ̃^{1/4−N} and every j, N, and the values of D_e, D_o for N = 0, 1 (X₁, χ, χ₁, X at Q̃); (k = 3) the four values of Φ₊; (k = 1) the two values Φ₋(±ip^{1/2}).
- **Scope:** formal, 2 ≠ 0. **Not formalised** (as the tags say): the formula for 𝒞₂(u_{j,0}) with the A_t, which the addendum derives "by (C₂) (a derivation, verified)", and the arguments of Φ± in terms of m, t, j.
- **Verdict:** matches in part (the series identities), as the tags state.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. The two missing parts are stated in `N22P93.lean`. `n22_C2_special` gives the formula for 𝒞₂(u_{j,0}) with the series Σ A_t and Σ(−1)^t A_t, including their convergence (a derivation in the text, now proved). `n22_lemmaP93_arguments` gives the arguments of Φ± at u_{j,N}, with Ỹ₀ = −i(−1)^j Q̃^{1/4−N}, as in (C₁), (C₃). Matches, whole.

## v113 Lemma P94

- **Lean:** `MockTheta.V113.lemmaP94_i`, `_ii`, `_iii`, `_iv` and the whole `lemmaP94`, `lean/MockTheta/V113P94.lean`; status proved.
- **Statement:** the four items of §0 item 1: (i) S₊ = G(1), S₋ = −G(−1), G(ε) = Σ_sw_sℱ(εp^{−s}), A = (1, −½; −½, ½) inverts (2, 2; 2, 4) and the exponent is ½nᵀAn + (r/2 + s/4); (ii) the functional equation of ℱ for every y; (iii) G(ε) = α_εℱ(ε) + β_εℱ(ε/p) + γ_ε with α, β, γ as in §0; (iv) the three values of ℱ; with the convergence of every series.
- **Scope:** formal power series in p = X, as the addendum says ("all sums converge as formal power series in p").
- **Verdict:** matches.

## v115 Lemma P96

- **Lean:** `MockTheta.V115.lemmaP96_i` … `lemmaP96_v` and the whole `lemmaP96`, `lean/MockTheta/V115P96.lean`; status proved.
- **Statement:** (i) for v(z) ≤ e⁻¹: (1 − z)f(z) = 1 − pzf(p²z) and f(z) = (p; p²)∞Σ_jpʲ/((p²; p²)_j(1 − zp^{2j})); (ii) for v(y) > e⁻¹: ℱ̃(y) = −(1 − p)y⁻¹f(−p/y) = (1 − p)Σ_{n≥1}(−1)ⁿp^{n−1}(p; p²)_{n−1}y^{−n}; (iii)–(v) the three forms of G′(ε), with a_n = a_{n+2} + p^{n+2}a_{n+1} and a_n → 1.
- **Scope:** formal, p = X; the addendum's |z| < 1 and |y| > |p| are the X-adic conditions v(z) < 1 (here ≤ e⁻¹, which for elements of K⸨X⸩ is the same) and v(y) > v(p).
- **Verdict:** matches.

## v116 Lemma P97

- **Lean:** `MockTheta.V116.lemmaP97_i`, `lemmaP97_ii` and the whole `lemmaP97`, `lean/MockTheta/V116P97.lean`; status proved.
- **Statement:** (i) with i² = −1 in K: a_n(−p₀) = ½Σ_σ(1 − σi(−1)ⁿ)W(σip₀^{n+1}) for every n ∈ ℤ (p₀ = X). (ii) G(ε) = Σ_rε^rc_ra_{−r−1} with c_r = p^{r²+r}/(p³; p²)_r; at p = −p₀, c_r = p₀^{r²+r}/(−p₀³; p₀²)_r; and for real x → 1, x^{r²+r}/(−x³; x²)_r → 2^{−r}.
- **Scope:** formal in p₀ (the addendum: 0 < |p₀| < 1; the identities are of convergent power series), 2 ≠ 0, i ∈ K a hypothesis. The limit as p₀ → 1 is stated for real x, which is how the addendum uses it.
- **Verdict:** matches.

## v117 Lemma P98

- **Lean:** formal: `MockTheta.V117.lemmaP98_i` … `lemmaP98_iv` and `lemmaP98` ("formal identities", `V117P98.lean`); over ℂ: `MockTheta.V117C.lemmaP98_iii_analytic`, `lemmaP98_iv_analytic` and the whole `lemmaP98_whole` (`V117P98C.lean`); status proved.
- **Statement:** (i) for v(T) ≤ 1 and every Y the two series for F(T, Y) converge to the same sum, G′(ε) = −ε(1 − p)F(ε, p), (A) and (B) hold, and every power series in T satisfying (B) has the coefficients (−1)ⁿpⁿ(p; q)_nω₀(pⁿY). (ii) (C), (D), (E), (F), the decomposition by the fundamental solutions X_n, Y_n, F₁ = Ω₁U + Ω₀V, LU = 1, LV = (p² − p)T. (iii) (G), (H), (I), convergence of (H) off the poles, (J), (K), the Taylor coefficients h_N; over ℂ for 0 < |p| < 1: (G), (H) for |Tp| < 1, (I) for |pu²| < 1, the sum F̂ of (H) holomorphic off T = −p^{−r}, meromorphic, with at most simple poles there, F̂ = F for |Tp| < 1, and ℋ = (−Tp; p)∞F entire in (T, Y). (iv) F = F_e + F_o with the pole expansions over odd, even r, the system for ℋ_e, ℋ_o, their Taylor coefficients and the two difference relations; over ℂ, F̂_e, F̂_o holomorphic off the respective poles and ℋ_e, ℋ_o entire.
- **Scope:** formal parts with p = X and v(T) ≤ 1 (the addendum's |Tp| < 1); analytic parts over ℂ, as in the addendum.
- **Verdict:** matches.

## v118 Lemma P99

- **Lean:** `MockTheta.V119.lemmaP99_i` ("i, the identity for every Y", formal), `MockTheta.V118C.lemmaP99_i` ("i", over ℂ), `MockTheta.Z7.lemmaP99_ii` ("ii, given Theorem 120"), `MockTheta.V118C.lemmaP99_iii` ("iii"), and now `MockTheta.Z9.z9_lemmaP99_ii` ("ii") and the whole `z9_lemmaP99` (`Z9C120.lean`); status proved.
- **Statement:** (i) ω₀(Y)ω₀(−pY) + ω₀(−Y)ω₀(pY) = 2 for |p| < 1 and every Y (and formally), and A_nB_{n+1} + A_{n+1}B_n = 2 for every integer n at the nome p₀ = e^{πix}, Im x > 0. (ii) for Im x > 0 and real c, with u = ct/(2πb): the integral of Theorem 120 (`z7_R120`, its right side) equals e^{π²/(12t) + iπc − t(1/48 + c/2)}M_c. (iii) m_n = A_nẼ₀ + (−1)ⁿB_nÕ₀ and m_nB_{n+1} + m_{n+1}B_n = 2Ẽ₀.
- **Scope:** over ℂ. (ii) is stated with Theorem 120 of v110 in the form of its right side, which is how the addendum labels it ("(ii) given Theorem 120"); this is why the status is partial.
- **Re-review (23 Dec 2026, `245e6f6`):** (ii) is now unconditional: at u = ct/(2πb) the integral of Theorem 120 over its contours is e^{π²/(12t) + iπc − t(1/48 + c/2)}M_c, with Theorem 120 itself formalised (below, v110).
- **Verdict:** matches (re-reviewed 23 Dec 2026; (ii) no longer given Theorem 120).

## v119 Lemma P100

- **Lean:** `MockTheta.V119.lemmaP100_i`, `_ii`, `_iii`, `lemmaP100_iv` ("iv, coefficients, Newton polygon and characteristic equations") and `lemmaP100` ("formal content"), `lean/MockTheta/V119P100.lean`; status partial.
- **Statement:** (i) the series for F(−T, −p) with ã_n, ã solves the recurrence, the two equations for F(T, p), F(−T, −p), their determinant −2, and the formulas for U, V. (ii) the closed forms of X_n, Y_n and the double sums for U, V. (iii) the q-difference equations of X(z), Y(z), and U, V as Σ_nX_n(p; q)_n(−pT)ⁿ, Σ_nY_n(p; q)_n(−pT)ⁿ, which are the constant terms in z of X(z)f(−pT/z), Y(z)f(−pT/z). (iv) the coefficients a_k of L, their orders of vanishing 0, 1, 2, 1, 2 and leading coefficients, the two edges of the lower Newton polygon (stated as the inequalities k ≤ 3·ord a_k and k ≤ ord a_k + 2 with equality at the vertices), and the characteristic polynomials 1 + p²λ³ and μ³ − μ⁴ from the lowest terms.
- **Scope:** formal, p = X, v(T) ≤ 1, 2 ≠ 0. Not formalised: the asymptotic reading of (iv) (σh/h ∼ λT^{−1/3}, μ/T for actual solutions h), which the addendum gives as the meaning of the characteristic equations; the tag says what is stated.
- **Verdict:** matches in part (all algebraic content of (i)–(iv)).

## v125 Observation M26

- **Lean:** `MockTheta.K131.observationM26_a` ("a", `K131T126.lean`), `MockTheta.N3.n3_m26d` ("d", `N3M26dFinal.lean`), and now `MockTheta.N5.n5_m26b` ("b"), `n5_m26c` ("c") and the whole `n5_m26` (`N5M26.lean`); status proved.
- **Statement:** (a) the matrix 𝐙 of v125 (Z_ℓ split into the parts at even and odd powers of r, `kf_Z`) has det 𝐙 = −1, with the identification of its entries with Z₁, Z₂, Z₃.
- **Scope:** formal. (b), (c) are Theorems 127 to 130 (reviewed under those labels), (d) is a numerical rank statement (Theorem 136 for k = 4, Corollary 23 for every k); none of them carries an M26 tag.
- **Re-review (23 Dec 2026, `87dbba5`):** (d) as v125 verified it: for k = 2 to 5 and Q = 1/7, Q = −3/11 (any s with s² = Q) the coefficients h_κ(ℓ) of u_{−κ} in R_{k,ℓ} converge absolutely at Q, and the k × (κ ≤ 22) matrix has rank ⌈k/2⌉ on even κ, ⌊k/2⌋ on odd κ, k on all, with the singular-value gap of `rank.py` (next singular value 0, the last nonzero one above 0.8, rows normalised by their maximum). The printed (d) speaks of spans of power series for k = 4, 5; that general statement is Corollary 23 (b) of v146 (formalised, `MockTheta.K2C23.corollary23_b`). The numerical form is the content M26 (d) had in v125, so the tag "d" is fair. (b), (c) not formalised (they are Theorems 127 to 130).
- **Re-review (23 Dec 2026, `ed26a5e`):** (b) the six theta series exactly as in §3 item (b) of v125 ((Q)∞Z_ℓ(r) with (−1)^{⌊n/2⌋}r^{n(7n+c_ℓ)/2}, c_ℓ = −1, −5, 3, and (Q)∞ζ_ℓ = Σ(−1)ⁿQ^{7n²+3n}, Σ(−1)ⁿQ^{7n²+n}, QΣ(−1)ⁿQ^{7n²+5n}; the product forms of §0 are these by the triple product); (c) the eight pairings of the table of §3 item (c) with N(ρ, σ) = Σ(r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ}), entry by entry (𝔘[a] = Π_rN(1,1), 𝔘[b] = Π_r·rN(3,1), 𝔘°[a] = Π_QQ³N(4,1), 𝔘°[b] = Π_QN(2,1), 𝔙[a] = Π_rr³N(4,4), 𝔙[b] = Π_rN(2,4), 𝔙°[a] = Π_QN(1,4), 𝔙°[b] = Π_QQ⁻¹N(3,4)). The reading of N/(r; r)∞ as characters of M(5, 9) is commentary, not stated.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part (a, d)").

## v125 Theorem 125

- **Lean:** `MockTheta.K125.theorem125_F1_one` … `theorem125_F3_three` (one per row) and the whole `theorem125` (`K125T125.lean`), and `theorem125_even` (`K125Even.lean`); status proved.
- **Definitions:** 𝔘 = Σ_i r^{i²−2i}(−r; Q)_iu_{−2i}/(Q)_{2i}, 𝔘°, 𝔙, 𝔙° the generating sums of v125 §0 (`kf_UU`, `kf_UUo`, `kf_VV`, `kf_VVo`), Z_ℓ(r), ζ_ℓ (`kf_Z1`…, `kf_ζ1`…), ⟨f⟩ = (f(r) + f(−r))/2, Q = r².
- **Statement:** for every sequence u with v(u_κ) ≤ 1 and ℓ = 1, 2, 3: R_{3,ℓ} = (−1)^χ(⟨Z_ℓ𝔘⟩ − ζ_ℓ𝔘°) and R^{(3)}_{3,ℓ} = (−1)^{χ+1}(⟨r⁻³Z_ℓ𝔙⟩ − ζ_ℓ𝔙°), χ = ℓ − 1; and (`theorem125_even`) the same with ⟨·⟩ the true even part, when the u_κ are series in Q. These are the two formulas of §0 item 1; for arbitrary u they are equivalent to the coefficient formulas h_κ, h′_κ of the statement.
- **Scope:** 2 ≠ 0; any sequence u bounded by 1 (the lattice values u_{−κ} ∈ ℚ[[Q]] are such), which is more than the addendum's single sequence.
- **Verdict:** matches.

## v131 Theorem 126

- **Lean:** `MockTheta.K131.theorem126_iii` ("iii", `K131T126.lean`), `theorem126_i_all` ("i"), `theorem126_ii_all` ("ii") and the whole `theorem126` (`K131T126x.lean`); status proved.
- **Statement:** (i) (e1), (e2), (e3) for every x ∈ K⸨X⸩; (ii) D(x) = −1 for every x, D the determinant of v131 §0; (iii) det 𝐙 = −1 and 𝐙⁻¹ = −adj 𝐙.
- **Scope:** formal, Q = X, any field: the addendum's last sentence ("as identities of formal power series in Q and x as well"). The analytic reading for complex |Q| < 1 follows by convergence and is not stated separately.
- **Verdict:** matches.

## v142 Theorem 139

- **Lean:** `MockTheta.K4.kf_theorem139`, `lean/MockTheta/K142T139.lean`; status proved.
- **Statement:** det(Λ_{ℓ,j}) = Q⁻¹ and det(η_{ℓ,j}N(ρ_j, 2ℓ)) = Q⁻¹(Q)∞⁴, with Λ (`kf_LamM`) and η, N, ρ as reviewed under Theorem 137 and Theorem 138.
- **Scope:** K⸨X⸩ over a field of characteristic 0. The Macdonald identity of type C₄ is proved in Lean (QSeries, type C_n for every n), so it is no longer an input.
- **Verdict:** matches.

## v142 Corollary 19

- **Lean:** `MockTheta.K4.kf_corollary19`, `lean/MockTheta/K142T139.lean`; status proved.
- **Statement:** for ℓ = 1, …, 4, R_{4,ℓ} = (1/(Q)∞)Σ_jη_{ℓ,j}N(ρ_j, 2ℓ)𝔏_j; det Λ = Q⁻¹; Λ⁻¹ = Q·adj Λ = (Q/(Q)∞³)·adj(η_{ℓ,j}N(ρ_j, 2ℓ)); and (𝔏_j) = Λ⁻¹(R_{4,ℓ}). The entries of the adjugate are the 3 × 3 minors, cubic in the N(ρ, 2ℓ), which is the addendum's description.
- **Scope:** characteristic 0, as Theorem 139.
- **Verdict:** matches.

## v145 Corollary 22

- **Lean:** `MockTheta.V104.corollary22_a` ("a", `K145T142b.lean`), `MockTheta.V152.corollary22_b` ("b"), `corollary22_c` ("c") and the whole `corollary22` (`K150Bridge.lean`); status proved.
- **Statement:** (a) (Q)∞(z₀₀, z₀₁, z₁₀, z₁₁) = (N(1, 2), N(2, 2), N(2, 4), N(1, 4)) with N(ρ, σ) as in the statement (`kf_N2`). (b) 𝔐₁ = 𝔲₊, 𝔐₂ = Q^{−1/2}𝔲₋, Σ_ρC_{ℓ,ρ}𝔐_ρ is the right side of Theorem 111 for ℓ = 1, 2, and R_{2,ℓ} equals it. (c) for ℓ = 1, 2: (rule(F₁) = −𝒩⁻_{(5,β)}, rule(A₃) = 𝒩⁻_{(3,β)}, rule(A₁) = 𝒩⁻_{(1,β)}), which is M15 for B₅, A₃, A₁, if and only if Σ_ρC_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)} for r = 1, 2, 3, which is M30 (a) for k = 2.
- **Scope:** K((s)), Q = s², 2 ≠ 0. M15 is stated with Laurent polynomial 0, the form in which both observations are proved (Theorem 145).
- **Verdict:** matches.

## v150 Lemma P131

- **Lean:** `MockTheta.K150.lemmaP131_i`, `lemmaP131_ii_Ξ`, `lemmaP131_ii_U`, `lemmaP131_ii`, the six `lemmaP131_iii_*`, `lemmaP131_iii` and the whole `lemmaP131`, `lean/MockTheta/K150P131.lean`; status proved.
- **Statement:** (i) for ε = 0, 1 (the two parities, Ξ = Ξ_ε) and every j ≥ 0: Σ_κQ^{κ²/4−jκ/2}H_κ/(Q)_κ = Q^{−j²/4}H_jΞ/(Q)∞, written with the coefficients ξ_ε(κ − j) (`kf_ξ`), as a `HasSum`. (ii) CT[ΘEz^NΞ_ε] = T_ε(N) − T_ε(N − 2) and CT[ΘEz^NU_jΞ_ε] = T_ε(N + j) − T_ε(N − j − 2) for all integers N. (iii) the six identities (Q)∞(𝔲₊, …, 𝔳₋) = −½(Γ_{0,0}, Q^{1/4}Γ_{0,1}, Q^{−1/4}Γ_{1,1}, Q^{1/2}Γ_{1,0}, QΓ_{2,0}, Q^{5/4}Γ_{2,1}), with the fractional powers absorbed into the definition of Γ_{a,b} as series in s (`kf_Γ`; the docstring of 𝔲₋ says so).
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0. The Durfee rectangle identity and Theorem 144 are proved in Lean, so the labels' "given" are discharged.
- **Verdict:** matches.

## v150 Lemma P132

- **Lean:** `MockTheta.K150.lemmaP132`, `lean/MockTheta/K150P132.lean`; status proved.
- **Statement:** with Q = X⁶⁰ (so Q^{1/4} = X¹⁵, Q^{1/5} = X¹², Q^{m(m+2)/10} = X^{6m(m+2)}): for every integer m, T₀(m) and Q^{1/4}T₁(m) are (−1)^{⌊m/5⌋}Q^{m(m+2)/10} times the pair `kf_P132 m`, which is (T₁, QT₄), Q^{1/5}(T₃, T₂) or (0, 0) according to m mod 5.
- **Scope:** formal, any field.
- **Verdict:** matches.

## v150 Lemma P133

- **Lean:** `MockTheta.K150.lemmaP133`, `lean/MockTheta/K150P132.lean`; status proved.
- **Statement:** with Q = X⁶⁰ and P = 5: T₂T₀(m) − Q^{1/4}T₃T₁(m) = (Q)∞²b₃(m) and Q^{1/4}T₁T₁(m) − QT₄T₀(m) = (Q)∞²b₁(m) for every integer m.
- **Scope:** formal. Theorem 118 and Lemma P83 are formalised, so the "given" is discharged.
- **Verdict:** matches.

## v159 Lemma P155

- **Lean:** `MockTheta.K159.lemmaP155`, `lean/MockTheta/K159P155.lean`; status proved.
- **Statement:** for N odd and ζ a primitive N-th root of unity in ℂ: (i) (−ζ; ζ)_{Nk+r} = 2ᵏ(−ζ; ζ)_r and (−ζ; ζ)_r ≠ 0 (for all k, r; the addendum restricts to 0 ≤ r < N, which is not needed); (ii) for a ≡ d, c ≡ e mod 2, ζ^{E(m+N,n)} = ζ^{E(m,n+N)} = ζ^{E(m,n)}, and s^{Nk+r} = sᵏsʳ for s = ±1; (iii) for F₁ = 1/(−q)_m, F₂ = 1/(−q)_n and signs s₁, s₂ the series f(ζ) converges absolutely with sum f°(ζ) of §0.
- **Scope:** over ℂ.
- **Verdict:** matches.

## v161 Lemma P156

- **Lean:** `MockTheta.RK.lemmaP156`, `lean/MockTheta/R161.lean`; status proved.
- **Statement:** for a positive definite form (a, b, c) (a > 0, ac − b² > 0), signs s₁, s₂ ∈ K and d ≡ a, e ≡ c mod 2: (R1), (R2), and Φ_{c,s}(e) + Φ_{c,s}(e + 2) = 2 + sq^{(c+e)/2}Φ_{c,s}(e + 2c) for c > 0, e ≡ c — the three relations of §0 item 2, as identities in K⸨X⸩ (q = X).
- **Scope:** formal Laurent series, as the label says; s₁, s₂ arbitrary elements of K (the addendum: ±1), so broader.
- **Verdict:** matches.

## v161 Corollary 32

- **Lean:** `MockTheta.RK.corollary32`, `lean/MockTheta/R161.lean`; status proved.
- **Statement:** in the class of d1151 (a = c = 2, b = −1, s₁ = s₂ = 1), with D = 𝔉(0, 0), X = 𝔉(2, 2), f₀ = Φ(0), f₁ = Φ(2): the seven identities of §0 item 3 and the form without f₀, D = (1 + q)X + 2q(1 − q)𝔉(2, 4) − 4(f₁ − 1).
- **Scope:** formal Laurent series in q. Lemma P156 is formalised.
- **Verdict:** matches.

## v161 Lemma P157

- **Lean:** `MockTheta.RK.lemmaP157_alg` ("algebraic part", `R161.lean`) and the whole `MockTheta.K2P157.lemmaP157` (`K2P157.lean`); status proved.
- **Statement:** over ℂ: (i) for xy ≠ 0, x²/y = 1 + x and y²/x = 1 + y if and only if (x, y) = ((−1 ± i)/2, (−1 ∓ i)/2), so y = x̄, and D(−x) + D(−y) = 0 with D the Bloch–Wigner dilogarithm (`blochWigner`); (ii) the solutions of x² = 1 + x are real, and D vanishes on the real line.
- **Scope:** over ℂ, with the Bloch–Wigner function defined in QSeries.
- **Verdict:** matches.

## v162 Theorem 153

- **Lean:** `MockTheta.RK.theorem153`, `lean/MockTheta/R162.lean`; status proved.
- **Definitions:** X = 𝔉(2, 2) of the class of d1151, T_d(j) = Σ_nq^{n²+(d+j)n}/((−q)_n(−q)_{n+d}) (`rk_T`), f = T₀(0), g = T₀(1), P_d, ϑ_p, Θ, R as in v162.
- **Statement:** (a) X = T₀(2) + 2Σ_{d≥1}q^{d²+d}T_d(2); (b) T_d(1) = Σ_{i>d}q^{(i−d−1)(i+d)/2}S_i for every d ≥ 0 with S_i = T_i(0), and g = −ϑ_pf − 2Σ_{i≥1}(−1)ⁱq^{i(i−1)/2}P_i; (c) the formula for (1 − q)X; (d) (1 − q)X = Θf + 4R.
- **Scope:** formal Laurent series in q. The input S_d = (−1)^d(f − 2P_d) of `docs/d1151-identity.md` is proved in Lean (the statement has no hypothesis). The text "What it says" and the by-product are not statements.
- **Verdict:** matches.

## v163 Lemma P158

- **Lean:** `MockTheta.RK.lemmaP158` ("i and ii", `R163.lean`) and the whole `lemmaP158_whole` (`R163F.lean`); status proved.
- **Statement:** (i) σ_r = Φ_{1,+}(2r − 1) = (−1)^{r−1}(σ − 2Q_{r−1})/(q; q)_{r−1} for r ≥ 1; (ii) π_{k−1} = 2 − (1 + q^{k−1})π_k for k ∈ ℤ; (iii) π = Σ_{k≥0}q^{k(3k+1)/2}(1 − q^{2k+1}) (Rogers' false theta identity, proved in QSeries).
- **Scope:** formal, any field.
- **Verdict:** matches.

## v163 Theorem 154

- **Lean:** `MockTheta.RK.theorem154`, `lean/MockTheta/R163.lean`; status proved.
- **Statement:** in class B = (1, 1, 2; +, +), for d = 2r − 1 (r = k + 1 ≥ 1) and every even e = 2e′ (the parity e ≡ c that the class requires): 𝔉_B(d, e) = Σ_n(−1)^{r+n−1}q^{n²+en/2}(σ − 2Q_{r+n−1})/((−q)_n(q)_{r+n−1}); and for d = 1 and e ≥ 0, 𝔉_B(1, e) = (q^{1+e/2}; q²)∞σ − 2Σ_{n≥1}(−1)ⁿq^{n²+en/2}Q_n/(q²; q²)_n.
- **Scope:** formal. The second formula is stated for e ≥ 0, which covers the uses (d259, d287, d316: e = 0, 2, 4); the examples after "So" are not stated.
- **Verdict:** matches (the d = 1 formula for e ≥ 0).

## v163 Theorem 155

- **Lean:** `MockTheta.RK.theorem155` (tagged "except the value of C₀", `R163.lean`) and the whole `MockTheta.K2T155.theorem155_whole` (`K2T155.lean`); status proved.
- **Statement:** in class A = (1, −1, 2; −, +), for e = 2e′ ≥ 0: 𝔉_A(1, e) = C_eπ + Σ_{n≥1}q^{n(n+1+e)/2}ρ̃_n/(−q)_n with C_e and ρ̃_n as in §0 item 3; and C₀ = (1 + θ₄(q)²)/2 with θ₄ = Σ(−1)ⁿq^{n²} = (q; q)∞/(−q; q)∞.
- **Scope:** formal, 2 ≠ 0, e ≥ 0 even. The value of C₀, "classical" in the addendum, is proved through the Lambert series of θ₄².
- **Verdict:** matches.

## v166 Lemma P159

- **Lean:** `MockTheta.RK.lemmaP159`, `lean/MockTheta/R166.lean`; status proved.
- **Statement:** (i) P^{(J)}(z) + (1 − z)P^{(J)}(zq) = 2 − 2(−q)_Jz^{−J} for z ≠ 0, and G(z) + (1 − z)G(zq) = 2 for v(z) ≤ 1; (ii) π = 1 − Σ_n(−1)ⁿq^{n+1}(−q)_n, and π_k = 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}q^{j(1−k)} for k ≤ 0; (iii) for ζ ∈ ℂ a primitive root of order 2M and every integer r, 1 + Σ_{i<2M}(−1)ⁱζ^{r+i}(ζ^r; ζ)_i = −2Σ_{j=1}^{M}(−ζ; ζ)_{j−1}ζ^{j(1−r)} (the terminating sum: the terms with i ≥ 2M vanish).
- **Scope:** formal in q (K⸨X⸩), (iii) over ℂ. The equation for G is stated for v(z) ≤ 1, which contains the uses (z = ±q^m, |z| ≤ 1). Lemma P158 (ii) is formalised.
- **Verdict:** matches.

## v166 Theorem 157

- **Lean:** `MockTheta.RK.theorem157`, `lean/MockTheta/R166.lean`; status proved.
- **Statement:** in class A, for d = 2k₀ − 1 (every integer k₀) and e = 2e′: 𝔉_A(d, e) = Σ_{0≤n<k₀}T_n(e)π_{k₀−n} + 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}Φ^{≥k₀}(e + 2j); for d = −1, 𝔉_A(−1, e) = 2Σ_j(−1)^{j−1}q^j(−q)_{j−1}Φ(e + 2j); for d = 1, 𝔉_A(1, e) = π + 2Σ_j(−1)^{j−1}(−q)_{j−1}(Φ(e + 2j) − 1).
- **Scope:** formal (the addendum's "converges for |q| < 1" is the analytic reading, not stated).
- **Verdict:** matches.

## v169 Lemma P163

- **Lean:** `MockTheta.RK.lemmaP163`, `lean/MockTheta/R169.lean`; status proved.
- **Definitions:** λ_k = Λ_{2k}(ζ) = Σ_{c<N}ζ^{c²+kc}x^{2c+k}/(−ζx; ζ)_c (`rk_lam163`, the Λ_e of v168 at e = 2k), x = φ^{−1/N}, the monodromy 𝑴(ζ) = S_{N−1}⋯S₀ with S_k = [0, 1; ζ^{−(k+1)}, ζ^{−(k+1)}] (`rk_M163`).
- **Statement:** for ζ a primitive root of order 2M: (a) Λ_{e+2N} = Λ_e/φ (as λ_{k+2M} = λ_k/φ); (b) 𝑴(ζ)v = v/φ for v = (Λ₀, Λ₂) and v ≠ 0; (c) det 𝑴 = −1, trace −1, and the eigenvalues are exactly 1/φ and −φ.
- **Scope:** over ℂ. Corollary 35 of v168 (the relation the label assumes) is proved in Lean, so there is no hypothesis.
- **Verdict:** matches.

## v175 Lemma P169

- **Lean:** `MockTheta.RK.lemmaP169`, `lean/MockTheta/R175T.lean`; status proved.
- **Statement:** over any field F: (a) the values of T₀(k), the recurrence for p ≠ 0, and the symmetry T_s(s − k) = T_s(k); (b) for p a primitive root of order N = 2M: T_s(k + N) = T_s(k) and Σ_{k<N}T_s(k) = g(p)H_s(p) with g(p) = Σ_{l<M}(−1)^lp^{l²}; (c) for 4 | N (M even): T_{N−1}(N/2) = T_{N−1}(N/2 − 1) = 0.
- **Scope:** any field (the addendum: complex p).
- **Verdict:** matches.

## v175 Theorem 172

- **Lean:** `MockTheta.RK.theorem172_ac` ("a and c", `R175.lean`) and the whole `theorem172` (`R175T.lean`); status proved.
- **Definitions:** 𝔉 = `rk_G`, Φ = `rk_P` of the class of d1151 (as under Corollary 32); `rk_inS x`: x = A + Bf₀ + Cf₁ with Laurent polynomials A, B, C in q over ℤ, the 𝒮 of v175 §0; T_s(k; p) = `rk_Ts p s k` (Lemma P169).
- **Statement:** (a) for every integer k; (b) for integers i, j with s = −(i + j) ≥ 0, 𝔉(2i, 2j) − (−1)^sT_s(−i; 1/q)𝔉(0, 0) ∈ 𝒮; (c) for every integer i, and the formula for 𝔉(2, 2).
- **Scope:** formal. The "in particular" of (b) is not stated separately: that 𝔉(−2k, 2k) ∈ 𝒮 for odd k and 𝔉(−4l, 4l) = (−1)^lq^{−l²}𝔉(0, 0) + 𝒮 is (b) at s = 0 with T₀(k) from Lemma P169 (a), one line; the explicit 𝔉(−6, 6) = 2Φ(6) + 2q^{−2}(2 − f₀) is an example and is not stated.
- **Verdict:** matches.

## v182 Lemma P176

- **Lean:** `MockTheta.RK.lemmaP176`, `lean/MockTheta/R182.lean`; status proved.
- **Definitions:** `rk_GG d e` = 𝔊(2d, 2e) and `rk_Ψ e` = Ψ(2e): the class of d1152 has a = c = 2, so d, e are even, and Lean indexes by d/2, e/2. Then q^{1+d/2} becomes `pp ^ (1 + d)` etc.; I checked each of (a)–(c) under this halving.
- **Statement:** (a), (b) with d1152 = q·d1244 + 2q²·d1269 + q³·d1329 + 2Ψ(0) − 1 (as 𝔊(0, 0) in terms of 𝔊(2, 2), 𝔊(2, 4), 𝔊(4, 4)), (c), and (d): 𝔊(0, 0) = S₀ + 2Σq^{d²}S_d, the two recurrences of A_d(j), and every A_d(j) in the span of 1, A₀(0), …, A₀(3) over ℚ(q) (`rk_inA`).
- **Scope:** formal power series, as the label says.
- **Verdict:** matches.

## v185 Lemma P181

- **Lean:** `MockTheta.RK.lemmaP181` ("the series identity", for v(z) ≤ 1, `R185.lean`) and the whole `lemmaP181_whole` (`R185D.lean`); status proved.
- **Statement:** (a) A(z) = 1 − zΣ_j(−1)^jq^{j+1}(−zq; q)_j for every z ∈ K⸨X⸩; (b) d437 = E(q) − U(q)V₀(q) with U = Σ(−1)^jq^{j+1}(−q; q)_j, V₀ = 1 + 2Σ_{n≥1}(−1)ⁿq^{n²}/(1 + qⁿ) and E as in the statement (the sum over n as a `HasSum`).
- **Scope:** formal in q; (a) for every z of K⸨X⸩ (the addendum: |q| < 1, z ∈ ℂ, which is the analytic reading of the same identity of power series in z).
- **Verdict:** matches.

## v186 Lemma P182

- **Lean:** `MockTheta.RK.lemmaP182`, `lean/MockTheta/R186.lean`; status proved.
- **Statement:** for n = k + 1 ≥ 1: A(q^{−n}) = 2(−1)ⁿq^{−n(n−1)/2}(−q)_{n−1}Σ_{m≥n}a_m, with A and a_m as in v186 §0 item 1.
- **Scope:** formal.
- **Verdict:** matches.

## v186 Theorem 192

- **Lean:** `MockTheta.RK.theorem192`, `lean/MockTheta/R186.lean`; status proved.
- **Statement:** for every odd e = 2k − 1, f_e = Σ_ma_mV_e^{(m)} (a `HasSum`), with f_e the double sum of the class (`rk_F 1 (−1) 3 (−1) 1 1 e`), a_m = (−1)^mq^{m(m+1)/2}/(−q)_m and V_e^{(m)} = 1 + 2Σ_{n=1}^{m}(−1)ⁿq^{n²+(e+1)n/2}/(1 + qⁿ).
- **Scope:** formal; every odd e, where the addendum needs e = −1, 1, 3, 5.
- **Verdict:** matches.

## v187 Lemma P183

- **Lean:** `MockTheta.RK.lemmaP183_ab` ("a and b, first claim of c", over any field, `R187.lean`) and the whole `lemmaP183` (`R187C.lean`); status proved.
- **Statement:** with a, V, W any sequences on ℤ with a₀ = V₀ = W₀ = 1 and the recurrences a_m(1 + q^m) = −a_{m−1}q^m, V_m − V_{m−1} = 2c_m(e), W_m − W_{m−1} = 2c_m(−e) (which determine them, so these are the continued a_m, V_e^{(m)}, V_{−e}^{(m)}): (a) for q ≠ 0 with 1 + q^m ≠ 0: a_{−1−i} = −2(−1)ⁱ(−q)_i and V_e^{(−1−i)} = 1 − V_{−e}^{(i)}; (b) at a primitive root of odd order N (2 ≠ 0): a_{m+N} = −a_m/2, V_e^{(m+N)} − V_e° = −(V_e^{(m)} − V_e°), (−ζ; ζ)_{N−1} = 1, V_e° + V_{−e}° = 1; (c) at a primitive root of order 2M: a_m = 0 for m < −M; over ℂ, |(−ζ; ζ)_{M−1}|² = M and (−ζ; ζ)_{M−1} = M^{1/2}e(−(M − 1)/8) for ζ = e(−1/N).
- **Scope:** (a), (b) and the first claim of (c) over any field; the rest of (c) over ℂ.
- **Verdict:** matches.

## v190 Lemma P193

- **Lean:** `MockTheta.RK.lemmaP193`, `lean/MockTheta/S190.lean`; status proved.
- **Statement:** (i) a_j ∈ ℚ(√5) and b_j ∈ ℚ(√−3) (as c + e√5, c + e√3·i with c, e ∈ ℚ) for every j; (ii) a_j = α_j and b_j = β_j for every j, α, β the coefficients of the formal expansions of v45 (`alphaN`, `betaN`).
- **Scope:** over ℂ. (ii) for every j, which is the addendum's "for every j: Theorem 226 of v213" (the text itself proves j ≤ 20).
- **Verdict:** matches.

## v193 Lemma P200

- **Lean:** `MockTheta.RK.lemmaP200`, `lean/MockTheta/S193.lean`; status proved.
- **Statement:** Ψ(q) = Σ_{n≥0}q^{n(3n+1)/2}(1 − q^{2n+1}) = Σ_{n∈ℤ}sgn(n + 1/6)q^{n(3n+1)/2}, with Ψ the false theta series `rk_π` (Σa_m of v186, Lemma P158 (iii)).
- **Scope:** formal. The Rogers–Fine identity is not used; the false theta identity is proved in QSeries, so the label's "given" is discharged.
- **Verdict:** matches.

## v194 Theorem 204

- **Lean:** `MockTheta.RK.theorem204`, `lean/MockTheta/S194.lean`; status proved.
- **Statement:** (VII) 𝒥(r) + 𝒦(r) = ψ(r)(r²; r⁴)∞𝒪(r), with 𝒥, 𝒦, ψ, 𝒪 as in v194 §0 (𝒪 = Σr^{k(k+1)/2}/(r²; r²)_k).
- **Scope:** formal power series in r, any field.
- **Verdict:** matches.

## v194 Lemma P201

- **Lean:** `MockTheta.RK.lemmaP201`, `lean/MockTheta/S194.lean`; status proved.
- **Statement:** in K[z, z⁻¹][[s]] with Q = s² and z the variable: Σ_{m∈ℤ}z^mQ^{m²}/(−Q; Q)_m = (Q; Q²)∞[ϑ(z)Σ_jQ^{j²+j}z^{−j}/(Q; Q)_{2j} + ϑ(zQ)Σ_jQ^{(j+1)²}z^{−j}/(Q; Q)_{2j+1}], the terms with m < 0 written as 2z^mQ^{(n+1)(n+2)/2}(−Q; Q)_n, m = −n − 1 (the value of 1/(−Q; Q)_m for negative m).
- **Scope:** formal in Q and z; the addendum's statement for complex z ≠ 0, |Q| < 1 is its analytic reading, not stated separately.
- **Verdict:** matches.

## v195 Lemma P202

- **Lean:** `MockTheta.RK.lemmaP202`, `lean/MockTheta/S195.lean`; status proved.
- **Statement:** (i) Ω(M + 1) = Q^{M+1}(Ω(M) + 2) for every integer M (for M + 1 ≤ 0 multiplied by Q^{−(M+1)}, so that only power series occur); (ii) Ω(M) = 2S_M for M ≥ 1, Ω(0) = 0, Q^M | Ω(M) with coefficient 2 at Q^M (order exactly M for M ≥ 1); (iii) Ω(−r) = −2 − Ω(r − 1) for r ≥ 1.
- **Scope:** formal power series, any field.
- **Verdict:** matches.

## v195 Corollary 55

- **Lean:** `MockTheta.RK.corollary55_a` ("a", `S195e.lean`), `corollary55_b` ("b", `S195f.lean`), `corollary55_c` ("c", `S195d.lean`) and the whole `corollary55`; status proved.
- **Statement:** (a) Σ_{n≥0}[1/(−Q)_n − 1/(−Q)∞] = −σ\*(Q) − 𝔇/(−Q)∞ (stated as the sum and its value times (−Q)∞); (b) Σ_i[(Q; Q²)_i − (Q; Q²)∞] = −σ\*/2 − (Q; Q²)∞𝔇(Q²) (stated with σ\* = −2C_Q); (c) 2Y = −(−Q)∞σ\*(Q), Y = Σ_{n≥1}(−Q)_{n−1}Qⁿ/(1 − Qⁿ).
- **Scope:** formal, 2 ≠ 0 for (a), (c).
- **Verdict:** matches.

## v195 Lemma P203

- **Lean:** `MockTheta.RK.lemmaP203`, `lean/MockTheta/S195b.lean`; status proved.
- **Statement:** A_j = (1 + Q^{−j−1})A_{j+1} − 2 for every integer j, multiplied by Q^{j+1} when j + 1 ≥ 0 so that only power series occur.
- **Scope:** formal, any field.
- **Verdict:** matches.

## v195 Lemma P204

- **Lean:** `MockTheta.RK.lemmaP204`, `lean/MockTheta/S195c.lean`; status proved.
- **Statement:** Q^κ divides A_{−κ} − (−2κ + 2Σ_{i≥1}[1 − (Qⁱ)∞]) for every κ (the addendum: κ ≥ 1; κ = 0 is trivial): the O(Q^κ) as divisibility.
- **Scope:** formal.
- **Verdict:** matches.

## v195 Lemma P205

- **Lean:** `MockTheta.RK.lemmaP205`, `lean/MockTheta/S195d.lean`; status proved.
- **Statement:** 2Y = Σ_{i≥1}[(−Qⁱ)∞ − (Qⁱ)∞] (`rk_R195`).
- **Scope:** formal.
- **Verdict:** matches.

## v195 Lemma P206

- **Lean:** `MockTheta.RK.lemmaP206`, `lean/MockTheta/S195d.lean`; status proved.
- **Statement:** Y = (−Q)∞C(Q), C(Q) = Σc_n, c_n = (Q²; Q²)_{n−1}Qⁿ.
- **Scope:** formal, 2 ≠ 0.
- **Verdict:** matches.

## v195 Theorem 205

- **Lean:** `MockTheta.RK.theorem205_a` ("a", `S195d.lean`), `theorem205_b` ("b", `S195b.lean`) and the whole `theorem205`; status proved.
- **Statement:** (a) 2(−Q)∞·(Q)∞Σ_{c,d≥1}Q^{c(2d−1)}/(Q)_{c+d−1} = Σ_{i≥1}[(−Qⁱ)∞ − (Qⁱ)∞]; (b) the double sum (with the factor (Q)∞, `rk_cd`) sums to Σ_nQ^{n+1}(Q²; Q²)_n, and σ\*(Q) = −2 times that.
- **Scope:** formal, 2 ≠ 0. No modular or Maass forms, as in the addendum.
- **Verdict:** matches.

## v197 Theorem 207

- **Lean:** `MockTheta.RK.theorem207`, `lean/MockTheta/S197.lean`; status proved.
- **Statement:** with Q = X²: for every j ≥ 0 the series Σ_nQ^{n+1}(Q)_nh_n(Q^j) converges (to T), and A′_j = Q^jT + Σ_{i=1}^{j}Q^{i(j+1−i)}(Q)_{j−i} (the sum written with i + 1 in place of i).
- **Scope:** formal power series. The equivalent form for u_j is in the docstring, not in the statement; it is the same identity divided by 2Q^j.
- **Verdict:** matches.

## v198 Lemma P210

- **Lean:** `MockTheta.RK.lemmaP210`, `lean/MockTheta/S198.lean`; status proved.
- **Statement:** for every integer j, Σ_i(−1)ⁱA′_{j+i}/(Q)_i converges and 𝒜_j = (−Q)∞ times it (Q = X²).
- **Scope:** formal. The second form with V_j, u_{j+i} is the same identity with A′_m = 2Q^mu_m, not stated separately.
- **Verdict:** matches.

## v198 Observation M79

- **Lean:** `MockTheta.V152.observationM79`, `lean/MockTheta/S199.lean`; status proved.
- **Statement:** V_{−κ} = −½ỹ_κ for every κ ≥ 0, with ỹ_κ = Q^{κ/2}CT[ΘEH_κL̃(sz)] (`ytG γt κ`, γ̃ the half windows), and the same as the proposition `rk_M79` used in Corollaries 59 and 61.
- **Scope:** K[[s]], Q = s², 2 ≠ 0. Proved in Lean as Theorem 211 of v200 proves it; "How it was found" is not a statement.
- **Verdict:** matches.

## v198 Corollary 59

- **Lean:** `MockTheta.V152.corollary59`, `lean/MockTheta/S199.lean`; status proved.
- **Statement:** M79 ⟺ (R) ∧ (H), with (R) ỹ_{κ+2} = (Q² + Q^{κ+2})ỹ_κ + 2Q^{κ+2} for every κ ≥ 0 and (H) 𝒩⁻_{(2,1)} = σ\*(Q²), 𝒩⁻_{(0,1)} = σ(−Q) for (p, P) = (4, 3) (`rk_R59`, `rk_H59`, as stated in v198 §0 item 5).
- **Scope:** formal. Since all three are proved in Lean, the equivalence holds trivially as well; it is the addendum's statement.
- **Verdict:** matches.

## v199 Corollary 60

- **Lean:** `MockTheta.V152.corollary60`, `lean/MockTheta/S199.lean`; status proved.
- **Statement:** W₀ = −½𝒩⁻_{(2,1)}, W₋₁ = −½Q𝒩⁻_{(0,1)} (cone sums of (4, 3)), W defined by the recurrence (`rk_W60`); for every k = K′ + 2 and ℓ the rules of F₂, F₄ with W in place of the lattice values are −½𝒩⁻_{(2k,β)} and ½𝒩⁻_{(0,β)}, the rows r = 1, r = k + 1; and for every k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1, Σ_ρC_{ℓ,ρ}𝔑_{r,ρ}[W] = −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)}.
- **Scope:** K((s)), Q = s², 2 ≠ 0. Lemmas P135, P136 and Corollary 21 are formalised.
- **Verdict:** matches.

## v199 Corollary 61

- **Lean:** `MockTheta.V152.corollary61`, `lean/MockTheta/S199.lean`; status proved.
- **Statement:** (H) ⟺ M78 at k = 1 ⟺ M79, and each implies M78 for every k.
- **Scope:** formal, 2 ≠ 0. As with Corollary 59, all statements are proved in Lean, so the equivalences are also trivially true; they are the addendum's statement.
- **Verdict:** matches.

## v201 Lemma P219

- **Lean:** `MockTheta.RK.lemmaP219`, `lean/MockTheta/S201.lean`; status proved.
- **Statement:** H·g\* − G·h\* = −1 with G = F(1), H = F(Q), F(x) = Σxⁿ Q^{n²}/(Q)_n (`rk_F219` at Q = X²), and g\*, h\* the sums of v201 (`schS 0 1`, `schS 1 0`).
- **Scope:** formal power series. The Durfee square identity is proved in Lean.
- **Verdict:** matches.

## v213 Lemma P253

- **Lean:** `MockTheta.V213.P253.lemmaP253` ("the dictionary"), `rk_y253_bij` ("the map s ↦ y₀") and the whole `lemmaP253_whole`, `lean/MockTheta/S213.lean`; status proved.
- **Statement:** for 0 < w₀ < 1 (w₀ the root in (0, 1) of w₀² = s²(1 − w₀), s = w₀/√(1 − w₀)): X = 1 − w₀ (e^{−μ\*} = 1 − w₀, and 1 − w₀ is the only positive X with 1 − X = s√X), μ\* = 2L, y = 1/y₀, Ψ(μ\*) = L² + Li₂(w₀), and X^B(X + A(1 − X))^{−1/2} = (1 − w₀)^{1/4}(1 − w₀/2)^{−1/2} at A = ½, B = ¼; s ↦ y₀ is strictly increasing and a bijection from (0, 1] onto (0, φ], with inverse y ↦ y/√(1 + y).
- **Scope:** over ℝ. The dictionary is parametrised by w₀ ∈ (0, 1), which is equivalent to s ∈ (0, 1] restricted to the range of the map; the statement for all w₀ ∈ (0, 1) covers 0 < s ≤ 1.
- **Verdict:** matches.

## v231 Theorem 241

- **Lean:** `MockTheta.Z8.theorem241_a_one` ("a at z = 1", `Z8Thm241.lean`), and now `MockTheta.Z10.theorem241_a` ("a", `Z10Thm241a.lean`), `theorem241_b` ("b, with A ≠ 0 read as |𝔏| ≠ 0"), `theorem241` (`Z10Thm241b.lean`), `theorem241_b_text` ("b") and the whole `theorem241_text` (`Z10Thm241c.lean`); status proved.
- **Statement:** for odd m, gcd(h, m) = 1, ζ = e^{2πih/m}, z = 1 (α = 0, w = 1/φ, y > 0 with y^m = w, β = (1 + 2w)/(1 + w), V₀(X\*) = π²/60): there are C, t₀ > 0 with |F(1; ζe^{−t}) − (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}𝔤(y)A| ≤ C(t^{1/2}e^{π²/(60m²t)} + 1) for 0 < t ≤ t₀, which is (a) at z = 1 with the O(t) and O(1) made explicit.
- **Scope:** over ℂ. At the first review (a) for z ≠ 1 and (b) were not formalised; they are now (below).
- **Re-review (23 Dec 2026, `245e6f6`):** (a) for every a with |α| < ½, with w, X\*, y, β, A, 𝔤 as in the text, the O-terms written out as |F − (2π/(m²tβ))^{1/2}e^{V_α(X\*)/(m²t)}𝔤(y)A| ≤ C(t^{1/2}e^{Re V_α(X\*)/(m²t)} + 1) for 0 < t ≤ t₀, which is (a). (b) Φ\* strictly decreasing on [0, ½), Φ\*(0) = π²/60, one zero a₀; Re V_α(X\*) = Φ\*(|α|); for |α| < a₀ and A ≠ 0 (`theorem241_b_text`, the text's hypothesis; `theorem241_b` has the equivalent |𝔏| ≠ 0) F = 𝔏(t)(1 + O(t)) and the formula for log|F|; F = O(t^{−1/2}) at |α| = a₀ and O(1) beyond. The identification Φ\* = 4π²κ₁(m·a) is a name, not restated. Lemmas P185, P188 (the label's givens) are formalised.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((a) at z = 1)").

## v234 Corollary 99

- **Lean:** `MockTheta.Z2.corollary99_abcd` ("a, b, c and d", `Z2Cor99.lean`), `MockTheta.Z7.corollary99_e` ("e, given Theorem 241 (a) at z = 1", `Z7Cor99e.lean`), `MockTheta.Z8.corollary99_e` ("e") and the whole `MockTheta.Z8.corollary99` (`Z8Thm241.lean`); status proved.
- **Statement:** (a) |A|² = mw(w + S_m)/(y(1 + y)) and w(w + S_m) = 1, w², √5w, 0 in the four cases; (b) |𝔤|² = y(1 + y)/2 and |𝔤A| = (m/2)^{1/2}(1, 1/φ, (√5/φ)^{1/2}, 0); (c) the zeros of A(h/m; 1) and W₁, and N diagonal for 5 | m; (d) for 5 ∤ m, V₁/V₀ = (1 + w − S_m)/T_m with modulus 1/φ resp. φ; (e) ||ψ₁(ζe^{−t})| − L(t)κ| ≤ CtL(t)κ for small t, L(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}, with κ = (φ/√5)^{1/2}, (φ/√5)^{1/2}/φ, 1 in the three cases with A ≠ 0.
- **Scope:** over ℂ. (e) is proved unconditionally, since Theorem 241 (a) at z = 1, which is all that (e) uses, is formalised; Lemma P88 is formalised too.
- **Verdict:** matches.

## v234 Lemma P308

- **Lean:** `MockTheta.Z2.lemmaP308`, `lean/MockTheta/Z2Cyclic.lean`; status proved.
- **Statement:** for m odd, ζ a primitive m-th root, z ≠ 0, w² + w = z^{−m}, y^m = w: (a) c_{r+m} = c_r for r ≥ 0; (b) the recurrence of W on ℤ and W_j ≠ 0 for some j < m; (c) the recurrence of V, V_{j+m} = z^mwV_j, z^mw(1 + w) = 1 (so μ = 1/(1 + w)), (V₀, V₁) ≠ (0, 0); (d) the recurrence of U and U_{j+m} = z^m(−1 − w)U_j (w′ = −1 − w).
- **Scope:** over ℂ. (a) is stated for r ≥ 0; the addendum's r ∈ ℤ (c_r for r < 0 by the recurrence backwards) is the same periodicity read backwards, not stated.
- **Verdict:** matches.

## v234 Lemma P309

- **Lean:** `MockTheta.Z2.lemmaP309`, `lean/MockTheta/Z2Schur.lean`; status proved.
- **Definitions:** `zf_P q x a b n` = P_{n−1} with (P_{−1}, P₀) = (a, b), so (b) is stated as S_kT_{k−1} − S_{k−1}T_k with the shifted index; S_k = `zf_S`, T_k = `zf_T`.
- **Statement:** (a) the closed forms of S_k and T_{k+1} = xS_k(xq) (k ≥ 0); (b) S_kT_{k−1} − S_{k−1}T_k = (−x)^kq^{k(k−1)/2} (k ≥ 0); (c) for q ≠ 0, S_k(1) = X₀(k), T_k(1) = X₁(k) of Lemma P88; (d) at ζ primitive of odd order m: S_m + T_{m−1} = 1 and S_mT_{m−1} − S_{m−1}T_m = −x^m for every x.
- **Scope:** over any field.
- **Verdict:** matches.

## v234 Lemma P310

- **Lean:** `MockTheta.Z2.lemmaP310`, `lean/MockTheta/Z2SchurRoot.lean`; status proved.
- **Statement:** the values of S_m(1; ζ) in the three cases and T_m(1; ζ) = ±ζ^k (5 ∤ m), 0 (5 | m); and for ξ = e^{2πih/n}, 5 | n: −(ε² + ε³) = φ for h ≡ ±1 and −1/φ for h ≡ ±2.
- **Scope:** any field for the values, ℂ for the cosine values. Lemma P88 is formalised.
- **Verdict:** matches.

## v234 Theorem 245

- **Lean:** `MockTheta.Z2.theorem245_bce` ("b, c and e") and the whole `theorem245` (with (a) and (d)), `lean/MockTheta/Z2Cyclic.lean`; status proved.
- **Statement:** (a) 𝒜^m = 1 on m-periodic sequences, W is periodic and 𝒜W = W, and every periodic solution of 𝒜f = f is a multiple of W; (b) tr N = 1, det N = −z^{−m}, 1 + w and −w are the roots of λ² − λ − z^{−m}, N(V₀, V₁)ᵀ = (1 + w)(V₀, V₁)ᵀ; (c) for w ≠ −½, W₀ = 0 ⟺ T_m(1/z; ζ) = 0 ∧ S_m(1/z; ζ) = −w, and T_m(x; ζ)/x is a polynomial of degree (m − 1)/2 with constant term 1; (d) W₀W̃₀ = m(w + S_m)/((1 + w)zy(1 + y)); (e) W₁(ζ, w) = 0 ⟺ W₀(ζ⁻¹, w′) = 0 for any m-th roots y, y′.
- **Scope:** over ℂ.
- **Verdict:** matches.

## v237 Lemma P316

- **Lean:** `MockTheta.T4.lemmaP316`, `lean/MockTheta/T4237.lean`; status proved.
- **Statement:** for m odd, 5 | m, gcd(h, m) = 1, h ≡ ±1 mod 5, ζ = e(h/m): (a) N(ζ⁻¹; ζ) = M_m(1)⁻¹N(1; ζ)M_m(1), N(1; ζ) = diag(φ, −1/φ), the product (−1/φ, 0; ζ√5, φ), S_{m−1}(ζ⁻¹; ζ) = ζ√5; (b) ζ⁻¹S′_m(ζ⁻¹; ζ) + m/√5 = S′_{m−1}(1; ζ) = (1/φ)Σ_{j=0}^{m−2}(−1)^jζ^{−j(j+1)/2}S_jS_{j+1}; (c) for any branch Y(z) of y with Y(ζ) = y = φ^{−1/m} on which w = Y^m solves w² + w = z^{−m} near ζ: the formula for z dA/dz at ζ and the modulus formula; (d) for m = 5, S′₄(1; ζ) = ζ⁻¹ − 1 and |S′₄(1; ζ)| = 2 sin(π/5).
- **Scope:** over ℂ; the derivative in (c) along any holomorphic choice of y near ζ, which is what the addendum's dA/dz means. Lemma P309, Theorem 245 and Corollary 99 are formalised.
- **Verdict:** matches.

## v241 Lemma P325

- **Lean:** `MockTheta.V241.lemmaP325_a` ("a", `S241.lean`), `MockTheta.T3.lemmaP325_b` ("b", `T325b.lean`), `lemmaP325_c` ("c") and the whole `lemmaP325` (`T325c.lean`); status proved.
- **Statement:** (a) the ordered sums vanish in 𝔽₅ for k = 1, 2, 3, 4 and every exponent vector with k + Σaᵢ ≤ 4 (k ≤ 4 is forced); (b) for R of characteristic 5, r odd with 5 ∤ r, z a root of Φ_r in R and q = z(1 + π): N_{5r}(1; q) = 3I + π²D_r + O(π³), N′_{5r}(1; q) = πK_r + O(π²) in M₂(R[π]); (c) the same for 5^ar with d_a = 2·5^{a−1}, every a ≥ 1. O(πⁿ) means πⁿ times a matrix over R[π].
- **Scope:** every ring of characteristic 5 with a root of Φ_r, which contains the addendum's R_r = 𝔽₅[z]/(Φ_r).
- **Verdict:** matches.

## v242 Lemma P327

- **Lean:** `MockTheta.G3.lemmaP327`, `lean/MockTheta/G3BoundaryRate.lean`; status proved.
- **Statement:** for a, b, A, B, h, k as in Theorem 251 and α ∈ {1/6, 5/6}: there are C, t₀ > 0 with |AL_ε(X, Q)| ≤ C·exp(−π²/(18k′²Bt)) for 0 < t ≤ t₀, and AL_ε → 0.
- **Scope:** over ℂ; the exponential rate of the addendum (an earlier version of the Lean file had only O(t^{1/2}) under a qualified tag). Lemma P319 is formalised.
- **Verdict:** matches.

## v242 Corollary 104

- **Lean:** `MockTheta.G3.corollary104` ("limits", `G3BoundaryThm.lean`) and the whole `MockTheta.M1.corollary104_modular` (`M1G3Modular.lean`); status proved.
- **Statement:** given Jang–Löbrich's eq. (7) and Theorem 2.5 (`g3_JL7`, `g3_JL25`): for every cusp h/k there is M ∈ {0, M⁺, M⁻, M⁺/2, M⁻/2}, M = 0 for 1/6 < α < 5/6, M = M^ε for ‖α‖ < 1/6, M = M^ε/2 for ‖α‖ = 1/6, and the radial limit of g₃ − M is F^{Sch}_{k′}(X₀; Q₀) for ‖α‖ ≠ 1/6 (= G_{k′} when α ≠ ½, see Corollary 103) and C₀ + 3(½ − A/B)R for ‖α‖ = 1/6, which is [u⁰](e^{3(½−A/B)u}G_{k′}(X₀e^u; Q₀)) for G = R/u + C₀ + O(u). The whole adds that M^± are modular of weight ½ up to a rational power of q (through the eta multiplier), and M^±/2 are constant multiples.
- **Scope:** over ℂ. The two results of Jang–Löbrich stay cited hypotheses, as in Corollary 103. "Weakly holomorphic modular form" is stated as modularity of weight ½ for a congruence group up to a power of q, which is how M^± (theta-type series of weight ½) are modular.
- **Verdict:** matches (given the two cited results of Jang–Löbrich).
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`3288bbd`, `e47a452`) `n77_corollary104` and `n77_corollary104_modular`, without `g3_JL7` and `g3_JL25`. Matches.

## v242 Theorem 260

- **Lean:** `MockTheta.G3.theorem260`, `lean/MockTheta/G3BoundaryThm.lean`; status proved.
- **Statement:** given Jang–Löbrich's eq. (7) (`g3_JL7`), for a, b, A, B, h, k as in the statement and α ∈ {1/6, 5/6}: the expansion G_{k′}(X₀e^u; Q₀) = R/u + C₀ + o(1) exists, and for every such R, C₀, g₃(ζ_b^aq^A, q^B) − ½M^ε(q) → C₀ + 3(½ − A/B)R as t → 0⁺ along q = ζ_k^he^{−t}, and this value is the constant term of e^{3(½−A/B)u}G_{k′}(X₀e^u; Q₀).
- **Scope:** over ℂ. The addendum's O(u) remainder is replaced by o(1), which determines the same R, C₀. Lemmas P326, P327, P319 and Theorem 250 are formalised; eq. (7) of Jang–Löbrich stays a cited hypothesis, as everywhere in the g₃ results.
- **Verdict:** matches (given the cited eq. (7)).
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`3288bbd`) `MockTheta.N77.n77_theorem260`, without `g3_JL7`. Matches.

## v244 Lemma P329

- **Lean:** `MockTheta.T2.lemmaP329_a` ("a", `T244.lean`), `MockTheta.T4.lemmaP329_b` ("b, as formal series"), `lemmaP329` ("a and b, without the absolute convergence", `T4244.lean`), `lemmaP329_b_full` ("b") and the whole `lemmaP329_full` (`T4244C.lean`); status proved.
- **Statement:** (a) (α^{(1)}, 1) is a Bailey pair relative to a = q and (α^{(0)}, 𝟏_{n≥1}) one relative to a = 1 (Mathlib-style `Bailey.IsBaileyPair`, the sums of the statement for all n ≥ 0). (b) the four Hecke–Rogers identities for θ₄ψ₀, θ₄ψ₁, −F₃(1, 1; q), F₁(1, 1; q) in K⸨X⸩ for every field, and for every complex |q| < 1 the cone sums converge absolutely to the values.
- **Scope:** formal and over ℂ, as in the addendum. Bailey's lemma and Bailey inversion are proved in QSeries, so the label's "given" is discharged.
- **Verdict:** matches.

## v246 Lemma P334

- **Lean:** `MockTheta.Z2.lemmaP334`, `lean/MockTheta/Z2Frob.lean`; status proved.
- **Statement:** (1) for m ≥ 3 odd and ζ primitive: every c_i is real and in ℤ[ζ + ζ⁻¹], c₀ = c_d = 1, Q_m, Q\*_m monic of degree d with constant term 1, and every zero z of A(h/m; z) on |z| = 1 gives the common root u = η/z of modulus 1; (2) for m = p^ar, ζ_m = ζ_rζ_{p^a} and a prime 𝔓 above p: Q_m ≡ (1 + 4u^r)^{(p^a−1)/2}Q_r(u; ζ_r) and Q\*_m ≡ (u^r + 4)^{(p^a−1)/2}Q\*_r(u; ζ_r) mod 𝔓, coefficientwise; (3) the congruence for tr N_{p^a}(x; 1 + π) − 1 in 𝔽_p[π][x]. I compared the three parts with the addendum's items 1–3.
- **Scope:** over ℂ and its ring of algebraic integers (𝔓 a prime of 𝒪 above p), the addendum's ℤ[ζ_m] being contained in it. Lemma P309 and Theorem 245 are formalised.
- **Verdict:** matches.

## v246 Lemma P335

- **Lean:** `MockTheta.Z3.lemmaP335_1` ("1, weighted expansions"), `lemmaP335_2` ("2", `Z3P335.lean`) and the whole `lemmaP335` (`Z3Val.lean`); status proved.
- **Statement:** (1) for p = 3, every a ≥ 1: the weighted expansions of N_{3^a}(−1 + s; 1 + π) and Q_{3^a}(−1 + t; 1 + π) modulo weight > 3^a − 1 (as membership in the ideal `wI` of elements of weight ≥ 3^a); for a ≥ 2 the expansion of N_{3^a}(−η_a^{−1}; 1 + π) modulo π^{L+2}, L = 3^{a−1}, so v_π(Q_{3^a}(−1; ζ)) = L + 1 < 2L and Q_{3^a}(−1; ζ) ≠ 0 for every primitive 3^a-th root ζ; (2) for p = 5 the weighted expansions of N_{5^a}(1 + s; 1 + π) and Q_{5^a}(1 + t; 1 + π) modulo weight > 2·5^a − 2.
- **Scope:** 𝔽₃[π][s], 𝔽₅[π][s] with the gradings of the addendum, and ℂ for the nonvanishing. Lemma P334 is formalised.
- **Verdict:** matches.

## v246 Theorem 267

- **Lean:** `MockTheta.Z3.theorem267` (tagged "gcd, and M97 only in the direction zero ⇒ p = 5", `Z3T267.lean`) and the whole `theorem267_full` (`Z3M97.lean`); status proved.
- **Statement:** for m = p^a an odd prime power, ζ primitive, η = ζ^{(m+1)/2}: Q₃ = Q\*₃ = u + 1; for p = 5, Q_m = (u − η)(u − η⁻¹)G and Q\*_m = (u − η)(u − η⁻¹)G\* with G, G\* coprime; for p ≥ 7 or (p = 3, a ≥ 2), Q_m and Q\*_m coprime. M97 (a) and (b) as equivalences: for ζ = e^{2πih/m}, on |z| = 1 with |w| < 1, A(h/m; z) = 0 iff p = 5 and (z = 1, h ≡ ±2) or (z = ζ, h ≡ ±1); and the same for W_j.
- **Scope:** over ℂ; a gcd statement as a factorisation with coprime cofactors. Theorem 245, Corollary 99 and Lemmas P334, P335 are formalised.
- **Verdict:** matches.

## v246 Theorem 268

- **Lean:** `MockTheta.Z2.theorem268`, `lean/MockTheta/Z2Frob.lean`; status proved.
- **Statement:** (1) for 5 ∤ m, T_m(ζ^j; ζ) ≠ 0 for all j and W₀ ≠ 0 at every m-th root z; for 3 ∤ m, T_m(−ζ^j; ζ) ≠ 0 and Q_m(−1; ζ) ≠ 0. (2) for p ≥ 7, gcd(Q_{5p^a}, Q\*_{5p^a}) = (u − η)(u − η⁻¹), hence M97 (a), (b) for 5p^a. (3) for p ≥ 7, every common divisor of Q_{3p^a}, Q\*_{3p^a} divides u + 1, hence M97 (a) for 3p^a. (4) the lifting criterion: under the two gcd hypotheses in k[u], (★) holds for p^ar for every a ≥ 1.
- **Scope:** over ℂ; in (4) the prime 𝔭 of ℤ[ζ_r] is replaced by a prime 𝔓 of the algebraic integers above p (the residue field only grows, which does not change coprimality or gcd degrees), and the hypothesis gcd(Q_r, 1 + 4u^r) = 1 of the addendum is dropped as unnecessary, so (4) is stronger. In (2), M97 holds for every w, not only |w| < 1.
- **Verdict:** matches.

## v247 Lemma P336

- **Lean:** `MockTheta.T2.lemmaP336` ("1 and the closed form in 2", `T247.lean`) and the whole `MockTheta.Z4.lemmaP336` (`Z4P336.lean`); status proved.
- **Statement:** (1) c_n(E_B) = 0 for n = 0, n even, n ≡ 1, 7 mod 8; (2) for D = 5^aM ≡ 3 mod 8, 5 ∤ M: c_D(E_B) = (3 + (−5)^aχ₅(M))/8·σ₁^{χ₄₀}(M), this is an integer, and c_D(E_B) ≡ 3H(D) mod 2 (H the Hurwitz class number, `z4_H3`).
- **Scope:** exact over ℚ; for every b (the free parameter of E_B), as in v247.
- **Verdict:** matches.

## v251 Lemma P340

- **Lean:** `MockTheta.BlrRoots.lemmaP340_1` ("1", `S251.lean`), `MockTheta.T2.lemmaP340_2` ("2") and the whole `lemmaP340` (`T251.lean`); status proved.
- **Statement:** (1) in every commutative ring with an inverse qi of q, for every κ and M: v_κ^{(M)}(x) = π_κ(x) + x^κΣ_{n<M}(q)_nq^{−n(n+1)−κn}xⁿ + (q)_M·c for some c; (2) π_κ(1; q) = π_κ^{v154}(q).
- **Scope:** every commutative ring, which contains ℤ[q, q⁻¹, x]; M ≥ 0 (the addendum: M ≥ 1). Theorem 274 of v250 is formalised.
- **Verdict:** matches.

## v253 Theorem 281

- **Lean:** `MockTheta.Z2.theorem281`, `lean/MockTheta/Z2Gauss.lean`; status proved.
- **Statement:** for q₀ a primitive m-th root, x₁, x₂ ≠ 0 with (1 − x₁^m)(1 − x₂^m) = 1 and γ^m = 1/(1 − x₁^m): T_m(x₁, x₂) = (g/m)s(x₁; γ)s(q₀x₂; q₀/γ) with g, u as in the statement; u^m = (−1)^{m−1} and |g|² = m.
- **Scope:** over ℂ, m > 0.
- **Verdict:** matches.

## v253 Corollary 114

- **Lean:** `MockTheta.Z2.corollary114`, `lean/MockTheta/Z2GaussCor.lean`; status proved.
- **Statement:** given (2.1) (the hypothesis `H21`, the closed form of s(a; z)^m on z^m(1 − a^m) = 1): (2.2) g^m = (−1)^{m(m+3)/2}q₀^{2(m−1)m(m+1)/3}(m^m/D_m)u^{m(m+1)/2}, and Lemma P326 (a) at (x₁, x₂) ⟺ (2.2).
- **Scope:** over ℂ. (2.1) is a hypothesis, as the label says ("the star-square relation (2.1) cited" in the commit); Lemma P326 (a) is formalised separately.
- **Verdict:** matches (given (2.1), as in the addendum).

## v261 Corollary 125

- **Lean:** `MockTheta.Z2.corollary125_1_2` ("1 and 2", `Z2RogersInt.lean`), `MockTheta.N1.corollary125_3` ("3", `N1Cor125.lean`); status partial.
- **Statement:** 𝒲_{[h]}(T; p) ≠ 0 for |T| = 1 and every primitive h-th root p when (1) h = ℓ^a, ℓ odd prime, a ≥ 1; (2) h = 3ℓ^a, ℓ ≥ 5; (3) h = 5ℓ^a with ℓ ≠ 29, or h = 7ℓ^a with ℓ ∉ {2, 338687}.
- **Scope:** over ℂ. (3) is slightly broader than the addendum (ℓ = 5 and a = 0 are allowed; h = 5ℓ^a with ℓ = 2 is not excluded, where 𝒲 is still defined in Lean); the norms N₅ = 29², N₇ = 2⁶·338687² come from Bézout certificates. **Not formalised:** (4), every odd h ≤ 9999 (the exact computation of §3).
- **Verdict:** matches in part (1, 2, 3).

## v261 Corollary 127

- **Lean:** `MockTheta.Z2.corollary127_1_2` ("1 and 2"), `MockTheta.N1.corollary127_3` ("3"); status partial.
- **Statement:** φ₀(−ζ) ≠ 0 and φ₁(−ζ) ≠ 0 for every primitive root ζ of order h = ℓ^a (ℓ odd), 3ℓ^a (ℓ ≥ 5), 5ℓ^a (ℓ ≠ 29), 7ℓ^a (ℓ ∉ {2, 338687}).
- **Scope:** over ℂ. The range "every odd h ≤ 9999" is not formalised, as for Corollary 125 (4). The paragraph on El Bachraoui's paper is not a statement.
- **Verdict:** matches in part (the ranges of Corollary 125 (1)–(3)).

## v261 Lemma P354

- **Lean:** `MockTheta.Z2.lemmaP354`, `lean/MockTheta/Z2Reduce.lean`; status proved.
- **Statement:** for ℓ prime, h = ℓ^ar odd, ℓ ∤ r, p = p_rp_ℓ with p_r primitive of order r and p_ℓ^{ℓ^a} = 1, 𝔓 a prime of the algebraic integers containing ℓ: (i) p ≡ p_r mod 𝔓, and 1 − p_r^j ∈ 𝔓 only for r | j (order exactly r); (ii) c_n(p) ∈ 𝔓 for n > (r − 1)/2; (iii) c_n(p) ≡ c_n(p_r) mod 𝔓 for every n, c_n(p_r) = (−1)ⁿp_r^{n(n+1)}(p_r; p_r²)_n (which lies in 𝔓 itself for n > (r − 1)/2). The statement for p⁻¹ is the lemma applied to p⁻¹ = p_r⁻¹p_ℓ⁻¹, as the docstring says.
- **Scope:** over ℂ and its algebraic integers; p_ℓ need not have order exactly ℓ^a (broader).
- **Verdict:** matches.

## v261 Lemma P355

- **Lean:** `MockTheta.Z2.lemmaP355`, `lean/MockTheta/Z2Rogers.lean`; status proved.
- **Statement:** for p a primitive h-th root, h odd, T ≠ 0: 𝒲_{[h]}(T; p) = (Q; Q)_dT^dG_d(p/T; Q), Q = p², d = (h − 1)/2.
- **Scope:** any field. The reformulation in words ("the same as …") is the identity itself.
- **Verdict:** matches.

## v261 Theorem 293

- **Lean:** `MockTheta.Z2.theorem293`, `lean/MockTheta/Z2Reduce.lean`; status proved.
- **Statement:** for h ≥ 3 odd, ℓ prime, h = ℓ^ar with a ≥ 1, ℓ ∤ r and ℓ ∤ N_r: for every primitive h-th root p there is no pair T, T′ with 𝒲_{[h]}(T; p) = 0 = 𝒲_{[h]}(T′; p⁻¹) and TT′ = 1, and 𝒲_{[h]}(T; p) ≠ 0 for |T| = 1.
- **Scope:** over ℂ. Lemma P354 is formalised.
- **Verdict:** matches.

## v110 Lemma P90

- **Lean:** `MockTheta.Z9.z9_lemmaP90_i` ("i", `Z9T120.lean`), and now `MockTheta.N4.n4_lemmaP90_ii` ("ii") and the whole `n4_lemmaP90` (`N4P90.lean`); status proved.
- **Statement:** (i) for 0 < |q| < 1, v ∈ ℂ and every δ ∈ (0, 1] with δ ≤ |1 − vqⁿ| for all n ≥ 0: |(v; q)∞| ≥ δ²|q|^{1/2}(|q|; |q|)∞²exp((log⁺|v|)²/(2 log(1/|q|))).
- **Scope:** over ℂ. The text's δ = min(1, inf|1 − vqⁿ|) is the largest admissible δ, so the formal form (any lower bound up to 1) is the same statement. (ii), the bound on |F(y)| in a sector, was not stated at the first review; it is now (below).
- **Re-review (23 Dec 2026, `87dbba5`):** (ii) for every ψ > 0 (the text: 0 < ψ < π/2; for ψ ≥ π/2 the sector is at most a ray), β = arg b, c₁ = (π/2)min(sin 2ψ, sin 2β, tan β): constants C > 0, c₂ depending on x, u, ψ with |F(y)| ≤ Cρ⁻²exp(−c₁|y|² + c₂|y|) for ψ ≤ arg y ≤ π − ψ, ρ = min(1, dist(y, P)) > 0; also for the holomorphic integrand G. As stated in v110.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part ((i))").

## v110 Theorem 120

- **Lean:** `MockTheta.Z9.z9_theorem120_Gamma` ("the contours Γ(δ₁, δ₂)", `Z9T120.lean`), `z9_theorem120_C` ("the contours C(y₀; θ₁, θ₂)") and the whole `z9_theorem120` (`Z9C120.lean`); status proved (`1063861`).
- **Definitions:** F(y) = Φ_b(y)e^{−πiy²/2 + 2πiuy}; the poles of Φ_b at c_b + i(mb + n/b), m, n ≥ 0, written as i((m + ½)b + (n + ½)/b) (`z9_pt`); the contour integrals as the difference of the two ray integrals from the corner (`z9_IGamma`, `z9_IC`); the right side `z7_R120` = −ib e^{−πic_b²/2 + 2πiuc_b}((Q)∞/(Q̃)∞)[EẼ + EÕ + OẼ − OÕ] at Y = iQ^{1/4}e^{−2πub}, Ỹ = −iQ̃^{1/4}e^{−2πu/b}.
- **Statement:** for Im x > 0 and every u: ∫_{Γ(δ₁,δ₂)} F = 𝓡(u) for 0 < δ₁, δ₂ ≤ ½; ∫_C F = 𝓡(u) for π/2 + β < θ₁ < π, 0 < θ₂ < π/2 − β with every pole of the form y₀ + se^{iθ₁} + te^{iθ₂}, s, t > 0 ("all poles above").
- **Scope:** over ℂ, unconditional: the inversion relation of Φ_b, the label's given, is proved in Lean (`1063861`), so the formal statement is stronger than the label. The middle term 2πiΣRes of the text's display is the proof, not stated.
- **Verdict:** matches.

## v108 Theorem 119

- **Lean:** `MockTheta.M5.theorem119`, `lean/MockTheta/M5Theorem119.lean` (data `M5Data.lean`, 204 kernel-checked identities in `M5K01` to `M5K12`); status proved (`727169b`).
- **Definitions:** m(z)_{ij} = Σ_c C[i, j, c]ϑ_c(z)/η(z), ϑ_c(z) = Σ_s(−1)ˢe(z(70s + c)²/280), η Mathlib's, the array C (`m5_C`) with rows (5,3), (5,1), (3,3), (3,1), (1,3), (1,1) and columns (3,1), (1,1); W₁ = (2/√5)cos(παα′/10), W₂ = (4/√35)cos(παα′/14)cos(πββ′/10), as in v99 and v108 §1. **Checked:** the array C reproduces the m(z) of v108 §0 item 1 (−ε_a e((Q₁ − Q₂(a))z) times the theta tables of v106 over (Q)∞, signs and fractional powers included): with my own construction of m from `psi_star/v108/check_v108.py` the twelve entries agree to 10⁻³⁰ at z = 0.13 + 1.05i and −0.31 + 0.92i. So the Lean m is the addendum's m, not only a matrix of the same shape.
- **Statement:** m(z)W₁ = W₂m(−1/z) for Im z > 0.
- **Scope:** over ℂ; the S-laws of ϑ_c and η are proved (Poisson summation, Mathlib's Jacobi theta functional equation and η(−1/z)), and the 204 identities in ℚ(ζ₁₄₀) are checked by the kernel modulo Φ₁₄₀, as `exact.py` did them. The second relation of Observation M16, m(z + 1) = D₂m(z)D₁⁻¹, is not part of Theorem 119 and is not stated.
- **Verdict:** matches.

## v169 Observation M46

- **Lean:** `MockTheta.N6.n6_v170_observationM46`, `lean/MockTheta/N6V170T164.lean`; status proved.
- **Definitions:** Λ₀ = λ₀, Λ₂ = λ₁ of `rk_lam163` with x = φ^{−1/N} and 𝑴 = `rk_M163`, as in the entry of v169 Lemma P163; ρ = Λ₂/Λ₀; χ = (N/5) is Mathlib's Legendre symbol.
- **Statement:**
  - (a) For ζ a primitive root of order N = 2M with 5 ∤ N: |ρ| = φ^{−χ}, and (ρφ^χ)^N = 1.
  - (b) For 5 | N and ζ = e(h/N), gcd(h, N) = 1: both off-diagonal entries of 𝑴(ζ) vanish; Λ₂ = 0 for h ≡ ±1 mod 5 and Λ₀ = 0 for h ≡ ±2 mod 5.
- **Scope:**
  - Over ℂ, for every even N, not only the 173 roots with N ≤ 40 of the verification.
  - (b) says that 𝑴 is diagonal, which is stronger than "triangular" in the text and consistent with Theorem 164 (ii) of v170 (T diagonal).
  - The table and the remark on Schur are commentary.
- **Verdict:** matches.

## v170 Lemma P164

- **Lean:** `MockTheta.N6.n6_v170_lemmaP164`, `lean/MockTheta/N6V170P164.lean`; status proved.
- **Definitions:**
  - S_n = A₀⋯A_{n−1} with A_k = [[1, w^{k+1}], [1, 0]], and T(w) = S_N.
  - D and e follow the recurrence y_{κ+2} = y_{κ+1} + w^κy_κ, with (D₀, D₁) = (0, 1) and (e₀, e₁) = (1, 0).
- **Statement:**
  - (a) S_n = [[D_{n+1}, ζⁿD_n], [e_{n+1}, ζⁿe_n]] for every n, the form of T, and det T = −1.
  - (b) T(ζ)(−Λ₀, Λ₂) = φ(−Λ₀, Λ₂) and T(ζ̄)(Λ₂, Λ₀) = −φ⁻¹(Λ₂, Λ₀); trace 1; the eigenvalues are exactly φ and −1/φ; e_N = 1 − D_{N+1}.
  - (c) The table of v170 §0, row by row: N ≡ 2, 4, 6, 8, 0 mod 10 give D_{N+1} = 0, 1, 1, 0, ζ^{N/10} + ζ^{−N/10} and e_{N+1} = ζ^{(N−2)/10}, ζ^{−(N+1)/5}, ζ^{(N−1)/5}, ζ^{−(N+2)/10}, 0.
  - Also the vanishing of the Gaussian binomials [N; c] at ζ for 0 < c < N, and D_{N+1}, e_{N+1} as the sums of Lemma P88 of v107.
- **Scope:** over ℂ, ζ a primitive root of order 2M. The givens of the label (Corollary 35 of v168, Lemma P163, Lemma P88) are formalised.
- **Verdict:** matches.

## v170 Theorem 164

- **Lean:** `n6_v170_theorem164_i` ("i"), `n6_v170_theorem164_ii` ("ii") and the whole `n6_v170_theorem164`, `lean/MockTheta/N6V170T164.lean`; status proved.
- **Statement:**
  - (i) For 5 ∤ N: Λ₀, Λ₂ ≠ 0, and ρ = −e_{N+1}/(D_{N+1} + 1/φ). The four closed forms are −φζ^m (N = 10m + 2), −ζ^{−(2m+1)}/φ (10m + 4), −ζ^{2m+1}/φ (10m + 6) and −φζ^{−(m+1)} (10m + 8); these are the text's −φζ^{(N−2)/10}, −ζ^{−(N+1)/5}/φ, −ζ^{(N−1)/5}/φ, −φζ^{−(N+2)/10}. Also |ρ| = φ^{−(N/5)} and (ρφ^{(N/5)})^N = 1.
  - (ii) For 5 | N, ζ = e(h/N): T = diag(δ, 1 − δ) with δ = 2cos(πh/5) = ζ^{N/10} + ζ^{−N/10}. For h ≡ ±1 mod 5, δ = φ and Λ₂ = 0 ≠ Λ₀; for h ≡ ±2 mod 5, δ = −1/φ and Λ₀ = 0 ≠ Λ₂.
- **Scope:** over ℂ. (ii) adds the non-vanishing of the other Λ, which the text implies.
- **Verdict:** matches.

## v213 Corollary 74

- **Lean:** `MockTheta.N6.n6_corollary74`, `lean/MockTheta/N6Cor74.lean`; status proved.
- **Statement:** for every j and complex s ≠ 0, 1: a_j(0, 0; (1 − s)/s) = [h^j] exp(Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!), with a_j the coefficients of Lemma P252 (`aS`).
- **Scope:** pointwise for every s ≠ 0, 1, which is the identity of rational functions in the text. Lemmas P252 and P191 (the givens) are formalised.
- **Verdict:** matches.

## v236 Corollary 101

- **Lean:** the conditional forms of the first review (`MockTheta.N6.n6_c101_a`, `n6_c101_b`, now without tags), `MockTheta.N9.n9_c101_a`, `n9_c101_b`, `n9_c101` (given Watson's relations, and P315), `MockTheta.N12.n12_c101_a` ("a"), `n12_c101_b`, `n12_c101` (given P315), and the whole `MockTheta.N11.n11_c101_b` ("b"), `n11_c101` (`N11Radial.lean`); status proved.
- **Statement:**
  - (a) For odd m and ζ = e(h/m): φ₀(−ζ²), φ₁(−ζ²) terminate at n = (m − 1)/2; φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ) and φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ).
  - (b) For 5 | m: the radial limits of F₀ and χ₀ for h ≡ ±1 mod 5, and of F₁ and χ₁ for h ≡ ±2 mod 5. These are the text's cases k ≡ ±2 and k ≡ ±1 for ω = ζ² = e(k/m), by the equivalence stated there.
- **Scope:** the hypotheses are more than the tag names.
  - Besides the conclusions of Lemma P314 (b) (radial continuity of f₀, f₁ and their values) and, in (b), Theorem 248, the Lean statements assume Watson's relations of v30 §1 (2φ₀(−q²) − f₀ = θ₄G, f₁ + 2φ₁(−q²)/q = θ₄H, and the two relations for F₀, F₁).
  - They also assume the bounds |θ₄(0, ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)} and |G|, |H| ≤ Ce^{π²/(60m²t)}.
  - The label names Watson's relations as a given. The proof calls the bounds "standard" and derives the second from the Rogers–Ramanujan modular law, but they are not named in the label or the tag.
  - The tags would be exact as "a, given Lemma P314, Watson's relations and the bounds for θ₄, G, H" (and the same plus Theorem 248 for b).
- **Re-review (23 Dec 2026, evening):** the tags now name all hypotheses of the Lean statements, as requested (`5bb7042`); the open request is done.
- **Re-review (23 Dec 2026, evening):** Watson's relations are proved for |q| < 1 (`n12_watson_W0`, `n12_watson_W1`, by Watson's rearrangement), the bound for θ₄ is proved, and Lemma P315 (c) is proved (below), so (a) and (b) hold with no hypotheses beyond those of the text. **The Lean development showed that the proof of (a) in v236 used a false bound**: |G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(60m²t)} fails already at m = 1 (`N9.n9_rr_hG_false`); the true order is e^{π²/(15m²t)}, because the transformed nome of the modular law has modulus e^{−4π²/(m²t)}. I confirmed it numerically (t·log G(e^{−t}) = 0.6498 at t = 0.05 against π²/15 = 0.6580; π²/60 = 0.164) and corrected the proof in v236; the conclusion is unaffected because 1/15 < 1/4. My check of v236 (18 Dec) missed it. The hypothesis "|G|, |H| ≤ Ce^{π²/(60m²t)}" quoted in my first review and in the open request was this false bound; the N6 statements that assumed it have lost their tags.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part, given more than the tag names"); the proof in the text had a wrong exponent, now corrected.

## v241 Theorem 258

- **Lean:** `MockTheta.N6.n6_t258_a` ("a"), the conditional forms `n6_t258_b`, `n6_t258` (given Theorem 249), `MockTheta.N9.n9_t258_b`, `n9_t258` (given Theorem 244), and now `MockTheta.N11.n11_t258_b` ("b") and the whole `n11_t258` (`N11Growth.lean`); status proved.
- **Statement:**
  - (a), first half: for K = ℚ(ζ_m), m = 5^a r with a ≥ 1 and r odd, 5 ∤ r, every primitive ζ ∈ 𝓞_K and every prime 𝔭 ∋ 5: v_𝔭(S′_{m−1}(1; ζ)) = v_𝔭(T′_m(1; ζ)) = 2·5^{a−1} − 1 (as `emultiplicity` of the principal ideal; `t3_dP ζ 1 0 1 m` and `t3_dP ζ 1 1 0 (m+1)` are these derivatives by their docstrings), so both are non-zero.
  - (a), second half: for ζ = e(h/m) ∈ ℂ, S′ ≠ 0, T′(1) ≠ 0, T_m(1) = T_m(ζ⁻¹) = 0 and T′_m(ζ⁻¹) = S′_{m−1}(1), so both roots are simple.
  - (b): for h ≡ ±1 mod 5, the asymptotic of |F(ζ; ζe^{−t})| as hypothesis (`n6_t258_asym`, the content of Theorem 249); then S′ ≠ 0 and |F| → ∞.
- **Scope:** the text says that (b) holds "unconditionally"; the label and the Lean statement give it from Theorem 249, whose asymptotic is assumed. What (b) adds to Theorem 249 is S′ ≠ 0 and hence the unboundedness, and that is proved.
- **Re-review (23 Dec 2026, evening):** (b) is now unconditional: S′_{m−1}(1; ζ) ≠ 0, the asymptotic |F(ζ; ζe^{−t})| = (πt/(5m))^{1/2}φ^{1/m}|S′_{m−1}(1; ζ)|e^{π²/(60m²t)} + O(te^{π²/(60m²t)}) and |F| → ∞, with Theorem 249 (below) and Theorem 244 in the bounded cases (below) proved. This is the "unconditionally" of the text.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v251 Lemma P341

- **Lean:** `MockTheta.N6.n6_lemmaP341_1` ("1", `N6V251A.lean`), `n6_lemmaP341_2` ("2, without the x-family", `N6V251B.lean`), and now `MockTheta.N7.n7_lemmaP341_x` ("2, the x-family"), `n7_lemmaP341_2` ("2") and the whole `n7_lemmaP341` (`N7V251B.lean`); status proved.
- **Statement:**
  - (1): the master identity for any sequence c_i in a commutative ring with q·q⁻¹ = 1 (exact, with the remainder (q)_M Σc_iR₁(i, M)), and its specialisation c_i = q^{i(i+1)/2}x^i. The text's congruence modulo (q)_M is given here with the explicit quotient.
  - Also the Kontsevich–Zagier congruence (x = −1) as existence of a quotient, and Cohen's identity σ^{(M)}(q⁻¹) + σ*^{(M)}(q) = (q)_M(q^{−M(M+1)/2} + 2Σq^{i(i+1)/2}R₁(i, M)).
  - (2): the bound on |(ζe^{−t})_n| for 0 < t ≤ 1/m with c_m of Lemma P339, the O(t) statement for bounded a_n, and the radial limits of σ and σ* with σ^{term}(ζ) = −σ*^{term}(ζ⁻¹) and the converse.
- **Scope:** the uniform limit for the x-family (|x| ≤ 1) in (2) is not formalised, as the tag says.
- **Re-review (23 Dec 2026, evening):** the x-family of (2): uniformly for |x| ≤ 1, Σ(Q)_nQ^{n+1}(−xQ)_n at Q = ζe^{−t} tends to Σ_{i<m}(ζ)_iζ^{−i(i+1)/2}x^i = Σ_{n<m}(ζ)_nζ^{n+1}(−xζ)_n, with the cases x = 1 (−½σ*) and x = −1 (U(−1; q)), as in the text.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v251 Theorem 276

- **Lean:** `n6_theorem276_1` ("1", `N6V251A.lean`), `n6_theorem276_3` (with the analytic form of Corollary 29 as hypothesis, `N6V251B.lean`), and now `MockTheta.N7.n7_theorem276_2` ("2"), the whole `n7_theorem276` (`N7V251B.lean`) and `MockTheta.N8.n8_theorem276_3` ("3", `N8Lattice.lean`); status proved.
- **Statement:**
  - (1): 2u^{(M)}_{−κ} = v^{(M)}_κ(1; q) − π_κ ≡ 𝒢^{(M)}_κ modulo (q)_M (existence of the quotient), and the equality at a primitive m-th root of unity in any field.
  - (3): for functions U_κ on |Q| < 1 with U₀ = −2P₁, U₁ = −2QP₃ (the analytic cone sums) and the recurrence of −2u_{−κ} (the analytic form of Corollary 29 of v154): U_κ(ζe^{−t}) → 2𝒢^{(m)}_κ(ζ) = 2u^{term}_{−κ}(ζ).
- **Scope:** (2), the radial limits for |x| < 1, is not formalised, as the tags show.
- **Re-review (23 Dec 2026, evening):** (2) uniformly on |x| ≤ r < 1, v_κ(x; ζe^{−t}) → v^{(m)}_κ(x; ζ) = π_κ(x; ζ) + x^κΣ_{n<m}(ζ)_nζ^{−n(n+1)−κn}x^n; (3) now without hypotheses: `n8_u κ Q` is the sum at |Q| < 1 of the formal lattice value u_{−κ} (`uK`, even in s, read in Q = s²), and the hypotheses of `n6_theorem276_3` (the values at κ = 0, 1 through the analytic cone sums and the recurrence) are proved for it (`n8_two_u_hyp`). So the label's given (Corollary 29 of v154) is no longer assumed.
- **Verdict:** matches (re-reviewed 23 Dec 2026; was "matches in part").

## v251 Theorem 277

- **Lean:** `MockTheta.N6.n6_theorem277_1` ("1", `N6V251A.lean`), `n6_theorem277_2` ("2") and the whole `n6_theorem277` (`N6V251B.lean`); status proved.
- **Statement:**
  - (1): 2V^{(M)}_{−κ} ≡ 2𝓕^{(M)}_{−κ} modulo (q²; q²)_M and modulo (q)_M. The k = 1 cases appear in their truncated forms: Σ(q²)^{n+1}(q⁴; q⁴)_n ≡ 𝓕^{(M)}_0 (−½σ*(q²) against F₂(1,1; q⁻¹)), and σ^{(2M)}(−q) ≡ −2Σ(q²; q²)_r q^{−(r+1)²} (F₄(1,1; q⁻¹)).
  - (2): V_{−κ}(ζe^{−t}) → 𝓕^{(m)}_{−κ}(ζ) = V^{term}_{−κ}(ζ) for every κ ≥ 0 and every primitive m-th root of unity.
- **Scope:** in any commutative ring with q·q⁻¹ = 1 for (1); over ℂ for (2). "In the inverse limit" in the text is the family of congruences for all M.
- **Verdict:** matches.

## v251 Theorem 278

- **Lean:** `MockTheta.N6.n6_t278_part1` ("1"), `n6_t278_part2` ("2") and the whole `n6_t278_theorem278`, `lean/MockTheta/N6V251T278.lean`; status proved.
- **Statement:**
  - For every m ≤ c, the inner j-sum numerators of the truncated rules (N1, N3 for F₁, F₃ with the lattice values 2u^{(M+c)}; N2, N4 for F₂, F₄ with 2V^{(M+c)}) equal (q)_c times an explicit element, given the congruence of Theorem 276 (1), resp. 277 (1), with quotient A.
  - The quotients are congruent to the tuple's contribution modulo (q)_M.
  - For all k, ℓ, M: 2R^{(M)}_{k,ℓ} ≡ F₁^{(M)}(k, ℓ; q⁻¹) and 2R^{(3),(M)}_{k,ℓ} ≡ F₃^{(M)} modulo (q)_M.
  - At every primitive root of unity of order ≤ M, in any field, the equality.
  - For the second family: 2rule^{(M)}(F₂) ≡ 2F₂^{(M)} and rule^{(M)}(F₄) ≡ F₄^{(M)} modulo (q²; q²)_M and (q)_M.
  - Where (q)_c is a non-zero-divisor, the quotients are unique.
- **Scope:** in a commutative ring with q·q⁻¹ = 1. The rule sums are written with the quotients `Qt`, which is "the inner numerator is divisible by (q)_c" made explicit.
- **Verdict:** matches.

## v81 Theorem 78

- **Lean:** `MockTheta.N20.n20_theorem78_a`, `_b`, `_c` and the whole `n20_theorem78`, `lean/MockTheta/N20T78.lean`; status proved.
- **Definitions:**
  - θ₁(x) = Σ_n B^{n(n−1)/2}xⁿ = j(−x; B), and h_n = −B^{−n(n+1)/2}/(−s; B)_{n+1}.
  - φ(ξ) = −(1/(−s; B)∞)Σ_j B^{j(j+1)/2}s^j/((B; B)_j(1 − ξB^{j−1})).
  - H_ν(x) = Σ_n φ(νB^{−n})/θ₁(νB^{−n}/x) and g_ν(z) = z⁻¹H_ν(1/z). This is the text's g_ν(z) = z⁻¹Σ_n φ(νB^{−n})/θ₁(νB^{−n}z).
  - All as in v81 §0.
- **Statement:**
  - (a) h_n gives the only solution of (E_{B,s}) of the form z⁻¹Σ h_n z^{−n}.
  - (b) The series Σ h_n B^{n(n−1)/2}ξⁿ (for |ξ| < |B|) is the partial-fraction series, which converges off B^{1−ℕ₀}.
  - (c) H_ν converges absolutely for x ≠ 0; g_ν solves (E_{B,s}) wherever θ₁(νz) ≠ 0, and g_ν is meromorphic on ℂ∖{0}.
  - Assumptions: 0 < |B| < 1, −s ∉ B^{−ℕ₀}, ν ∉ B^ℤ.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v81 Observation D1

- **Lean:** `MockTheta.N20.n20_observationD1`, `lean/MockTheta/N20T80.lean`; status proved.
- **Statement:** as Theorem 80 of v82, which proves it (see there):
  - (g_ν(−1), g_ν(−1/R²)) = G + ε(ν)V₊;
  - ε(−1) + ε(R) = 0, so G = ½(g₋₁ + g_R);
  - ε(−R) = −s^h/8.
- **Scope:** the whole observation (it was numerical in v81 and is proved in v82).
- **Verdict:** matches.

## v82 Theorem 79

- **Lean:** `MockTheta.N20.n20_theorem79_a` (`N20T79a.lean`), `n20_theorem79_b` (`N20T79.lean`) and the whole `n20_theorem79` (`N20T79a.lean`); status proved.
- **Definitions:**
  - g_ν, H_ν as in Theorem 78; m as in v64.
  - ν^{(s)}_n = Σ_j(−s)^jB^{j²+nj}/(B; B)_j and Ψ^{(s)}_n = Σ_j(−s)^jB^{j²+nj}α_{j+n−1}/(B; B)_j, with α as in v76. As in v82 §0.
- **Statement:**
  - (a) For |B| < |z| < 1: Σ_n zⁿ(−1)ⁿ(−s; B)∞H_ν(−Bⁿ) = ν(sB/z; B)∞J_B³j(−zν)j(−z/ν)/(j(−z)j(ν)²) = (sB/z; B)∞j(−z)[m(1, B, −z) − m(1, B, ν)], and g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}[Ψ^{(s)}_n − m(1, B, ν)ν^{(s)}_n]/(−s; B)∞ for every n ∈ ℤ.
  - (b) g_ν(z) = −(1/(z(−s; B)∞))Σ_j[B^{j(j+1)/2}s^j/(B; B)_j]m(−B^j/z, B, −νz).
- **Scope:** the whole theorem, for any B and s.
- **Verdict:** matches.

## v82 Theorem 80

- **Lean:** `MockTheta.N18.n18_theorem80_eps` (part "the constant ε and its values, given Theorem 79 and I2"), `lean/MockTheta/N18T80.lean`; status partial.
- **Definitions:**
  - W = s₀ + Π𝔪(−t) in the variable t. By Theorem 48 of v64 this is v64's W = s₀ + Π(¼μ(−t) − A(t)).
  - ε(ν) = [m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J, with J = (t²; t²)∞.
  - s^h(t) = φ(t)[(t; t²)∞⁸ − 16t(−t²; t²)∞⁸]/(−t; t²)∞⁴. This is the text's a⁸, b⁴ with a = (t; t²)∞, b = Π.
  - c_B = J_B³/(4ψ(B)²) and T_B(z) = j(z; B)/j(−z; B), with B = t².
- **Statement:**
  - W − Δ = 2𝔪(t²)/Π² − ¼Π⁶J.
  - ε(ν) = ⅛Π⁶J − c_B·T_B(−ν)²/Π².
  - ε(−1) = ⅛Π⁶J = −ε(t) and ε(−t) = −s^h(t)/8.
  - For any vectors V±, any 𝔱 and q₀ satisfying (I2), q₀ = ½(S[θ]/J)V₊ + ½𝔱ΠV₋: q₀/Π + m(1, t², ν)V₊/Π² = G + ε(ν)V₊, with G = ½𝔱V₋ + ½WV₊.
- **Scope:** everything in the theorem except the identification (g_ν(−1), g_ν(−1/t²)) = q₀/Π + m(1, t², ν)V₊/Π², which is Theorem 79 (a), and (I2), which enters as a hypothesis on q₀. The text uses both in the same places. Hence partial, as tagged.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, late evening):** status now proved. `MockTheta.N20.n20_theorem80` (`N20T80.lean`) states the theorem whole: (g_ν(−1), g_ν(−1/t²)) = G + ε(ν)V₊ with g_ν the sums of Theorem 78 for (B, s) = (t², t), and V₊ = (A₁, tA₀), V₋ = (B₁, −tB₀), 𝔱 = 𝔗_{ε′} and G = ½𝔱V₋ + ½WV₊ the series of v57, v58 (`N20Pair.lean`; I checked them against v57 §2 and v59 §0). It also states ε(ν) in closed form, the three values, G = ½(g₋₁ + g_t), and g_{−t} = ½𝔱V₋ + ½(W − ¼s^h)V₊. Theorem 79 (a) and (I2) are now proved, (I2) over ℂ in `N20I2*.lean`, so nothing is assumed. Matches, whole.

## v83 Lemma P51

- **Lean:** `MockTheta.N20.n20_lemmaP51` (part "the identities i and ii"), `lean/MockTheta/N20T90P51.lean`; status partial.
- **Statement:**
  - (i) The change of the third variable: m(x, q, z₁) − m(x, q, z₀) = z₀J³j(z₁/z₀)j(xz₀z₁)/(j(z₀)j(z₁)j(xz₀)j(xz₁)), under the text's conditions.
  - (ii) f_μ − f_μ′ = e_Q·n_Q and g_ν − g_ν′ = e_P·n_P, with e_Q, e_P as in the text. Here f_μ is the sum of Theorem 78 for (B, s) = (Q, 1), and g_ν the one for (R², R).
  - n_Q = ρ(1/z)/j(−z; Q) with ρ(y) = Σ Q^{j²}y^j/(Q; Q)_j, and n_P with ρ_R(y) = Σ R^jB^{j²}y^j/(B; B)_j, B = R², as in v83 §0. These are written out in the statement.
  - Both are pointwise, where the theta values in the denominators are non-zero.
- **Scope:** the two identities. Not formalised: the sentence after them, that e_Q, e_P are elliptic with the poles and zeros described. Hence partial, as tagged.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. `MockTheta.N23.n23_lemmaP51` (`N23P51.lean`) adds the sentence after the identities: e_Q is invariant under z → Qz and e_P under w → Bw, with simple poles at the two points of the directions, a zero on −Q^ℤ (−B^ℤ) and one further zero. Matches, whole.

## v84 Lemma P52

- **Lean:** `MockTheta.N20.n20_lemmaP52_a` (part "a"), `lean/MockTheta/N20T90c.lean`; status partial.
- **Statement:** (a) m(1, B, ν) − m(1, B, ν′) = [S_B(ν′) − S_B(ν)]/J_B³, with S_B(ν) = Σ_{n∈ℤ}νBⁿ/(1 − νBⁿ)², for ν, ν′ ∉ B^ℤ.
- **Scope:** (a) only; (b) to (e) are not stated. Partial, as tagged.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. (b)–(e) are stated in `N23P52.lean` as in v84 §0: ε(ν) through S_B, δ(μ) through S_Q, the change of base S_B(e^{2πiα/x}) − S_B(e^{2πiα′/x}) = x²[S_Q(e^{2πiα}) − S_Q(e^{2πiα′})] with the points of order two, and κ₊x²/(Π²J_B³) = (Q; Q²)∞²/(2J_Q³). Matches, whole.

## v89 Lemma P61

- **Lean:** `MockTheta.N20.n20_lemmaP61`, `lean/MockTheta/N20T79.lean`; status proved.
- **Statement:** g^s_ν(z) = 1 + (1 + s/B)(z/B)g^{s/B}_ν(z/B).
- **Hypotheses:** the text's −s, −s/B ∉ B^{−ℕ₀} (as 1 + sBⁿ ≠ 0 for all n and 1 + s/B ≠ 0, which together are the same) and ν ∉ B^ℤ, pointwise where θ₁(νz) ≠ 0.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v89 Theorem 90

- **Lean:** `MockTheta.N20.n20_theorem90_a` (`N20T90.lean`), `n20_theorem90_b` (`N20T90b.lean`), `n20_theorem90_c_identities` and `n20_theorem90_d_identities` (`N20T90d.lean`); status partial.
- **Definitions:** as in v89 §0:
  - K(z; μ, E) = z⁻¹Σ_nφ̂_E(μB^{−n})/θ₁(μB^{−n}z), with φ̂_E entire in E;
  - R_μ = K(z; μ, −1)/J and K₁ = ∂_E K|_{E=−1}/J;
  - λ(t) = t·j′(t)/j(t);
  - 𝒢̃_μ = K₁ − (z∂_z − μ∂_μ + λ(−z))R_μ and 𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)R_μ;
  - n = ρ(1/z)/j(−z) with ρ(u) = Σ(−1)^jB^{j²}u^j/(B; B)_j;
  - L₋₁u = u − (z/B)σu + (z/B²)σ²u (`ve_L`).
- **Statement:**
  - (a) f^E_μ − R_μ/(1 + E) − (K₁ − c₁R_μ) = O(1 + E) as E → −1, where f^E_μ is the sum of Theorem 78 with s = E; and L₋₁R_μ = 0.
  - (b) L₋₁𝒢̃_μ = 1 and L₋₁𝒰_μ = 1.
  - (c) 𝒢̃_μ = 𝒢̃_{1/μ}, 𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]n/J, and the independence of 𝒢^∘.
  - (d) The formula for 𝒰_μ − 𝒢̃_μ and the closed form of μ∂_μR_μ.
  - Everything holds pointwise at z ≠ 0 away from the zeros of the theta functions involved.
- **Scope:** not formalised: the statements on the poles in (c) (no poles on S_μ; simple poles on the lattice) and (d) (at most simple poles, on S_μ only). Hence partial, as tagged.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. `N23T90Poles.lean` adds the statements on the poles: (c) 𝒢̃_μ has no poles on S_μ, and its poles are simple and on the lattice; (d) 𝒰_μ has at most simple poles, on S_μ only. The whole is `MockTheta.N23.n23_theorem90`. Matches, whole.

## v233 Lemma P306

- **Lean:** `MockTheta.N16.n16_p306_bc` ("b and c", without hypotheses), `n16_p306` ("given Theorems 16, 17 of v24": (a)–(d) under the hypothesis `n16_Hyp1617`), `lean/MockTheta/N16P306.lean`, and `MockTheta.N19.n19_p306` ("with M₁, M₀ the Mordell integrals of v24 Theorem 17": (a)–(d) without hypotheses, `lean/MockTheta/N19P306.lean`); status partial.
- **Definitions:** as in v233 §0:
  - Ψ̃(x) = (q^{11/60}ψ₁, q^{−1/60}ψ₀) and Φ̃(y) = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p)), with p = e(y/2). t = −2πix.
  - M₁ = (60t/π)^{1/2}L(2/5, 10t) and M₀ = (60t/π)^{1/2}L(1/5, 10t).
  - L(r, α) = ∫₀^∞ e^{−3αu²/2}·2cosh(3(r − ½)αu)/(2cosh(αu) − 1) du. I checked by hand that this is v24's kernel [cosh((3r − 2)αu) + cosh((3r − 1)αu)]/cosh(3αu/2): sum to product, then cosh 3y/cosh y = 2cosh 2y − 1. Lean also proves it (`n16_kernel_eq`).
  - ϱ = `rrRho`; ι(g) = (a −b; −c d); γ₂ = (1 0; 2 1).
- **Hypothesis:** `n16_Hyp1617` is the two laws of Theorem 16 of v24 for ψ₁ and ψ₀, with M as in Theorem 17. It is written with c± = (π(5 ± √5)/(10t))^{1/2}, which are (π/t)^{1/2} times the entries (2/√5)s₂ and (2/√5)s₁ of 𝒮. So it is (a) written out entrywise. The text also takes (a) from Theorems 16 and 17.
- **Statement:**
  - (a) Ψ̃(x) = (π/t)^{1/2}𝒮Φ̃(−1/x) − ½M(x).
  - (b) The two periods, with e(l/6)ϱ(T^{−l}) and e(−k/24)ϱ(T^{−2k}).
  - (c) |M₁|, |M₀| ≤ 30 on all of ℍ. The text's C₀ is not explicit.
  - (d) (T) and (E) with the principal root of 1 − 2kx, ι(T^l) = T^{−l}, ι(γ₂^{−k}) = γ₂^k, γ₂^{−k}·x = x/(1 − 2kx), and γ₂ = S·T^{−2}·S^{−1}.
- **Scope:**
  - (b) and (c) hold without hypotheses.
  - (a) and (d) hold given the laws of v24, as in the text ("proved, given Theorems 16, 17 of [Z]"). Hence partial, as tagged.
  - Lean adds (`n16_hyp_iff`) that by Lemma P315 (a) of v236 the hypothesis is equivalent to the two laws of Theorem 16 for f₁ and f₀.
- **Verdict:** matches as tagged.
- **Re-review (23 Dec 2026, evening):** `N19.n19_hyp1617` proves the hypothesis (through v24 Theorem 16 in the Mordell form, `n19_thm16`, and `n16_hyp_iff`), so `n19_p306` gives (a)–(d) without hypotheses, with M₁, M₀ the Mordell integrals. That is how v233 defines M (the kernel integrals of [Z], which Theorem 17 identifies with them). The tag stays partial only because the J form of M is not formalised. The statement of `n19_p306` is that of `n16_p306`. Matches.
- **Re-review (23 Dec 2026, late evening, at `dbda4b6`):** status now proved. `MockTheta.N21.n21_p306` (`N21Thm17.lean`) states (a)–(d) with M(x) = (M₁, M₀)ᵀ the kernel integrals of Theorems 16, 17 of v24, the text's own definition of M, with no hypothesis. The J form of M, missing before, is now formalised (v24 Theorem 17 below). Matches, whole.

## v233 Corollary 98

- **Lean:** `MockTheta.N16.n16_cor98_a` ("a") and the whole `n16_cor98`, `lean/MockTheta/N16Cor98.lean`; status proved.
- **Definitions:**
  - 𝔤 = `Z2.zf_g m ζ y` and A(h/m; 1) = `Z2.zf_Wc m ζ 1 y 0`. These are the quantities of Theorem 241 of v231 at z = 1, α = 0, with y > 0 and y^m = 1/φ, the text's y = φ^{−1/m}.
  - γ = (−h −d; m −c) with md + hc = 1 and c even, as in Theorem 244. ϱ = `rrRho`.
- **Statement:**
  - (a) |𝔤A| = (m/2)^{1/2}|ϱ(γ)₁₁|/((2/√5)s₂).
  - (b) The four values of |𝔤A|(2/m)^{1/2}, with s₁/s₂ = 1/φ, 1/((2/√5)s₂) = (√5/φ)^{1/2}, and the decimal 1.17557 to within 10⁻⁵.
  - (c) A = 0 if and only if 5 | m and h ≡ ±2 (mod 5).
  - In addition: ψ₁ is bounded on the radius if and only if A = 0, which is the sentence after (c).
- **Scope:** the whole corollary. The text's givens, Theorem 241 of v231 and Theorem 244, are both proved in Lean (`Z8.theorem241_a_one`, `N15.n15_t244`), so the corollary holds without hypotheses.
- **Verdict:** matches.

## v233 Lemma P307

- **Lean:** `MockTheta.N15.n15_p307_a` ("a"), `n15_p307_b` ("b"), `n15_p307_c` ("c") and the whole `n15_p307`, `lean/MockTheta/N15P307.lean`; built on `QSeries/Modular/RogersRamanujanRep.lean`, `IcosahedralWord.lean`, `RogersRamanujanMod5.lean`; status proved.
- **Definitions:** ϱ is `rrRho : SL(2, ℤ) →* U(2)`. ϱ(γ) is the unique matrix with W(γz) = ϱ(γ)W(z) for W = (q^{−1/60}G, q^{11/60}H). This needs the linear independence of the two functions, which is proved. ϱ(T) = diag(e(−1/60), e(11/60)). 𝒮 = ϱ(S) = (2/√5)(s₂, s₁; s₁, −s₂), with (2/√5)cos(π/10) = (2/√5)s₂ and (2/√5)cos(3π/10) = (2/√5)s₁. All as in v233 §2.
- **Statement:**
  - (a) 𝒮² = 1, (𝒮ϱ(T))³ = 1, ϱ(−γ) = ϱ(γ), and ϱ is the only homomorphism with these values at S and T.
  - (b) ϱ(T)⁵ = e(−1/12)·1. "Factors through PSL₂(𝔽₅) modulo scalars" is stated as: γ ≡ ±γ′ (mod 5) entrywise gives ϱ(γ) = u·ϱ(γ′) with |u| = 1.
  - (c) The text's cases, with d = γ₂₂ and c = γ₂₁. Lean indices 0, 1 stand for the text's 1, 2.
- **Scope:** the formalisation is stronger than the text in two ways:
  - ϱ is an honest homomorphism into U(2), not one modulo ±1;
  - the reason quoted in (b) (the triangle group (2, 3, 5), the reduction onto PSL₂(𝔽₅)) is replaced by a normal form modulo 5 carried along a word in S and T.

  Both are correct readings of the text. In (c), for 5 | c, Lean adds that the two nonzero entries have absolute value 1, which follows from unitarity.
- **Verdict:** matches.

## v233 Theorem 244

- **Lean:** `MockTheta.N15.n15_t244`, `lean/MockTheta/N15T244.lean`; status proved. It replaces `MockTheta.N11.n11_t244_bdd` (the bounded cases only).
- **Definitions:** Ψ̃(x) = (q^{11/60}ψ₁(q), q^{−1/60}ψ₀(q)) (`n15_Psi`), as in v233 §0. x = h/m + it/(2π), so q = ζe^{−t}. γ = (−h −d; m −c) with c even and md + hc = 1. ϱ = `rrRho` (Lemma P307).
- **Statement:**
  - There is a function E with |E(t)| = (π/(mt))^{1/2}e^{π²/(60m²t)} for all t > 0 such that the following are bounded by one constant for 0 < t ≤ t₀:
    - Ψ̃(x) − E(t)ϱ(γ)(1, 0)ᵀ, entry by entry;
    - ψ₁(ζe^{−t}) − E₁(t)ϱ(γ)₁₁, with E₁ = q^{−11/60}E;
    - ψ₀(ζe^{−t}) − E₀(t)ϱ(γ)₂₁, with E₀ = q^{1/60}E.
  - |E₁| = e^{11t/60}|E| and |E₀| = e^{−t/60}|E|.
  - The table of §0 for (|ϱ(γ)₁₁|, |ϱ(γ)₂₁|) in the four classes.
  - Both "if and only if" statements on boundedness.
- **Scope:** the whole theorem. The text does not fix the phase of E, and neither does Lean (E is given by its absolute value only).
  - **Not conditional:** the text proves the theorem given Lemma P306, that is Theorems 16 and 17 of [Z] (the Mordell integrals). The Lean proof does not use them. It writes 2Ψ̃ = B − (q^{11/60}f₁, q^{−1/60}f₀) with the bilateral vector B of v236, uses the exact descent of Lemma P315 (b), and uses that f₁ and f₀ stay bounded along the radius (Lemma P314 (b)).
  - **Checked by hand:** the decomposition 2Ψ̃ = B − (q^{11/60}f₁, q^{−1/60}f₀) is v236 §0.
- **Verdict:** matches, whole and without the text's given.
- **Earlier review (at `7526df9`):** `n11_t244_bdd`, the bounded cases only; matched in part, as tagged.

## v236 Lemma P314

- **Lean:** `MockTheta.N9.n9_p314_a` ("a"), `n9_p314_b` ("b") and the whole `n9_p314`, `lean/MockTheta/N9P314.lean`; status proved.
- **Statement:**
  - (a) For |z| > 2^{−1/m}: absolute convergence, the block ratio 1/(2z^m) of the terms, and (1/(2z))f₁(z; ζ) = F_{[m]}(z; ζ)/(2z^m − 1).
  - (b) For |z| ≥ 1: f₁(z; ζe^{−t}) = f₁(z; ζ) + O(t), the same for z = q = ζe^{−t} (f₁(q; q) = f₀(q)), and the radial limits of f₁ and f₀ with the values 2(ψ₁)_{[m]}(ζ), 2(ψ₀)_{[m]}(ζ).
- **Scope:** over ℂ. The block ratio is the content of the proof, stated in addition.
- **Verdict:** matches.

## v236 Lemma P315

- **Lean:** `MockTheta.N11.n11_p315_a` ("a", `N11Vector.lean`), `MockTheta.N15.n15_p315_b` ("b"), `N11.n11_p315_c` ("c") and the whole `N15.n15_p315`, `lean/MockTheta/N15P315.lean`; status proved.
- **Definitions:** B(x) = (q^{11/60}(2ψ₁ + f₁), q^{−1/60}(2ψ₀ + f₀)); D(y) = (2p^{−1/120}(φ₀(−p) + F₀(p) − 1), 2p^{71/120}(φ₁(−p)/p − F₁(p))), p = e(y/2); 𝒮 = (2/√5)(cos π/10, cos 3π/10; cos 3π/10, −cos π/10). As in v236 §0. ϱ = `rrRho` (v233 Lemma P307).
- **Statement:**
  - (a) B(x) = (−2ix)^{−1/2}𝒮D(−1/x) for x ∈ ℍ, the principal root. This is the text's (π/t)^{1/2} on the vertical line.
  - (b) The periods B(x + l) = e(l/6)ϱ(T^{−l})B(x) and D(y + 2k) = e(−k/24)ϱ(T^{−2k})D(y), now in the text's form. I checked that e(1/6)ϱ(T)^{−1} = diag(e(11/60), e(−1/60)) and e(−1/24)ϱ(T)^{−2} = diag(e(−1/120), e(−49/120)), and e(−49/120) = e(71/120): the diagonal form of the earlier statement.
  - (b) also gives the descent B(x) = λ·ϱ(γ)·D(2πi/(m²t) − c/m) with |λ| = (π/(mt))^{1/2} and γ = (−h −d; m −c).
  - (c) All four decay laws with the constants 4, 2 and the exponents 71/60, 71/120.
- **Scope:** the whole lemma. The descent now has ϱ(γ) itself, the matrix of v233 as a function of γ, where the earlier version had a unitary obtained along a word.
- **Verdict:** matches.
- **Earlier review (at `7526df9`):** (b) with a unitary along a word for ±γ; matched in part, as tagged.

## v236 Theorem 248

- **Lean:** `MockTheta.N9.n9_t248_a`, `n9_t248_b`, `n9_t248` (given Lemma P315 (c)), `n9_t248_b_root` ("b, reversal identities and radial continuity"), and the whole `MockTheta.N11.n11_t248_a` ("a"), `n11_t248_b` ("b"), `n11_t248` (`N11Radial.lean`); status proved.
- **Statement:**
  - (a) The radial limits lim ψ₁(rζ) = −½f₁(ζ) = −(ψ₁)_{[m]}(ζ) (h ≡ ±2) and the same for ψ₀ (h ≡ ±1), with the O(t^{−1/2}e^{−71π²/(60m²t)}) bound (`n9_decay`). The "agrees to all orders" is stated as O(t^N) for every N.
  - (b) At every primitive root of odd order: absolute convergence of F₀(−ω), F₁(−ω) with block ratio ½, radial continuity, and the reversal identities F₀(−ω) = 1 + (φ₀)_{[m]}(ω), F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω). For 5 | m, the two limits with the O(t^{−1/2}e^{−71π²/(120m²t)}) bounds.
- **Scope:** over ℂ; the whole statements need no hypotheses (Lemmas P314 and P315 (c) are proved).
- **Verdict:** matches.

## v237 Theorem 249

- **Lean:** `MockTheta.N9.n9_t249` (given Theorem 244: ψ₀ bounded on the radius, `N9T249.lean`) and the whole `MockTheta.N11.n11_t249` (`N11Growth.lean`); status proved.
- **Statement:**
  - For odd m, 5 | m, h ≡ ±1 mod 5, y > 0 with y^m = 1/φ: an analytic branch Y near ζ with Y(ζ) = y and (Y^m)² + Y^m = z^{−m} exists.
  - For every such branch, F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2}e^{π²/(60m²t)}(𝔤(y)/m²)·ζ·d/dz[A(z, Y(z))]|_{z=ζ} + O(te^{π²/(60m²t)}) with β = √5/φ, and the modulus formula with (πt/(5m))^{1/2}φ^{1/m}|S′_{m−1}(1; ζ)|.
- **Scope:**
  - The text's (z·dA/dz) is written with the branch Y (`zf_Wc m ζ z (Y z) 0`). That is the text's A as a function of z along the root y(z), as in v237.
  - The "consequently" (growth iff S′ ≠ 0) and the value at m = 5 are not stated as such; the first is Theorem 258 (b) (above), the second a numerical value.
  - The givens of the label: Lemmas P300 to P302 and Corollary 99 are formalised, and Theorem 244 in its bounded cases (above).
- **Verdict:** matches.

## v271 Lemma P366

- **Lean:** `MockTheta.N10.n10_lemmaP366`, `lean/MockTheta/N10P366.lean`; status proved.
- **Statement:** the dictionary of v271 §0 item 1 term by term:
  - each tuple's term of H_n(k, ℓ; b; 1/Q) is Q^{(k−1)bn−(k−1)n(n+1)} times the term of ν = (n_{j+1} − n_j) in (W5) for K = k − 1, i = ℓ, i′ = k, L = 2n − b + 1;
  - c_j = m_j for 1 ≤ j ≤ k − 1;
  - c_{k−1} = (k − 1)(2n − b) + ℓ − 1 − 2ΣN_t;
  - and the summed identity.
- **Scope:** over a field, Q ≠ 0. The identification of (W5) with the partition count is Warnaar's Theorem 5, which is proved in the same development (`0b1eb89`: "(1.3) of Bringmann–Lovejoy–Rolen with Warnaar's Theorem 5 proved").
- **Verdict:** matches.

## v271 Lemma P367

- **Lean:** `MockTheta.N10.n10_lemmaP367`, `lean/MockTheta/N10P367.lean`; status proved.
- **Statement:** in any commutative ring, the terms of (W5) for G_{K,i,i′;M+1} with N₁ + ⋯ + N_K = P sum to the generating function of the partitions Σ_{j≤M} j·f_j with f₁ ≤ i − 1, f_M ≤ i′ − 1, f_j + f_{j+1} ≤ K and exactly P parts (`n10_gordon`). The hypothesis i + i′ ≥ K + 2 for M = 0 is the edge case of Warnaar's theorem (v271 Remark).
- **Scope:** proved without the "given the proof of Theorem 5 in §5 of Warnaar" of the label: the lattice-path bijection is formalised.
- **Verdict:** matches.

## v271 Lemma P368

- **Lean:** `MockTheta.N10.n10_lemmaP368`, `lean/MockTheta/N10P368.lean`; status proved.
- **Statement:** (−1)^s(Q)_s(Q)_κT_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}Σ′ with Σ′ the summands of Berkovich–Paule's F_{ν,k−ℓ}(c, κ; 1/Q) with n_ν ≥ 0 and m_ν = 0 (written in s = Q^{1/2}: s^{s(s+1)−(c−ℓ+1)}); and both sides vanish when c − ℓ + 1 is odd.
- **Scope:** in K⸨X⸩ with Q = X², over the box of indices below B > c (which contains all non-zero terms).
- **Verdict:** matches.

## v271 Corollary 138

- **Lean:** `MockTheta.N10.n10_corollary138`, `lean/MockTheta/N10Cor138.lean`; status proved.
- **Statement:** g_n(P) = 0 for c < 0; for c ≥ 0, (Q)_c g_n(P) = Q^{(k−1)n(n+1)}Σ_{s+κ=c}(−1)^s[c; s]Q^{−κn}Σ_{ρ≡κ+1}Q^{E₁}X_s(ℓ, ρ)X̃_κ(1, ρ) with E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4. The doc also gives the "equivalently" of item 3 (the next conjunct).
- **Scope:** in K⸨X⸩, Q = X². Proved, not given P367 and Theorem 143: both are formalised.
- **Verdict:** matches.

## v271 Observation M112

- **Lean:** `MockTheta.N10.n10_M112_zero` ("a, for s = ν and h = 0", `N10M113.lean`) and the whole `MockTheta.N13.n13_observationM112` (`N13M112.lean`); status proved.
- **Statement:** for all ν ≥ 1, 0 ≤ s, b ≤ ν, L, h:
  - (a) the summands of F̃_{s,b}(L) with m_ν = h (n_ν ≥ −1 allowed) sum to the generating function, by the sum of the x of the peaks, of the Bressoud paths of L steps from height ν − s to ν − b with exactly h horizontal steps;
  - (b) if s = ν or b = ν, the same by h and the number t of peaks (N₁ = t).
  - The paths are words in {NE, SE, H} with the conditions of the text (`n13_ok`).
- **Scope:** for all parameters; the text verified ν ≤ 3, L ≤ 7. The proof is a recursion in ν by contracting peaks, so it does not use Theorem 143 (a) of v146. The text's remark that (b) fails with both ends above the axis is not stated.
- **Verdict:** matches. *Consequence for v271 §3c:* with M112 at h = 0 proved independently, the route of §3c (Berkovich–Paule (3.19) with Lemma P368, M112 at h = 0, the cut, and the formula of Andrews, Baxter and Forrester) is a proof of M29 (a) that does not start from Theorem 143 (a), given the two cited results. My remark (i) in the check note of v271 is updated accordingly.

## v271 Observation M113

- **Lean:** `MockTheta.N10.n10_observationM113`, `lean/MockTheta/N10M113.lean`; status proved.
- **Statement:**
  - (a) For every k, L and 0 ≤ h, a < k, over any field: D_{0,L}(h + 1, a + 1; 1/Q) = Q^{−(L²−(a−h)²)/4}X_L(a + 1, h + 1), with heights shifted by one (strip [1, k]).
  - (b) (−1)^s(Q)_s(Q)_κT_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}Σ_h D_{0,κ}(h, 0; Q)D_{0,s}(h, ℓ − 1; 1/Q), in the shifted heights.
- **Scope:** for every k, where the text verified k ≤ 4.
- **Verdict:** matches.

## v30 Theorem 20

- **Lean:** `MockTheta.N27.n27_theorem20`, `lean/MockTheta/N27DThm20.lean`; status proved.
- **Definitions:** as in v30 §0, §2.1:
  - 𝐒 = [1, 𝒥(a), 𝒥(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)] with 𝒥 = iPe^{−πia}J(a/b), 𝒾₀ = iPe^{−πia}I(a/b), 𝒾₁ = iPe^{−πia}I((a−1)/b) (the integrals of v12 on L);
  - the q-frame 𝐉 (μ = q^{−3/4}ζ⁻¹), the dual frame 𝐉̃ (H̃ = H(·; p²), p^{−1/2} = e(1/(4x))), Δ = diag(1, δ, δ), δ = iPc·e^{−πia−πia²/(2x)}.
  I compared each entry with the displays of §2.1.
- **Statement:** 𝐉̃·𝐒 = Δ·𝐉, 𝐒 = 𝐉̃⁻¹·Δ·𝐉, the elementary form of δ, and both expressions of det 𝐒.
- **Scope:** Im x > 0, every a ∈ ℂ. The Corollary (the converse of Theorem Z) is not part of the labelled theorem and is not stated.
- **Verdict:** matches.

## v39 Proposition T

- **Lean:** `MockTheta.N27.n27_propT_i` (part (i)) and the whole `MockTheta.N27.n27_propositionT`, `lean/MockTheta/N27DPropT.lean`; status proved.
- **Definitions:** N(τ), M(τ) of v39 §1 for Im τ < 0 (`n27_N`, `n27_M`; ν = (i/b)q^{1/48}p^{−1/24}, and the factor p = e^{−πix} = e^{−πi/τ} = P⁻¹ of step 1 of the proof), P = e^{πi/τ} (the text's R̃), R = e^{−πiτ}, V = V₊ = (A₁, t·A₀).
- **Statement:**
  - (i) M·V(R̃) = ρ·V(R), ρ = i·e^{πi/4}τ^{−1/2}(R/R̃)^{1/6} = e^{3πi/4}τ^{−1/2}R^{1/6}R̃^{−1/6};
  - (ii) det M = −τ⁻¹e^{−4πiτ/3}e^{−4πi/(3τ)} = −x·R^{4/3}R̃^{−4/3};
  - (iii) E = M(τ)M(−1/τ) has trace 0, determinant −1, E·V(R) = V(R), and the (+1)-eigenspace is spanned by V(R). Lean also states E·V₋(R) = −V₋(R).
- **Scope:** the integrals below the axis are those along the lines b·(L* + iη) of v55 (the definition in `N27Defs.lean`; their identification with the continuations, Lemma P58 of v88, is not formalised), as in the text. "Given Theorem 20" is not needed: Theorem 20 is proved (`n27_theorem20`).
- **Verdict:** matches.

## v52 Lemma P4

- **Lean:** `MockTheta.N26.n26_lemmaP4`, `lean/MockTheta/N26P4.lean`; status proved.
- **Definitions:** χ_A, χ_B mod 60 as in v38 §2 (residues checked), χ^{AB} = (χ_A, −χ_B), g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)e^{πin²z/120}, 𝒮 = (2/√5)[s₂, s₁; s₁, −s₂], J₀ = [0, −1; 1, 0]: as in v52, notation.
- **Statement:** g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z) for Im z > 0; and for every sector δ ≤ arg z ≤ π − δ a bound ‖g^{AB}(z)ᵢ‖ ≤ C|z|^{−3/2}e^{−c/|z|}.
- **Scope:** the "in particular" (exponentially small at the cusp 0 in every sector) is stated as that explicit bound, uniform on the sector.
- **Verdict:** matches.

## v54 Lemma P8

- **Lean:** `MockTheta.N26.n26_lemmaP8`, `lean/MockTheta/N26P8.lean`; status proved.
- **Definitions:** g₀, g₁, g₂, h₃ = (g₁, g₀, −g₂)ᵀ and ρ₃ as in v54 §1 (each sum checked).
- **Statement:** h₃(−1/z) = −(−iz)^{3/2}·ρ₃·h₃(z) for Im z > 0.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v55 Lemma P9

- **Lean:** `MockTheta.N27.n27_lemmaP9`, `lean/MockTheta/N27AEuler.lean`; status proved.
- **Definitions:** as in v55 §1, §2 (`N27Defs.lean`): Im x < 0, Q = e^{−2πix}, P = e^{πi/x}, c_j = Q^{j²/2}/(Q; Q)_j; I, J along b·L* (L* = σℝ, σ = −i/(2x)); 𝒦(c), 𝒦″(c) the integrals of §2 along L*.
- **Statement:** J(a/b) = b·Σ_j c_j𝒦(a + jx) and I(a/b) = b·Σ_j c_j𝒦″(a + jx), both sums summable.
- **Scope:** for every a; the integrals along b·L*, as in the text (Lemma P58 of v88 not formalised).
- **Verdict:** matches.

## v55 Lemma P10

- **Lean:** `MockTheta.N27.n27_lemmaP10`, `lean/MockTheta/N27CP10.lean`; status proved.
- **Definitions:** r₀ = 1/(P; P²)∞, ρ_k = ρ_k(1), ρ″_k as in the text; μ(c) = ½·h(½ − c; −x) with Zwegers' h (`mordellH`), which is the text's μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds by e^{−πs}/(2cosh πs) = 1/(1 + e^{2πs}). (The text marks this equivalence "from memory"; it is this one-line identity, and I have noted it in v55.)
- **Statement:** (i) both partial fractions, as HasSum, for every w off the poles; (ii) 𝒦(c) = r₀μ(c) + Σ_k ρ_kP^{(k+½)²}e^{−2πic(k+½)/x}μ(c − k − ½) and the same for 𝒦″ without the first term, with summability.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v55 Theorem 37

- **Lean:** `MockTheta.N27.n27_theorem37`, `lean/MockTheta/N27T38.lean`; status proved.
- **Definitions:** N_Q, C[r], E[r], 𝒬₀, 𝒬₁ as in v55 §3 (each sum checked, including (−1)^{k−i} and the cone j > m ≥ 0).
- **Statement:** both formulas, for J(a/b) and for I(a/b), for Im x < 0 and every a.
- **Scope:** for the integrals along b·L*, which is how the theorem is labelled in the text; the extension to the continuations (Lemma P58 of v88, added to the text on 2 Dec) is not formalised.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `6b2e29a`):** with v88 Lemma P58 now proved (`n28_lemmaP58`), `n28_theorem37_cont` in `lean/MockTheta/N28Cor.lean` restates the theorem for the integrals below the axis as continuations (untagged helper). The scope remark above about P58 no longer applies.

## v56 Theorem 38

- **Lean:** `MockTheta.N27.n27_theorem38`, `lean/MockTheta/N27T38.lean`; status proved.
- **Definitions:** w̃ = e^{2πic₀/x}, a = a₁ + c₀, r̂₀, ρ_k(w̃), 𝒬₀^{c₀}, and the kernel 1/(1 + e^{2πy/b}/w̃) as in v56 §1.
- **Statement:** J(a₁/b; w̃) = b·{…} as displayed, under w̃P^{2k+1} ≠ 1 for all k, for every η with −½ < η < ½ and −½ < η − Im c₀/Im x < ½.
- **Scope:** with κ̂ = Im(c₀ + x/2)/Im x the two conditions on η are max(κ̂ − 1, −½) < η < min(κ̂, ½), which is non-empty exactly for −½ < κ̂ < 3⁄2, the hypothesis of the text; the text's integral is along b·(L* + iη) for such an η. The continuation statement (v88) is not formalised.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `6b2e29a`):** with v88 Lemma P58 now proved (`n28_lemmaP58`), `n28_theorem38_cont` in `lean/MockTheta/N28Cor.lean` restates the theorem for the integrals below the axis as continuations (untagged helper). The scope remark above about P58 no longer applies.

## v59 Lemma P12

- **Lean:** `MockTheta.N27.n27_lemmaP12`, `lean/MockTheta/N27FBase.lean`; status proved.
- **Statement:** μ((j + ½)τ) = ½R^{(j+½)²}[(iτ)^{−1/2} + i·θ_j(R)] for j ≥ 0, Im τ < 0, with μ at the modulus τ, R^{(j+½)²} = e^{−πiτ(j+½)²}, θ_j = Σ_{|n|≤j}R^{−n²}.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v59 Proposition T′

- **Lean:** `MockTheta.N27.n27_propositionT2`, `lean/MockTheta/N27DPropT.lean`; status proved.
- **Statement:** M(τ)·V₋(P) = ρ₋·V₋(R), V₋ = (B₁, −t·B₀), ρ₋ = e^{πi/4}τ^{−1/2}(R/P)^{1/6}.
- **Scope:** Im τ < 0; integrals as for Proposition T. Not given Theorem 20 (proved).
- **Verdict:** matches.

## v59 Theorem 40

- **Lean:** `MockTheta.N27.n27_theorem40`, `lean/MockTheta/N27T40.lean`; status proved.
- **Definitions:** 𝔑, θ_j, ψ_{j−1} (`n27_psi t j`, so ψ_j is `n27_psi t (j+1)`), S[g], 𝐧, 𝐪₀, 𝐪₁, C(P), Λ, c(τ) as in v59 (notation and Theorem 40; each checked). C(P) = −iP^{−1/4}S_P[1]/(P²; P²)∞ agrees with −iP^{−1/4}Σρ_kP^{k²}, ρ_k = ρ_k(−1).
- **Statement:** N = ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)∞ + i·R^{1/4}·C(P)·𝐪₁(R)}.
- **Scope:** Im τ < 0; not given Theorem 38 (proved).
- **Verdict:** matches.

## v59 Theorem 41

- **Lean:** `MockTheta.N27.n27_theorem41`, `lean/MockTheta/N27Pair.lean`; status proved.
- **Statement:** N = n₊V₊(R) + n₋V₋(R) with n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ = ½[W(R) − ρ₊W(P)]; also N = G(R) − M·G(P) and N + M·N′ = 𝔱(R)·V₋(R), the first two items of the Corollary.
- **Scope:** Im τ < 0. The givens of the text (Theorem 38, (P), (I1)–(I4), (L), (L1), (L3)) are all formalised; nothing is assumed.
- **Verdict:** matches.

## v61 Theorem 45

- **Lean:** `MockTheta.N27.n27_theorem45`, `lean/MockTheta/N27Pair.lean`; status proved.
- **Statement:** (i) and the first formula of (ii) as the decomposition of N in V₊(R), V₋(R), with R^{1/6}𝔣(u)^{−2} = e^{−πiτ/6}/𝔣(−τ)²; the second statement of (ii), n₊ + ρ₊n₊′ = 0, for any decompositions at τ and −1/τ; (iii) N + M·N′ = 𝔱(R)V₋(R) and (1 + E)(N + M·N′) = 0.
- **Scope:** Δ(R) of the text is `n18_Delta (−R)`, Δ in the base p = −t of v64, as in the earlier entries for v64. Not given Theorems 20, 37, 38 (proved).
- **Verdict:** matches.

## v61 Theorem 46

- **Lean:** `MockTheta.N27.n27_theorem46`, `lean/MockTheta/N27Pair.lean`; status proved.
- **Definitions:** Ω₀, W* = Ω₀ + Δ, G* = ½𝔱V₋ + ½W*V₊ in the variable r with t = r² (`n26_t48_Omega0`, `n26_t48_Wstar`, `n26_t48_Gstar`; B_o(t) needs the root), evaluated at r = R^{1/2} = e^{−πiτ/2} and P^{1/2}.
- **Statement:** n₊ = ½[W*(R) − ρ₊W*(P)] (as the decomposition of N), N = G*(R) − M·G*(P), and: a function 𝒢 on the lower half-plane satisfies 𝒢 = N + M·𝒢(−1/τ) if and only if 𝒢 = G*(R) + s·V₊(R) with s(τ) = ρ₊(τ)s(−1/τ).
- **Scope:** not given Theorems 20, 37, 38, (L1), (L3).
- **Verdict:** matches.

## v64 Theorem 48

- **Lean:** parts `n26_theorem48_1`, `_2`, `_3`, `_4` ("G = G* only") and `n26_theorem48` (1 to 3 and G = G* of 4), `lean/MockTheta/N26T48c.lean`; the whole `MockTheta.N27.n27_theorem48`, `lean/MockTheta/N27T84.lean`; status proved.
- **Statement:**
  - 1. 𝔪(q) = ½μ(q) − (q; q)⁵∞/(4(q²; q²)⁴∞) = ¼μ(q) − A(−q);
  - 2. (I4′): s₀ − Δ = μ(t²)/Π² − ½Πμ(−t) − ½(t²; t⁴)⁵∞(t⁴; t⁴)∞/Π²;
  - 3. W − Δ = Ω₀, W = W*;
  - 4. G = G* and N(τ) = G(R) − M(τ)G(R̃).
- **Scope:** 0 < |q| < 1 (resp. |t|, |r|); in 4 Im τ < 0. The text's givens ((AL), Andrews' relation, (K5), Theorems 20, 37, 38, (L1), (L3)) are not assumed.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `6b2e29a`):** with v88 Lemma P58 now proved (`n28_lemmaP58`), `n28_theorem48_cont` in `lean/MockTheta/N28Cor.lean` restates the theorem for the integrals below the axis as continuations (untagged helper). The scope remark above about P58 no longer applies.

## v65 Lemma P20

- **Lean:** `MockTheta.N27.n27_lemmaP20`, `lean/MockTheta/N27EBasic.lean`; status proved.
- **Statement:** (a), (b) for all w; (c) a differentiable d with the two quasi-periodicities vanishes identically. h(w; σ) = ∫e^{πiσs²−2πws}/cosh(πs) ds (`mordellH`).
- **Scope:** Im σ > 0.
- **Verdict:** matches.

## v65 Lemma P21

- **Lean:** `MockTheta.N27.n27_lemmaP21`, `lean/MockTheta/N27EBasic.lean`; status proved.
- **Definitions:** A, B, Θ₀, Θ₁ as in v65 §2 (checked).
- **Statement:** (i), (ii) off the lattice ℤ + ℤσ (where the series are defined); (iii) the residues as limits of w·A(w), w·B(w) at 0.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v65 Proposition M

- **Lean:** `MockTheta.N27.n27_propositionM`, `lean/MockTheta/N27EPropM.lean`; status proved.
- **Statement:** h(w − ½) = −2iq^{−1/8}A(w)/Θ₀ + 2q̃^{1/8}(−iσ)^{−1/2}e^{πi(w−½)²/σ}B(w)/Θ₁ off the lattice, and the right side tends to h(w₀ − ½) at every lattice point (removable singularities), which is "for all w".
- **Verdict:** matches.

## v65 Theorem 49

- **Lean:** `MockTheta.N27.n27_theorem49`, `lean/MockTheta/N27ETheorem49.lean`; status proved.
- **Statement:** the three expressions of μ(½; τ), with μ(½; τ) = μ(c = ½) at the modulus τ (= ∫₀^∞e^{−πiτs²}/cosh πs ds), R^{−1/4} = e^{πiτ/4}, 𝔪, m(1, P², P), φ as in v64.
- **Scope:** Im τ < 0; the "classical" transformations used in the proof are proved.
- **Verdict:** matches.

## v65 Theorem 50

- **Lean:** `MockTheta.N27.n27_theorem50`, `lean/MockTheta/N27Pair.lean`; status proved.
- **Statement:** with W = s₀ + (−t; t²)∞𝔪(−t) (`n18_W`): n₊ = ½[W(R) − ρ₊W(P)] (as the decomposition of N), N = G(R) − M·G(P), and the description of all solutions of the continued law, as for Theorem 46.
- **Scope:** not given Theorems 20, 37, 38. The second proof of the remark (v88) is not formalised.
- **Verdict:** matches.

## v73 Lemma P41

- **Lean:** `MockTheta.N27.n27_lemmaP41`, `lean/MockTheta/N27T67.lean`; status proved.
- **Definitions:** 𝒩, ℳ, c_a = iP₀e^{−πia}, P₀ = 2^{−1/2}b⁻¹Q^{1/6}P^{1/24} as in v72 §1 (`n27_calN`, `n27_calM`, the type y = −q, w̃ = 1, η = 0).
- **Statement:** (i), (ii) (including "P times the second column of ℳ") and the five identities of (iii). Π·Δ(−P) of the text is (P; P²)∞·`n18_Delta P` (Π = (−t; t²)∞ at t = −P, Δ in the base p = −t).
- **Scope:** Im x < 0; not given Theorems 37, 42, 43 and (P) (proved).
- **Verdict:** matches.

## v73 Theorem 64

- **Lean:** `MockTheta.N27.n27_theorem64`, `lean/MockTheta/N27KThm64.lean`; status proved.
- **Statement:** ℳ(x)V₊(−P) = κ₊U₊(Q), ℳ(x)V₋(−P) = κ₋U₋(Q), κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, κ₋ = iQ^{−1/4}κ₊; U± are `T5.cUp`, `T5.cUm` (reviewed with Theorem 66).
- **Scope:** Im x < 0; Theorem 20 and Proposition Q (ii) are not assumed (Proposition Q enters through the definition of the integrals below the axis at the modulus 1/x).
- **Verdict:** matches.

## v73 Theorem 65

- **Lean:** `MockTheta.N27.n27_theorem65`, `lean/MockTheta/N27T67.lean`; status proved.
- **Statement:** 𝒩 = n₊U₊ + n₋U₋ with n₋ = Y − ½κ₋𝔱(−P), n₊ = ½Q^{1/8}(Q; Q²)²∞μ(½) − ½κ₊Δ(−P) + 𝒮/(Q²; Q²)∞, and these are the coefficients of any such decomposition.
- **Verdict:** matches.

## v73 Theorem 67

- **Lean:** `MockTheta.N27.n27_theorem67`, `lean/MockTheta/N27T67.lean`; status proved.
- **Statement:** n₊ = X − ½κ₊W(−P) (and n₋ as in Theorem 65, uniquely), and Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋.
- **Verdict:** matches.

## v77 Theorem 75

- **Lean:** parts `n26_theorem75_a` ((a), second equality), `_b`, `_c`, `n26_theorem75` (`N26T75.lean`, `N26T75a.lean`), and the whole `MockTheta.N27.n27_theorem75` (`N27T67.lean`, which adds the first equality of (a), Ψ = X·U₊ + Y·U₋, from Theorem 67); status proved.
- **Statement:** (a) both equalities; (b) the generating function in both forms for |q| < |z| < 1 and 𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})] (with q^{1/2} = r, r² = q); (c) for all i ∈ ℤ.
- **Scope:** not given Theorems 66, 67 (proved).
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `6b2e29a`):** with v88 Lemma P58 now proved (`n28_lemmaP58`), `n28_theorem75_cont` in `lean/MockTheta/N28Cor.lean` restates the theorem for the integrals below the axis as continuations (untagged helper). The scope remark above about P58 no longer applies.

## v79 Lemma P48

- **Lean:** `n26_t77_P48_i`, `n26_t77_P48_ii` and the whole `MockTheta.N26.n26_t77_lemmaP48`, `lean/MockTheta/N26T77P48.lean`; status proved.
- **Statement:** (i) Kronecker's formula for |Q| < |x| < 1, y ∉ Q^ℤ; (ii) both equalities for z ∉ −Q^ℤ, μ ∉ Q^ℤ, with c = J₁³/(4ψ²), T(z) = j(z)/j(−z).
- **Scope:** the text labels it "classical"; Lean proves it.
- **Verdict:** matches.

## v79 Theorem 77

- **Lean:** parts `n26_theorem77_a`, `_b`, `_c` and the whole `MockTheta.N26.n26_theorem77`, `lean/MockTheta/N26T77.lean`; status proved.
- **Definitions:** φ_∞ (the q-Borel transform, in the closed form of §0 item 1, together with its power series for |ξ| < |Q|), θ₁(x) = j(−x), H_μ, f_μ(z) = z⁻¹H_μ(1/z) as in v79.
- **Statement:** (a) f_μ meromorphic on ℂ∖{0}, analytic off −μ⁻¹Q^ℤ, order ≥ −1 at every point, and the functional equation off the poles; (b) the lattice values, Ψ*, and the generating function in all three forms; (c) both expansions of Theorem 76 with b = 0, the constant c·T(−μ)², and the zeros at −μ, −1/μ.
- **Scope:** μ ∉ Q^ℤ, 0 < |Q| < 1.
- **Verdict:** matches.

## v84 Lemma P53

- **Lean:** `MockTheta.N26.n26_lemmaP53`, `lean/MockTheta/N26P53.lean`; status proved.
- **Definitions:** s^h (`n18_sh`), Weber's 𝔣, 𝔣₁, 𝔣₂, and the O-terms as explicit functions: A(p) = N(p)/D(p) with N = (−p²; p²)⁸∞, D = ½[(−p; p²)⁸∞ + (p; p²)⁸∞], and C(p) = (p²; p²)∞D(p)/(−p²; p²)²∞.
- **Statement:** the three equalities Π⁶J_B/s^h = 𝔣(u)⁸/(𝔣₁(u)⁸ − 𝔣₂(u)⁸) = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8p·A(p), and s^h = R^{1/6}e^{−πi/6}(−iw)^{1/2}p^{−5/12}C(p); N, D, C holomorphic on the unit disc and even, A holomorphic where D ≠ 0, A(p) = 1 − 20p² + O(p⁴), C(0) = 1.
- **Scope:** **a correction to the text.** The text said that both O-terms are power series in p² "convergent for |p| < 1". That is true of C but not of A: D(i·e^{−π/2}) = 0 (`n26_p53_D_zero`) and N has no zero in the disc, so A has a pole at p = i·e^{−π/2} (w = (1 + i)/2, u = i, a zero of s^h). Its series therefore has radius at most e^{−π/2}. I checked D(±ie^{−π/2}) = 0 numerically and found no zero of D of smaller modulus. The proof of Theorem 85 (c) uses only the second formula near p = 0, so nothing else changes. The text of v84 is corrected.
- **Verdict:** matches the corrected statement.

## v84 Theorem 84

- **Lean:** `MockTheta.N26.n26_theorem84_eps` (the law of ε), `MockTheta.N26.n26_theorem84` (with Theorem 50 and the law of V₊ as hypotheses on abstract N, M), and the whole `MockTheta.N27.n27_theorem84` (`N27T84.lean`, for the N, M of v39 at τ = −u); status proved.
- **Definitions:** g_ν, 𝐠_ν(R) = (g_ν(−1), g_ν(−1/R²)), W_{[β]}, ε as in v82, v84; ρ₊ = −(−iu)^{−1/2}(R/R̃)^{1/6}, which equals the ρ₊ of v57 at τ = −u.
- **Statement:** N = 𝐠_ν(R) − M·𝐠_ν̃(R̃), the decomposition with n₊ = ½[W_{[β]}(u) − ρ₊W_{[−β/u]}(−1/u)], and ε[β](u) = ρ₊ε[−β/u](−1/u).
- **Scope:** Im u > 0, β ∉ ℤ + uℤ; not given Theorems 50 and 80 (proved).
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `6b2e29a`):** with v88 Lemma P58 now proved (`n28_lemmaP58`), `n28_theorem84_cont` in `lean/MockTheta/N28Cor.lean` restates the theorem for the integrals below the axis as continuations (untagged helper). The scope remark above about P58 no longer applies.

## v103 Observation M14

- **Lean:** `MockTheta.N26.n26_observationM14`, `lean/MockTheta/N26M14.lean`; status proved.
- **Statement:** the eight entries of the table of §0 item 2, with f(a) = Σ(−1)ˢQ^{(35s²+as)/2}, its product form for odd a, and the eight pairs (7r ∓ 5s).
- **Scope:** in K⸨X⸩ (Q = X), any field. The table is that of Theorem 116 of v106 (`M4.theorem116`, reviewed), as the text says.
- **Verdict:** matches.

## v108 Observation M16

- **Lean:** `MockTheta.N26.n26_observationM16`, `lean/MockTheta/N26M16.lean`; status proved.
- **Statement:** m(z)W₁ = W₂m(−1/z) (Theorem 119, `M5.theorem119`, reviewed) and m(z + 1) = D₂m(z)D₁⁻¹ for Im z > 0.
- **Scope:** v108 does not write D_k out ("clear from the exponents"). Lean takes D_k = diag(e(−Q_k(a))) with Q₁(α, 1) = α²/40 − 1/24 and Q₂ = α²/56 − β²/40. That is the matrix forced by the normalisation N_a⁻ = Q^{−Q_k(a)}𝒩_a⁻ of the notation, and Lean checks the eighteen congruences behind it.
- **Verdict:** matches.

## v192 Lemma P198

- **Lean:** `MockTheta.N26.n26_lemmaP198`, `lean/MockTheta/N26P198.lean`; status proved.
- **Statement:** for Re τ > 0, the two Jacobi transformations, with θ₃ = φ and θ₄(q) = φ(−q); for y = Re(1/τ) ≥ 1 the bounds |ϑ| ≤ 3e^{−π²y} and |θ₄| ≤ 3|π/τ|^{1/2}e^{−π²y/4}; and y = 1/(t(1 + σ²)) for τ = t(1 + iσ).
- **Scope:** labelled "classical" in the text; proved.
- **Verdict:** matches.

## v15 Proposition 1

- **Lean:** `MockTheta.N49.n49_prop1`; `lean/MockTheta/N49Prop1.lean`; status proved.
- **Statement:** the leading exponent along admissible contours: (i) the exact formulas on both halves with ℓ = ∫₀¹log(1 + e^{∓λw})dλ, (ii) |Y| ≤ π/2, λ_α ≤ X ≤ log 2, (iii) the descent with κ and c = 1, ½, (iv) κ ≥ 0.185 for δ = 10°, −60° ≤ β ≤ 50°.
- **Scope:** as in v15 §1.2 (γ = β + δ, α = β − δ, the explicit κ).
- **Verdict:** matches.

## v16 Lemma D

- **Lean:** `MockTheta.N49.n49_D_lemmaD`; `lean/MockTheta/N49D.lean`; status proved.
- **Statement:** on the left half w = −ρe^{iα}, α = arg x/2 − 10°: 1/Φ_b(w/(2πb)) = e^{−Λ(w−2πiN)}·P_N(w), |P_N − 1| ≤ Ce^{−c/|x|}, N = 0 when ρ|sin α| < π, P_N = 1 when N = 0.
- **Scope:** 0 < |x| ≤ ¼, |arg x| ≤ 60°. The error E of the text is written multiplicatively (P_N = e^{−E}, no branch of log chosen); c = π/40 explicit (the text has about 11/|t|). The right half is the same statement for −w and is not stated separately.
- **Verdict:** matches.

## v16 Lemma F

- **Lean:** `MockTheta.N47.n47_lemmaF` (at real x); `MockTheta.N49.n49_lemmaF`; `lean/MockTheta/N47F.lean`, `lean/MockTheta/N49F.lean`; status proved.
- **Statement:** |Λ(w) + Li₂(−e^w)/t| ≤ C₁e^{Re w/2} for Re w ≤ 0, |Im w| ≤ π: first at real 0 < x ≤ ¼ with C₁ = 5π (`n47_lemmaF`), then for 0 < |x| ≤ ¼, |arg x| ≤ 60° with C₁ = 21π (`n49_lemmaF`).
- **Scope:** the range of x is the sector |x| ≤ ¼, |arg x| ≤ 60°, which contains the range used in v16, v19.
- **Verdict:** matches.

## v16 Lemma Φ

- **Lean:** `MockTheta.N33.n33_lemmaPhi_i` (i, Re b² > 0); `MockTheta.N33.n33_lemmaPhi_ii` (ii, Re b² > 0, analyticity and the functional equations); `MockTheta.N34.n34_lemmaPhi_i` (i); `MockTheta.N34.n34_lemmaPhi_ii` (ii); `MockTheta.N34.n34_lemmaPhi`; `lean/MockTheta/N33Phi.lean`, `lean/MockTheta/N34PhiA.lean`, `lean/MockTheta/N34PhiLemma.lean`; status proved.
- **Statement:** (i) Faddeev's integral is the product formula of v12 for Im b² > 0 and Φ_{1/b} for Im b² < 0; (ii) analytic in (b, z), both functional equations, the inversion relation with Φ_b(0)² = e^{−t/24+π²/(6t)}, meromorphic continuation in z; for all Re b > 0 (`n34_lemmaPhi`); the earlier `n33_*` parts are the w-form for Re b² > 0.
- **Scope:** the contour ℝ + i0 is any line Im ξ = ε below the first zeros; the products are stated as e^{Φ}·D = N (and N/D where D ≠ 0); the functional equations where both sides are integrals; the continuation is an explicit MeromorphicOn function equal to e^{Φ} on the strip.
- **Verdict:** matches.

## v17 Corollary G

- **Lean:** `MockTheta.N43.n43_corG`; `lean/MockTheta/N43G.lean`; status proved.
- **Statement:** |D_N(w)| ≤ e^{−νN + Lc₁|s|} for N|t| ≤ c₁ = 0.04, w on a line e^{iα}ℝ with |α| ≤ 70°.
- **Scope:** t ≠ 0 arbitrary with N|t| ≤ c₁ (the text: t ∈ 𝕊, used only through the angle); both halves of Γ.
- **Verdict:** matches.

## v17 Lemma G

- **Lean:** `MockTheta.N43.n43_lemmaG`; `lean/MockTheta/N43G.lean`; status proved.
- **Statement:** |g(e^{−ω})| ≤ ½e^{L|ω|} if [0, ω] stays at distance ≥ 1 from iπ(2m + 1), L = 2 + 1/c₃.
- **Scope:** as stated; the proof is by Grönwall's inequality instead of the logarithm.
- **Verdict:** matches.

## v17 Lemma T

- **Lean:** `MockTheta.N43.n43_lemmaT`; `lean/MockTheta/N43T.lean`; status proved.
- **Statement:** τₙ holomorphic for |t| < π/n, |τₙ| ≤ (e^c/2)λⁿ for |t| ≤ c/n, the Taylor bound, and the same for τ⁰ₙ.
- **Scope:** n ≥ 1 (n = 0 is constant).
- **Verdict:** matches.

## v19 Lemma B

- **Lean:** `MockTheta.N47.n47_lemmaB_i` (i for Re w ≤ 0 at real x); `MockTheta.N49.n49_lemmaB`; `lean/MockTheta/N47F.lean`, `lean/MockTheta/N49B.lean`; status proved.
- **Statement:** (i) 1/|Φ_b| ≤ C|exp(Li₂(−e^w)/t)| on |Im w| ≤ π, every Re w, C = e^{63π}; (ii) 1/Φ_b = exp(Li₂/t)(1 + O(|t|)) for |Im w| ≤ π − ε₁; (iii) the bound with 2^N on the ray iπ − ρe^{−iδ₁}; for 0 < |x| ≤ ¼, |arg x| ≤ 60° (`n49_lemmaB`); (i) at real x and Re w ≤ 0 also as `n47_lemmaB_i`.
- **Scope:** |arg x| ≤ 60° (the text: 0 ≤ arg x ≤ 60°). At Re w > 0, Im w = −π the principal Li₂ takes the value from below, so the bound there carries an extra factor |e^{2πi·Re w/t}|; the text leaves this boundary convention open (with the continuous value from inside the strip the text's bound is the one at Im w = π). (ii) is proved directly from the integral, not via Lemma S.
- **Verdict:** matches.

## v20 Lemma R1

- **Lean:** `MockTheta.N47.n47_lemmaR1`; `lean/MockTheta/N47R.lean`; status proved.
- **Statement:** the radial limits of ψ₁*, ψ₀* at q₀ = e^{2πi/X} are the finite sums, every even X ≥ 2.
- **Scope:** as stated (the text has X ≥ 4 in Theorem 9).
- **Verdict:** matches.

## v20 Lemma R2

- **Lean:** `MockTheta.N47.n47_lemmaR2`; `lean/MockTheta/N47R.lean`; status proved.
- **Statement:** W(p) → 1, W₃(p) → 1, p·W₃(p) → 1 as p → 1 in the Stolz region |1 − p| ≤ (3/2)(1 − |p|).
- **Scope:** as stated.
- **Verdict:** matches.

## v20 Lemma R3

- **Lean:** `MockTheta.N47.n47_lemmaR3`; `lean/MockTheta/N47T9.lean`; status proved.
- **Statement:** I(u), J(u) over e^{−10°i}ℝ with Faddeev's Φ_b are continuous in x at every real x₀ > 0, for u continuous at x₀.
- **Scope:** every x₀ > 0 and a full neighbourhood (the text: 0 < x₀ ≤ ¼ and Im x ≥ 0). Proved through Proposition E of v30.
- **Verdict:** matches.

## v20 Theorem 9

- **Lean:** `MockTheta.N47.n47_thm9`; `lean/MockTheta/N47T9.lean`; status proved.
- **Statement:** the two identities for ψ₁*, ψ₀* at even roots of unity, P·[J + I − I] with the arguments of the text.
- **Scope:** every even X ≥ 2.
- **Verdict:** matches.

## v23 Lemma J

- **Lean:** `MockTheta.N43.n43_lemmaJ`; `lean/MockTheta/N43J.lean`; status proved.
- **Statement:** J(a/b) is the integral over ℝ, |J(a/b)| ≤ b/(2 sin πa), |PJ(a/b)| ≤ 1/(2√2 sin πa).
- **Scope:** every real x > 0, 0 < a < 1.
- **Verdict:** matches.

## v23 Lemma U

- **Lean:** `MockTheta.N43.n43_lemmaU`; `lean/MockTheta/N43U.lean`; status proved.
- **Statement:** |Φ_b(y)| = 1 for real b > 0 and real y (log Φ_b purely imaginary).
- **Scope:** as stated.
- **Verdict:** matches.

## v30 Proposition E

- **Lean:** `MockTheta.N29.n29_propE` (across the positive real axis); `MockTheta.N33.n33_propE`; `lean/MockTheta/N29PropE.lean`, `lean/MockTheta/N33PropE.lean`; status proved.
- **Statement:** I(u), J(u) along e^{−iδ₀}ℝ converge absolutely, do not depend on the admissible δ₀, are holomorphic in (u, x) on ℂ × (ℂ ∖ (−∞, 0]); 𝐒 holomorphic, det 𝐒 as in Theorem 20, 𝐒 invertible (`n33_propE`); the earlier `n29_propE` is the neighbourhood of the positive axis.
- **Scope:** below the axis 1/Φ_b is the product at the modulus 1/x, on the axis the continuation from Faddeev's integral; this is the continuation the text means.
- **Verdict:** matches.

## v34 Theorem 26

- **Lean:** `MockTheta.N37.n37_thm26`; `lean/MockTheta/N37T26.lean`; status proved.
- **Statement:** (S) K·𝐉(S·P)·R·𝐒_y = Δ_y·𝐉(P), (T) 𝐉(T·P) = C_T·𝐉(P), det 𝐒_y ≠ 0.
- **Scope:** Im x > 0, c₀ admissible, κ off the poles of ν.
- **Verdict:** matches.

## v34 Theorem Y

- **Lean:** `MockTheta.N37.n37_thmY`; `lean/MockTheta/N37Y.lean`; status proved.
- **Statement:** the formula for 𝔉(z, y; q) by J(·; w̃) and two I's, with ν(a), and at the poles of ν as a limit.
- **Scope:** Im x > 0, admissible c₀. The proof differs from the text's (upper route for c₀ = θx, then the identity theorem with 𝒥 of v35).
- **Verdict:** matches.

## v35 Lemma E′

- **Lean:** `MockTheta.N33.n33_m_lemmaE` (near the positive real axis); `MockTheta.N34.n34_lemmaE`; `lean/MockTheta/N33MLine.lean`, `lean/MockTheta/N34ELemma.lean`; status proved.
- **Statement:** on compact families of lines y₀ + e^{−iδ}ℝ in the cut plane with no zero of Φ_b: |1/Φ_b| ≤ C (s ≤ 0), |e^{πiy²}/Φ_b| ≤ C (s ≥ 0), and the kernel bound for compact families of w̃ (`n34_lemmaE`); the earlier `n33_m_lemmaE` is the neighbourhood of a point of the positive axis.
- **Scope:** as in the text; one C for all three bounds.
- **Verdict:** matches.

## v35 Lemma L

- **Lean:** `MockTheta.N34.n34_l_lemmaL_i` (i); `MockTheta.N34.n34_l_lemmaL_ii` (ii); `MockTheta.N34.n34_l_lemmaL_iii` (iii); `MockTheta.N34.n34_l_lemmaL_iv` (iv); `MockTheta.N34.n34_l_lemmaL`; `lean/MockTheta/N34LGeom.lean`, `lean/MockTheta/N34LIndep.lean`, `lean/MockTheta/N34LRes.lean`; status proved.
- **Statement:** (i) the criterion κ + kx ∉ Σ(x) for admissible lines, (ii) monotonicity in k and exhaustion, (iii) independence of the line, (iv) residues between lines and ν·(J_k − J_{k′}) = Σt_n.
- **Scope:** Im x > 0, as in the text; (iv) stated where (pw̃; p²)∞ ≠ 0, the remaining points as limits in Proposition M (i).
- **Verdict:** matches.

## v35 Proposition M

- **Lean:** `MockTheta.N33.n33_m_propM` (iii, J₀ across the positive real axis); `MockTheta.N34.n34_mc_propM_i` (i, 𝒥 without W); `MockTheta.N37.n37_propM_i_ii` (i and ii); `MockTheta.N39.n39_propM_iii` (iii); `MockTheta.N39.n39_propM`; `lean/MockTheta/N33PropM.lean`, `lean/MockTheta/N34LMCont.lean`, `lean/MockTheta/N37PropM.lean`, `lean/MockTheta/N39Glue.lean`; status proved.
- **Statement:** (i) the first row continues meromorphically in (a, κ) with poles at most on P, also W = R𝐒_y; (ii) the S-law for all (a, κ) off P; (iii) the continuation to x in the cut plane, meromorphic in (a, κ, x) with poles at most on P.
- **Scope:** that the points of P are actual poles is not claimed (the text does not claim it either); κ enters as c₀ = κ − x/2.
- **Verdict:** matches.

## v88 Lemma P58

- **Lean:** `MockTheta.N28.n28_lemmaP58_i` (i); `MockTheta.N28.n28_lemmaP58_ii` (ii); `MockTheta.N28.n28_lemmaP58`; `lean/MockTheta/N28P58.lean`; status proved.
- **Statement:** for Im x < 0 the integrals along b·(L* + iη) of v55, v56 equal I (along e^{−iδ}ℝ, every admissible δ) and J₀ (along every line admissible for the strip 0).
- **Scope:** with Proposition E of v30 and Proposition M of v35 (now both whole) these are the continuations from Im x > 0, which is the use in v88. The existence of admissible lines in (ii) is implicit in the text.
- **Verdict:** matches.

## v211 Lemma P245

- **Lean:** `MockTheta.N48.n48_fP245_a` (a); `MockTheta.N48.n48_fP245_b` (b); `MockTheta.N48.n48_fP245_c` (c); `MockTheta.N48.n48_fP245_d` (d); `MockTheta.N48.n48_fP245_e` (e); `MockTheta.N48.n48_fP245`; `lean/MockTheta/N48FP245.lean`; status proved.
- **Statement:** (a)–(e): the local inverse 𝗌(u), the real behaviour on (−π/2, 7π/6), the two points x^±, the bounds (d), (e).
- **Scope:** as in the text (σ₀ in (c) not explicit; (d), (e) for all σ ≥ 0).
- **Verdict:** matches.

## v215 Lemma P258

- **Lean:** `MockTheta.N48.n48_P258a` (a); `MockTheta.N48.n48_P258b` (b); `MockTheta.N48.n48_P258`; `lean/MockTheta/N48Expo.lean`; status proved.
- **Statement:** (a) Re Φ⁽⁴⁾ ≤ −(3/8)(u + π/12)², Im Φ⁽⁴⁾ = Cl₂(2u + π/2)/8, the values at −π/12; (b) Re Φ⁽⁴⁾ − s·Im Φ⁽⁴⁾ ≤ (1 + s²)V/32 for 0 ≤ s ≤ √15.
- **Scope:** as in the text.
- **Verdict:** matches.

## v215 Lemma P259

- **Lean:** `MockTheta.N48.n48_P259b` (b); `MockTheta.N48.n48_P259a` (a); `MockTheta.N48.n48_P259`; `lean/MockTheta/N48Star.lean`, `lean/MockTheta/N48T227.lean`; status proved.
- **Statement:** (a) the expansion of G_c for 0 ≤ σ ≤ λ, (b) the bound for −λ ≤ σ ≤ 0, c = ±z, one t₀, C.
- **Scope:** the coefficients b^±_j are the Laplace coefficients of the amplitude; that they are the ones of the recipe (R) is not formalised (coefficients of an asymptotic expansion are unique, so this concerns only the recipe).
- **Verdict:** matches.

## v215 Theorem 227

- **Lean:** `MockTheta.N44.n44_T227` (given Lemma P259); `MockTheta.N48.n48_T227`; `lean/MockTheta/N44T227.lean`, `lean/MockTheta/N48T227.lean`; status proved.
- **Statement:** (a)–(c) for 𝒪 near q = ±i, with d^±_j from the b^±_j of Lemma P259.
- **Scope:** d^±_j through the Laplace coefficients, not the recipe (R).
- **Verdict:** matches.

## v215 Corollary 77

- **Lean:** `MockTheta.N44.n44_C77` (given Lemma P259 (a)); `MockTheta.N48.n48_C77`; `lean/MockTheta/N44C77.lean`, `lean/MockTheta/N48T227.lean`; status proved.
- **Statement:** the radial expansion at q = i with d^±₀ in closed form.
- **Scope:** as Theorem 227.
- **Verdict:** matches.

## v216 Corollary 79

- **Lean:** `MockTheta.N44.n44_C79` (the cancellation Σ a′_k T_k = 0 of the proof); `lean/MockTheta/N44C79.lean`; status partial.
- **Statement:** only the cancellation Σa′_kT_k = 0 of the proof.
- **Scope:** that the three constants differ by the factors T_k (the recipe R₃) is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n69_d_C79` adds the consequence: 𝒪(ζe^{−τ}) = τe^{iV/(18τ)}(d⁺₁ + O(|τ|)) + O(t^{−C}e^{V/(72t)}) for 0 ≤ σ ≤ √15. Status proved; matches.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** a new declaration for the cancellation Σa′_kT_k = 0 of the proof; the statement is unchanged. Matches.

## v216 Corollary 80

- **Lean:** `MockTheta.N44.n44_C80` (given Theorems 228 and 229); `MockTheta.N48.n48_C80`; `lean/MockTheta/N44C80.lean`, `lean/MockTheta/N48T229.lean`; status proved.
- **Statement:** the two bounds at ζ = ω, ω² and ζ = e^{±iπ/3}.
- **Scope:** as stated.
- **Verdict:** matches.

## v216 Lemma P262

- **Lean:** `MockTheta.N48.n48_P262a` (a); `MockTheta.N48.n48_P262b` (b); `MockTheta.N48.n48_P262c` (c); `MockTheta.N48.n48_P262`; `lean/MockTheta/N48Expo.lean`; status proved.
- **Statement:** (a)–(c).
- **Scope:** as in the text.
- **Verdict:** matches.

## v216 Lemma P263

- **Lean:** `MockTheta.N48.n48_P263b` (b); `MockTheta.N48.n48_P263a` (a); `MockTheta.N48.n48_P263`; `lean/MockTheta/N48Star.lean`, `lean/MockTheta/N48T229.lean`; status proved.
- **Statement:** (a), (b) for the six functions of Theorem 229, c⁽³⁾₀ = 1.
- **Scope:** only the six functions G^ω_{−iω^k}, G^{ω²}_{−i(ω²)^k} that Theorem 229 uses (the text: all c³ = i, ξ ∈ {ω, ω²}); Laplace coefficients, not the recipe (R₃). Status proved for what is used.
- **Verdict:** matches for the cases used.

## v216 Lemma P264

- **Lean:** `MockTheta.N48.n48_P264b` (b); `MockTheta.N48.n48_P264a` (a); `MockTheta.N48.n48_P264`; `lean/MockTheta/N48Star.lean`, `lean/MockTheta/N48T228.lean`; status proved.
- **Statement:** (a), (b) for ξ = ω², c = ω^k.
- **Scope:** only ξ = ω² (the case of Theorem 228; ξ = ω is the same proof and is not stated); Laplace coefficients.
- **Verdict:** matches for the case used.

## v216 Theorem 228

- **Lean:** `MockTheta.N44.n44_T228` (given Lemma P264); `MockTheta.N48.n48_T228`; `lean/MockTheta/N44T228.lean`, `lean/MockTheta/N48T228.lean`; status proved.
- **Statement:** (a)–(c) at q = ω.
- **Scope:** d_j through the Laplace coefficients of Lemma P264.
- **Verdict:** matches.

## v216 Theorem 229

- **Lean:** `MockTheta.N44.n44_T229` (given Lemma P263); `MockTheta.N48.n48_T229`; `lean/MockTheta/N44T229.lean`, `lean/MockTheta/N48T229.lean`; status proved.
- **Statement:** (a)–(d) at q = e^{iπ/3}.
- **Scope:** d^±_j through the Laplace coefficients of Lemma P263.
- **Verdict:** matches.

## v217 Lemma P265

- **Lean:** `MockTheta.N44.n44_P265`; `lean/MockTheta/N44P265.lean`; status proved.
- **Statement:** S(t, β) ≤ π²/(6k²|y|) + C·t^{−1/2}log(1/t) on the major arcs.
- **Scope:** C = 20 explicit.
- **Verdict:** matches.

## v217 Lemma P266

- **Lean:** `MockTheta.N48.n48_eP266`; `lean/MockTheta/N48EP266.lean`; status proved.
- **Statement:** Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.035(1 + s²) for real u, s ≥ 0.
- **Scope:** the constant of the text; three numerical steps done differently.
- **Verdict:** matches.

## v218 Lemma P268

- **Lean:** `MockTheta.N48.n48_fP268_c` (c); `lean/MockTheta/N48FP268.lean`; status partial.
- **Statement:** only (c): the bounds for ρ̂, E and 𝔅_φ on a line at distance ℓ from 2πℤ.
- **Scope:** **a correction to the proof.** The text's last step, 2(c_ℓr)^{1/2} ≤ r + c_ℓ, gives |𝔅_φ| ≤ 1 + c_ℓe^{c_ℓ}/(1/|τ| − 1), which is not bounded as |τ| → 1, while (c) claims |𝔅_φ| ≤ C_ℓ for all |τ| ≤ 1. Lean uses 2(c_ℓr)^{1/2} ≤ r/2 + 2c_ℓ and gets C_ℓ = 1 + 2c_ℓe^{2c_ℓ}. I checked this and corrected the proof in v218. (a), (b) are not formalised.
- **Verdict:** matches the stated part (with the corrected proof).
- **Re-review (24 Dec 2026, `076532e`):** `n52_rot_P268_whole` with (a) (the rotation of the Laplace integral across the poles, a convergent sum over K) and (b) (the dual factor on D_φ, in product form, the quotient form where (z; Q)∞ ≠ 0). Status proved; matches. The proof of (c) is the corrected one (24 Dec).

## v219 Corollary 83

- **Lean:** `MockTheta.N44.n44_C83a` (a); `lean/MockTheta/N44C83.lean`; status partial.
- **Statement:** only (a): (−1)ⁿM(n) = F₄(n) for the explicit expressions.
- **Scope:** that M(n) is the main term of Folsom–Males–Rolen–Storzer is a literature statement and not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `076532e`):** `n52_ca_C83b` adds (b) with Theorem 231, (L1) and the theorem of Folsom–Males–Rolen–Storzer as hypotheses on sequences, exactly the sources the text names. Still partial (given Theorem 231); matches.
- **Re-review (24 Dec 2026, `b73422b`):** `n71_f_corollary83` discharges the hypothesis "Theorem 231" by `n71_f_theorem231`, so (a), (b) now hold given Lemmas P271 (b) and P250 (and the literature inputs (L1) and Folsom–Males–Rolen–Storzer as hypotheses on arbitrary sequences, as in the text). Still partial; matches.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n71_z_corollary83` given only Lemma P250 (c) (with (L1) and FMRS as hypotheses, as in the text). Still partial; matches.
- **Re-review (24 Dec 2026, `021ecd9`):** `n71_z_C83b`, `n71_z_C83`: (a), and (b) under (L1) and the FMRS theorem (literature, hypotheses as in the text). Status proved; matches.

## v219 Lemma P272

- **Lean:** `MockTheta.N48.n48_fP272_a` (a); `MockTheta.N48.n48_fP272_b` (b); `MockTheta.N48.n48_fP272`; `lean/MockTheta/N48FP272.lean`; status proved.
- **Statement:** (a) the Laplace form of log 1/(w; −Q)∞ and the bound on ρ̂⁽⁴⁾, (b) analyticity on Ω⁽⁴⁾, the bound for E⁽⁴⁾, the Laplace form of 1/(w; −Q)∞.
- **Scope:** Lemma P257 (a) of v215 is proved in the form used.
- **Verdict:** matches.

## v220 Lemma P274

- **Lean:** `MockTheta.N48.n48_eP274_a` (a); `MockTheta.N48.n48_eP274_b` (b); `MockTheta.N48.n48_eP274`; `lean/MockTheta/N48EP274.lean`; status proved.
- **Statement:** (a) for every root of unity, (b), and the remark for ζ = e^{iπh/k}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v221 Lemma P277

- **Lean:** `MockTheta.N48.n48_eP277`; `lean/MockTheta/N48EP274.lean`; status proved.
- **Statement:** the bound with Li₂(ε′), and the remark on ν, ε′ for ζ = e^{iπh/k}.
- **Scope:** σ_max any real number.
- **Verdict:** matches.

## v231 Lemma P302

- **Lean:** `MockTheta.N44.n44_P302_a` (a); `MockTheta.N44.n44_P302_b` (b); `MockTheta.N44.n44_P302_c` (c); `MockTheta.N44.n44_P302_d` (d); `MockTheta.N44.n44_P302_e` (e); `MockTheta.N44.n44_P302`; `lean/MockTheta/N44P302.lean`; status proved.
- **Statement:** (a)–(e).
- **Scope:** (a) for 0 ≤ α < ½ and at α = ½ with w = e^{−2πi/3}.
- **Verdict:** matches.

## v232 Lemma P303

- **Lean:** `MockTheta.N48.n48_eP303_a` (a); `MockTheta.N48.n48_eP303_e` (e); `lean/MockTheta/N48EP303.lean`; status partial.
- **Statement:** only (a) and (e).
- **Scope:** (b)–(d) not formalised; in (e) y₃ is any root of Im Φ(14/5 + iy) = 0, unique by (a).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `076532e`):** `n52_ift_P303_whole` adds (b), (c), (d); y real-analytic with the even extension through Lemma P240 of v210 instead of G = Im Φ/x. Status proved; matches.

## v235 Corollary 100

- **Lean:** `MockTheta.N25.n25_k_corollary100` (given Theorem 246); `MockTheta.N25.n25_corollary100` (given Lemma P330 and H modulo 4); `MockTheta.N38.n38_corollary100` (given Lemma P330); `lean/MockTheta/N25C100.lean`, `lean/MockTheta/N25Main2.lean`, `lean/MockTheta/N38Main.lean`; status partial.
- **Statement:** (a)–(d) for the four sequences: from Theorem 246 alone (`n25_k_corollary100`), and given Lemma P330 only (`n38_corollary100`, with H(D) mod 4 proved).
- **Scope:** the remaining hypothesis is v244 Lemma P330.
- **Verdict:** matches, given Lemma P330.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n72_corollary100`: without hypotheses. Status proved; matches.

## v235 Lemma P311

- **Lean:** `MockTheta.N25.n25_j_lemmaP311_b` (b); `MockTheta.N25.n25_j_lemmaP311`; `MockTheta.N25.n25_lemmaP311_a` (a); `lean/MockTheta/N25JMain.lean`, `lean/MockTheta/N25P311.lean`; status proved.
- **Statement:** (a) and (b), including the two Hecke–Rogers double sums.
- **Scope:** no hypothesis; (b) newly proved.
- **Verdict:** matches.

## v235 Lemma P312

- **Lean:** `MockTheta.N25.n25_lemmaP312_a` (a); `MockTheta.N25.n25_lemmaP312_c_parity` (c, the congruences with R₀ and R₁); `MockTheta.N25.n25_lemmaP312_b` (b); `MockTheta.N25.n25_lemmaP312_c` (c); `MockTheta.N25.n25_lemmaP312`; `lean/MockTheta/N25P312.lean`, `lean/MockTheta/N25P312B.lean`; status proved.
- **Statement:** (a)–(c).
- **Scope:** (a) without the middle members 𝒩⁺ (the cone sums of v244 Lemma P329 (b), from which the proof starts).
- **Verdict:** matches.

## v235 Lemma P313

- **Lean:** `MockTheta.N25.n25_lemmaP313_a` (a); `MockTheta.N25.n25_l_hypT` (d); `MockTheta.N25.n25_lemmaP313_b` (b); `MockTheta.N25.n25_lemmaP313_c` (c); `MockTheta.N25.n25_lemmaP313`; `lean/MockTheta/N25P313.lean`, `lean/MockTheta/N25P313B.lean`; status proved.
- **Statement:** (a)–(d).
- **Scope:** (b) for integral ideals; χ explicit with values in ℂ.
- **Verdict:** matches.

## v235 Theorem 246

- **Lean:** `MockTheta.N25.n25_theorem246_2` (2, given Lemma P330 and H modulo 4); `MockTheta.N25.n25_theorem246` (given Lemma P330 and H modulo 4); `MockTheta.N25.n25_theorem246_1` (1); `MockTheta.N38.n38_theorem246` (given Lemma P330); `lean/MockTheta/N25Main2.lean`, `lean/MockTheta/N25T246A.lean`, `lean/MockTheta/N38Main.lean`; status partial.
- **Statement:** (1) without hypothesis; (2) given Lemma P330 (`n38_theorem246`; H(D) mod 4 proved: reduction theory, the recursion in ℓ², genus characters).
- **Scope:** the remaining hypothesis is v244 Lemma P330.
- **Verdict:** matches, given Lemma P330.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n72_theorem246`: both parts without hypotheses. Status proved; matches.

## v244 Corollary 106

- **Lean:** `MockTheta.N25.n25_corollary106` (given Lemma P330 and H modulo 4); `MockTheta.N38.n38_corollary106` (given Lemma P330); `lean/MockTheta/N25Main2.lean`, `lean/MockTheta/N38Main.lean`; status partial.
- **Statement:** items 1, 2 and Corollary 100, without Observation M98, given Lemma P330.
- **Scope:** "unconditionally" in the text means given Lemma P330 here.
- **Verdict:** matches, given Lemma P330.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n72_corollary106`: without hypotheses. Status proved; matches.

## v244 Lemma P331

- **Lean:** `MockTheta.N25.n25_lemmaP331`; `lean/MockTheta/N25P331.lean`; status proved.
- **Statement:** H(D − 15y²) even for odd y, and the congruence of the two sums mod 4.
- **Scope:** H is the reduced-form count with weights; the proof is an elementary count of reduced forms, not Hurwitz's formula.
- **Verdict:** matches.

## v244 Theorem 263

- **Lean:** `MockTheta.N25.n25_theorem263` (given Lemma P330); `lean/MockTheta/N25T263.lean`; status partial.
- **Statement:** (M0), (M0′), (M1), (M1′) given Lemma P330.
- **Scope:** Lemma P330 (holomorphic projection) is the hypothesis.
- **Verdict:** matches, given Lemma P330.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n72_theorem263`: without hypotheses, P330 now proved. Status proved; matches.

## v245 Corollary 107

- **Lean:** `MockTheta.N25.n25_corollary107`; `lean/MockTheta/N25Main.lean`; status proved.
- **Statement:** both parts for φ₁₀, ψ₁₀.
- **Scope:** no hypothesis.
- **Verdict:** matches.

## v245 Lemma P332

- **Lean:** `MockTheta.N25.n25_a_baileyPairs` (the two Bailey pairs); `MockTheta.N25.n25_a_lemmaP332`; `lean/MockTheta/N25Bailey.lean`, `lean/MockTheta/N25P332.lean`; status proved.
- **Statement:** Choi's two double sums and the norm-cone forms, and the two Bailey pairs.
- **Scope:** HasSum in K⸨X⸩ for every field and the integer statement; Choi's identities proved, not quoted.
- **Verdict:** matches.

## v245 Theorem 264

- **Lean:** `MockTheta.N25.n25_theorem264`; `lean/MockTheta/N25Main.lean`; status proved.
- **Statement:** parts 1 and 2 for φ₁₀, ψ₁₀.
- **Scope:** no hypothesis; both ideal counts proved; the parity step by divisor pairing.
- **Verdict:** matches.

## v245 Theorem 265

- **Lean:** `MockTheta.N25.n25_theorem265` (given the valence formula step); `MockTheta.N36.n36_theorem265`; `lean/MockTheta/N25T265.lean`, `lean/MockTheta/N36T265.lean`; status proved.
- **Statement:** all ten identities, cleared of θ₄².
- **Scope:** no hypothesis: the completions, the vanishing shadows, the multipliers and a valence bound over 320 cosets mod Γ(40) are formalised (the text's index wording was corrected after stress test 23e; Lean's route does not use it).
- **Verdict:** matches.

## v245 Theorem 266

- **Lean:** `MockTheta.N25.n25_theorem266` (given Lemma P333); `lean/MockTheta/N25Main.lean`; status partial.
- **Statement:** the mod-8 congruence for n = 8k + 6 and n = 8k, given Lemma P333.
- **Scope:** Lemma P333 is the hypothesis.
- **Verdict:** matches, given Lemma P333.
- **Re-review (24 Dec 2026, `e33af18`–`0322ed3`):** `n72_theorem266`: without hypotheses. Status proved; matches.

## v247 Corollary 110

- **Lean:** `MockTheta.N25.n25_corollary110` (given Theorem 269); `MockTheta.N35.n35_corollary110`; `lean/MockTheta/N25C110.lean`, `lean/MockTheta/N35T269.lean`; status proved.
- **Statement:** both parts, without hypothesis (through Theorem 269).
- **Scope:** as stated.
- **Verdict:** matches.

## v247 Corollary 111

- **Lean:** `MockTheta.N25.n25_corollary111` (given Lemma P333 and the congruence of Theorem 270 part 1); `MockTheta.N41.n41_corollary111` (given Lemma P333); `lean/MockTheta/N25Main.lean`, `lean/MockTheta/N41T270.lean`; status partial.
- **Statement:** the two further classes, given only the P333 congruence (`n41_corollary111`); the congruence of Theorem 270 (1) is no longer assumed.
- **Scope:** the hypothesis is the consequence of Lemma P333 used (times 4 mod 16).
- **Verdict:** matches, given Lemma P333.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n72_corollary111`: without hypotheses (P333 and the congruence of Theorem 270 (1) proved). Status proved; matches.

## v247 Theorem 269

- **Lean:** `MockTheta.N25.n25_theorem269` (given the valence formula step); `MockTheta.N35.n35_theorem269`; `lean/MockTheta/N25T269.lean`, `lean/MockTheta/N35T269.lean`; status proved.
- **Statement:** both identities, coefficient by coefficient, without hypothesis.
- **Scope:** on Γ(80) with bound 288 (kernel-checked coefficients) in place of the text's Γ′ with bound 36.
- **Verdict:** matches.

## v247 Theorem 270

- **Lean:** `MockTheta.N25.n25_theorem270_two` (2, given the congruence of 1); `MockTheta.N41.n41_theorem270_two` (2); `lean/MockTheta/N25T270.lean`, `lean/MockTheta/N41T270.lean`; status partial.
- **Statement:** only (2), without hypothesis (`n41_theorem270_two`, elementary).
- **Scope:** (1) (holomorphic projection, Sturm) is not formalised; the non-existence of solutions of 5j² − 2m² = D is proved mod 5.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n70_theorem270_one` adds the congruence 3c_D(F₁₀) ≡ 3H(D) (mod 2) of (1) for D ≡ 3 (mod 8) with D ≡ ±1 (mod 5), and the integrality of 3c_D(F₁₀). Still partial: the exact formula of (1) and the cases D ≡ ±2 (mod 5); matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n72_step3_T270` proves the Pell sum of Step 1: over all (j, m) ∈ ℤ² with 5j² − 2m² = D the integrals sum to (2/3)Σ_{𝓟(D)}(5j − 3m)/2, so the text's coefficient (j ≥ 1 odd, m ≥ 1, extended by the orbits to j > 0) is (1/3)Σ(5j₀ − 3m₀)/2 = Σ(5j₀ − 3m₀)/6, as printed. Still partial: the modularity of F₁₀ and the Sturm step; matches the stated parts.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n72_T270` proves the congruence of (1) for every D ≡ 3 (mod 8) (integrality and 3c_D(F₁₀) ≡ 3H(D) mod 2), by an exact identity over ℚ(√10) and the valence bound on Γ₀(320) instead of Sturm mod 2; `n72_theorem270` gives (1) and (2) with 3c_D(F₁₀) defined by its formula. Still partial: that F₁₀ = π_hol(G₁₀) is the holomorphic projection with these coefficients (Step 1's modularity) is not stated; matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`4a37b38`, `2a3b865`, `713347b`) `n77_rr_theorem270`, `n77_rr_theorem270_v`: (1) and (2) with F₁₀ = π_hol(G₁₀) given by Sturm's coefficient formula. With the Vignéras completion, F = (θ₂(20τ)Ĥ(2τ) − N̂(τ)/480)/2 converges on ℍ and satisfies the χ₄₀ law at level 160. Still partial (as scoped). Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_zz_theorem270` (whole): F₁₀ = π_hol(G₁₀) as `ModularForm (Gamma1 80) 2` with F₁₀|₂γ = (10/d)F₁₀ on Γ₀(80), which is χ₄₀ on d prime to 80 (`moebChi 10 1`), its q-expansion the holomorphic-projection coefficients; (1), (2) as in `n77_rr_theorem270_v`. Matches; whole.

## v252 Lemma P342

- **Lean:** `MockTheta.N46.n46_lemmaP342_1a` (1a, without the volume); `MockTheta.N46.n46_lemmaP342_1b` (1b); `lean/MockTheta/N46P342.lean`; status partial.
- **Statement:** (1a) without the volume, (1b).
- **Scope:** Vol(1 − a) = Vol(a) and part (2) are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `4715d4d`):** `n50_lemmaP342_two` adds part (2), the shift identity I((a−1)/b) + z^X·I(a/b) = z^X·I((a+1)/b) at even X, real a; the consequence for F through v22 Theorem 14 is not stated. Still partial: the volume in (1a), and that consequence.
- **Re-review (24 Dec 2026, `7da95a6`–`d688253`):** `n53_vv_lemmaP342_1a` adds Vol(1 − a) = Vol(a), `n53_vv_lemmaP342_1c` (1c) completely (d/da V(w₀), Vol′ = 2πr₀, Vol″ < 0, the limits, strict concavity of Vol extended by 0 on [0, 1], Vol(½) = Cl₂(π/3), the two-sided bound, the monotonicity and values of Re V(w₀)), `n53_vv_lemmaP342_1d` (1d), `n53_p342_two` (2) with the consequence for F; `n53_lemmaP342` combines them. (2) for real a ≤ 1. Status proved; matches.

## v254 Lemma P344

- **Lean:** `MockTheta.N46.n46_lemmaP344`; `lean/MockTheta/N46P344.lean`; status proved.
- **Statement:** I((a−1)/b) + z^X·I(a/b) = z^X·I((a+1)/b) for odd X.
- **Scope:** real a and any 0 < δ < π/2 (the text: every a without a zero of Φ_b between the contours).
- **Verdict:** matches.

## v256 Lemma P346

- **Lean:** `MockTheta.N45.n45_lemmaP346_two` (2); `MockTheta.N46.n46_lemmaP346_one` (1); `MockTheta.N46.n46_lemmaP346`; `lean/MockTheta/N45Kernel.lean`, `lean/MockTheta/N46P357.lean`; status proved.
- **Statement:** (1) ψ(w) ≤ −β|w| on e^{−iπ/4}ℝ, (2) |σ(s)| ≤ 1.075e^{min(Re s, 0)}.
- **Scope:** as stated.
- **Verdict:** matches.

## v257 Lemma P347

- **Lean:** `MockTheta.N45.n45_lemmaP347` (a, b, and of c the equation and the modulus of the root); `lean/MockTheta/N45P347.lean`; status partial.
- **Statement:** (a), (b), and from (c) the equation and |Y₊| ≥ 1.
- **Scope:** the rest of (c) (Arg Y₊, v*, the derivatives, the maximum) and (d) are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `4715d4d`):** `n50_lemmaP347` covers the whole lemma: (c) completely (Arg Y₊, u₊, S_θ′(u₊) = 0, S_θ″(u₊), the maximum of ρ_{v*}), with v* ≤ π/3 (sharper than the text's 1.16), and (d), σ′ = −v*, σ(0) = π²/120, σ(π) = −π²/6, one zero θ_c. The numerical value θ_c = 0.674599… is not formalised. Status proved; matches.

## v258 Lemma P350

- **Lean:** `MockTheta.N45.n45_lemmaP350` (given Lemma P344); `MockTheta.N46.n46_lemmaP350`; `lean/MockTheta/N45P350.lean`, `lean/MockTheta/N46P344.lean`; status proved.
- **Statement:** items 1–3: c_X(a) = Y₊I(a/b) − z^XI((a+1)/b), the recurrence, the two roots and the criterion.
- **Scope:** X odd, a real; through Lemma P344.
- **Verdict:** matches.

## v259 Theorem 289

- **Lean:** `MockTheta.N45.n45_theorem289`; `lean/MockTheta/N45T289.lean`; status proved.
- **Statement:** the four values of I.
- **Scope:** a restatement of v24 Proposition M (proved), as the text says.
- **Verdict:** matches.

## v260 Corollary 124

- **Lean:** `MockTheta.N45.n45_corollary124_three` (3, the bounds on the amplitude); `lean/MockTheta/N45C124.lean`; status partial.
- **Statement:** only (3), the bounds √3 − 1 ≤ |𝒲_{[3]}| ≤ √3 + 1.
- **Scope:** the consequence for F_k needs Theorem 292 and is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7da95a6`–`d688253`):** `n56_cor124_one` (1) as "eventually ≤ Vol/(2πh) + ε", `n56_cor124_two` (2) along sequences of even k prime to h with |𝒲_{[h]}| ≥ e^{−εk} eventually for every ε (the text's e^{−o(k)}), and the bound with d, `n56_cor124_three` (3) for F_k; `n56_cor124` combines (1)–(3). The docstrings of the three parts have no scope line (convention 3). Status proved; matches.

## v262 Lemma P356

- **Lean:** `MockTheta.N45.n45_lemmaP356` (the two identities and the bounds of the integrand); `lean/MockTheta/N45Kernel.lean`; status partial.
- **Statement:** (i) the two identities and (ii) the bounds of the integrand.
- **Scope:** the value A_a of the integral is not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `4715d4d`):** `n50_lemmaP356` adds the value A_a = −π/sin(π(a − iγ)) with absolute convergence, for −1 + γ < a < γ. Status proved; matches.

## v263 Lemma P357

- **Lean:** `MockTheta.N45.n45_lemmaP357_three` (3); `MockTheta.N46.n46_lemmaP357_one` (1); `MockTheta.N46.n46_lemmaP357_two` (2); `MockTheta.N46.n46_lemmaP357`; `lean/MockTheta/N45Kernel.lean`, `lean/MockTheta/N46P357.lean`; status proved.
- **Statement:** (1), (2), (3).
- **Scope:** as in the text.
- **Verdict:** matches.

## v264 Lemma P358

- **Lean:** `MockTheta.N45.n45_lemmaP358` (without the remark on Theorem Z); `lean/MockTheta/N45P358.lean`; status partial.
- **Statement:** the four bounds.
- **Scope:** the closing remark on Theorem Z is not formalised.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `4715d4d`):** `n50_lemmaP358` adds the closing remark: F = iPe^{−πia}[J − I(1 + δ₁) + pT·I(1 + δ₂)] with |δ_j| ≤ 2e^{−π sin ε/|x|}. Status proved; matches.

## v265 Lemma P360

- **Lean:** `MockTheta.N46.n46_lemmaP360`; `lean/MockTheta/N46P357.lean`; status proved.
- **Statement:** (1), (2) with all bounds.
- **Scope:** strip bounds for all r ≥ 0 (resp. ρ sin θ ≤ π), outside bounds for all r, ρ.
- **Verdict:** matches.


## v252 Lemma P343

- **Lean:** `MockTheta.N50.n50_p343_one` (1 for K ≤ 2 and |Im u| ≤ π); `lean/MockTheta/N50P343.lean`; status partial.
- **Statement:** only (1) for K = 1, 2 and |Im u| ≤ π: −Λ(u) = Li₂(−e^u)/t + O(|t|) and with the term −(t/24)Li₀(−e^u) + O(|t|³), Re u ≤ −δ, real x = 1/X.
- **Scope:** for π < |Im u| ≤ 3π the text uses the continuation of Λ by the functional equation, which the line integral does not reach; part (2) needs the inversion relation of Λ in this form. Constants explicit.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7da95a6`–`d688253`):** `n53_p343_one` extends (1) to the whole range |Im u| ≤ 3π (through the continuation Ψ of 1/Φ_b), and `n53_p343_two` adds (2) on Re w ≥ δ, |Im w| ≤ 3π, both for K = 1, 2; `n53_p343` combines them with one C_δ. In (2) the remainders are fresh E₁, E₂ with the same bounds (the text writes E_K(−w; x), the remainder of (1) at −w), which is the same estimate. Still partial: K ≥ 3; matches the stated parts.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n63_b_p343_one`, `n63_b_p343_two`, `n63_b_p343` prove (1) and (2) for every K ≥ 1 with one C_{K,δ}. Status proved; matches.

## v254 Theorem 282

- **Lean:** `MockTheta.N50.n50_t282`; `lean/MockTheta/N50T282.lean`; status proved.
- **Statement:** S_X(z)/(1 − 2z^X) = iPe^{−πia}[J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X)] for odd X and 2z^X ≠ 1, and the radial limit when |2z^X| < 1.
- **Scope:** every a ∈ ℂ with 2z^X ≠ 1; continuity of the integrals at x₀ by Proposition E of v30 (in place of Lemma R3′ of v25); a different block bound for the limit, so X = 1 needs no separate case.
- **Verdict:** matches.

## v256 Lemma P345

- **Lean:** `MockTheta.N50.n50_lemmaP345` (the identity along L); `lean/MockTheta/N50P345.lean`; status partial.
- **Statement:** only the identity J(u) − I(u) = −∫_L g_u(y)·σ(2πy/b) dy at real x.
- **Scope:** every real u; the rewriting in the variable w is a change of variables and not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7da95a6`–`d688253`):** `n53_p345` adds the form in w = 2πby, J − I = −∫_L f(w)σ(Xw) dw, for every real a, and `n53_p345_Q` the case a = c/X. Status proved; matches.

## v257 Lemma P348

- **Lean:** `MockTheta.N50.n50_lemmaP348`; `lean/MockTheta/N50P348.lean`; status proved.
- **Statement:** f(κ) = exp(S_θ(u)/τ − cu + E), |E| ≤ 3|τ|, no pole, for u = τκ ∈ U and τ ∈ 𝒯_K small.
- **Scope:** f written as one convergent product; K ≥ 0 not needed; Li₂ principal.
- **Verdict:** matches.

## v257 Lemma P349

- **Lean:** `MockTheta.N50.n50_lemmaP349`; `lean/MockTheta/N50P349.lean`; status proved.
- **Statement:** the Abel–Plana form with base point −½.
- **Scope:** the paths Γ(c) are the ones v257 uses (vertical then horizontal, symmetric heights), not arbitrary eventually horizontal paths.
- **Verdict:** matches for the paths used.

## v259 Corollary 121

- **Lean:** `MockTheta.N50.n50_cor121_one` (1); `MockTheta.N50.n50_cor121_two` (2); `MockTheta.N50.n50_cor121_three` (3); `MockTheta.N50.n50_cor121`; `lean/MockTheta/N50C121.lean`; status proved.
- **Statement:** (1) the four values and the lattice relation at real x > 0, (2) Observation M104 at x = 1/X, (3) c_X(1/X), c_X(0).
- **Scope:** (1) for every real x > 0 (the text: x ≤ 1); the modulus in (3) for every odd X (the text: 5 ∤ X).
- **Verdict:** matches.

## v259 Corollary 122

- **Lean:** `MockTheta.N50.n50_cor122` (without the computed table); `lean/MockTheta/N50C121.lean`; status partial.
- **Statement:** the recurrences for j_k, ℓ_k with I(kb) = j_kI(0), I(kb + 1/b) = ℓ_kI(0), c_X(k/X) = (φj_k − ℓ_k)I(0), and c_X(a + 1) = −c_X(a)/Y₊.
- **Scope:** real a; the computed table for odd X ≤ 75 (vanishing only at k = 1, 5 | X, and the lower bound 0.43(φ|j_k| + |ℓ_k|)) is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n68_g_c122_table` certifies the table: for odd X ≤ 75, 0 ≤ k < X, φj_k − ℓ_k = 0 iff k = 1 and 5 | X, otherwise |φj_k − ℓ_k| ≥ 0.43(φ|j_k| + |ℓ_k|) (ball arithmetic at precision 2⁻¹²⁸). Status proved; matches.

## v259 Corollary 123

- **Lean:** `MockTheta.N50.n50_cor123`; `lean/MockTheta/N50C123.lean`; status proved.
- **Statement:** the four formulas for ψ₁, f₁, ψ₀, f₀ by J and I with I(0), I(b) explicit, and the two combinations without J.
- **Scope:** Im x > 0; the two relations without J are the text's consequence, added as conjuncts.
- **Verdict:** matches.

## v259 Lemma P352

- **Lean:** `MockTheta.N50.n50_lemmaP352`; `lean/MockTheta/N50P352.lean`; status proved.
- **Statement:** the four transformation lines of the Rogers–Ramanujan pair under σ = 4x and τ₁ = x + ½.
- **Scope:** the hypothesis (M) of the text is proved (the RR transformation laws in `QSeries/Modular`).
- **Verdict:** matches.

## v259 Theorem 290

- **Lean:** `MockTheta.N50.n50_theorem290`; `lean/MockTheta/N50T290.lean`; status proved.
- **Statement:** I(mb + n/b) = λ_{m,n}I(0) for all m, n ∈ ℤ, λ determined by the four values and the two recurrences, and each λ_{m,n} a finite ℤ[φ]-combination of e^{πi(αx + β/x)}.
- **Scope:** Im x > 0; λ explicit with a uniqueness clause; the last clause uniform in x.
- **Verdict:** matches.

## v260 Lemma P353

- **Lean:** `MockTheta.N50.n50_p353`; `lean/MockTheta/N50P353.lean`; status proved.
- **Statement:** (a) |(p; p²)ₙ| ≤ C|τ| for n ≥ (h + 1)/2, (b) |𝒲 − 𝒲_{[h]}| ≤ C′|τ|^{1/2} near a root of unity of odd order h.
- **Scope:** τ₀ = 1/(2h(2K + 1)) explicit, C′ = 6C; the proof of (a) by blocks of h factors, not the text's logarithms.
- **Verdict:** matches.

## v260 Theorem 291

- **Lean:** `MockTheta.N50.n50_t291`; `lean/MockTheta/N50T291.lean`; status proved.
- **Statement:** F_k(z) = iPe^{−πia}[J(a/b) − I((a−1)/b)𝒲_{[h]}(T₀; p₀) + p₀T₀I(a/b)𝒲_{[h]}(p₀²T₀; p₀)] at q₀ = e^{2πih/k}, h odd, k even.
- **Scope:** every real a ≤ 1 and every even k > 0 prime to h (the text also assumes 0 < a and k > h).
- **Verdict:** matches.


## v19 Lemma L

- **Lean:** `MockTheta.N51.n51_lemmaL`; `lean/MockTheta/N51LemmaL.lean`; status proved.
- **Statement:** Laplace's method: under (L1), (L2) and the cubic Taylor form of V, ∫E ds = (2πt/(−A₂))^{1/2}e^{V₀/t}(1 + O(|t|)), uniformly.
- **Scope:** the contour is parametrised by s ∈ ℝ with dw/ds put into E; constants uniform in V₀, A₂, A₃ on bounded sets; the root is the text's with d = 1.
- **Verdict:** matches.

## v19 Theorem 6

- **Lean:** `MockTheta.N51.n51_thm6` (at real x); `lean/MockTheta/N51T10Fin.lean`; status partial.
- **Statement:** the four state integrals at the shifts ±1/(2b), b ± 1/(2b) at real x → 0⁺, with Mg, Md.
- **Scope:** real x only (the text: the sectors 0 ≤ arg x ≤ 60° and −60° ≤ arg x ≤ 0).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n62_thm6` proves the theorem at complex x: the decaying pair for 0 ≤ arg x ≤ 60° and the growing pair for 0 ≤ arg x ≤ 11°, with O(t) as C|x|. Status proved; matches.

## v19 Theorem 7

- **Lean:** `MockTheta.N51.n51_dec_thm7` (at real x); `lean/MockTheta/N51Dec.lean`; status partial.
- **Statement:** I(a/b) = (1/(2πb))(2πt(1 + W)/(1 + 2W))^{1/2}e^{V(w₁)/t}(1 + O(t)) at real x → 0⁺, Im W < 0; also with the factor e^w (u = b + a/b).
- **Scope:** real x only (the text: 0 ≤ arg x ≤ ε(a), 60° by v26); the proof is the text's (turn L onto Im w = η₁, then Lemma L).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n62_thm7` proves it at complex x with ε(a) = 60° for every a (as v26 §3 says), and −Im V(w₁) = −Vol < 0. Status proved; matches.

## v20 Theorem 10

- **Lean:** `MockTheta.N51.n51_thm10`; `lean/MockTheta/N51T10Fin.lean`; status proved.
- **Statement:** ψ₁*(q₀) = L(1 + O(1/X)), ψ₀*(q₀) = e^{2πi/3}L(1 + O(1/X)) along even X.
- **Scope:** as stated, the error as K/X·|L| for X ≥ X₀.
- **Verdict:** matches.

## v22 Theorem 13

- **Lean:** `MockTheta.N51.n51_grow_thm13` (a); `lean/MockTheta/N51GrowThm.lean`; status partial.
- **Statement:** only (a): the growing integral I((a−1)/b) at real x → 0⁺, with the root whose quotient by −i has positive real part.
- **Scope:** part (b) (0 ≤ arg x ≤ ε(a)) is not formalised; the contour of v22 §2.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7da95a6`–`d688253`):** the untagged `N56.n56_thm13_unif` proves (a) with one K and one x₁ for all a in a closed interval [a₁, a₂] ⊂ (0, 1) and all 0 < δ < π/2, the local uniformity in a that v258 Lemma P351 (2) and v260 Theorem 292 quote from the text. The tag of (a) is unchanged; (b) is still not formalised. Matches the stated part.
- **Re-review (24 Dec 2026, `085e0d0`–`d9ece1d`):** `n62_v_thm13b` adds (b): Theorem 13 (a) uniformly for 0 ≤ arg x ≤ ε(a) at complex x (the commit takes ε = arctan(Vol/1800), as v252 Theorem 280 (3) suggests). Status proved; matches.

## v22 Theorem 14

- **Lean:** `MockTheta.N51.n51_thm14`; `lean/MockTheta/N51T14.lean`; status proved.
- **Statement:** the finite sum at even roots of unity equals iPe^{−πia}[J(a/b) − I((a−1)/b) + z^X·I(a/b)].
- **Scope:** every even X ≥ 2 and every real a ≤ 1 (the text: X ≥ 4, v25 adds X = 2; 0 < a < 1).
- **Verdict:** matches.

## v23 Theorem 15

- **Lean:** `MockTheta.N51.n51_thm15`; `lean/MockTheta/N51T15Fin.lean`; status proved.
- **Statement:** F(z; e^{2πi/X}) = Main(1 + O(1/X)) + E with |E| ≤ 1/(2√2 sin πa) + O(X^{1/2}e^{−Vol·X/2π}), and (1/X)log|F| → Vol/2π.
- **Scope:** written as one bound for X ≥ X₀; Vol(z) = −Im V(w₀) > 0 (the Bloch–Wigner form not used).
- **Verdict:** matches.

## v216 Lemma P260

- **Lean:** `MockTheta.N52.n52_p260_whole`; `lean/MockTheta/N52P260.lean`; status proved.
- **Statement:** (a)–(d): the product in the base ξQ, its logarithm, the K-term remainder, and the expansion with Σ_rLi₂(wξ^r) = Li₂(w^N)/N.
- **Scope:** (b) with C = 256N/3 under Re τ ≤ 2 (the text's τ are small); (c) on all of 𝒮; (d) for |τ| ≤ δ₀/(8N).
- **Verdict:** matches.

## v220 Lemma P275

- **Lean:** `MockTheta.N52.n52_ca_P275c` (c); `lean/MockTheta/N52CAP275.lean`; status partial.
- **Statement:** only (c): E⁻(Y; σ) ≤ π²/20.
- **Scope:** the series form of E⁻, proved termwise; (a), (b) (computer-assisted) not covered.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_f_P275` proves (a) E⁺ ≤ 0.03 (|σ| ≤ 30) and (b) E⁻ ≤ 0.058 (10 ≤ |σ| ≤ 30), certified, with (c). Status proved; matches (round 25a measured the true maxima below these bounds).

## v223 Lemma P283

- **Lean:** `MockTheta.N52.n52_cb_P283`; `lean/MockTheta/N52CBP283.lean`; status proved.
- **Statement:** Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.0265(1 + s²).
- **Scope:** the text's case analysis; the numerical part by eliminating s exactly and a kernel-checked certificate on 102 intervals, in place of the text's 8500 × 1569 ball cells. An independent confirmation of the computer-assisted lemma.
- **Verdict:** matches.

## v227 Lemma P290

- **Lean:** `MockTheta.N52.n52_cb_P290b` (b); `MockTheta.N52.n52_cb_P290c` (c); `MockTheta.N52.n52_cb_P290d` (d); `MockTheta.N52.n52_cb_P290bcd` (b and c and d); `lean/MockTheta/N52CBP290.lean`; status partial.
- **Statement:** (b), (c), (d) for the explicit h″ of part (a).
- **Scope:** part (a), the identity of that h″ with the text's h, is not formalised; (b) by a kernel-checked certificate on 2976 boxes.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_f_P290` adds (a): h(0) = h′(0) = 0 and the closed form of h″. Status proved for π/12 ≤ φ ≤ π/2 as in the text; matches.

## v25 Lemma R3′

- **Lean:** `MockTheta.N54.n54_a_lemmaR3`; `lean/MockTheta/N54AR.lean`; status proved.
- **Statement:** I(u), J(u) of v12 on L are continuous in x at real x₀ ∈ (0, 1], for every u continuous at x₀; in particular at u = ±1/(2b), b ± 1/(2b).
- **Scope:** continuity in a full complex neighbourhood of x₀ (the text: Im x ≥ 0) for u continuous at x₀ (the text: continuous and bounded); proved through Proposition E of v30, so x₀ ≤ 1 is not used.
- **Verdict:** matches.

## v25 Theorem 18

- **Lean:** `MockTheta.N54.n54_a_thm18` (a, c and the identities of b); `lean/MockTheta/N54AR.lean`; status partial.
- **Statement:** (a) the two identities at X = 2; (c) the F(z) formula at X = 2; (b) the four identities between the state integrals at X = 1 and X = 3, with the values A/3, A₀/3 on the left.
- **Scope:** in (b) the radial limits of ψ₁\*, ψ₀\* (the odd-root rule of v3 at m = 1, 3) are not formalised, so (b) is the integral side only; (c) for real a ≤ 1.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `1ef7dd3`):** `n58_r_thm18` adds the radial limits of ψ₁\*, ψ₀\* at X = 2 (1 and −1) and at X = 1, 3 (A/3 and A₀/3, with A = A₀ = 1 at X = 1, A = 3, A₀ = 0 at X = 3), so (b) is now whole. Status proved; matches.

## v26 Lemma V

- **Lean:** `MockTheta.N54.n54_a_lemmaV`; `lean/MockTheta/N54AV.lean`; status proved.
- **Statement:** on w = r + iη₁, r ↦ Re V(r + iη₁) increases strictly up to r₁ and decreases after it, so Re V < Re V(w₁) for r ≠ r₁.
- **Scope:** every real a (the text: 0 < a < 1); the sign of g − 1 by a barrier argument in place of the case distinction.
- **Verdict:** matches.

## v26 Theorem 7′

- **Lean:** `MockTheta.N54.n54_s_thm7`; `lean/MockTheta/N54SThm.lean`; status proved.
- **Statement:** I(a/b) = (1/(2πb))(2πt(1 + W)/(1 + 2W))^{1/2}e^{V(w₁)/t}(1 + O(t)) uniformly on 0 ≤ arg x ≤ 60°.
- **Scope:** the O(t) as |I − M| ≤ C|x||M| for |x| ≤ x₁; any line e^{−iδ}ℝ with δ < π/3; constants depending on a.
- **Verdict:** matches.

## v27 Lemma J

- **Lean:** `MockTheta.N54.n54_a_lemmaJ`; `lean/MockTheta/N54AR.lean`; status proved.
- **Statement:** J(a/b) as the integral over ℝ, |J(a/b)| ≤ b/(2 sin πa), |P·J(a/b)| ≤ 1/(2√2 sin πa), for real 0 < x ≤ 1.
- **Scope:** holds for every real x > 0 (x ≤ 1 not used); any 0 < δ < π/2.
- **Verdict:** matches.

## v27 Theorem 15′

- **Lean:** `MockTheta.N54.n54_a_thm15p`; `lean/MockTheta/N54A15.lean`; status proved.
- **Statement:** F = Π(1 + ρ₁) + E_J + E_dec with (i) |Π|, (ii) |ρ₁| ≤ C/X, (iii) |E_J| ≤ 1/(2√2 sin πa), (iv) |E_dec| with |ρ₂| ≤ C′/X, and the final bound with T_J, T_dec.
- **Scope:** the decomposition, (i) and (iii) for every even X ≥ 2, the bounds on ρ₁, ρ₂ and the final inequality for X ≥ X₀; E_grow, E_J, E_dec are defined as −iPe^{−πia}I((a−1)/b), iPe^{−πia}J(a/b), iPe^{−πia}z^X I(a/b).
- **Verdict:** matches.

## v29 Proposition C3

- **Lean:** `MockTheta.N54.n54_d_propC3`; `lean/MockTheta/N54DC3.lean`; status proved.
- **Statement:** (i) the inhomogeneous equation of 𝒲; (ii) the three-term recursion of Iₘ; (iii) Kₘ + Kₘ₊₁ = −Iₘ; (iv) Kₘ = Σ_{j≥1}(−1)ʲIₘ₋ⱼ; (v) Jₘ + Jₘ₊₁ = Iₘ and F = iPe^{−πia}(J₀ + K₀).
- **Scope:** Im x > 0, any admissible δ; (i) for every T and |p| < 1; (iv) with absolute convergence, proved from (B2) of v12 rather than by iterating (iii).
- **Verdict:** matches.

## v30 Theorem 21

- **Lean:** `MockTheta.N54.n54_f_theorem21` (T, γ and continuation); `lean/MockTheta/N54FThm21.lean`; status partial.
- **Statement:** (T), (γ) with λ = δ/δ′, and (continuation): Ω_γ holomorphic in (a, x) on ℂ × (ℂ ∖ (−∞, 0]).
- **Scope:** the (group) clause (Ω_g for all g ∈ Γ₀(2)) is not included; it is Theorem 24 of v33.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `fa46fbf`):** `n61_thm21_group` adds the (group) clause for words in T^{±1}, γ^{±1}: every g ∈ Γ₀(2) is such a word (−1 included, so the quotient by ±1 in the text is not needed), and along every word w, 𝐉(w·P) = Λ_w𝐉(P)Ω_w with Λ_w of block form, Ω_w holomorphic, Ω_T = 1, Ω_γ = 𝐒(P)⁻¹𝐒(γ·P) and the cocycle rule for concatenated words. Not formalised: that Ω_g does not depend on the word (so Ω_g is a function of g; for words in Σ_m, Tⁿ this is v37 Theorem 30), that Λ_g is elementary, and that each Ω_g is a product of 𝐒^{±1} at orbit points beyond the definition. Still partial; matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_b_theorem21` proves the group clause in full: every g ∈ Γ₀(2) is a word in T, γ (`n61_wm`; −1 included), Λ_g, Ω_g exist with the cocycle law Ω_{g₁g₂}(P) = Ω_{g₂}(P)Ω_{g₁}(g₂P), Ω_g is the product along any word (so well defined). The tag notes that T, γ generate Γ₀(2), not just its image mod ±1, which is what the text says. Status proved; matches.

## v31 Lemma U

- **Lean:** `MockTheta.N54.n54_f_lemmaU`; `lean/MockTheta/N54FLemmaU.lean`; status proved.
- **Statement:** for |q| > 1, 𝐕 = [1, v; 0, V] holomorphic on ℂ ∖ {0} with 𝐀(z)𝐕(zq) = 𝐕(z)𝐀(z) is 1.
- **Scope:** holomorphy on ℂ ∖ {0} as everywhere absolutely convergent Laurent series (what Laurent's theorem gives); the form [1, v; 0, V] as the first column (1, 0, 0).
- **Verdict:** matches.

## v31 Lemma U0

- **Lean:** `MockTheta.N54.n54_f_lemmaU0`; `lean/MockTheta/N54FLemmaU0.lean`; status proved.
- **Statement:** for |q| > 1, a Laurent series y with y(z) − zq·y(zq) − zq²·y(zq²) = c has c = 0 and y = 0.
- **Scope:** y given by its coefficients, absolutely convergent at the radii ρ, ρ|q|, ρ|q|², the equation on |z| = ρ.
- **Verdict:** matches.

## v31 Proposition 1

- **Lean:** `MockTheta.N54.n54_f_prop1`; `lean/MockTheta/N54FProp1.lean`; status proved.
- **Statement:** 𝐉̃(−a; x)·𝐒ᶜ(a, x) = Δ(a, x)·𝐉(a; x) for Im x > 0.
- **Scope:** as in the text; 𝐒ᶜ = conj 𝐒(−ā, −x̄) entrywise. Note: `lean-status.json` gives this result the id `Proposition 1`, the same as v15 Proposition 1 (request below).
- **Verdict:** matches.

## v31 Proposition 2

- **Lean:** `MockTheta.N54.n54_f_prop2`; `lean/MockTheta/N54FProp1.lean`; status proved.
- **Statement:** Ω⁽²⁾ = Ω_γ for Im x > 0, and Ω⁽²⁾ holomorphic in (a, x) for x ∉ (−∞, −½] ∪ [0, ∞).
- **Scope:** as in the text; the domain written with Re, Im.
- **Verdict:** matches.

## v31 Theorem 22

- **Lean:** `MockTheta.N54.n54_f_theorem22`; `lean/MockTheta/N54FThm23.lean`; status proved.
- **Statement:** (i) 𝐑(a′, x′) = 𝐑(a, x) for Im x < 0; (ii) Ω⁽¹⁾ = Ω⁽²⁾ there, and a jointly holomorphic Ω on ℂ × (ℂ ∖ (−∞, −½]) agreeing with both, with the formula on −½ < x < 0.
- **Scope:** x = 0 included (the text's corrected bracket defers it to v32 Theorem 23); proved by the second proof of v32 (identity theorem with Theorem 23), not with Lemma U.
- **Verdict:** matches.

## v32 Theorem 23

- **Lean:** `MockTheta.N54.n54_f_theorem23`; `lean/MockTheta/N54FThm23.lean`; status proved.
- **Statement:** Ω_γ(a, x) = 𝐒(a, x + 1)⁻¹·𝐒ᶜ(a′, x′ − 1) for Im x > 0, and the right side holomorphic for x ∉ (−∞, −½].
- **Scope:** as in the text.
- **Verdict:** matches.

## v33 Lemma Σ

- **Lean:** `MockTheta.N54.n54_f_lemmaSigma`; `lean/MockTheta/N54FLemmaSigma.lean`; status proved.
- **Statement:** 𝐉(P′) = Δ(P′)⁻¹E^mΔ(P)·𝐉(P)·𝐒(P)⁻¹𝐒ᶜ(P′) for P′ = Σ_m·P, Im ξ > 0.
- **Scope:** E^m written E^{|m|} (E² = 1); every m ∈ ℤ.
- **Verdict:** matches.

## v33 Theorem 24

- **Lean:** `MockTheta.N54.n54_f_theorem24` (i, ii and iii); `lean/MockTheta/N54FThm24.lean`; status partial.
- **Statement:** (i) for c > 0 a word of Lemma W with all m_j ≥ 1 exists, 𝐉(g·P) = Λ_g𝐉(P)Ω_g with Λ_g of block form; (ii) Ω_g holomorphic where cx + d ∉ (−∞, 0]; (iii) the same for c < 0 through g\*.
- **Scope:** the word is the positive Euclid word of Lemma W (stated existentially); "Λ_g is elementary" is not stated, it is the explicit product. Status partial for that reason.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `1ef7dd3`):** `n58_theorem24` adds that Λ_g equals an explicit elementary product (`n58_LamE`) for Im x > 0, the missing clause "Λ_g is elementary". Status proved; matches.

## v34 Proposition E′

- **Lean:** `MockTheta.N54.n54_y_propE`; `lean/MockTheta/N54YPropE.lean`; status proved.
- **Statement:** line-independence of J(v; w̃), holomorphy of the common value on the open set where a line through 0 is admissible, its identification with the first row of W, and meromorphy of every entry of W.
- **Scope:** meromorphy proved on the whole cut plane for all c₀ (Proposition M (iii) of v35), which contains the text's set; that the points of P are poles is not claimed (the text does not claim it either).
- **Verdict:** matches.

## v34 Proposition I

- **Lean:** `MockTheta.N54.n54_y_propI`; `lean/MockTheta/N54YT27.lean`; status proved.
- **Statement:** conj W(ρS̃Q)·W(Q)·𝐀_lat(Q) = 1 for Im x > 0 with both points admissible.
- **Scope:** off the poles of ν at both points and off the isolated c₀ where the product formula has a zero denominator; reduced to Theorem 27 of v35.
- **Verdict:** matches.

## v35 Theorem 27

- **Lean:** `MockTheta.N54.n54_y_thm27`; `lean/MockTheta/N54YT27.lean`; status proved.
- **Statement:** conj W(Q′)·W(Q)·𝐀_lat(Q) = 1 and W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′), Im x > 0.
- **Scope:** the text states an identity of meromorphic functions of (a, κ); Lean proves it at every point where both sides are given by the formulas (κ ∉ P at Q and Q′, nonzero product denominators), which determines the meromorphic identity.
- **Verdict:** matches.

## v35 Theorem Y′

- **Lean:** `MockTheta.N54.n54_y_thmYp`; `lean/MockTheta/N54YThmY.lean`; status proved.
- **Statement:** for κ + kx ∉ Σ(x) an admissible line for strip k exists, and Σ_{n≥k} zⁿq^{n(n+1)/2}(y;q)ₙ = ν(a)[J_k − w̃I𝔉 + w̃pTI𝔉], with 𝔉(z, y; q) for k = 0.
- **Scope:** off the poles of ν, and at a pole as the limit c → c₀; for k < 0 at a pole y = qʲ of the left side Lean compares its values ((0)⁻¹ = 0), not meromorphic functions. A faithful reading of the text away from those points.
- **Verdict:** matches.

## v37 Theorem 29

- **Lean:** `MockTheta.N54.n54_y_thm29_i` (i); `lean/MockTheta/N54YT29.lean`; status partial.
- **Statement:** (i): the word of Lemma W2 with n_k = ⌈A/C⌉, the modulus of ĝ·P is g·x, and 𝐉(ĝ·P) = Λ_ĝ𝐉(P)Ω_ĝ.
- **Scope:** at points where each P_j acted on by S is off the poles and zeros of ν (the text: for all (a, κ) as meromorphic functions); (ii), the continuation to D_g, is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `1ef7dd3`):** `n58_y_thm29_ii` adds (ii): for the same word, Ω_ĝ and Ω_ĝ⁻¹ continue meromorphically in (x, a, c₀) on D_g × ℂ × ℂ, with poles of Ω_ĝ⁻¹ only where some κ_j ∈ P(ξ_j), of Ω_ĝ only where some κ_j ∈ −P(ξ_j), and det Ω_ĝ = 1/Π_jE(P_j)ν(P_j)²; `n58_y_thm29` combines (i) and (ii). Status proved; matches.

## v40 Lemma L

- **Lean:** `MockTheta.N54.n54_d_lemmaL_whole`; `lean/MockTheta/N54DGp.lean`; status proved.
- **Statement:** ℓ = ½r^{1/12}(A₃, −rB₁)/(r²;r²)∞ satisfies ℓE = ℓ, ℓD₊ = 1, and is the only such row.
- **Scope:** M of v39 §1 with the state integral of v12; proved as in v41 (Corollary of Theorem 31), with Proposition G′ (i), (iii) from Theorem C of v12 and Lemma W of v30.
- **Verdict:** matches.

## v41 Proposition G′

- **Lean:** `MockTheta.N54.n54_d_propGp_whole` (i, iii and v); `lean/MockTheta/N54DGp.lean`; status partial.
- **Statement:** (i) M·D̂_±′ = λ_±D̂_± and m_±M = λ_±m_±′; (iii) λ₊λ₊′ = 1, λ₋λ₋′ = −1; (v) w = ½(μ₊D̂₊ + μ₋D̂₋).
- **Scope:** (v) for every w ∈ ℂ²; (ii) and (iv) need the law w = N + M·w′ (Theorem Y′ of v35 at the fixed point) and are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `1ef7dd3`):** `n58_gp_ii` (ii) and `n58_gp_iv` (iv) are added, with the law w = N + M·w′; `n58_gp_propGp_whole` combines all five parts. Status proved; matches.

## v43 Proposition J

- **Lean:** `MockTheta.N54.n54_d_propJ`; `lean/MockTheta/N54DJ.lean`; status proved.
- **Statement:** e^{πiu_k²/2}I(u_k)/c = Σ_{n≥0}(−1)ⁿiⁿp^{n²/2+n−kn/2}/(p²;p²)_n·G((−1)ⁿiᵏ; q).
- **Scope:** as in the text (HasSum); any admissible δ.
- **Verdict:** matches.

## v56 Corollary E

- **Lean:** `MockTheta.N55.n55_corollaryE`; `lean/MockTheta/N55ACorEF.lean`; status proved.
- **Statement:** the formula for μ(c − ½) at every c, and the formula for J(a₁/b; w̃) with S.
- **Scope:** Im x < 0, the conditions on η, c₀ of Theorem 38; "where the denominators do not vanish" as explicit hypotheses N_Q(1/z₁), C″(a₁), N_Q(−1/z), C″(a + ½) ≠ 0.
- **Verdict:** matches.

## v56 Corollary F

- **Lean:** `MockTheta.N55.n55_corollaryF`; `lean/MockTheta/N55ACorEF.lean`; status proved.
- **Statement:** C″(a)I((a−1)/b) + C″(a−1)I(a/b) = b·N_Q(1/z)[C″(a)C″(a−1)γ(a − 3/2) + C″(a)E″(a−1) + C″(a−1)E″(a)].
- **Scope:** Im x < 0, every a.
- **Verdict:** matches.

## v58 Lemma P11

- **Lean:** `MockTheta.N55.n55b_lemmaP11_ii` (ii); `lean/MockTheta/N55BLemmaP11.lean`; status partial.
- **Statement:** only (ii): N₂(u) = c(u)·N₂(−1/u).
- **Scope:** N₂ is the integral of (i), taken as the definition; (i) (the identification with the period integral of v57) and (iii) (McIntosh's K(α)) are not covered.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_lemmaP11` proves all three parts with the period integral N₂ = k₂∫₀^{i∞}g₂(w)(w + u)^{−1/2}dw: (i) its identification with the cosh integral, (ii), (iii) McIntosh's K(α). Status proved; matches.

## v66 Lemma P23

- **Lean:** `MockTheta.N55.n55b_lemmaP23`; `lean/MockTheta/N55BLemmaP23.lean`; status proved.
- **Statement:** (a), (b) the two shift relations of K, (c) the vanishing of d.
- **Scope:** for all w; (a), (b) through K = ¼[h(w − ¼; u/2) + h(w + ¼; u/2)] and Mordell's h; (c) with another theta factor than the text's t(w).
- **Verdict:** matches.

## v66 Lemma P24

- **Lean:** `MockTheta.N55.n55b_lemmaP24`; `lean/MockTheta/N55BLemmaP24.lean`; status proved.
- **Statement:** (i)–(iii) the shift relations of a(v), (iv) the three residues.
- **Scope:** the relations off the poles ½ + ℤ + ℤs; residues as limits of (v − v₀)a(v).
- **Verdict:** matches.

## v66 Theorem 51

- **Lean:** `MockTheta.N55.n55b_theorem51`; `lean/MockTheta/N55BPropM2.lean`; status proved.
- **Statement:** R^{−1/8}𝔪(−R) + c(u)P^{−1/8}𝔪(−P) = N₂(u).
- **Scope:** N₂ is the integral of Lemma P11 (i), as the text's notation section takes it; the period integral k₂Π₂ is not formalised.
- **Verdict:** matches.

## v70 Lemma P33

- **Lean:** `MockTheta.N57.n57_lemmaP33`; `lean/MockTheta/N57AP33.lean`; status proved.
- **Statement:** α·L(r, α) as the integral, |αL| ≤ C_r, αL → C_r as |α| → ∞ in Re α > 0, r = 1/5, 2/5.
- **Scope:** as in the text; the general form covers r ∈ (1/6, 5/6).
- **Verdict:** matches.

## v72 Proposition L

- **Lean:** `MockTheta.N55.n55b_propositionL`; `lean/MockTheta/N55BPropL.lean`; status proved.
- **Statement:** q^{−1/8}𝔪(q) + (−iτ)^{−1/2}X^{−1/4}𝔐(X) = ½∫_ℝ e^{πiτy²}/cosh(πy) dy.
- **Scope:** as in the text; proved as in v73.
- **Verdict:** matches.

## v74 Lemma P42

- **Lean:** `MockTheta.N55.n55c_lemmaP42`; `lean/MockTheta/N55CP42.lean`; status proved.
- **Statement:** Li₂(−w)/(2ε) ≤ −log(−Pw;P²)∞ ≤ Li₂(−w)/(2ε) + (ε/2)w/(1 + w).
- **Scope:** w ≥ 0 (w = 0 included); Li₂(−w) as the real part of the principal dilogarithm.
- **Verdict:** matches.

## v86 Observation M5

- **Lean:** `MockTheta.N55.n55_obsM5`; `lean/MockTheta/N55AObsM5.lean`; status proved.
- **Statement:** Ĝ⁽¹⁾(x + 1) = Ĝ⁽²⁾(x), Ĝ⁽²⁾(x + 1) = Ĝ⁽¹⁾(x), Ĝ⁽³⁾(x + 1) = Ĝ⁽³⁾(x) for all z.
- **Scope:** in the variable s = Q^{1/4} with x → x + 1 as s ↦ −is; "all z" off the poles of the six functions. The observation is labelled proved given v90 Theorem 92; Lean proves it directly.
- **Verdict:** matches.

## v88 Lemma P60

- **Lean:** `MockTheta.N55.n55e_lemmaP60`; `lean/MockTheta/N55EP60.lean`; status proved.
- **Statement:** u holomorphic on ℂ ∖ {0} with u(z) − (z/Q)u(z/Q) − E(z/Q²)u(z/Q²) = γ forces γ = 0, u = 0.
- **Scope:** as in the text (E = 0 allowed); proved by extending u to an entire function and comparing Taylor coefficients.
- **Verdict:** matches.

## v91 Lemma P67

- **Lean:** `MockTheta.N55.n55e_lemmaP67`; `lean/MockTheta/N55EP67.lean`; status proved.
- **Statement:** D(α, a) holomorphic off α + a ∈ ½ + ℤ + xℤ, elliptic in α, of period 1 in a, with L_E·D = 0, vanishes.
- **Scope:** every E (the hypothesis −E ∉ Q^ℤ is not needed); the last step by Liouville instead of Laurent coefficients.
- **Verdict:** matches.

## v91 Proposition W

- **Lean:** `MockTheta.N55.n55e_propositionW`; `lean/MockTheta/N55EW.lean`; status proved.
- **Statement:** the solution space is 2-dimensional, its elements are summable, U = Σr_k/(z − z_k) with Σr_k = 0 has simple poles on CQ^ℤ only and solves L_E·U = 0, and a nonzero such U exists.
- **Scope:** −E ∉ Q^ℤ not used; meromorphy as holomorphy off the spiral plus the local form at each z_j.
- **Verdict:** matches.

## v94 Lemma P72

- **Lean:** `MockTheta.N55.n55e_lemmaP72_ii` (ii); `MockTheta.N55.n55e_lemmaP72_i` (i); `MockTheta.N55.n55e_lemmaP72`; `lean/MockTheta/N55EP72.lean`; status proved.
- **Statement:** (i) h continues to an entire M-periodic function equal to its Fourier series, with c_m = O(e^{−Km}) for every K; (ii) under the bound on k, h = 0.
- **Scope:** the holomorphy of h on the upper half-plane follows from that of k and is not assumed; the bound in (i) for all m ∈ ℤ.
- **Verdict:** matches.

## v97 Lemma P76

- **Lean:** `MockTheta.N55.n55d_lemmaP76`; `lean/MockTheta/N55DP76.lean`; status proved.
- **Statement:** uniform convergence of 𝒢(−qʲ; q) on q = ρξ, 0 < ρ < 1, and the limit 𝒢(−ξʲ; ξ) as ρ → 1.
- **Scope:** every j ≥ 0 (the text: j ∈ {0, 1}); the whole open segment, with a geometric majorant; block estimates in place of the text's bound.
- **Verdict:** matches.

## v98 Lemma P78

- **Lean:** `MockTheta.N55.n55d_lemmaP78` (the vanishing order and the tail bound); `lean/MockTheta/N55DP76.lean`; status partial.
- **Statement:** t_n vanishes at ξ to order ⌊n/k⌋, and the tail Σ_{n≥Mk}|t_n(rξ)| is O((1 − r)^M).
- **Scope:** every j ≥ 0; the identification with the formal power series Σ_n t_n(ξe^{2πiw}) (the "consequently") is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n69_c_lemmaP78` adds the "Consequently": the Taylor series of t_n(ξe^{2πiw}) is divisible by w^{⌊n/k⌋}, the coefficients of the formal series are finite sums, and 𝒢 − Σ_{m<M}c_mw^m = O(|w|^M) along w = is. Status proved; matches.

## v111 Lemma P92

- **Lean:** `MockTheta.N55.n55e_lemmaP92_i` (i); `MockTheta.N55.n55e_lemmaP92_ii` (ii); `lean/MockTheta/N55EP92.lean`; status partial.
- **Statement:** (i) the functional equation (as the pair of equations of the even and odd parts) and the ℤ[Q^{±1}]-span statement; (ii) the determinant −2εQ^{−1/4}.
- **Scope:** formal, in K⸨X⸩ with Q = X; in (ii) the quarter power is any t with t⁴ = Q in an extension field and ε arbitrary; (iii), (iv) not covered.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_lemmaP92_iii_iv` adds (iii) and (iv) (the special points, ℛ/pref = 𝔈ω̃(Ỹ) + 𝔒ω̃(−Ỹ), the inversion with the determinant of (ii), and the identifications with 𝔲_±, 𝔴_±, 𝔳_±; the last under a geometric bound on the lattice values); `n60_lemmaP92` combines (i)–(iv). Status proved; matches.

## v114 Lemma P95

- **Lean:** `MockTheta.N55.n55e_lemmaP95_ii` (ii); `lean/MockTheta/N55EP95.lean`; status partial.
- **Statement:** only (ii): the four values ℱ̃(1), ℱ̃(1/p), ℱ̃(p), ℱ̃(−1/p).
- **Scope:** formal in K⸨X⸩, characteristic ≠ 2; (i), (iii), (iv) not covered.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_lemmaP95_iv` adds (iv) as formal power series in p, with G′ written out. (i), (iii) still not formalised; matches the stated parts.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n65e_lemmaP95_i` (i) and `n65e_lemmaP95_iii` (iii) analytically for 0 < |p| < 1; the uniqueness in (iii) for solutions holomorphic off a countable closed p²-invariant set Z (the text: poles on finitely many orbits), decaying on the circles |y| = R|p|^{−2n}; `n65e_lemmaP95` combines (i)–(iv), with the value at −1/p also analytically. Status proved; matches.

## v166 Lemma P160

- **Lean:** `MockTheta.N55.n55d_lemmaP160_a` (a); `MockTheta.N55.n55d_lemmaP160_b` (b); `MockTheta.N57.n57b_lemmaP160c` (c); `lean/MockTheta/N55DP160.lean`, `lean/MockTheta/N55DP160b.lean`, `lean/MockTheta/N57BP160.lean`; status proved.
- **Statement:** (a) the identity for G and |G| ≤ 9/t; (b) the bound for τ^{(J)} and |(−q;q)_J| ≤ 2^J J! t^{⌈J/2⌉}; (c) |T_n(e)| ≤ (4/t)e^{h(nt)/t}, h ≤ π²/60 with equality at e^{−2u} = 1/φ, h ≤ π²/24 − u².
- **Scope:** (a) for every |q| < 1; (c) for e = 2k, k ≥ 0 (the text's e even), the bound h ≤ π²/60 on u ≥ 0 where Li₂(e^{−2u}) is the series.
- **Verdict:** matches.

## v167 Lemma P161

- **Lean:** `MockTheta.N57.n57b_lemmaP161`; `lean/MockTheta/N57BP161.lean`; status proved.
- **Statement:** (a)–(e) of §0 item 1: T_n in terms of a_n, x_n, f₀, f₁ as sums; the two-sided bound on a_n; a_{2p+1}/a_{2p}; h′, h″ ≤ −2, h(u\*) = π²/60, h ≤ π²/60 − (u − u\*)²; the tail bound.
- **Scope:** e = 2k with k ∈ ℤ; (b) for all n ≥ 0; (e) for every finite set and for the sum.
- **Verdict:** matches.

## v168 Lemma P162

- **Lean:** `MockTheta.N55.n55d_lemmaP162_abc` (a and b and c); `MockTheta.N57.n57c_lemmaP162d` (d); `lean/MockTheta/N55DP162.lean`, `lean/MockTheta/N57CP162d.lean`; status partial.
- **Statement:** (a)–(c) and (d) of the text.
- **Scope:** (a) with C₀ = 2^N e^{2^N N²}, larger than the text's 2^N e^{2K/N} = 2^N e^{2^N N} (a weaker constant, enough for every use); the bound for G for t ≤ 1; (d) for t ≤ 1 (the text: t ≤ ½), the maximum of h_N as h_N ≤ π²/(15N²) − (u − u_N)².
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n69_c_lemmaP162` proves (a)–(d) with the text's constant C₀ = 2^Ne^{2K/N} under Nt ≤ 1 (the earlier tag had a larger constant). Status proved; matches.

## v169 Theorem 163

- **Lean:** `MockTheta.N55.n55c_theorem163_bounds` (the bounds for ψ_d); `MockTheta.N57.n57d_theorem163_limit` (the limit of 𝔉_C/ψ_d); `MockTheta.N57.n57d_theorem163`; `lean/MockTheta/N55CT163.lean`, `lean/MockTheta/N57DT163.lean`; status proved.
- **Statement:** c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)e^{π²/(60t)}, 𝔉_C(d, e)/ψ_d → 2φ/√5, t·log 𝔉_C → π²/60.
- **Scope:** every real d > 0, e ≥ 0 (the text: odd d, even e); the bounds for all 0 < t ≤ 1; 𝔉_C as the iterated sum, shown equal to the double sum.
- **Verdict:** matches.

## v174 Lemma P168

- **Lean:** `MockTheta.N55.n55c_lemmaP168`; `lean/MockTheta/N55CP168.lean`; status proved.
- **Statement:** an increasing D with D(0) = 0, D(U) > 0, D(U) ≥ U log(1/U), H_even ≤ π²/15 − D(U), and H_even < π²/15 off (0, log φ).
- **Scope:** a, b real with a ≥ 1, b ≥ −1 (the text: integers, the cases b ≥ 0 and b = −1); D = A(U) + U²/4 − U log φ in place of the text's integral; the strict inequality for all (U, V) ≠ (0, log φ) (stronger than the text's U = 0). The consequence κ_term = 1/60 is not formalised (not part of the lemma).
- **Verdict:** matches.

## v176 Lemma P170

- **Lean:** `MockTheta.N57.n57_lemmaP170_ad` (a and d); `lean/MockTheta/N57AP170.lean`; status partial.
- **Statement:** (a) P(s) analytic on Re s > −1; (d) ½∫ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r).
- **Scope:** q = e^{−t}, principal power; (b), (c) not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_lemmaP170_bc` adds (b), with C depending on θ₁ only, and (c), as a logarithm L with e^L = P and |L − s log 2| ≤ Ct; `n60_lemmaP170` combines (a)–(d). Status proved; matches.

## v177 Lemma P171

- **Lean:** `MockTheta.N57.n57_lemmaP171_a` (a); `lean/MockTheta/N57AP171.lean`; status partial.
- **Statement:** only (a): no pole of P_r with |Im k| < π/(N²t).
- **Scope:** odd N, every r ≥ 0; as non-vanishing of the denominator and analyticity on the strip; (b), (c) not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_lemmaP171_bc` adds (b) for t ≤ 1 and r < N, and (c); `n60_lemmaP171` combines (a)–(c). Status proved; matches.

## v180 Lemma P174

- **Lean:** `MockTheta.N55.n55d_lemmaP174_b` (b); `MockTheta.N55.n55d_lemmaP174_bc` (b and c); `MockTheta.N57.n57c_lemmaP174a` (a); `lean/MockTheta/N55DP195.lean`, `lean/MockTheta/N57CP174a.lean`; status partial.
- **Statement:** (a) |(−q)_g| ≤ Ct^{−1/2}exp(−A(Ntg)/(N²t)); (b) |(−q)_g| ≤ C t^{⌊(g+M)/N⌋} and (−ζ;ζ)_g = 0 exactly for g ≥ M; (c) the weighted tail bound.
- **Scope:** (b) for every t > 0 with the explicit C = 2^g g^{⌊(g+M)/N⌋}; (c) proved without (a); (a) with C depending on ζ.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n69_c_lemmaP174` combines (a), (b), (c). Status proved; matches.

## v184 Lemma P178

- **Lean:** `MockTheta.N55.n55c_lemmaP178`; `lean/MockTheta/N55CP179.lean`; status proved.
- **Statement:** (i) the mirror map from odd to even saddles and back, (ii) H♭ = H, (iii) G² = 16G♭², and the relations of (iv).
- **Scope:** principal branches; the common factor √μ₁√μ₂ as a parameter S; (iii) derived from (iv) (Lemma P179 (d)).
- **Verdict:** matches.

## v185 Lemma P179

- **Lean:** `MockTheta.N55.n55c_lemmaP179`; `lean/MockTheta/N55CP179.lean`; status proved.
- **Statement:** (a) ρ′ = 1 − ρ; (b) the mirror saddle with (m′, n′); (c) λ − λ♭ = −πiK; (d) G = 4(−1)^{ρ₁+ρ₂}G♭, and the case ρ = (1, 1).
- **Scope:** principal Li₂, Log, √; S for √μ₁√μ₂; K ∈ ℤ not restated (2m, 2n are integers).
- **Verdict:** matches.

## v185 Lemma P180

- **Lean:** `MockTheta.N55.n55c_lemmaP180a` (a); `lean/MockTheta/N55CP180.lean`; status partial.
- **Statement:** only (a): T_σ(−1 − n₁, −1 − n₂) = (−1)^{ρ₁+ρ₂}q^K·(the summand of Ω♭_σ).
- **Scope:** an identity of summands in any field with q ≠ 0, for all integers a, b, c, odd d, e; the sums N_σ, Ω♭_σ, their finiteness at roots of odd order, and (b) are not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n69_d_lemmaP180` adds the sums N_σ = (−1)^{ρ₁+ρ₂}q^KΩ♭_σ, the finite sums at roots of odd order, and (b), 4Xe^{λ♭X}G♭Ω♭_σ(η) = Xe^{λX}GN_σ(η). Status proved; matches.

## v189 Corollary 49

- **Lean:** `MockTheta.N55.n55_corollary49`; `lean/MockTheta/N55ACor49.lean`; status proved.
- **Statement:** 𝒪(−e^{−t}) = 2·3^{−1/4}cos(V/(2t) + π/4) + O(t) and 𝒪(e^{−t}) = (2/√5)^{1/2}e^{π²/(20t)}(1 + O(t)).
- **Scope:** the O(t) explicit, for 0 < t ≤ 1/20 and 0 < t ≤ 1/2.
- **Verdict:** matches.

## v191 Lemma P195

- **Lean:** `MockTheta.N55.n55d_lemmaP195`; `lean/MockTheta/N55DP195.lean`; status proved.
- **Statement:** Σ_{g≥G}e^{−tg}|(−q)_g| ≤ C t^{G/N−1/2}.
- **Scope:** convergence included; proved by block estimates, not through Lemma P174 (a).
- **Verdict:** matches.

## v191 Lemma P196

- **Lean:** `MockTheta.N55.n55d_lemmaP196`; `lean/MockTheta/N55DP196.lean`; status proved.
- **Statement:** |a_m(ζe^{−t})| ≤ C·1.3^{−⌊m/N⌋} for odd N, 0 < t ≤ t₀.
- **Scope:** as in the text; the proof gives the ratio 4/7.
- **Verdict:** matches.

## v192 Corollary 52

- **Lean:** `MockTheta.N55.n55_corollary52` (a and b, given Theorem 201 for J = 1); `lean/MockTheta/N55ACor52.lean`; status partial.
- **Statement:** (a) limsup log|c(n)|/√n = √V, written out; (b) the sign of (−1)ⁿc(n) follows cos(√(Vn) + π/4) where |cos| ≥ δ, and changes infinitely often; given Theorem 201 for J = 1.
- **Scope:** Theorem 201 (J = 1) is a hypothesis, as the label says; the "frequency √V/(2π)" is the sign statement.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n60_corollary52` proves (a), (b) without the hypothesis, through `n60_theorem201` (Theorem 201 for J = 1). Status proved; matches.

## v204 Observation M82

- **Lean:** `MockTheta.N55.n55_obsM82`; `lean/MockTheta/N55ACor72.lean`; status proved.
- **Statement:** Φ_{a,b}(−1/τ) = (e(B(a, b))/√(4pp′))Σ_{a′}Φ_{a′,a}(τ).
- **Scope:** the same theorem as v209 Corollary 72 (a): every k, integer α, odd β (the text: verified for k = 1, 2, 3).
- **Verdict:** matches.

## v209 Corollary 72

- **Lean:** `MockTheta.N55.n55_corollary72_a` (a); `MockTheta.N55.n55_corollary72_b` (b, without the non-vanishing of u for k ≤ 5); `lean/MockTheta/N55ACor72.lean`, `lean/MockTheta/N55ACor72b.lean`; status partial.
- **Statement:** (a) the law of M82; (b) block I ∩ block II = 0, and u_{α,β}(−1/τ) in the span of block I forces u_{α,β} = 0.
- **Scope:** every k ≥ 0, every integer α (the text: α even); the numerical non-vanishing of the u_{α,β} for k ≤ 5 is not formalised (status partial for it).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `085e0d0`–`d9ece1d`):** `n64_corollary72_b` adds the non-vanishing of every u_{α,β} for k ≤ 5 (by 140 kernel-checked nonzero Fourier coefficients), the last sentence of (b); `n64_corollary72` combines (a), (b). Status proved; matches.

## v252 Theorem 280

- **Lean:** `MockTheta.N53.n53_vc_theorem280_12` (1 and 2); `MockTheta.N53.n53_vc_theorem280_3` (3, the (L1) inequality); `lean/MockTheta/N53V280B.lean`; status partial.
- **Statement:** (1), (2) the bounds for D and R on the five pieces; of (3) the (L1) inequality for 0 ≤ τ ≤ Vol/1800 on C′ and ε(a) ≥ Vol/1801.
- **Scope:** the bound 29 is proved as 25 on C₃, C₄, C₅; the conclusion of (3), that v22 Theorem 13 (b) holds on 0 ≤ arg x ≤ ε(a), is not formalised (13 (b) is not in Lean).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n68_g_thm280_3`, `n68_g_thm280` prove (3): the (L1) inequality −D + τR ≤ −(1/72)Vol·min(d², d) for 0 ≤ τ ≤ Vol/1800, ε(a) ≥ Vol(a)/1801, and v22 Theorem 13 (b) uniformly on 0 ≤ arg x ≤ ε(a). Status proved; matches.

## v254 Theorem 283

- **Lean:** `MockTheta.N56.n56_thm283`; `lean/MockTheta/N56T283.lean`; status proved.
- **Statement:** S_X = Π(1 + O(1/X)) + E with |E| ≤ 3/(2√2 sin πa) + O(X^{1/2}e^{−Vol·X/2π}), and (1/X)log|S_X| → Vol/2π along odd X.
- **Scope:** written as one bound for odd X ≥ X₀; principal roots.
- **Verdict:** matches.

## v255 Theorem 284

- **Lean:** `MockTheta.N53.n53_t284_one` (1); `MockTheta.N53.n53_t284_three_four` (3 and 4, given 2); `lean/MockTheta/N53T284.lean`, `lean/MockTheta/N53T284B.lean`; status partial.
- **Statement:** (1) the two exact decompositions and the bound on E_J′; (3), (4) given the estimates of (2) as hypotheses.
- **Scope:** (1) for every odd X ≥ 1 (the text: X ≥ 3); (2) (from v252 Theorem 279 (2), not in Lean) is a hypothesis of (3), (4).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n63_c_t284_two` proves (2) for every X ≥ 1 (Cases A–D of v252 Theorem 279 near the ends, the uniform v22 Theorem 13 (a) and Lemma P351 in the middle); `n63_c_t284` combines (1)–(4) with one absolute C₀. Status proved; matches.

## v257 Theorem 286

- **Lean:** `MockTheta.N53.n53_h286_1` (1); `lean/MockTheta/N53H286C.lean`; status partial.
- **Statement:** only (1): H(θ, c; τ) → 1/(1 − 2e^{iθ}) in 𝒯_K for θ_c < |θ| ≤ π.
- **Scope:** every c ∈ ℂ, K ≥ 0; (2), (3) not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `f7ce832`):** `n59_h286_2` adds (2), H = 1/(1 − 2e^{iθ}) + 𝔖(1 + o(1)) + o(1) for |θ| < π, and `n59_h286_3` (3): H = 𝔖(1 + o(1)) with |H| → ∞ for |θ| < θ_c, and C₁|τ|^{−1/2} ≤ |H − 1/(1 − 2e^{iθ})| ≤ C₂|τ|^{−1/2} with no limit at |θ| = θ_c; `n59_h286` combines (1)–(3). Status proved; matches.

## v257 Theorem 287

- **Lean:** `MockTheta.N53.n53_h287`; `lean/MockTheta/N53H287.lean`; status proved.
- **Statement:** F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X) and the formula of the limit, θ_c < |θ|.
- **Scope:** as in the text.
- **Verdict:** matches.

## v258 Lemma P351

- **Lean:** `MockTheta.N53.n53_lemmaP351_one` (1); `MockTheta.N53.n53_lemmaP351_three` (3 given 2); `MockTheta.N56.n56_lemmaP351_two` (2); `MockTheta.N56.n56_lemmaP351`; `lean/MockTheta/N53L5.lean`, `lean/MockTheta/N53L6.lean`, `lean/MockTheta/N56U3.lean`; status proved.
- **Statement:** (1), (2), (3) with one C_K for a in a compact K ⊂ (0, 1) and real 0 < x ≤ x_K.
- **Scope:** K as a closed interval [a₁, a₂] (equivalent); the constants independent of δ ∈ (0, π/2).
- **Verdict:** matches.

## v258 Theorem 288

- **Lean:** `MockTheta.N56.n56_thm288`; `lean/MockTheta/N56T288.lean`; status proved.
- **Statement:** m_K, X₀(K) and, for odd X ≥ X₀ and a ∈ K, c_X(a) = −I((a−1)/b)(1 + ρ) with the chain of bounds ending < 1; c_X ≠ 0, I((a−1)/b) ≠ 0.
- **Scope:** K a closed interval; one X₀ for all δ; oddness of X not used.
- **Verdict:** matches.

## v260 Theorem 292

- **Lean:** `MockTheta.N56.n56_thm292`; `lean/MockTheta/N56T292.lean`; status proved.
- **Statement:** |F_k − 𝒲_{[h]}(T₀; p₀)Π(z; h/k)| ≤ C(h/k)|Π| for even k ≥ k₀ prime to h and a ∈ K.
- **Scope:** K a closed interval; constants depending on h, a₁, a₂.
- **Verdict:** matches.

## v30 Proposition Q

- **Lean:** `MockTheta.N58.n58_propQ_i` (i); `lean/MockTheta/N58QShift.lean`; status partial.
- **Statement:** only (i): L·𝒥 = 1, L·𝒾₀ = L·𝒾₁ = 0, 𝐒(a + x, x) = 𝐒(a, x)·𝐀(z), 𝒥(a) − 𝒥(a + 1) = 𝒾₀(a) and the recursion of the 𝒾 under a → a + 1 (𝐒(a + 1) = 𝐂·𝐒(a)), on the whole cut plane.
- **Scope:** every a ∈ ℂ, x ∈ ℂ ∖ (−∞, 0]; (ii) and (iii) not covered.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_b_propQ_whole` adds (i): L·𝒥 = 1, L·𝒾₀ = L·𝒾₁ = 0, the shift of 𝐒, and the recursions in a → a + 1. Status proved; matches.

## v31 Proposition U

- **Lean:** `MockTheta.N58.n58_propU`; `lean/MockTheta/N58UPropU.lean`; status proved.
- **Statement:** for Im x < 0 an entire y with L·y = 1 and y(a) − y(a + 1) = 𝒾₀(a) is 𝒥(·; x).
- **Scope:** as in the text.
- **Verdict:** matches.

## v33 Proposition T

- **Lean:** `MockTheta.N58.n58_propT_order0` (order 0); `MockTheta.N58.n58_propT_series` (all orders for |z| < ½); `lean/MockTheta/N58TProp.lean`; status partial.
- **Statement:** at order 0, (1 − 2z)Ω₁₂(a, 0) = 1 − Ω₂₂ − Ω₃₂ (and the third column) for every a, with F(z; q) → 1/(1 − 2z) for |z| < ½; the existence of the boundary Taylor series and the two identities of formal power series for |z| < ½.
- **Scope:** Ω is any jointly holomorphic continuation of Ω_γ to ℂ ∖ (−∞, −½] (Theorems 22, 23); the extension of the series identities from |z| < ½ to all z ≠ ½ (by meromorphy in a) is not formalised, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `7fad98d`–`d7accc9`):** `n62_t_propT` extends the series identities from |z| < ½ to every a with z ≠ ½ (the coefficients c_k continued holomorphically to z ≠ ½, c₀ = 1/(1 − 2z)). Status proved; matches.

## v33 Theorem 25

- **Lean:** `MockTheta.N58.n58_theorem25`; `lean/MockTheta/N58BThm25.lean`; status proved.
- **Statement:** (i) no holomorphic continuation of 𝐒 across x₁ < 0 (of 𝐒ᶜ across x₁ > 0) from either side; (ii) none of Ω_γ across x₁ < −½; (iii) none of Ω₋₁ across any real x₁ ≠ 0.
- **Scope:** U any open set containing x₁ (the text: a disc not containing 0), which is a stronger statement.
- **Verdict:** matches.

## v37 Lemma C

- **Lean:** `MockTheta.N58.n58_lemmaC`; `lean/MockTheta/N58CLemmaC.lean`; status proved.
- **Statement:** (C1) Ω_g(a + x, x) = 𝐀(z)⁻¹Ω_g(a, x)𝐌_D(z_g, q_g), (C2) Ω_g(a + 1, x) = Ω_g(a, x)𝐌_{−C}(z_g, q_g), for Cx + D ∉ (−∞, 0].
- **Scope:** for any word of Σ_m and Tⁿ for g whose steps satisfy the positivity of Lemma W (the text: its word).
- **Verdict:** matches.

## v37 Theorem 30

- **Lean:** `MockTheta.N58.n58_theorem30`; `lean/MockTheta/N58CThm30.lean`; status proved.
- **Statement:** U open and connected with the stated description; (i) Ω_{g₁g₂} = Ω_{g₂}·Ω_{g₁}(g₂·P) on U; (ii) Λ_{g₁g₂} = Λ_{g₁}(g₂·P)Λ_{g₂} for Im x > 0; and the independence of the word on connected open sets meeting the lower half-plane.
- **Scope:** words with the positivity of Lemma W; "connected" as preconnected and open.
- **Verdict:** matches.

## v39 Proposition S

- **Lean:** `MockTheta.N61.n61_s_whole`; `lean/MockTheta/N61S.lean`; status proved.
- **Statement:** (i) E = M·M′ has trace 0, determinant −1, E² = 1, eigenvectors D̂₊ (+1), D̂₋ (−1); (ii) D₊ = M·D₊′, D₊ ≠ 0 spans the (+1)-eigenspace; (iii) (1 − E)·w = N + M·N′, which is a (−1)-eigenvector, and w − ½(N + M·N′) is a (+1)-eigenvector; (iv) w = w_c + f·D₊ with w_c = ¾N + ¼E·N + ½M·N′ and f(−1/τ) = f(τ).
- **Scope:** M as in v39 §1 (`n54_d_M`), the law w = N + M·w′ from `n58_gp_*`; the text says "given Theorem 26", Lean proves it from Theorem C of v12 and Lemma W of v30 (as for v41 Proposition G′); f is an explicit quotient.
- **Verdict:** matches.

## v257 Corollary 119

- **Lean:** `MockTheta.N59.n59_c119_a` (a); `MockTheta.N59.n59_c119_b` (b); `MockTheta.N59.n59_c119_c` (c); `MockTheta.N59.n59_c119`; `lean/MockTheta/N59G.lean`; status proved.
- **Statement:** (a) for |θ| < θ_c: 𝒲(T; p) = 𝔖(θ, 2 − 2a; τ)(1 + o(1)), 𝒲(p²T; p)/𝒲(T; p) → 1/Y₊(θ), log|𝒲| = 2σ(θ)/(X²s) + ½log(1/s) + O(1) and |𝒲| → ∞; for θ_c < |θ| ≤ π both tend to 1/(1 − 2z^X). (b) F = iPe^{−πia}𝔖·(c_X(a) + o(1)) + O(1), and if c_X(a) ≠ 0 the growth of log|F| and no radial limit. (c) c_X(a) ≠ 0 for odd X ≥ X₁(a).
- **Scope:** X odd, a real; |𝒲| = (πX²ε)^{−1/2}e^{σ/(πX²ε)}e^{O(1)} written in s = 2πε; σ at |θ| (σ is even); P at x = 1/X (the text leaves x or 1/X open; the difference is in the o(1)); (c) is v258 Theorem 288 with K = {a}.
- **Verdict:** matches.

## v258 Corollary 120

- **Lean:** `MockTheta.N59.n59_c120`; `lean/MockTheta/N59I.lean`; status proved.
- **Statement:** for K = [a₁, a₂], odd X ≥ X₀, a ∈ K with |θ| < θ_c: F = Π(a, X)𝔖(θ, 2 − 2a; τ)(1 + ε_X(a) + o(1)) + O(1) with |ε_X(a)| ≤ C/X, C depending only on K; the growth of log|F|; no radial limit.
- **Scope:** K a closed interval; the o(1), O(1) for fixed X, a, as the text says.
- **Verdict:** matches.

## v16 Theorem 3

- **Lean:** `MockTheta.N62.n62_s_thm3` (with aₖ := Σ (−1)ⁿ[tᵏ]τₙ); `lean/MockTheta/N62SThm4.lean`; status partial.
- **Statement:** for every K, |P·J − Σ_{k<K}a_kt^k| ≤ C|t|^K on −150° ≤ arg t ≤ −30°, |t| ≤ 0.01, for the ψ₁\* and ψ₀\* integrals.
- **Scope:** the coefficients are a_k := Σ(−1)ⁿ[t^k]τₙ (v17's ã_k), not the a_k of Φ (v13); their equality (v17 Theorem 4, last line) is not formalised, hence partial; t₀ = 0.01.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_c_thm3` restates it with the coefficients of Φ from v13 §1 (`n67_c_phi`), and their identity with ã_k (`n67_a_thm4_whole`). Status proved; matches.

## v17 Corollary R

- **Lean:** `MockTheta.N62.n62_s_corR` (for |arg x| ≤ 60°); `lean/MockTheta/N62SThm4.lean`; status partial.
- **Statement:** |P·J − Σ_{n<N}(−1)ⁿτₙ(t)| ≤ C₂e^{−νN} for N|t| ≤ c₁ = 0.04, both versions.
- **Scope:** on the cone |arg x| ≤ 60° (the text: all t ∈ 𝕊), hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n66_corR` adds the bound on Re x > 0 (with the uniform bound of v15 Lemma 3′ there). Still partial: the rest of 𝕊 beyond Re x > 0 and |arg x| ≤ 60°; matches the stated parts.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_corR` proves it on the whole sector 𝕊. Status proved; matches.

## v17 Proposition 2

- **Lean:** `MockTheta.N62.n62_s_prop2_whole` (for Re x > 0 and N|t| ≤ 1); `lean/MockTheta/N62SThm4.lean`; status partial.
- **Statement:** the shift identity P·J = Σ_{n<N}(−1)ⁿτₙ + R_N with the integral form of R_N, both versions.
- **Scope:** for admissible Re x > 0 and N|t| ≤ 1 (the text: under (N − ½)|t|cos γ < π cos α, of which N|t| ≤ 1 is the "in particular"), hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_prop2_whole` proves the shift identity on the whole cut plane (|x| ≤ ¼, admissible δ, |α| ≤ 70°) under N|t| ≤ 1. Still partial: the text's weaker condition (N − ½)|t|cos γ < π cos α is not formalised (only its "in particular"); matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_a_prop2_whole` now takes the text's condition (N − ½)|t|cos γ < π cos α (`n69_a_cond`), with N|t| ≤ 1 as the "in particular"; both versions. Status proved; matches.

## v17 Theorem 4

- **Lean:** `MockTheta.N62.n62_s_thm4` (for |arg x| ≤ 60°); `lean/MockTheta/N62SThm4.lean`; status partial.
- **Statement:** |P·J − Σ_{k<K}ã_kt^k| ≤ A·K!(240|t|)^K on the cone, for all K, both versions, with ã_k = Σ(−1)ⁿ[t^k]τₙ.
- **Scope:** on |arg x| ≤ 60°; the identification ã_k = a_k with the coefficients of Φ ("Moreover …") is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n66_thm4` adds the bound on Re x > 0. Still partial (the rest of 𝕊, and ã_k = a_k); matches the stated parts.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_thm4_whole` proves the bound on the whole sector, with the coefficients of Φ from v13, and the "Moreover" a_k = Σ(−1)ⁿ[t^k]τₙ. Status proved; matches.

## v19 Theorem 8

- **Lean:** `MockTheta.N62.n62_thm8` (with P·J in place of the Borel sum); `lean/MockTheta/N62FThm.lean`; status partial.
- **Statement:** the four forward laws for ψ₁\*, ψ₀\*, f₁\*, f₀\* for 0 < arg x ≤ 10°, |x| ≤ x₁, with S = π²/3 − iCl₂(π/3), the dual functions W, pW₃, F_a, F_b and errors |e_j| ≤ C|x|.
- **Scope:** with P·J(1/(2b)) (resp. q^{1/2}P·J(b + 1/(2b))) in place of the Borel sum 𝒮[Φ₁]; that P·J is the Borel sum is v16 Theorem 3 with v17, so this is the statement up to that identification, hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n66_thm8` states the forward laws with the Borel sum along −i[0, ∞) of the Borel transform of Σã_kt^k (v17 Theorem 5 at θ₀ = −90°), in place of P·J. Status proved. One caveat: Lean's Φ₁ is the series with the coefficients ã_k of v17, and the identity ã_k = a_k with the coefficients of v13 (v17 Theorem 4, "Moreover") is not formalised; with Φ₁ defined as Σã_kt^k the statement is the text's (request below).
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_c_thm8` restates it with the Borel sum of Φ with the coefficients of v13; the caveat of the previous re-review is resolved.

## v21 Lemma R2′

- **Lean:** `MockTheta.N62.n62_o_lemmaR2b`; `lean/MockTheta/N62OR2.lean`; status proved.
- **Statement:** along x = 1/X + iε, ε → 0⁺, X odd: F_a(p) → −⅓, F_b(p) → ⅓, ψ(p)P_±(p) → 0, W(p) → ⅓, pW₃(p) → −⅓.
- **Scope:** every odd X ≥ 1.
- **Verdict:** matches.

## v21 Theorem 11

- **Lean:** `MockTheta.N62.n62_o_thm11`; `lean/MockTheta/N62OT11.lean`; status proved.
- **Statement:** the radial limits of ψ₁\*, ψ₀\* at q₀ = e^{2πi/X} are A/3, A₀/3, and equal the integral formulas.
- **Scope:** every odd X ≥ 1 (the text: X ≥ 5; v25 adds 1, 3).
- **Verdict:** matches.

## v21 Theorem 12

- **Lean:** `MockTheta.N62.n62_o_thm12`; `lean/MockTheta/N62OT11.lean`; status proved.
- **Statement:** A/3 and A₀/3 are ⅓·3^{−1/4}(X/2)^{1/2}e^{Cl·X/2π}e^{2πi/3−iπX/6}(1 + O(1/X)) (and e^{2πi/3} times it), X odd → ∞.
- **Scope:** the leading term as `n51_Lead`; O(1/X) as an explicit bound.
- **Verdict:** matches.

## v51 Corollary C

- **Lean:** `MockTheta.N60.n60_corollaryC` (finite identities); `lean/MockTheta/N60ACorC.lean`; status partial.
- **Statement:** D₁⁻¹e^{πin²/120}χ̂(n) = χ^{AB}(n) for all n, and (FB) as v(n) = (√15/2)𝒮χ^{AB}(n) for odd n.
- **Scope:** the rewriting of (2.1) as a period integral of g^{AB} (the display) is not formalised, hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n65b_corollaryC` adds the period-integral form of 𝐋(α) for Re α > 0. Status proved; matches.

## v51 Lemma P1

- **Lean:** `MockTheta.N60.n60_lemmaP1`; `lean/MockTheta/N60ALemmaP1.lean`; status proved.
- **Statement:** (i) the theta inversion for odd 120-periodic c; (ii) the law of ĝ under z → −1/z and z → z − 2; (iii) the bounds at the cusps 0 and −1.
- **Scope:** (iii) for |z| ≤ 1 in every sector, with δ ≤ π/2.
- **Verdict:** matches.

## v51 Lemma P3

- **Lean:** `MockTheta.N60.n60_lemmaP3`; `lean/MockTheta/N60ALemmaP3.lean`; status proved.
- **Statement:** (i) ½Θ̂(τ) = κ∫_{−τ}^{−τ+i∞}ĝ(z)(z + τ)^{−1/2}dz; (ii) Θ̂(τ) − c(τ)𝒮Θ̂(−1/τ) = 2P(τ), Im τ < 0.
- **Scope:** as in the text (Eichler integrals `eichlerQ`, `eichlerN`).
- **Verdict:** matches.

## v53 Proposition P7

- **Lean:** `MockTheta.N60.n60_propP7`; `lean/MockTheta/N60ALemmaP3.lean`; status proved.
- **Statement:** (i) the law below the axis and uniqueness; (ii) the law above the axis, the homogeneous difference and ∂/∂ū; (iii) k = 0 gives 0.
- **Scope:** the hypotheses (a), (b) as `EichlerHyp`; uniqueness and (iii) with ρ² = 1 stated as a hypothesis (the text's proof uses it too).
- **Verdict:** matches.

## v67 Lemma P27

- **Lean:** `MockTheta.N60.n60_lemmaP27`; `lean/MockTheta/N60BLemmaP27.lean`; status proved.
- **Statement:** |s₀(R)| ≤ e^{2/ε} and |(−R;R²)∞𝔪(−R)| ≤ (5/4)(1 − ϱ)^{−2}e^{(1+π²/12)/ε}.
- **Scope:** R ≠ 0; s₀ written as `n18_s0 (−R)` (the sign convention of `n18_s0`).
- **Verdict:** matches.

## v68 Theorem 56

- **Lean:** `MockTheta.N60.n60_theorem56`; `lean/MockTheta/N60ETheorem56.lean`; status proved.
- **Statement:** (i)–(iii): the homogeneous laws have only the zero solution of the given shapes, and the uniqueness consequences with an inhomogeneous term.
- **Scope:** the shapes as `n60e_Shape` (q^c times a power series in q, resp. q^{1/2}); 𝒮J₀ written out.
- **Verdict:** matches.

## v71 Lemma P34

- **Lean:** `MockTheta.N60.n60_lemmaP34`; `lean/MockTheta/N60BLemmaP34.lean`; status proved.
- **Statement:** existence of the maximum ξ\* and c ε^κe^{Φ\*/ε} ≤ T_{n\*} ≤ ΣT_n ≤ Cε^{−κ}e^{Φ\*/ε}.
- **Scope:** for every maximiser ξ\*; n\* = ⌊ξ\*/ε⌋; summability included.
- **Verdict:** matches.

## v95 Lemma P74

- **Lean:** `MockTheta.N60.n60_lemmaP74_i` (i); `MockTheta.N60.n60_lemmaP74_ii` (ii); `MockTheta.N60.n60_lemmaP74_iv` (iv); `MockTheta.N60.n60_lemmaP74_v` (v, without the eigenvalue equation); `MockTheta.N60.n60_lemmaP74` (i, ii, iv and v without the eigenvalue equation); `lean/MockTheta/N60FLemmaP74.lean`; status partial.
- **Statement:** (i), (ii), (iv), and of (v) the convergence, the shift, the decay and the coefficient bound.
- **Scope:** (iii) and the eigenvalue equation Δu = ¼u in (v) are not formalised; (ii) under the hypothesis Φ̂_{a,b} = Φ_{a,b}, as in the text.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `085e0d0`–`d9ece1d`):** `n64_lemmaP74_iii` adds (iii), the positive halves q^{11/60}𝒢(−1; q) and q^{59/60}𝒢(−q; q); `n64_lemmaP74` combines (i)–(iv) and (v) without the eigenvalue equation. Still partial (Δu = ¼u); matches the stated parts.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n65e_lemmaP74_v` adds the eigenvalue equation Δu_j = ¼u_j; `n65e_lemmaP74` combines (i)–(v). Status proved; matches.

## v99 Lemma P79

- **Lean:** `MockTheta.N60.n60_lemmaP79_i` (i); `MockTheta.N60.n60_lemmaP79_ii` (ii); `MockTheta.N60.n60_lemmaP79_iii` (iii); `MockTheta.N60.n60_lemmaP79`; `lean/MockTheta/N60FLemmaP79.lean`; status proved.
- **Statement:** (i), (ii), (iii) for every k and (α, β) ∈ 𝒜_k.
- **Scope:** 𝒜_k as odd α, β with 2k + 3 ∤ α; (iii) under Φ̂_{a,b} = Φ_{a,b}, as in the text; the coefficient bound as a count of frequencies.
- **Verdict:** matches.

## v102 Theorem 110

- **Lean:** `MockTheta.N60.n60_theorem110` (a and the first statement of b); `lean/MockTheta/N60GT110.lean`; status partial.
- **Statement:** (a) the integral formula for u_j, the meromorphy, the residues at Q^{n+1} (nonzero) and the order ≤ 2 at Q^i, i ≤ 0; of (b) the residues of Φ_p and the integral formula for the value of the rule.
- **Scope:** the two displayed identities of (b) and the equivalence (c) are not formalised, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n65d_theorem110` adds the two displayed identities of (b) and (c): the term-by-term formulas for R_{k,ℓ}, R^{(3)}_{k,ℓ}, the case k = 2 with uniform convergence of 𝒦_{2,ℓ} on the circle, the equivalence of Observation M11 (k = 2) with the value of the integral, and the residues Q^{−n(n+1)}(Q)ₙH_n(2, ℓ; 0; 1/Q). Status proved; matches.

## v191 Lemma P197

- **Lean:** `MockTheta.N60.n60_lemmaP197` (the limit, without the rate); `lean/MockTheta/N60CP197.lean`; status partial.
- **Statement:** V_e(ζe^{−t}) → V_e°(ζ) as t → 0⁺, N odd, e odd.
- **Scope:** e = k; without a rate (the text's statement in §0 item 3 has the limit; the rate O(t^{1/2}) of the proof is not stated), hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `085e0d0`–`d9ece1d`):** `n65c_lemmaP197_rate` adds the rate |V_e(ζe^{−t}) − V_e°(ζ)| ≤ Ct^{1/2} for 0 < t ≤ 1. Status proved; matches.

## v192 Lemma P199

- **Lean:** `MockTheta.N60.n60_lemmaP199` (a for three-piece contours, b, c for j = 0); `lean/MockTheta/N60DP199.lean`; status partial.
- **Statement:** (a) the Hankel integral equals 𝔅^{½}_j(A, n) for every complex A; (b) the segment integral is 𝔅^{½}_j(A₁, n) + O(e^{0.7422√(Vn)}); (c) 𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn).
- **Scope:** (a) for the three-piece contours `n60d_H` (the text: every admissible Hankel contour); (c) only for j = 0, without the Bessel form for general j, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n65d_lemmaP199` extends (a) to Hankel contours made of two horizontal rays and any piecewise C¹ path in the slit plane (the text: every admissible contour), and adds the Bessel form of (c) for every j with the K-Bessel term O(e^{−√(Vn)}). Still partial (contours without horizontal end rays); matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_e_lemmaP199` proves (a) for every Hankel contour (continuous, piecewise C¹ off a countable set, in the slit plane, ends going to −∞ below and above, integrable), (b), (c) for all j. Status proved; matches.

## v192 Theorem 201

- **Lean:** `MockTheta.N60.n60_theorem201` (the two asymptotic formulas); `lean/MockTheta/N60DThm201.lean`; status partial.
- **Statement:** for every J, c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J}b_j𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}e^{√(Vn)}); for J = 1 the cos form with O(n^{−1/2}).
- **Scope:** the two asymptotic formulas of §0 item 1; whatever else §0 item 1 states is not tagged (status partial).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_e_theorem201` adds the comparison with Conjecture 2: b_k = β_k, 𝔅^{½}_k − (A₁/n)^{(2k+1)/4}I_{k+1/2} = O(e^{−√(Vn)}), hence c(n) = C_J(n) + O(n^{−(J+1)/2}e^{√(Vn)}). Status proved; matches.

## v28 Theorem 19

- **Lean:** `MockTheta.N62.n62_u_thm19a` (a); `MockTheta.N62.n62_u_thm19b` (b); `MockTheta.N62.n62_u_thm19` (a and b); `lean/MockTheta/N62UThm19.lean`; status partial.
- **Statement:** (a) |ψ₁\*|, |ψ₀\*| = A|t|^{−1/2}e^{λ₁(ε)/|t|}(1 + o(1)) on the ray arg x = ε, 0 < ε ≤ 10°; (b) |f₁\*|, |f₀\*| = 2A|t|^{−1/2}e^{λ₂(ε)/|t|}(1 + o(1)), 0 < ε ≤ 2.5°.
- **Scope:** as limits of the quotients along the ray; the proof needs λ₂(2.5°) > 0, i.e. Cl₂(π/3) ≥ 1.009 (true: 1.0149; the margin is λ₂(2.5°) ≈ 0.009); (c) (no modular growth) is not formalised, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `bdfb751`–`2df0986`):** `n66_thm19c` adds the growth statement of (c): none of ψ₁\*, ψ₀\*, f₁\*, f₀\* satisfies |f(x)| ≤ Ce^{D·Im(−1/x)} on any sector 0 < arg x ≤ ε₀ near 0. The classification that follows ("so none of them is …") is not stated; still partial; matches the stated parts.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_c_thm19c` adds the classification of (c): none of the four functions lies in `n67_c_Mixed`, the class containing weakly holomorphic modular forms, mock modular forms in the sense of the Lemma of v28 §1, false theta functions and finite sums of products of these, of any weight and level, each defined by its expansion at the cusp 0 (the tag says so); `n67_c_thm19` combines (a)–(c). Partial only because the classes are defined through their behaviour at the cusp 0, which is what the argument of the text uses; matches.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`0ec8036`) `MockTheta.N77.n77_nn_thm19`: whole, with the classes as defined in the text. `n77_nn_Mixed` is generated by sums, products and equality on ℍ from (a) weakly holomorphic modular forms of real weight for a subgroup of finite index in SL₂(ℤ), with a multiplier of modulus 1, meromorphic at every cusp (`n77_nn_WHF`); (b) mock modular forms f = F − f⁻ with F a harmonic weak Maass form of real weight for a finite-index subgroup (Δ_k F = 0, the transformation law, linear exponential growth at every cusp) and f⁻ the non-holomorphic Eichler-type series with polynomially bounded coefficients; (c) false theta functions Σχ(n)n^ν e^{2πix(n+α)²/m} with χ bounded. These are honest definitions, not tailored to the proof, and a larger class only strengthens the non-membership. (a), (b) as before. Matches; whole.

## v204 Corollary 67

- **Lean:** `MockTheta.N64.n64_corollary67` (negative halves); `lean/MockTheta/N64BCor67.lean`; status partial.
- **Statement:** for the negative halves: Φ_{a,b} = e(B(a, b))u_{α,β}; the negative half of u_{(2k,β)} is −2·rule(F₂(k, ℓ)), that of u_{(0,β)} is rule(F₄(k, ℓ)), and for 2 ≤ r ≤ k, Φ̂ = Φ for u_{(2k+2−2r,β)} with negative half −2[rule(B²_r) − γ̃_{r−ℓ}].
- **Scope:** k = 1 separately, k ≥ 2 as K′ + 2; the positive halves (2q^{Q(a)}F₂(k, ℓ; q²), −q^{Q(a)}F₄(k, ℓ; q²), which rest on Proposition 3.2 of the paper) are not formalised, hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n75_c1_cor67_pos`, `n75_c1_cor67` add the positive halves given Proposition 3.2 of the BLR paper (literature, as in the text). Still partial (given); matches.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** the positive halves without hypotheses (BLR Lemma 3.1, the pair relative to 1, proved via Hikami–Lovejoy); with the negative halves the corollary is whole. Status proved; matches.

## v204 Lemma P225

- **Lean:** `MockTheta.N64.n64_lemmaP225`; `lean/MockTheta/N64ALemmaP225.lean`; status proved.
- **Statement:** (i) the vectors c^⊥, the weights ρ_A, ρ_A^⊥ in terms of X, Y, no edge points, Q(r) ≠ 0, the sign; (ii) the signed K₀-series, Q(r) ∈ Q(a) + 2ℤ, absolute convergence, the two halves; (iii) the conditions of the criterion and Φ̂ = Φ.
- **Scope:** (iii): the text proves Φ̂ = Φ given Theorem 1.2 of the paper; Lean proves the conditions and Φ̂ = Φ (for the hyperbolic path of `MockTheta.LemmaP237e`).
- **Verdict:** matches.

## v14 Theorem 1

- **Lean:** `MockTheta.N66.n66_thm1` (with aₖ := Σ (−1)ⁿ[tᵏ]τₙ); `lean/MockTheta/N66GThm1.lean`; status partial.
- **Statement:** for every ε > 0 and K, |P·J(1/(2b)) − Σ_{k<K}a_kt^k| ≤ C|t|^K and the same for the ψ₀\* integral, for 0 < |x| ≤ x₀, |arg x| ≤ 90° − ε.
- **Scope:** the coefficients are ã_k = Σ(−1)ⁿ[t^k]τₙ (v17); the text's a_k are those of Φ (v13), equal to ã_k by v17 Theorem 4, which Lean does not formalise; the sector |arg x| ≤ 90° − ε contains the text's; the Corollary (the bilinear terms) is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_c_thm1` restates it with the coefficients of Φ from v13 §1 (`n67_c_phi`), and their identity with ã_k (`n67_a_thm4_whole`). Status proved; matches.

## v15 Lemma 1′

- **Lean:** `MockTheta.N66.n66_lemma1` (K = 1 and a = ½); `lean/MockTheta/N66AEM.lean`; status partial.
- **Statement:** for K = 1, a = ½: if the path ζ₀ − t₁y stays in the cone μ|Im ζ| ≤ −Re ζ, then Σ log(1 + e^{ζ₀−t₁(n+½)}) = −Li₂(−e^{ζ₀})/t₁ + ρ₁ with |ρ₁| ≤ |t₁|/(2c_μ(1 − e^{−Re t₁})), and the product form.
- **Scope:** the cone hypothesis in place of the text's distance η from iπ(2m + 1) and Re ζ ≤ η/2 (Lemma A delivers the cone); only K = 1 and a = ½ (what Lemma 3′ uses), hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_a_lemma1` proves Euler–Maclaurin for every K ≥ 1 and a ∈ (0, 1]. Status proved; matches.

## v15 Lemma 2′

- **Lean:** `MockTheta.N66.n66_lemma2` (K = 1, as bounds on the wedge); `lean/MockTheta/N66HLemma2.lean`; status partial.
- **Statement:** for K = 1, as bounds on the wedge: |C₀e^{−w²/(2t)}/Φ_b(bs)| ≤ K·e^{Re(G(w)/t)} on both halves (G = G_L, G_R), and the left form 1/Φ_b = e^{Li₂(−e^w)/t + E}·D with |E| ≤ B₀, e^{−2} ≤ |D| ≤ e².
- **Scope:** only K = 1 and as bounds (what Lemma 3′ needs); the expansion (2.1′) to order K is not formalised, hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_a_lemma2` adds the left form (2.1′) for general K on the wedge, with e^{−2} ≤ |D| ≤ e². Still partial: the right form for general K; matches the stated parts.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n73g_lemma2_disc`, `n73g_lemma2_left` give the left form (2.1′) near 0 and on the left half, on the sector of Theorem 2. Still partial: the right form for general K; matches the stated parts.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n73g_lemma2_right`, `n73g_lemma2`, `n73g_lemma2_whole` add the right form on the right half (with O(1), and exactly with the error of the left form at −w), and the nonvanishing of the dual product on the sector. Status proved; matches.

## v15 Lemma 3′

- **Lean:** `MockTheta.N66.n66_lemma3` (for Re x > 0); `lean/MockTheta/N66DThm.lean`; status partial.
- **Statement:** |H(re^{−iγ})| ≤ Ce^{−0.185|r|} uniformly on the contour.
- **Scope:** for Re x > 0 (the text: all of its sector, −210° ≤ θ ≤ 10°), hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_lemma3` gives the bound C·e^{−0.185|r|} on the whole sector 𝕊. Still partial: the intermediate form C·e^{ψ(ρ)/|t|} is not stated; matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_a_lemma3` gives the intermediate form C·e^{ψ(ρ)/|t|} ≤ C·e^{−0.185|s|} on 𝕊. Status proved; matches.

## v15 Lemma A

- **Lean:** `MockTheta.N66.n66_lemmaA` (left and right halves, in cone form); `lean/MockTheta/N66AEM.lean`; status partial.
- **Statement:** the path −ρe^{iα} − t₁y stays in the cone with μ = min(cos α, cos arg t₁).
- **Scope:** the cone form of the left half (and, by symmetry, the right half); the third clause (|w| ≤ η/4 with 3η/4) is not stated, hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n69_a_lemmaA` states the geometry in the text's form (both halves and the small disc with 3η/4). Status proved; matches.

## v15 Theorem 2

- **Lean:** `MockTheta.N66.n66_thm2` (for Re x > 0, with aₖ := Σ (−1)ⁿ[tᵏ]τₙ); `lean/MockTheta/N66DThm.lean`; status partial.
- **Statement:** for every K, |P·J − Σ_{k<K}a_kt^k| ≤ C|t|^K for both versions.
- **Scope:** on Re x > 0 (the text: ε ≤ |arg x|, −120° ≤ arg x ≤ 100°; Lean includes the real axis, covered in the text by v14, and omits 90° < |arg x|); the coefficients are ã_k = Σ(−1)ⁿ[t^k]τₙ (v17); the text's a_k are those of Φ (v13), equal to ã_k by v17 Theorem 4, which Lean does not formalise; hence partial.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_thm2_whole` proves it on the whole sector 𝕊 with the coefficients of Φ from v13 §1 (`n67_c_phi`), and their identity with ã_k (`n67_a_thm4_whole`). Status proved; matches.

## v17 Theorem 5

- **Lean:** `MockTheta.N66.n66_thm5` (θ₀ = −90°); `lean/MockTheta/N66DThm.lean`; status partial.
- **Statement:** for θ₀ = −90°: the Borel transforms B, B⁰ of Σã_kt^k, holomorphic on a strip of width 1/240 around −i[0, ∞), bounded by Ke^{|ξ|/R} (R = 1/100) on narrower strips, and P·J = 𝒮_{−90°}[Φ](t), P·q^{1/2}J(b + 1/(2b)) = 𝒮_{−90°}[Φ⁰](t) for Re(1/(2πx)) > 100.
- **Scope:** only the direction θ₀ = −90° (the text: every θ₀ ∈ [−120°, −80°], and (i) on the union of the strips), hence partial; the coefficients are ã_k = Σ(−1)ⁿ[t^k]τₙ (v17); the text's a_k are those of Φ (v13), equal to ã_k by v17 Theorem 4, which Lean does not formalise.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `d1e041e`–`42e1fc5`):** `n67_a_thm5` proves (i) and (ii) for every θ₀ ∈ [−120°, −80°], with the Borel transform of Φ (v13 coefficients). Status proved; matches.

## v51 Lemma P2

- **Lean:** `MockTheta.N65.n65b_lemmaP2`; `lean/MockTheta/N65BLemmaP2.lean`; status proved.
- **Statement:** ∫_ℝ e^{πiσw²}cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}∫₀^{i∞}ϑ_c(z)(z + σ)^{−1/2}dz for Im σ > 0, |c| < ½.
- **Scope:** as in the text, with z = it.
- **Verdict:** matches.

## v102 Lemma P81

- **Lean:** `MockTheta.N65.n65d_lemmaP81`; `lean/MockTheta/N65DT110.lean`; status proved.
- **Statement:** L[g] = −(Q)∞²(1/2πi)∮_{|t|=r}θ(t²)/θ(t)²g(t)dt for |Q| < r < 1.
- **Scope:** for every g continuous on the circle, with L[g] defined through the coefficients on the circle (the text: g a Laurent series in 0 < |t| < 1); Kronecker's identity, a given in the text, is proved.
- **Verdict:** matches.

## v16 Lemma S

- **Lean:** `MockTheta.N63.n63_f_lemmaS`; `lean/MockTheta/N63FLemmaS.lean`; status proved.
- **Statement:** for K ≥ 2 and ε₁ > 0, −Λ(w) = Σ_{j<K}B_{2j}(½)t^{2j−1}Li_{2−2j}(−e^w)/(2j)! + O(|t|^{2K−1}) on |Im w| ≤ π − ε₁, any Re w.
- **Scope:** 0 < |x| ≤ ¼, |arg x| ≤ 60° (the text's setting of v16 §1).
- **Verdict:** matches.

## v67 Lemma P25

- **Lean:** `MockTheta.N65.n65a_lemmaP25`; `lean/MockTheta/N65ALemmaP25.lean`; status proved.
- **Statement:** (a) X = 𝔣²⁴ is Γ_θ-invariant; (b) its fibres are the Γ_θ-orbits, its values exactly ℂ ∖ {0}, Z = 1/X holomorphic in R with Z = R + O(R²) at ∞, the simple zero at the cusp 1; (c) X(i) = 64; (d) every Γ_θ-invariant holomorphic F is E(Z) with E holomorphic on ℂ ∖ {0}, entire if F is holomorphic in R at R = 0.
- **Scope:** the givens (W), (Γ) of the text are proved; "bijectively onto the sphere" as the statements on fibres, values and the two cusps.
- **Verdict:** matches.

## v67 Lemma P26

- **Lean:** `MockTheta.N65.n65a_lemmaP26`; `lean/MockTheta/N65ALemmaP26.lean`; status proved.
- **Statement:** s^h = R^{1/6}θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴, s^h(u) = ρ₊(u)s^h(−1/u), its zeros are exactly Γ_θ·i, simple.
- **Scope:** as in the text, (W) proved.
- **Verdict:** matches.

## v68 Corollary I

- **Lean:** `MockTheta.N65.n65a_corollaryI`; `lean/MockTheta/N65ACorollaryI.lean`; status proved.
- **Statement:** Ŷ = R^{−1/8}𝔪(−R) has the shape and the law of Theorem 51; the solutions are Ŷ + E(Z)·𝔣³θ₃χ₀ (`n65a_yI`); the bound on |𝔪(−R)|; Ŷ is the only solution with |R^{1/8}Ŷ₁| ≤ Ce^{κ/ε}, κ ≤ π²/2.
- **Scope:** as in the text.
- **Verdict:** matches.

## v68 Theorem 55

- **Lean:** `MockTheta.N65.n65a_theorem55_a` (a); `MockTheta.N65.n65a_theorem55_b` (b); `MockTheta.N65.n65a_theorem55_c` (c); `MockTheta.N65.n65a_theorem55_d` (d); `MockTheta.N65.n65a_theorem55`; `lean/MockTheta/N65ATheorem55.lean`, `lean/MockTheta/N65ATheorem55C.lean`, `lean/MockTheta/N65ATheorem55D.lean`; status proved.
- **Statement:** (a) R^{−λ}y_{λ,σ} = g(R), g(0) = 1, and the law; (b) the solutions of the law of shape R^λ·ps(R) are E(Z)y_{λ,σ}, E entire; (c) the formula for |y_{λ,σ}(1 − 1/w)| with |G − 1| ≤ Ce^{−2π Im w}; (d) the growth bound forces E to be a polynomial of degree ≤ (κ/π² − e)/2, and E = 0 if κ ≤ π²e.
- **Scope:** δ ∈ {0, 1} for σ = (−1)^δ; (a) for every δ ∈ ℕ; the bound in (d) written with ε = π Im τ.
- **Verdict:** matches.

## v94 Lemma P71

- **Lean:** `MockTheta.N65.n65f_lemmaP71`; `lean/MockTheta/N65FLemmaP71.lean`; status proved.
- **Statement:** for a vector of Maass forms given by K-Bessel expansions with U(−1/z) = WU(z), W² = 1, the period function Ψ(z) = F(z) − z^{−2s}WF(−1/z) extends holomorphically to ℂ ∖ (−∞, 0] and is O(|z|^{−C}) on Re z ≥ 0 for every 0 < C < 2 Re s.
- **Scope:** the setting of v94 §1 as hypotheses (Re s > 0, coefficients of polynomial growth, A_{k,m} = 0 at frequency 0, ℝ-smoothness); the Lewis–Zagier argument done in Lean.
- **Verdict:** matches.

## v248 Corollary 112

- **Lean:** `MockTheta.N63.n63_g_cor112`; `lean/MockTheta/N63GCor2.lean`; status proved.
- **Statement:** F(z; e^{2πi/X}) = Π(a, X)(Σ_{k<N}s_k(W)(−2πi/X)^k + O(X^{−N})) along even X, and s₁(W) = (W + 1)(20W² + 9W + 2)/(12(2W + 1)³).
- **Scope:** at real x = 1/X; s_k through the truncation index N (as for c_k^{int}).
- **Verdict:** matches.

## v248 Lemma P337

- **Lean:** `MockTheta.N63.n63_a_lemmaP337`; `lean/MockTheta/N63ALemmaP337.lean`; status proved.
- **Statement:** all-orders Laplace's method with a t-dependent amplitude: ∫E = (2πt/(−A₂))^{1/2}e^{V₀/t}(Σ_{k<N}c_kt^k + O(|t|^N)), c₀ = B₀₀ and the formula for c₁.
- **Scope:** on a real parametrisation s of the straight piece (the text's contour piece with direction d), with (L1), (L2_N) as hypotheses; c_k as an explicit finite sum (`lao_coeff`).
- **Verdict:** matches.

## v248 Theorem 271

- **Lean:** `MockTheta.N63.n63_g_thm271_two` (2); `MockTheta.N63.n63_g_thm271_one` (1 at real x, growing and decaying); `MockTheta.N68.n68_b_thm271_one` (1 at real x); `lean/MockTheta/N63GCoef.lean`, `lean/MockTheta/N63GCor2.lean`, `lean/MockTheta/N68BHalf.lean`; status partial.
- **Statement:** (1) at real x: the decaying, the growing and the two e^w-integrals at a = ½, to all orders with the coefficients c_k^{int}; (2) c₁^{int}(W; 0) and c₁^{int}(W; 1) in closed form.
- **Scope:** (1) only at real x (the text: the sectors 0 ≤ arg x ≤ 60°, resp. ε(a), resp. 11°), hence partial; c_k^{int} through the truncation index N (`n63_g_cint N`; the coefficients of index < N do not depend on N).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n68_t271_one` proves (1) on the text's complex sectors (0 ≤ arg x ≤ 60°, ε(a) = arctan(Vol(a)/1800) of v252 Theorem 280, 11°), with c_k^{int} independent of N, of the form p(W)/((1 + W)(1 + 2W))ⁿ, and equal to Lemma P337's c_k with the Eulerian amplitudes; `n68_t271_three` proves (3), the expansions of 𝓑₁, …, 𝓑₄. Still partial: the four-fold symmetry of (3); matches the stated parts.
- **Re-review (24 Dec 2026, `065774f`):** `n76_a_t271_three` adds the four-fold symmetry of (3): 𝓑₁, …, 𝓑₄ through the one series β with β₀ = 1, β₁ = 1/24 + i√3/54 (and (−1)^k, conjugates as printed). Still partial: the printed values of β₂, β₃ are not formalised (my check of v248 confirmed them numerically); matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N76.n76_a_t271_three_full`, `MockTheta.N76.n76_a_t271`: now whole. Status proved; matches.

## v252 Theorem 279

- **Lean:** `MockTheta.N63.n63_c_t279_two` (2); `MockTheta.N63.n63_c_t279_one` (1); `MockTheta.N63.n63_d_t279`; `MockTheta.N63.n63_g_thm279_three` (3); `lean/MockTheta/N63CT279.lean`, `lean/MockTheta/N63CT279One.lean`, `lean/MockTheta/N63D5.lean`, `lean/MockTheta/N63GCor2.lean`; status proved.
- **Statement:** (1) the uniform volume rule with absolute C, C′ (and without T_dec on (0, 0.15]); (2) |ρ₂| ≤ C₀/X uniformly, |ρ₁| ≤ C₀/X on [a₀, 1), the bound on (0, 0.15], and sup X|ρ₁| = Θ(1/Vol(a)) as an upper bound for all X and a lower bound at some even X; (3) K(a) as the limit, its closed form, continuity, the end values −11πi/30, |K| ≤ 1.633.
- **Scope:** (2) for every X ≥ 1 (both parities); the numerical remarks of (3) (maximum 1.6327 at a ≈ 0.441, |K(½)| = 1.5837) are not formalised (not part of the statement proper).
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `e4c76b6`–`3c1dafe`):** `n68_k_thm279_three`, `n68_k_t279` certify the numerical remarks of (3): |K| ≤ 1.63275, |K(0.441)| ≥ 1.63265 and |K(a)| < |K(0.441)| for |a − 0.441| ≥ 0.00005, 1.58365 ≤ |K(½)| ≤ 1.58375. The theorem is now formalised in full; matches.

## v255 Corollary 115

- **Lean:** `MockTheta.N63.n63_g_cor115`; `lean/MockTheta/N63GCor2.lean`; status proved.
- **Statement:** S_X = Π(Σ_{k<N}s_k(W)(−2πi/X)^k + O(X^{−N})) along odd X, X(S_X/Π − 1) → K(a), |K| ≤ 1.633, K(0⁺) = K(1⁻) = −11πi/30.
- **Scope:** fixed a, as in the text.
- **Verdict:** matches.

## v255 Corollary 116

- **Lean:** `MockTheta.N63.n63_d_c116`; `lean/MockTheta/N63D4.lean`; status proved.
- **Statement:** |E₀/Π| = φ^{1−2c} + O(1/X) uniformly in 0 < c ≤ C (a = c/X, X odd); the comparisons of m|E₀| with |Π| for m = 1, 2 and the thresholds c < (1 + log_φ 2)/2, c < ½.
- **Scope:** uniform in c, as in the text.
- **Verdict:** matches.

## v256 Corollary 117

- **Lean:** `MockTheta.N63.n63_h_cor117`; `lean/MockTheta/N63HC118.lean`; status proved.
- **Statement:** |P(J − I)|/|Π| = κ_eφ^{1−c}X^{−1/2}(1 + O(1/X)) uniformly in 0 < c ≤ C.
- **Scope:** natural X ≥ X₀.
- **Verdict:** matches.

## v256 Corollary 118

- **Lean:** `MockTheta.N63.n63_h_cor118`; `lean/MockTheta/N63HC118.lean`; status proved.
- **Statement:** (1) the odd-X formula for S_X/Π − 1, (2) the even-X formula for F/Π − 1, with I(a/b) ≠ 0 and |ρ₊| ≤ K/X; (3) | |Y/Π − 1| − φ^{1−2c} | ≤ KX^{−1/2}.
- **Scope:** uniform in 0 < c ≤ C.
- **Verdict:** matches.

## v256 Theorem 285

- **Lean:** `MockTheta.N63.n63_e_thm285_one` (1); `MockTheta.N63.n63_h_thm285_two` (2); `MockTheta.N63.n63_h_thm285_three` (3); `MockTheta.N63.n63_h_thm285`; `lean/MockTheta/N63EThm.lean`, `lean/MockTheta/N63HThm285.lean`; status proved.
- **Statement:** (1) J − I = L₁(1 + O(1/X)); (2) I(a/b) = M₂(1 + O(1/X)); (3) I ≠ 0 and J/I − 1 = K₃(1 + O(1/X)), uniformly in 0 < c ≤ C, a = c/X.
- **Scope:** (1) for real X ≥ X₀, (2), (3) for natural X, as in the text ("through all integers").
- **Verdict:** matches.

## v262 Corollary 128

- **Lean:** `MockTheta.N63.n63_h_cor128`; `lean/MockTheta/N63HCross.lean`; status proved.
- **Statement:** (1) iPe^{−πia}J = 1/(1 − 2z) + z^{−X}E₀ + O(1/X) with |E₀| = |Π|T_dec(1 + O(1/X)), uniformly in 0 < a ≤ a₁; (2) for fixed a < γ, iPe^{−πia}J = 1/(1 − 2z) + O(1/X).
- **Scope:** natural X.
- **Verdict:** matches.

## v262 Corollary 129

- **Lean:** `MockTheta.N63.n63_h_cor129`; `lean/MockTheta/N63HCross.lean`; status proved.
- **Statement:** (1) the expansion of Y/Π − 1 to O(X^{−3/2}e^{−κ}); (2) the bound C(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}); (3) the crossover a = c/X, c = log X/(2 log φ) + u: all three terms O_u(1/X), with the limits X|W|e^{−2κ} → φ^{1−2u}, X/|Π| → κ_eφ^{1−u}.
- **Scope:** (3) for |u| ≤ U and X ≥ X₁(U); the text's "to leading order" as the two limits.
- **Verdict:** matches.

## v262 Theorem 294

- **Lean:** `MockTheta.N63.n63_e_thm294`; `lean/MockTheta/N63EThm.lean`; status proved.
- **Statement:** |iPe^{−πia}(J(a/b) − I(a/b)) − 1/(1 − 2z)| ≤ C/X uniformly in a ≤ a₁ < γ.
- **Scope:** real X ≥ X₀ and 0 ≤ a ≤ a₁ (a = 0 included).
- **Verdict:** matches.

## v262 Theorem 295

- **Lean:** `MockTheta.N63.n63_h_thm295`; `lean/MockTheta/N63HCross.lean`; status proved.
- **Statement:** the three-term formulas for F (even X) and S_X (odd X), uniformly in 0 < a ≤ a₁ < γ, with |ρ₊| ≤ C/X and |E₀| = |Π|T_dec(1 + O(1/X)).
- **Scope:** as in the text.
- **Verdict:** matches.

## v263 Corollary 130

- **Lean:** `MockTheta.N63.n63_h_cor130`; `lean/MockTheta/N63HCircle.lean`; status proved.
- **Statement:** |Y/Π − 1| ≤ C(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}) for all 0 < a < 1, both parities, absolute C, X₀.
- **Scope:** as in the text.
- **Verdict:** matches.

## v263 Corollary 131

- **Lean:** `MockTheta.N63.n63_h_cor131`; `lean/MockTheta/N63HCircle.lean`; status proved.
- **Statement:** at a = 1 − c/X, uniformly in 0 < c ≤ C: |E/Π| = φ^{−1−2c} + O(1/X) and |Y/Π − 1| = φ^{−1−2c} + O(X^{−1/2}), both parities.
- **Scope:** as in the text.
- **Verdict:** matches.

## v263 Theorem 296

- **Lean:** `MockTheta.N63.n63_e_thm296`; `lean/MockTheta/N63EThm.lean`; status proved.
- **Statement:** |iPe^{−πia}J(a/b) − 1/(1 − 2z)| ≤ C/X uniformly in a₁ ≤ a ≤ 1.
- **Scope:** real X ≥ X₀.
- **Verdict:** matches.

## v263 Theorem 297

- **Lean:** `MockTheta.N63.n63_h_thm297`; `lean/MockTheta/N63HCircle.lean`; status proved.
- **Statement:** the formulas for F and S_X with Π(1 + ρ₁) + E + the trivial value + O(1/X), uniformly in 0.15 ≤ a < 1, |ρ₁| ≤ C/X, |E| = |Π|T_dec(1 + O(1/X)).
- **Scope:** as in the text.
- **Verdict:** matches.

## v129 Lemma P105

- **Lean:** `MockTheta.N69.n69_b_P105` (Im x < 0); `MockTheta.N74.n74_P105_upper` (Im x > 0); `MockTheta.N74.n74_P105`; `lean/MockTheta/N69BP105.lean`, `lean/MockTheta/N74P105.lean`; status proved.
- **Statement:** for Im x ≠ 0, Φ_b(ib/2) is finite and not zero, the poles y_k = ib(k + ½) of the kernel integrand are simple, and the residues are C·zᵏq^{k(k+1)/2}(−q; q)_k (k ≥ 0) and C·z^{−m−1}q^{m²+m}/(2(−q; q)_m) (k = −m − 1), C = −(b/2π)e^{πix/4}z^{1/2}/Φ_b(ib/2).
- **Scope:** both half-planes, with Φ_b the product formula at the modulus x (Im x > 0) or 1/x (Im x < 0), the text's "given the product formula on both sides"; simplicity as the nonvanishing of the limits.
- **Verdict:** matches.

## v217 Corollary 81

- **Lean:** `MockTheta.N71.n71_d_C81` (given Lemma P267); `MockTheta.N71.n71_g_C81`; `lean/MockTheta/N71DC81.lean`, `lean/MockTheta/N71GT230.lean`; status proved.
- **Statement:** |θ₄(q)𝒪(q)| ≤ exp(π²/(180t) + Ct^{−1/2}log(1/t)) for q = e^{−t+iθ}, θ at distance ≥ Λt from π and ≥ λt from ±π/2.
- **Scope:** as in the text; first given Lemma P267 (c), then unconditionally (`n71_g_C81`).
- **Verdict:** matches.

## v217 Lemma P267

- **Lean:** `MockTheta.N71.n71_a_P185b` (a, for Lemma P185 part b); `MockTheta.N71.n71_a_P191` (a, for Lemma P191); `MockTheta.N71.n71_a2_P267b2` (b, for −Λ ≤ σ ≤ 0); `MockTheta.N71.n71_a2_P267c1` (c, first sentence); `MockTheta.N71.n71_a2_P267c2` (c, second sentence); `MockTheta.N71.n71_a2_P267c` (c); `MockTheta.N71.n71_a_P267a` (a, for Lemma P185 part b and Lemma P191); `MockTheta.N71.n71_a_P267b1` (b, for 0 ≤ σ ≤ Λ); `MockTheta.N71.n71_a_P267b` (b); `lean/MockTheta/N71A185.lean`, `lean/MockTheta/N71A191.lean`, `lean/MockTheta/N71A2P267.lean`, `lean/MockTheta/N71AP267.lean`; status partial.
- **Statement:** (a) Lemmas P185 (b) and P191 hold in every sector 𝒮_Λ; (b) at q = −1 the expansion of g_i to every order for 0 ≤ σ ≤ Λ, and |g_i| ≤ Ct^{−C}e^{0.035/t} for −Λ ≤ σ ≤ 0; (c) Re Φ₁ − s·Im Φ₁ ≤ π²/12 + (π/6)|s|e^{−π/(2|s|)} and |g₁| ≤ Ct^{−C}e^{b(σ)/t} for |σ| ≤ Λ.
- **Scope:** (b), (c) with the power t^{−2} and t₀ = ½ (resp. 1/20 and √(1 + Λ²)t ≤ 1/5 in the first case of (b)), which is stronger than t^{−C}; partial because the "hence" of (a), that Lemma P257 of v215 and Lemma P260 of v216 hold in 𝒮_Λ too, is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_i_P267a`, `MockTheta.N75.n75_i_P267`: now whole. Status proved; matches.

## v217 Theorem 230

- **Lean:** `MockTheta.N71.n71_d_T230` (given Lemma P267); `MockTheta.N71.n71_d_T230a` (a); `MockTheta.N71.n71_d_T230b` (b); `MockTheta.N71.n71_d_T230c` (c, given Lemma P267); `MockTheta.N71.n71_d_T230d` (d, given Lemma P267); `MockTheta.N71.n71_g_T230c` (c); `MockTheta.N71.n71_g_T230d` (d); `MockTheta.N71.n71_g_T230`; `lean/MockTheta/N71DC81.lean`, `lean/MockTheta/N71DT230a.lean`, `lean/MockTheta/N71DT230b.lean`, `lean/MockTheta/N71DT230cd.lean`, `lean/MockTheta/N71GT230.lean`; status proved.
- **Statement:** (a) |𝒪(q)| ≤ exp(π²/(180t) + Ct^{−1/2}log(1/t)) on the rest of the circle; (b) Theorem 227 near ±i with the error O(t^{−C}e^{0.00875/t}); (c) the expansion at q = −1 for 0 ≤ σ ≤ Λ with error O(t^{−C}e^{0.035/t}), and the conjugate side; (d) the expansion at q = 1 for |σ| ≤ 1 with α_j = 2^ja_j(½, ¼; (√5 − 1)/2), and the bound e^{b(σ)/t} for 1 ≤ |σ| ≤ Λ.
- **Scope:** Λ = √224, λ = √15 as in the text; first given Lemma P267 (`n71_d_T230`), then with its hypotheses discharged (`n71_g_T230`).
- **Verdict:** matches.

## v218 Lemma P271

- **Lean:** `MockTheta.N71.n71_e_P271_a` (a, given Lemma P269); `MockTheta.N71.n71_e_P271_b` (b, given Lemmas P269 and P270); `lean/MockTheta/N71EP271a.lean`, `lean/MockTheta/N71EP271b.lean`; status partial.
- **Statement:** (a) |β_j| ≤ K·j!·0.385^{−j}; (b) the remainder bound after J terms for 0.4 ≤ σ ≤ 8 with 𝔐_J.
- **Scope:** given Lemma P269 (as a hypothesis on 𝔟_i, `n71_e_BI`; the text's proof uses P269 (a)) and, for (b), Lemma P270; the coefficients b_j of the hypothesis are β_j through Theorem 226 (already formalised).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n71_z_P271a`, `n71_z_P271b` now unconditional (P269, P270 proved). Status proved; matches.

## v244 Lemma P330

- **Lean:** `MockTheta.N72.n72_step3_P330` (proof Step 3); `lean/MockTheta/N72Step3.lean`; status partial.
- **Statement:** Step 3 of the proof: for D ≡ 3 (mod 4), 5 ∤ D, the D-th coefficient of the holomorphic projection of θ₄(15τ)(ℋ̂ − ℋ), (D/4)Σ(−1)^y∫v^{−1/2}β(4πx²v)e^{−4πDv}dv over 15y² − x² = D, converges absolutely and equals −Σ_{𝓕(D)}(−1)^{y−1}(3y − x).
- **Scope:** Step 3 only (the Tonelli step, the orbits and the geometric sums); Steps 1, 2, 4 (the modularity, the coefficient formula of the regularised projection, the valence count) are not formalised, so the lemma itself is not; v235 T246, v244 T263, v245 T266 stay "given P330/P333".
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n72_P330_lt` checks the identity Σ_y(−1)^yH(D − 15y²) = Σ_{𝓕(D)}(−1)^{y−1}(3y − x) for all D < 600, D ≡ 3 (mod 4), D ≡ ±1 (mod 5), by kernel evaluation (a finite verification, consistent with the text's numerics; the lemma for all D is still open in Lean). Still partial; matches.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n72_P330_of_KHOdd` proves the lemma given the odd Kronecker–Hurwitz relation, and `n72_P330` without hypotheses, for every D ≡ 3 (mod 4) with (D/5) = +1 (the relation proved elementarily after Popa–Zagier, Zagier's theorem on the completed class-number series, the weight-2 law of θ₄(15τ)Ĥ − N̂/120 with character (15/d) on Γ₀(240), class projection and the valence bound with a kernel check). Status proved; matches.

## v245 Lemma P333

- **Lean:** `MockTheta.N72.n72_step3_P333` (the Tonelli and orbit step of the proof); `lean/MockTheta/N72Step3.lean`; status partial.
- **Statement:** the D-th coefficient of the holomorphic projection of θ₄(5τ)(ℋ̂ − ℋ), D ≡ 3 (mod 4), converges absolutely and equals nh₅(D) = Σ(5k − x) over 20k² − x² = D, k > 0, 0 < x < 4k.
- **Scope:** the Tonelli and orbit step of the proof only, as for P330.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `e33af18`–`0322ed3`):** `n72_P333_of_KHOdd`, `n72_P333`: for every D ≡ 3 (mod 4) with (D/5) = +1, Σ(−1)^yH(D − 5y²) + nh₅(D) = σ₁^{χ₅}(D)/4, without hypotheses (θ₄(5τ)Ĥ − N̂/160 on Γ₀(80), valence on Γ₀(400), kernel check D < 130). Status proved; matches.

## v182 Observation M58

- **Lean:** `MockTheta.N75.n75_M58_d` (the algebra of d); `lean/MockTheta/N75FObs.lean`; status partial.
- **Statement:** the exact algebra of (d): C/π = 2φ/√(50 − 14√5), the norm (50 − 14√5)(50 + 14√5) = 1520 = 16·95, and 1520 is neither a rational square nor 5 times one.
- **Scope:** the algebra of (d) only (consistent: (1 + s)(3 + s) = (50 − 14√5)/4 with s = φ⁻²); the nullities (a)–(c), the asymptotic expansion and the numerical values are verified observations, not formalised.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`c5498a3`) `n77_ii_obsM58`: (a) except the ranks, (b), (c) and the algebra of (d), using power series over 𝔽₂ and independence mod p. The ranks of (a) and the numerical values are not formalised. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_xx_obsM58`: (a) with the ranks in bounded degree (relations of degree ≤ 14 are the multiples of the P176 (b) relation; rank 2 of the d1151 class with no relation of degree ≤ 14; rank ≥ 5 of the d1152 class, no relation of degree ≤ 17), (b), (c) and the algebra of (d). The degree bounds are the scope; matches; still in part.

## v183 Lemma P177

- **Lean:** `MockTheta.N75.n75_P177_i` (i); `MockTheta.N75.n75_P177_ii` (ii); `MockTheta.N75.n75_P177_iii` (iii); `lean/MockTheta/N75FP177.lean`; status partial.
- **Statement:** (i) ε₁(−x) ∧ (1 + x) + ε₂(−y) ∧ (1 + y) = 0 in Λ²(F^×) ⊗ ℚ under the two saddle equations, and the one-variable case; (ii) y_c ∈ (0, 1) is the unique positive root of y^c(1 + y) = 1, v_c = −log y_c maximises k_c, and k_c(v_c) = π²/12 + L(−y_c); (iii) the mirror equation is the same equation at X = 1/x, and ξ′ = ξ on δ and on the Bloch–Wigner function.
- **Scope:** any field F, any roots of unity s₁, s₂ (the text ±1), every c ≥ 1 (the text 1, 2, 3); partial because the Bloch group modulo the five-term relations is not built (the text calls that step classical) and "the volumes are |D(−y)| at the complex roots" is an interpretation.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`f87443d`) `n77_hh_lemmaP177`: (i)–(iii), with the positive root in (ii). It is still marked partial for the Bloch-group step, as before. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_h8_lemmaP177` (whole): (i) with the Bloch group as the kernel of δ on 𝒫(F)_ℚ (quotient by the five-term relations, which δ kills, `n77_h8_five`), the five-term relation of the Bloch–Wigner function and the function D_σ on 𝒫(F)_ℚ with D_σ(ξ) = ε₁D(−σx) + ε₂D(−σy); (ii) the positive root, the maximum and the value π²/12 + L(−y_c), the same polynomial and real roots of volume 0; (iii) the mirror. Matches; whole.

## v188 Observation M77

- **Lean:** `MockTheta.N75.n75_M77_G` (the identity for G at the golden ratio); `lean/MockTheta/N75FObs.lean`; status partial.
- **Statement:** the identity 2πi·G(φ) = 4C/φ⁴ with G(φ) = −2i/(φ³√((1 + s)(3 + s))) and C the constant of d1152 at q = 1.
- **Scope:** that identity only; the saddles, the fit of T₃ and the identification with the double mirror (verified or interpretation) are not formalised.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`c3cd1a9`) `n77_ll_obsM77`: the golden and Weeks saddles (saddle equations, eigenvalues, exponents 71πi/60 and −iπ/60), the closed forms of G(−1/φ), G(φ) and their numerical values. The fit of T₃ and the identification with the double mirror remain unformalised. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_b9_obsM77c`: (c) with the decimal value 4.93189457225 < Im λ_σ < 4.93189457226 added to `n77_d9_obsM77c` (the two saddles of volume 0 of d3711: the cubic root s, x₁, the sextic, the saddle equations with m = −2, n = 0, Re λ = 0, det H, G_σ = 2i/(6s² − 2s + 9)^{1/2}, and the M63 sum 4G_σNe^{λN} at odd N and 0 at even N). Matches; still in part (the fit).

## v36 Theorem 28

- **Lean:** `MockTheta.N73.n73a_thm28_ii` (ii); `lean/MockTheta/N73AThm28.lean`; status partial.
- **Statement:** (ii): Φ̃(τ) = (−iτ)^{−1/2}𝒮Φ̃(−1/τ) + N(τ) with N(τ) = (√15t/π)𝒮D₁𝒮[e^{πi/4}D𝐋(10t) − i(−iτ)^{1/2}𝐋(10τt)], t = 2πi/(τ − 1).
- **Scope:** Im τ > 0; partial because (i) is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n73a_thm28_i`, `n73a_thm28` add (i), the kernel-integral form of N, via Theorem Y′ of v35 and Proposition M of v24. Status proved; matches.

## v39 Observation T

- **Lean:** `MockTheta.N73.n73b_observationT`; `lean/MockTheta/N73BObsT.lean`; status proved.
- **Statement:** for Im τ < 0, (1 + E)(N + MN′) = 0, w_c = ¾N + ¼EN + ½MN′ satisfies w_c = N + Mw_c′, and the solutions are w_c + s·V₊ with s(τ) = ρ₊(τ)s(−1/τ).
- **Scope:** as in the text.
- **Verdict:** matches.

## v40 Proposition G

- **Lean:** `MockTheta.N73.n73b_propositionG`; `lean/MockTheta/N73BPropG.lean`; status proved.
- **Statement:** (i)–(vi): ℓM = ℓ′, g(τ) = g(−1/τ) + n(τ), n(−1/τ) = −n(τ), w = ½(N + MN′) + gD₊, f = g − ½n = ½(g + g′), g = ½r^{1/12}σ(r) and g(τ + 2) = e^{πi/6}g(τ).
- **Scope:** Im τ > 0, as in the text.
- **Verdict:** matches.

## v48 Proposition K

- **Lean:** `MockTheta.N73.n73b_propositionK`; `lean/MockTheta/N73BPropK.lean`; status proved.
- **Statement:** 𝒪(−q) = ½(1 + i)J₁A₃(p) + ½(1 − i)J₋₁B₁(p), with the sign patterns (+, +, −, −), (+, −, −, +), and B₁(p) = 𝒪(−p).
- **Scope:** Im x > 0, q = e^{πix}, p = e^{−πi/x}.
- **Verdict:** matches.

## v49 Proposition K′

- **Lean:** `MockTheta.N73.n73b_propositionK2`; `lean/MockTheta/N73BPropK.lean`; status proved.
- **Statement:** 𝒪(q) = E₂J₀ + O₀J₂ and Σ(−1)ᵐq^{m(m+1)/2}/(q²; q²)_m = O₂J₀ + E₀J₂, with E₂ = A(P), O₀ = iP^{3/4}B(P), P = p².
- **Scope:** as in the text.
- **Verdict:** matches.

## v57 Observation S1

- **Lean:** `MockTheta.N73.n73b_observationS1`; `lean/MockTheta/N73BObsT.lean`; status proved.
- **Statement:** for Im τ < 0, N + MN′ = 𝔱(R)V₋(R), and the rigid component of every solution of G = N + MG′ is ½𝔱(R).
- **Scope:** as in the text.
- **Verdict:** matches.

## v57 Observation S2

- **Lean:** `MockTheta.N73.n73b_observationS2`; `lean/MockTheta/N73BT52.lean`; status proved.
- **Statement:** for Im τ < 0, n₊ = ½s₀(R) − ρ₊·½s₀(R̃) + ½R^{1/8}(−R; R²)∞k₂Π₂(τ) (= Theorem 52 of v66).
- **Scope:** as in the text.
- **Verdict:** matches.

## v58 Corollary H

- **Lean:** `MockTheta.N73.n73b_corollaryH`; `lean/MockTheta/N73BCorH.lean`; status proved.
- **Statement:** above the axis the solutions of the continued law are Ŷ plus homogeneous solutions; below it the only solution is F(u) = k₂∫g₂(w)(w + u)^{−1/2}dw = Σ_{m odd}(−2/m)e^{−πim²u/8} = Q^{1/8}Σε_nQ^{n(n+1)/2}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v58 Theorem 39

- **Lean:** `MockTheta.N73.n73b_theorem39`; `lean/MockTheta/N73BT39.lean`; status proved.
- **Statement:** (I) a(u) = c(u)m(−1/u) − ½N₂(u), (II) m(u) = c(u)a(−1/u) + ½N₂(u), (III) Ŷ = m − a satisfies Ŷ(u) + c(u)Ŷ(−1/u) = N₂(u).
- **Scope:** Im u > 0; proved without the literature formula (L) that the text assumes (v66 had already proved (III) without it).
- **Verdict:** matches.

## v66 Theorem 52

- **Lean:** `MockTheta.N73.n73b_theorem52`; `lean/MockTheta/N73BT52.lean`; status proved.
- **Statement:** for Im τ < 0, n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R; R²)∞N₂(u).
- **Scope:** as in the text.
- **Verdict:** matches.

## v67 Lemma P28

- **Lean:** `MockTheta.N73.n73b_lemmaP28`; `lean/MockTheta/N73BP28.lean`; status proved.
- **Statement:** at u = 1 − 1/w, Im w ≥ 1: the formula for s^h(R) through θ₂, 𝔣, 𝔣₁, 𝔣₂, the lower bound |s^h| ≥ ½e^{−π/6}|w|^{1/2}e^{5π Im w/12}, and Z = −𝔣₂(w)^{−24}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v67 Theorem 53

- **Lean:** `MockTheta.N73.n73b_theorem53`; `lean/MockTheta/N73BT53.lean`; status proved.
- **Statement:** for W₁ holomorphic in |R| < 1, ½𝔱V₋ + ½W₁V₊ solves the continued law iff W₁ = W + E(Z)s^h with E entire.
- **Scope:** as in the text.
- **Verdict:** matches.

## v67 Theorem 54

- **Lean:** `MockTheta.N73.n73b_theorem54`; `lean/MockTheta/N73BT54.lean`; status proved.
- **Statement:** (a) the bound on |W(R)|; (b) E(Z)s^h = O(e^{κ/ε}) with κ ≤ 5π²/12 forces E = 0; (c) W is the only solution with growth e^{κ/ε}, κ < 5π²/12.
- **Scope:** as in the text.
- **Verdict:** matches.

## v69 Lemma P29

- **Lean:** `MockTheta.N73.n73c_lemmaP29`; `lean/MockTheta/N73CP29.lean`; status proved.
- **Statement:** (a) v⁽⁰⁾, v⁽¹⁾ satisfy (H); (b) their shapes and leading values 1, −1, 11/60, 1/60; (c) det(v⁽⁰⁾, v⁽¹⁾) = θ₃⁻²χ₀𝔣¹⁸η⁴/5, vanishing exactly and simply on Γ_θ·i.
- **Scope:** with (RR), (W) proved; Im τ > 0.
- **Verdict:** matches.

## v69 Theorem 57

- **Lean:** `MockTheta.N73.n73c_theorem57`; `lean/MockTheta/N73CTheorem57.lean`; status proved.
- **Statement:** a pair of the shape of Φ̃ satisfies (H) iff v = E₁(Z)u + E₂(Z)Zũ, E₁, E₂ entire.
- **Scope:** as in the text.
- **Verdict:** matches.

## v69 Theorem 58

- **Lean:** `MockTheta.N73.n73c_theorem58_a` (a); `lean/MockTheta/N73CBound.lean`; status partial.
- **Statement:** (a) |φ₀(r)|, |φ₁(r)/r| ≤ (1 + √(π/ε))e^{(log 2)²/(4ε)}.
- **Scope:** (a) only; (b), (c) are not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n73c_theorem58_b`, `n73c_theorem58_c`, `n73c_theorem58` add (b) and (c). Status proved; matches.

## v70 Lemma P31

- **Lean:** `MockTheta.N73.n73c_lemmaP31_ac` (a and c); `lean/MockTheta/N73CP31.lean`; status partial.
- **Statement:** (a) ℰ(τ) = −½σ²ℰ̃(σ), h₁(τ) = 2^{−3/2}(−iσ)^{−3/2}h̃₁(σ); (c) the two K-relations.
- **Scope:** (a), (c); (b) (expansions and the zeros of ℰ, h₁) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73c_lemmaP31_b`, `MockTheta.N73.n73c_lemmaP31`: now whole. Status proved; matches.

## v70 Theorem 61

- **Lean:** `MockTheta.N73.n73c_theorem61_a` (a); `lean/MockTheta/N73CBound.lean`; status partial.
- **Statement:** (a) φ₀(−ϱ) → 1, φ₁(−ϱ) → −1 as ϱ → 1⁻.
- **Scope:** (a) only.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `371f97e`–`5b5bf21`):** `n73c_theorem61_b`, `n73c_theorem61_c`, `n73c_theorem61` add (b) and (c). Status proved; matches.

## v71 Lemma P35

- **Lean:** `MockTheta.N73.n73b_lemmaP35`; `lean/MockTheta/N73BT52.lean`; status proved.
- **Statement:** (i) |N₂(u)| ≤ 1; (ii) 𝔪(−R) = R^{1/8}N₂(u) − c(u)(R/P)^{1/8}𝔪(−P); (iii) the formula for W(R).
- **Scope:** Im u > 0.
- **Verdict:** matches.

## v72 Observation E

- **Lean:** `MockTheta.N73.n73d_observationE`; `lean/MockTheta/N73DS3E.lean`; status proved.
- **Statement:** for Im x < 0, ℳV₊(−P) = κ₊U₊(Q), ℳV₋(−P) = κ₋U₋(Q), with κ₊, κ₋ as printed.
- **Scope:** as in the text.
- **Verdict:** matches.

## v72 Observation S3

- **Lean:** `MockTheta.N73.n73d_observationS3`; `lean/MockTheta/N73DS3E.lean`; status proved.
- **Statement:** for Im x < 0, Ψ = 𝒩 + ℳG(−P) = X(Q)U₊ + Y(Q)U₋ with X = 𝔰 + (−Q; Q)∞𝔐, Y = −𝔨 + ½(−Q; Q)∞.
- **Scope:** as in the text.
- **Verdict:** matches.

## v72 Theorem 63

- **Lean:** `MockTheta.N73.n73d_theorem63_a` (a); `MockTheta.N73.n73d_theorem63_b` (b); `lean/MockTheta/N73DS3E.lean`, `lean/MockTheta/N73DT63b.lean`; status partial.
- **Statement:** (a) X(Q) = n₊ + ½κ₊W(−P), Y(Q) = n₋ + ½κ₋𝔱(−P); (b) the formula for n₊ with the Mordell integral.
- **Scope:** (a), (b); (c) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n73d_theorem63_c`, `n73d_theorem63` add (c). Status proved; matches.

## v74 Theorem 68

- **Lean:** `MockTheta.N73.n73d_theorem68`; `lean/MockTheta/N73DT68.lean`; status proved.
- **Statement:** for Im x < 0, W(−P) = (2/κ₊)X(Q) + 𝒞(x)[h′_eΣc_jK̃(½ + jx) − Q^{−1/4}h_oΣc_jK̃(½ + (j + 1)x)], 𝒞 = √2(ix)^{1/2}Q^{−1/24}P^{5/24}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v76 Lemma P46

- **Lean:** `MockTheta.N73.n73d_lemmaP46`; `lean/MockTheta/N73DP46.lean`; status proved.
- **Statement:** (a) j(z; q)j(−z; q) = (q; q)∞(q; q²)∞j(z²; q²); (b) the two theta products as Σε_Nt^{N(N−1)/2}z^N times ϑ(t) = j(t; t⁴).
- **Scope:** as in the text.
- **Verdict:** matches.

## v84 Theorem 85

- **Lean:** `MockTheta.N73.n73d_theorem85_a` (a); `MockTheta.N73.n73d_theorem85_b_ident` (b, the identities); `MockTheta.N73.n73d_theorem85_b_cusp` (b, the cusp 1); `lean/MockTheta/N73DT85.lean`; status partial.
- **Statement:** (a) λ₁𝐠₋₁ + λ₂𝐠_R + λ₃𝐠_{−R} solves the law iff λ₁ = λ₂, free component W − ¼λ₃s^h; (b) the identities W_{[½]} − W = ¼Π⁶J_B = −(W_{[u/2]} − W), W_{[½+u/2]} − W = −¼s^h, and their sizes at the cusp 1.
- **Scope:** (a), (b); (c) (the uniqueness) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n73d_theorem85_c`, `n73d_theorem85` add (c). Status proved; matches.

## v87 Lemma P54

- **Lean:** `MockTheta.N73.n73e_lemmaP54`; `lean/MockTheta/N73EP54.lean`; status proved.
- **Statement:** (a) L_R j₀ = 1, L_R i₀ = L_R i₁ = 0; (b) the three shift relations; (c) Φ♮[g] and 𝒦♮[n] are 1-periodic with L_R Φ♮[g] = 1, L_R 𝒦♮[n] = 0.
- **Scope:** x ∈ ℂ ∖ (−∞, 0], as in the text.
- **Verdict:** matches.

## v88 Lemma P56

- **Lean:** `MockTheta.N73.n73e_lemmaP56`; `lean/MockTheta/N73EP56.lean`; status proved.
- **Statement:** L_E j₀ = 1 off the poles; for Im x > 0 an admissible line exists iff κ ∉ Σ(x), for Im x < 0 for every κ with κ̂ > −½.
- **Scope:** as in the text.
- **Verdict:** matches.

## v88 Lemma P57

- **Lean:** `MockTheta.N73.n73e_lemmaP57`; `lean/MockTheta/N73EP57.lean`; status proved.
- **Statement:** (a)–(c) for the general member y with w̃: L_E j₀ = 1, L_E i₀ = L_E i₁ = 0, the shift relations with (w̃T/P), and the periodicity of Φ_y[g], 𝒦_y[n].
- **Scope:** as in the text.
- **Verdict:** matches.

## v92 Observation M8

- **Lean:** `MockTheta.N73.n73f_observationM8`; `lean/MockTheta/N73FObs.lean`; status proved.
- **Statement:** P(Q) = −½(Q; Q)∞Σ_{a,b≥1}Q^{ab}/(Q; Q)_{a+b−1} = −Ĝ(−1).
- **Scope:** as an identity of power series.
- **Verdict:** matches.

## v93 Observation M9

- **Lean:** `MockTheta.N73.n73f_observationM9` (the identity); `lean/MockTheta/N73FObs.lean`; status partial.
- **Statement:** the identity P₃(Q) = −Q⁻¹Ĝ(−1/Q) with the printed bracket.
- **Scope:** the identity only (the other numerical statements of M9 are not formalised).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_obsM9_odd`: extended: the identity and the coefficients (integers, the series in Q = s², the odd positions n = (t² − 1)/60 with t ≡ ±1, ±11 mod 30); the remaining numerical statements of M9 are not formalised. Still partial; matches.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`05ffab4`) `MockTheta.N77.n77_ii_obsM9`: whole, including the bound |c_n| ≤ 8 for the coefficients of 2P₃ up to Q³⁰⁰⁰ (kernel-checked). Matches; whole.

## v94 Lemma P73

- **Lean:** `MockTheta.N73.n73f_lemmaP73_i` (i); `MockTheta.N73.n73f_lemmaP73_ii` (ii); `MockTheta.N73.n73f_lemmaP73_iii` (iii); `MockTheta.N73.n73f_lemmaP73`; `lean/MockTheta/N73FP73.lean`; status proved.
- **Statement:** (i) if c·F⁺ is a finite sum of exponentials then (cW)·F⁺ = 0; (ii) 𝒵W = 𝒵, and c·F⁺ is such a sum only if it is 0; (iii) c·F⁻ = 0 for c ∈ 𝒵.
- **Scope:** as in the text.
- **Verdict:** matches.

## v94 Theorem 97

- **Lean:** `MockTheta.N73.n73f_theorem97`; `lean/MockTheta/N73FObs.lean`; status proved.
- **Statement:** g = −f, that is P₁(Q) = −Ĝ(−1) and P₃(Q) = −Q⁻¹Ĝ(−1/Q).
- **Scope:** as in the text.
- **Verdict:** matches.

## v95 Theorem 98

- **Lean:** `MockTheta.N73.n73f_theorem98`; `lean/MockTheta/N73FT98.lean`; status proved.
- **Statement:** U(τ + 1) = diag(e(11/60), e(59/60))U(τ) and U(−1/τ) = NU(τ), N = (2/√5)[−s₂, s₁; s₁, s₂].
- **Scope:** as in the text.
- **Verdict:** matches.

## v95 Theorem 99

- **Lean:** `MockTheta.N73.n73f_theorem99`; `lean/MockTheta/N73FObs.lean`; status proved.
- **Statement:** P₁(Q) = −Ĝ(−1), P₃(Q) = −Q⁻¹Ĝ(−1/Q).
- **Scope:** as in the text.
- **Verdict:** matches.

## v96 Theorem 101

- **Lean:** `MockTheta.N73.n73f_theorem101` (Im x > 0); `lean/MockTheta/N73FT101.lean`; status partial.
- **Statement:** the three relations for 2πiν₀^{el}I(v), −2πiν₀^{el}pI(v + 1/b) and 2πiν₀^{el}[p²I(v) − pI(v − 1/b)] at j = 1, 2.
- **Scope:** Im x > 0 only (the text: x ∈ ℂ′, and the case below the axis is Observation M10).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_theorem101_whole`: now whole. Status proved; matches.

## v99 Theorem 108

- **Lean:** `MockTheta.N73.n73f_theorem108_a` (a); `MockTheta.N73.n73f_theorem108_c` (c); `MockTheta.N73.n73f_theorem108_b` (b); `MockTheta.N73.n73f_theorem108`; `lean/MockTheta/N73FT108.lean`, `lean/MockTheta/N73FT108W.lean`, `lean/MockTheta/N73FT98.lean`; status proved.
- **Statement:** (a) Φ̂_{a,b} = Φ_{a,b} for α, β odd; (b) U_k(τ + 1) = D_kU_k(τ), U_k(−1/τ) = W_kU_k(τ); (c) W_k symmetric, W_k² = 1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v101 Observation M12

- **Lean:** `MockTheta.N74.n74_c_observationM12`; `lean/MockTheta/N74CWrap.lean`; status proved.
- **Statement:** σ*(q) = −2(q; q)∞Σ_{c,d≥1}q^{c(2d−1)}/(q; q)_{c+d−1}.
- **Scope:** as power series.
- **Verdict:** matches.

## v102 Corollary 7

- **Lean:** `MockTheta.N74.n74_c_corollary7`; `lean/MockTheta/N74CWrap.lean`; status proved.
- **Statement:** P₁(Q), P₃(Q) as the contour integrals ½(Q)∞³(2πi)^{−1}∮θ(t²)/(θ(t)²(t; Q)∞)dt and the same with 1/t.
- **Scope:** as in the text.
- **Verdict:** matches.

## v109 Observation M17

- **Lean:** `MockTheta.N74.n74_c_observationM17`; `lean/MockTheta/N74CWrap.lean`; status proved.
- **Statement:** the contour integral of Φ_b(y)e^{−πiy²/2 + 2πiuy} as −ib e^{−πic_b²/2 + 2πiuc_b}((q)∞/(q̃)∞)[EẼ + EÕ + OẼ − OÕ].
- **Scope:** 0 < φ < π/2 − arg b, as in the text.
- **Verdict:** matches.

## v112 Corollary 10

- **Lean:** `MockTheta.N74.n74_c_corollary10`; `lean/MockTheta/N74CCor10.lean`; status proved.
- **Statement:** (†) holds iff R̂ = N₂ (N₂ = mN₁ + ĉ), and both hold.
- **Scope:** with Theorem 145 of v150 (already formalised) for "both hold".
- **Verdict:** matches.

## v130 Lemma P106

- **Lean:** `MockTheta.N74.n74_c_lemmaP106`; `lean/MockTheta/N74CP106.lean`; status proved.
- **Statement:** log(−Pe^u; P²)∞ = −Li₂(−e^u)/(2ε) − Σβ_nε^{n−1}Li_{2−n}(−e^u) + r_N with |r_N| ≤ ((2ε)^{N−1}/N!)|B_N|M_N.
- **Scope:** all real u, ε > 0, even N ≥ 2.
- **Verdict:** matches.

## v212 Lemma P248

- **Lean:** `MockTheta.N71.n71_b_P248_a` (a); `MockTheta.N71.n71_b_P248_b` (b); `MockTheta.N71.n71_b_P248_c` (c); `lean/MockTheta/N71BP248.lean`; status proved.
- **Statement:** (a) f_i analytic near Ḡ_i, |f_i′| ≤ 6, |f_i| > ρ_G on ∂G_i, x₀ the only (double) zero; (b) the coordinate 𝗌 and its inverse; (c) |u + π/2| ≥ 0.1507 on Ḡ_i.
- **Scope:** kernel-checked certificates; (b) for every 0 < ρ_G ≤ 0.3855; (c) with 0.1507: the text had 0.1508, but π/2 − 1.42 = 0.150796 (corrected in v212, v218, v219 on 24 Dec 2026; nothing changes).
- **Verdict:** matches (after the correction).

## v212 Lemma P250

- **Lean:** `MockTheta.N71.n71_b_P250_a` (a); `lean/MockTheta/N71BP248.lean`; status partial.
- **Statement:** (a) 𝔟_i is analytic and bounded on |σ| ≤ 0.28.
- **Scope:** (a) only.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `021ecd9`):** `n71_h_P250_b`, `n71_h_P250_c`, `n71_h_P250` add (b) (error C·t^{−1}e^{−κ₀ϰ}) and (c) (with t^{−2}). Status proved; matches.

## v218 Corollary 82

- **Lean:** `MockTheta.N71.n71_f_corollary82b` (b, given Lemmas P271 and P250); `lean/MockTheta/N71FFinal.lean`; status partial.
- **Statement:** (b) under (L1), −2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w}).
- **Scope:** given P271 and P250 as for Theorem 231; (L1) a hypothesis on arbitrary sequences; (a) is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n71_z_corollary82b`: (b) given only Lemma P250 (c). Still partial; matches.
- **Re-review (24 Dec 2026, `021ecd9`):** `n71_z_C82b`: (b) under (L1) alone (a hypothesis, as in the text). Still partial ((a) not stated); matches.
- **Re-review (24 Dec 2026, `3aa5fe2`–`b2d8cc9`):** `n75_b2_C82a_Z`, `n75_b2_C82_Z` add (a): c(n) = C_J(n) + O(n^{−1/2}e^{w}) and limsup|c(n) − C_J(n)|√n e^{−w} = (a₊ + a₋)/√2; (b) under (L1) as a hypothesis, as in the text. Status proved; matches.

## v218 Lemma P269

- **Lean:** `MockTheta.N71.n71_b_P269_a` (a); `lean/MockTheta/N71BP248.lean`; status partial.
- **Statement:** (a) |f| ≥ 0.3855 on ∂G_i, winding number 2, hence P248 with ρ_G = 0.3855 and 𝔟_i bounded on |ξ| ≤ 0.385.
- **Scope:** (a) only, by kernel-checked certificate.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n71_c_P269b` … `n71_z_P269` prove (b)–(e) by quadtree certificates checked by the kernel; (b) with 8.91° ≤ arg p̂ ≤ 8.92°. Status proved; matches.

## v218 Theorem 231

- **Lean:** `MockTheta.N71.n71_f_theorem231` (given Lemmas P271 and P250); `lean/MockTheta/N71FFinal.lean`; status partial.
- **Statement:** c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J(n)}β_j𝔅^{½}_j(A₁, n)] + F₄(n) + O(n^{−1}e^{√(Vn)/2}), J(n) = ⌊√n/2⌋, explicit constant for n ≥ 1.
- **Scope:** given Lemma P271 (b), the factorial bound of P271 (a) and Lemma P250 (with ρ = 0.28, σ₁ = 0.2, κ₀ ≥ 0.157); P267 (b), Corollary 81 proved. Near ±i Lean uses Theorem 227 instead of Theorem 230 (b) and a horizontal ray for the Hankel contour; every exponent stays ≤ 0.1265 < V/8, so the statement is the text's.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `732f7f2`–`e3932fc`):** `n71_z_theorem231` holds given only Lemma P250 (c) of v212. Still partial; matches.
- **Re-review (24 Dec 2026, `021ecd9`):** `n71_z_T231` is unconditional. Status proved; matches.

## v227 Lemma P288

- **Lean:** `MockTheta.N76.n76_P288`; `lean/MockTheta/N76EP288.lean`; status proved.
- **Statement:** (a) ∫_H 𝔦z̃₀ⁿ = (−i)ⁿp^{−n(n−1)/2}c₀^{−1}g_{i(−1)ⁿ}(τ); (b) the integral forms of K₊, K₋, K₊ + iK₋; (c) K₋ = −ipc₀∫_H𝔑.
- **Scope:** Re τ > 0, as in the text.
- **Verdict:** matches.

## v227 Lemma P289

- **Lean:** `MockTheta.N76.n76_P289b` (b); `MockTheta.N76.n76_P289c` (c); `lean/MockTheta/N76EP289.lean`, `lean/MockTheta/N76EP292.lean`; status partial.
- **Statement:** (b) 𝔅_φ analytic on S_φ, the continuations of Li₂(e^{iû}) and (1 − e^{iû})^{−1/2}, the product formula and the form of 𝔑, Ψ″; (c) |𝔅_φ − 1| ≤ C_ℓ|τ| and |e^{iu/2}(1 − z)^{−1/2}| ≤ C_ℓ on ℒ′.
- **Scope:** (b), (c) (C_ℓ for every 0 < ℓ₀ ≤ ℓ); (a) (the poles of 𝔐, 𝔑) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** (a) the poles exactly at û = 2πk − 2jτi, simple, the rest removable; (b) for every 0 < φ < π/2; (c) for |τ| ≤ ½ (the text's bounds on ℒ′). Status proved; matches.

## v228 Lemma P292

- **Lean:** `MockTheta.N76.n76_P292c` (c); `lean/MockTheta/N76EP292.lean`; status partial.
- **Statement:** (c) |E(û, re^{iθ})| ≤ c_ℓe^{2(c_ℓr)^{1/2}} and |𝔅_θ(û) − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a} when the line keeps distance ℓ from 2πℤ.
- **Scope:** (c) only, any τ and θ with a > 0.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** (a), (b), (d) added. Status proved; matches.

## v228 Lemma P295

- **Lean:** `MockTheta.N76.n76_P295`; `lean/MockTheta/N76EP295.lean`; status proved.
- **Statement:** Laplace's method on [−δ, δ] to all orders with a τ-dependent amplitude: ∫𝒜e^{−𝔣/τ} = (2πτ/β)^{1/2}(Σ_{j<K}γ_jτ^j + r), |r| ≤ C|τ|^K.
- **Scope:** as in the text.
- **Verdict:** matches.

## v15 Lemma 4′

- **Lean:** `MockTheta.N73.n73g_lemma4` (the expansion); `lean/MockTheta/N73GLemma4.lean`; status partial.
- **Statement:** the expansion in the window: e^{t/8 + μt}H(s)e^{λw} = h₀(s)[Σ_{m≤N}tᵐP_m(s) + E], |E| ≤ C|t|^{N+1}(1 + |s|)^{2N+2} for |s| ≤ |t|^{−1/2}, with polynomials P_m of degree ≤ 2m, P₀ = 1, independent of t, x, ε (both ψ₁* and ψ₀*).
- **Scope:** on the sector of Theorem 2; partial because the rest of the text's Lemma 4′ (the moments over the ray and the identification with v13's formal series, "the conclusion") is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73g_lemma4_whole`: now whole. Status proved; matches.

## v30 Lemma E

- **Lean:** `MockTheta.N73.n73g_lemmaE`; `lean/MockTheta/N73GLemmaE.lean`; status proved.
- **Statement:** for x in a compact subset of {|arg b| < π/2 − δ₀}, |1/Φ_b(y)| ≤ C on the left half of the line y = se^{−iδ₀}, |e^{πiy²}/Φ_b(y)| ≤ C on the right half, and |1/(1 + e^{2πy/b})| ≤ C.
- **Scope:** as in the text.
- **Verdict:** matches.

## v38 Observation F1

- **Lean:** `MockTheta.N73.n73a_obsF1` (G and the first two equivalent forms); `lean/MockTheta/N73AThm33.lean`; status partial.
- **Statement:** below the axis G = ½(N + c𝒮N′) = ½(Θ₁, −Θ₇); equivalently N + c𝒮N′ = (Θ₁, −Θ₇) (0 above the axis) and N = ½[Θ̂ − c𝒮Θ̂(−1/τ)].
- **Scope:** G and the first two equivalent forms; the third form (in the original functions φ₀, φ₁) is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n73a_obsF1_third`, `n73a_obsF1_whole` add the third form (the other sides ½A(−1/r), −½B(−1/r)). Status proved; matches.

## v38 Observation F2

- **Lean:** `MockTheta.N73.n73a_obsF2` (vector form); `lean/MockTheta/N73AThm34.lean`; status partial.
- **Statement:** for Im x < 0, Ψ̂°(x) = −(Θ_B(4x), Θ_A(4x))ᵀ = −J₀Θ^{AB}(4x).
- **Scope:** the vector form (the component statements are not separately formalised).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73a_obsF2_whole`: now whole. Status proved; matches.

## v51 Corollary A

- **Lean:** `MockTheta.N73.n73a_corA`; `lean/MockTheta/N73AThm33.lean`; status proved.
- **Statement:** for Im τ < 0 the continued law has the solution ½Θ̂ = ½(Θ₁, −Θ₇) = κ∫_{−τ}^{i∞}ĝ(z)(z + τ)^{−1/2}dz, and no other.
- **Scope:** as in the text.
- **Verdict:** matches.

## v51 Corollary B

- **Lean:** `MockTheta.N73.n73a_corB` (laws and lower-limit derivative); `lean/MockTheta/N73AThm33.lean`; status partial.
- **Statement:** Ĥ = Φ̃ − R satisfies Ĥ(τ) = (−iτ)^{−1/2}𝒮Ĥ(−1/τ) and Ĥ(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})Ĥ(τ); Ĥ(τ) = H(−τ̄, τ) with ∂H/∂a at a = −τ̄ equal to κ(2i Im τ)^{−1/2}conj ĝ(τ).
- **Scope:** the laws, and the τ̄-derivative in the form of the derivative in the lower limit (the Wirtinger derivative ∂/∂τ̄ itself is not stated), hence partial; the interpretation as a mock modular form is not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73a_corB_whole`: now whole. Status proved; matches.

## v51 Theorem 33

- **Lean:** `MockTheta.N73.n73a_thm33`; `lean/MockTheta/N73AThm33.lean`; status proved.
- **Statement:** N(τ) = κ∫₀^{i∞}ĝ(z)(z + τ)^{−1/2}dz on ℂ ∖ (−∞, 0], κ = e^{−πi/4}/(2√120), ĝ = (g₁, −g₇).
- **Scope:** as in the text.
- **Verdict:** matches.

## v52 Lemma P5

- **Lean:** `MockTheta.N73.n73a_lemmaP5_i` (i); `lean/MockTheta/N73AThm34.lean`; status partial.
- **Statement:** (i) for Im x > 0, M(x) = 2κc₀(x)𝒮Π(−1/x).
- **Scope:** (i) only.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73a_lemmaP5_ii`, `MockTheta.N73.n73a_lemmaP5`: now whole. Status proved; matches.

## v52 Theorem 34

- **Lean:** `MockTheta.N73.n73a_thm34` (vector form); `lean/MockTheta/N73AThm34.lean`; status partial.
- **Statement:** for Im x < 0, Ψ̂°(x) = −M(x) + 2c₀(x)𝒮·½Θ^{AB}(−1/x) = −J₀Θ^{AB}(4x).
- **Scope:** the vector form.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73a_thm34_whole`: now whole. Status proved; matches.

## v53 Lemma P6

- **Lean:** `MockTheta.N73.n73a_lemmaP6`; `lean/MockTheta/N73AThm34.lean`; status proved.
- **Statement:** (i) c₀(x)𝒮Π(−1/x) = J₀Π(4x) for Im x > 0; (ii) M(x) = 2κJ₀Π(4x) on the cut plane.
- **Scope:** as in the text.
- **Verdict:** matches.

## v75 Theorem 71

- **Lean:** `MockTheta.N73.n73d_theorem71`; `lean/MockTheta/N73DT71.lean`; status proved.
- **Statement:** (a) Ψ[G₁] = (X + E(Z)σ^h)U₊ + YU₋ and these are all candidates; (b) Y = (−Q; Q)∞(½ + Λ) common to all; (c) the difference of two candidates and U₊ = (−Q; Q)∞(R₀, −QR₁); (d) Ψ[G] is the only candidate whose U₊-component is a power series without constant term, and G grows slowest.
- **Scope:** Im x < 0, as in the text.
- **Verdict:** matches.

## v89 Lemma P63

- **Lean:** `MockTheta.N73.n73e_lemmaP63`; `lean/MockTheta/N73EP63.lean`; status proved.
- **Statement:** for Im x < 0, ℬ₀(½) = 0 for all a.
- **Scope:** as in the text.
- **Verdict:** matches.

## v121 Lemma P101

- **Lean:** `MockTheta.N74.n74_d_lemmaP101`; `lean/MockTheta/N74DP101.lean`; status proved.
- **Statement:** for f holomorphic on Im x > 0, |x| < r₀, of modular growth, with |f| ≤ C|x|^{−B}e^{K/|t|} on arg x = π/2: limsup_{x→0, arg x = ε₁}|t|log|f(x)| ≤ K sin ε₁ for every ε₁ ∈ (0, π/2).
- **Scope:** with a sector Phragmén–Lindelöf proved in Lean.
- **Verdict:** matches.

## v168 Theorem 161

- **Lean:** `MockTheta.N74.n74_a_T161`; `lean/MockTheta/N74AT161.lean`; status proved.
- **Statement:** at q = ζe^{−t}, ζ of even order N: (i) ct e^{π²/(15N²t)} ≤ |E| and |Φ(e)| ≤ (C/t²)e^{π²/(15N²t)}; (ii) Φ(e)/E → Λ_e(ζ) for even e ≥ 0; (iii) Φ(e)/E → λ_e for all even e, with the recursion below 0, and f₁/f₀ → Λ₂/Λ₀ where Λ₀ ≠ 0.
- **Scope:** as in the text.
- **Verdict:** matches.

## v171 Lemma P165

- **Lean:** `MockTheta.N74.n74_b_lemmaP165_ab` (a and b); `lean/MockTheta/N74BP165.lean`; status partial.
- **Statement:** (a) C⁻¹t²e^{H_N/t} ≤ |τ_{m,n}| ≤ (C/t²)e^{H_N/t}; (b) H_N(u, v) ≤ π²/(6N²) − ½((u − u°)² + (v − u°)²), equality at u = v = u°.
- **Scope:** (a), (b); (c) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `e33af18`–`0322ed3`):** `n74_b_lemmaP165` adds (c), the tail bound (C/(εt³))e^{(π²/(6N²) − ε²/2)/t}. Status proved; matches.

## v172 Lemma P166

- **Lean:** `MockTheta.N74.n74_b_lemmaP166`; `lean/MockTheta/N74BP166b.lean`; status proved.
- **Statement:** (a)–(d) at odd order N: the integral approximation of log|(−q)_m|, the two-sided bound on |b_m| with k_N and its maximum π²/(60N²), the geometric bound and limit of T_n(e), and the closed forms of P_e.
- **Scope:** as in the text.
- **Verdict:** matches.

## v173 Theorem 167

- **Lean:** `MockTheta.N74.n74_b_theorem167`; `lean/MockTheta/N74BT168.lean`; status proved.
- **Statement:** |f(ζe^{−t})| ≤ (C/t⁴)e^{4π²κ_term/(N²t)}, so κ(ζ) ≤ κ_term at every root of unity.
- **Scope:** as in the text.
- **Verdict:** matches.

## v173 Theorem 168

- **Lean:** `MockTheta.N74.n74_b_theorem168`; `lean/MockTheta/N74BT168.lean`; status proved.
- **Statement:** for s₁ = s₂ = +1, f(e^{−t}) > 0, f ≤ (C/t⁴)e^{max H_odd/t} and t log f → max H_odd, so κ(1) = κ_term.
- **Scope:** as in the text.
- **Verdict:** matches.

## v174 Lemma P167

- **Lean:** `MockTheta.N74.n74_b_lemmaP167`; `lean/MockTheta/N74BT168.lean`; status proved.
- **Statement:** for every K > 0, Σ over a region S of |term(m, n)| ≤ (C/t⁴)e^{max(M, −K)/(N²t)} with M a bound of H on S, 0 < t ≤ 1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v218 Lemma P270

- **Lean:** `MockTheta.N71.n71_gp_P270_of_K` (given Lemma P269 (d)); `MockTheta.N71.n71_gp_P270`; `lean/MockTheta/N71GP270Main.lean`, `lean/MockTheta/N71GP270Tag.lean`; status proved.
- **Statement:** for 0.4 ≤ σ ≤ 8, g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}}e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ + ε], |ε| ≤ Ct^{−k}e^{−γ/|τ|}.
- **Scope:** 𝔟_i through the Morse coordinate of P248 (b) with ρ_G = 0.3855; first given P269 (d), then without hypotheses.
- **Verdict:** matches.

## v68 Corollary J

- **Lean:** `MockTheta.N73.n73b_corollaryJ`; `lean/MockTheta/N73BCorJ.lean`; status proved.
- **Statement:** (i) the solutions of the shape R^{2/3}ps(R) of y = −c·y(−1/·) + N₃₃ are F₃₃ + E(Z)θ₃χ₀𝔣^{−16}, E entire; (ii) |ω(−R)| ≤ (1 − |R|)^{−1}e^{2/ε}; (iii) F₃₃ is the only solution with |R^{−2/3}y| ≤ Ce^{κ/ε}, κ ≤ 25π²/12.
- **Scope:** given (W3) (the law of F₃₃, as a hypothesis on N₃₃), as in the text.
- **Verdict:** matches.

## v212 Lemma P249

- **Lean:** `MockTheta.N71.n71_h_P249_a` (a, with x⁺ and the angles α^± coarsely enclosed); `MockTheta.N71.n71_h_P249_b` (b); `MockTheta.N71.n71_h_P249_c` (c); `MockTheta.N71.n71_h_P249` (a and b and c, x⁺ and α^± coarsely enclosed); `lean/MockTheta/N71HP249.lean`; status partial.
- **Statement:** (a) the two real points x^± with |f_i| = 0.2, the angles α^±, 𝗌(x^±), δ < x⁺ − x₀ and κ₀ = (3/8)δ² = σ₁cos 2α⁻; (b) Re((Φ_i(u(𝗌)) − A₁)/τ) ≤ −κ₀ϰ on the two arcs; (c) the same bound for real x outside (x⁻, x⁺).
- **Scope:** (b), (c) for every σ ≥ 0 (the text: 0 ≤ σ ≤ λ); (a) with x⁺ and α^± enclosed more coarsely than the printed digits, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`f52d25f`) `MockTheta.N77.n77_qq_P249`: whole, with the digits x⁻, x⁺, 2α^±, δ, κ₀ to the stated places. Matches; whole.

## v71 Theorem 62

- **Lean:** `MockTheta.N73.n73b_theorem62_cd` (second parts of c and d); `lean/MockTheta/N73BT62.lean`; status partial.
- **Statement:** the second parts of (c) and (d): 0 < 𝔪(q) < 1 for 0 < q < 1, and 0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}.
- **Scope:** those two parts only; (a), (b), (e), (f) and the first parts of (c), (d) are not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73b_theorem62_a`, `MockTheta.N73.n73b_theorem62_b`, `MockTheta.N73.n73b_theorem62_c1`, `MockTheta.N73.n73b_theorem62_d1`, `MockTheta.N73.n73b_theorem62_e`, `MockTheta.N73.n73b_theorem62_f`, `MockTheta.N73.n73b_theorem62_c`, `MockTheta.N73.n73b_theorem62_d`, `MockTheta.N73.n73b_theorem62`: now whole. Status proved; matches.

## v219 Corollary 84

- **Lean:** `MockTheta.N75.n75_b2_C84` (given Theorem 232); `lean/MockTheta/N75B2C84.lean`; status partial.
- **Statement:** for c′ ≥ 0.4999: (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{c′√n}) iff −2p(n) = C_J(n) + O(e^{c′√n}).
- **Scope:** given Theorem 232 (not yet formalised) and (L1), as in the text.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_g_C84`, `MockTheta.N75.n75_i_C84`, `MockTheta.N75.n75_k_C84`: extended: given (L1) only (Theorem 232 and Lemma P273 now proved); (L1) is literature, as in the text. Still partial; matches.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `MockTheta.N77.n77_a_C84` is now the whole statement for every c′ ≥ 0.4999, with no hypothesis beyond the definitions of p and V₁ as coefficients. The inputs (L1) (proved in Lean at `81739cc`) and Lemma P273 are no longer assumed. Matches; whole.

## v220 Corollary 85

- **Lean:** `MockTheta.N75.n75_b2_C85a` (a, given Theorem 233); `MockTheta.N75.n75_b2_C85b` (b, given Theorems 232 and 233); `MockTheta.N75.n75_b2_C85` (given Theorems 232 and 233); `lean/MockTheta/N75B2C84.lean`; status partial.
- **Statement:** (a) c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n}); (b) (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n}).
- **Scope:** given Theorems 233 (and 232 for (b)) and (L1), as in the text; the theorems are not yet formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n75_b3_C85a`: (a) given (L1) only (Theorem 233 now formalised given (L1)). Still partial; matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_g_C85b`, `MockTheta.N75.n75_g_C85`, `MockTheta.N75.n75_i_C85b`, `MockTheta.N75.n75_i_C85`, `MockTheta.N75.n75_k_C85b`, `MockTheta.N75.n75_k_C85`: extended: both parts given (L1) only, as in the text. Still partial; matches.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `n77_a_C85a`, `n77_a_C85b` and `n77_a_C85`: (a) c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n}), (b) (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n}), with no hypothesis ((L1), Lemma P273 and Theorems 232, 233 are discharged). Matches; whole.

## v221 Corollary 88

- **Lean:** `MockTheta.N75.n75_b2_C88` (given Theorem 234); `lean/MockTheta/N75B2C84.lean`; status partial.
- **Statement:** for 20 ≤ Σ ≤ 70 the equivalence of (i) −2p(n) = C_J + S₆ + O(n^{−1}e^{x}) and (ii) 𝔄_Σ(n) = C_J + O(n^{−1}e^{x}), x = √(Vn)/3; (ii) for one Σ is (ii) for all; the same with o(n^{−1/2}e^{x}); and (i) through (L1).
- **Scope:** given Theorem 234 (with J = 1) and (L1), as in the text.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n75_b3_C88`: given (L1) only (Theorem 234 for J = 1 formalised). Still partial; matches.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `MockTheta.N77.n77_a_C88`: all four statements (the equivalence (i)⇔(ii) for 20 ≤ Σ ≤ 70, the independence of Σ, the o(n^{−1/2}e^{x}) version, and (i) in terms of c(n)), without (L1) and without assuming Theorem 234. Matches; whole.

## v224 Corollary 90

- **Lean:** `MockTheta.N75.n75_b2_C90c` (the formula for c of n); `MockTheta.N75.n75_b2_C90` (given the identity L1 and the bound of FMRS); `lean/MockTheta/N75B2C90.lean`; status partial.
- **Statement:** with κ = 17√(3V)/432, c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) + O(1/n)], the same for −2p(n) = 2V₄(n) and −V₃(n), and the phase form of the bracket.
- **Scope:** the formula for c(n) unconditionally (from Theorem 201 and Theorem 226, both formalised); the statements for p(n), V₄, V₃ with (L1) and the FMRS bound as hypotheses, as in the text (the tag counts these literature inputs as partial).
- **Verdict:** matches.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `MockTheta.N77.n77_a_C90` now assumes only the bound of Folsom–Males–Rolen–Storzer on V₁ (`hFMRS`) and the identities V₃ = (−1)ⁿV₁ + 2p, V₄ = −p (`hT`, `hV4`), and no longer (L1). In Lean V₃ and V₄ are sequences constrained only by these identities, so the statements for −V₃ and 2V₄ hold for the named functions given the identities. The second-order form of the bracket comes with the explicit error 3κ²/n. Matches; still partial (the FMRS bound and the identities are hypotheses).
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_t10_C90` (whole): the asymptotic form for c(n), −2p(n), 2V₄(n), −V₃(n) and the bracket bound 3κ²/n, with V₁, p, V₃, V₄ only as the coefficient sequences of their series. The KKSW identity T = v₁(−q) + 2P and the FMRS bound are now proved (`n77_zz_C90`, `n77_ss_C90` are the conditional steps). Unconditional, where the text assumes (L1) and the FMRS bound. Matches; whole.

## v97 Lemma P75

- **Lean:** `MockTheta.N73.n73f_lemmaP75`; `lean/MockTheta/N73FP75.lean`; status proved.
- **Statement:** in the setting of Lemma P71 with s = ½: Ψ(z) = 2L*₁(0) + O(|z|^c) as z → 0 in |arg z| ≤ π − δ for every 0 < c < 1, and Ψ(z) = O(|z|^{−C}) there for every 0 < C < 1.
- **Scope:** given the setting of P71 as hypotheses (as in the text, "given Lemma P71", itself formalised).
- **Verdict:** matches.

## v98 Lemma P77

- **Lean:** `MockTheta.N73.n73f_lemmaP77_i` (i); `MockTheta.N73.n73f_lemmaP77_ii` (ii); `MockTheta.N73.n73f_lemmaP77`; `lean/MockTheta/N73FP75.lean`; status proved.
- **Statement:** (i) the complete expansion Ψ(z) = Σ_{k<K}C_kz^k + O(|z|^K) with the C_k of (i); (ii) L_ε(−k) = 0 for k ≡ ε mod 2 and C_k = ½((2πi)^k/k!)L_{k+1}(−k) = ((2πi)^k/k!)D⁺(−k).
- **Scope:** (i), (ii) as in the text; **(iii)**, D⁺(−k) = (−1)^{k+1}(2k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1), is not stated, although the status is proved (request below).
- **Verdict:** matches (i), (ii); status should be partial unless (iii) is added.
- **Re-review (24 Dec 2026, `3dbc21e`):** status now partial, (i), (ii) stated, (iii) named as missing; the request is done. Matches.
- **Re-review (24 Dec 2026, `e33af18`–`0322ed3`):** `n73f_lemmaP77_iii`, `n73f_lemmaP77_whole` add (iii) for every k ≥ 0, with L_{k+1}(k + 1) the continued L-value (so the convergence caveat of the text for k = 0 is handled by the continuation). Status proved; matches.

## v69 Lemma P30

- **Lean:** `MockTheta.N73.n73c_lemmaP30`; `lean/MockTheta/N73CP30.lean`; status proved.
- **Statement:** at τ = 1 − 1/w, Im w ≥ 1: the expansions of u and ũ through κ̂𝒰 with the leading terms −18q_w^{11/60}, −6q_w^{−1/60}, −24q_w^{11/60}, O(q_w^{59/60}); |v⁽⁰⁾|, |v⁽¹⁾| ≤ C|w|^{1/2}e^{πY/30}; |det(v⁽⁰⁾, v⁽¹⁾)| ≥ c|w|e^{−πY/3}.
- **Scope:** with (RR), (W) proved.
- **Verdict:** matches.

## v85 Observation M3

- **Lean:** `MockTheta.N73.n73f_obsM3` (given Theorem 103 and Theorem 104 (c)); `lean/MockTheta/N73FT105.lean`; status partial.
- **Statement:** for every k the non-tangential limits of Ĝ(−Qᵏ) at a root of unity ζ are the finite sums of the member at q = 1/ζ, z = −q^{−k}.
- **Scope:** given Theorem 103 and Theorem 104 (c) (the limits for k = 0, −1), through Theorem 105.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n73f_obsM3_full`: now given Theorem 103 only (Theorem 104 (c) proved). Still partial; matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_obsM3_lat`: now whole. Status proved; matches.

## v97 Theorem 104

- **Lean:** `MockTheta.N73.n73f_theorem104_a` (a for vectors as in Lemma P71, given the decay of F); `lean/MockTheta/N73FT104.lean`; status partial.
- **Statement:** (a) at every rational x₀ the non-tangential limits of F from above and below exist and are equal; at x₀ = 0 the limit is Ψ(0) = 2L*₁(0).
- **Scope:** for every vector as in Lemma P71 with s = ½, given the exponential decay of F for |Im z| ≥ 1 (the text takes it from Lemma P74 (v)); (b) at x₀ = h/k and (c) are not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n73f_theorem104` proves (a)–(c) for the actual halves F₁, F₃ of U (decay of F proved). Status proved; matches.

## v97 Theorem 105

- **Lean:** `MockTheta.N73.n73f_theorem105` (given Theorem 103 and Theorem 104 (c)); `lean/MockTheta/N73FT105.lean`; status partial.
- **Statement:** if u_k satisfies the three-term rule eventually along a filter with Q → ζ, and u₀, u₋₁ tend to the finite sums at q = ζ⁻¹, then every u_k tends to 𝒢(−ζᵏ; ζ⁻¹).
- **Scope:** given the limits for k = 0, −1 (Theorems 103, 104 (c)), for any filter.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n73f_theorem105_full`: given Theorem 103 in analytic form only (u₀ = −P₁, u₋₁ = −QP₃), in every cone. Still partial; matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_theorem105_lat`: now whole. Status proved; matches.

## v98 Theorem 106

- **Lean:** `MockTheta.N73.n73f_theorem106_a` (a and b at 0, for vectors as in Lemma P71, given the decay of F); `lean/MockTheta/N73FT106.lean`; status partial.
- **Statement:** (a) at every rational x₀ the full non-tangential expansions of F from above and below; (b) at x₀ = 0, C_k(0) = ((2πi)^k/k!)D⁺(−k) and the expansion in every cone.
- **Scope:** for vectors as in Lemma P71, given the decay of F; (b) at x₀ ≠ 0 and (c) are not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73f_theorem106` proves (a)–(c) for the actual halves F₁, F₃. Status proved; matches.

## v159 Observation M39

- **Lean:** `MockTheta.N74.n74_a_M39` (two factors 1/(−q)); `lean/MockTheta/N74AT156.lean`; status partial.
- **Statement:** for two factors 1/(−q): at a root of odd order, lim_{ρ→1}f(ρζ) = f°(ζ), f bounded on the radius.
- **Scope:** the case of two factors (Theorem 156); the other cases of the observation are not stated.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`b8d0ab9`) `n77_uu_M39`: for the 494 census functions bounded at the roots of odd order (count kernel-checked), boundedness and the radial limit f°(ζ) at every primitive root of odd order. This is given the census table, which Lean takes as data. Matches the stated part.

## v164 Observation M42

- **Lean:** `MockTheta.N74.n74_a_M42` (c exponent and d); `lean/MockTheta/N74AObs.lean`; status partial.
- **Statement:** at q = −e^{−t}: t log|d259| → π²/60 and d259/f₀ → 3 + √5.
- **Scope:** the exponent of (c) and (d).
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`f06cb61`) `MockTheta.N77.n77_ii_obsM42`: whole: (a), (b), the power t^{−1/2} in (c) and (d) are now proved. Matches; whole.

## v165 Observation M43

- **Lean:** `MockTheta.N74.n74_a_M43`; `lean/MockTheta/N74AObs.lean`; status proved.
- **Statement:** at q = −e^{−t}: f₁/f₀ → −φ, (X − 2f₀ + 2f₁)/(tf₀) → 6φ + 4, X/f₀ → 3 + √5.
- **Scope:** as in the text.
- **Verdict:** matches.

## v165 Theorem 156

- **Lean:** `MockTheta.N74.n74_a_T156`; `lean/MockTheta/N74AT156.lean`; status proved.
- **Statement:** at odd order N, two factors 1/(−q; q), positive definite form: the terms of f(ρζ) are ≤ Cθ^{⌊m/N⌋+⌊n/N⌋} uniformly in ρ₀ ≤ ρ < 1; hence f is bounded on the radius and tends to f°(ζ).
- **Scope:** as in the text.
- **Verdict:** matches.

## v166 Corollary 33

- **Lean:** `MockTheta.N74.n74_a_C33`; `lean/MockTheta/N74AC33.lean`; status proved.
- **Statement:** under (H) at q = −e^{−t}: d259/f₀ = 2 − 2ρ + (4 − 6ρ)t + O(t²).
- **Scope:** as in the text.
- **Verdict:** matches.

## v166 Observation M44

- **Lean:** `MockTheta.N74.n74_a_M44` (b); `lean/MockTheta/N74AObs.lean`; status partial.
- **Statement:** (b) the expansion of Theorem 158 for d259 at every root of even order 2M, error Ct^{⌊(J+M)/(2M)⌋−2}e^{π²/(15(2M)²t)}.
- **Scope:** (b) only.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`0cc7ee6`, `7eeccf9`) `n77_ii_obsM44` and `MockTheta.N77.n77_ll_obsM44`: (a) at every primitive root of unity of any order (the roots of odd order added) and (b) at every root of even order. Matches; whole.

## v166 Theorem 158

- **Lean:** `MockTheta.N74.n74_a_T158` (the error bounds); `lean/MockTheta/N74AT158.lean`; status partial.
- **Statement:** the two error bounds at q = −e^{−t} for 𝔉_B(2r − 1, e) and 𝔉_A(2k₀ − 1, e) with t^{⌈J/2⌉−2}, t^{⌈J/2⌉−3}.
- **Scope:** the error bounds; the identification of the expansions as asymptotic series (the rest of the statement) is not stated separately.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`1a9aada`) `MockTheta.N77.n77_rr_T158`: whole, now with the divergence of the class (1, 1, 2) series for every 0 < |q| < 1. Matches; whole.

## v167 Corollary 34

- **Lean:** `MockTheta.N74.n74_a_C34`; `lean/MockTheta/N74AC34.lean`; status proved.
- **Statement:** (i) d259/f₀ → 3 + √5 and the next term; (ii) the limits λ(e) and the limits of 𝔉_B, 𝔉_A over f₀, with the twelve census values; (iii) t log|𝔉| → π²/60.
- **Scope:** as in the text.
- **Verdict:** matches.

## v167 Theorem 159

- **Lean:** `MockTheta.N74.n74_a_T159`; `lean/MockTheta/N74AT159.lean`; status proved.
- **Statement:** at q = −e^{−t}: f₁/f₀ → −φ; f₀ < 0 for small t and ct^{1/2}e^{π²/(60t)} ≤ |f₀| ≤ (13/t²)e^{π²/(60t)}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v168 Corollary 35

- **Lean:** `MockTheta.N74.n74_a_C35`; `lean/MockTheta/N74AC35.lean`; status proved.
- **Statement:** at even order N = 2M: the limits of 𝔉_B/E and 𝔉_A/E through λ_{e∓2j}, the exponent π²/(15N²) where the limit is nonzero, and Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v168 Theorem 160

- **Lean:** `MockTheta.N74.n74_a_T160`; `lean/MockTheta/N74AT160.lean`; status proved.
- **Statement:** at even order N: the error bounds (B), (A) with t^{ν(J)−2}, t^{ν(J)−3}, ν(J) = ⌊(J + M)/N⌋.
- **Scope:** as in the text.
- **Verdict:** matches.

## v186 Observation M70

- **Lean:** `MockTheta.N75.n75_obsM70_algebra` (the algebra); `MockTheta.N75.n75_obsM70` (given Theorem 156); `lean/MockTheta/N75ACor51.lean`; status partial.
- **Statement:** at odd N the series Σa_mV_e^{(m)} converges at q = ζ with the sum −2Ψ°V_e° + 2Σ_{m<N}a_mV_e^{(m)}; given Theorem 156, it equals lim f_e(ζe^{−t}), and Ψ°, V_e° are the radial limits.
- **Scope:** the algebra unconditionally, the identification given Theorem 156 (formalised).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_h_obsM70`: now whole. Status proved; matches.

## v186 Observation M71

- **Lean:** `MockTheta.N75.n75_obsM71` (the size of Ψ°); `lean/MockTheta/N75AObs.lean`; status partial.
- **Statement:** the size of Ψ°: Ψ°(e(−1/N)) = −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2}) for odd N.
- **Scope:** that part only (the text: the size of Ψ° is Corollary 54 of v193); the V_e° columns are verified only.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`3e9293c`) `n77_ll_obsM71`: the sizes of Ψ°, V₋₁° and V₁°, with the explicit bounds |V₋₁° + N/2| ≤ 27N^{3/4}, |V₁° − N/2| ≤ 28N^{3/4} for N ≥ 257 (Kusmin–Landau type bounds). Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_h8_obsM71`: (1) Ψ° at odd N with O(N^{−1/2}); (2) V∓₁° = ∓N/2 + O(N^{1/2}) with 64, 65 for N ≥ 257; (3) 4Ψ°V° = ±(2/3)wN^{3/2}e^{iπN/3} + O(N); (4) the radial limit formula. Matches; still in part (the tables).

## v187 Observation M72

- **Lean:** `MockTheta.N75.n75_obsM72_value` (the value of Ψ); `MockTheta.N75.n75_obsM72_size` (the size of Ψ); `lean/MockTheta/N75ACor51.lean`, `lean/MockTheta/N75AObs.lean`; status partial.
- **Statement:** the value 2Σ_{i<M}(−1)^i(−ζ; ζ)_i of the radial limit of Ψ at even order, and its size −e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2}).
- **Scope:** those two parts.
- **Verdict:** matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_c9_obsM72`: everything but the tables and numerical checks: (1) the radial limit at even N; (2) Ψ at even N; (3) the four constants 128, 130, 220, 230 at odd N ≥ 257 for e = −1, 1, 3, 5; (4) Δ_e exactly, (5) its size, (6) Δ_e ∼ ±2NΨ; (7) the unsigned sum (N/√2)e(−N/48) + O(1) and Cohen's σ = −√2N e(−N/48) + O(1). Matches; in part only for the tables.

## v187 Theorem 193

- **Lean:** `MockTheta.N75.n75_thm193` (given Theorem 156); `lean/MockTheta/N75ACor51.lean`; status partial.
- **Statement:** at odd order N, φ(ζ) = 2Σ_{m<N}a_mV_e^{(m)} − 2Ψ°V_e° = Σ_{−N≤m<0}a_mV_e^{(m)} + 4Ψ°V_e°, with the second sum as 2Σ(−1)^i(−ζ; ζ)_i(V_{−e}^{(i)} − 1).
- **Scope:** given Theorem 156 (formalised in this batch; the tag still says given).
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_h_thm193`: now whole. Status proved; matches.

## v191 Corollary 51

- **Lean:** `MockTheta.N75.n75_cor51a` (a); `MockTheta.N75.n75_cor51b` (b, given Theorem 156); `MockTheta.N75.n75_cor51` (given Theorem 156); `lean/MockTheta/N75ACor51.lean`; status partial.
- **Statement:** (a) the radial limit of Ψ is minus the sum of the a_m over negative indices (finite at even order, summed as 1/(1 + 2) at odd order); (b) at odd N, lim f_e = Σ_{−N≤m<0}a_mV_e^{(m)} + 4(lim Ψ)(lim V_e).
- **Scope:** (b) given Theorem 156.
- **Verdict:** matches.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N75.n75_h_cor51b`, `MockTheta.N75.n75_h_cor51`: now whole. Status proved; matches.

## v191 Theorem 199

- **Lean:** `MockTheta.N75.n75_thm199`; `lean/MockTheta/N75AThm199Exp.lean`; status proved.
- **Statement:** at even order N, Ψ(ζe^{−t}) = 1 − Σ_{j<NJ}(−1)^jq^{j+1}(−q)_j + O(t^{J−1/2}); the limit 2Σ_{i<M}(−1)^iP(i) and the full asymptotic expansion.
- **Scope:** as in the text.
- **Verdict:** matches.

## v191 Theorem 200

- **Lean:** `MockTheta.N75.n75_thm200`; `lean/MockTheta/N75AThm200.lean`; status proved.
- **Statement:** at odd order N, Σa_m converges at ζ and lim Ψ(ζe^{−t}) = (2/3)Σ_{i<N}(−1)^i(−ζ; ζ)_i = Ψ°(ζ); at ζ = 1 the limit is 2/3.
- **Scope:** as in the text.
- **Verdict:** matches.

## v193 Corollary 54

- **Lean:** `MockTheta.N75.n75_cor54a` (a, the exact form); `MockTheta.N75.n75_cor54b` (b); `MockTheta.N75.n75_cor54c` (c); `lean/MockTheta/N75ACor54.lean`; status partial.
- **Statement:** (a) the exact form Ψ(e(−1/N))e(−1/(24N)) = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N); (b), (c) the finite sums at even and odd N.
- **Scope:** (a) in its exact form (the O-statement that follows from the size of Λ is not separately stated), (b), (c).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** (a) with the expansion 2/3 + (5πi/54)N⁻¹ + O(N⁻²) uniform in N. Status proved; matches.

## v193 Theorem 202

- **Lean:** `MockTheta.N75.n75_thm202` (the Dawson series); `lean/MockTheta/N75AThm202.lean`; status partial.
- **Statement:** for Re τ > 0, q^{1/24}Ψ(q) = (4/√α)Σ_{k≥1}sin(πk/3)F(πk/√α), α = 3τ/2, F Dawson's function (as the limit of partial sums).
- **Scope:** the Dawson series; the further statements of §0 item 2 are not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds the principal-value integral form. Status proved; matches.

## v193 Theorem 203

- **Lean:** `MockTheta.N75.n75_thm203` (the limit formula); `lean/MockTheta/N75AThm203.lean`; status partial.
- **Statement:** at ζ = e(−h/N), y = N/h: the erfc series converges, the radial limit exists and Ψ(ζ)ζ^{1/24} = −2e^{iπ/4}(y/3)^{1/2}𝒢(N, h) + Λ(y).
- **Scope:** the limit formula; the bounds on Λ of §0 item 3 are not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds the analyticity of Λ and its asymptotic series. Status proved; matches.

## v202 Observation M80

- **Lean:** `MockTheta.N75.n75_c1_obsM80`; `lean/MockTheta/N75C1M80.lean`; status proved.
- **Statement:** 𝒯ψ_r = x^{1−r}(1 − q^r x^{2r})/(1 − qx²) for the linear map 𝒯 on Laurent polynomials in x⁻¹.
- **Scope:** as in the text.
- **Verdict:** matches.

## v206 Observation M83

- **Lean:** `MockTheta.N75.n75_c1_obsM83`; `lean/MockTheta/N75C1M83.lean`; status proved.
- **Statement:** N₃(Q) = ½[Σ_{|j|>3|n|} + ½Σ_{|j|=3|n|, n≠0}](−1)^{n+j+1}Q^{j²−3n²}.
- **Scope:** as power series.
- **Verdict:** matches.

## v211 Lemma P244

- **Lean:** `MockTheta.N75.n75_c1_P244_a` (a); `MockTheta.N75.n75_c1_P244_b` (b); `MockTheta.N75.n75_c1_P244`; `lean/MockTheta/N75C1P244.lean`; status proved.
- **Statement:** (a) ρ̂_i, E_i analytic and bounded near U × {|s| ≤ 1}; (b) 1/(z; Q)∞ = (1 − z)^{−1/2}e^{Li₂(z)/(2τ)}[1 + ∫₀¹e^{−s/τ}E_i ds + η], |η| ≤ Ce^{−ϰ}, bracket bounded.
- **Scope:** 0 < t ≤ ½, |σ| ≤ λ, as in the text.
- **Verdict:** matches.

## v212 Observation M85

- **Lean:** `MockTheta.N75.n75_c1_obsM85`; `lean/MockTheta/N75C1M85.lean`; status proved.
- **Statement:** for A = B = 0 the recipe's coefficients are those of exp(ΣB_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!); at s = 1/3, a₁ = 1/24, a₂ = 1/1152, a₃ = −859/414720.
- **Scope:** exact.
- **Verdict:** matches.

## v214 Lemma P255

- **Lean:** `MockTheta.N75.n75_c1_P255_c` (c); `MockTheta.N75.n75_c1_P255_a` (a); `MockTheta.N75.n75_c1_P255_b` (b); `MockTheta.N75.n75_c1_P255`; `lean/MockTheta/N75C1P255.lean`; status proved.
- **Statement:** (a) the saddles at q = 1 and their values (A₀ + 2π²ℤ) ∪ (9π²/20 + 2π²ℤ); (b) at q = −1, (A₁ + π²ℤ) ∪ (Ā₁ + π²ℤ); (c) the nearest distances 2π²/5, 8π²/5 and V, π².
- **Scope:** as in the text.
- **Verdict:** matches.

## v215 Lemma P257

- **Lean:** `MockTheta.N75.n75_c1_P257`; `lean/MockTheta/N75C1P257.lean`; status proved.
- **Statement:** (a)–(d): the factorisation of 1/(w; −Q)∞, the expansion of its logarithm with R⁽⁴⁾ and its bounds, and the further parts as printed.
- **Scope:** τ ∈ 𝒮, as in the text.
- **Verdict:** matches.

## v216 Corollary 78

- **Lean:** `MockTheta.N75.n75_c1_cor78` (the closed forms of d₀², d₁/d₀ and d₂/d₀); `lean/MockTheta/N75C1Cor78.lean`; status partial.
- **Statement:** the closed forms d₀² = 3/2 − √5/10 + i(√3/2 + √15/10), d₁/d₀ = −11√5/40 − i√3/20, d₂/d₀ = 4089/3200 + 17i√15/160.
- **Scope:** the closed forms (the text: verified to 10⁻⁴⁰; Lean proves them exactly); the numerical value of d₀ is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds the numerical value d₀ = 1.2379918 + 0.5061922i. Status proved; matches.

## v83 Lemma P49

- **Lean:** `MockTheta.N73.n73d_lemmaP49`; `lean/MockTheta/N73DP49.lean`; status proved.
- **Statement:** for Im x < 0: (a) L j₀ = 1, L i₀ = L i₁ = 0; (b) the three shift relations; (c) Φ[g] has period 1 and L Φ[g] = 1 for g solving the q-difference equation, 𝒦[n] has period 1 and L 𝒦[n] = 0 for the homogeneous one.
- **Scope:** with Proposition Q (i) of v30 (formalised).
- **Verdict:** matches.

## v88 Theorem 89

- **Lean:** `MockTheta.N73.n73d_theorem89` (given Lemma P59); `lean/MockTheta/N73DT89.lean`; status partial.
- **Statement:** for Im x < 0, κ̂ > −½, −E ∉ q^ℕ₀, every direction α ∉ ℤ + xℤ and a ∉ ½ − α + ℤ + xℤ: f_μ(z) = Φ_y[g_ν](a) with μ = e^{2πiα}, ν = e^{2πiα/x}.
- **Scope:** given Lemma P59 (𝒦_y[n_P] = κ·n_Q, as a hypothesis); the existence of the admissible line is proved.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `32161af`–`17ca265`):** `n73d_theorem89_full`: Lemma P59 discharged (through Lemma P50, which uses Theorem 64 of v73, formalised); no hypothesis beyond the text's. Status proved; matches.

## v70 Lemma P32

- **Lean:** `MockTheta.N73.n73c_lemmaP32`; `lean/MockTheta/N73CT59d.lean`; status proved.
- **Statement:** a pair (A, B) of the shape with (H_F) is A = α₀(−𝔥, 𝔤)ᵀ + α₁D(−𝔥, 𝔤)ᵀ, B = β₀(𝔥, 𝔤)ᵀ + β₁D(𝔥, 𝔤)ᵀ with the stated shapes, leading coefficients b/12, 5b, and the relations between α_i(τ) and β_i(σ).
- **Scope:** as in the text.
- **Verdict:** matches.

## v70 Theorem 59

- **Lean:** `MockTheta.N73.n73c_theorem59`; `lean/MockTheta/N73CT59d.lean`; status proved.
- **Statement:** the solutions of (H_F) of the shape are c(A_h, B_h), those of (H_Ψ) are c(A_h, diag(1, −1)B_h), with the leading terms of A_h, B_h.
- **Scope:** by a valence argument on Γ₀(2), as in the text.
- **Verdict:** matches.

## v70 Theorem 60

- **Lean:** `MockTheta.N73.n73c_theorem60`; `lean/MockTheta/N73CT60.lean`; status proved.
- **Statement:** the solutions of (F) are (A^f + cA_h, B^F + cB_h), of (Ψ) (A^ψ + cA_h, B^φ + c·diag(1, −1)B_h); the four leading coefficients each determine c.
- **Scope:** given Theorem 16 of v24 (formalised).
- **Verdict:** matches.

## v115 Corollary 11

- **Lean:** `MockTheta.N74.n74_d_cor11` (the growth statement, given Observation M22); `lean/MockTheta/N74DC14.lean`; status partial.
- **Statement:** if the law of Observation M22 (iv), (v) holds on the rays 0.9 ≤ α < π/2, none of G(±1), G′(±1) has modular growth at p = −1.
- **Scope:** given that law (M22 is an observation; the text's Corollary 11 is conditional on it in the same way).
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`ba47e21`) `MockTheta.N77.n77_gg_cor11`: none of G(±1), G′(±1) has modular growth at p = −1, and none lies in `n67_c_Mixed`, the class generated by weakly holomorphic modular forms, mock modular forms and false theta functions under sums and products, as formalised for Theorem 19 (defined through the behaviour at the cusp; not formalised: that every form of the text's classes has that behaviour). The growth statement no longer assumes Observation M22. The clause 'in particular …' is not covered, as the scope says. Matches; partial.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`0d0a6fa`) `n77_tt_cor11`: none of G′(±1), G(±1) has modular growth at the cusp p = −1, so none is in the classes; it is still partial without the clause 'in particular'. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_vv_cor11` (whole): for G(±1), G′(±1), no modular growth at p = −1, not in the mixed class, and not a finite sum Σ Hᵢ/fᵢ of Hecke-type double sums over a cone or Appell–Lerch sums over weakly holomorphic forms fᵢ ≢ 0 (`n77_vv_QuotHAL`, which is the clause 'in particular'). Unconditional, without Observation M22, as the text's remark says v121 provides. Matches; whole.

## v116 Observation M23

- **Lean:** `MockTheta.N74.n74_d_M23a` (a on the rays 1.107 ≤ α < π/2, given Theorems 122, 123); `MockTheta.N74.n74_d_M23bc` (b and c on the ray α = 1.107 with o(1), given Theorem 124); `lean/MockTheta/N74DM23.lean`; status partial.
- **Statement:** (a) the asymptotics of W(∓iQ^c) on the rays 1.107 ≤ α < π/2 (the decaying block on α < 1.468); (b), (c) the limits of G′(ε), G(ε) over their predicted leading terms on the ray α = 1.107.
- **Scope:** (a) given Theorems 122, 123; (b), (c) with o(1) on that ray, given Theorem 124 (none of the three theorems is formalised yet).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N74.n74_f_M23a`, `MockTheta.N74.n74_m_M23c`: extended: (a) on the rays 1.107 ≤ α < π/2 unconditionally (Theorems 122, 123 now proved), (c) on the ray α = 1.107 with o(1) (Theorem 124 for G); (b) not stated unconditionally. Still partial; matches.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** (b), (c) on the ray α = 1.107 with o(1) unconditionally (Theorem 124 proved). Still partial ((a) on rays below 1.107 and the O(|t|) forms are not stated); matches.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`1bfb762`) `n77_gg_M23bc`: (b), (c) on the ray arg x = arctan ½ with K·|t| in place of the text's o(1) (stronger), and Theorem 124 with O(|t|); (a) on the rays 1.107 ≤ α < π/2 without Theorems 122, 123 as hypotheses. Still partial: (b), (c) only on that ray. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_a9_M23bc`: (b), (c) with relative error K|t| on the rays α = arctan 2, 6/5, 7/5 (σ = −1) and α = −6/5 (σ = +1, with 𝔄⁺ and exp(+i Cl₂/T)); `n77_ww_M23bc` the first two. Matches on these rays; still in part (the text's range of rays).
- **Re-review (26 Dec 2026, `2eeefdf4` … `64ccfcd4`):** `n77_l9_M23a`: (a) on the rays 0.8961 ≤ α < π/2 (0 < arg x ≤ arctan(4/5)), with the decaying block on the rays where tan(arg x) > Cl₂/π², the range of the correction of v118; `n77_l9_M23b`: (b) on the ray α = 0.9 with O(|t|); `n77_k9_g_M23bc`: (b), (c) on the ray α = 1.5 with O(|t|), given the band-row bound `n77_k9_g_band` (a hypothesis). Matches on these rays; still in part.

## v118 Corollary 12

- **Lean:** `MockTheta.N74.n74_d_cor12` (i, ii and the growth statement of iii, given Theorem 122); `lean/MockTheta/N74DC12.lean`; status partial.
- **Statement:** (i) the lower bound max(|B_n|, |B_{n+1}|) ≥ κ⁻¹exp(Cl₂cos ε/|t|)(1 + O(|t|)) and the bound for the four ω₀; (ii) |B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2; (iii) the four functions do not all have modular growth at p = −1.
- **Scope:** given Theorem 122.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N74.n74_f_cor12`: extended: (i), (ii) and the growth statement of (iii), now unconditional (Theorem 122 proved). Still partial; matches.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`ba47e21`) `MockTheta.N77.n77_gg_cor12`: (i) and (ii) as before; (iii) with the classes `n67_c_Mixed` defined at the cusp p = −1 (not all four functions in the class), with no hypothesis (Theorem 122 discharged). Matches; partial only through the definition of the classes at the cusp.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`0d0a6fa`) `MockTheta.N77.n77_tt_cor12`: whole, (iii) now with the text's classes (`n77_nn_Mixed`, finite-index subgroups and all cusps, as for Theorem 19), via modular growth at the cusp ½ for every member. Matches; whole.

## v120 Corollary 13

- **Lean:** `MockTheta.N74.n74_d_cor13` (i, ii and the growth statement of iii, given Theorems 122, 123); `lean/MockTheta/N74DC13.lean`; status partial.
- **Statement:** (i), (ii) the asymptotics of W(∓iQ^c) uniformly on ε₁ ≤ arg x ≤ arctan ½; (iii) the asymptotics of ω₀(±p^{n+1}) and the lack of modular growth.
- **Scope:** given Theorems 122, 123.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N74.n74_f_cor13`: extended: (i), (ii) and the growth statement of (iii), now unconditional (Theorems 122, 123 proved). Still partial; matches.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`ba47e21`) `MockTheta.N77.n77_gg_cor13`: (i) and (ii) for every real c, (iii) for every integer n with the constant ½(1 ∓ si)κe^{iπ(n+1)/6}, and each of ω₀(±p^{n+1}) is not in `n67_c_Mixed`. No hypothesis (Theorems 122, 123 discharged). Matches; partial only through the classes.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`0d0a6fa`) `MockTheta.N77.n77_tt_cor13`: whole, with the text's classes. Matches; whole.

## v121 Corollary 14

- **Lean:** `MockTheta.N74.n74_d_cor14` (the growth statement, given Theorem 124); `lean/MockTheta/N74DC14.lean`; status partial.
- **Statement:** S₊ = G(1), S₋ = −G(−1), G′(±1) do not have modular growth at p = −1.
- **Scope:** given Theorem 124.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N74.n74_m_cor14_S`: extended: the growth statement for S₊ and S₋ unconditionally (Theorem 124 for G); for G′(±1) still given Theorem 124. Still partial; matches.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** the growth statement for all four functions S₊, S₋, G′(±1), unconditionally. Status partial; matches.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`ba47e21`) `MockTheta.N77.n77_gg_cor14`: the four functions have no modular growth and are not in `n67_c_Mixed` (classes defined at the cusp p = −1). Matches; partial only through the classes.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`0d0a6fa`) `MockTheta.N77.n77_tt_cor14`: whole, with the text's classes. Matches; whole.

## v121 Lemma P102

- **Lean:** `MockTheta.N74.n74_d_lemmaP102_iii_G` (iii, the bound for G); `MockTheta.N74.n74_d_lemmaP102_iv` (iv); `lean/MockTheta/N74DP102iii.lean`, `lean/MockTheta/N74DP102iv.lean`; status partial.
- **Statement:** (iii) for G: |G(ε)| ≤ C|t|^{−1}e^{π²/(6|t|)} on the radius; (iv) ẼẼ − ÕÕ = 1 and the exact formulas for A_c, B_c.
- **Scope:** (iii) for G only, and (iv); (i), (ii) and (iii) for G′ are not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N74.n74_k_P102_i`, `MockTheta.N74.n74_m_P102_ii`: extended: (i), (iii) for G, (iv), and (ii) with the weaker exponent −Cl₂·cos ε + 0.04 for M_c (the text: (−Cl₂ + 0.0371)·cos ε); (iii) for G′ not stated. Still partial; matches.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`f331662`) `MockTheta.N77.n77_lemP102`, `n77_P102_ii`, `n77_P102_iii`: whole. (ii) now has the text's constant −Cl₂ + 0.0371 (before: 0.04). (iii) gives the bounds for G(ε) and G′(ε) with ‖ε‖ ≤ 1, on the radius p = −e^{−ρ/2}, which includes ε = ±1 and the G′ part. (i) and (iv) are as before. Matches; whole.

## v169 Corollary 36

- **Lean:** `MockTheta.N74.n74_b_corollary36` (the decomposition and the limit); `lean/MockTheta/N74BC36.lean`; status partial.
- **Statement:** 𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_mΦ(e + 2m); the limit of 𝔉_C/E at even order through Λ_{e+2m}; at q = −1 the limits 1, −φ, 1/φ for e = 0, 2, 4.
- **Scope:** the decomposition and the limit; the exponent statement is not stated separately.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`397dc1c`) `MockTheta.N77.n77_qq_corollary36`: whole, now with the error bound O(t^{ν(J)−5/2}e^{π²/(15N²t)}). Matches; whole.

## v169 Theorem 162

- **Lean:** `MockTheta.N74.n74_b_theorem162_i` (i); `lean/MockTheta/N74BT162.lean`; status partial.
- **Statement:** (i) for 5 ∤ N at even order: Λ₀(ζ), Λ₂(ζ) ≠ 0, so |f₀|, |f₁| ≥ c·t·e^{π²/(15N²t)} and f₁/f₀ → Λ₂/Λ₀ ≠ 0.
- **Scope:** (i) only.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `2450dfe`–`dfb3cdc`):** `n74_g_theorem162_ii`, `_iii`, `n74_g_theorem162` add (ii) ρ = (1/φ − 𝑴₁₁)/𝑴₁₂ ∈ ℚ(ζ, √5) and (iii) ρ·σ(ρ̄) = −1 (with √5 ∉ ℚ(ζ_N) for 5 ∤ N). Status proved; matches.

## v171 Corollary 38

- **Lean:** `MockTheta.N74.n74_b_corollary38`; `lean/MockTheta/N74BC38b.lean`; status proved.
- **Statement:** (i) t log|𝔉(d, e)| → π²/(6N²) where Ξ_{d,e}(ζ) ≠ 0; (ii) at ζ = −1 the closed form of Ξ_{d,e} with r = 1 + √2, the six census values, the limiting quotients and the exponent 1/24 for five of the six functions.
- **Scope:** as in the text.
- **Verdict:** matches.

## v171 Theorem 165

- **Lean:** `MockTheta.N74.n74_b_theorem165`; `lean/MockTheta/N74BT165.lean`; status proved.
- **Statement:** at even order, c·t²e^{π²/(6N²t)} ≤ |E₂|, |𝔉(d, e)| ≤ (C/t⁴)e^{π²/(6N²t)}, 𝔉/E₂ → 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ).
- **Scope:** as in the text.
- **Verdict:** matches.

## v172 Theorem 166

- **Lean:** `MockTheta.N74.n74_b_theorem166`; `lean/MockTheta/N74BT166.lean`; status proved.
- **Statement:** at odd order, ce^{π²/(60N²t)} ≤ |E_C|, |𝔉_C| ≤ (C/t)e^{π²/(60N²t)}, 𝔉_C/E_C → Ω_{d,e}(ζ), and the exponent where Ω ≠ 0.
- **Scope:** as in the text.
- **Verdict:** matches.

## v174 Theorem 169

- **Lean:** `MockTheta.N74.n74_b_theorem169`; `lean/MockTheta/N74BT169.lean`; status proved.
- **Statement:** under the stated conditions on b: (0, v_c) the only maximiser of H_odd, the two-sided bound on ψ^{(c,e)}, f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2), and κ(1) = κ_term.
- **Scope:** as in the text.
- **Verdict:** matches.

## v174 Theorem 170

- **Lean:** `MockTheta.N74.n74_b_theorem170`; `lean/MockTheta/N74BT170.lean`; status proved.
- **Statement:** for F₁ = F₂ = 1/(−q) at even order: the unique interior maximiser of H_even with the quadratic bound, |E₂| ≥ ct²e^{μ/(N²t)}, f/E₂ → x₁^{d/2}x₂^{e/2}Ξ_f(ζ), the exponent where Ξ_f ≠ 0, and at ζ = −1 the closed form of Ξ_f and its vanishing exactly when b is odd, σ₁ = σ₂ = 1 and (r₁ − 1)(r₂ − 1) = 2.
- **Scope:** as in the text.
- **Verdict:** matches.

## v174 Theorem 171

- **Lean:** `MockTheta.N74.n74_b_theorem171`; `lean/MockTheta/N74BT171.lean`; status proved.
- **Statement:** for F₁ = (−q)_m, F₂ = 1/(−q)_n, c = 2: the decomposition through Φ(e + 2bm), the limit of f/E, the exponent π²/(15N²), and the limits 1, −φ, 1/φ at q = −1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v230 Lemma P298

- **Lean:** `MockTheta.N76.n76_lemP298_b` (b); `MockTheta.N76.n76_lemP298_c` (c); `lean/MockTheta/N76FLemP298.lean`; status partial.
- **Statement:** (b) e^{τ/8}Σϱ_j(y)τ^j = Σc_j(y)τ^j as formal series (with the coefficientwise identity); (c) Σϱ_j(−1/φ)τ^j = e^{−τ/4}Σϱ_j(φ)(−τ)^j.
- **Scope:** (b) for every y (the text: y = φ, −1/φ), (c); (a) (that T_j = ϱ_j(y*) in every setting) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds (a) at the conjugate saddle, T^σ_j = ϱ_j(−1/φ). Still partial ((a) in general, at every saddle, not stated); matches. (Round 27 confirmed (a) there exactly for j ≤ 20.)
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `n77_lemP298_a` and `MockTheta.N77.n77_lemP298`: (a) now at every saddle. A predicate `n77_Sad` formalises 'every setting'. Lean proves that T_j = ϱ_j(y*) for every analytic U with Φ(U(s)) = Φ(u₀) − s²/2, and that such data exist whenever e^{iu₀} ≠ 1 and 1 + y/2 ≠ 0 (Morse lemma). (b), (c) are as before. Matches; whole.

## v231 Corollary 96

- **Lean:** `MockTheta.N76.n76_cor96`; `lean/MockTheta/N76BCor96.lean`; status proved.
- **Statement:** (a) at odd m, log|F(z; ζe^{−t})| = (4π²/m²)κ₁(ma)/t + ½log(1/t) + O(1) where κ₁ > 0 and A ≠ 0, F = O(1) where κ₁ < 0; (b) at even m, F = O(1) with the radial limit of Theorem 242; (c) the factor A(h/m; z) and κ₁ > 0 exactly for |α| < a₀.
- **Scope:** as in the text.
- **Verdict:** matches.

## v231 Lemma P300

- **Lean:** `MockTheta.N76.n76_P300`; `lean/MockTheta/N76BP300.lean`; status proved.
- **Statement:** (a) f_r analytic on |Im x| < π/T with f_r(j) the terms of F; (b) f_r(x) = e^{V_α(X)/T}(𝔞_r(X) + ε_r), |ε_r| ≤ Ct, |𝔞_r| ≤ C on the strip.
- **Scope:** as in the text.
- **Verdict:** matches.

## v231 Lemma P301

- **Lean:** `MockTheta.N76.n76_P301`; `lean/MockTheta/N76BLemP301.lean`; status proved.
- **Statement:** the summation formula Σ_{j≥1}f(j) = ∫_{Γ(η₀)}f + ∫_{Γ(η₊)}f e^{2πix}/(1 − e^{2πix}) + ∫_{Γ(−η₋)}f e^{−2πix}/(1 − e^{−2πix}) for f holomorphic with |f| ≤ C/(1 + |x|²) on the half-strip.
- **Scope:** as in the text.
- **Verdict:** matches.

## v245 Corollary 108

- **Lean:** `MockTheta.N76.n76_corollary108`; `lean/MockTheta/N76CCor108.lean`; status proved.
- **Statement:** (1)–(4): the congruences modulo 8 for Φ_r, Ψ_r through R₁, R₂, θ₃, ψ(q^k), the vanishing progressions and the representation counts.
- **Scope:** in ℤ[[q]] coefficientwise, as in the text.
- **Verdict:** matches.

## v248 Theorem 272

- **Lean:** `MockTheta.N76.n76_a_t272_one` (1); `lean/MockTheta/N76AT272.lean`; status partial.
- **Statement:** (1) the forward laws of v19 Theorem 8 to all orders for ψ₁*, ψ₀*, f₁*, f₀* on 0 < arg x ≤ 10°, with the Borel sums of Φ₁, Φ₀ (v13 coefficients) and the second exponential terms.
- **Scope:** (1) only; (2) (the values at roots of unity) is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N76.n76_a_t272_two`, `MockTheta.N76.n76_a_t272`: now whole. Status proved; matches.

## v258 Observation M104

- **Lean:** `MockTheta.N76.n76_obsM104`; `lean/MockTheta/N76CM104.lean`; status proved.
- **Statement:** at x = 1/X, X odd, ω_X = e^{3πi(X−5)/5}: φI(b) = ω_XI(b + 1/b), ω_X⁵ = 1, I(b − 1/b) = (φ/ω_X − 1)I(b), c_X(1/X) = (ω_X − 1)I(b + 1/b), with the cases 5 | X and 5 ∤ X.
- **Scope:** proved via v259 Corollary 121, as the text says.
- **Verdict:** matches.

## v260 Observation M105

- **Lean:** `MockTheta.N76.n76_obsM105`; `lean/MockTheta/N76CCor126.lean`; status proved.
- **Statement:** for odd 3 ≤ h ≤ 31 no root of 𝒲_{[h]}(·; p) lies on the unit circle, so the volume rule holds at every z with relative error O(h/k).
- **Scope:** via v261 Corollary 125 (4), as the text says.
- **Verdict:** matches.

## v261 Corollary 126

- **Lean:** `MockTheta.N76.n76_cor126`; `lean/MockTheta/N76CCor126.lean`; status proved.
- **Statement:** for h as in Corollary 125, m_h > 0 is attained, F(z; e^{2πih/k}) = 𝒲_{[h]}(T₀; p₀)Π(z; h/k)(1 + O(h/k)) along even k prime to h, and (1/k)log|F| → Vol(z)/(2πh).
- **Scope:** as in the text.
- **Verdict:** matches.

## v261 Observation M106

- **Lean:** `MockTheta.N76.n76_obsM106` (the consequence); `lean/MockTheta/N76CM106.lean`; status partial.
- **Statement:** the consequence: for distinct odd primes ℓ₁, ℓ₂ and a, b ≥ 1, ℓ₁ ≡ ±1 (mod ℓ₂^b) and ℓ₂ ≡ ±1 (mod ℓ₁^a) do not hold together.
- **Scope:** the consequence only (the observation itself is numerical).
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`c2a1f7f`) `n77_f106_m106`: the observation itself given the list of failures of §3: the 14 pairs fail the criterion, the residues modulo r, and the primes divide N_r. That the list is complete up to ℓr ≤ 9999 is the search, not formalised. Matches the stated part.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_ww_m106`: the two pairs (841, 5), (1257, 5) left open by `n77_uu_m106_search` are certified, so the 14 pairs are exactly the failures among the 3600 pairs of the search of §3. The other pairs with ℓr ≤ 9999 are not tested (the scope says so); still in part. Nit for the Lean side: the module docstring says 'other than the 14 failures, now including (841, 5) and (1257, 5)', which reads as if the two were failures; they are certified.

## v265 Lemma P359

- **Lean:** `MockTheta.N76.n76_lemmaP359`; `lean/MockTheta/N76DP359.lean`; status proved.
- **Statement:** on the double sector S_δ, |f_a(w)| ≤ C_δ|2πb|^{−1}|e^{aw/x}||e^{G₀(w)/t}| with C_δ = e^{63π}e^{2 + 1/sin δ}.
- **Scope:** x ≠ 0, |x| ≤ ¼, 0 ≤ arg x ≤ 60°, every real a, as in the text.
- **Verdict:** matches.

## v70 Corollary K

- **Lean:** `MockTheta.N73.n73c_corollaryK_a` (a); `MockTheta.N73.n73c_corollaryK_b` (b); `MockTheta.N73.n73c_corollaryK`; `lean/MockTheta/N73CK.lean`, `lean/MockTheta/N73CKb.lean`; status proved.
- **Statement:** (a) diag(1, −1)B_h(σ) = (1/12)D₀u(σ + 1), D₀ = diag(e^{πi/120}, e^{49πi/120}), and B^φ(σ) = D₀Φ̃(σ + 1); (b) for v = Φ̃ + E₁(Z)u + E₂(Z)Zũ a partner A of the shape with (A, D₀v(σ + 1)) satisfying (Ψ) exists iff E₁ is constant and E₂ = 0.
- **Scope:** as in the text; the classical relation θ₂⁴ + θ₃⁴ = ℰ̃ proved through the Γ₀(2) valence lemma; Theorems 57 of v69 and 16 of v24 formalised.
- **Verdict:** matches.

## v81 Observation D2

- **Lean:** `MockTheta.N73.n73d_observationD2` (with ν_{−q} in place of c_a); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** the duality at the three points of order two: the statement of Theorem 82 of v83 for general a off the poles.
- **Scope:** with ν_{−q}(a) in place of c_a; the two differ by the constant factor Φ_b(s₀)/(b·e^{2πix/8}·P₀), which v88 identifies as 1 (not formalised), hence partial; pole points left out.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_observationD2_ca` with c_a itself (ν_{−q} = c_a proved from Φ_b(ib/2), `n73d_nu_eq_ca`). Status proved; matches.

## v82 Theorem 81

- **Lean:** `MockTheta.N73.n73d_theorem81` (with ν_{−q} in place of c_a); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** Observation D2 at z = −1, z = −q (a = ½, ½ + x) for the three pairs α = −x/2, ½ − x/2, ½.
- **Scope:** with ν_{−q}(a) in place of c_a; the two differ by the constant factor Φ_b(s₀)/(b·e^{2πix/8}·P₀), which v88 identifies as 1 (not formalised), hence partial; pole points left out.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_theorem81_ca` with c_a itself (ν_{−q} = c_a proved from Φ_b(ib/2), `n73d_nu_eq_ca`). Status proved; matches.

## v83 Lemma P50

- **Lean:** `MockTheta.N73.n73d_lemmaP50` (proportionality); `lean/MockTheta/N73DP50.lean`; status partial.
- **Statement:** for Im x < 0 there is κ₀ with 𝒦_0[n⁰_P] = κ₀n⁰_Q off ½ + ℤ + xℤ.
- **Scope:** in the normalisation 𝒦ᴱ (c_a divided by the nonzero constant b·e^{2πix/8}·P₀, an equivalent statement); the value of κ and the first two clauses (n_Q, n_P solve the homogeneous equations, formalised separately) are not part of it; the proof uses Theorem 64 of v73, as in v83.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_lemmaP50_whole` adds the value κ = xκ₊(−Q; Q)∞J_Q³/(ΠJ_B³) of the text, through λ = 1 in the proof of Theorem 89 and Jacobi's transformation (not v83's residue comparison). Status proved; matches.

## v83 Theorem 82

- **Lean:** `MockTheta.N73.n73d_theorem82` (with ν_{−q} in place of c_a); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** for the three pairs (μ_k, ν_k), f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a), and F°(z) = Φ[U°](a) for the means.
- **Scope:** Im x < 0; with ν_{−q}(a) in place of c_a; the two differ by the constant factor Φ_b(s₀)/(b·e^{2πix/8}·P₀), which v88 identifies as 1 (not formalised), hence partial; pole points left out.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_theorem82_ca` with c_a itself (ν_{−q} = c_a proved from Φ_b(ib/2), `n73d_nu_eq_ca`). Status proved; matches.

## v84 Theorem 83

- **Lean:** `MockTheta.N73.n73d_theorem83` (with ν_{−q} in place of c_a); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** the case y = −q of Theorem 89: f_μ(e^{2πia}) = ν(a)[J(a/b) − I((a−1)/b)g_ν(−T) + P⁻¹T I(a/b)g_ν(−T/P²)].
- **Scope:** Im x < 0, admissible line at c₀ = 0; with ν_{−q}(a) in place of c_a; the two differ by the constant factor Φ_b(s₀)/(b·e^{2πix/8}·P₀), which v88 identifies as 1 (not formalised), hence partial; pole points left out.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_theorem83_ca` with c_a itself (ν_{−q} = c_a proved from Φ_b(ib/2), `n73d_nu_eq_ca`). Status proved; matches.

## v85 Observation M1

- **Lean:** `MockTheta.N73.n73f_obsM1`; `lean/MockTheta/N73FT104W.lean`; status proved.
- **Statement:** at every root of unity ζ, lim_{ε→0+}P₁(ζe^{−ε}) = −𝒢(−1; 1/ζ) = −Σ_{n<m}(−1)ⁿζ^{−n(n+1)/2}(ζ⁻¹; ζ⁻¹)_n, and non-tangentially.
- **Scope:** as in the text (it is Theorem 104 (c)).
- **Verdict:** matches.

## v87 Lemma P55

- **Lean:** `MockTheta.N73.n73d_lemmaP55` (proportionality); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** n_R solves L_R n_R = 0, n_P solves (E_{P², P}) without the 1, and 𝒦♮[n_P] = κ♮n_R off ½ + ℤ + xℤ.
- **Scope:** the proportionality; the value of κ♮ is not stated; proved through Lemma P59 at c₀ = −x/2 (not v87's route through M·V₊(P) = ρ₊V₊(R)).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_lemmaP55_whole` adds κ♮ = xρ₊Π_RJ_Q³/(Π_PJ_{P²}³), as printed. Status proved; matches.

## v87 Theorem 88

- **Lean:** `MockTheta.N73.n73d_theorem88`; `lean/MockTheta/N73DCor.lean`; status proved.
- **Statement:** for Im x < 0 and α ∉ ℤ + xℤ: g^R_μ(e^{2πia}) = ν_c[J(a₁/b; −1) + I((a₁ − 1)/b)g^P_ν(−T) − P⁻¹T I(a₁/b)g^P_ν(−T/P²)] off the poles.
- **Scope:** proved through Theorem 89 of v88 (not through Theorems 50, 80, 84); pole points left out.
- **Verdict:** matches.

## v88 Corollary 2

- **Lean:** `MockTheta.N73.n73d_corollary2`; `lean/MockTheta/N73DCor.lean`; status proved.
- **Statement:** Theorem 89 at c₀ = −x/2 is Theorem 88 of v87, without Theorems 50, 80, 84.
- **Scope:** as in the text.
- **Verdict:** matches.

## v88 Corollary 3

- **Lean:** `MockTheta.N73.n73d_corollary3`; `lean/MockTheta/N73DCor.lean`; status proved.
- **Statement:** at c₀ = ½ − x/2 (y = q^{1/2}, member (Q, −Q^{1/2}), dual (P², P²)): f_μ(e^{2πia}) = Φ_y[g_ν](a) off the poles.
- **Scope:** as in the text; pole points left out.
- **Verdict:** matches.

## v88 Lemma P59

- **Lean:** `MockTheta.N73.n73d_lemmaP59_main` (proportionality); `lean/MockTheta/N73DCor.lean`; status partial.
- **Statement:** for Im x < 0 and every c₀: n_Q solves L_E n_Q = 0, n_P solves (E_{P², −w̃P}) without the 1, and 𝒦_y[n_P] = κ_yn_Q off ½ + ℤ + xℤ.
- **Scope:** the proportionality, for every c₀ (the conditions κ̂ > −½, y ∉ q^ℕ are not needed); the value of κ_y is not stated.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `a41403a`–`68645ef`):** `n73d_lemmaP59_whole` adds κ_y = (w̃P; P²)∞/(x(−E; Q)∞) (v91) under κ̂ > −½, y ∉ q^ℕ. Status proved; matches.

## v99 Corollary 6

- **Lean:** `MockTheta.N73.n73f_corollary6` (given P and R); `lean/MockTheta/N73FT109.lean`; status partial.
- **Statement:** given (P) N_a^+(q) = s·q^{Q(a)}f(q) and (R) the radial limits of f at roots of unity: Q^{Q(a)}N_a^−(Q) → −s·c(ζ⁻¹) non-tangentially at every root of unity.
- **Scope:** given (P) and (R) as hypotheses (the text: Corollary 6 rests on the identification of the halves with F₁, F₃ and on their radial limits).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_corollary6_k1`: extended: unconditionally for k = 1 (both classes); for general k given (P) and (R). Still partial; matches.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_g9_corollary6` (whole, all k): both limits at every root of unity ζ = e(w₀), w₀ ∈ ℚ, inside every cone `ntCone K w₀` in the upper half-plane, to −F₁(k, ℓ; ζ⁻¹) and +F₃(k, ℓ; ζ⁻¹) with the finite sums; with the separate k = 2…6 and ζ = 1 cases and the version given (R). Unconditional, where the text assumes Theorem 109, Proposition 3.2 of the paper and the radial limits. Matches; whole.

## v99 Theorem 109

- **Lean:** `MockTheta.N73.n73f_theorem109`; `lean/MockTheta/N73FT109.lean`; status proved.
- **Statement:** for every k and (α, β) ∈ 𝒜_k, the half F_a of u_a has complete asymptotic expansions at every rational x₀ inside every double cone, from above and below, and they coincide.
- **Scope:** as in the text, through U_k of Theorem 108 in the setting of Lemma P71.
- **Verdict:** matches.

## v80 Observation L1

- **Lean:** `MockTheta.N73.n73d_observationL1`; `lean/MockTheta/N73DL1.lean`; status proved.
- **Statement:** for Im x < 0 and every k ∈ ℤ, at a = ½ + kx: Ψ°_k = c_aJ(a/b) − c_aI((a−1)/b)G₁ + c_aP⁻¹I(a/b)G₂ = F°(−q^k) = −(−1)^kQ^{k(k+1)/2}Ψ̂_k/(2(−Q; Q)∞).
- **Scope:** for every k (the text verified k = −3, …, 4 and stated it generally).
- **Verdict:** matches.

## v91 Theorem 93

- **Lean:** `MockTheta.N73.n73d_theorem93`; `lean/MockTheta/N73DT93.lean`; status proved.
- **Statement:** (i) D(α, a) = f_μ(z) − Φ_y[g_ν](a) is elliptic in α, 1-periodic in a and solves L_E D = 0; (ii) its residue at α = 0; (iii) Theorem 89 holds iff 𝒦_y[n_P] = κ_yn_Q with κ_y = (w̃P; P²)∞/(x(−E; Q)∞).
- **Scope:** (ii) proved directly from Lemma P51 (ii); (i) and the direction ⇐ of (iii) read off from Theorem 89 (formalised), not by v91's route through Theorem 78 and Lemma P57; the statement is the text's.
- **Verdict:** matches.

## v98 Corollary 5

- **Lean:** `MockTheta.N73.n73f_corollary5` (a without the rationality and b); `lean/MockTheta/N73FT106W.lean`; status partial.
- **Statement:** (a) D_j^±(ρ) entire and the generating series of D_j⁺(−k) through 𝒢(−1; e^{−t}), 𝒢(−e^{−t}; e^{−t}), with D_j⁻(−k) = (−1)^{k+1}D_j⁺(−k); (b) N·L_{k+1}(k + 1) = (−1)^{k+1}((2π)^{2k+2}/(2k!²))D⁺(−k) for k ≥ 1.
- **Scope:** without the rationality of D_j⁺(−k) (the "in particular" of (a)).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_corollary5_a_whole`, `MockTheta.N73.n73f_corollary5_whole`: now whole. Status proved; matches.

## v98 Theorem 107

- **Lean:** `MockTheta.N73.n73f_theorem107` (given Theorem 103); `lean/MockTheta/N73FT107.lean`; status partial.
- **Statement:** at every root of unity, non-tangentially, the u_k = Ĝ(−Q^k) have to all orders the expansion of 𝒢(−q^{−k}; q) at q = ζ⁻¹e(v), with the coefficients of the partial sums 𝒢_N, N ≥ (c + 1)m.
- **Scope:** given Theorem 103 in analytic form (u₀ = −P₁, u₋₁ = −QP₃).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `3d90370`–`c38ba5e`):** `MockTheta.N73.n73f_theorem107_full`: now whole. Status proved; matches.

## v147 Observation M32

- **Lean:** `MockTheta.N74.n74_e_observationM32_a` (a); `MockTheta.N74.n74_e_observationM32_b` (b); `MockTheta.N74.n74_e_observationM32`; `MockTheta.N74.n74_e_observationM32_c` (c); `lean/MockTheta/N74EM32.lean`, `lean/MockTheta/N74EM32b.lean`, `lean/MockTheta/N74EM32c.lean`; status proved.
- **Statement:** (a) ĉ_r ≡ A_r(J) modulo Q^{⌈r/2⌉−1+b_r(J+1)} for 12 ≤ r ≤ 121; (b) the same for û_r, 12 ≤ r ≤ 40; (c) degree r/2 + n(3n + 1)/2 and leading coefficient 2(−1)^{n+1} of ĉ_r for r ≡ 0 mod 6, 6 ≤ r ≤ 120.
- **Scope:** the text's ranges, by kernel certificates (decide +kernel).
- **Verdict:** matches.

## v148 Observation M35

- **Lean:** `MockTheta.N74.n74_e_observationM35_a` (a); `MockTheta.N74.n74_e_observationM35_b` (b); `MockTheta.N74.n74_e_observationM35`; `lean/MockTheta/N74EM35.lean`, `lean/MockTheta/N74EM35b.lean`; status proved.
- **Statement:** (a) the congruence for π̃̂_r, 12 ≤ r ≤ 82, and the dual sequence of π; (b) the sizes of the six series 𝔲±[x] below Q¹²⁰ and of their products with (Q)∞.
- **Scope:** the text's ranges, by kernel certificates.
- **Verdict:** matches.

## v265 Corollary 132

- **Lean:** `MockTheta.N76.n76_cor132`; `lean/MockTheta/N76DC132.lean`; status proved.
- **Statement:** (1), (2): F(z; q) = G(1 + δ₁) + K(1 + δ₃) (resp. + pT·K(1 + δ₂)) + 1/(1 − 2z) + O(|x|) on compact sets of (a, ε) in the two ranges, with the bounds on δ_i, |pT|, and K = T_ker(1 + O(t)).
- **Scope:** as in the text.
- **Verdict:** matches.

## v265 Corollary 133

- **Lean:** `MockTheta.N76.n76_cor133`; `lean/MockTheta/N76DC133.lean`; status proved.
- **Statement:** K = O(|x|) for ε < arctan(a/γ) < min(ε + 45°, 85°); hence r_k(a, ε) ≤ 0 whenever tan ε < a/γ.
- **Scope:** as in the text.
- **Verdict:** matches.

## v265 Theorem 298

- **Lean:** `MockTheta.N76.n76_thm298`; `lean/MockTheta/N76DT298.lean`; status proved.
- **Statement:** uniform bounds (a) |iPe^{−πia}(J − I) − 1/(1 − 2z)| ≤ C|x| and (b) |iPe^{−πia}J − 1/(1 − 2z)| ≤ C|x| under the two sets of inequalities on θ_s = θ + ε.
- **Scope:** as in the text.
- **Verdict:** matches.

## v266 Lemma P361

- **Lean:** `MockTheta.N76.n76_lemmaP361`; `lean/MockTheta/N76DP361.lean`; status proved.
- **Statement:** (i) the bound on 1/Φ_b above the strip and the half-plane where |pe^{w/x}| ≤ 1; (ii) E_ε ≤ cos ε·E₀ on a contour outside the wedge, so (L1) at real x gives (L1) in the sector; (iii) the directions into Q at w₀.
- **Scope:** as in the text.
- **Verdict:** matches.

## v269 Lemma P364

- **Lean:** `MockTheta.N76.n76_lemmaP364a` (a); `lean/MockTheta/N76DP364.lean`; status partial.
- **Statement:** (a) if Im(e^{−iε′}D), Im(e^{−iε″}D) ≥ c·m, then E_ε ≤ −c·m for ε′ ≤ ε ≤ ε″.
- **Scope:** (a) only; (b), (c) (the certificates) are not stated.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`6a0fa31`) `MockTheta.N77.n77_c_P364c`: (c) for 0.95 ≤ a ≤ 0.99, proved by way of `n76_r_P365` (Lemma P365, own contour) and the identity W₀ = W on [0.95, 0.99]. As with P362, the predicate is proved for a contour of Lean's own. (a) is as before; (b) is still a hypothesis. Matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`128e7ec`) `n77_c_lemP364b` and `n77_c_lemP364`: (b) the window contours for 0.05 ≤ a ≤ 0.30, for a contour of Lean's own. With (a) and (c) all three parts are covered; partial only because the contours are Lean's own. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_zz_lemP364` (whole): (a) the window lemma; (b) `n77_zz_lemP364b`, both windows [15°, 30°], [30°, 60°] on the contours of v268 §1 with e = i e^{iε″}; (c) `n77_ss_lemP364c`, P362 on the v267 contour for a ∈ [0.95, 0.99] with |s| ≥ 0.09. Matches; whole.

## v168 Observation M45

- **Lean:** `MockTheta.N74.n74_g_observationM45_a` (a); `lean/MockTheta/N74GM45.lean`; status proved.
- **Statement:** (a) at even order N, Λ₀Λ₂ = 0 exactly when 5 | N (then exactly one vanishes), otherwise |Λ₂/Λ₀| ∈ {φ, 1/φ}; Λ₂/Λ₀ = −φ at −1 and i/φ at i.
- **Scope:** (a) only (as the text says it is proved; the table is verified).
- **Verdict:** matches the stated part.

## v170 Corollary 37

- **Lean:** `MockTheta.N74.n74_g_corollary37_i` (i); `MockTheta.N74.n74_g_corollary37_ii` (ii); `MockTheta.N74.n74_g_corollary37`; `lean/MockTheta/N74GC37.lean`; status proved.
- **Statement:** (i) for 5 ∤ N the continued fraction K(ζ) converges to −1/ρ(ζ) = (D_{N+1} + 1/φ)/e_{N+1}, with the closed forms and Schur's formula; (ii) for 5 | N it diverges, f_{n+N} = −φ^{±2}f_n with f_{N−2} = 0 or f_{N−1} = ∞.
- **Scope:** as in the text.
- **Verdict:** matches.

## v220 Corollary 86

- **Lean:** `MockTheta.N75.n75_b1_C86a` (a, given L1); `MockTheta.N75.n75_b1_C86b` (b, given L1); `MockTheta.N75.n75_b1_C86` (given L1); `lean/MockTheta/N75B1C86.lean`; status partial.
- **Statement:** (a) |v₁(−q) − θ₄𝒪| = 2|P(q)| ≤ Ct^{−C}e^{0.0075/t} at q = ±ie^{−τ}, |σ| ≤ 30; (b) |2P + θ₄𝒪| = |v₁(e^{−τ})| ≤ Ct^{−C}e^{0.03/t} at q = −e^{−τ}.
- **Scope:** given (L1) (Ramanujan's identity, literature, a hypothesis as in the text).
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `n77_a_C86a`, `n77_a_C86b` and `n77_a_C86`: both parts with the printed constants 0.0075 and 0.03, |σ| ≤ 30 and 0 < t ≤ ½, now with no hypothesis ((L1) proved). Matches; whole.

## v220 Lemma P276

- **Lean:** `MockTheta.N75.n75_b1_P276a` (a); `MockTheta.N75.n75_b1_P276b` (b); `MockTheta.N75.n75_b1_P276`; `lean/MockTheta/N75B1P276.lean`; status proved.
- **Statement:** (a) |v₁(e^{−τ})| ≤ Ct^{−C}e^{0.03/t} for |σ| ≤ 30; (b) |P(q)| ≤ exp(0.058/t + Ct^{−1/2}log(1/t)) for |θ − π| ≥ 10t.
- **Scope:** as in the text.
- **Verdict:** matches.

## v220 Theorem 233

- **Lean:** `MockTheta.N75.n75_b3_T233` (given L1); `lean/MockTheta/N75B3T233.lean`; status partial.
- **Statement:** −2p(n) = C_J(n) + O(e^{0.4999√n}), J = ⌊√n/2⌋.
- **Scope:** given (L1) (Ramanujan's identity, literature, a hypothesis as in the text).
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `MockTheta.N77.n77_a_T233`: −2p(n) = C_J(n) + O(e^{0.4999√n}) with J = ⌊√n/2⌋, without (L1). Matches; whole.

## v221 Corollary 87

- **Lean:** `MockTheta.N75.n75_b1_C87a` (a, given L1); `MockTheta.N75.n75_b1_C87b` (b, given L1); `MockTheta.N75.n75_b1_C87` (given L1); `lean/MockTheta/N75B1C87.lean`; status partial.
- **Statement:** (a) |v₁(−q)| = |2P + θ₄𝒪| ≤ Ct^{−C}e^{0.0023/t} at the sixth roots, |σ| ≤ √15; (b) the expansion of −2P at ζ = e^{iπ/3} with d^±_j and error Ct^{−C}e^{V/(72t)}.
- **Scope:** given (L1) (Ramanujan's identity, literature, a hypothesis as in the text); (b) for every J (25a could test only two terms).
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `n77_a_C87a`, `n77_a_C87b` and `n77_a_C87`: (a) at every primitive sixth root with |σ| ≤ √15 and the constant 0.0023; (b) for every J at both sixth roots, with e^{±iV/(18τ)}, the coefficients d₆^± and the error C·t^{−C}e^{V/(72t)}. No hypothesis. Matches; whole.

## v221 Lemma P278

- **Lean:** `MockTheta.N75.n75_b1_P278a` (a); `MockTheta.N75.n75_b1_Em_le_b` (b); `MockTheta.N75.n75_b1_Em_le_c` (c); `MockTheta.N75.n75_b1_P278`; `lean/MockTheta/N75B1P278a.lean`, `lean/MockTheta/N75B1P278bc.lean`, `lean/MockTheta/N75B1P279.lean`; status proved.
- **Statement:** for all Y ≥ 0: (a) E⁺ ≤ 0.02, |σ| ≤ 70; (b) E⁻ ≤ 0.0275, 20 ≤ |σ| ≤ 70; (c) E⁻ ≤ 0.135, √15 ≤ |σ| ≤ 70.
- **Scope:** computer-assisted, kernel-checked; the true maxima found in 25a (0.01358, 0.12662) are below these bounds.
- **Verdict:** matches.

## v221 Lemma P279

- **Lean:** `MockTheta.N75.n75_b1_P279a` (a); `MockTheta.N75.n75_b1_P279b` (b); `MockTheta.N75.n75_b1_P279`; `lean/MockTheta/N75B1P279.lean`; status proved.
- **Statement:** (a) |v₁(e^{−τ})| ≤ Ct^{−C}e^{0.02/t} for |σ| ≤ 70, and e^{0.02/(9t)} at the third roots; (b) |P(q)| ≤ exp(0.0275/t + Ct^{−1/2}log(1/t)) away from π (20t) and ±π/3 (√15·t).
- **Scope:** as in the text.
- **Verdict:** matches.

## v221 Theorem 234

- **Lean:** `MockTheta.N75.n75_b3_T234` (J = 1, given L1); `lean/MockTheta/N75B3C88.lean`; status partial.
- **Statement:** for J = 1: −2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}), 20 ≤ Σ ≤ 70.
- **Scope:** J = 1 only (the text: every fixed J), given (L1) (Ramanujan's identity, literature, a hypothesis as in the text).
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** for every fixed J given (L1). Still partial (given (L1), literature, as in the text); matches.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** `MockTheta.N77.n77_a_T234`: for every J ≥ 1 and 20 ≤ Σ ≤ 70, and the J = 1 form with S₆(n), without (L1). Matches; whole.

## v223 Corollary 89

- **Lean:** `MockTheta.N75.n75_b1_C89a` (a); `MockTheta.N75.n75_b1_C89b` (b); `MockTheta.N75.n75_b1_C89c` (c); `MockTheta.N75.n75_b1_C89`; `lean/MockTheta/N75B1C89.lean`; status proved.
- **Statement:** (a) |g_{±i}| ≤ Ct^{−2}e^{0.0265/t} on the small-exponential side; (b) the improved error bounds e^{0.0265/(4t)}, e^{0.0265/(9t)} in Theorems 227, 229; (c) the small-exponential part of 𝒪(−e^{−τ}) times θ₃ and e^{V/(36t)} is ≤ Ct^{−3}e^{(V/36 + 0.0265)/t}, below e^{V/(18t)}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v53 Theorem 35

- **Lean:** `MockTheta.N73.n73a_thm35_i` (i); `MockTheta.N73.n73a_thm35_iii` (iii); `MockTheta.N73.n73a_thm35_ii` (ii); `MockTheta.N73.n73a_thm35_iv` (iv); `MockTheta.N73.n73a_thm35`; `lean/MockTheta/N73AThm35.lean`; status proved.
- **Statement:** of v53: (i)–(iv) together.
- **Scope:** as in the text.
- **Verdict:** matches.

## v54 Theorem 36

- **Lean:** `MockTheta.N73.n73a_thm36` (vector form); `MockTheta.N73.n73a_thm36_whole`; `lean/MockTheta/N73AThm36.lean`; status proved.
- **Statement:** of v54. For Im τ < 0 the law G(τ) = c(τ)·ρ₃·G(−1/τ) + N₃(τ), with N₃ continued to the cut plane, has exactly one solution, G(τ) = (2Q^{1/24}ψ(Q), −2Σ_{n∈ℤ}(−1)ⁿ sgn(3n + 1)Q^{(3n+1)²/6}, 2Σ_{n∈ℤ} sgn(3n + 1)Q^{(3n+1)²/6})ᵀ; in the functions, f° = 2ψ(Q) and ω° = −Q·W(Q) in the nome of ω (the third component is the same statement at −q^{1/2}). Above the axis, given (W3), F₃ − k₃·∫_{−τ̄}^{i∞} h₃(z)(z + τ)^{−1/2} dz satisfies the homogeneous law (Proposition P7).
- **Scope:** as in the text.
- **Verdict:** matches.

## v68 Proposition W

- **Lean:** `MockTheta.N73.n73a_propW`; `lean/MockTheta/N73AWronskianW.lean`; status proved.
- **Statement:** (the Wronskian bound). Let v = (v₁, …, v_d)ᵀ be holomorphic on the half-plane with linearly independent components, v_j of the shape q^{λ_j}·ps(q), and v(−1/τ) = (−iτ)^k·ρ·v(τ) with a constant matrix ρ. Then λ₁ + … + λ_d ≤ d(k + d − 1)/12.
- **Scope:** as in the text.
- **Verdict:** matches.

## v75 Lemma P44

- **Lean:** `MockTheta.N73.n73b_lemmaP44`; `lean/MockTheta/N73BP44.lean`; status proved.
- **Statement:** of v75. For Im x > 0 and a with T = p·e^{2πia/x} = 1, z = e^{2πia}: −F̌(1/z)/(2z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·ǔ(−p) + p·I(a/b)·v̌(−p)].
- **Scope:** as in the text.
- **Verdict:** matches.

## v75 Theorem 70

- **Lean:** `MockTheta.N73.n73b_theorem70_whole`; `MockTheta.N73.n73b_theorem70` (given the analytic form of Lemma P43); `lean/MockTheta/N73BP43a.lean`, `lean/MockTheta/N73BT70.lean`; status proved.
- **Statement:** of v75. For Im τ > 0: 𝔟(τ) = M(τ)·𝔟(−1/τ), and w̌(r) = N(τ) + M(τ)·w̌(r̃).
- **Scope:** as in the text.
- **Verdict:** matches.

## v85 Observation M2

- **Lean:** `MockTheta.N73.n73a_obsM2_ii` (ii); `MockTheta.N73.n73a_obsM2_i` (i); `MockTheta.N73.n73a_obsM2`; `lean/MockTheta/N73AObsM2.lean`, `lean/MockTheta/N73AObsM2i.lean`; status proved.
- **Statement:** of v85: (i) ½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] is the open cone sum, and (ii) (Q)∞·Σ_{k≥1} Q^{k²}/(Q)_{2k−1} = Q(Q²;Q²)∞/(Q⁸,Q¹²;Q²⁰)∞ = Q·Σ_m (Q^{15m²+7m} − Q^{15m²+13m+2}), with Rogers' identity Σ q^{n²+2n}/(q)_{2n+1} = 1/((q;q²)∞(q⁸,q¹²;q²⁰)∞).
- **Scope:** as in the text.
- **Verdict:** matches.

## v86 Observation M4

- **Lean:** `MockTheta.N73.n73e_obsM4`; `lean/MockTheta/N73EM4.lean`; status proved.
- **Statement:** of v86: below the axis, with the functions on the right at the nome P², Ĝ^{(1)} = L[Ĝ^{(1)}], Ĝ^{(2)} = L[Ĝ^{(3)}], Ĝ^{(3)} = L[Ĝ^{(2)}].
- **Scope:** as in the text.
- **Verdict:** matches.

## v89 Theorem 91

- **Lean:** `MockTheta.N73.n73e_theorem91_a` (a); `MockTheta.N73.n73e_theorem91_b` (b); `MockTheta.N73.n73e_theorem91_c` (c); `MockTheta.N73.n73e_theorem91`; `lean/MockTheta/N73ET91a.lean`, `lean/MockTheta/N73ET91b.lean`, `lean/MockTheta/N73ET91c.lean`; status proved.
- **Statement:** (v89), the whole theorem: for Im x < 0, α ∉ ℤ + xℤ, μ = e^{2πiα}, ν = e^{2πiα/x}, z = e^{2πia}: (a) R^Q_μ = x·L_h[R^P_ν]; (b) 𝒰^Q_μ = L[𝒰^P_ν] and 𝒢̃^Q_μ = L[𝒢̃^P_ν]; (c) L_h[n^P] = J_{P²}·n^Q/(x²J_Q) and 𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q.
- **Scope:** as in the text.
- **Verdict:** matches.

## v93 Observation M10

- **Lean:** `MockTheta.N73.n73f_obsM10`; `lean/MockTheta/N73FT102B.lean`; status proved.
- **Statement:** of v93, whole: below the axis the coefficients of the law at a = ½, ½ + x are x·A = N_{j1}Q^{e_j}Q̃^{−e₁}, x·B = N_{j2}Q^{e_j}Q̃^{−e₂}; hence the period relation g(x) = x⁻¹N·g(−1/x) + ψ(x); and at a = ½ − x the lattice value is u₁ = 1 − u₀ + u₋₁/Q.
- **Scope:** as in the text.
- **Verdict:** matches.

## v96 Corollary 4

- **Lean:** `MockTheta.N73.n73f_corollary4_slit`; `MockTheta.N73.n73f_corollary4` (above the axis); `lean/MockTheta/N73FCor4.lean`, `lean/MockTheta/N73FT102.lean`; status proved.
- **Statement:** ψ = Ψ on ℂ′, where Ψ is the period function of the Maass vector U of v95: Ψ = G⁺ − x⁻¹N·G⁺(−1/x) above the axis and −f + x⁻¹N·f(−1/x) below.
- **Scope:** as in the text.
- **Verdict:** matches.

## v96 Theorem 100

- **Lean:** `MockTheta.N73.n73f_theorem100`; `lean/MockTheta/N73FT100.lean`; status proved.
- **Statement:** (the law of the member y = q above the axis). Let Im x > 0, a ∈ ℂ, z = e^{2πia}, T = e^{πi(2a−1)/x}, and ℬ₀(c₀) = J₀((a − c₀)/b; w̃) − w̃·I((a − c₀ − 1)/b) + w̃·p·T·I((a − c₀)/b), ν₀ = −(b/2π)·(q;q)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}·(p²;p²)∞). Then ℬ₀ is holomorphic near c₀ = ½, ℬ₀(½) = 0, and with a₁ = a − ½ 𝒢(z; q) = ν₀·{ℬ₀′(½) + (2πi/x)·[−pT·I((a₁−1)/b)·𝒢(−p²T; p²) + p⁴T²·I(a₁/b)·𝒢(−p⁴T; p²)]}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v96 Theorem 102

- **Lean:** `MockTheta.N73.n73f_theorem102a` (a); `MockTheta.N73.n73f_theorem102b` (b); `MockTheta.N73.n73f_theorem102c` (c); `MockTheta.N73.n73f_theorem102`; `lean/MockTheta/N73FT102.lean`, `lean/MockTheta/N73FT102B.lean`, `lean/MockTheta/N73FT102C.lean`; status proved.
- **Statement:** all three parts: one function ψ, holomorphic on ℂ′, with G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x) above the axis and g(x) = x⁻¹N·g(−1/x) + ψ(x) below.
- **Scope:** as in the text.
- **Verdict:** matches.

## v110 Lemma P91

- **Lean:** `MockTheta.N74.n74_l_lemmaP91_i` (i); `MockTheta.N74.n74_l_lemmaP91_ii` (ii); `MockTheta.N74.n74_l_lemmaP91_iii` (iii); `MockTheta.N74.n74_l_lemmaP91_iv` (iv); `MockTheta.N74.n74_l_lemmaP91`; `lean/MockTheta/N74LP91.lean`, `lean/MockTheta/N74LP91iv.lean`; status proved.
- **Statement:** of v110, all four parts: (i) n74_l_lemmaP91_i, (ii) n74_l_lemmaP91_ii, (iii) n74_l_lemmaP91_iii, (iv) n74_l_lemmaP91_iv.
- **Scope:** as in the text.
- **Verdict:** matches.

## v110 Theorem 121

- **Lean:** `MockTheta.N74.n74_l_theorem121`; `lean/MockTheta/N74LT121.lean`; status proved.
- **Statement:** for k = 1, 2, 3 and 0 < δ₁, δ₂ < ½, ∫_{Γ(δ₁,δ₂)} F(y)·G_k(y) dy = ℛ(u) + 𝒞_k(u); the integral and both sums converge absolutely.
- **Scope:** as in the text.
- **Verdict:** matches.

## v111 Observation M19

- **Lean:** `MockTheta.N74.n74_i_obsM19_part` (φ^♭ and ψ^♭); `MockTheta.N74.n74_i_obsM19`; `lean/MockTheta/N74IM19.lean`, `lean/MockTheta/N74IM19X.lean`; status proved.
- **Statement:** (v111): the four companions are false theta functions,
- **Scope:** as in the text.
- **Verdict:** matches.

## v113 Observation M21

- **Lean:** `MockTheta.N74.n74_h_obsM21_part` (ℱ(−1) formula and α₋(p) = α₊(−p)); `MockTheta.N74.n74_j_alpha_plus` (α₊); `MockTheta.N74.n74_j_beta_minus` (β₋); `MockTheta.N74.n74_j_beta_plus` (β₊); `MockTheta.N74.n74_j_obsM21`; `lean/MockTheta/N74HM21.lean`, `lean/MockTheta/N74JAlphaP.lean`, `lean/MockTheta/N74JBetaM.lean`, `lean/MockTheta/N74JBetaP.lean`, `lean/MockTheta/N74JM21.lean`; status proved.
- **Statement:** all four formulas: ℱ(−1) = (1 − p)Σ_j (−1)ʲp^{j(3j+2)}(1 + p^{2j+1}), α₋(p) = α₊(−p) termwise, α₊ = (p¹⁴; p²⁸)_∞/Π_{n ≡ ±3,±4,±5,±7,±8,±9,±11 (28)} (1 − pⁿ), β₊ = Q^{1/2}/[Π_{m≢0,±4 (14)} (1 − Q^m) · Π_{m≡±5 (14)} (1 − Q^m)] (Q = p²) and β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11}).
- **Scope:** as in the text.
- **Verdict:** matches.

## v118 Theorem 122

- **Lean:** `MockTheta.N74.n74_f_thm122`; `lean/MockTheta/N74FC122.lean`; status proved.
- **Statement:** for every real c, uniformly for 0 < arg x ≤ arctan ½, M_c = κ·e^{−iπc/3}·exp(i·Cl₂(π/3)/t)·(1 + O(|t|)), t = −2πix, κ = 2^{1/2}3^{−1/4}; in the form n74_d_thm122 of MockTheta.N74DC12.
- **Scope:** as in the text.
- **Verdict:** matches.

## v120 Theorem 123

- **Lean:** `MockTheta.N74.n74_f_thm123`; `lean/MockTheta/N74FC123.lean`; status proved.
- **Statement:** for every real c, uniformly for 0 < arg x ≤ arctan ½, N_c = κ·e^{iπc/3}·exp(−i·Cl₂(π/3)/t)·(1 + O(|t|)), t = −2πix, κ = 2^{1/2}3^{−1/4}; in the form n74_d_thm123 of MockTheta.N74DC13.
- **Scope:** as in the text.
- **Verdict:** matches.

## v121 Theorem 124

- **Lean:** `MockTheta.N74.n74_m_thm124_G` (for G); `lean/MockTheta/N74MT124.lean`; status partial.
- **Statement:** on the ray arg x = arctan ½, for ε = ±1, G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1)), i.e. G(ε)·exp(i·Cl₂/t) → 𝔄_ε as x → 0.
- **Scope:** for G only (the text: for G and G′).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** for G and G′. Status proved; matches.

## v122 Lemma P103

- **Lean:** `MockTheta.N74.n74_k_P103`; `lean/MockTheta/N74KP103.lean`; status proved.
- **Statement:** On the ray tan ε = ½: (I) Λ(a, b) ≤ 0.82 for all a ≥ 0.4, b ≥ 0; (I′) J₁(a) ≤ 0.27 and J₂(a) ≤ 1.6 for all a ≥ 0.
- **Scope:** as in the text.
- **Verdict:** matches.

## v175 Observation M51

- **Lean:** `MockTheta.N75.n75_d_obsM51` (a for N = 2 and N = 4); `lean/MockTheta/N75DM51.lean`; status partial.
- **Statement:** (a) of v175 for N = 2 and N = 4: at a primitive root of unity p of order N (so at ζ̄ for every primitive ζ of that order), for 0 ≤ s < N, T_s(k; p) = 0 exactly in the cases of Theorem 173 (iv): s = 0 with k odd, and for N = 4 also s = 3 with k ≡ 1, 2 mod 4.
- **Scope:** (a) for N = 2 and N = 4 only.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** (a) for every even N ≤ 120 by kernel certificates (primes P ≡ 1 mod N). Still partial ((b) and N > 120 not stated); matches.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`035d96d`) `n77_ll_obsM51ac`: (a) for every even N ≤ 120 (before: N = 2, 4) and (c) for N ≤ 16. Still partial (the text's ranges are not all covered and (b) is open). Matches the stated parts.

## v176 Corollary 41

- **Lean:** `MockTheta.N75.n75_d_cor41_hyp` (the hypotheses of Theorems 176 and 177); `MockTheta.N75.n75_d_cor41_lim` (the limits at q = 1 for the 19 forms); `lean/MockTheta/N75DC41.lean`, `lean/MockTheta/N75DC42.lean`; status partial.
- **Statement:** of v176, the limits: for each of the 19 forms and all d, e, the functions (−, +; (−q)_m, 1/(−q)_n) tend to 2/3 at q = 1, and the functions (−, +; (−q)_m, (−q)_n) satisfy f/ψ → 1/(1 + 2e^{−b v_c}) and t·log|f| → k_c(v_c).
- **Scope:** the analytic part (both hypotheses hold for the 19 forms) and the limits at q = 1; the numerical table is not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`0b58b2c`) `n77_hh_cor41`: the analytic part, (a)–(c) as stated (the hypotheses of Theorems 176, 177 for the 19 forms, and the limits at q = 1). The numerical table is not formalised. Matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`, `d232ee6`) `n77_tt_cor41`, `n77_uu_cor41_240`, `n77_uu_cor41`: given the census table, the counts (916 = 300 + 228 + 194 + 194, …) and the statements for every census function of the families, and the value 1/240 (max H_odd = π²/60 for (1, −1, c), c = 2, 3). Lean notes that the census fit recorded 20/4801 for the eight functions with c = 3 (within 10⁻⁶ of 1/240). The text gives the proved value 1/240 (its table lists κ(1), not the census cells), so nothing in the text needs changing. The irrationality clause is not formalised. Matches the stated parts.

## v176 Theorem 175

- **Lean:** `MockTheta.N75.n75_d_thm175`; `lean/MockTheta/N75DT175b.lean`; status proved.
- **Statement:** of v176 (the sum over m): for a ≥ 1 and all n ≥ 0, with v = nt, I_n = L_n + T_n where |L_n| ≤ C·e^{bv/2}, L_n − 1/(1 + 2e^{−bv}) → 0 uniformly for v ≤ V, and |T_n| ≤ (C/t)·e^{C₁v}·e^{(M(v) − π²/(2a+1))/t}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v176 Theorem 176

- **Lean:** `MockTheta.N75.n75_d_thm176`; `lean/MockTheta/N75DT176.lean`; status proved.
- **Statement:** of v176: if log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1), then f/ψ^{(c,e)} → 1/(1 + 2y_c^b) and t·log|f| → k_c(v_c).
- **Scope:** as in the text.
- **Verdict:** matches.

## v176 Theorem 177

- **Lean:** `MockTheta.N75.n75_d_thm177`; `lean/MockTheta/N75DT177.lean`; status proved.
- **Statement:** of v176: if log²2·c/(2(ac − b²)) < π²/(2a + 1), then f(e^{−t}) → (1/3)·1/(1 − s₂/2), i.e. 2/3 for s₂ = +1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v177 Corollary 42

- **Lean:** `MockTheta.N75.n75_d_cor42` (the analytic parts of i and iii); `lean/MockTheta/N75DC42.lean`; status partial.
- **Statement:** of v177, the analytic parts of (i) and (iii): for each of the 19 census forms (a, b, c) and all d, e with a + d, c + e even, at every root of unity ζ of odd order N: (i) the functions (−, +; (−q)_m, 1/(−q)_n) (s₂ = ±1) have the radial limit f(ζe^{−t}) → f°(ζ), so they are bounded on the radius; (iii) the functions (−, +; (−q)_m, (−q)_n) satisfy f/E_β → Ω⁻(ζ), and t·log|f| → k_c(v_c)/N² where Ω⁻(ζ) ≠ 0.
- **Scope:** the analytic parts of (i) and (iii); (ii) and the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`4a75fae`) `n77_hh_cor42`: the analytic parts of (i), (ii) and (iii) ((ii) added). The numerical statements are not formalised. Matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor42`: given the census table, with the counts (1,115 cells, all exponent 0; 494 bounded functions) and the radial limits for every census function of the families. Matches the stated parts.

## v177 Theorem 178

- **Lean:** `MockTheta.N75.n75_d_thm178`; `lean/MockTheta/N75DT178b.lean`; status proved.
- **Statement:** of v177: for a ≥ 1 and all n ≥ 0, with v = nt: I_n = L_n + T_n where |L_n| ≤ C·e^{C₁v}, L_n − A_n(v)/(1 + 2e^{−bNv}) → 0 uniformly for v ≤ V₀, and |T_n| ≤ (C/t)·e^{C₁v}·e^{(M(Nv) − π²/(2a+1))/(N²t)}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v177 Theorem 179

- **Lean:** `MockTheta.N75.n75_d_thm179`; `lean/MockTheta/N75DT179.lean`; status proved.
- **Statement:** of v177: if log²2·c/(2(ac − b²)) < π²/(2a + 1), then at every root of unity ζ of odd order N, f(ζe^{−t}) → f°(ζ) = (1/3)·(1/(1 − s₂/2))·Σ_{0≤r,s<N} (−1)^r s₂^s ζ^{E(r,s)}(−ζ; ζ)_r/(−ζ; ζ)_s; in particular f is bounded on the radius.
- **Scope:** as in the text.
- **Verdict:** matches.

## v177 Theorem 180

- **Lean:** `MockTheta.N75.n75_d_thm180` (with C/t in place of C/√t in the upper bound); `lean/MockTheta/N75DT180.lean`; status partial.
- **Statement:** of v177: let F₂ = (−q)_n, s₂ = +1, log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1), β_n = q^{E₂(n)}(−q)_n and E_β = Σ_k β_{Nk}. Then c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/t)·e^{k_c(v_c)/(N²t)}, f/E_β → Ω⁻(ζ), and where Ω⁻(ζ) ≠ 0, t·log|f| → k_c(v_c)/N².
- **Scope:** with C/t in place of the text's C/√t in the upper bound for |E_β|, hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** now with the text's C/√t. Status proved; matches.

## v178 Lemma P172

- **Lean:** `MockTheta.N75.n75_j_P172a` (a); `lean/MockTheta/N75JP172.lean`; status partial.
- **Statement:** At q = ζe^{−t}, ζ a primitive root of unity of even order N = 2M, with Φ⁻(ε) = Σ_n (−1)^n q^{n²+εn/2}/(−q)_n and E of Theorem 161: Φ⁻(ε)/E → λ⁻_ε(ζ) = φ^{1/2}·λ_{ε+N}(ζ) for every even ε, and |Φ⁻(ε)| ≤ (C/t²)·e^{π²/(15N²t)}; for ε ≥ 0 the limit is Λ⁻_ε = Σ_{c<N} (−1)^c ζ^{c²+εc/2}x_N^{2c+ε/2}/(−ζx_N; ζ)_c = φ^{1/2}Λ_{ε+N}.
- **Scope:** (a) only.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `8c18f1f`):** adds (b), (c): D_r(k) entire, its values at integers, and the bound for Re k ≥ −J − ½. Still partial; matches.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds (d). Status proved; matches.

## v179 Lemma P173

- **Lean:** `MockTheta.N75.n75_lemmaP173` (the monotonicity and W(1)); `lean/MockTheta/N75EP173.lean`; status partial.
- **Statement:** (i) ∂R/∂U = −log|1 − e^{−U−iΘ}| for U > 0; (ii) R(·; Θ) increases on [0, ∞) if cos Θ ≥ 1/2 (so for |Θ| ≤ π/3) and decreases if cos Θ ≤ 0; (iii) R(0; Θ) = πΘ/2 − Θ²/4 for 0 ≤ Θ ≤ 2π; (iv) R(U; Θ) → π²/6; (v) W(1) = −π²/4.
- **Scope:** the analytic part (the derivative, the monotonicity, R(0; Θ), the limit, W(1) = −π²/4); the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds the inequalities (a), (b) (W(3) ≤ −0.447 and the values of S_HH). Status proved; matches.

## v179 Theorem 183

- **Lean:** `MockTheta.N75.n75_thm183_bounds` (the bounds on the terms); `lean/MockTheta/N75ET184.lean`; status partial.
- **Statement:** at q = ζe^{−t}, ζ a primitive root of unity of even order N = 2M: |c_j| ≤ C·t^{⌊(j−1+M)/N⌋} and |c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋} for 0 < t ≤ 1, C depending on j, j′.
- **Scope:** the bounds on the terms c_j, c_{j,j′}; the rest of the statement is not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `8c18f1f`):** adds (a), the one-variable case under W(α) < 0. Still partial ((b) given as hypothesis elsewhere); matches.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds (b) (two variables). Status proved; matches. (Round 27 checked the bounds of (b) numerically and found them sharp.)

## v179 Theorem 184

- **Lean:** `MockTheta.N75.n75_thm184` (given Theorem 183); `lean/MockTheta/N75ET184.lean`; status partial.
- **Statement:** (radial limits and expansions), at q = ζe^{−t}, ζ a primitive root of unity of even order N = 2M, given Theorem 183 of v179 (n75_H183b for two variables, n75_H183a for one): (1) f is bounded on the radius; (2) f(ζe^{−t}) → f^♭(ζ) = Σ_{j,j′=1}^{M} c_{j,j′}(ζ); (3) f(ζe^{−t}) has an asymptotic expansion Σ_n a_n t^n to all orders; (4) at ζ = −1: f^♭(−1) = 4σσ′(−1)^{(α−δ)/2+b+(γ−ε)/2}; (5) one variable: I → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}, with an expansion to all orders.
- **Scope:** given Theorem 183 (as hypotheses on the terms).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `8c18f1f`):** adds the one-variable case unconditionally (limit and expansion). Still partial; matches.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** whole, with the formal series of the coefficients. Status proved; matches.

## v180 Lemma P175

- **Lean:** `MockTheta.N75.n75_lemmaP175` (the cases b ≥ 0 and α = 1); `lean/MockTheta/N75EP173.lean`; status partial.
- **Statement:** (a) if b ≥ 0, a_g ≥ 0 and α ≥ 0: S_F = W(α); (b) if α = 1 and a_g ≥ b²: S_F ≤ −π²/4, and the pointwise form of S_F < 0 used in Theorem 185 holds (n75_SFneg a_g 1 b).
- **Scope:** the cases b ≥ 0 and α = 1 only.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** adds (c), (d). Status proved; matches.

## v180 Theorem 185

- **Lean:** `MockTheta.N75.n75_thm185` (given Theorem 181); `lean/MockTheta/N75ET185b.lean`; status partial.
- **Statement:** (case A: a factor (−q) and an alternating variable), at q = ζe^{−t}, ζ a primitive root of unity of even order N = 2M, f = Σ_g T_g·I_g, T_g = s_g^g q^{(a_g g²+d_g g)/2}(−q)_g, I_g = Σ_h σ^h q^{(αh²+δh)/2+bgh}/(−q)_h, c_j(g) = 2σ^j q^{((α−1)j²−(δ−1)j)/2−bjg}(−q)_{j−1}, given Theorem 181 of v178 (n75_H181) and S_F < 0 (n75_SFneg): (1) for every J, f = −Σ_{g<NJ} Σ_{j=1}^{NJ} T_g c_j(g) + O(t^J) (for J = 0: f is bounded), the series over g converging absolutely; (2) f(ζe^{−t}) → f^♮(ζ) = −2·Σ_{g<M} Σ_{j=1}^{M} s_g^g σ^j ζ^{…}(−ζ; ζ)_g(−ζ; ζ)_{j−1}; (3) f(ζe^{−t}) has an asymptotic expansion Σ_k A_k t^k to all orders; (4) at ζ = −1: f^♮(−1) = −2σ(−1)^{(α−δ)/2}.
- **Scope:** given Theorem 181 of v178 and S_F < 0 (hypotheses).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `8c18f1f`):** unconditional (Theorem 181 now proved). Status proved; matches.

## v180 Theorem 186

- **Lean:** `MockTheta.N75.n75_thm186`; `lean/MockTheta/N75ET186.lean`; status proved.
- **Statement:** (case B: two factors (−q)), at q = ζe^{−t}, ζ a primitive root of unity of even order N = 2M, f = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n with E(m, n) = (am² + dm)/2 + bmn + (cn² + en)/2, a, c > 0, ac > b²: (1) for every J, f = Σ_{m,n<NJ} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n + O(t^J) (for J = 0: f is bounded on the radius), the double series converging absolutely; (2) at q = ζ the terms with m ≥ M or n ≥ M are 0, so f(ζ) = Σ_{m,n<M} … is the terminating series; (3) f(ζe^{−t}) → f(ζ); (4) f(ζe^{−t}) has an asymptotic expansion Σ_k A_k t^k to all orders; (5) f(−1) = 1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v180 Theorem 187

- **Lean:** `MockTheta.N75.n75_j_theorem187`; `lean/MockTheta/N75JT187.lean`; status proved.
- **Statement:** Let F₁ = (−q)_m, F₂ = 1/(−q)_n, c = 2, s₂ = σ′ = −1, s₁ = ±1, a ≥ 1, b ≥ −1, e even. Then f = Σ_m s₁^m q^{(am²+dm)/2}(−q)_m·Φ⁻(e + 2bm), and at q = ζe^{−t}, N = 2M: f/E → Σ_{m<M} s₁^m ζ^{(am²+dm)/2}(−ζ; ζ)_m λ⁻_{e+2bm}(ζ) with λ⁻_ε = φ^{1/2}λ_{ε+N}. Where the limit is not 0, t·log|f| → π²/(15N²), so κ(ζ) = 1/60. At ζ = −1 the limit is λ⁻_e(−1) = φ^{1/2}λ_{e+2}(−1), and f/f₀ → −φ^{3/2}, φ^{−1/2}, −φ^{1/2} for e = 0, 2, 4.
- **Scope:** as in the text.
- **Verdict:** matches.

## v181 Corollary 47

- **Lean:** `MockTheta.N75.n75_j_cor47` (the hypotheses of Theorems 188 and 189); `lean/MockTheta/N75JC47.lean`; status partial.
- **Statement:** of v181, the analytic part: the hypothesis of Theorem 188 holds for the 19 census forms, and Theorem 189 applies to the form (2, −1, 2) with μ = π²/30.
- **Scope:** the analytic part (the hypotheses of Theorems 188, 189 for the census forms); the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`4a75fae`) `n77_hh_cor47`: the analytic part, with Theorems 188, 189 applied to the forms (`n77_hh_thm188_forms`). Matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor47`: given the census table, with the counts (222, six, 422 + 494). Matches the stated parts.

## v181 Theorem 188

- **Lean:** `MockTheta.N75.n75_h_thm188` (b ≥ 0); `MockTheta.N75.n75_h_thm188_neg` (b < 0); `MockTheta.N75.n75_h_thm188_all`; `lean/MockTheta/N75HT188.lean`, `lean/MockTheta/N75HT188n.lean`; status proved.
- **Statement:** of v181 (a factor (−q) without a sign and a factor 1/(−q)): suppose b ≥ 0, or b < 0 with (a − ½)c ≥ b² and |b|·v_c < log 2. Then c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)} and f/E_β → Ω⁺(ζ); where Ω⁺(ζ) ≠ 0, N²t·log|f| → k_c(v_c) (so κ(ζ) = k_c(v_c)/(4π²)).
- **Scope:** as in the text.
- **Verdict:** matches.

## v181 Theorem 189

- **Lean:** `MockTheta.N75.n75_j_thm189`; `lean/MockTheta/N75JT189.lean`; status proved.
- **Statement:** Two factors (−q) without signs, ζ a primitive root of unity of odd order N, q = ζe^{−t}, τ_{m,n} = q^{E(m,n)}(−q)_m(−q)_n, f = Σ τ_{m,n}, E_τ = Σ_{k,l} τ_{Nk,Nl}. H_odd is strictly concave with one maximiser (U*, V*) on the closed quadrant (H_odd(U, V) ≤ μ − Q(U − U*, V − V*), μ = max H_odd); for b ≤ 0 it is interior. If it is interior: x₁^{aN}x₂^{bN}(1 + x₁^N) = 1, x₁^{bN}x₂^{cN}(1 + x₂^N) = 1; c₁e^{μ/(N²t)} ≤ |E_τ| for small t; Σ|τ_{m,n}| ≤ (C/t)e^{μ/(N²t)} (so |E_τ| and |f| are at most this); f/E_τ → Ξ⁺(ζ); and where Ξ⁺(ζ) ≠ 0, N²t·log|f| → μ. For (2, −1, 2): U* = V* = log φ, μ = π²/30, x₁ = x₂ = φ^{−1/N}, μ/(4π²) = 1/120. For N = 1: E_τ = f and Ξ⁺ = 1.
- **Scope:** as in the text.
- **Verdict:** matches.

## v182 Theorem 190

- **Lean:** `MockTheta.N75.n75_thm190a` (a, given Theorem 181); `MockTheta.N75.n75_thm190b` (b, given Theorems 181 and 183); `MockTheta.N75.n75_thm190c` (c, given Theorems 181 and 183); `MockTheta.N75.n75_thm190` (given Theorems 181 and 183); `lean/MockTheta/N75ET190.lean`, `lean/MockTheta/N75ET190b.lean`; status partial.
- **Statement:** (the mirror, bounded functions), the three parts together at a primitive root of unity ζ of even order N = 2M, q = ζe^{−t}: (a) case A, f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J); (b) two factors 1/(−q), f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J); (c) both variables alternating, f − 4σσ′q^{(α−δ)/2+(γ−ε)/2+b}𝔪_g𝔪_h f = O(t^J).
- **Scope:** (a) given Theorem 181; (b), (c) given Theorems 181 and 183 (hypotheses).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `8c18f1f`):** (a) unconditional (Theorem 181 proved); (b), (c) still given Theorem 183. Still partial; matches.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** (b), (c) unconditional (Theorem 183 proved). Status proved; matches.

## v187 Theorem 194

- **Lean:** `MockTheta.N75.n75_thm194` (given Theorem 184); `lean/MockTheta/N75ET194.lean`; status partial.
- **Statement:** (the roots of even order), at a primitive root of unity ζ of even order N = 2M, e = 2k + 1, P(i) = (−ζ; ζ)_i, Δ_e = 4(−1)^{M+(e−1)/2} P(M−1) Σ_{i<M} P(i): (1) φ = −Σ_{−M≤m<0} a_m V_e^{(m)} + Δ_e, where a_m, V_e^{(m)} are continued below 0 by their recurrences a_m(1 + ζ^m) = −a_{m−1}ζ^m, V^{(m)} − V^{(m−1)} = 2c_m(e); (2) the sum is −2·Σ_{i<M} (−1)^i P(i)(V_{−e}^{(i)} − 1) = −4·Σ_{i<M} (−1)^i P(i) Σ_{n=1}^{i} c_n(−e); (3) Δ_{−e} = −Δ_e.
- **Scope:** given Theorem 184 (formalised only given Theorem 183).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** unconditional (Theorem 184 proved). Status proved; matches.

## v219 Lemma P273

- **Lean:** `MockTheta.N75.n75_i_H273c` (c, given a and b); `MockTheta.N75.n75_k_P273ab` (a and b); `MockTheta.N75.n75_k_P273`; `lean/MockTheta/N75IH273.lean`, `lean/MockTheta/N75KP273.lean`; status proved.
- **Statement:** of v219: (a), (b) as in n75_k_P273ab, and (c) (n75_g_H273c: the factorial bounds for b^±_j, d^±_j and the remainder bound of the expansion of G_{±z}).
- **Scope:** as in the text.
- **Verdict:** matches.

## v219 Theorem 232

- **Lean:** `MockTheta.N75.n75_g_T232` (given Lemma P273); `MockTheta.N75.n75_i_T232` (given Lemma P273 a and b); `MockTheta.N75.n75_k_T232`; `lean/MockTheta/N75GT232.lean`, `lean/MockTheta/N75IC84.lean`, `lean/MockTheta/N75KP273.lean`; status proved.
- **Statement:** of v219: with J = ⌊√n/2⌋, J₄ = ⌊√n/8⌋, c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n}).
- **Scope:** as in the text.
- **Verdict:** matches.

## v222 Lemma P281

- **Lean:** `MockTheta.N75.n75_c2_P281` (a, b and c, with the winding number replaced by the zero count); `lean/MockTheta/N75C2P281.lean`; status partial.
- **Statement:** of v222 (computer-assisted: the certificates of N75C2Zeros).
- **Scope:** (a)–(c) by kernel-checked certificates, with the winding number replaced by the zero count of f in G′ (equivalent by the argument principle, not proved as such), hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`8353a7a`) `MockTheta.N77.n77_jj_P281`: whole, with the winding number 2 of f along ∂G′ in place of the zero count. Matches; whole.

## v222 Lemma P282

- **Lean:** `MockTheta.N75.n75_c2_P282`; `lean/MockTheta/N75C2P282.lean`; status proved.
- **Statement:** of v222: 𝔟_i is holomorphic on |ξ| < 0.482 and bounded on |ξ| ≤ 0.48; near 0 it is the 𝔟_i of v211 (the soft one of MinusP247, on a small disc).
- **Scope:** as in the text.
- **Verdict:** matches.

## v222 Theorem 235

- **Lean:** `MockTheta.N75.n75_c2_T235_a` (a); `MockTheta.N75.n75_c2_T235_b` (b); `MockTheta.N75.n75_c2_T235_c` (c); `MockTheta.N75.n75_c2_T235`; `lean/MockTheta/N75C2T235.lean`; status proved.
- **Statement:** of v222, all parts: (a) n75_c2_T235_a, (b) n75_c2_T235_b, (c) n75_c2_T235_c, with their scope notes (R = 0.48, 𝔟_i of Lemma P282).
- **Scope:** as in the text.
- **Verdict:** matches.

## v227 Lemma P291

- **Lean:** `MockTheta.N76.n76_P291` (given Lemma P289 (a)); `lean/MockTheta/N76GP291.lean`; status partial.
- **Statement:** of v227 (from H to ℒ′), given part (a) of Lemma P289: for τ = ρe^{iφ}, 0 < ρ ≤ 1/2, π/12 ≤ φ < π/2, 𝔑 is integrable on ℒ′ and ∫_H 𝔑 du = ∫_{ℒ′} 𝔑 du.
- **Scope:** given Lemma P289 (a) (the poles of 𝔐, 𝔑), not yet formalised.
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** unconditional (P289 (a) proved). Status proved; matches.

## v227 Theorem 237

- **Lean:** `MockTheta.N76.n76_T237a` (a, given Lemma P289 (a)); `MockTheta.N76.n76_T237b` (b, given Lemma P289 (a)); `lean/MockTheta/N76GT237.lean`; status partial.
- **Statement:** of v227, given part (a) of Lemma P289: |K₋(τ)| ≤ C·e^{−V sin φ/(2|τ|)} on 𝒰 with an absolute constant C.
- **Scope:** (a), (b) given Lemma P289 (a).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `b8dff3c`–`8289423`):** (a)–(d) unconditional, with absolute constants. Status proved; matches.

## v228 Lemma P293

- **Lean:** `MockTheta.N76.n76_gp_P293`; `lean/MockTheta/N76GP293.lean`; status proved.
- **Statement:** (𝔏 is a line of descent): for π/12 ≤ φ ≤ π/2 and all real λ, h_φ(λ) ≥ 0.05·min(λ², |λ|), where h_φ(λ) = Re[e^{−iφ}(Φ(u_s) − Φ(u_s + λe^{iθ}))], θ = π/12, u_s = −π/6, Φ(u) = −u²/2 + Li₂(e^{iû})/2, û = u + π/2.
- **Scope:** as in the text.
- **Verdict:** matches.

## v230 Corollary 95

- **Lean:** `MockTheta.N76.n76_cor95_a` (a, given Theorem 240 (c)); `MockTheta.N76.n76_cor95_b` (b, given Theorem 240 (c)); `MockTheta.N76.n76_cor95_c` (c, given Theorem 240 (b)); `MockTheta.N76.n76_cor95` (given Theorem 240); `lean/MockTheta/N76FCor95.lean`, `lean/MockTheta/N76FCor95c.lean`; status partial.
- **Statement:** of v230, (a), (b) and (c) (see n76_cor95_a, n76_cor95_b, n76_cor95_c for the scope), from the coefficient bound |𝔟_j| ≤ K·1.95^{−j} of Theorem 240 (b) (which gives Theorem 240 (c) by Lemma P243 (a) of v210, n76_aP_bound).
- **Scope:** from Theorem 240 (b), (c), which are formalised only given Lemma P298 (a) at the conjugate saddle and P299 (b).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** without hypotheses. Status proved; matches.

## v230 Lemma P299

- **Lean:** `MockTheta.N76.n76_lemP299_d` (d, given Lemma P299 (b)); `lean/MockTheta/N76FP299d.lean`; status partial.
- **Statement:** of v230: 𝔟^σ = bB u is analytic and bounded on |σ| ≤ 1.95, and |𝔟^σ_j| ≤ K_σ·1.95^{−j}.
- **Scope:** (d) given (b).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** (b) constructed (the inverse u), so (d) is unconditional. Status proved; matches.

## v230 Theorem 240

- **Lean:** `MockTheta.N76.n76_thm240_of_P299b` (given Lemmas P298 (a) at the conjugate saddle, P299 (b)); `MockTheta.N76.n76_thm240_a` (a, given Lemma P298 (a) at the conjugate saddle); `MockTheta.N76.n76_thm240_b` (b, given Lemmas P298 (a) at the conjugate saddle, P299 (d)); `MockTheta.N76.n76_thm240_c` (c, given Lemmas P298 (a) at the conjugate saddle, P299 (d)); `MockTheta.N76.n76_thm240` (given Lemmas P298 (a) at the conjugate saddle, P299 (d)); `lean/MockTheta/N76FP299d.lean`, `lean/MockTheta/N76FThm240.lean`; status partial.
- **Statement:** of v230, (a), (b) and (c) together (see n76_thm240_a, n76_thm240_b, n76_thm240_c for the scope).
- **Scope:** given Lemma P298 (a) at the conjugate saddle and Lemma P299 (b) (the saddle lemmas, not yet formalised).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** without hypotheses (P298 (a) at the conjugate saddle and P299 (b) proved). Status proved; matches.

## v231 Observation M96

- **Lean:** `MockTheta.N76.n76_m96_a` (a); `lean/MockTheta/N76BM96.lean`; status partial.
- **Statement:** of v231, for every odd m: let gcd(h, m) = 1, ζ = e^{2πih/m}, y > 0 with y^m = 1/φ (y = φ^{−1/m}), A = A(h/m; 1). Then A = 0 if and only if 5 ∣ m and h ≡ ±2 (mod 5); at all other h/m, |A| ≥ 0.852; and at m = 3 (the fractions 1/3, 2/3), 0.852 < |A| < 0.853.
- **Scope:** (a) only.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`9dc4298`) `n77_rr_m96_b`: (b) at α = 0, c₁(0) = 11/60 exactly; more precisely |F/𝔏 − e^{11t/60}| ≤ Ct^{1/2}e^{−π²/(60t)}, so every coefficient of the expansion in t is that of e^{11t/60}. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_c9_obsM96` (whole), `n77_b9_obsM96b`: (a) for every odd m (the text: m ≤ 35 and 45), A = 0 iff 5 | m and h ≡ ±2, |A| ≥ 0.852 otherwise, 0.852 < |A| < 0.853 at m = 3; a₀ to ten digits; (b) F/𝔏 − 1 = c₁(α)t + O(t²) for |α| ≤ 1/10 with c₁ = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³), 11/60 at α = 0, and |c₁| at 0.05, 0.09, 0.1 (and the complex values to 10⁻⁷ in `n77_b9_obsM96b`). I evaluated the closed form myself: 11/60, 0.1834135 − 0.0039761i, 0.1836155 − 0.0072985i, 0.1836915 − 0.0081635i, the values of the 24 Dec correction; the moduli 0.18346, 0.18376, 0.18387 round to the printed 0.1835, 0.1838, 0.1839. Matches the corrected text; whole.

## v232 Lemma P305

- **Lean:** `MockTheta.N76.n76_lemP305_a` (a, given Lemma P304 (b), Theorem 240 (b)); `MockTheta.N76.n76_lemP305_b` (b, given Lemma P304 (b), Theorem 240 (b)); `MockTheta.N76.n76_lemP305` (given Lemma P304 (b), Theorem 240 (b)); `lean/MockTheta/N76FP305.lean`; status partial.
- **Statement:** of v232, (a) and (b) (see n76_lemP305_a, n76_lemP305_b for the scope).
- **Scope:** given Lemma P304 (b) and Theorem 240 (b).
- **Verdict:** matches the stated parts.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** for every Λ, without hypotheses (P304 (b), Theorem 240 (b) proved). Status proved; matches.

## v234 Observation M97

- **Lean:** `MockTheta.N76.n76_cm97` (a and b, without the zero counts); `lean/MockTheta/N76CCor109Z.lean`; status partial.
- **Statement:** of v234. Let m ≥ 3 be odd, gcd(h, m) = 1, ζ = e^{2πih/m}, and A(h/m; z) = W₀ at the cyclic data w² + w = z^{−m}, y^m = w. (a) For odd 3 ≤ m ≤ 27 (and more generally for odd m ≤ 501, odd prime powers, and m = 5p^a, 3p^a with p ≥ 7 prime): on |z| = 1 with |w| < 1, A(h/m; z) = 0 iff 5 ∣ m and (z = 1, h ≡ ±2) or (z = ζ, h ≡ ±1 (mod 5)). (b) For odd 3 ≤ m ≤ 99 (and more generally for m as in (a) or 5 ∤ m): W_j = A(h/m; ζ^j) (with |w| < 1) vanishes iff 5 ∣ m and (j ≡ 0, h ≡ ±2) or (j ≡ 1 (mod m), h ≡ ±1 (mod 5)), the zeros of Corollary 99 (c).
- **Scope:** (a) and (b) without the zero counts.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`41cd28e`) `MockTheta.N77.n77_f_m97`: whole, including the zero counts (1356 roots) and min |W_j| ≥ 0.0546 for all odd m ≤ 99 (17 certificate files). Matches; whole.

## v236 Theorem 247

- **Lean:** `MockTheta.N76.n76_thm247_a` (a); `MockTheta.N76.n76_thm247_b` (b); `MockTheta.N76.n76_thm247`; `lean/MockTheta/N76BT247.lean`; status proved.
- **Statement:** of v236: parts (a) and (b).
- **Scope:** as in the text.
- **Verdict:** matches.

## v237 Observation M99

- **Lean:** `MockTheta.N76.n76_m99_a` (a, except the minimality of the modulus at 1/5); `lean/MockTheta/N76BM99.lean`; status partial.
- **Statement:** of v237: for every odd m with 5 ∣ m, gcd(h, m) = 1, h ≡ ±1 (mod 5), ζ = e(h/m): S′_{m−1}(1; ζ) ≠ 0; at h/m = 1/5, 4/5 its modulus is 2 sin(π/5); and in ℤ[ζ_m] (𝓞 K, K = ℚ(ζ_m)) the 𝔭-adic valuation of S′_{m−1}(1; ζ) at every prime 𝔭 ∋ 5 is 1 when m = 5r, 5 ∤ r, and 9 when m = 25r, 5 ∤ r (r odd).
- **Scope:** (a), except the minimality of the modulus at 1/5.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `fbb41c0` … `ba47e21`):** (`7fb0cff`) `MockTheta.N77.n77_f_m99_a`: (a) whole. The 136 fractions are counted. S′_{m−1}(1; ζ) ≠ 0 for every odd 5 ∣ m (no bound on m). For m ≤ 85 the modulus is ≥ 2 sin(π/5), with equality exactly at m = 5 (the minimality, which was missing before; the commit says a certified ball recurrence). The 𝔭-adic valuations are 1 for 5 ‖ m and 9 for 25 ‖ m. Matches; the observation stays partial through its other parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_e9_m99` (whole): (a) is `n77_f_m99_a` (136 fractions, non-vanishing, the minimum 2 sin(π/5) attained only at m = 5, valuations 1 and 9 for 5 ‖ m and 25 ‖ m, in general); (b) `n77_e9_m99b`: for 5 | m, h ≡ ±2, ψ₁ bounded and |F(e^{−t}; ζe^{−t})| = C′t^{1/2}e^{π²/(60m²t)} + O(te^{…}) with C′ = (π/(5m))^{1/2}φ^{−1/m}|T′_m(1; ζ)| ≠ 0. I computed C′ myself from the recursion of the Schur polynomials: 0.6124, 1.0645, 0.9186 at 2/5, 2/15, 7/15, the measured 0.612, 1.064, 0.918. Stronger than the text's numerical (b); matches; whole.

## v241 Theorem 259

- **Lean:** `MockTheta.N76.n76_thm259_b_lim` (b); `MockTheta.N76.n76_thm259_a_exp` (a, the first display); `MockTheta.N76.n76_thm259_a` (a); `MockTheta.N76.n76_thm259`; `MockTheta.N76.n76_thm259_a_table` (a, the table); `lean/MockTheta/N76BT259b.lean`, `lean/MockTheta/N76BT259d.lean`, `lean/MockTheta/N76BT259r.lean`; status proved.
- **Statement:** of v241: (a) at odd m and (b) at even m.
- **Scope:** as in the text.
- **Verdict:** matches.

## v246 Corollary 109

- **Lean:** `MockTheta.N76.n76_corollary109`; `lean/MockTheta/N76CCor109Z.lean`; status proved.
- **Statement:** (v246). For every odd 3 ≤ m ≤ 501 and every primitive m-th root of unity ζ, (★) holds: gcd(Q_m, Q*_m) = u + 1 for m = 3, (u − η)(u − η^{−1}) for 5 ∣ m (η = ζ^{(m+1)/2}), and 1 otherwise. In particular Observation M97 (a) and (b) of v234 hold for all odd 3 ≤ m ≤ 501: for ζ = e^{2πih/m}, gcd(h, m) = 1, on |z| = 1 with |w| < 1, A(h/m; z) = 0 iff 5 ∣ m and (z = 1, h ≡ ±2) or (z = ζ, h ≡ ±1 (mod 5)), and W_j = A(h/m; ζ^j) = 0 iff 5 ∣ m and (j ≡ 0, h ≡ ±2) or (j ≡ 1 (mod m), h ≡ ±1).
- **Scope:** as in the text.
- **Verdict:** matches.

## v254 Observation M102

- **Lean:** `MockTheta.N76.n76_m102` (1, and 2 given c_X(a) ≠ 0 for F); `lean/MockTheta/N76BM102.lean`; status partial.
- **Statement:** of v254 (the Stokes line), for X odd, z = e^{2πia}, θ = arg z^X, along s → 0⁺: 1. if θ_c < |θ|, then F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X), and 𝒲(T; p), 𝒲(p²T; p) tend to 1/(1 − 2z^X); 2. if |θ| < θ_c, then 𝒲(T; p) and 𝒲(p²T; p) grow exponentially (|𝒲| ≥ e^{c/s}, c > 0), and so does F(z; ζe^{−s}) when c_X(a) ≠ 0. Also: θ_c ∈ (0, π) is the zero of σ(θ) = Re S_θ(u₊), positive below and negative above θ_c, and σ(0) = π²/120.
- **Scope:** 1, and 2 given c_X(a) ≠ 0 for F (as the text says).
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`0ba8c0a`) `n77_rr_m102`: part 2 for F now also at z = ζ = e^{2πi/X} for every odd X, including 5 ∣ X through the second-order saddle; otherwise it is still given c_X(a) ≠ 0. Matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_e9_m102`: part 2 for F also for X = pᵃr, r ∈ {7, 9, 11, 13}, p ≥ 7 prime, p ∤ rD₁D₂ (`n77_e9_cls`), besides c_X(a) ≠ 0, z = ζ, X ≤ 501 and the class of `n77_j8_m102`. Matches; still in part (part 2 for every X).

## v261 Observation M107

- **Lean:** `MockTheta.N76.n76_m107_a` (a for Q = e^{2πi/h} and h ≤ 81); `lean/MockTheta/N76CM107a.lean`; status partial.
- **Statement:** of v261, for Q = e^{2πi/h} and odd 5 ≤ h ≤ 71, h = 81: the number of zeros of P_{h,Q}(x) = Σ_{m ≤ d} Q^{m²} x^m / (Q; Q)_m (d = (h − 1)/2, with multiplicity) in |x| < 1 is ⌊h/5⌋, except h = 39, 49, 59, 69, where it is ⌊h/5⌋ + 1.
- **Scope:** (a) for Q = e^{2πi/h}, odd 5 ≤ h ≤ 71 and h = 81 (the text also h = 91, 101, 111 and the other Q); (b) not stated.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`c2a1f7f`) `n77_f_m107_a`: (a) with certificates up to h = 111 (now including 91, 101, 111) and all j at h = 31. (b) is not stated. Matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`bcdb396`) `n77_uu_m107b`, `n77_uu_m107c`, `MockTheta.N77.n77_uu_m107`: whole, with (b) and (c) by certified Newton discs (the near-circle zero at h = 39, 49, 59, 69, 53, 63; the mirror distances, with the exceptions h = 47, 81, 91). Matches; whole.

## v74 Theorem 69

- **Lean:** `MockTheta.N73.n73d_theorem69a` (a); `MockTheta.N73.n73d_theorem69b` (b); `MockTheta.N73.n73d_theorem69`; `lean/MockTheta/N73DT69b.lean`, `lean/MockTheta/N73DT69c.lean`; status proved.
- **Statement:** (a) W(−e^{−ε}) = C₀e^{π²/(20ε)}(1 + O(ε)), C₀ = √2·ϕ/5^{1/4}, ϕ = (√5 − 1)/2; (b) the complete expansion with b_k = Σ_{i+j=k}((−5/24)^i/i!)a_j, a_k the Laplace coefficients at u₀ = log ϕ.
- **Scope:** as in the text, with the coefficients explicit.
- **Verdict:** matches.

## v227 Corollary 92

- **Lean:** `MockTheta.N76.n76_C92a` (a); `MockTheta.N76.n76_C92b` (b); `MockTheta.N76.n76_C92c` (c); `MockTheta.N76.n76_C92d` (d); `MockTheta.N76.n76_C92`; `lean/MockTheta/N76ICor92.lean`, `lean/MockTheta/N76ICor92d.lean`; status proved.
- **Statement:** (a) the exact relations of e₁, o₁, o₂ and the bounds |e₁ − 1| ≤ 0.18, |o₁| ≤ 0.69, |o₂| ≤ 0.39 for |p| ≤ ½; (b) the three differences of size e^{−V sin φ/(2ρ)} with K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ); (c), (d) the expansions of G(−i; e^{−τ}) and g_i on the two sides of σ = π²/V.
- **Scope:** as in the text; the text's side conditions tan(π/12) < Λ₁, Λ₂ < Λ are not needed; Theorem 31 of v41 in analytic form.
- **Verdict:** matches.

## v267 Corollary 134

- **Lean:** `MockTheta.N76.n76_h_cor134` (T_g and K unexpanded, given Lemma P362); `lean/MockTheta/N76HCorMain.lean`; status partial.
- **Statement:** F = T_g(1 + O(|x|)) + pTK(1 + δ₂) + 1/(1 − 2z) + O(|x|) for 0.30 ≤ a ≤ 0.95, ε₀ ≤ arg x ≤ 60°, and the K-form where arg x > arctan(a/γ) − 45°.
- **Scope:** given Lemma P362 (through Theorem 299) and v265 Corollary 132; T_g and K unexpanded.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`42b6e64`) `MockTheta.N77.n77_c_cor134` no longer assumes Lemma P362, now proved in Lean for a contour of its own. Both statements are as before: δ₂ ≤ 2e^{−π sin(arg x)/|x|}, and on compact sets with arctan(a/γ) < arg x + 45° the bound δ₃ ≤ 2e^{−2π(1−a) sin(arg x)/|x|}. T_g and K are unexpanded, as before. Matches; partial only for the unexpanded form.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`05b5dec`, `f43b470`) `n77_kk_cor134` and `MockTheta.N77.n77_mm_cor134`: whole, with T_grow in closed form and K = T_ker(1 + O(|x|)) uniformly in a. Matches; whole.

## v267 Theorem 299

- **Lean:** `MockTheta.N76.n76_h_thm299` (second form, given Lemma P362); `lean/MockTheta/N76HThm.lean`; status partial.
- **Statement:** uniformly for 0.30 ≤ a ≤ 0.95, 0 ≤ arg x ≤ 60°, I((a − 1)/b) = M(a, W₀, x)(1 + O(|x|)).
- **Scope:** given Lemma P362 (the contour-certificate lemmas, not yet formalised); "second form": I((a − 1)/b) = M(a, W₀, x)(1 + O(|x|)) without the text's expanded form of the leading term.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`42b6e64`) `MockTheta.N77.n77_c_thm299`: uniformly for 0.30 ≤ a ≤ 0.95, 0 ≤ arg x ≤ 60° and every δ ∈ (0, π/3), with no hypothesis (Lemma P362 is proved). Matches; the second form, as before.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`05b5dec`) `MockTheta.N77.n77_kk_thm299`: whole, the first form |G/T_grow − 1| ≤ C|x|, equivalently the closed form for I((a − 1)/b). Matches; whole.

## v268 Corollary 135

- **Lean:** `MockTheta.N76.n76_h_cor135` (T_g and K unexpanded, given Lemmas P362, P363); `lean/MockTheta/N76HCorMain.lean`; status partial.
- **Statement:** the same for 0.05 ≤ a ≤ 0.95, ε₀ ≤ arg x ≤ ε₁(a).
- **Scope:** given Lemmas P362, P363; T_g and K unexpanded.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`128e7ec`, `05b5dec`, `f43b470`) `n77_c_cor135`, `n77_kk_cor135` and `MockTheta.N77.n77_mm_cor135`: whole, without hypotheses (P363 proved) and with T_ker. Matches; whole.

## v268 Theorem 300

- **Lean:** `MockTheta.N76.n76_h_thm300` (second form, given Lemma P363); `lean/MockTheta/N76HThm.lean`; status partial.
- **Statement:** the same for 0.05 ≤ a ≤ 0.30, 0 ≤ arg x ≤ ε₁(a) (the staircase 15°, …, 50°).
- **Scope:** given Lemma P363 (the contour-certificate lemmas, not yet formalised); "second form": I((a − 1)/b) = M(a, W₀, x)(1 + O(|x|)) without the text's expanded form of the leading term.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`128e7ec`, `05b5dec`) `n77_c_thm300` and `MockTheta.N77.n77_kk_thm300`: both forms, without hypotheses. Matches; whole.

## v269 Corollary 136

- **Lean:** `MockTheta.N76.n76_h_cor136` (T_g and K unexpanded, given Lemmas P362, P363, P364); `lean/MockTheta/N76HCor136.lean`; status partial.
- **Statement:** for 0.05 ≤ a ≤ 0.99, ε₀ ≤ arg x ≤ 60°: F = T_g(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|), S switching at arg x = arctan(a/γ) − 40°.
- **Scope:** given Lemmas P362–P364; T_g and K unexpanded.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`128e7ec`, `05b5dec`, `f43b470`) `n77_c_cor136`, `n77_kk_cor136` and `MockTheta.N77.n77_mm_cor136`: whole, with T_ker. Matches; whole.

## v269 Theorem 301

- **Lean:** `MockTheta.N76.n76_h_thm301a` (a in the second form, given Lemma P364); `MockTheta.N76.n76_h_thm301b` (b in the second form, given Lemma P364); `MockTheta.N76.n76_h_thm301` (second form, given Lemmas P362, P363, P364); `lean/MockTheta/N76HThm.lean`; status partial.
- **Statement:** (a) for 0.05 ≤ a ≤ 0.30, 15° ≤ arg x ≤ 60°; (b) for 0.95 ≤ a ≤ 0.99; together with Theorems 299, 300 uniformly for 0.05 ≤ a ≤ 0.99, 0 ≤ arg x ≤ 60°.
- **Scope:** given Lemmas P362, P363, P364 (b), (c) (the contour-certificate lemmas, not yet formalised); "second form": I((a − 1)/b) = M(a, W₀, x)(1 + O(|x|)) without the text's expanded form of the leading term.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`6a0fa31`) `MockTheta.N77.n77_c_thm301b`: (b) for 0.95 ≤ a ≤ 0.99, now without hypotheses (P364 (c) proved). (a) in the second form still assumes Lemma P364 (b) and P363. Matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`128e7ec`, `05b5dec`) `n77_c_thm301a`, `n77_c_thm301`, `n77_kk_thm301a`, `n77_kk_thm301b`, `MockTheta.N77.n77_kk_thm301`: both forms of (a) and (b), without hypotheses. Matches; whole.

## v270 Corollary 137

- **Lean:** `MockTheta.N76.n76_h_cor137_ii` (ii with T_g and K unexpanded, given Lemmas P362–P365); `lean/MockTheta/N76HCor136.lean`; status partial.
- **Statement:** (ii): the statement of Corollary 136 on 0.05 ≤ a ≤ a₂ for every a₂ < 1.
- **Scope:** (ii) only, given Lemmas P362, P363, P364 (b), P365; T_g and K unexpanded.
- **Verdict:** matches the stated part.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`055e3b7`, `128e7ec`, `05b5dec`, `f43b470`) `n77_jj_cor137`, `n77_kk_cor137`, `MockTheta.N77.n77_mm_cor137`: (i) for 0.95 ≤ a ≤ 1 and 40° ≤ arg x ≤ 60° (K = O(|x|)) and (ii) on 0.05 ≤ a ≤ a₂ for every a₂ < 1, with T_ker. Matches; whole.

## v270 Theorem 302

- **Lean:** `MockTheta.N76.n76_h_thm302` (second form for 0 < arg x, given Lemma P365); `lean/MockTheta/N76HZ1.lean`; status partial.
- **Statement:** uniformly for 0.95 ≤ a ≤ 1, 0 < arg x ≤ 60°, with the analytic branch W₀.
- **Scope:** given Lemma P365 (the contour-certificate lemmas, not yet formalised); "second form": I((a − 1)/b) = M(a, W₀, x)(1 + O(|x|)) without the text's expanded form of the leading term; for 0 < arg x.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** the second form for 0 < arg x without hypotheses (Lemma P365 for an own contour). Still partial (the expanded leading term not stated); matches.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`055e3b7`, `05b5dec`) `n77_jj_thm302` and `MockTheta.N77.n77_kk_thm302`: both forms, including real x (arg x = 0), with the analytic branch W₀ (W₀(1) = 1/φ). Matches; whole.

## v175 Corollary 40

- **Lean:** `MockTheta.N75.n75_o_corollary40` (ii and iii); `lean/MockTheta/N75OT174.lean`; status partial.
- **Statement:** (ii) the zeros of M50 (a) are zeros of Ξ (and with the sign twist); (iii) for odd k the exponent of 𝔉(−2k, 2k) is at most 1/60, and d1243/(t·d1151) → ¼ at q = −1.
- **Scope:** (ii), (iii); (i) (the closing statement for 24 functions) is not stated.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`49063d0`) `MockTheta.N77.n77_qq_corollary40`: whole, now with part (i), the census exponents with leading terms for the 24 functions at q = −1 or q = 1. Matches; whole.

## v175 Theorem 173

- **Lean:** `MockTheta.N75.n75_o_theorem173`; `lean/MockTheta/N75OT173b.lean`; status proved.
- **Statement:** at even order N: (i) Ξ_{0,0}(ζ) ≠ 0 and t·log|d1151| → π²/(6N²); (ii) Ξ_{2i,2j} = (−x)^sT_s(−i; ζ̄)Ξ_{0,0}; (iii) the closed form of Ξ_{0,0}, Ξ_{2i,2j} ∈ ℚ(ζ, 2^{1/N}), Ξ_{0,0}(−1) = 4/(1 − √2); (iv) the zeros; (v) the sign twist.
- **Scope:** as in the text.
- **Verdict:** matches.

## v175 Theorem 174

- **Lean:** `MockTheta.N75.n75_o_theorem174`; `lean/MockTheta/N75OT174.lean`; status proved.
- **Statement:** at q = −e^{−t}: d1243/(tE₂) → −(1 + √2), d1243/(t·d1151) → ¼, t·log|d1243| → π²/24; 𝔉(4, 6)/E₂ → r/2, 𝔉(2, 4)/E₂ → r.
- **Scope:** as in the text.
- **Verdict:** matches.

## v178 Theorem 181

- **Lean:** `MockTheta.N75.n75_m_thm181`; `lean/MockTheta/N75MT181k.lean`; status proved.
- **Statement:** I_g + Σ_{j≤NJ}c_j(g) = R_g with the stated bound on |R_g|.
- **Scope:** as in the text.
- **Verdict:** matches.

## v178 Theorem 182

- **Lean:** `MockTheta.N75.n75_m_thm182` (the limit and the exponent); `lean/MockTheta/N75MT182f.lean`; status partial.
- **Statement:** for two factors 1/(−q) with one odd quadratic coefficient and S < π²/15: f/E → C_f(ζ) as printed, the exponent π²/(15N²) where C_f ≠ 0, and the value at ζ = −1.
- **Scope:** the limit and the exponent; the rest of the statement is not formalised.
- **Verdict:** matches the stated part.
- **Re-review (24 Dec 2026, `6e84d91`–`8a711d8`):** whole. Status proved; matches.

## v178 Corollary 43

- **Lean:** `MockTheta.N75.n75_p_cor43` (the analytic part of i and ii); `lean/MockTheta/N75PK.lean`; status partial.
- **Statement:** (i) for α = 1 (and |b| ≤ 1) Theorem 182 applies without further hypotheses: f/E → C_f(ζ), t·log|f| → π²/(15N²) where C_f(ζ) ≠ 0, and at ζ = −1 C_f(−1) ≠ 0, so the exponent is 1/60 there; (ii) for α = 3, given the inequality S < π²/15 of Lemma P173 (b) of v179, the same holds.
- **Scope:** the analytic part of (i) and (ii); the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`98f303a`) `n77_hh_cor43`: the analytic part of (i), (ii) and (iii), without Lemma P173; the case α = 3 of (i) still assumes S < π²/15. Matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor43`: given the census table, with Lemma P173 and the counts (15 classes, 144 functions, 186 cells, all 1/60). Matches the stated parts.

## v179 Corollary 44

- **Lean:** `MockTheta.N75.n75_p_cor44` (the analytic part, given Lemma P173 a); `MockTheta.N75.n75_s_cor44` (the analytic part); `lean/MockTheta/N75PM.lean`, `lean/MockTheta/N75SCor.lean`; status partial.
- **Statement:** for the functions with two factors 1/(−q), no coupling factor, both quadratic coefficients odd and the seven forms (α, b, γ) of Lemma P173 (a): at every primitive root ζ of even order N = 2M, f is bounded on the radius, f(ζe^{−t}) → f^♭(ζ), with an asymptotic expansion to all orders (Theorem 184); at every primitive root of odd order the terms are bounded uniformly on the radius and f(ρζ) → f°(ζ) (Theorem 156 of v165).
- **Scope:** the analytic part, now without hypotheses (Lemma P173 (a) proved); the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor44`: given the census table, the analytic part and the counts (12 classes, 126 functions, 2,436 cells). Matches the stated parts.

## v179 Corollary 45

- **Lean:** `MockTheta.N75.n75_p_cor45` (the analytic part, given Lemma P173 b); `MockTheta.N75.n75_s_cor45` (the analytic part); `lean/MockTheta/N75PM.lean`, `lean/MockTheta/N75SCor.lean`; status partial.
- **Statement:** Theorem 182 of v178 applies to the forms α = 3, b = −1, 1, 2: f/E → C_f(ζ), t·log|f| → π²/(15N²) where C_f(ζ) ≠ 0, and C_f(−1) ≠ 0.
- **Scope:** the analytic part, without hypotheses; the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor45`: given the census table, with α = 3 and b ∈ {−1, 1, 2} without hypotheses. Matches the stated parts.

## v180 Corollary 46

- **Lean:** `MockTheta.N75.n75_p_cor46` (the analytic part, given Lemma P175); `MockTheta.N75.n75_s_cor46` (the analytic part); `lean/MockTheta/N75PM.lean`, `lean/MockTheta/N75SCor.lean`; status partial.
- **Statement:** at every primitive root ζ of even order N = 2M: case A with the twelve forms (a_g, b, α) of the census: f(ζe^{−t}) → f^♮(ζ); case B: f(ζe^{−t}) → f(ζ); case C: f/E converges (Theorems 171, 187) and t·log|f| → π²/(15N²) where the limit is not 0.
- **Scope:** the analytic part, without hypotheses (Lemma P175 proved for the twelve census forms); the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor46`: given the census table, cases A, B, C and the counts. Matches the stated parts.

## v182 Corollary 48

- **Lean:** `MockTheta.N75.n75_p_cor48` (the analytic part, given Lemmas P173 and P175); `MockTheta.N75.n75_s_cor48` (the analytic part); `lean/MockTheta/N75PM.lean`, `lean/MockTheta/N75SCor.lean`; status partial.
- **Statement:** at every primitive root ζ of even order N = 2M, the pairs (f, 𝔪_h f) of the census are related to all orders: with the other factor (−q) (Theorem 190 (a), the forms of case A), with 1/(−q) and an odd coefficient (Theorem 190 (b), the forms of Lemma P173 (a) with α > 1), with 1/(−q) and the coefficient 2 (Theorem 191, α = 3, b = ±1); the double mirrors of the class (3, −1, 3; +, +): f − 4q^{2−(δ+ε)/2}𝔪_g𝔪_h f = O(t^J).
- **Scope:** the analytic part, without hypotheses; the numerical statements are not formalised.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`2baecf5`) `n77_tt_cor48`: given the census table, the analytic part and the mirror counts; d3926, d3844, d3757, d3821, d3734 and d3711 are the double mirrors of d1152, d1177, d1202, d1244, d1269 and d1329. Matches the stated parts.

## v182 Theorem 191

- **Lean:** `MockTheta.N75.n75_p_thm191`; `lean/MockTheta/N75PL.lean`; status proved.
- **Statement:** (the mirror, growing functions): for f = Σ_{g,h≥0} σ′^g σ^h q^{g²+εg/2+bgh+(αh²+δh)/2}/((−q)_g(−q)_h) with b = ±1 and S < π²/15, and its mirror 𝔪_h f, at every primitive root of unity ζ of even order N = 2M, q = ζe^{−t}: (f + 2σq^{(α−δ)/2}·𝔪_h f)/E = O(t^J) for every J.
- **Scope:** as in the text.
- **Verdict:** matches.

## v209 Observation M84

- **Lean:** `MockTheta.N75.n75_q_obsM84_a` (a); `MockTheta.N75.n75_q_obsM84`; `MockTheta.N75.n75_q_obsM84_b` (b); `lean/MockTheta/N75QM84aD.lean`, `lean/MockTheta/N75QM84b.lean`; status proved.
- **Statement:** both parts: (a) for 1 ≤ k ≤ 4 the 6k(k + 1) functions u, 𝔳, 𝔴 are linearly independent; (b) for k = 1 and |n| ≤ 960, u_{(2,1)} has the coefficient T(n) at n/6, and u_{(1,1)}, u_{(3,1)} have ½χ(n)T(n) at −n/48 (n ≡ 1, 25 mod 48).
- **Scope:** as in the text.
- **Verdict:** matches.

## v209 Theorem 220

- **Lean:** `MockTheta.N75.n75_q_theorem220`; `lean/MockTheta/N75QT220.lean`; status proved.
- **Statement:** For every k and each of the 6k(k + 1) functions g = G_p of the vector G = (u_{α,β}, 𝔳_{j,l} + 𝔴_{j,l}, 𝔳_{j,l} − 𝔴_{j,l}) (n75_q_G): g has the expansion g(x + iy) = √y·Σ_m A_m K₀(2π|m + κ|y)e((m + κ)x) of the setting of Lemma P71 (first conjunct), and F_g = n65fF (the series of the coefficients of positive frequency above the axis, minus that of the negative frequencies below) has at every rational x₀ one complete asymptotic expansion in powers of z − x₀ inside every double cone |Re z − x₀| ≤ K|Im z|, Im z ≠ 0, i.e. from above and from below, and they coincide (second conjunct); in particular the limits from above and below exist and are equal (third conjunct).
- **Scope:** as in the text.
- **Verdict:** matches.

## v225 Lemma P285

- **Lean:** `MockTheta.N76.n76_lemP285_a` (a, with the winding number replaced by the zero count); `MockTheta.N76.n76_lemP285_b` (b); `lean/MockTheta/N76KP285.lean`, `lean/MockTheta/N76KP285b.lean`; status partial.
- **Statement:** of v225: x_♭ = −1.47 (x̂_♭ = x_♭ + π/2 ≈ 0.1008) has Re f(x_♭) > 0, Im f(x_♭) > 0, |f(x_♭)| ≤ 0.4790; p = 0.475371213849 + 0.347123554234·i lies in G″, Ξ* = f(p) = ρ*e^{iθ*} with |ρ* − 0.47| < 10⁻⁹, |θ* − π/3| < 10⁻⁹, Im p > 0.3 and Re p̂ > π/3.
- **Scope:** (a) with the winding number replaced by the zero count (equivalent by the argument principle, not proved as such), (b); hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `882422e` … `42b6e64`):** (`882422e`, `37e2819`) `n76_lemP285_c`, `n76_lemP285_d`, `n77_lemP285_e` and `n76_lemP285_f`, combined in `MockTheta.N77.n77_lemP285`, now cover parts (a) to (f). Two deviations remain, both stated in the scope. (a) has the zero count (f has exactly one zero in the closed G″, at x₀, with the lifts) in place of the winding number. (f) has ℓ_φ ≥ 0.0101 in place of the text's 0.0102. **The text was wrong there:** its own bound 0.0307·sin(arctan 0.35) = 0.010142 rounds to 0.0101. v225 (f) and its proof, the citation in v229, and the label in my check script `psi_star/v225/check_v225.py` (which tested ≥ 0.0101) are corrected to 0.0101. Only ℓ_φ > ℓ₀ = 0.004 is used. (c) has the angles 59.7°, 66.0° as 199π/600 and 11π/30, which are exactly those angles. Matches; partial only through the zero count.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`8353a7a`) `n77_jj_P285a`, `MockTheta.N77.n77_jj_P285`: (a) with the winding number 2 along ∂G″, so (a)–(f) are all covered. The scope still names '0.0101 for 0.0102' as a deviation, but the text was corrected to 0.0101 on 25 Dec (see the re-review above). **So the lemma is proved whole as the text now stands; filed as an open request to update its status.** Matches.
- **Re-review (25 Dec 2026, `0ba8c0a` … `c296417`):** (`f22b9bf`) `n76_lemP285_f` and `MockTheta.N77.n77_jj_P285`: whole, with (f) at 0.0101 as the corrected text now reads. This answers the open request, which is removed. Matches; whole.

## v228 Corollary 93

- **Lean:** `MockTheta.N76.n76_C93a` (a); `MockTheta.N76.n76_C93b` (b); `MockTheta.N76.n76_C93c` (c); `MockTheta.N76.n76_C93d` (d, the bound for G(−i; q)); `MockTheta.N76.n76_C93d_full` (d); `MockTheta.N76.n76_C93`; `lean/MockTheta/N76LC93.lean`; status proved.
- **Statement:** of v228 (all parts): (a) the dual factor law on 𝒰, (b) on horocycles, (c) the lower directions, (d) the size of the small half.
- **Scope:** as in the text.
- **Verdict:** matches.

## v228 Lemma P294

- **Lean:** `MockTheta.N76.n76_P294`; `lean/MockTheta/N76LP294.lean`; status proved.
- **Statement:** of v228 (from H to 𝔏): for τ = ρe^{iφ}, 0 < ρ ≤ 1/2, π/12 ≤ φ < π/2, 𝔐 is integrable on 𝔏 and ∫_H 𝔐 du = ∫_𝔏 𝔐 du.
- **Scope:** as in the text.
- **Verdict:** matches.

## v228 Theorem 238

- **Lean:** `MockTheta.N76.n76_T238a` (a); `MockTheta.N76.n76_T238b` (b); `MockTheta.N76.n76_T238c` (c); `MockTheta.N76.n76_T238d` (d); `MockTheta.N76.n76_T238`; `lean/MockTheta/N76LT238a.lean`, `lean/MockTheta/N76LT238c.lean`; status proved.
- **Statement:** of v228 (all parts), for τ ∈ 𝒰: (a) the integral over 𝔏 with the bounds for 𝔞 and 𝔅_θ; (b) the expansion of K₊ + i·K₋; (c) that of K₊; (d) the lower directions.
- **Scope:** as in the text.
- **Verdict:** matches.

## v229 Corollary 94

- **Lean:** `MockTheta.N76.n76_C94a` (a, given Lemma P297); `MockTheta.N76.n76_C94b` (b, given Lemma P297); `MockTheta.N76.n76_C94c` (c, given Lemma P297); `MockTheta.N76.n76_C94` (given Lemma P297); `MockTheta.N76.n76_o_C94` (given Lemma P296); `MockTheta.N76.n76_q_C94`; `lean/MockTheta/N76NC94.lean`, `lean/MockTheta/N76OP297.lean`, `lean/MockTheta/N76QP296.lean`; status proved.
- **Statement:** of v229: (a), (b) and (c).
- **Scope:** as in the text.
- **Verdict:** matches.

## v229 Lemma P296

- **Lean:** `MockTheta.N76.n76_q_P296` (with P̂± to 3·10⁻¹⁰ instead of 12 digits); `lean/MockTheta/N76QP296.lean`; status partial.
- **Statement:** of v229: (a) the lifts u(yε), |y| ≤ r₀, lie in G′ at the distance ≥ 0.004 from e^{iψ₀}ℝ and ≥ 0.17 from 2π + e^{iψ₀}ℝ, with Im u of the sign of y; (b) P̂_± and the distances of Γ_±; (c) the ray inequality for ψ₀ ≤ φ ≤ π/2.
- **Scope:** (a)–(c), with P̂_± enclosed to 3·10⁻¹⁰ instead of the text's 12 digits; hence partial (Lemma P297 and what follows use only the enclosure).
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`c6324dc`) `MockTheta.N77.n77_qq_P296`: whole, with P̂_± to 12 digits (Cl₂(π/3) to 3·10⁻¹⁹). Matches; whole.

## v229 Lemma P297

- **Lean:** `MockTheta.N76.n76_o_P297` (given Lemma P296); `MockTheta.N76.n76_q_P297`; `lean/MockTheta/N76OP297.lean`, `lean/MockTheta/N76QP296.lean`; status proved.
- **Statement:** of v229: for τ ∈ 𝒰₀, K₊ + i·K₋ = c₀e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε], |ε| ≤ C|τ|e^{−γ₀𝗄}.
- **Scope:** as in the text.
- **Verdict:** matches.

## v229 Theorem 239

- **Lean:** `MockTheta.N76.n76_T239a` (a, given Lemma P297); `MockTheta.N76.n76_T239b` (b, given Lemma P297); `MockTheta.N76.n76_T239c` (c, given Lemma P297); `MockTheta.N76.n76_T239` (given Lemma P297); `MockTheta.N76.n76_o_T239` (given Lemma P296); `MockTheta.N76.n76_q_T239`; `lean/MockTheta/N76NT239b.lean`, `lean/MockTheta/N76NT239c.lean`, `lean/MockTheta/N76OP297.lean`, `lean/MockTheta/N76QP296.lean`; status proved.
- **Statement:** of v229: (a), (b) and (c).
- **Scope:** as in the text.
- **Verdict:** matches.

## v232 Lemma P304

- **Lean:** `MockTheta.N76.n76_lemP304_b` (b); `MockTheta.N76.n76_lemP304_a` (a); `MockTheta.N76.n76_lemP304`; `lean/MockTheta/N76PP304.lean`; status proved.
- **Statement:** (v232): parts (a) (n76_lemP304_a) and (b) (n76_lemP304_b, every Λ); see those for the scope.
- **Scope:** as in the text.
- **Verdict:** matches.

## v270 Lemma P365

- **Lean:** `MockTheta.N76.n76_r_P365` (for a contour of our own, with |s| ≥ 1.98); `lean/MockTheta/N76RP365.lean`; status partial.
- **Statement:** of v270: for every a ∈ [0.95, 1] a contour through w₀ = log W₀(a) (analytic branch W₀) with Im D ≥ 0.05·min(|w − w₀|², |w − w₀|) and Re D ≤ 0 on it.
- **Scope:** for a contour of Lean's own (with |s| ≥ 1.98), not the contour of the text's certificate; hence partial. Round 27 rebuilt the text's certificate independently (0 failing boxes, margin 0.451), so the text's contour is also confirmed, outside Lean.
- **Verdict:** matches the stated parts.
- **Re-review (25 Dec 2026, `c2a1f7f` … `1a9aada`):** (`055e3b7`) `n77_jj_P365`: for a contour of Lean's own, now with all three properties (i)–(iii) (before: |s| ≥ 1.98). Still partial because the contour is Lean's own, as for P362–P364. Matches the stated part.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_ss_lemP365` (whole): (i)–(iii) for a ∈ [0.95, 1] on the text's contour with the analytic branch W₀, −1 ≤ Im w ≤ η_L < π − 1.8 and s_R ≤ −2.2, s_T ≥ 2.2. Matches; whole.

## v59 Lemma P13

- **Lean:** `MockTheta.N73.n73b_lemmaP13`; `lean/MockTheta/N73BP13.lean`; status proved.
- **Statement:** for Im τ < 0, μ(½; τ) = H₀(τ) − i·c(τ)·H₀(−1/τ), with H₀(τ) = ⅛·R^{−1/4}·[μ(R²) − 4A(−R²) − 4R·B_o(R)], R = e^{−πiτ}, c = e^{πi/4}τ^{−1/2}.
- **Scope:** whole, with no hypothesis: the text's inputs (L1) and (L3) (Mordell-integral formulas from the literature) are not assumed. One convention to note: Lean's `n26_t48_Bo r` is (B(r) − B(−r))/(2r), that is B_o(r²), so the term `4R·n26_t48_Bo(e^{−πiτ/2})` is the text's 4R·B_o(R). The factor `cexp(πiτ/4)` is R^{−1/4}.
- **Verdict:** matches; whole.

## v267 Lemma P362

- **Lean:** `MockTheta.N77.n77_c_lemP362` (for a contour of our own); `lean/MockTheta/N77CP362.lean`; status partial.
- **Statement:** for every a ∈ [0.30, 0.95] there is a contour through w₀ = log W(a) on which Im D ≥ 0.05·min(d², d) and Re D ≤ 0 (d = |w − w₀|), outside the wedge of 60° (the text: of at most four straight pieces).
- **Scope:** Lean proves `n76_h_P362`, which is the certificate predicate `n76_h_cert a (1/20) (π/3) (W a)` for every a ∈ [0.30, 0.95]. That predicate is the content the text uses: the constant 0.05, the angle 60° and the critical point. Lean builds the contour itself, and the text's specific four-piece contour (the one certified by `certify_contour.py`) is not formalised; hence partial. Everything that uses Lemma P362 (Theorem 299, Corollary 134) needs only the predicate.
- **Verdict:** matches the stated part; the four-piece shape is not covered.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_ss_lemP362` (whole): (i)–(iii) for every a ∈ [0.30, 0.95] on the text's contour, with the direction, η_L and case of `contours.json` for each of the 65 boxes (472 sub-boxes of ball arithmetic). I compared the table `n77_ss_tab362` with `psi_star/v267/contours.json`: j, case, η_L and the angle of d agree for all 65 boxes, d a unit vector. Matches; whole.

## v225 Lemma P286

- **Lean:** `MockTheta.N77.n77_lemP286`; `lean/MockTheta/N77EHMain.lean`; status proved.
- **Statement:** the Laplace integral along the ray up to γ(σ) represents g_i: for 0.35 ≤ σ ≤ 20, τ = t(1 + iσ), g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε] with |ε| ≤ C·t^{−k}e^{−γ/|τ|}.
- **Scope:** whole. The predicate `n77_e_P286` has 𝔟_i = `n75_c2_b`, built from the Morse coordinate of Lemma P281 (b) of v222 on |𝗌|²/2 < 0.482, with values in G″ by Lemma P285 (a), and γ = γ(σ) of v225. The proof is that of Lemma P270 of v218 with the constants of v225, (K) of P285 (d) and (e1)–(e7) of P285 (e). The text's 'Borel sum from 61 coefficients' is the numerical check, not part of the statement.
- **Verdict:** matches; whole.

## v225 Lemma P287

- **Lean:** `MockTheta.N77.n77_lemP287_a` (a), `n77_lemP287_c` (c), `n77_lemP287_b` and `n77_lemP287` (given Lemma P286), `n77_lemP287_b_uncond` and `n77_lemP287_uncond` (whole); `lean/MockTheta/N77EP287T.lean`, `lean/MockTheta/N77EP287Full.lean`; status proved.
- **Statement:** (a) |β_j| ≤ K·j!·R^{−j}, R = 0.48; (b) for 0 < t ≤ t₀, 0.35 ≤ σ ≤ 20, J ≥ 1: |g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J}β_jτ^j| ≤ C·t^{−k}|e^{A₁/τ}|(e^{−γ/|τ|} + J·𝔐_J), with 𝔐_J the maximum of Γ(x + ½)(|τ|/R)^x over min(J, 0.9γ/|τ|) ≤ x ≤ J; (c) |β_j𝔅_j(A₁, n)| ≤ K·j!·R^{−j}[r^{j+1/2}exp(((V/(2r))² + (nr)²)^{1/2}) + Γ(j + ½)n^{−j−1/2}] for all j ≥ 0, n > 0, r > 0.
- **Scope:** whole: the unconditional forms instantiate the conditional ones with `n77_lemP286`. R = 0.48 and the definition of 𝔐_J (`n77_e_MJ`) are the text's.
- **Verdict:** matches; whole.

## v268 Lemma P363

- **Lean:** `MockTheta.N77.n77_c_lemP363`; `lean/MockTheta/N77CP363.lean`; status partial.
- **Statement:** for every a ∈ [0.05, 0.30] there is a contour through w₀ = log W(a) with Im D ≥ 0.02·min(d², d) and Re D ≤ 0 on it, outside the wedge of ε₁(a) (the staircase 15°, 20°, 30°, 40°, 50°); the text: the certified contour of `certify_contour.py`.
- **Scope:** for a contour of Lean's own, 331 kernel-checked boxes (commit `128e7ec`); the text's specific contour is not formalised, hence partial, as for P362. Round 27 rebuilt the text's certificate independently. Theorem 300 and Corollary 135 need only the predicate.
- **Verdict:** matches the stated part.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_ss_lemP363` (whole): (i)–(iii) for every a ∈ [0.05, 0.30] on the text's contour with the wedge angle ε_m of its step. Matches; whole.

## v272 Theorem 303

- **Lean:** `MockTheta.N77.n77_pp_theorem303`; `lean/MockTheta/N77PT303.lean`; status proved.
- **Statement:** for odd h ≥ 3, ℓ prime, h = ℓ^a r with a ≥ 1, ℓ ∤ r, ρ a primitive r-th root of unity: if ℓ ∤ R_r in ℤ[ρ], then for every primitive h-th root p there is no pair T, T′ with 𝒲_{[h]}(T; p) = 0, 𝒲_{[h]}(T′; p⁻¹) = 0, TT′ = 1 and 𝒲_{[h]}(T; p) ≠ 0 on |T| = 1; the condition does not depend on ρ and is equivalent to (b) and (c); if ℓ ∣ R_r then ℓ^{φ(r)} ∣ N_r.
- **Scope:** whole, with a Kronecker-list certificate checker for the finite verifications (`f924006`).
- **Verdict:** matches; whole.

## v275 Lemma P372

- **Lean:** `MockTheta.N77.n77_oo_P372_i`, `n77_oo_P372_ii`, `n77_oo_P372`; `lean/MockTheta/N77OP372.lean`; status proved.
- **Statement:** for |q| > 1 and y ∉ {0} ∪ {1, q⁻¹, q⁻², …}: (i) a Laurent series f converging on an annulus with f(z) − zq·f(zq) + zqy·f(zq²) = c has c = 0 and f = 0; (ii) 𝐕 = [1, v; 0, V] with entries holomorphic on ℂ \ {0} and 𝐀_y(z)𝐕(zq) = 𝐕(z)𝐀_y(z) is the identity.
- **Scope:** whole, both parts, with the text's exclusion of y. Part II, Lemmas 6.2 and 6.3 are the case y = −q of these (there written with zq² f(zq²)).
- **Verdict:** matches; whole.

## v275 Lemma P373

- **Lean:** `MockTheta.N77.n77_oo_P373_i`, `n77_oo_P373_ii`, `n77_oo_P373_iii`, `n77_oo_P373`; `lean/MockTheta/N77OP373M.lean`, `N77OP373L.lean`, `N77OP373C.lean`; status proved.
- **Statement:** (i) the frame shifts 𝐉(σ₁P) = Π𝐉(P), 𝐉(τ₁P) = Π𝐉(P), 𝐉(σ_xP) = Λ_σ𝐉(P)𝐀_y(P), 𝐉(τ_xP) = Λ_τ𝐉(P)𝐁_y(P) for Im x > 0, the commutation 𝐀_y(P)𝐁_y(σ_xP) = 𝐁_y(P)𝐀_y(τ_xP), and the unique rational ℤ²-cocycle 𝐌_{n,s}; (ii) the four shift laws of W(P) on ℂ × ℂ × (ℂ \ (−∞, 0]) and the covariance of W⁻¹ and of Ω_{S⁻¹}; (iii) covariance of every word cocycle Ω_ĝ under λ_{m,n;r,s}.
- **Scope:** whole. (i) is stated meromorphically in κ for τ_x as 'where y ≠ 1', and the uniqueness of 𝐌 at good points; 𝐌 has real coefficients and first column (1, 0, 0)ᵀ, as in the text. (iii) for words in S, S⁻¹, T, T⁻¹ with the text's Ω_{S^{±1}}, Ω_{T^{±1}} = I₃.
- **Verdict:** matches; whole.

## v275 Lemma P374

- **Lean:** `MockTheta.N77.n77_oo_P374_i` … `n77_oo_P374_iv`, `n77_oo_P374`; `lean/MockTheta/N77OP374I.lean`, `N77OP374R.lean`, `N77OP374S.lean`, `N77OP374B.lean`; status proved.
- **Statement:** (i) reflection for C < 0: with g* = (A −B; −C D), Ω_ĝ(P) = conj Ω_{ĝ*}(ρ₀P) and Λ_ĝ = Π·conj Λ_{ĝ*}(ρ₀P)·Π give 𝐉(ĝ·P) = Λ_ĝ𝐉(P)Ω_ĝ on ℍ⁺, meromorphic on D_g; (ii) S⁴ = I for the Λ_S and Ω_S; (iii) S·S⁻¹ = I: Ω_S(P)Ω_{S⁻¹}(S·P) = I₃, i.e. W(P)⁻¹ = conj W(ρ₀S·P); (iv) the braid relation (TST)(ST) = τ₁τ_x⁻¹S.
- **Scope:** whole. Lean's D_g = {Cx + D ∉ (−∞, 0]} is the text's ℂ \ [−D/C, ∞) for C < 0. (iii) is proved on the cut plane by continuation from the lower half-plane (a new QSeries lemma), i.e. by the second half of the text's proof, the one the author's check also relied on.
- **Verdict:** matches; whole.

## v272 Corollary 139

- **Lean:** `MockTheta.N77.n77_pp_corollary139a`, `n77_pp_corollary139b`, `n77_pp_corollary139b_whole`, `n77_pp_corollary139`; `lean/MockTheta/N77PT304D.lean`, `N77PT304Z.lean`, `N77PC139.lean`; status proved.
- **Statement:** (a) for h = rℓ^a with odd r ≤ 15, ℓ an odd prime not dividing r, a ≥ 1, and every primitive h-th root p: 𝒲_{[h]}(T; p) has no zero on |T| = 1, and φ₀(−p), φ₁(−p) ≠ 0; (b) condition (c) of Theorem 303 holds at each of the 14 pairs (r, ℓ) of v261 §3 with ℓ ∣ N_r, so every odd h ≤ 9999 is certified through its first prime.
- **Scope:** whole. (b) is proved with 96 new certificates, one for each odd h ≤ 9999 through its first prime in the order of v261 (the prime with the smallest cofactor).
- **Verdict:** matches; whole.

## v273 Lemma P369

- **Lean:** `MockTheta.N77.n77_pp_lemmaP369`; `lean/MockTheta/N77PP369.lean`; status proved.
- **Statement:** for a prime ℓ ∤ r and x ∈ ℤ[ρ]: ℓ ∣ x in ℤ[ρ] iff ℓ ∣ Tr(xρ^{−i}) for all 0 ≤ i < r.
- **Scope:** whole, using Ramanujan sums (QSeries).
- **Verdict:** matches; whole.

## v273 Theorem 304

- **Lean:** `MockTheta.N77.n77_pp_t304_le59`, `n77_pp_theorem304`, `n77_pp_theorem304_table`, `n77_pp_theorem304_whole`; `lean/MockTheta/N77PT304*.lean`; status proved.
- **Statement:** for every odd r with 3 ≤ r ≤ 99, no odd prime ℓ ∤ r divides R_r in ℤ[ρ]; g_r = gcd_i Tr(R_rρ^{−i}) is 2 for r = 3, 7, ∏_{p^v ∥ r} p^{v−1} otherwise (the table).
- **Scope:** whole: Bezout certificates for r ≤ 59, packed Kronecker checks, the table for r ≠ 3, 7, and g₃ = g₇ = 2 by exact R₃, R₇ modulo Φ_r. That every odd r ≠ 3, 7 has g_r = ∏ p^{v−1} is the text's table.
- **Verdict:** matches; whole.

## v273 Corollary 140

- **Lean:** `MockTheta.N77.n77_pp_corollary140`; `lean/MockTheta/N77PT304Z.lean`; status proved.
- **Statement:** for odd h ≥ 3 with a prime power ℓ^a ∥ h and r = h/ℓ^a ≤ 99, and every primitive h-th root p: no pair T, T′ with 𝒲_{[h]}(T; p) = 0, 𝒲_{[h]}(T′; p⁻¹) = 0, TT′ = 1; in particular no zero on |T| = 1; φ₀(−p), φ₁(−p) ≠ 0.
- **Scope:** whole.
- **Verdict:** matches; whole.

## v274 Lemma P370

- **Lean:** `MockTheta.N77.n77_pp_lemmaP370i`, `n77_pp_lemmaP370ii`, `n77_pp_lemmaP370iii`; `lean/MockTheta/N77PV274A.lean`, `N77PV274B.lean`, `N77PV274H.lean`; status proved.
- **Statement:** (i) the cone bound |g⁰(w(τ, u))| ≤ Cu^{−r₊}e^{−cu} for a component g of a holomorphic modular form, τ = α + X with X ∈ 𝒞_ε and u ≥ Im X; (ii) the kernels are holomorphic on U_t, with the ∂_τ̄ formulas for I_{g⁰,ℓ} and P_ℓ at t = y; (iii) Type (E) kernels satisfy |K| ≤ Ct^{−B}e^{−ct}, and every kernel |K(α + X; y)| ≤ C|X|^{−B} on the cone.
- **Scope:** whole, all three parts, with the text's definitions of the kernels.
- **Verdict:** matches; whole.

## v274 Lemma P371

- **Lean:** `MockTheta.N77.n77_pp_lemmaP371i`, `n77_pp_lemmaP371ii`; `lean/MockTheta/N77PV274J.lean`, `N77PV274K.lean`; status partial.
- **Statement:** (i) every component F of a completed depth-≤ d form decomposes as F = f_can + g_can(τ; y), with f_can holomorphic and g_can = Σh_νK_ν (h_ν canonical holomorphic parts of lower depth), and the lift holomorphic on U_t; (ii) the constant term a(N) of the y → ∞ expansion of the Fourier coefficients is unique and equals the Fourier coefficient of f_can.
- **Scope:** (i) without the periodicity f_can(τ + h) = e^{2πiκ}f_can(τ); (ii) for decompositions of the shape (i) with a period and a character (`n77_pp_PerDec`), including the uniqueness of a(N) (power-log independence modulo O(e^{−δy})). Since the periodicity of (i) is what (ii) needs, the two are not yet joined; hence partial.
- **Verdict:** matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_pp_lemmaP371_whole` with `n77_pp_lemmaP371i_whole`: (i) now with the periodicity of f_can and of the lift on U_t; (ii) uniqueness among all decompositions with these properties, f_can read off from the y → ∞ expansion of the Fourier coefficients, a(N) = 0 for N sufficiently negative. Matches; whole.

## v274 Theorem 305

- **Lean:** `n77_pp_theorem305a_decomp`, `MockTheta.N77.n77_pp_theorem305a`, `n77_pp_theorem305b`; `lean/MockTheta/N77PV274C.lean`, `N77PV274E.lean`, `N77PV274O.lean`; status partial.
- **Statement:** (a) every component of the canonical holomorphic part of a completed mock modular form of any finite depth has modular growth at every rational cusp, and the class generated with weakly holomorphic modular forms and partial and false theta functions under sums and products has modular growth; (b) the same for weakly holomorphic shadow factors holomorphic at ∞, and in depth 1 for arbitrary weakly holomorphic shadows.
- **Scope:** (a) whole. Lean's classes are larger than the text's: depth 0 is any holomorphic function with linear exponential growth at every cusp, and the step requires only ∂_τ̄F = Σy^{−ℓ}conj(g_j)H_j with growth at the cusps, with no transformation law. This is a stronger theorem, and the text's classes are inside. (b), first part (shadow factors holomorphic at ∞), by radial contour rotation, for holomorphic parts of the shape of P371 (i) (`n77_pp_MockDW`). The second part of (b) (depth 1, pole at ∞) is not formalised; my check of v274 notes that 'canonical' must read 'every holomorphic part' there.
- **Verdict:** matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_pp_theorem305_whole`: (a) and (b); (b) for every finite depth with shadow factors holomorphic at ∞, and in depth 1 for arbitrary weakly holomorphic shadows and every holomorphic part (`n77_pp_theorem305b_depth1`), which is the reading of my precision on the v274 check. Matches; whole.

## v274 Corollary 141

- **Lean:** `MockTheta.N77.n77_pp_corollary141`; `lean/MockTheta/N77PV274D.lean`; status partial.
- **Statement:** none of ψ₁*, ψ₀*, f₁*, f₀*, θ₄R₁, θ₄R₀, R₀, R₁ (cusp 0), S₊, S₋, G′(±1) (cusp ½) and ω₀(±p^{n+1}) (cusp ½) is a weakly holomorphic modular form, a mock modular form of any finite depth, a partial or false theta function, or a finite sum of products of these, for any weight and level; in particular none is an indefinite theta series of any signature divided by a modular form, nor a higher-depth form of Males–Mono–Rolen.
- **Scope:** for mock forms of the shape of P371 (i) (`n77_pp_ClassD`, the larger class of Theorem 305 (a)), without the clause 'in particular' (which needs the indefinite theta series and the Males–Mono–Rolen forms to be shown to lie in the class).
- **Verdict:** matches the stated parts.
- **Re-review (26 Dec 2026, `c296417` … `2eeefdf4`):** `n77_a9_corollary141` (whole): (A)–(C) as in `n77_j8_corollary141` (none of (i)–(iii) in the class of Theorem 305 with the holomorphic parts of (b), nor a finite sum Σ Θᵢ/fᵢ of theta series with linear support bound; the class contains the positive-cone ABMP series of every depth and Zwegers' series with negative or null boundary vectors); (D) the depth-d ABMP series with null boundary vectors under `n77_a9_nullCond` when the shifted lattice avoids the null hyperplanes; (E) the condition follows from Q > 0 on the kernel cone and holds in a depth-2 example with four null vectors where that fails. The text's 'in particular' names indefinite theta series of any signature with rational data, which is not a defined class; the scope reads it as the absolutely convergent series, with the convergence condition for null vectors taken as `n77_a9_nullCond` rather than derived from the Gram conditions of the literature, and series that converge only after regularisation left aside (the text says nothing about them). A reasonable reading; whole.

## v275 Theorem 306

- **Lean:** `MockTheta.N77.n77_oo_T306_i` … `n77_oo_T306_iv`, `n77_oo_T306`; `lean/MockTheta/N77OP306*.lean`; status proved.
- **Statement:** (i) word independence Ω_{ŵ₁} = Ω_{ŵ₂}𝐌_{0,s₀}(ŵ₂·P) on preconnected open sets meeting ℍ⁻; (ii) the same and the Λ-relation on ℍ⁺ without domain restriction; (iii) the full cocycle law for g₁, g₂ on the whole domain, including real intervals; (iv) the normalised cocycle Ω̃_g is word independent and strict on Γ_θ.
- **Scope:** whole. (i) holds 'for all P with Im x ≠ 0' and on every open preconnected V meeting ℍ⁻ where the cocycles are given by their formulas. (ii) uses a QSeries formalisation of the presentation of SL₂(ℤ) by S, T (words with equal matrices are connected by elementary moves). (iii) is stated for words with matrices g₁, g₂, g₁g₂; the text's exclusion of −Tⁿ concerns canonical words only.
- **Verdict:** matches; whole.

## v275 Corollary 142

- **Lean:** `MockTheta.N77.n77_oo_C142`; `lean/MockTheta/N77OP142.lean`; status proved.
- **Statement:** for g = (A B; C D) ∈ Γ₀(2) with C > 0: unique r_g, s_g with ĝ·P = σ₁^{(1−A)/2}σ_x^{C/2}τ₁^{r_g}τ_x^{s_g}(P_g), and Ω_ĝ(a, 0, x) = Ω_g^{v33}(a, x)·𝐌_{C/2,s_g}(P_g).
- **Scope:** whole, with Ω_g^{v33} the formalised cocycle of v33 Theorem 24 along its positive word.
- **Verdict:** matches; whole.

## v276 Lemma P375

- **Lean:** `MockTheta.N77.n77_m9_lemP375_one`, `n77_m9_lemmaG`; `lean/MockTheta/N77M9P375.lean`, `N77M9G.lean`; status partial.
- **Statement:** (1) the shift identity e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τ_n + z^{−N}e^{t/8}∫_Γ H_a·D_N, and the same for H̃_a, for every real a and every N with (N − ½)|t|cos γ < π cos α; (2) |g(e^{−ω})| ≤ ½e^{L(d)|ω|} with L(d) = 2 + 1/c₃(d), c₃(d) = 2e^{−d/2}sin(d/2), when [0, ω] keeps distance ≥ d from iπ(2ℤ + 1).
- **Scope:** (2) whole, for d ∈ (0, 1] as in the text. (1) for |x| ≤ ¼ and |α| ≤ 70° (contours written as r·e_γ with γ = arg x/2 + δ, α = arg x/2 − δ); the text has every admissible (α, γ) and every x, and its block contours reach |α| = 84°.
- **Verdict:** matches on the stated range; in part.
- **Re-review (26 Dec 2026, `64ccfcd4` … `a5cc741f`):** `n77_m9_lemP375_oneW`: (1) for |x| ≤ ¼ and every admissible contour (|α| < 90°), without the 70° condition. (2) is unchanged. The text has every x; the restriction |x| ≤ ¼ remains. Matches; still in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_m9_lemP375` (whole): (1) for every x in the cut plane (Φ_b continued through the functional equation for Re x ≥ 1), every real a, every admissible contour and every admissible N; (2) as before. Matches; whole.

## v276 Lemma P376

- **Lean:** `MockTheta.N77.n77_m9_lemP376`; `lean/MockTheta/N77M9P376.lean`; status proved.
- **Statement:** (1) for every k, Σ_n |z^{−n−1}τ_{n,k}| converges for |z| > ½ and c̃_k is holomorphic there; (2) c̃_k = c_k on |z| > ½, with c_k = `n62_t_c k z/(−2πi)^k`, the t-coefficient of the v33 series; |c_k(z)| ≤ 3.221·k!·15.91^k on |z| = 1.
- **Scope:** whole, with A₀ = 3.221 in place of the text's 3.22. e^{0.3}/(2(1 − λ(0.3))) = 3.2207, so 3.22 is rounded down (my own value; the commit message says the same). I corrected the text of v276 (two places) to 3.221; my v276 check had used a tolerance of 0.005 and missed it.
- **Verdict:** matches the corrected text; whole.

## v276 Theorem 307

- **Lean:** `MockTheta.N77.n77_m9_thm307_one`, `n77_m9_thm307_two`, `n77_m9_thm307_three`; `lean/MockTheta/N77M9T307.lean`, `N77M9T307C.lean`; status partial.
- **Statement:** (1) for every a₁ > 0: |iPe^{−πia}J(a/b) − Σ_{k<K}c_k t^k| ≤ A·K!(B|t|)^K for a ∈ [a₁, 1], real X ≥ X₀; (2) the same for iPe^{−πia}(J − I) on a ∈ [0, a₁], a₁ < γ₀; (3) A, B, t₀ depending only on C_U and κ such that for every real a, |x| ≤ ¼, |t| ≤ t₀ and every admissible contour with |α| ≤ 70° on which |H_a| (resp. |H̃_a|) ≤ C_U e^{−κ|r|}, the integral e^{t/8}∫H_a has the Gevrey-1 expansion.
- **Scope:** (1), (2) whole ((2) includes a = 0). (3) with the decay of Lemma P377 (3) as a hypothesis and |α| ≤ 70°; the patches of the text use blocks up to |α| = 84°, and Lemma P377 itself is not formalised.
- **Verdict:** matches; (1), (2) whole, (3) given the decay, on |α| ≤ 70°.
- **Re-review (26 Dec 2026, `64ccfcd4` … `a5cc741f`):** `n77_m9_thm307_threeW`: (3) for every admissible contour with cos α ≥ 1/10 (|α| ≤ 84.26°), which contains all ten blocks of Lemma P377 (3) (|α| ≤ 84°). The decay on the blocks is still a hypothesis (Lemma P377 (3) is not formalised). Matches; still in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_m9_thm307_all` (whole): (1), (2) at real x as before, (3) as the uniform Gevrey-1 bound for F(a; t) on the five patches (`n77_m9_T307F`). Matches; whole.

## v276 Theorem 308

- **Lean:** `MockTheta.N77.n77_m9_thm308`; `lean/MockTheta/N77M9T308.lean`; status partial.
- **Statement:** (1) for any set Θ of directions on which f is analytic in the Borel discs and equals e^{t/8}∫G over contours with the uniform decay: the Borel transform Σc_kξ^k/k! continues analytically to the strips, with the Nevanlinna–Sokal bound, and f is its Borel sum in each direction of Θ; (2) the real point t = −2πix lies in the disc C_R(θ₀) when 2πx < R cos(θ₀ + π/2); (3) the difference of the Borel sums of J − I and J is iPe^{−πia}I(a/b).
- **Scope:** parts (1), (2) and the jump identity of (3), given the decay of Lemma P377 (3) on the patches (a hypothesis). Not formalised: the patches themselves, and the consequence that B has a singularity in the sector. The Stokes picture at a_c, which I marked as numerical in my v276 check, is not claimed.
- **Verdict:** matches; in part, given Lemma P377.
- **Re-review (26 Dec 2026, `79d2a797` … `f98e5597`):** `n77_m9_thm308W`: (1), (2) and the jump of (3) on every contour with cos α ≥ 1/10 (all blocks of the patches), the decay still a hypothesis. Matches; still in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_m9_thm308_whole` (whole): (1) Borel summability on the five patches, in the directions [−36°, −35°], [−112°, −110°], [−112°, −88°], [−72°, −42°] and at a = ½ [−112°, −41°]; (2) the a = ½ Borel transform on the neighbourhood of [−120°, −41°] with the sum equal to PJ(1/(2b)) on [−120°, −80°] (v17 Theorem 5) and to the patch function on [−112°, −41°]; (3) for a ∈ [0.10, 0.11], 𝒮_{−111°} − 𝒮_{−35.5°} = iPe^{−πia}I(a/b), with the singularity of the Borel transform from I ≠ 0 (v19 Theorem 7). The Stokes picture at a_c (marked numerical in my check of v276) is not claimed. Matches; whole.

## v276 Corollary 143

- **Lean:** `MockTheta.N77.n77_m9_cor143` (`n77_m9_cor143_one`, `n77_m9_cor143_two`); `lean/MockTheta/N77M9C143.lean`; status proved.
- **Statement:** (1) for fixed a ∈ (0, 1), the Gevrey-1 expansion of iPe^{−πia}J(a/b) at real X ≥ X₀; (2) for 0 < a ≤ a₁ < γ₀: F − Π(1 + ρ₊) − iPe^{−πia}I(a/b) − T_K = O(K!(B/X)^K) at even X, with F the terminating sum Σ_{n<M} and iPe^{−πia}I as z^{−X}E₀, and S_X − … − (1 − 2z^X)T_K at odd X; for 0.15 ≤ a < 1 the same with Π(1 + ρ₁) + E.
- **Scope:** whole.
- **Verdict:** matches; whole.

## v277 Lemma P378

- **Lean:** `MockTheta.N77.n77_n9_P378`; `lean/MockTheta/N77N9P378.lean`; status proved.
- **Statement:** (a)–(c), (e) at every primitive root ζ of order 2M (σ as Cohen's terminating sum `n6_sigM`, P(k) = (−ζ;ζ)_k ≠ 0 for k < M, a_k = `n55d_am`); (d) (ζ;ζ)_{M−1} = M^{1/2}e((M − 1)/8) at ζ = e(−1/N).
- **Scope:** whole.
- **Verdict:** matches; whole.

## v277 Lemma P379

- **Lean:** `MockTheta.N77.n77_n9_P379`; `lean/MockTheta/N77N9Thm309.lean`; status proved.
- **Statement:** (a) with the lower end Σ_{m<⌊M/2⌋} (M − K = ⌊M/2⌋ for K = ⌈M/2⌉), (b) with Σ_{k<⌈M/2⌉}a_k(ζ), (c) the coefficients of Ψ̂ as e^{τ/24} times the Dawson series (`n77_n9_pc j = Σ_i (1/24)^i/i!·λ_{j−i}`) and |ζ^{−1/24}Λ(N) − Ψ̂_J(τ)| ≤ C_J N^{−J}; plus [τ^j]g_m = 0 for j < m and the summability of ψ_j.
- **Scope:** whole; Theorem 202 and 203 of v193 are formal (QSeries DawsonExpansion added in the same commit).
- **Verdict:** matches; whole.

## v277 Theorem 309

- **Lean:** `MockTheta.N77.n77_n9_thm309`; `lean/MockTheta/N77N9Thm309.lean`; status proved.
- **Statement:** for every J, |σ(e(−1/N)) + √2·N·e(−N/48)e(1/(24N)) − σ̂_J(2πi/N)| ≤ C_J/N^J for N = 2M, and the J = 1 form with 2 − (√2πi/12)e(−N/48).
- **Scope:** whole (my own numerics in `psi_star/v277/check_v277_opus.py` agree to 10⁻⁴ in the ratio for J ≤ 6).
- **Verdict:** matches; whole.

## v277 Corollary 144

- **Lean:** `MockTheta.N77.n77_n9_cor144`; `lean/MockTheta/N77N9Cor144.lean`; status proved.
- **Statement:** (a) Σ_{i<M}(−ζ;ζ)_i to all orders and its J = 1 form; (b) Δ_e for e = 2k + 1, k ∈ ℤ ((−1)^{(e+1)/2} = (−1)^{k+1}), to all orders; Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2}); |Δ_e − (−1)^{k+1}·2N·Ψ(ζ)| ≤ C N^{−1/2}|2NΨ(ζ)| for M ≥ M₀.
- **Scope:** whole.
- **Verdict:** matches; whole.

## v278 Lemma P380

- **Lean:** `MockTheta.N77.n77_o9_p380`; `lean/MockTheta/N77O9P380.lean`; status proved.
- **Statement:** (1) term_{n+k} = 2z^k term_n, u_{n+h} = −2T^h u_n (as c_{n+h}T^{n+h} = −2T^h c_nT^n), −2T^h = 2z^k at T₀ and p₀²T₀; (2) for Im a > h log 2/(2πk): |2T₀|, |2z^k| < 1 and the three limits along x = h/k + iε.
- **Scope:** whole, for a ∈ ℂ.
- **Verdict:** matches; whole.

## v278 Lemma P381

- **Lean:** `MockTheta.N77.n77_o9_p381`; `lean/MockTheta/N77O9P381.lean`; status proved.
- **Statement:** for a prime ideal 𝔓 of the integral closure of ℤ in ℂ: (1) 2 ∈ 𝔓, p₀ = p_{2^{a+1}}p_r: the coefficients of W̃_{[2^a r]}(T; p₀) and of W_{[r]}(T; p_r) (`zf_Apol ((r − 1)/2)`) agree mod 𝔓; (2) ℓ ∈ 𝔓, ℓ ≥ 3, p₀ = p_{ℓ^a}p_{2r}: W̃_{[ℓ^a r]}(T; p₀) ≡ W̃_{[r]}(T; p_{2r})(1 + 2T^r)^{ℓ^a − 1}.
- **Scope:** whole. (p_{2^{a+1}} is only required to satisfy p^{2^{a+1}} = 1, slightly more general.)
- **Verdict:** matches; whole.

## v278 Theorem 310

- **Lean:** `MockTheta.N77.n77_o9_t310`; `lean/MockTheta/N77O9T310.lean`; status proved.
- **Statement:** for h ≥ 1, odd k prime to h and every a ∈ ℂ: S_{h,k}(z) = iPe^{−πia}[(1 − 2z^k)J(a/b) − I((a − 1)/b)W̃_{[h]}(T₀; p₀) + p₀T₀I(a/b)W̃_{[h]}(p₀²T₀; p₀)] at x₀ = h/k.
- **Scope:** whole, and without the text's assumption k ≥ h (x₀ ≤ 1, used there for the continuity of v25 Lemma R3′).
- **Verdict:** matches; whole (stronger).

## v278 Theorem 311

- **Lean:** `MockTheta.N77.n77_o9_t311`; `lean/MockTheta/N77O9T311.lean`; status proved.
- **Statement:** (1) |S_{h,k} − W̃_{[h]}(T₀; p₀)Π(z; h/k)| ≤ C(h/k)|Π| for a ∈ [a₁, a₂], odd k ≥ k₀ prime to h; (2) the limsup bound (as: eventually ≤ Vol/(2πh) + ε), the limit along sequences with |W̃| ≥ e^{−o(k)}, and the relative error C h/(dk) when |W̃| ≥ d; (3) for ‖ka‖ > a₀ (`z10_a0`, the root a_c ≈ 0.107366) the radial limit exists, equals S_{h,k}/(1 − 2z^k), and has the stated asymptotics.
- **Scope:** whole. My check of v278 noted that the proof gives the error of (1) as a multiplicative factor on W̃Π plus exponentially smaller terms, which is what the limit in (2) needs; the Lean statement of (2) has the limit for |W̃| ≥ e^{−o(k)}, as in the text.
- **Verdict:** matches; whole.

## v278 Theorem 312

- **Lean:** `MockTheta.N77.n77_o9_t312`; `lean/MockTheta/N77O9T312.lean`; status proved.
- **Statement:** each of (1) a prime q and a primitive 2h-th root ρ ∈ 𝔽_q with Ã_h(T; ρ) and B̃_h(T; ρ^{−1}) coprime in 𝔽_q[T]; (2) h = 2^a r with 2 ∤ N_r, or R_r(ρ) ∉ 𝔓 for some prime 𝔓 ∋ 2; (3) h = ℓ^a r, ℓ ≥ 5 prime, ℓ ∤ r, ℓ ∤ Ñ_r M̃_r, implies W̃_{[h]}(T; p₀) ≠ 0 for every |T| = 1 and every primitive 2h-th root p₀.
- **Scope:** whole. Corollary 146 (the certificates for h ≤ 2000 and the norm values) is not part of this declaration.
- **Verdict:** matches; whole.

## v276 Lemma P377

- **Lean:** `MockTheta.N77.n77_m9_lemP377_one`; `lean/MockTheta/N77M9P377a.lean`; status partial.
- **Statement:** for u ≥ 0 and |α| < π/2, with L = log(1 + e^{−ue^{iα}}): (i) −τ_α u ≤ Im L ≤ ½|sin α|u for α ≤ 0, −½ sin α·u ≤ Im L ≤ τ_α u for α ≥ 0; (ii) max(−M_α u, log 2 − K_α u) ≤ Re L ≤ log 2. The constants are those of the text: τ_α = ½|sin α|e^{−π cot|α|}, λ_α = log(1 − e^{−(π/2)cot|α|}), M_α = 2|λ_α||sin α|/π, K_α = max(1/√2, 2(log 2 − λ_α)|sin α|/π). At α = 0, Lean's conventions (cot 0 = 0, log 0 = 0) give τ = M = 0 and K = 1/√2, the values my own check of v276 used there.
- **Scope:** part (1) only. Part (2) (the uniform Φ_b bound on general contours) and part (3) (the ten blocks and four patches) are not formalised.
- **Verdict:** matches; in part.
- **Re-review (26 Dec 2026, `79d2a797` … `f98e5597`):** `n77_m9_lemP377_two`: (2) whole: for 0 < α_max, γ_max < 90° and 0 < ε_max < 180° there are C_Φ, x₀ with |C₀e^{ts²/2}/Φ_b(bs)| ≤ C_Φ exp(Re(e^{−iθ}G(w))/|t|) on every admissible Γ_γ with |α| ≤ α_max, |γ| ≤ γ_max, |ε| ≤ ε_max, |x| ≤ x₀, as in the text. (3) is still open; the commit adds ball enclosures for the block margins, which are not yet a tagged statement. Still in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_m9_lemP377` (whole): (1), (2) as reviewed; (3) for all five patches (A: (0, 0.11], κ = 0.035, ε ∈ (−36°, 145°), for H̃_a; B: [0.10, 0.16], 0.019, (−112°, 70°); C: [0.15, 0.88], 0.034, (−112°, 92°); D: [0.85, 1], 0.120, (−72°, 138°); E: a = ½, 0.143, (−112°, 139°)), both the integrand bound `n77_m9_UProp` (ten blocks certified in ball arithmetic) and the analyticity and identification with J (resp. J − I) `n77_m9_AProp` (block independence). The ranges and κ are the text's; the patch a = ½ is C ∪ C5. Matches; whole.

## v278 Corollary 146

- **Lean:** `MockTheta.N77.n77_o9_c146`; `lean/MockTheta/N77O9C146.lean`; status partial.
- **Statement:** W̃_{[h]}(T; p₀) ≠ 0 on |T| = 1 for every primitive 2h-th root p₀ (`n77_o9_NZ h`) for: (1) h = 1 and h = 2^a; (2) h = ℓ^a, ℓ ≥ 5 prime; (3) h = 2^a r with r odd and 2 ∤ N_r, and explicitly r ∈ {5, 9, 11, 13, 15}; (4) h = 2ℓ^a (ℓ ≥ 5, ℓ ≠ 17) and h = 4ℓ^a (ℓ ≥ 5, ℓ ∉ {17, 41, 73, 89, 3217}). For every h > 0 with `n77_o9_NZ h` and 0 < a < 1: |S_{h,k} − W̃Π| ≤ C(h/k)|W̃Π| for odd k ≥ k₀ prime to h, and (1/k)log|S_{h,k}| → Vol(z)/(2πh) along every such sequence.
- **Scope:** (1)–(4) and the consequence, with the norms of v261 and the four resultant norms of (4) (which I recomputed in my check of v278) proved. Not formalised: (5), the 𝔽_q certificates for every h ≤ 2000 (reproduced by my own code in `psi_star/v278/check_v278_opus.py`). The commit also adds the I(a/b) bound inside the proof of Theorem 311 and factors Theorem 312 through a core theorem; the tagged statements of both are unchanged.
- **Verdict:** matches; in part (only (5) missing).
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_o9_c146_whole` (whole): adds (5), W̃_{[h]} ≠ 0 on |T| = 1 for every 1 ≤ h ≤ 2000, h ≠ 3, by 1998 kernel-checked 𝔽_q certificates (which agree with my own run of the gcds). Matches; whole.

## v278 Corollary 145

- **Lean:** `MockTheta.N77.n77_o9_c145`; `lean/MockTheta/N77O9C145.lean`; status proved.
- **Statement:** (1) p₀ is a primitive sixth root; for every primitive sixth root p, W̃_{[3]}(T; p) = 1 − pT + 2p^{−1}T² = (1 − p^{−2}T)(1 − 2pT), p² = −p^{−1}, and on |T| = 1 the only zero is T = p². (2) for a = u/v: the zero is hit for infinitely many odd k, 3 ∤ k, iff v = 2m₀, m₀ ≥ 5 odd, 3 ∤ m₀, 3 | u + m₀; then exactly for m₀ | k, z^k = −1, S_{3,k} = 3Σ_{j<K}c_j t^j + O(k^{−K}) and = 3/(1 − 2z) + O(1/k), (1/k)log|S_{3,k}| → 0 along m₀ | k and → Vol(z)/(6π) along m₀ ∤ k, and no limit exists. (3) for the other rationals |W̃_{[3]}(T₀; p₀)| ≥ 2/(3v) (the text's 2 sin(π/(6v)), bounded below by 2/(3v)), S_{3,k} = W̃Π(1 + O(1/k)), limit Vol(z)/(6π); the same limit along sequences with ‖(2a + 1)k/6‖ ≥ e^{−o(k)}, for every algebraic irrational a, and for almost every a.
- **Scope:** whole. The locus is the rule of the text, whose example 1/14 I corrected to 5/14, 11/14 in my check (the rule itself was right).
- **Verdict:** matches; whole.

## v279 Lemma P382

- **Lean:** `MockTheta.N77.n77_p9_lemmaP382` (parts `n77_p9_lemmaP382_1`, `_2`, `_3i`, `_3ii`, `_3iii`, `_4`); `lean/MockTheta/N77P9*.lean`; status proved.
- **Statement:** for 0 ≤ ε_max < 90°, |arg x| ≤ ε_max, 0 < |x| ≤ min(¼, ½cos ε_max), κ = max(2, 1/cos ε_max): (1) v16 Lemma S for every K ≥ 2, ε₁ > 0; (2) v16 Lemma F with C₁ = (10κ + 1)π; (3) (i) |1/Φ_b| ≤ e^{(30κ+3)π}|e^{Li₂(−e^w)/t}| on the closed strip, (ii) 1/Φ_b = e^{Li₂/t}(1 + O(|t|)) on |Im w| ≤ π − ε₁, (iii) the bound for π ≤ Im w ≤ 3π with the factor 1 + |pe^{w/x}| and |pe^{w/x}| = e^{Re(e^{−iε}(w − iπ))/|x|}, (iv) the bound of v265 Lemma P359 on the double sectors S_δ for 0 ≤ arg x ≤ ε_max, |x| ≤ min(¼, ⅓cos ε_max), any δ ∈ (0, 90°).
- **Scope:** whole, with explicit constants. The radius is min(¼, ½cos ε_max) (for (iv) ⅓cos ε_max) where the text has ½cos ε_max; for ε_max < 60° this is ¼ rather than up to ½. All uses in v279 are for small |x|, so nothing depends on it. (iv) allows every δ < 90°, more than the text's δ ≤ min(5°, ½(90° − ε_max)).
- **Verdict:** matches; whole.

## v279 Theorem 313

- **Lean:** `MockTheta.N77.n77_p9_thm313_1`, `n77_p9_thm313_2`, `n77_p9_thm313_3` (with `n77_p9_thm313_3i`); `lean/MockTheta/N77P9T313a.lean`, `…b.lean`, `…c.lean`; status partial.
- **Statement:** (1) for each fixed a ∈ (0, 1) and 0 ≤ ε_max < 90°: |I(a/b) − M(x)| ≤ C|x||M(x)| with M(x) the saddle term at w₁ = Log W (W² + W = e^{−2πia}, Im W < 0), for 0 ≤ arg x ≤ ε_max; (2) |iPe^{−πia}I(a/b)| ≤ e^{π/12}e^{(30κ+3)π}/√2·(|x|sin ε)^{−1/2}e^{−(2a − 11/12)π sin ε/(2|x|)} for ½ ≤ a ≤ 1, 0 < arg x ≤ ε_max, |x| ≤ min(¼, ½cos ε_max); (3) (i) the derivatives 2π Im w₁ < 0 and 2π Im w₀ > 0, the strict monotonicity of R_k and R_g, the limits π²/60 and −71π²/60; (ii) a unique root a_c of R_k in (0, ½), r_k < 0 on [a_c, 1) × [0°, 90°) and on (a_c, 1) × [0°, 90°], and {r_g ≥ 0} ∩ {r_k ≥ 0} = ∅ on (0, 1) × (0°, 90°); (iii) R_k(a) < 4π²(1 − a) + cot ε·Vol(a).
- **Scope:** (1) for each a, where the text has uniformity on compact subsets of (0, 1); (2) whole, with an explicit constant; (3) (i), (ii) and the first statement of (iii). Not formalised: the uniformity in (1), and the consequence |pTK| ≤ Ce^{−c sin ε/|x|} in (iii).
- **Verdict:** matches; in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_p9_thm313` (whole): (1) uniform on [a₀, a₂] ⊂ (0, 1); (3) (iii) with |pTK| ≤ Ce^{−c sin ε/|x|} on [a₀, 1] × [ε₀, ε_max]. Matches; whole.

## v279 Lemma P383

- **Lean:** `MockTheta.N77.n77_p9_lemmaP383`; `lean/MockTheta/N77P9Q3.lean`; status proved.
- **Statement:** for 0 < a ≤ 0.14 and 0 ≤ ε < 90°: (1) r_top ≥ 0.011, r_bot > 5.4, the five-piece contour C_{a,ε} lies in 0 ≤ Im w ≤ 2π, and Re(e^{−iε}(w − iπ)) ≤ 0 at its points with Im w > π; (2) for every a₀ ∈ (0, 0.14] there is c > 0 with Im(e^{−iε}(V(w) − V(w₀))) ≥ c·min(|w − w₀|², |w − w₀|) on C_{a,ε} for all a ∈ [a₀, 0.14], ε ∈ [0°, 90°).
- **Scope:** the whole lemma, with V taking its boundary value from below on the top edge (the text's Im w = π⁻). (1) proves r_top ≥ 0.011 where the text says > 0.02; the text's claim is true (r_top decreases in a, since r₀ decreases and π − η₀ increases, and r_top(0.14) = 0.446162 − √3·0.245272 = 0.0213), only its rounded bounds don't reach 0.02, so the weaker form is immaterial (only r_top > 0 is used). "Im w > π" in place of "≥ π" loses only the point iπ, where the inequality is an equality. The constant is c(a₀) = min((π − η₀(a₀))², πa₀)/8, uniform in ε as the text needs; the proof differs from the text on C₄ (a second-derivative comparison instead of β/α ≤ 0.55) and C₂, which doesn't affect the statement.
- **Verdict:** matches.

## v279 Lemma P384

- **Lean:** `MockTheta.N77.n77_p9_lemmaP384_90`; `lean/MockTheta/N77P9P384.lean`; status partial.
- **Statement:** at ε = 90°: for every 0 < a < 1 and every w = r + iη₀(a) on the horizontal line through w₀, Im(e^{−iε}D(w)) ≥ ¼·min(|w − w₀|², |w − w₀|).
- **Scope:** the endpoint ε = 90° only, but there for all a ∈ (0, 1) (the text needs [0.14, 1]) and with the explicit c₀ = ¼ (by a new elementary proof, per the commit). The endpoint ε = 60° and the window argument are not formalised. My own minimum of the line margin at 90° on [0.14, 1] was 0.634, consistent with ¼.
- **Verdict:** matches; in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_p9_lemmaP384` (whole): for a ∈ [0.14, 1), ε ∈ [60°, 90°] and every w on H_a, Im(e^{−iε}D(w)) ≥ c₀·min(|w − w₀|², |w − w₀|) with c₀ = 1/12000 (60° certified in ball arithmetic, then the window). The text has a ∈ [0.14, 1]; at a = 1 the line is the real axis and the case is v270's, so a < 1 is enough for Theorem 314. The text's 'numerically c₀ ≥ 0.24' (0.2388 by my check) is not claimed; Lean has the existence with an explicit small constant. Matches; whole.

## v279 Lemma P385

- **Lean:** `MockTheta.N77.n77_p9_lemmaP385_margins`; `lean/MockTheta/N77P9P385.lean`; status partial.
- **Statement:** for 0 ≤ a ≤ 0.16: 2π(1 + a)cos 83° − log 2·sin 83° ≥ 0.0776 and −2πa cos 83° + log 2·sin 83° ≥ 0.5654.
- **Scope:** the two linear margins (the arithmetic), on [0, 0.16]. The conclusion (the decay of H̃_a on the block) rests on v276 Lemma P377 (3), not formalised.
- **Verdict:** matches; in part.
- **Re-review (26 Dec 2026, `f98e5597` … `c1e70969`):** `n77_p9_lemmaP385` (whole): the block bound |H̃_a| ≤ C_U e^{−0.077|s|} on A-2 for 0 < a ≤ 0.16. Matches; whole.

## v279 Theorem 314

- **Lean:** `MockTheta.N77.n77_p9_thm314_a`; `lean/MockTheta/N77P9T314.lean`; status partial.
- **Statement:** for 60° ≤ ε_max < 90° there are C, x₁ > 0 such that for all a ∈ [0.14, 1], 0 < |x| ≤ x₁ with 0 ≤ arg x ≤ ε_max and every line angle 0 < δ < 90° − ε_max/2: |I((a − 1)/b) − M| ≤ C|x||M| and |G − T_grow| ≤ C|x||T_grow|, with G = −i·P·e^{−πia}·I((a − 1)/b), W₀ = φ⁻¹ at a = 1.
- **Scope:** pieces (2) and (3) of the proof, i.e. a ∈ [0.14, 1]; piece (1) (a ∈ [a₀, 0.14] on the contour of Lemma P383) is not formalised, so the theorem is in part. ε_max ≥ 60° loses nothing (a larger ε_max covers a smaller one). The restriction on δ only fixes the line that defines I so that the line shift is valid up to arg x = ε_max; the text leaves δ implicit, and I does not depend on δ where the line integral converges. Both the relative-error form and the second form of the text are stated.
- **Verdict:** matches; in part.
- **Re-review (26 Dec 2026, `c8dca0b4` … `9519d0a7`):** `n77_p9_thm314` (whole): the same two statements for all a ∈ [a₀, 1] with any a₀ > 0, so piece (1), a ∈ [a₀, 0.14], is now in: a sector saddle engine that allows the top edge Im w = π, on the contour of Lemma P383, and v22 Theorem 13 at real x. The conditions ε_max ≥ 60° and on δ are as before and lose nothing. Matches; now whole.

## v279 Theorem 315

- **Lean:** `MockTheta.N77.n77_p9_thm315`; `lean/MockTheta/N77P9T315.lean`; status proved.
- **Statement:** A, B, t₀ with |… − Σ_{k<K}c_k t^k| ≤ A·K!(B|t|)^K for 0 < |t| ≤ t₀: (1) iPe^{−πia}(J − I) on Patch A ((0, 0.11], ε ∈ (−36°, 145°)) and on block A-2 for 0 < a ≤ 0.16, 23° ≤ arg x ≤ ε_max for every ε_max < 90°; (2) iPe^{−πia}J on Patches B ([0.10, 0.16], (−112°, 70°)), C ([0.15, 0.88], (−112°, 92°)) and D ([0.85, 1], (−72°, 138°)).
- **Scope:** whole. The A-2 part is stated for 23° ≤ arg x ≤ ε_max < 90° (the text's [23°, 90°] is closed, but 90° belongs to Patch A on (0, 0.11] and to the open patch of A-2 in any case; Corollary 147 uses ε ≤ ε_max < 90°).
- **Verdict:** matches; whole.


## v279 Corollary 147

- **Lean:** `MockTheta.N77.n77_p9_cor147`; `lean/MockTheta/N77P9C6.lean`; status proved.
- **Statement:** (1) for 0 < a₀, 0 < ε₀ ≤ ε_max < 90° there are C, A, B, x₀ with F(e^{2πia}; e^{2πix}) = T_grow(1 + η) + T_ker(1 + δ) + Σ_{k<K} c_k tᵏ + R, |η|, |δ| ≤ C|x|, |R| ≤ A·K!(B|t|)ᴷ, for a ∈ [a₀, 0.16], ε₀ ≤ arg x ≤ ε_max, 0 < |x| ≤ x₀ and every K; (2) R_k has a unique root a_c in (0, 1), with a_c < 0.11, and for every a₁ ∈ (a_c, 1) the same without T_ker on a ∈ [a₁, 1] (z = 1 included); (3) along every ray x = re^{iε}, 0 < ε < 90°: 2πr·log|F| → max(r_g, r_k, 0) for 0 < a < 1, and → sin ε·π²/60 at a = 1.
- **Scope:** the whole corollary. a_c is pinned by uniqueness and the bound a_c < 0.11 in place of the numerical 0.10736584 (my own value from the v279 check). At a = 1 the stated limit sin ε·π²/60 is r_g(1, ε), the maximum there since r_k(1, ε) = −71π²/60·sin ε < 0, as in the text. The text's remark that T_ker may be dropped on [a₁, 0.16] follows from (2). Constants depend on a₀ (a₁), ε₀, ε_max and not on K beyond K!, as in the text.
- **Verdict:** matches.

## v280 Lemma P386

- **Lean:** `MockTheta.N77.n77_q21_P386` (parts `n77_q21_P386_one`, `n77_q21_P386_two`, `n77_q19_P386_three`); `lean/MockTheta/N77Q21L.lean`, `N77Q19R3.lean`; status proved.
- **Statement:** (1) on every decoupled V-shaped contour in a box |α|, |γ| ≤ α_max, γ_max < 90°, |arg x| ≤ ε_max < 180°, the homotopy to a straight admissible contour and the shift identity for H_a, H̃_a, H⁽⁰⁾_{1/2}, H̃⁽⁰⁾_{1/2}, under the text's conditions (N − ½)|t|cos γ_{L,R} < π cos α_{L,R}; the uniform Φ_b and kernel bounds with ψ^∓ and the distance bound for the segments [0, ω_j]. (2) For the one-bend left contour, 95° < ε < 175°: geometry, homotopy, shift identity under the text's conditions, and |H_a| ≤ C_U exp((Re(ie^{−iε}G(w)) + 2πa Re(we^{−iε}))/|t|). (3) For the one-bend right contour, −60° ≤ ε ≤ 0°: geometry, homotopy and shift identity for H̃_a and H̃⁽⁰⁾_{1/2}, and the bound with G on the strip and G₊ beyond it.
- **Scope:** the whole lemma for real a, |x| ≤ min(x₀, ¼). In (3) the text's hypotheses are stated as explicit geometric conditions (cos(ψ_R − ε) ≥ c_s, sin(2ψ_R − ε) ≤ −δ_q, Im w_c > −(π − 0.9), Re w ≥ 0.8 where Im w = −(π − ½)), which is what the text's proof uses; the shift identity there needs N|t| < ½ in addition, harmless since Lemma P387 and Theorem 316 use N|t| ≤ c₁ small; r_c ≤ 2.15 is not needed. The ψ₀* integrands are obtained from a complex-a version at a = ½ + x, 3/2 + x.
- **Verdict:** matches.

## v280 Lemma P387

- **Lean:** `MockTheta.N77.n77_q20_P387`, with the descent inequalities `n77_q9_P387_descent`; `lean/MockTheta/N77Q20P387.lean`, `N77Q9Pt.lean`; status proved.
- **Statement:** on each of the 12 patches with the table's a-ranges, ε-sectors and κ, built from half-blocks covering [ε₋, ε₊] with overlaps ≥ ½°: F(a; t) is analytic on ε₋ < ε < ε₊, 0 < |t| < t₀, does not depend on the choice of half-blocks, equals iPe^{−πia}J(a/b) (resp. (J − I)(a/b)) on the real axis, and |H_a(s)| (resp. |H̃_a(s)|) ≤ C_U e^{−κ|s|} on every half-block, uniformly in (a, ε); on J-half and JI-half the ψ₀* integrands obey the same bound with κ/2.
- **Scope:** the whole lemma; the descent inequalities are the certified blocks, kernel-checked in Lean rather than taken from the Arb run. JI-1 is taken on the closed range [0, 0.15]. My independent grid check of v280 (smallest margin J-1 at its tail point) is consistent with this.
- **Verdict:** matches.

## v280 Theorem 316

- **Lean:** `MockTheta.N77.n77_q16_thm316` (parts `n77_q16_thm316_one`, `n77_q14_thm316_two`); `lean/MockTheta/N77Q16Refl.lean`, `N77Q14Refl.lean`; status proved.
- **Statement:** (1) Φ₁ is Borel summable to PJ on [−164°, −19°] and to P(J − I) on [−16°, −10.5°], Φ₀ to Pq^{1/2}J(b + 1/(2b)), resp. Pq^{1/2}(J − I)(b + 1/(2b)), with the reflected sectors [10.5°, 16°], [19°, 164°] (continuation of the Borel transform to strips around the rays, the Nevanlinna–Sokal bound, F = 𝒮_θ[B] on C_R(θ), real-axis identification). (2) On J-1 … J-6 and JI-1 … JI-4 the same for the series Σc_k(z)tᵏ, z = e^{2πia}, uniformly in a, and at a = 1 Borel summability on [18°, 84°] with 𝒮_θ[B](t) = conj F(1; t̄).
- **Scope:** the whole theorem. For ψ₀* the targets are the cut-plane functions themselves rather than patch functions, equivalent. JI-1 on the closed range [0, 0.15].
- **Verdict:** matches.

## v280 Theorem 317

- **Lean:** `MockTheta.N77.n77_q17_thm317` (parts `n77_q17_thm317_one`, `n77_q13_thm317_twoL`); `lean/MockTheta/N77Q17T317.lean`, `N77Q13T317L.lean`; status proved.
- **Statement:** (1) for t in C_R(−19°) ∩ C_R(−16°), 𝒮_{−19°}[B₁] − 𝒮_{−16°}[B₁] = PI(1/(2b)) (= (κ/2)𝓑₂ for Re t > 0), and for ψ₀* the jump q^{1/2}PI(b + 1/(2b)) (= −iq^{1/4}(κ/2)𝓑₁), with the reflected jumps on [16°, 19°]; I ≠ 0 at small real x > 0 and for 0 < t ≤ π²; no continuation of exponential type of B₁, B₀ to a neighbourhood of either closed wedge. (2) For every a ∈ [0.05, 0.55], with (θ₋, θ₊) = (−150°, −25°), (−110°, −20°), (−70°, −15°), (−45°, −13°) on the four ranges: 𝒮_{θ₋}[B₋] − 𝒮_{θ₊}[B₊] = iPe^{−πia}I(a/b) on the whole overlap C_R(θ₋) ∩ C_R(θ₊), with I the cut-plane state integral; I(a/b) ≠ 0; no continuation of exponential type to a neighbourhood of [θ₋, θ₊].
- **Scope:** the whole theorem, with my corrected pair (−45°, −13°). "At least one singularity in the open sector" is stated as the non-existence of a continuation of exponential type to a neighbourhood of the closed sector, which is the content used. The non-vanishing for small t > 0 is proved by an exact Casoratian identity X·N₀ + N₁·Y = 1 instead of the text's continuation from v279 Theorem 313; same statement.
- **Verdict:** matches.

## v280 Corollary 148

- **Lean:** `MockTheta.N77.n77_q16_cor148`; `lean/MockTheta/N77Q16C148.lean`; status proved.
- **Statement:** with a Borel transform continued to the strips around the rays, for 0 < |t| < R: on −90° < arg t ≤ −19°, ψ₁*(q) = 𝒮_{arg t}[B₁](t) + (κ/2)[𝓑₂pW₃(p) − 𝓑₄W(p)] and qψ₀*-form q·F(−q) = 𝒮_{arg t}[B₀](t) − iq^{1/4}(κ/2)[𝓑₁pW₃(p) + 𝓑₃W(p)]; on −16° ≤ arg t ≤ −10.5°, the same with pW₃(p) replaced by 1 + pW₃(p).
- **Scope:** the whole corollary, the four displayed identities of the text, with ψ₀*(q) written as q·F(q; −q) as in v12.
- **Verdict:** matches.

## v281 Lemma P388

- **Lean:** `MockTheta.N77.n77_r9_lemmaP388`; `lean/MockTheta/N77R9P388.lean`; status proved.
- **Statement:** (1) A(N) = 1 for every N ≥ 0; (2) S(N) = 1 − q^N for every N ≥ 1, with the text's m(N, j); (3) the two Bailey pairs relative to a = q and a = q² with the text's α_n.
- **Scope:** the whole lemma, as identities of polynomials and formal series. My exact check of v281 (N ≤ 25, n ≤ 10) agrees.
- **Verdict:** matches.

## v281 Lemma P389

- **Lean:** `MockTheta.N77.n77_s14_P389` (parts `n77_s11_P389_1`, `n77_s12_P389_2`, `n77_s14_P389_3a`, `n77_s13_P389_3b`, `n77_s10_P389_3c`); `lean/MockTheta/N77S14B.lean` and others; status proved.
- **Statement:** (1a) the descent of E_ε on Γ₊ (≤ −0.02 min(s², s), 20° ≤ ε ≤ 90°) and on Γ₋ (≤ −0.3374 cos ε min(r², |r|) − sin ε I₂(|r|), 0° ≤ ε ≤ 90°); (1b) the Φ_b asymptotics on Γ₋ and the bound on Γ₊; (1c) the bound at ε = 90°; (2) the deformation of v120's Λ to Λ_L ∪ Λ_R for 25° ≤ arg x ≤ ε_max and every real c, with the bounds on L″, Λ_L, Λ_R (c₁ = 0.84 in (2c)); (3a) |M_{−r/2}| + |N_{−r/2}| ≤ C exp(Cl₂ cos ε/ρ) for 0 < ε ≤ 45°, 0 ≤ r ≤ a₁(ε)/ρ; (3b) the bound with the max(0, −2Cl₂cos ε + sin ε·g(a/sin ε)) term for ε > 45°; (3c) the bound at ε = 90°.
- **Scope:** the whole lemma. (3a) is proved for all 0 < ε ≤ 45° by a horizontal contour at Im v = −π, a different route from the text's estimate with C_g (where the check found C_g = Cl₂, not 0.635); the statement is the text's. (1a) on Γ₋ is stated in the sharper form with the I₂ term, which is the form the text's proof uses.
- **Verdict:** matches.

## v281 Lemma P390

- **Lean:** `MockTheta.N77.n77_s9_P390`; `lean/MockTheta/N77S9P390.lean`; status proved.
- **Statement:** for 6° ≤ ε < 90°, a ≥ a₁(ε) = π/(2cos ε), b ≥ 0: Λ(a, b; ε) ≤ Cl₂cos ε − 0.02.
- **Scope:** the whole lemma; [6°, 60°] by 13 kernel-checked quadtree bands in place of the Arb run, [60°, 90°) by the analytic bound (the band and analytic ranges overlap at 1.04–1.05 rad). My grid check of v281 (largest value −0.107) is consistent.
- **Verdict:** matches.

## v281 Lemma P391

- **Lean:** `MockTheta.N77.n77_r14_P391` (parts `n77_r14_P391_12`, `n77_r11_P391_three`); `lean/MockTheta/N77R14P391.lean`, `N77R11P3.lean`; status proved.
- **Statement:** at odd k, gcd(h, k) = 1, on |arg t| ≤ 45°: (1) for each n, a_n(t) = A₀B(n)e^X + O(|t||e^X|), X = π²/(20k²t); (2) |a_n(t)| ≤ C|e^X| uniformly in n; (3) Σ_{n<N}|p^{n+M}(p; p²)_{n+M}| ≤ C|t| for all N, M = (k + 1)/2.
- **Scope:** the whole lemma, with the additive error in (1), i.e. the corrected statement (the check found that B_{h,k}(n) vanishes, e.g. at (1, 5, 1), so the original relative form was false there). Proved by a wedge contour and Laplace's method at 2 log φ.
- **Verdict:** matches the corrected statement.

## v281 Theorem 318

- **Lean:** `MockTheta.N77.n77_r10_thm318` (parts `n77_r9_thm318_one`, `n77_r9_H_eta`, `n77_r9_thm318_k2`, `n77_r10_thm318_two`); `lean/MockTheta/N77R10Thm318.lean` and others; status proved.
- **Statement:** (1) the four identities of v113 Observation M21 (and α₋(p) = α₊(−p)) as formal series and analytically for |p| < 1; (2) the η-quotient forms of ℋ(±1), ℋ(±1/p); at k = 2 the three asymptotics with 1 + O(|t|); and at every rational cusp the rates of (2a)–(2c): even k, ℋ(−1/p) exponent 1 and β₋ bounded by 4k/κ on the sector; the pairs of exponents of α₊ℋ(+1), β₊ℋ(+1/p) in all six cases (k mod 4, h mod 7); odd k ≥ 3, ℋ(−1/p) exponent −1/2 and both plus terms 5/7 when 7 ∤ k; k = 1 as in the text, with positivity for real t > 0.
- **Scope:** the whole theorem. A rate is stated as log|f(t)| = x·Re(1/t) + b log|t| + O(1) with f ≠ 0, in every sector |arg t| ≤ α₀ < 90°, which carries the prefactor powers as well. For odd k ≥ 3 with 7 ∣ k the plus-term exponents are not stated, as in the text. All exponents agree with my B₂ computation (k ≤ 84) in the v281 check.
- **Verdict:** matches.

## v281 Theorem 319

- **Lean:** `MockTheta.N77.n77_s16_T319` (parts `n77_s16_T319_1`, `n77_s16_T319_2`); `lean/MockTheta/N77S16C.lean`, `N77S16B.lean`; status proved.
- **Statement:** (1) for 0 < arg x ≤ ε_max < 90° and real |c| ≤ C₀ log(1/|t|): M_c = κe^{−iπc/3}exp(iCl₂/t)(1 + O((1 + c²)|t|)), N_c = κe^{iπc/3}exp(−iCl₂/t)(1 + O((1 + c²)|t|)); (2) on ε₀ ≤ arg x ≤ ε_max, v120 Corollary 13 (i)–(iii) with error O((1 + c²)|t|), resp. O((1 + n²)|t|) for |n| ≤ C₀ log(1/|t|), and the lack of modular growth of ω₀(±p^{n+1}).
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v281 Theorem 320

- **Lean:** `MockTheta.N77.n77_s10_T320`; `lean/MockTheta/N77S10T320.lean`; status proved.
- **Statement:** on the radius p = −e^{−T/2}: (1) |G(+1)| + |G(−1)| ≤ CT^{−1/2}; (2) G′(−1) = 4e^{π²/(12T)}(1 + O(T)), G′(+1) = −4√(2π/(7T)) sin(3π/7) e^{5π²/(84T)}(1 + O(T)).
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v281 Theorem 321

- **Lean:** `MockTheta.N77.n77_s17_T321`; `lean/MockTheta/N77S17T321B.lean`; status proved.
- **Statement:** for 6° ≤ ε₀ ≤ arg x ≤ ε_max < 90°, 0 < |x| ≤ r₀: (1) G(ε) = 𝔄_ε exp(−iCl₂/t)(1 + u), |u| ≤ K|t|; (2) G′(−1) = 𝔄₋exp(−iCl₂/t)(1 + u) + 4e^{π²/(12t)}g₋(t), G′(+1) = 𝔄₊exp(−iCl₂/t)(1 + u) − 4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)}g₊(t), with g± = 1 + O(|t|).
- **Scope:** the whole theorem, uniformly on [ε₀, ε_max] for every ε_max < 90°, as in the text.
- **Verdict:** matches.

## v281 Theorem 322

- **Lean:** `MockTheta.N77.n77_r14_T322`; `lean/MockTheta/N77R14P391.lean`; status proved.
- **Statement:** at odd k, gcd(h, k) = 1, ε = ±1, |arg t| ≤ 45°: (1) G′(ε) = C_{h,k,ε}t^{δ_{k,1}}e^{π²/(20k²t)} + O(|t|^{1+δ_{k,1}}exp(π²cos α/(20k²|t|))); (2) the log law whenever C ≠ 0, with C ≠ 0 at all 423 odd cusps k ≤ 45 (ball arithmetic) and C_{h,1,ε} = −ε2^{1/2}5^{−1/4}φ^{−1}; (3) at k = 1 the law of log|G(−1)| on the sector and log|G(+1)| = 5π²/(42t) + ½ log t + O(1) for real t > 0, extended to the sector.
- **Scope:** the whole theorem, without hypotheses (Lemma P391 is proved).
- **Verdict:** matches.

## v281 Corollary 149

- **Lean:** `MockTheta.N77.n77_s17_C149`; `lean/MockTheta/N77S17C149.lean`; status proved.
- **Statement:** on rays x = (h/2π)e^{iε}, 6° ≤ ε ≤ 174°: (1) if |α| ≠ α_c^±, 2h·log|G′(±1)| → max((π²/6)x_± sin ε, 2Cl₂|cos ε|), x₋ = 1, x₊ = 5/7; (2) for ε ≠ 90°, 2h·log|G(±1)| → 2Cl₂|cos ε|, and at ε = 90°, limsup ≤ 0.
- **Scope:** the whole corollary, with the crossovers given by the inequality (π²/6)x_± sin ε ≠ 2Cl₂|cos ε| rather than as the numbers 39.02°, 30.06° (I recomputed both in the v281 check).
- **Verdict:** matches.

## v282 Lemma P392

- **Lean:** `MockTheta.N77.n77_u1_lemmaP392`; `lean/MockTheta/N77U1P392c.lean`; status proved.
- **Statement:** (1) absolute convergence and B₀(z; q) = f(z; q) + (2q/z)F(q/z; q), 𝓑(z; q) = B₀(q/z; q)/(2z) = F(z; q) + f(q/z; q)/(2z); (2) the three q-difference equations, including f(z) + f(qz) − qzf(q²z) = 2; (3) B₀ = (Θ₀U₀ + Θ₁U₁)/(−q; q)_∞, with the evaluations at z = −1, −q.
- **Scope:** the whole lemma.
- **Verdict:** matches (not yet compared with my own check of v282, which is pending).

## v282 Theorem 323

- **Lean:** `MockTheta.N77.n77_u1_thm323`; `lean/MockTheta/N77U1T323.lean`; status proved.
- **Statement:** (1) U₀(1) = (−q; q)_∞G(−q), U₁(1) = (−q; q)_∞qH(q⁴), U₀(q) = (−q; q)_∞G(q⁴), U₁(q) = (−q; q)_∞qH(−q); (2) Watson's two identities B₀(1; q) = f₀ + 2ψ₀ = ϑ₃G(−q) + 2qψ(q²)H(q⁴), B₀(q; q) = f₁ + 2ψ₁ = ϑ₃H(−q) + 2ψ(q²)G(q⁴); (3) B₀(q^m; q) = P_mB₀(1) + Q_mB₀(q) with P_m, Q_m ∈ ℤ[q^{±1}] by the stated recursion, and 𝓑(q^m; q) = q^{−m}B₀(q^{1−m}; q)/2.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v282 Lemma P393

- **Lean:** `MockTheta.N77.n77_u7_P393` (parts `n77_u7_P393_eta`, `n77_u5_P393_1`, `n77_u5_P393_2`); `lean/MockTheta/N77U7Eta.lean`, `N77U5Cusp.lean`, `N77U5Nu.lean`; status proved.
- **Statement:** the η-quotient forms of W_{1,1}, W_{1,2}, W_{3,1}, W_{3,2}, T_{1,1}, T_{3,1} with non-vanishing thetas; (1) the eight functions are holomorphic on ℍ and vanish at every cusp with invariant order ≥ 1/40; (2) on Γ = Γ₁(20) ∩ Γ₀(160) they transform with a common weight-3/2 multiplier ν_s, ν_s(γ) = (40c/d)e^{2πis²bd/40} for c, d > 0 and ν_s(T^b) = e^{2πis²b/40}.
- **Scope:** the whole lemma. For γ ∈ Γ with c < 0 or d < 0 the text gives no formula; Lean proves the existence of a common ν_s(γ) with ν_s(γ)⁴⁰ = 1, which is all Theorem 324's valence argument needs.
- **Verdict:** matches.

## v282 Lemma P394

- **Lean:** `MockTheta.N77.n77_u2_lemmaP394`; `lean/MockTheta/N77U2P394.lean`; status proved.
- **Statement:** for 10° ≤ ε ≤ 90°, x = re^{iε}, |w| ≤ 1: |f(w; e^{2πix})| ≤ e^{V(ε)}(1 + √5/(2√(r sin ε))); for 90° ≤ ε ≤ 170° the same with V(180° − ε).
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v282 Theorem 324

- **Lean:** `MockTheta.N77.n77_u4_thm324`; `lean/MockTheta/N77U4T324.lean`; status proved.
- **Statement:** for 0 < |q| < 1 the two unary-theta closed forms of f₀ + 2ψ₀ and f₁ + 2ψ₁ and the two Bajpai bridge identities.
- **Scope:** the whole theorem, proved without modular forms (via the bilateral decomposition of Lemma P392 and Theorem 323), a different route from the text's Sturm-bound argument; the statement is the text's.
- **Verdict:** matches.

## v282 Theorem 325

- **Lean:** `MockTheta.N77.n77_u2_theorem325`; `lean/MockTheta/N77U2T325w.lean`; status proved.
- **Statement:** (1) for a ∈ (0, 1), 10° ≤ ε < 90°, along x = re^{iε}: 𝓑 = T_grow(1 + O(r)) and 2πr log|𝓑| → r_g if r_g > 0; T_ker and r_k if r_k > 0; limsup ≤ 0 otherwise; on arg x = 180° − ε the same with 1 − a and conjugates; (2) r_g(a, ε) ≥ min(v₃cos ε − (π²/3)sin ε, (π²/60)sin ε) > 0 on [½, 1) × [10°, 17°], and r_g(1 − a, ε) > 0 for 0 < a ≤ ½.
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v282 Corollary 150

- **Lean:** `MockTheta.N77.n77_u8_cor150`; `lean/MockTheta/N77U8C150.lean`; status proved.
- **Statement:** (1) for every a ∈ (0, 1), 𝓑(e^{2πia}; q) is not q^α times a weakly holomorphic modular form (any weight, finite-index subgroup, unitary multiplier); (2) nor q^α times the specialisation ζ = a of a weak Jacobi form, and neither 𝓑(e^{2πiζ}; q) nor B₀(e^{2πiζ}; q) is a weak Jacobi form; (3) 𝓑(−1; q) = ψ₁* − ½f₁* is not q^α times a weakly holomorphic modular form, and its ray growth rate on 10° ≤ ε ≤ 17° is v₃cos ε − (π²/3)sin ε > 0.
- **Scope:** the whole corollary, with weakly holomorphic modular forms and weak Jacobi forms defined in Lean. An earlier part (`n77_u2_cor150`) covers only expansions at the cusp 0 and is superseded.
- **Verdict:** matches.

## v282 Corollary 151

- **Lean:** `MockTheta.N77.n77_u6_cor151` (and `n77_u1_cor151`); `lean/MockTheta/N77U6C151.lean`, `N77U1C151.lean`; status partial.
- **Statement:** k ≥ 1, gcd(h, 2k) = 1, ζ = e^{2πih/(2k)}: if |z| ≥ 1, or k = 1 and |z| > ½, then f(z; q) − B₀(z; q) → −(2ζ/z)Σ_{n<k}(ζ/z)ⁿζ^{n(n+1)/2}(−ζ; ζ)_n as q = ζe^{−t}, t → 0⁺; at ζ = −1, z = i/10 there is no radial limit.
- **Scope:** the original statement had no condition on z and is false (the counterexample at z = i/10). Gemini corrected the text on 27 Dec (`f6401225`) by adding |z| ≥ 1, and Lean proves the corrected statement completely, plus the case ζ = −1, |z| > ½. The status "partial" refers to the original text; against the corrected text the corollary is whole, and the Lean session may want to update the status.
- **Verdict:** matches the corrected statement (whole); the original statement was false.
- **Re-review (27 Dec 2026, `509547d9` … `a4fc97d3`):** status now proved: `n77_u6_cor151` is the corrected statement (|z| ≥ 1; ζ = −1, |z| > ½) with the counterexample at z = i/10. Matches; whole.

## v283 Lemma P395

- **Lean:** `MockTheta.N77.n77_v2_p395` (parts `n77_v1_p395_one`, `n77_v2_p395_two`; Andrews's identities `n77_v1_andrews_phi0`, `n77_v1_andrews_phi1`); status proved.
- **Statement:** (1) for 0 < |q| < 1, the double sums for ψ(q)φ₀(−q) and ψ(q)φ₁(−q), with Andrews's (6.4) and the corrected (6.8) (factor q, 1 − q^{2n+1}) at +q; (2) for every N, as real s → 0⁺, 2e^{s/120}φ₀(−e^{−s}) = Σ_{m<N} b_{0,m}s^m + O(s^N) and −2e^{49s/120}φ₁(−e^{−s}) = Σ_{m<N} b_{1,m}s^m + O(s^N).
- **Scope:** the whole lemma. Lean proves the corrected (6.8) as stated in the text; my check found that the form recorded as printed in errata item 23 is false as an identity.
- **Verdict:** matches.
- **Re-review (27 Dec 2026, `3f56b3f5` … `eb4fde4b`):** new part `n77_w1_p395_two_direct`: (2) by the text's route: square completion, 2D Euler–Maclaurin with the corner-pair cancellation, the Gaussian even part, and the 1D formula for ψ. No transformation laws. Same statement; matches.

## v283 Lemma P396

- **Lean:** `MockTheta.N77.n77_v2_p396` (parts (1), (2), (3)); `lean/MockTheta/N77V2P396.lean`, `N77V2Rot.lean`; status proved.
- **Statement:** (1) the Gaussian form of B_j on Re t > 0 and the rotated integral B̃_j, holomorphic on ℂ ∖ (−∞, 0] and equal to B_j on Re t > 0; (2) K_j^{(2m)}(0)/m!·(5/3)^m = 2^m b_{j,m}; (3) for every θ₀ ∈ (0, π), |B̃_j(t) − Σ_{m<N} 2^m b_{j,m}t^m| ≤ M_δ N!(20|t|/(3r²))^N on |arg t| ≤ θ₀, with δ, r as in the text.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v283 Lemma P397

- **Lean:** `MockTheta.N77.n77_v3_p397`; `lean/MockTheta/N77V3P397.lean`; status proved.
- **Statement:** M₁ = 2iq^{11/60}PJ(1/b) and M₀ = 2iq^{29/60}PJ(b + 1/b) are holomorphic on S_D = {0 < |t| ≤ t₁, −162° ≤ arg t ≤ 48°}, agree with the v24 kernel integrals above the axis, and satisfy |M_j(t) − Σ_{k<K} μ_{j,k}tᵏ| ≤ A·K!(B|t|)ᴷ on S_D for all K.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v283 Lemma P398

- **Lean:** `MockTheta.N77.n77_v1_p398` (parts (1)–(3)); status proved.
- **Statement:** (1) M(t) = (π/t)^{1/2}A₁M(π²/t) on Re t > 0; (2) the φ/ψ representation of M₀, M₁ on Re t > 0; (3) M₀ − 2e^{t/60}φ₀(−e^{−2t}) and M₁ + 2e^{49t/60}φ₁(−e^{−2t}) are O(t^{−1/2}e^{−11π²/(60t)}) as real t → 0⁺.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v283 Theorem 326

- **Lean:** `MockTheta.N77.n77_v2_t326` (with `n77_v1_t326_re` on Re t > 0, including the J-forms, and `n77_v3_t326_of`); `lean/MockTheta/N77V2T326.lean`, `N77V1T326.lean`, `N77V3T326.lean`; status partial.
- **Statement:** M₀ = B₀ and M₁ = B₁ for every x with Re x > 0 or Im x > 0, i.e. on −180° < arg t < 90°, with M_j the cut-plane kernel integrals and B_j the continued Mordell integrals of Lemma P396 (1); on Re t > 0 also the two closed forms of J(1/b), J(b + 1/b).
- **Scope:** the text claims M_j = B_j on all of ℂ ∖ (−∞, 0], with M_j continued by v16 Lemma Φ and v35 §1. Lean proves it on −180° < arg t < 90°, which contains Re t > 0, S_D and the unit-circle ray t = −i|t|, the cases the text singles out. The sector 90° ≤ arg t < 180° is missing because Lean has M_j only for Re x > 0 or Im x > 0. Once that continuation exists, it follows by the identity theorem, as in the text's last sentence. The proof is the text's: the asymptotic series agree, and the sector has opening greater than 180°.
- **Verdict:** matches on the proved range; in part.
- **Re-review (27 Dec 2026, `a4fc97d3` … `3f56b3f5`):** status proved: the text's range was corrected (commit `2848a4dc`) to −180° < arg t < 90°, which is exactly `n77_v2_t326`, so the statement is whole. My scope remark above was wrong: the missing sector 90° < arg t < 180° was not a matter of a missing definition. There the identity is false, because B_j is not single-valued around t = 0 (the Lean session found this). The Lean proof goes through `N21.n21_thm17`, i.e. Zwegers' laws, and the identity theorem, not through the text's maximum-modulus argument, so that last step of the direct proof is not formalised; Lemmas P395–P398 are. Matches the corrected statement; whole.
- **Re-review (27 Dec 2026, `3f56b3f5` … `eb4fde4b`):** new part `n77_w1_t326_direct`: the same statement (−180° < arg t < 90°), proved by the text's route. The ingredients are the direct P395 (2), μ_{j,m} = 2^m b_{j,m}, Watson uniqueness on S_D, and the identity theorem (`n77_w1_t326_of`). A transitive dependency scan (in the file's header) excludes `N21.n21_thm17`, `n21_Mk_eq`, `n21_M_eq` and Zwegers' laws (`N19.n19_thm16`, `n19_hyp1617(f)`, `N21.n21_p306`). So the last step of v283's direct proof is now formalised too, which answers the caveat in my previous re-review. Matches; whole.

## v283 Corollary 152

- **Lean:** `MockTheta.N77.n77_v2_c152` (parts `n77_v1_c152_one`, `n77_v2_c152_two`, `n77_v2_c152_three`); status proved.
- **Statement:** (1) for Im x > 0 the four laws of v24 Theorem 16 with M_j replaced by the Mordell integrals, and the two (Q2) laws of χ₀, χ₁ with √(135t/π)L; (2) −2e^{−11t/60}𝓕(1; t) = Σ_m 2^m b_{1,m}t^m coefficientwise; (3) M_j = B_j on t = −i|t|.
- **Scope:** the whole corollary. My check verified (2) to t⁸ and the χ laws numerically.
- **Verdict:** matches.
- **Re-review (27 Dec 2026, `3f56b3f5` … `eb4fde4b`):** new part `n77_w1_c152_one_direct`: (1) from the direct Theorem 326 (`n77_w1_Mk_eq` in place of `N21.n21_Mk_eq`). The fifth-order laws thereby have a formal proof that avoids Zwegers' method. Matches.

## v284 Lemma P399

- **Lean:** `MockTheta.N77.n77_aa2_P399` (parts `n77_aa1_P399a`, `n77_aa2_P399b`); `lean/MockTheta/N77AA1P399a.lean`, `N77AA2P399b.lean`; status proved.
- **Statement:** (a) For odd m, ζ^m = 1, t > 0, |z| = 1 and z^m = e^{2πiα}: every f_r (r < m) is holomorphic on the strip |Im x| < π/T, and f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n with n = jm + r for every j ∈ ℤ. The negative-n terms are z^{−1−k}q^{k²+k}/(2(−q; q)_k), and B(z; q) = F(z; q) + f₁(z; q)/(2z) is the bilateral sum Σ_j Σ_{r<m} f_r(j). (b) For ζ primitive and 0 ≤ y₁ < π, the amplitude 𝔞_r is holomorphic on |Im X| < π and equals v231's amplitude for Re X ≥ 0. There are t₀ and C with f_r(x) = e^{V_α(X)/T}𝔞_r(X)(1 + η_r), |η_r| ≤ Ct and |𝔞_r(X)| ≤ Ce^{2max(−s, 0)}, uniformly in |z| = 1, real α, r < m and |Im X| ≤ y₁.
- **Scope:** the whole lemma, in the text's form.
- **Verdict:** matches.

## v284 Lemma P400

- **Lean:** `MockTheta.N77.n77_ak1_P400` (whole; parts `n77_aa1_P400a` (a), `n77_aa1_P400b` (b)); `lean/MockTheta/N77AK1Whole.lean`, `N77AA1P400a.lean`, `N77AA1P400b.lean`; status proved.
- **Statement:** (a) is the three-integral summation formula under the text's hypotheses (f holomorphic near the closed strip |Im x| ≤ η, |f| ≤ C/(1 + (Re x)²)). Lean allows η₀ anywhere in [−η, η], where the text has [−η₋, η₊]; that is stronger, and harmless because the middle line can be moved freely. (b) gives the formula for ∂²_s Re V_α and the bound −(3/2 − √3/3) < −3/4 on ℝ × [−2π/3, 2π/3]. It also gives, for |α| ≤ ½, a critical point X*(α) with |Im X*| ≤ 2π/3, Re V_α(X*) = Φ*(|α|) and the quadratic bound Φ*(|α|) − (3/8)(s − s*)² along y = y*(α), plus the values X*(±½) = ±2πi/3 and V_{±½}(X*(±½)) = −π²/3 ± iCl₂(π/3).
- **Scope:** the whole lemma (the whole-lemma declaration was added in `N77AK1Whole.lean`). Lean does not state the uniqueness of the saddle in 𝕊_full, which the text asserts in passing; Theorem 327 uses only the bound along y = y*(α).
- **Verdict:** matches (status updated from partial, 29 Dec 2026).

## v285 Lemma P401

- **Lean:** `MockTheta.N77.n77_ab2_P401` (parts `n77_ab1_P401a`, `n77_ab2_P401b`); `lean/MockTheta/N77AB1P401.lean`, `N77AB2P401b.lean`; status proved.
- **Statement:** (1) The real-axis bound (Re Φ₋₁ + s Im Φ₋₁)/(1 + s²) ≤ K, with K < 0.053 < π²/180. Here K (`n77_ab1_K`) is the text's closed constant. The tail bound ≤ −u²/4 holds for |u| ≥ 2π + 2Λ, |s| ≤ Λ. (2) At the saddle: Φ(−iL) = −π²/20, Φ′(−iL) = 0, Φ″(−iL) = −√5/(2φ) < 0. Lean takes the continuation of Li₂ to ℂ ∖ [1, ∞), which agrees with the series on (−π, π). For |σ| ≤ 1, the bounds on all five pieces of Γ are the text's: −A₀ − v²/5 on the bottom segment, −A₀ − ¼ on the vertical sides and on π/2 ≤ |u| ≤ π, and −A₀ − u²/4 for |u| ≥ π.
- **Scope:** the whole lemma.
- **Verdict:** matches. My numerical check of v285 found the true supremum in (1) to be 0.0383.

## v285 Lemma P402

- **Lean:** `MockTheta.N77.n77_ab2_P402`; `lean/MockTheta/N77AB2P402.lean`; status proved.
- **Statement:** for every M ≥ 1, uniformly for u in R (and for v − iL near +iL with the other sign), |σ| ≤ 1 and t > 0: the product is non-zero, with the lower bounds 1/6 and 1 − φ⁻¹ > 1/3 for the factors. The reciprocal of the infinite product equals exp(Li₂(∓e^{iu})/(2τ′) − Σ_{r<M} (−1)^r B_{r+1}(¼)/(r + 1)!·(2τ′)^r Li_{1−r}(∓e^{iu}) + R), with |R| ≤ C|τ′|^M and τ′ = t(1 + iσ).
- **Scope:** the whole lemma (shifted Euler–Maclaurin with offset ¼, both signs).
- **Verdict:** matches.

## v285 Lemma P403

- **Lean:** `MockTheta.N77.n77_ab1_P403` (parts `n77_ab1_P403a`, `n77_ab1_P403b`, `n77_ab1_P403c`); `lean/MockTheta/N77AB1P403a.lean`, `N77AB1P403b.lean`; status proved.
- **Statement:** (1) The flipped dissection G(−1; ie^{−τ}) = ½[−zG_z + G_{z³} + zG_{−z} + G_{−z³}] and its conjugate at −i. For every J, the expansions on 0 ≤ σ ≤ √15 and on −√15 ≤ σ ≤ 0, with the flipped coefficients d^±, a remainder O(|τ|^J) and an error O(t^{−C}e^{0.00875/t}). (2) The dissections at orders 6 and 3, with the bounds Ct^{−C}e^{V/(36t)} at order 6 and Ct^{−C}e^{0.006/t} at order 3. (3) On the rest of the circle (away from 0, π and ±π/2 by √224·t and √15·t), |G(−1; e^{−t+iθ})| ≤ exp(π²/(180t) + Ct^{−1/2}log(1/t)).
- **Scope:** the whole lemma. The error exponent 0.00875 in (1) is an explicit value of the text's "exponentially smaller" term.
- **Verdict:** matches.

## v285 Theorem 328

- **Lean:** `MockTheta.N77.n77_ag3_T328` (whole; parts `n77_ag3_T328a` (1), `n77_ab1_T328b` (2)); `lean/MockTheta/N77AG3T328.lean`, `N77AB1P401.lean`; status proved.
- **Statement:** (1) for every J there is a C with g₋₁(τ) = (2/√5)^{1/2}e^{−π²/(20τ)}(Σ_{j<J} α_j(−τ)^j + ε), |ε| ≤ Ct^J, for τ = t(1 + iσ), 0 < t ≤ 1/20, |σ| ≤ 1 (α_j = `V213.alphaN`, the Galois-conjugate coefficients). Since |τ| ≤ √2·t there, Ct^J is the text's C_J|τ|^J. (2) for every Λ there is a C with |g₋₁(τ)| ≤ C t^{−2} e^{0.053/t} for 0 < t ≤ ½ and |σ| ≤ Λ.
- **Scope:** the whole theorem; t₀ = 1/20 is an explicit value of the text's t₀, and t^{−2} of its t^{−C}.
- **Verdict:** matches (status updated from partial, 29 Dec 2026). Part (1) agrees with my numerical check of v285 to O(|τ|⁶).

## v285 Observation M116

- **Lean:** `MockTheta.N77.n77_ab1_M116`; `lean/MockTheta/N77AB1M116.lean`; status proved (kernel computation of g(n) for n ≤ 10 001).
- **Statement:** for n ≤ 10 000, g(n)g(n + 1) > 0 exactly when n = ⌊s_m + Δ_g⌋ with 4 ≤ m ≤ 32. These are the 29 listed numbers. The floor differs from ⌊s_m⌋ exactly for m ∈ {5, 12, 14, 16, 20, 28, 29}; ⌊s₃ + Δ_g⌋ = 66, and g(66), g(67), g(68) = 3, 0, −5.
- **Scope:** the observation as stated (verified for n < 10 000). Lean covers all n ≤ 10 000, including n < 70, where no other same-sign pair occurs.
- **Verdict:** matches; it agrees with my independent computation in the v285 check.

## v286 Lemma P404

- **Lean:** `MockTheta.N77.n77_ac1_lemmaP404` (parts `n77_ac1_A_B_eq`, `n77_ac1_lemmaP404_two`); `lean/MockTheta/N77AC1P404.lean`, `N77AC1T330.lean`; status proved.
- **Statement:** (1) A(N) = q^{N²} and B(N) = q^{N²+N} over every commutative ring. (2) For 0 < |q| < 1, the limiting Bailey lemma relative to a = 1 and a = q, under the text's summability hypotheses.
- **Scope:** the whole lemma; q ≠ 0 is added in (2), where q = 0 is trivial.
- **Verdict:** matches.

## v286 Lemma P405

- **Lean:** `MockTheta.N77.n77_ac3_lemmaP405` (whole; (c) as `n77_ac3_lemmaP405_c`, earlier parts `n77_ac1_lemmaP405_a`, `n77_ac2_lemmaP405_b`, `n77_ac2_lemmaP405_c_one`); `lean/MockTheta/N77AC3E951.lean`, `N77AC1P405.lean`, `N77AC2P405b.lean`, `N77AC2P405c.lean`; status proved.
- **Statement:** for 0 < |Q| < 1, w ≠ 0, wQ^k ≠ 1 and (Q/w)Q^k ≠ 1: (a) on |Q| < |w| < 1, g₃,₃(w; Q) = g₃,₁(w; Q) = g₃,₃(Q/w; Q). (b) g₃,₃(w⁻¹; Q⁻¹) = ψ₁(w; Q), with both series. (c) g₃,₁ − g₃,₂ at (w⁻¹, Q⁻¹) equals w/((w; Q)∞(Q/w; Q)∞), and g₃,₁(w⁻¹; Q⁻¹) = ψ₁(w; Q) + w/((w; Q)∞(Q/w; Q)∞)·Σ(−1)ⁿw²ⁿQ^{n(n−1)/2}. Entry 9.5.1 (BFR (3.2)) is now proved (`n77_ac3_E951`), so the second identity of (c) is unconditional.
- **Scope:** the meromorphic continuation in (a) is not formalised. The excluded points are the text's "w ∉ Q^ℤ".
- **Verdict:** matches (status updated from partial, 29 Dec 2026).

## v286 Theorem 330

- **Lean:** `MockTheta.N77.n77_ac1_thm330` (parts `n77_ac1_thm330_a`, `n77_ac1_thm330_b`); `lean/MockTheta/N77AC1T330.lean`, `N77AC1T330W.lean`; status proved.
- **Statement:** for 0 < |q| < 1, the defining series of χ₀ and χ₁ at 1/q converge to 2 − A(q) and −qB(q). For |q| < 1, the series of f converges to f⋆(q), so f⋆ = f.
- **Scope:** the whole theorem. Part (b) goes through the Rogers–Fine identity at α = 0, as in the text.
- **Verdict:** matches. (The 1/q formulas are also in Hikami 2005, (3.3)–(3.4), per L19.)

## v286 Theorem 331

- **Lean:** `MockTheta.N77.n77_ac3_theorem331` (whole; (1) as `n77_ac3_theorem331_one`; earlier `n77_ac2_theorem331_two` and the conditional forms); `lean/MockTheta/N77AC3E951.lean`, `N77AC2T331.lean`; status proved.
- **Statement:** for 0 < |q| < 1: (1) the series of ω converges at 1/q, and ω(1/q) = Σq^{2n+2}/(q; q²)²_{n+1} = −qW(q) + q(q; q²)∞⁻²Σ(−1)ⁿq^{n(n+1)}. (2) ω⋆ = ω inside; the series of ω⋆ converges at 1/q, and ω⋆(1/q) = −qΣ(−1)ⁿq^{n²+n}/(q; q²)_{n+1} = −qW(q).
- **Scope:** the whole theorem, unconditional now that Entry 9.5.1 is proved (`n77_ac3_E951`). W is `N73.n73a_W`, the v54 W with the sign sgn(3n + 1).
- **Verdict:** matches (status updated from partial, 29 Dec 2026).

## v286 Theorem 332

- **Lean:** `MockTheta.N77.n77_ajl_theorem332` (whole, unconditional); conditional forms `n77_ac2_theorem332_given` (Andrews–Garvan), `n77_aja_theorem332` (Watson's relations for χ₀, χ₁), `n77_ajf_theorem332` (theta identities TI0, TI1); parts `n77_ac2_theorem332_one`, `_two`, `_three`, `_four_out`; `lean/MockTheta/N77AJLWhole.lean`, `N77AJAAG.lean`, `N77AJFWatson.lean`, `N77AC2T332a.lean`, `N77AC2T332b.lean`, `N77AC2T332c.lean`; status proved.
- **Statement:** for 0 < |q| < 1: (1) h₁ = h₄ = Φ and h₂ = h₃ = Ψ inside. (2) h̃₁ + h̃₄ = −A and h̃₂ + h̃₃ = −qB, with h̃_a = q⁻¹ψ₁(q^a; q⁵). (3) J₀ and q⁻¹J₁ are the quintuple-product quotients, and J₀(1/q) = J₁(1/q) = 0. (4) χ₀⋆ = χ₀ and χ₁⋆ = χ₁ inside; χ₀⋆(1/q) = 2 − (3/2)A(q) and χ₁⋆(1/q) = −(3/2)qB(q).
- **Scope:** the whole theorem without hypotheses. The input for (4) inside, Watson's relations χ₀ = 2F₀ − φ₀(−q), χ₁ = 2F₁ + φ₁(−q)/q, is proved in Lean following the proof of `chi_master_identity` of the Ramanujan Lost Notebook Lean 4 project (Apache 2.0), as the scope says. The chain of conditional versions (Andrews–Garvan identities → Watson's relations → theta identities) shows the reduction step by step. The quintuple product is `QSeries.Analytic.Quintuple.hasSum_quintuple_an`.
- **Verdict:** matches (status updated from partial, 29 Dec 2026).

## v286 Corollary 155

- **Lean:** `MockTheta.N77.n77_ajl_cor155` (whole, unconditional), `n77_ajl_cor155_in` (inside); conditional forms `n77_ac2_cor155_given`, `n77_aja_cor155`, `n77_ajf_cor155` (and their `_in`); outside `n77_ac2_cor155_out`; `lean/MockTheta/N77AJLWhole.lean`, `N77AJAAG.lean`, `N77AJFWatson.lean`, `N77AC2C155.lean`; status proved.
- **Statement:** (outside) For 0 < |q| < 1, the ten representations at 1/q take the values of the third column, with q in the role of Q. I compared all ten with the table and with v53 Theorem 35: F₀ ↦ 1 − ½A, F₁ ↦ −½qB, φ₀(−q) ↦ ½A, φ₁(−q) ↦ −½B, ψ₀ ↦ −½A(q²), ψ₁ ↦ −½qB(q²), f₀ ↦ A(q²) and f₁ ↦ qB(q²); χ₀⋆(1/q) = 2 − (3/2)A, χ₁⋆(1/q) = −(3/2)qB. The Euler series 𝓔₁₀^±(a) converge at q and at 1/q. (inside) M⋆ = M for all ten.
- **Scope:** the whole corollary without hypotheses (Watson's relations for χ₀, χ₁ proved, as in Theorem 332).
- **Verdict:** matches (status updated from partial, 29 Dec 2026).

## v232 Theorem 243

- **Lean:** `MockTheta.N77.n77_ag1_T243`; `lean/MockTheta/N77AG1T243.lean`; status proved.
- **Statement:** with J = J(n) = ⌊√n/2⌋ (`n71_f_J`), for large n, |OE(n) − M_J(n) − (−1)ⁿW_J(n) − F₄(n)| ≤ K·n^{−5/4}e^{√(Vn)/2}. Here M_J(n) = (2/√5)^{1/2}Σ_{j<J} α_jB_j(A₀, n) (`V210.MJn`), W_J(n) = Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_jB_j(A₁, n)] and F₄(n) = 2Re{i^{−n}[ia₊B₀(iV/8, n) + a₋B₀(−iV/8, n)]} (`n77_ag1_F4`). The B_j in `MJn` are the circle integrals of Theorem 221, which equal the Bessel series by `z7_Bj_eq_bess` (Z7P194). In F₄, `n48_dp227 0` = i·a₊ and `n48_dm227 0` = a₋ (`n48_C77`).
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v232 Corollary 97

- **Lean:** `MockTheta.N77.n77_ag1_C97` (whole; parts `n77_ag1_C97a`, `n77_ag1_C97b`, `n77_ag1_C97c`); `lean/MockTheta/N77AG1C97a.lean`, `N77AG1C97b.lean`, `N77AG1C97c.lean`; status proved.
- **Statement:** (a) F₄(n) = K₄n^{−3/4}e^w[a₊cos(w + 5π/8 − πn/2) + a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w), with w = √(Vn)/2 and K₄ = V^{1/4}/(2^{3/4}√π) (= (2V)^{1/4}/(2√π), the text's form). (b) OE(n) = M_J(n) + (−1)ⁿW_J(n) + O(n^{−3/4}e^{(√V/2)√n}), and the limsup of the scaled error is V^{1/4}/√(2π), stated as an upper bound plus "infinitely often within ε". (c) |M(n) − M_{J(n)}(n)| ≤ Ce^{0.3√n}, with the full M = `n76_fM` (Σ′ aP_j·Bessel), so Theorem 243 and (b) hold with M(n).
- **Scope:** the whole corollary.
- **Verdict:** matches.

## v284 Theorem 327

- **Lean:** `MockTheta.N77.n77_aa3_T327` (whole; parts `n77_aa3_T327a`, `n77_aa3_T327b`); `lean/MockTheta/N77AA3T327.lean`; status proved.
- **Statement:** (a) generic case |α| < ½: m odd, ζ primitive, |z| = 1, z^m = e^{2πiα}, w the root of w² + w = e^{−2πiα} with |w| < 1, X* = −log w, y = e^{−X*/m}, β = (1 + 2w)/(1 + w), T = m²t: B(z; ζe^{−t}) = (2π/(Tβ))^{1/2}e^{V_α(X*)/T}(𝔤(y)A(h/m; z) + O(t)), Re V_α(X*) = Φ*(|α|), and the modulus law when 𝔤(y)A ≠ 0. (b) antipodal case z^m = −1: the two-saddle formula with phases ±(Cl₂(π/3)/T + π/12), and at m = 1 the law ψ₁* − f₁*/2 = 2(π/(t√3))^{1/2}e^{−π²/(3t)}(cos(Cl₂(π/3)/t − 5π/12) + O(t)).
- **Scope:** the whole theorem.
- **Verdict:** matches.

## v284 Corollary 153

- **Lean:** `MockTheta.N77.n77_aa3_C153` (whole; parts `n77_aa3_C153a`, `n77_aa3_C153b`); `lean/MockTheta/N77AA3C153.lean`, `N77AA3C153a.lean`, `N77AA3C153b.lean`; status proved.
- **Statement:** (a) for m odd and a₀ < |α| ≤ ½: t ↦ f₁(z; ζe^{−t}) is C^∞ on [0, t₀], its derivatives are the termwise ones (absolutely convergent), Φ*(|α|) < 0, B = O(t^{−1/2}e^{Φ*(|α|)/(m²t)}), and F has the all-orders expansion −(1/(2z))Σ_{k<K}… + O(t^K). (b) at (m, h, z) = (3, 1, e^{iπ/3}): A₊ = 0, A₋ = −ω⁵ + ω³ − ω² + 1 ≠ 0 (ω = e^{iπ/9}) and the modulus law with e^{−π²/(27t)}; symmetrically at (3, 2, e^{−iπ/3}).
- **Scope:** the whole corollary.
- **Verdict:** matches.

## v284 Observation M115

- **Lean:** `MockTheta.N77.n77_ah1_M115`; `lean/MockTheta/N77AH1M115.lean`; status proved.
- **Statement:** for odd 1 ≤ m ≤ 25, every primitive ζ = e^{2πih/m} and every z with z^m = −1: A₊(h/m; z) = 0 only at (3, e^{2πi/3}, e^{iπ/3}), A₋ = 0 only at (3, e^{4πi/3}, e^{−iπ/3}), they do vanish there, and A₊, A₋ never vanish together.
- **Scope:** the observation as stated (exact, over the cyclotomic fields).
- **Verdict:** matches.

## v285 Theorem 329

- **Lean:** `MockTheta.N77.n77_ag1_T329` (both displays); `n77_ab3_T329` (first display only); `lean/MockTheta/N77AG1T329.lean`, `N77AB3T329.lean`; status proved.
- **Statement:** with J = ⌊√n/2⌋, g(n) = (−1)ⁿW̃_J(n) + F̃₄(n) + O(n^{−5/4}e^{√(Vn)/2}), W̃_J(n) = Re[(1 − i)(2/√3)^{1/2}Σ_{j<J} β_jB_j(A₁, n)] (`n77_ab3_W`), F̃₄(n) = 2Re{i^{−n}[−ia₊B₀(iV/8, n) + a₋B₀(−iV/8, n)]} (`n77_ab3_F4`: (−i)ⁿ·(−`n48_dp227 0`) = i^{−n}·(−ia₊)); and F̃₄(n) = K₄n^{−3/4}e^w[a₊cos(w − 3π/8 − πn/2) + a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w).
- **Scope:** the whole theorem. The text's (1 + O(n^{−1/2})) on the leading form is written as an additive O(n^{−5/4}e^w), which is the same.
- **Verdict:** matches.

## v285 Corollary 154

- **Lean:** `MockTheta.N77.n77_ag2_C154` (whole; parts `n77_ag1_C154a`, `n77_ag2_C154b`); `lean/MockTheta/N77AG1T329.lean`, `N77AG2C154b.lean`, `N77AG2Two.lean`, `N77AG2Sign.lean`; status proved.
- **Statement:** (1) g(n) = (−1)ⁿW̃_{J(n)}(n) + O(n^{−3/4}e^{(√V/2)√n}), and the limsup of the scaled error is V^{1/4}/√(2π). (2) With C₀ = (V/(6π²))^{1/4}, κ_g = 17√(3V)/432 − 3/(16√V) (`n77_ab2_kappa`) and Δ_g = 17√3/216 − 3/(8V) (`n77_ab2_Delta`, = 2κ_g/√V): the two-term law with the bracket (1 + κ_g/√n)sin(√(Vn) + 3π/8) − (κ_g/√n)cos(√(Vn) + 3π/8) + O(1/n) (`n77_ag2_br`) and its phase form; g(n)g(n + 1) < 0 on a set of density 1; the sign changes of (−1)ⁿg(n) at s_m + Δ_g + O(1/m) (`n77_ag2_D`); among three consecutive m one has dist(s_m + Δ_g, ℤ) > 0.11, and then g(n)g(n + 1) > 0 at n = ⌊s_m + Δ_g⌋ for large m.
- **Scope:** the whole corollary. The text uses C₀ without restating it; I checked that (V/(6π²))^{1/4} = 0.36182… is the amplitude of the j = 0 term of W̃, √2·(2/√3)^{1/2}|A₁|^{1/2}(2π|ξ|)^{−1/2} with |A₁| = V/2, |ξ| = √(2Vn).
- **Verdict:** matches.

## v287 Lemma P406

- **Lean:** `MockTheta.N77.n77_ac2_lemmaP406` (whole; parts `n77_ac2_lemmaP406_one`, `_two`, `_three`); `lean/MockTheta/N77AC2P406a.lean`, `N77AC2P406b.lean`, `N77AC2P406c.lean`; status proved.
- **Statement:** for a prime p ≥ 5 and 1 ≤ j ≤ ℓ_p: (1) every m with p ∤ m has a unique pair (k, ε) with m ≡ 6εk (mod p), χ_j(m) = ε(−1)^k(12/p)(12/m) if j = k and 0 otherwise, and χ_j(m) = 0 when gcd(m, 6p) > 1. (Lean states the formula for all m prime to p; for 2 | m or 3 | m both sides are 0, so this contains the text's gcd(m, 6p) = 1.) (2) χ̂_j(m) = Σ_k M_{jk}χ_k(m), with χ̂ = `oddCharHat (12p)`, equal to the text's sine transform (`oddCharHat_eq_sin`). (3) h(−1/z) = (−iz)^{3/2}Mh(z) = −(−iz)^{3/2}ρ_p h(z), ρ_p² = M² = I.
- **Scope:** the whole lemma. M² = I is proved from the involution χ̂̂ = χ and (1), (2), instead of the linear independence of the h_j; the result is the same.
- **Verdict:** matches.

## v287 Lemma P407

- **Lean:** `MockTheta.N77.n77_ac2_lemmaP407`; `lean/MockTheta/N77AC2P407.lean`; status proved.
- **Statement:** D(N) = 1, C₁(N) = 1, C₂(N) = q^N, C₀(N) = q^N for all N ≥ 0, over every commutative ring (Gaussian binomials, 0 outside the range).
- **Scope:** the whole lemma. The proof uses q-Pascal recurrences that need no q⁻¹, so v286 Lemma P404 is not used (the text's label cites it).
- **Verdict:** matches.

## v287 Theorem 333

- **Lean:** `MockTheta.N77.n77_ai3_theorem333` (whole, unconditional; parts `n77_ac2_theorem333_one` (1), `n77_ai3_theorem333_two` (2)); earlier `n77_ai1_theorem333` (with the upper-half-plane laws as hypotheses) and `n77_ac2_theorem333_two` (below the axis only); `lean/MockTheta/N77AI3T333.lean`, `N77AC2T333.lean`, `N77AI1T333.lean`, `N77AC2C156.lean`; status proved.
- **Statement:** (1) for every prime p ≥ 5 and Im τ < 0: Ψ^{(p)} solves G(τ) = c(τ)ρ_pG(−1/τ) + N^{(p)}(τ), equals the Eichler integral, every solution of the law on the lower half-plane equals it, and Ψ_j = Q^{Δ(p,j)}Φ_j(Q). (2) orders 7 and 11: the upper-half-plane laws for V^{(7)} = (−q^{−1/168}𝓕₀, −q^{−25/168}𝓕₁, −q^{−121/168}q𝓕₂) and V^{(11)} = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3}) are proved, the glued function satisfies the law on ℂ ∖ ℝ, and G^{(7)}, G^{(11)} are the stated Q-series vectors; order 5 recovers v53 Theorem 35 (i).
- **Scope:** the whole theorem. The upper-half-plane laws, which the text takes from the literature, are proved here (`n77_ai3`), so (2) is stronger than labelled. N^{(p)} is along the ray from 0 through −τ; c(τ) = e^{πi/4}τ^{−1/2}, principal roots. The uniqueness in (1) needs no growth hypothesis, because the law maps the lower half-plane to itself.
- **Verdict:** matches.

## v287 Theorem 334

- **Lean:** `MockTheta.N77.n77_ac2_theorem334`; `lean/MockTheta/N77AC2T334.lean`; status proved.
- **Statement:** for 0 < |q| < 1 the defining series of 𝓕₀, 𝓕₁, 𝓕₂ converge at 1/q, and 𝓕₀(1/q) = −Φ₁^{(7)}(q), 𝓕₁(1/q) = −Φ₂^{(7)}(q), 𝓕₂(1/q) = −qΦ₃^{(7)}(q).
- **Scope:** the whole theorem; q ≠ 0 (the text's "|q| < 1" needs it for 1/q). The characters of Φ_j^{(7)} are written out mod 84.
- **Verdict:** matches.

## v287 Corollary 156

- **Lean:** `MockTheta.N77.n77_ac2_corollary156`; `lean/MockTheta/N77AC2C156.lean`; status proved.
- **Statement:** for Im τ < 0 (|q| > 1, Q = 1/q) the defining series of 𝓕₀(q), 𝓕₁(q), 𝓕₂(q) converge, and (−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}q𝓕₂(q)) = G^{(7)}(τ), the unique solution below the axis.
- **Scope:** convergence as `HasSum`; the text's "absolutely" is not formalised.
- **Verdict:** matches.

## v288 Lemma P408

- **Lean:** `MockTheta.N77.n77_ad1_lemmaP408` (whole; parts `n77_ad1_lemmaP408_one`, `_two`); `lean/MockTheta/N77AD1P408.lean`; status proved.
- **Statement:** for 0 < |q| < 1, x ≠ 0, x ∉ q^ℤ: (1) H⁽²⁾ = H inside, and H⁽²⁾ = (1 − x²)g₂,₂ + 1 − x. (2) at 1/q the series of H, O₂ and g₂,₁ converge, H(x; 1/q) = (1 − x²)g₂,₁(x; 1/q) + (1 − x) + xP, H⁽²⁾ − H = P and g₂,₂ − g₂,₁ = (−q; q)∞/((x; q)∞(q/x; q)∞) at 1/q, with P = (−q; q)∞/((xq; q)∞(q/x; q)∞).
- **Scope:** the whole lemma. (1) is proved directly by telescoping rather than quoted from BFR Theorem 4.1; x = −1 is handled separately where the text divides by 1 + x.
- **Verdict:** matches.

## v288 Lemma P409

- **Lean:** `MockTheta.N77.n77_ad6_lemmaP409` (whole; parts `n77_ad1_lemmaP409_one`, `n77_ad1_lemmaP409_two`, `n77_ad6_lemmaP409_three`, the last made of `n77_ad2_lemmaP409_three_full`, `n77_ad3_lemmaP409_three_consequently`, `n77_ad6_lemmaP409_three_modular`); `lean/MockTheta/N77AD1P409.lean`, `N77AD2P409e.lean`, `N77AD3P409.lean`, `N77AD6P409.lean`; status proved.
- **Statement:** (1) McIntosh's Appell–Lerch form g₂(x; q) = (−q; q)∞/(q; q)∞·Σ(−1)ⁿq^{n²+n}/(1 − xqⁿ). (2) H(x) + H(−x) = 2 + 2(−q; q)∞/(q; q)∞·(q²; q²)²∞/((x²q²; q²)∞(q²/x²; q²)∞), and 𝒞₁ + 𝒞₂ = 2 + 2(−q; q)∞(q²; q²)³∞/((q; q)∞(q⁶; q⁶)∞). (3) the μ-representation of 𝒞₁ − 𝒞₂, the completion D̂, the erfc and Eichler-integral forms of 𝓡_D, the partners ½ + (3/2)F and 3/2 − (3/2)F; the completed T- and S-laws, the shadows ±½g, E on Γ₀(6), the 24-dimensional S, T-closed family, ξ_{1/2}𝒞̂₁ = 3g, ξ_{1/2}𝒞̂₂ = −3g, and g a weight-3/2 unary theta cusp form.
- **Scope:** the whole lemma. In (1) the uniqueness step uses (g₂ − A)·j(x; q)² instead of residues. The shadow normalisation is "up to the normalisation of the Eichler integral in the text", as the scope says; the exact constants are fixed in the ξ-statements.
- **Verdict:** matches.

## v288 Theorem 335

- **Lean:** `MockTheta.N77.n77_ad2_thm335` (whole, unconditional; parts `n77_ad2_thm335_one`, `n77_ad2_thm335_two`, `n77_ad1_thm335_three`); earlier `n77_ad1_thm335` (given BFR (4.6)); `lean/MockTheta/N77AD2Thm335.lean`, `N77AD1Thm335.lean`, `N77AD1Thm335c.lean`; status proved.
- **Statement:** (1) H(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q) + P(x − x(1 + x)ψ₄(x; q)). (2) 𝒞₁(1/q) = 1/2 + (3/2)F(q) + (1/2)(−q; q)²∞/(−q³; q³)∞·(3Ψ₄(q) − 2) and 𝒞₂(1/q) = 3/2 − (3/2)F(q) − (1/2)(q²; q²)∞/(q³; q³)∞·(2 − Ψ₃(q)), with the series forms and the companion shifts. (3) Ramanujan's cubic theta identity, in all four forms.
- **Scope:** the whole theorem without hypotheses: BFR Theorem 4.2 (4.6) is proved (`n77_ad2_bfr46`). In (2) averaging over x ↔ x⁻¹ replaces the text's real parts and continuation, valid for all 0 < |q| < 1; Ψ₃, Ψ₄ are in their pentagonal forms (their equality with the character forms of the notation is not formalised). (3) is proved directly by the triple product.
- **Verdict:** matches.

## v288 Theorem 336

- **Lean:** `MockTheta.N77.n77_ad2_thm336` (whole, unconditional; parts `n77_ad2_thm336_one`, `n77_ad2_thm336_two`); earlier `n77_ad1_thm336` (given BFR (4.6)); `lean/MockTheta/N77AD2Thm336.lean`, `N77AD1Thm336.lean`; status proved.
- **Statement:** (1) for |x| = 1, x ≠ ±1: all series of H⋆ converge absolutely inside and outside, H⋆ = H inside, H⋆(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q). (2) 𝒞ⱼ⋆ = 𝒞ⱼ inside, 𝒞₁⋆(1/q) = 1/2 + (3/2)F(q), 𝒞₂⋆(1/q) = 3/2 − (3/2)F(q).
- **Scope:** the whole theorem without hypotheses (BFR (3.3), Theorems 4.1 and 4.2 all proved). ω is either root of ω² + ω + 1 = 0.
- **Verdict:** matches.

## v288 Corollary 157

- **Lean:** `MockTheta.N77.n77_ad7_cor157` (whole; parts `n77_ad7_cor157_one`, `n77_ad7_cor157_two`, `n77_ad4_cor157_three`); earlier `n77_ad5_cor157` (with an extra t^{−1} in the obstruction bounds) and the pieces `n77_ad2_cor157_limits`, `n77_ad3_cor157_C2_out`, `n77_ad4_cor157_grow_in`, `_grow_out`, `_neg`, `_out_one`, `_out_two`; `lean/MockTheta/N77AD7Cor157.lean`, `N77AD4Cor157c.lean` and the files of the pieces; status proved.
- **Statement:** (1) 𝒞₂(e^{∓t}) → 3; outside, the S₄-obstruction is O(e^{−π²/(36t)}) and the companion shift (q²; q²)∞/(q³; q³)∞ ≤ 40e^{−π²/(36t)}; inside, 𝒞̂₂(it/(2π)) = O(t^{−1/2}e^{−π²/(36t)}); the all-orders expansions in L(−2j, χ₆) on both sides. (2) 𝒞₁(−e^{∓t}), 𝒞₂(−e^{∓t}) → 1; outside, both obstructions and the shifts are O(e^{−5π²/(72t)}); inside, O(t^{−1/2}e^{−π²/(9t)}); the expansions in L(−2j, χ₃), with 𝒞₂ ∼ 2 − 𝒞₁. (3) the growth laws of 𝒞₁(e^{−t}), 𝒞₁(e^{+t}), 𝒞₁⁽²⁾(e^{+t}), and 𝒞₁⋆(e^{+t}) → −1.
- **Scope:** the whole corollary. The 𝒞₂ obstruction at −1 is O(e^{−5π²/(72t)}), as in my correction of 27 Dec in the text (the text had e^{−π²/(9t)}). The identification 𝒞₁⋆(e^{+t}) = 𝒞₁^cont(e^{−t}) in (3) is by definition (Theorem 336).
- **Verdict:** matches.

## v289 Lemma P410

- **Lean:** `MockTheta.N77.n77_ak7_P410` (whole, unconditional); conditional forms `n77_ak6_P410`, `n77_ak5_P410` (given Cohen's symmetry) and parts `n77_ak6_P410_one`, `n77_ak5_P410_one`, `n77_ak4_P410_two`, `n77_ak2_P410_two`, `n77_ak3_P410_three`; `lean/MockTheta/N77AK7Uncond.lean`, `N77AK6P410.lean`, `N77AK5P410.lean`, `N77AK4P410.lean`, `N77AK3P410.lean`, `N77AK2Maass.lean`; status proved.
- **Statement:** (1) f(z) = −(2/π)∫_z^{i∞}[u, r_z] for z ∈ ℍ and f(z′) = (2/π)∫_{z̄′}^{i∞}[r_{z′}, u] for z′ ∈ ℍ₋, along any path not crossing the branch cut. (2) f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z) for Re z > 0, z ∉ ℝ, with the text's integral H_{W₂} (`n77_ak4_Hint`), holomorphic on Re z > 0. (3) f(−1/(2x)) + √2x·conj f(x) = H_{W₂}(x) for rational x > 0.
- **Scope:** the whole lemma without hypotheses: Cohen's Fricke symmetry, the text's input, is proved (`n77_ak7_Cohen`).
- **Verdict:** matches.

## v289 Lemma P411

- **Lean:** `MockTheta.N77.n77_ak7_P411` (whole, unconditional); `n77_ak4_P411` (given Cohen's symmetry), parts `n77_ak3_P411_one`, `n77_ak4_P411_two`, `n77_ak4_P411_three`; `lean/MockTheta/N77AK7Uncond.lean`, `N77AK3P411.lean`, `N77AK4P411.lean`, `N77AK4LValues.lean`; status proved.
- **Statement:** (1) H_{W₂} is holomorphic on ℂ ∖ (−∞, 0], and H_{W₂}(z) = Σ_{m<N} f̂_m(πi/z)^m + O(|z|^{−N}) on every sector |arg z| ≤ π − δ, |z| ≥ 1/2. (2) for real x > 0 and K ≥ 1, |H_{W₂}(x) − f̂_{2K}(πi/x)| ≤ B_K(x), the text's bound, and the same for J = 2K + 1. (3) the critical values L_odd(2k + 1), L_even(2k + 2) in terms of f̂_{2k}, f̂_{2k+1}, and the large-order law of f̂_m with relative error ≤ 529·L_{|T|}(3)·23^{−m} for m ≥ 2.
- **Scope:** the whole lemma without hypotheses. (1) holds on the wider sector |arg z| ≤ π − δ, where the text states π/2 − δ. In (2) I read the text's "first term replaced by 12/(πx) times K + 1" as the bound with 2K replaced by J, which is what Lean states.
- **Verdict:** matches.

## v289 Theorem 337

- **Lean:** `MockTheta.N77.n77_ak7_thm337` (whole, unconditional); `n77_ak3_thm337` (given Cohen's symmetry), `n77_ae1_thm337` (given an earlier hypothesis); `lean/MockTheta/N77AK7Uncond.lean`, `N77AK3Thm337.lean`, `N77AE1Thm337.lean`; status proved.
- **Statement:** for coprime N, h ≥ 1, N = 2hq + r: (1) |f(−h/N) + N/(h√2)·conj f(N/(2h)) − f̂_J(2πih/N)| ≤ C_J(h/N)^J with C_J independent of h, N, and the σ-form with conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)). (2) σ(e(−1/N)) = (−1)^{N+1}√2N·e(−N/48 + 1/(24N)) + σ̂_J(2πi/N) + O_J(N^{−J}) for every N ≥ 1. (3) σ(±i) = ∓2i − 4, σ(e(±1/3)) = 5 ± i√3, σ(e(±1/6)) = −5 ∓ 3i√3, and the three modulus laws.
- **Scope:** the whole theorem without hypotheses. (1) and (3) are for h ≤ N, as in the text's proof (its explicit C_J is stated "for N ≥ h"); the constant is existential rather than the text's explicit one, and comes from the all-orders estimate |H(x) − f̂_J(πi/x)| ≤ C_J/x^J rather than from P411 (2).
- **Verdict:** matches.

## v289 Corollary 158

- **Lean:** `MockTheta.N77.n77_ak7_cor158` (whole, unconditional; parts `n77_ah1_cor158_1` (1, with the numerical part `n77_ah1_cor158_1_num` and the prime-power part `n77_ae1_cor158_1`), `n77_ak3_cor158_2` (2)); `lean/MockTheta/N77AK7Uncond.lean`, `N77AH1Cor158.lean`, `N77AE1Cor158.lean`, `N77AK3Thm337.lean`; status proved.
- **Statement:** (1) σ(ζ) ≠ 0 at every primitive root of prime-power order, f(x) ≠ 0 when den x is a prime power, the leading coefficient is nonzero for h = 2^m and for h = p^m at even N; min_{1 ≤ q ≤ 100}|σ(e(p/q))| = 2 (at 0/1), so the leading coefficient is nonzero for 1 ≤ h ≤ 50. (2) at ζ = e(−h/N), N = 2M, h coprime to N: Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2 and its expansion.
- **Scope:** the whole corollary without hypotheses; in (2), h ≤ N as in Theorem 337, and "h odd" is implied by coprimality with even N.
- **Verdict:** matches.

## v290 Lemma P412

- **Lean:** `MockTheta.N77.n77_af2_P412` (whole; parts `n77_af1_P412_one`, `_two`, `n77_af2_P412_three`, `n77_af1_P412_four`); `lean/MockTheta/N77AF1P412a.lean`, `N77AF1P412b.lean`, `N77AF1P412d.lean`, `N77AF2P412c.lean`; status proved.
- **Statement:** (1) for θ ∈ (0, π), 𝔅_θ(û; τ) converges absolutely, equals the exponential of the ρ̂-integral, satisfies |𝔅_θ − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a}, and is jointly holomorphic. (2) 𝔅_{θ₁} = 𝔅_{θ₂} on the overlaps. (3) Θ(φ) is the open interval (max(0, φ − π/2), min(π, (φ + π/2)/2)); I₊, I₋ are independent of θ ∈ Θ(φ), holomorphic on ℂ ∖ iℝ_{≤0}, and I₊ = K₊ + iK₋, I₋ = K₋ on Re τ > 0. (4) J₁(τ) = conj K₋(τ̄), J₋₁(τ) = conj K₊(τ̄), and the matrix relations for K₊, K₋.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v290 Lemma P413

- **Lean:** `MockTheta.N77.n77_ak1_P413` (whole; parts `n77_af5_P413_one`, `n77_af5_P413_two`); `lean/MockTheta/N77AK1Whole.lean`, `N77AF5P413a.lean`, `N77AF5P413b.lean`; status proved.
- **Statement:** (1) on every descent patch, F₊ = I₊/((2/√3)^{1/2}e^{iV/(2τ)}) and F₋ = I₋/((2/√3)^{1/2}e^{−iV/(2τ)}) satisfy uniform Gevrey-1 bounds |F − Σ_{j<J}γ_jτ^j| ≤ CA^JJ!|τ|^J, with patch-independent coefficients along common directions. (2) the coefficients are β_j for F₊ on sectors meeting [π/12, π/2), conj β_j for F₋ on sectors meeting (−π/2, −π/12], and β₀ = 1.
- **Scope:** the whole lemma.
- **Verdict:** matches.

## v290 Lemma P414

- **Lean:** `MockTheta.N77.n77_af7_P414` (whole; parts `n77_af6_P414_one`, `n77_af6_P414_two`, `n77_af7_P414_three`); `lean/MockTheta/N77AF6P414.lean`, `N77AF7P414.lean`; status proved.
- **Statement:** (1) on each of the 14 rows of Table 1, h_{−,θ,φ}(λ) ≥ κ·min(λ², |λ|) for all real λ and φ ∈ [φ₁, φ₂]. (2) the same for h₊ on the 15 rows of Table 2. (3) for 0 < φ ≤ 0.2° and θ = φ/2, cos(φ − θ) > 0.9999 and h_{+,φ/2,φ}(λ) ≥ 0.38φ·min(λ², |λ|).
- **Scope:** the whole lemma; the text's Arb run for (1), (2) is replaced by a certificate checked in Lean (interval chains for bounded λ, the explicit quadratic part of h for large λ).
- **Verdict:** matches.

## v290 Theorem 338

- **Lean:** `MockTheta.N77.n77_af6_T338` (whole; (1) `n77_af6_T338one`, (2)–(3) the conclusions of `n77_af3_T338`); earlier `n77_af5_T338` (given P414 (1)); `lean/MockTheta/N77AF6P414.lean`, `N77AF3Sokal.lean`, `N77AF5T338.lean`; status proved.
- **Statement:** (1) I₋/((2/√3)^{1/2}e^{−iV/(2τ)}) has uniform Gevrey-1 bounds with coefficients conj β_j on 𝒮(−88°, 268°; 1/2). (2) one B₋, holomorphic on the strips of width 1/σ around the rays e^{iψ}ℝ_{≥0}, 2° < ψ < 178°, equal to Σconj(β_j)ξ^j/j! near 0, of exponential type 2, with I₋ = 𝔖₋^{B,ψ} on D(ψ, 1/2) (= K₋ when Re τ > 0). (3) B₊(ξ) = conj B₋(ξ̄) on the reflected strips, J₁ = 𝔖₊^{B,ψ} on D(ψ, 1/2), J₁(τ) = conj I₋(τ̄).
- **Scope:** the whole theorem. One B₋ for all directions is slightly stronger than the text's "for every direction".
- **Verdict:** matches.

## v290 Theorem 339

- **Lean:** `MockTheta.N77.n77_af7_T339` (whole; parts `n77_af7_T339_one`, `n77_af7_T339_two`, `n77_af7_T339_three` with `n77_af7_stokes`, `n77_af7_stokes_conj`, `n77_af7_Rconv`); earlier conditional forms `n77_af3_T339_one`, `n77_af6_T339_one`, `n77_af3_stokes`, `n77_af5_stokes`, `n77_af6_stokes`; `lean/MockTheta/N77AF7T339.lean`, `N77AF7T339w.lean`, `N77AF7Rconv.lean` and the earlier files; status proved.
- **Statement:** (1) for ψ ∈ (π/2, 145.5°), B continues to a strip around e^{iψ}ℝ_{≥0} with type 2, and I₊ = 𝔖₊^{B,ψ} on D(ψ, 1/2) (= K₊ + iK₋ when Re τ > 0). (2) uniform Gevrey-1 bounds of K₊ on 𝒮(φ₁, φ₂; 1/2) for ψ* − π/2 < φ₁, φ₂ < π (ψ* = arctan(V/π²)), and K₊ = 𝔖₊^{B,ψ} for ψ ∈ (ψ*, π/2). (3) the jump 𝔖₊^{B₊,ψ₊} − 𝔖₊^{B₋,ψ₋} = iK₋ = i𝔖₋^{B,π/2}, the conjugate jump −iJ₁ across −π/2, and R_conv(B₊) ≤ V (the Borel series diverges on every disc of radius R > V).
- **Scope:** the whole theorem. In (3) Lean takes τ in D(ψ₋, 1/2) ∩ D(ψ₊, 1/2) ∩ D(π/2, 1/2). The third disc is implied by the other two: e^{iπ/2} = a·e^{iψ₋} + b·e^{iψ₊} with a, b > 0 and a + b ≥ 1, so Re(e^{iπ/2}/τ) > 2. The text's "B₊ is not continuable across iℝ_{>0}" is a remark drawn from the jump and is not a separate statement in Lean.
- **Verdict:** matches.

## v290 Corollary 159

- **Lean:** `MockTheta.N77.n77_af7_C159` (unconditional); earlier `n77_af3_C159`, `n77_af5_C159`, `n77_af6_C159` (with Theorem 338 (1) and/or Theorem 339 (2) as hypotheses); `lean/MockTheta/N77AF7T339.lean`, `N77AF3C159.lean`, `N77AF5T338.lean`, `N77AF6P414.lean`; status proved.
- **Statement:** for ψ ∈ (ψ*, π/2): (1) on D(ψ, 1/2) ∩ {Re τ > 0}, G(i; q) = e₁𝔖₊ − o₂𝔖₋, G(−i; q) = −o₁𝔖₊ + e₂𝔖₋, 𝒪(−q) = ½(1 + i)𝒪(−p)𝔖₊ + ½(1 − i)A₃(p)𝔖₋, and (J₁, J₋₁)ᵀ = WWᵀ(𝔖₊, 𝔖₋)ᵀ. (2) on D(−ψ, 1/2) ∩ {Re τ > 0}, the reflected formulas with B^*(ξ) = conj B(ξ̄).
- **Scope:** the whole corollary.
- **Verdict:** matches.
