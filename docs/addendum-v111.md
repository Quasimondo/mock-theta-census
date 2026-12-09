# Mock theta search: addendum v111 (the special points of the integral of v110: the rule term gives back the sums of k = 2, and the relation (★) becomes a relation between three values of the integral; there the dual factors of the corrections are Ramanujan's tenth order mock theta functions and false theta functions; the regularised sums of v89 take the lattice values on average over a pair of directions)

Session of 3 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a third note by another model on v110. Its proposals: give up making the correction of Theorem 121 vanish and study the correction itself (is it a sum of values of ω over a shifted lattice, does it have a transformation law); and test whether an average of the regularised sums of v89 over a direction and its inverse takes the lattice values. The second is confirmed (Observation M20). For the first, the grouping by lattice indices was already (C₂) of v110; what was missing was the place where the integral meets k = 2. That place is a discrete set of values of u, and there the series of the corrections in the dual nome are classical: tenth order mock theta functions and false theta functions (Lemma P93, Observation M19). (†) of v108 is not proved, and no transformation law for the correction is stated.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v111/check_v109_111.py`, own code from the text; nothing from `special.py`, `series.py`, `average.py`). Lemma P92 (i), (ii) at a numeric nome (x = 0.6 + 0.7i) to 10⁻²⁵, and (iii): Y and Ỹ at u_{j,N} for j = −1, …, 2, N = 0, 1; (iv) and the equivalence with (★) read (two linear equations with the determinant of (ii); (★) now holds by Theorem 145 of v150). Lemma P93: the relations behind the table exactly to q²⁰⁰ (k = 2, N = 1: D_e = 2 − χ₁ − X₁ and D_o = Q̃^{−1/4}(X − χ); k = 3 at W = ±p^{−3/2}; k = 1 at W = ±ip^{1/2}, as Gaussian-integer series); the N = 0 entries for k = 2 are definitions. **Observation M19**, the four false theta formulas, exactly to q²⁰⁰ (with a wrong series it fails). Not checked: the corrections (C₁), (C₃) and Theorem 121 at the special points, and Observation M20, which need the solutions of v86; Lemma P92 (i), (ii) were also tested in stress round 15b.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v111/check_further_v111.py`, own code; no integrals; 30 digits at Q = 0.3 + 0.25i):* Observation M20 with 𝒰_μ from the q-Borel sums of v89 at the base Q and u_j from the cone sums of k = 1 and the recursion: first, as a test of the conventions, 𝒰_μ(−Qʲ) = u_j at μ = −1, ±Q^{1/2} (≤ 2·10⁻²⁹); then at three generic μ and j = −2, …, 2, 𝒰_μ(−Qʲ) + 𝒰_{Q/μ}(−Qʲ) = 2u_j (≤ 8·10⁻³⁰) while 𝒰_μ(−Qʲ) − u_j is 2·10⁻⁵ to 7.6; and 𝒰_{μQ} = 𝒰_μ at a generic z (≤ 2·10⁻³⁰).

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order, or numerically to the stated precision), **derivation**, **literature (read)**, **literature (seen in a search result)**, **from memory**.

Notation of v110: Im x > 0, b = √x, Q = e(x), Q̃ = e(−1/x), c_b = i(b + 1/b)/2; F(y) = Φ_b(y)e^{−πiy²/2+2πiuy}; Z(u) = ∫F dy (Theorem 120) with prefactor pref(u) = −ib·e^{−πic_b²/2+2πiuc_b}(Q)∞/(Q̃)∞; ℛ(u), 𝒞_k(u) the rule term and the corrections of Theorem 121; G_k, ω_k, Γ(δ₁, δ₂) as there; ω(Y; q) = Σ q^{s²/4}Y^s/(q)_s = E + O; ω̃(Y) = ω(Y; Q̃); Λ[x^κ] = u_{−κ}. Here: Y₀ = e^{−2πub}, Ỹ₀ = e^{−2πu/b}, p = Q̃^{1/2} = e(−1/(2x)); ρ^{(k)}_m the residue of G_k at c_b + ω_k + i(mb + n/b) (the same for all n). From v104: Rogers' series z₀₀, z₀₁, z₁₀, z₁₁, the sums 𝔲_± of k = 2, the relation (★); 𝒩⁻_{(α,β)} the negative cone sums of k = 2. The tenth order mock theta functions (**literature (read):** arXiv:2502.03074, (5.3)–(5.6); arXiv:2007.03664, §9):

  φ(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1},  ψ(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1},  X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(−q; q)_{2n},  χ(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(−q; q)_{2n+1}.

Their companions here: φ^♭, ψ^♭ are the series of φ, ψ with the extra sign (−1)^{n+1}; X₁(q) = Σ (−1)ⁿq^{n²+n}/(−q; q)_{2n}, χ₁(q) = Σ (−1)ⁿq^{n²+n}/(−q; q)_{2n+1}.

---

## 0. Summary

1. **The special points (Lemma P92; proved).** At u_{j,N} = i(1 − 4N)/(4b) + i(2j + 1)b/4 (j, N ∈ ℤ) the two arguments of Theorems 120, 121 are Y = Q^{−j/2} and Ỹ = (−1)^{j+1}Q̃^{1/2−N}. There ℛ(u)/pref(u) = Λ[E(Yx)]·ω̃(Ỹ) + Λ[O(Yx)]·ω̃(−Ỹ), the two factors in Q̃ are combinations of Rogers' series at Q̃, and the matrix of these factors for N = 0, 1 has determinant −2(−1)^{j+1}Q̃^{−1/4}. For j = 1: Λ[E] = 𝔲₊ and Λ[O] = Q^{−1/4}𝔲₋, so the two sums of k = 2 for α = 5 are explicit combinations of ℛ(u_{1,0}) and ℛ(u_{1,1}); j = 2 gives 𝔴_±, and j = 1, 3 together give 𝔳_±.
2. **(★) in the language of the integral (proved equivalence, given Theorem 120).** The relation (★) of v104, which is Observation M11 for the two components with α = 5, is equivalent to each of

     Λ[ω(sQ^{−1/2}x)] = −ω(sQ^{1/2})·𝒩⁻_{(5,3)} − s·Q^{−1/4}·ω(s)·𝒩⁻_{(5,1)}   (s = ±1),
     ℛ(u_{1,N})/pref(u_{1,N}) = −𝒩⁻_{(5,3)}·Z(u_{−1,N})/pref(u_{−1,N}) − Q^{−1/4}𝒩⁻_{(5,1)}·Z(u_{0,N})/pref(u_{0,N})   (N = 0, 1).

   So the conjecture says: the rule applied to the integral at Y = Q^{−1/2} is a combination of the integral at Y = Q^{1/2} and at Y = 1, and the coefficients are the two negative halves. Verified to 3·10⁻³¹ at two x (it is M11 again, in another form).
3. **The corrections at the special points (Lemma P93; proved, a computation, given the values of F on the shifted lattices of v110 §3).** For every u the series of 𝒞_k in the dual nome are values of three functions: Σ Q̃^{n(n+1)/4}Wⁿ/(−Q̃; Q̃)_n (k = 2), Σ_{ν≥1} Q̃^{ν²/4}W^ν/(Q̃^{1/2}; Q̃)_ν (k = 3), Σ_{ν≥1} Q̃^{ν²/4}W^ν/(−Q̃^{1/2}; Q̃)_ν (k = 1). At u_{j,N} these are, with p = Q̃^{1/2}:

   | solution | N = 0 | N = 1 |
   |---|---|---|
   | k = 2 | χ(p²) and X₁(p²) | X(p²) − χ(p²) and 2 − χ₁(p²) − X₁(p²) |
   | k = 3 | ψ(p) and ψ^♭(p) | (1 + φ(p) + ψ(p))/p and (ψ^♭(p) − 1 − φ^♭(p))/p |
   | k = 1 | ψ(−p) and ψ^♭(−p) | not written |

   In each cell the first function is built from tenth order mock theta functions and the second from their companions.
4. **The companions are false theta functions (Observation M19; verified as power series to q³⁰⁰; presumably classical).**

     X₁(q) = Σ_{n≥0} q^{n(5n+1)/2} − Σ_{n≥1} q^{n(5n−1)/2},   χ₁(q) = Σ_{n≥0} q^{n(5n+3)/2} − Σ_{n≥1} q^{n(5n−3)/2},
     ψ^♭(q) = Σ_{n≥1} (−1)ⁿ(q^{5n²−6n+2} + q^{5n²−4n+1}),   φ^♭(q) = Σ_{n≥0} (−1)^{n+1}(q^{5n²+2n} + q^{5n²+8n+3}).

5. **So at the special points** 𝒞_k = (a series in Q)·(a tenth order mock theta function at Q̃ or ±Q̃^{1/2}) + (a series in Q)·(a false theta function), while ℛ = (the sums of k = 2 over the lattice values)·(Rogers' series at Q̃). The three solutions of v86 correspond to the three pairs of the six-dimensional vector of the tenth order functions: k = 3 to φ, ψ at p, k = 1 to φ, ψ at −p, k = 2 to X, χ at p². The series in Q are double sums with integer coefficients in Q^{1/2}; I have not identified them (for k = 2, j = 1 they are analysed in v113, see open item 2).
6. **Averages of the regularised sums (Observation M20; verified to 10⁻²⁴).** For a general direction μ the regularised sum 𝒰_μ of v89 does not take the lattice values, but 𝒰_μ(−Qʲ) − u_j = −(𝒰_{Q/μ}(−Qʲ) − u_j), so ½(𝒰_μ + 𝒰_{Q/μ}) does. This is a one-parameter family of solutions through the lattice values; the three solutions of v86 are its members with μ² ∈ Q^ℤ.
7. **Verified** (`special.py`, `series.py`, `average.py`): items 1 and 2 to 2·10⁻³⁰ and item 3 to a relative 1.1·10⁻²⁹, at two x; Theorem 121 at the special point u_{1,0} for k = 1, 2, 3 to 4·10⁻³¹.
8. **Assessment (§4).** The correction is not a new kind of function, as the first version of v110 had it: its dual side is classical. But it is a mixed object, mock times something plus false times something, and the mock theta functions bring Mordell integrals under x ↦ −1/x while the false theta functions have no transformation in the upper half plane. No transformation law of 𝒞_k follows, and (†) is not closer by a definite step. What would decide whether this line continues is the identification of the series in Q.

---

## 1. The special points

**Lemma P92 (proved).**

- (i) ω(Y) = ω(YQ) + Q^{1/4}Y·ω(YQ^{1/2}). So ω(±Q^{k/2}) for every k ∈ ℤ is a combination of ω(±1) = z₀₀ ± Q^{1/4}z₀₁ and ω(±Q^{1/2}) = z₁₀ ± Q^{3/4}z₁₁ with coefficients in ℤ[Q^{±1/4}].
- (ii) For ε = ±1, a₀ = εQ^{1/2}, a₁ = εQ^{−1/2}: ω(a₀)ω(−a₁) − ω(−a₀)ω(a₁) = −2εQ^{−1/4}.
- (iii) At u = u_{j,N}: Y = i·Q^{1/4}e^{−2πub} = Q^{−j/2} and Ỹ = −i·Q̃^{1/4}e^{−2πu/b} = (−1)^{j+1}Q̃^{1/2−N}; and for every u, ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ) with 𝔈 = Λ[E(Yx)], 𝔒 = Λ[O(Yx)].
- (iv) With r_N = ℛ(u_{j,N})/pref(u_{j,N}), ε = (−1)^{j+1} and (i), (ii) at the nome Q̃:

    𝔈(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[ω̃(−a₁)r₀ − ω̃(−a₀)r₁],   𝔒(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[−ω̃(a₁)r₀ + ω̃(a₀)r₁].

  𝔈(Q^{−1/2}) = 𝔲₊, 𝔒(Q^{−1/2}) = Q^{−1/4}𝔲₋; 𝔈(Q⁻¹) = 𝔴₊, 𝔒(Q⁻¹) = Q^{−3/4}𝔴₋; Q^{1/4}𝔳₊ = Q^{9/4}[𝔈(Q^{−3/2}) − 𝔈(Q^{−1/2})], 𝔳₋ = Q^{9/4}[𝔒(Q^{−3/2}) − 𝔒(Q^{−1/2})].

*Proof.* (i) ω(Y) − ω(YQ) = Σ_{s≥1} Q^{s²/4}Y^s/(Q)_{s−1} = Q^{1/4}Y·Σ_{s≥0} Q^{s²/4}(YQ^{1/2})^s/(Q)_s. The values at ±1, ±Q^{1/2} are read off the series (v104 §2). (ii) By (i), ω(a₁) = ω(a₀) + εQ^{−1/4}ω(ε) and ω(−a₁) = ω(−a₀) − εQ^{−1/4}ω(−ε). So the determinant is −εQ^{−1/4}[ω(a₀)ω(−ε) + ω(−a₀)ω(ε)] = −2εQ^{−1/4}[E(Q^{1/2})E(1) − O(Q^{1/2})O(1)] = −2εQ^{−1/4} by Lemma P83 at x = 1 (the bracket is the same for both ε). (iii) −2πub = −πi/2 + 2πiN − (j/2 + ¼)·2πix and −2πu/b = (1 − 4N)(−2πi/x)/4 − πi(2j + 1)/2; so e^{−2πub} = −i·Q^{−j/2−1/4} and e^{−2πu/b} = (−i)^{2j+1}Q̃^{1/4−N}. The form of ℛ is Theorem 121 with Ẽ ± Õ = ω̃(±Ỹ). (iv) Solve the two equations r_N = 𝔈·ω̃(a_N) + 𝔒·ω̃(−a_N), N = 0, 1, with the determinant of (ii). The identifications compare exponents: (κ² − 2κ)/4 = i² − i for κ = 2i and i² − ¼ for κ = 2i + 1; (κ² − 4κ)/4 = i² − 2i and i² − i − ¾. For 𝔳_±: the weight of u_{−κ} is the coefficient of x^κ in Q·x·ω(x/Q) (v105 §3), which is Q^{(κ−1)²/4−κ+2}/(Q)_{κ−1} = Q^{9/4}·Q^{κ²/4−3κ/2}(1 − Q^κ)/(Q)_κ. ∎

**(★) in the language of the integral (proved equivalence, given Theorem 120).** (★) of v104 reads 𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)}, 𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}. With E(Q^{1/2}) = z₁₀, O(Q^{1/2}) = Q^{3/4}z₁₁, E(1) = z₀₀, O(1) = Q^{1/4}z₀₁ this is 𝔈 = −E(Q^{1/2})𝒩⁻_{(5,3)} − Q^{−1/4}O(1)𝒩⁻_{(5,1)} and 𝔒 = −O(Q^{1/2})𝒩⁻_{(5,3)} − Q^{−1/4}E(1)𝒩⁻_{(5,1)} at Y = Q^{−1/2}. Adding s times the second to the first gives the first form of §0 item 2. Inserting both into (iii) gives −𝒩⁻_{(5,3)}·[E(Q^{1/2})ω̃(a) + O(Q^{1/2})ω̃(−a)] − Q^{−1/4}𝒩⁻_{(5,1)}·[E(1)ω̃(−a) + O(1)ω̃(a)] with a = Q̃^{1/2−N}; by Theorem 120 the first bracket is Z/pref at Y = Q^{1/2}, Ỹ = a (the point u_{−1,N}) and the second is Z/pref at Y = 1, Ỹ = −a (the point u_{0,N}). Conversely the two equations N = 0, 1 give (★) by (ii). ∎

*Remark.* This is a restatement, not progress on the proof: the three points lie on one line u_{j,N}, j = −1, 0, 1, a step ib/2 apart, and Λ is not an operation on the integral. It shows what a proof through the integral would have to produce: on the left an integral with a solution of the equation of k = 1 inside (minus its correction, by Theorem 121), on the right two integrals without.

---

## 2. The corrections at the special points

**The corrections for general u (derivation; given the residues ρ^{(k)}_m of v110 §3; verified at the special points to a relative 1.1·10⁻²⁹).** From the values of F on the shifted lattices (v110 §3, proved) and Res G_k = ρ^{(k)}_m:

  (C₃)  𝒞₃(u) = (2πi(−Q; Q)∞/(Q̃^{1/2}; Q̃)∞)·Σ_{m≥0} ρ^{(3)}_m·Q^{(m+½)²/4}Y₀^{m+½}/(−Q; Q)_m · Φ₊((−1)^{m+1}i·Ỹ₀),
  (C₁)  𝒞₁(u) = (2πi(−Q^{3/2}; Q)∞/(−Q̃^{1/2}; Q̃)∞)·Σ_{t≥1} ρ^{(1)}_{t−1}·Q^{t²/4}Y₀^t/(−Q^{3/2}; Q)_{t−1} · Φ₋((−1)^t·Ỹ₀),

with Φ_±(W) = Σ_{ν≥1} Q̃^{ν²/4}W^ν/(±Q̃^{1/2}; Q̃)_ν. For k = 2 it is (C₂) of v110, with 𝔇_± = Σ_n Q̃^{n(n+1)/4}(±Ỹ₀)ⁿ/(−Q̃; Q̃)_n. (Y₀^{m+½} means e^{−2πub(m+½)}.)

**Lemma P93 (proved; a computation).** Let u = u_{j,N}, so Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}, and p = Q̃^{1/2}.

- (k = 2) 𝔇_± = D_e ∓ i(−1)ʲD_o with D_e = Σ_l (−1)^l Q̃^{l²+l−2Nl}/(−Q̃; Q̃)_{2l} and D_o = Q̃^{3/4−N}·Σ_l (−1)^l Q̃^{l²+2l−2Nl}/(−Q̃; Q̃)_{2l+1}. For N = 0: D_e = X₁(Q̃), D_o = Q̃^{−1/4}χ(Q̃). For N = 1: D_e = 2 − χ₁(Q̃) − X₁(Q̃), D_o = Q̃^{−1/4}(X(Q̃) − χ(Q̃)). Hence, by (C₂) (a derivation, verified), for N = 0,

    𝒞₂(u_{j,0}) = c·[(Σ_{t≥1} A_t)·X₁(Q̃) − i(−1)ʲQ̃^{−1/4}·(Σ_{t≥1} (−1)^t A_t)·χ(Q̃)],   A_t = Q^{t²/2−jt/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1},

  with c as in (C₂).
- (k = 3) The argument of Φ₊ is (−1)^{m+1+j}Q̃^{1/4−N}. Φ₊(p^{1/2}) = ψ(p), Φ₊(−p^{1/2}) = ψ^♭(p), Φ₊(p^{−3/2}) = (1 + φ(p) + ψ(p))/p, Φ₊(−p^{−3/2}) = (ψ^♭(p) − 1 − φ^♭(p))/p.
- (k = 1) The argument of Φ₋ is (−1)^{t+j}(−i)Q̃^{1/4−N}. Φ₋(±i·p^{1/2}) = (ψ(−p) ± i·ψ^♭(−p))/(1 ± i).

*Proof.* (k = 2) (∓i(−1)ʲ)ⁿ is (−1)^l for n = 2l and ∓i(−1)ʲ(−1)^l for n = 2l + 1; the exponent of Q̃ is n(n+1)/4 + n(¼ − N). For N = 0 the odd part is Q̃^{3/4}Σ (−1)^l Q̃^{l²+2l}/(−Q̃; Q̃)_{2l+1} = Q̃^{−1/4}χ(Q̃), the even part is X₁ by definition. For N = 1 use the equation of g(W) = Σ_n Q̃^{n²/4}(iW)ⁿ/(−Q̃; Q̃)_n: since (1 + Q̃ⁿ)/(−Q̃; Q̃)_n = 1/(−Q̃; Q̃)_{n−1} for n ≥ 1, g(W) + g(WQ̃) = 2 + i·Q̃^{1/4}W·g(WQ̃^{1/2}). Its even and odd parts in W at W = Q̃^{−1/2} are Σ (−1)^l Q̃^{l²−l}/(−Q̃; Q̃)_{2l} + X₁ = 2 − χ₁ and Σ (−1)^l Q̃^{l²}/(−Q̃; Q̃)_{2l+1} + χ = X. (k = 3) Φ₊(±p^{1/2}) = Σ_{ν≥1} (±1)^ν p^{ν(ν+1)/2}/(p; p²)_ν, which is ψ(p), resp. ψ^♭(p), with ν = n + 1; Φ₊(±p^{−1/2}) is φ(p), resp. φ^♭(p), in the same way. Since (1 − p^{2ν−1})/(p; p²)_ν = 1/(p; p²)_{ν−1}: Φ₊(W) − p⁻¹Φ₊(Wp²) = p^{1/2}W·[1 + Φ₊(Wp)]; at W = ±p^{−3/2} this gives the last two values. (k = 1) Φ₋(±ip^{1/2}) = Σ (±i)^ν p^{ν(ν+1)/2}/(−p; p²)_ν, and (1 + i)·i^ν = (−1)^{ν(ν+1)/2} + i·(−1)^{ν(ν−1)/2}; the series with the first sign is ψ(−p), the one with the second is ψ^♭(−p) (because ν + ν(ν+1)/2 ≡ ν(ν−1)/2 mod 2). ∎

**Observation M19 (verified as power series to q³⁰⁰; not proved here).** The four formulas of §0 item 4. They are sums over half of a one-dimensional lattice with signs, that is, false theta functions in Rogers' sense, for the quadratic forms 5n²/2 and 5n². I expect them to be classical (Rogers' false theta identities; **from memory**, not looked up).

*Remarks.*

1. **Mock and false together.** At W = Q̃^{1/2} the function g has a false theta function as its even part and a mock theta function as its odd part; at W = 1 it is the other way round (X is the even part, χ₁ sits in the odd part). The signs of Theorem 121 pair the two parts with the two parity classes of the residues, so both occur in every 𝒞_k.
2. **The mock partners of Rogers' series.** g is the series of ω with (Q̃)_n replaced by (−Q̃; Q̃)_n and Y by iW. Rogers' four series are the parts of ω at 1 and Q^{1/2}; the same parts of g are X, χ₁, X₁, χ (up to powers of Q̃). So the dual factors of ℛ and of 𝒞₂ are the two versions, modular and mock or false, of the same four sums.
3. **Three solutions, three pairs.** The six tenth order functions are usually arranged as one vector with the entries φ(±q^{1/2}), ψ(±q^{1/2}), X(q), χ(q) and powers of q (**literature (seen in a search result):** arXiv:1912.08565, §3.7, where the entries q^{1/10}φ(±q^{1/2}), q^{−1/10}ψ(±q^{1/2}), q^{−1/40}χ(q) are visible; not read in full). In the dual nome this is exactly the table of §0 item 3: k = 3 ↔ p, k = 1 ↔ −p, k = 2 ↔ p². The substitution p ↦ −p exchanges k = 1 and k = 3 and fixes k = 2. I have not compared this with the permutations of the three solutions under x ↦ x + 1 in v86; under x ↦ −1/x the solutions 2 and 3 are exchanged there, and the tenth order vector is known to mix the pair at q^{1/2} with the pair at q (**from memory**: Gordon and McIntosh; a paper by Moore, arXiv:1207.0909, whose title I have only seen).
4. **The series in Q.** For k = 2, j = 1 the two sums Σ A_t and Σ (−1)^t A_t are power series in Q^{1/2} with integer coefficients: 1 + Q^{1/2} + 2Q + 3Q^{3/2} + Q² + 8Q^{5/2} + 5Q³ + … and −1 − Q^{1/2} + 2Q − Q^{3/2} + Q² − Q³ − Q^{7/2} + Q⁴ − 2Q⁵ + … (`series.py` part 4, forty coefficients each). The coefficients of the first grow like those of a partition function (4446 at Q^{39/2}); those of the second grow slowly (at most 10 in absolute value up to Q^{39/2}). Not identified here. Analysed in v113: they are the values at ±1 of one double sum, and split into products of modulus 14 times third order mock theta functions ν(−Q^{1/2}), ψ(Q^{1/2}) (resp. false theta functions) plus remainders that are not identified.

---

## 3. Averages of the regularised sums

**Observation M20 (verified to 10⁻²⁴ at two x, two directions and the lattice points z = −1, −1/Q; not proved).** Let 𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)R_μ be the regularised sum of v89 at the base Q. For μ outside the three special classes 𝒰_μ(−Qʲ) ≠ u_j (differences from 3·10⁻⁴ to 0.44 in the tests), and

  𝒰_μ(−Qʲ) + 𝒰_{Q/μ}(−Qʲ) = 2u_j.

Also 𝒰_{μQ} = 𝒰_μ (verified), so the pair {μ, Q/μ} depends on μ modulo Q^ℤ only, and the pairs with μ ≡ Q/μ are μ ≡ ±Q^{1/2}, −1: the three solutions of v86 (μ ≡ 1 is excluded in v89).

*Remarks.*

1. With Theorem 92 of v90 (Ĝ_d = 𝒰_μ + τ(d)R_μ, μ = d²Q^{1/2}) and Theorem 87 (b) of v86 (the mean of Ĝ_d and Ĝ_{1/d} takes the lattice values) the observation is equivalent to: τ(d)R_μ + τ(1/d)R_{Q/μ} vanishes on the lattice. I have not derived this.
2. By linearity the law of Theorem 91 of v89 holds for the average if the pairing μ ↔ Q/μ goes over into the pairing of the dual directions; with μ = e^{2πiα} ↦ ν = e^{2πiα/x} of v89 the partner goes to 1/ν, which is the partner of ν modulo the dual nome. Not checked numerically.
3. For Theorem 121 this changes nothing in kind: a member of the family has its poles on two shifted lattices, c_b ± ω + Λ in the plane of y, so its correction is a sum over two quadrants.

---

## 4. Assessment

1. **What the note asked.** (a) "Express the correction as a lattice sum of ω": done in v110 (C₂) and here (C₁), (C₃). The values of ω enter along one lattice direction only; along the other the series are those of Lemma P93. (b) "Does it have a transformation law": at the special points the dual factors are known functions. The mock theta functions have a transformation under x ↦ −1/x with Mordell integrals (**from memory**); the false theta functions have none in the upper half plane. The series in Q are not identified. So no law can be stated for 𝒞_k, and I would not expect a closed one for an object that mixes the two types. (c) The average: confirmed.
2. **A correction to v110.** In its first version I called the series of the correction new. For the dual nome and the special points this was wrong: they are tenth order mock theta functions and false theta functions. (v110 is corrected in place.)
3. **What I find notable.** The kernel function ω of k = 2 carries Rogers' series, the characters of M(3,5), in both nomes (Theorem 120). The solutions of the equation of k = 1 are built from ω (v110 §3). When such a solution is put into the integral, its poles produce the mock and false partners of those characters, the tenth order functions, with the three solutions matching the three pairs of the tenth order vector. That the tenth order functions are attached to the same modulus as Rogers' series is classical; that they appear here from the Maass forms of the paper is, as far as I know, not in the notes or in the paper. I have not searched the literature for it.
4. **Where this leaves (†).** Not closer by a step that I can name. The integral at a special point is (sums of k = 2)·(Rogers at Q̃) + (unknown series in Q)·(mock, false at Q̃). To use it one would need the series in Q, and then a way to transform the whole integral, which is step 3 of v109 §3 and is not done.
5. **What would decide the next move.** Identify Σ A_t and Σ (−1)^t A_t (and the analogues for k = 1, 3). If they are modular or mock of a recognisable type, the correction is a bilinear form in known functions and a law becomes a definite question. If not, I would stop this line.

---

## 5. Numerics

`psi_star/v111/`. x = 0.9 + 0.5i and x = 0.3 + 0.8i.

| script, part | statement | result |
|---|---|---|
| `special.py` 1 | Lemma P92 (i), (ii); 𝔲_± recovered from ℛ(u_{1,0}), ℛ(u_{1,1}); the rules built from them against the cone sums (M11); the six sums as values of 𝔈, 𝔒 | 3·10⁻³¹, 2·10⁻³⁰; 1.2·10⁻³¹; 1.5·10⁻³¹; 3·10⁻³² |
| 2 | (★) as a relation between ℛ(u_{1,N}), Z(u_{−1,N}), Z(u_{0,N}), N = 0, 1 | 3·10⁻³¹ |
| 3 | Lemma P93 with (C₁), (C₂), (C₃): j = 1, 2, N = 0, 1 (k = 1: N = 0) against the sums over the poles | relative 1.1·10⁻²⁹ (sizes 0.004 to 348) |
| 4 | Theorem 121 at u_{1,0} = −0.129 + 0.975i, Γ(¼, ¼), k = 1, 2, 3 (first x) | 4·10⁻³¹, with \|ℛ\| = 0.118 and \|𝒞_k\| = 0.181, 0.220, 0.017 |
| `series.py` 1 | Observation M19, four formulas, to q³⁰⁰ | hold |
| 2 | the three relations used in Lemma P93, to q³⁰⁰ | hold |
| 4 | the two series in Q for k = 2, j = 1, forty coefficients | listed |
| `average.py` | Observation M20; 𝒰_μ at μ = Q^{1/2}, −1 against Ĝ^{(2)}, Ĝ^{(3)}; 𝒰_{μQ} = 𝒰_μ | 8·10⁻²⁵; 1.4·10⁻²⁴; 4·10⁻²⁵ |

In `special.py` part 3 the false theta functions are evaluated from the formulas of Observation M19 and the mock theta functions from their definitions; the reference is the sum over the poles with F and the residues, as in `family.py` of v110. Trap: Y₀^{m+½} must be e^{−2πub(m+½)}; the principal power of e^{−2πub} has the wrong sign at these u.

---

## 6. Open

1. (†) of v108.
2. The series in Q of the corrections at the special points (§2 Remark 4). For the two series of §2 Remark 4: analysed in v113, with remainders that are not identified (details in §2 Remark 4).
3. Proofs of Observation M19 (or a reference) and of Observation M20.
4. The table of §0 item 3 for k = 1, N = 1; the comparison of the three pairs with the permutations of v86 under x ↦ x + 1.
5. The law of Theorem 91 for the averaged family (§3 Remark 2).
6. Independent check of v109, v110 and this addendum.

---

## 7. Scripts

`psi_star/v111/`: `special.py` (log `run_log.txt`; 8 minutes), `series.py` (log `run_log_series.txt`), `average.py` (log `run_log_average.txt`); `README.md`.
