# Mock theta search: addendum v39 (the sign twist at the fixed point: half determined, on both sides of the real axis)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 3 of v38, the other side of the sign twists, where the false–mock frameworks make no prediction (`docs/related-dual-false-theta.md`, section on Cheng et al.). Result: the question "what is the other side" has no single answer here, for a precise structural reason, and that structure also gives new exact statements above the axis. Scripts and output are in `psi_star/v39/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v39/check_v39.py`, own code: the kernel and kernel-free integrals, the line choice and the continuation below the axis of my v38 check, own series u, v, A₀, A₁, A₂; a spot check).
- Above the axis, at τ = 0.3 + 0.8i and −0.4 + 0.6i:
  - the law w = N + M·w(r̃) to 2·10⁻²⁰;
  - trace E and det E + 1 to 6·10⁻²¹;
  - D₊ = M·D₊′ to 9·10⁻²⁰.
- Below the axis, at τ = 0.6 − 0.7i and −0.3 − 0.9i:
  - trace E and det E + 1 to 5·10⁻²¹;
  - M·V(R̃) = ρ·V(R) to 7·10⁻²¹.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v39/check_further_v39.py`, the integrals and the continuation of my check_v38.py, check_v39.py; 30 digits):* below the axis at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.1 − 0.5i: Proposition T (i) (≤ 7·10⁻²¹), (ii) det M = −x·R^{4/3}·R̃^{−4/3} with x = 1/τ (≤ 2.3·10⁻²⁰), (iii) trace and determinant of E and E·V(R) = V(R) (≤ 3.4·10⁻²⁰); Observation T, (1 + E)(N + M·N′) = 0 with |N + M·N′| between 0.06 and 0.25 (≤ 2.8·10⁻²⁰), and the continued law for w_c = ¾N + ¼E·N + ½M·N′ (≤ 7.7·10⁻²¹). The proof of Proposition T (steps 1–5) and the two-line proof of Observation T were read.

Proposition H, the proof of Proposition S and the power-series fit were read, not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics).

Notation of v35, v38. Im τ ≠ 0, τ ∈ ℂ \ (−∞, 0]; r = e^{πiτ}, r̃ = e^{−πi/τ}, q = r², p = r̃, b = √τ. Below the axis R = 1/r, R̃ = 1/r̃. A prime means "at −1/τ": N′ = N(−1/τ), M′ = M(−1/τ).

---

## 0. Summary

1. **The setting.** z = −1 is the origin a₀ = 0 of the Jacobi variable and is fixed by the whole group. At the fixed type y = −q^{1/2} the point (a₀, κ) = (0, 0) is fixed by S. Its pair of series is

     u(r) = Σ (−1)ⁿ r^{n²+n} (−r; r²)ₙ,  v(r) = Σ (−1)ⁿ r^{n²+3n} (−r; r²)ₙ,  w = (u, v)ᵀ,

   the sign twists of the φ-type; the dual series of ψ₁\* are u(−p), v(−p). Theorem Y′ gives the law w(r) = N(τ) + M(τ)·w(r̃) with N two kernel integrals and M a 2 × 2 matrix of kernel-free state integrals. Unlike at the mock points, M is not elementary.
2. **The doubled law is a reflection (proved on both sides).** E = M·M′ satisfies E² = 1 with trace 0, on both sides. For the mock pair of v36, E = +1 above the axis and E = −1 below.
3. **Consequences on both sides (Proposition H, proved; below the axis its solvability condition is verified, not proved).** The law is solvable, w_c = ¾N + ¼E·N + ½M·N′ is a solution made of state integrals alone, and the solutions are w_c plus the homogeneous ones, which form a one-function family along the (+1)-eigenvector of E. The component along the (−1)-eigenvector is determined.
4. **Above the axis (proved).** u and v are state integrals up to one scalar:

     w(r) = w_c(τ) + f(τ)·D₊(τ),  f(−1/τ) = f(τ),

   with an explicit homogeneous solution D₊ = r^{−1/12}·(r²;r²)∞·(A₁(r), −A₂(r)/r) made of two Nahm-type sums, and (1 − E)·w = N + M·N′.
5. **Below the axis (proved; the solvability condition verified).** The homogeneous direction is V(R) = (A₁(R), R·A₀(R)), with M·V(R̃) = ρ·V(R), ρ = e^{3πi/4}·τ^{−1/2}·R^{1/6}·R̃^{−1/6}. So the continued law has a one-function family of solutions, and the argument of Costin–Dunne–Saraeb does not select one. Power-series solutions in R exist numerically, and they are not unique.
6. **Reading.** A mock pair is free above the axis (two homogeneous directions) and rigid below (none). The sign twist has one free and one rigid direction on each side. In this sense it is half of each kind, which is a structural form of the remark that ψ₁\* lies outside the false/mock dichotomy.
7. **Not done.** A normalisation (growth at the other cusps) that would single out one solution below the axis. What the scalar f is. (v57 describes the solutions below the axis, verified numerically; see the end of §4.)

---

## 1. The law at the fixed point

Theorem Y′ of v35 (k = 0) at (a, c₀, x) = (½, −τ/2, τ) and at a + τ. There κ = 0, w̃ = −1, T = 1, a₁ = (1 + τ)/2, z = −1 resp. −q, the dual series are 𝔉(−1, −p; p²) = u(p), 𝔉(−p², −p; p²) = v(p), and ν = (i/b)·q^{1/48}·p^{−1/24} does not depend on a (as in v36 §1). So, for Im τ > 0:

  w(r) = N(τ) + M(τ)·w(r̃),  N = ν·( J(a₁/b), J((a₁ + τ)/b) )ᵀ,  M = ν·[ I((a₁ − 1)/b), −p·I(a₁/b) ; I((a₁ + τ − 1)/b), −p·I((a₁ + τ)/b) ],

J the kernel integral with kernel 1/(1 − e^{2πs/b}) on a line between −i·b and 0, I the kernel-free state integral. The arguments of I are (b − 1/b)/2, (b + 1/b)/2, (3b − 1/b)/2, (3b + 1/b)/2: half-lattice points, where I is not a pure power. N and M are holomorphic on the cut plane ℂ \ (−∞, 0] (v35).

(proved by Theorem Y′; verified to 3·10⁻²⁰ at three points.)

**ψ₁\* itself.** Theorem Z at a = ½ reads ψ₁\*(q) = P·[J(1/(2b)) − I(−1/(2b))·u(−p) + p·I(1/(2b))·v(−p)] with the integrals of the type y = −q (𝒲(1; p) = u(−p), 𝒲(p²; p) = v(−p)). So everything below about the pair (u, v) carries over to ψ₁\* through this formula, as §3 of v38 did for ψ₁.

---

## 2. Laws whose double is an involution

**Proposition H (proved).** Let N be a vector and M an invertible matrix, functions on a half-plane, such that E := M·M′ satisfies E² = 1. Consider the law G = N + M·G′.

- (i) Every solution satisfies (1 − E)·G = N + M·N′.
- (ii) A solution exists if and only if (1 + E)·(N + M·N′) = 0, and then G_c := ¾N + ¼E·N + ½M·N′ is one.
- (iii) The solutions are G_c + D with D = M·D′; such D satisfy D = E·D.
- (iv) E = −1: the solution is unique, G_c = ½(N + M·N′) (Proposition X of v38). E = +1: the condition is N + M·N′ = 0, G_c = ½N, and D is restricted only by D = M·D′.

Proof. (i) Insert the law at −1/τ into the law at τ. (ii) Necessity: multiply (i) by 1 + E. With E′ := M′·M one has M·E′ = E·M, so N + M·G_c′ = N + ¾M·N′ + ¼E·M·N′ + ½E·N, and G_c − N − M·G_c′ = −¼(1 + E)(N + M·N′). (iii) Differences of solutions; D = M·D′ = M·M′·D. (iv) Special cases. ∎

So the eigenvalues of E decide: a direction with eigenvalue −1 is rigid, a direction with eigenvalue +1 is free.

---

## 3. Above the axis

Let A₁(t) = Σ_{m≥0} ε_m·t^{m(m+1)/2}/(t²;t²)_m with signs ε = (+, +, −, −) of period 4, and A₂(t) = Σ ε′_m·t^{m(m+3)/2}/(t²;t²)_m, A₀(t) = Σ ε′_m·t^{m(m−1)/2}/(t²;t²)_m with ε′ = (+, −, −, +). Put

  D₊(τ) = r^{−1/12}·(r²;r²)∞·( A₁(r), −A₂(r)/r )ᵀ.

**Proposition S (proved, given Theorem 26).** For Im τ > 0:

- (i) E = M·M′ has the eigenvalues +1 and −1 (trace 0, determinant −1).
- (ii) D₊ = M·D₊′, and D₊ spans the (+1)-eigenspace of E.
- (iii) (1 − E)·w = N + M·N′: the component of w in the (−1)-eigenspace is ½(N + M·N′), state integrals alone.
- (iv) w = w_c + f·D₊ with w_c = ¾N + ¼E·N + ½M·N′ and a scalar function f with f(−1/τ) = f(τ).

Proof. Let 𝐡(P) be the lower right 2 × 2 block of the frame, P = (½, −τ/2, τ); S·P is the same point at −1/τ. The lower right blocks of Theorem 26 (S) read K₂·𝐡(S·P)·R₂·B = δ·𝐡(P), with B the block of 𝐒_y. At this point R₂·B = Mᵀ (w̃ = −1, T = 1), K₂ = k·[1, −1; 1, 1] with k = −i/2, and δ = δ_y = q^{−1/12}·p^{1/6}/(b·√2). Transposed: M·𝐡(S·P)ᵀ = (δ/(2k))·𝐡(P)ᵀ·[1, −1; 1, 1]. The vectors c_± = (1, ±i)ᵀ are eigenvectors of [1, −1; 1, 1] with eigenvalues 1 ∓ i. So

  M·𝐡(S·P)ᵀ·c_± = λ_±·𝐡(P)ᵀ·c_±,  λ_± = (1 ∓ i)·δ/(2k) = (i ± 1)·δ.

Since b·b′ = i above the axis and the powers of q, p cancel, δ·δ′ = −i/2, hence λ₊·λ₊′ = (2i)·(−i/2) = 1 and λ₋·λ₋′ = (−2i)·(−i/2) = −1. This gives (i), with eigenvectors 𝐡(P)ᵀ·c_±. (ii) λ₊ = e^{πi/4}·τ^{−1/2}·q^{−1/12}·p^{1/6} = g(τ)/g(−1/τ) for g = q^{−1/12}·η(τ) = r^{−1/12}·(r²;r²)∞, so g·𝐡(P)ᵀ·c₊ is a homogeneous solution. With ζ₁ = i·r^{1/2} and μ = −i/r the entries of 𝐡(P)ᵀ·c₊ are (1 + i)·A₁(r) and −(1 + i)·A₂(r)/r. (iii) Proposition H (i). (iv) Proposition H: w − w_c is homogeneous, so it lies in the (+1)-eigenspace, w − w_c = f·D₊; then f·D₊ = M·f′·D₊′ = f′·D₊. ∎

Remarks.

- **What is new in (iv).** u and v are expressed by state integrals at τ and −1/τ, up to one S-invariant scalar f times explicit Nahm-type sums. At the three test points f = 0.3779 − 0.0101i, 0.3839 + 0.0382i, 0.5625 + 0.0228i; I did not identify it. Since w is 2-periodic and w_c is not, f satisfies a second, inhomogeneous relation under τ → τ + 2 with state-integral data.
- **The mock points in the same language.** There M = c·𝒮 is elementary and E = c·c′, a scalar: +1 above the axis, where the law leaves both directions free, and −1 below, where it leaves none.

---

## 4. Below the axis

(Revised on the same day: parts (i) and (iii) of the former "Observation T" are now proved, as Proposition T; part (ii) stays an observation.)

Let Im τ < 0 and x = 1/τ, which lies above the axis; b\* = √x = 1/b. The nomes at the modulus x are 𝔮 = e^{2πix} = R̃² and 𝔭 = e^{−πi/x} = R. Fractional powers: R^α = e^{−πiατ}, R̃^α = e^{πiα/τ}, 𝔮^α = R̃^{2α}, 𝔭^α = R^α.

**Proposition T (proved, given Theorem 20 of v30).** For Im τ < 0:

- (i) M(τ)·V(R̃) = ρ(τ)·V(R) with V(t) = (A₁(t), t·A₀(t))ᵀ and ρ = e^{3πi/4}·τ^{−1/2}·R^{1/6}·R̃^{−1/6};
- (ii) det M(τ) = −x·R^{4/3}·R̃^{−4/3};
- (iii) E = M·M′ has the eigenvalues +1 and −1 (trace 0, determinant −1), and V(R) spans the (+1)-eigenspace.

Proof. *Step 1: the modulus 1/τ.* The kernel-free integral depends on the modulus only through Φ_b = Φ_{1/b}, and a line admissible for b is admissible for 1/b; so I(u; τ) = I(u; x) (v30, Proposition Q). The four arguments of I in M are (1 − x)/(2b\*), (1 + x)/(2b\*), (3 − x)/(2b\*), (3 + x)/(2b\*): with α = (1 − x)/2 they are α/b\*, (α + x)/b\*, (α + 1)/b\*, (α + 1 + x)/b\*. Also p(τ) = e^{−πix} = 𝔮^{−1/2}. In the notation of v30 at the modulus x, with 𝒾₀(a) = i·P·e^{−πia}·I(a/b\*), 𝒾₁(a) = i·P·e^{−πia}·I((a − 1)/b\*) and B(a) = [𝒾₀(a), 𝒾₀(a + x); 𝒾₁(a), 𝒾₁(a + x)], this is

  M(τ) = c₁·Π·B(α + 1)·σ,  c₁ = ν(τ)/(i·P(x)·e^{−πi(α+1)}),  Π = [0, 1; 1, 0],  σ = diag(1, −1).

*Step 2: Theorem 20.* Its lower right blocks give B(a) = δ(a)·M̃(a)·𝐡(a), with 𝐡(a) = [H(ζ), μH(ζ𝔮^{1/2}); H(−ζ), −μH(−ζ𝔮^{1/2})] (ζ = e^{πia}, μ = 𝔮^{−3/4}/ζ, nome 𝔮) and M̃(a)⁻¹ = [H̃_e(ζ̃𝔭²), ζ̃⁻¹𝔭^{−1/2}H̃_o(ζ̃𝔭); H̃_o(ζ̃𝔭²), ζ̃⁻¹𝔭^{−1/2}H̃_e(ζ̃𝔭)] (ζ̃ = e^{πia/x}, nome 𝔭²). So

  M(τ) = c₁·δ·Π·M̃(α + 1)·𝐡(α + 1)·σ:

a matrix of series in R times a matrix of series in R̃.

*Step 3: the right factor.* At a = α + 1 = (3 − x)/2: ζ = −i·R̃^{−1/2}, μ = i/R̃, ζ𝔮^{1/2} = −i·R̃^{1/2}. Put g_± = H(±ζ) = Σ (∓i)ᵐ·R̃^{m(m−1)/2}/(R̃²;R̃²)_m and h_± = H(±ζ𝔮^{1/2}) = Σ (∓i)ᵐ·R̃^{m(m+1)/2}/(R̃²;R̃²)_m. Since ε_m = Re((1 − i)·iᵐ) and ε′_m = Re((1 + i)·iᵐ): A₁(R̃) = ½[(1 − i)h₋ + (1 + i)h₊], A₀(R̃) = ½[(1 + i)g₋ + (1 − i)g₊]. Then the two entries of 𝐡·σ·V(R̃) are g₊A₁ − i·h₊A₀ = ½(1 − i)(g₊h₋ + g₋h₊) and g₋A₁ + i·h₋A₀ = ½(1 + i)(g₊h₋ + g₋h₊). By det 𝐡 = −2μ (Lemma W of v30), g₊h₋ + g₋h₊ = 2. Hence 𝐡(α + 1)·σ·V(R̃) = (1 − i)·(1, i)ᵀ.

*Step 4: the left factor.* At a = α + 1: ζ̃ = −i·R^{−3/2}, ζ̃𝔭 = −i·R^{−1/2}, ζ̃𝔭² = −i·R^{1/2}, ζ̃⁻¹𝔭^{−1/2} = i·R. With e₁, o₁ the even and odd parts of H(·; R²) at −i·R^{−1/2} and e₂, o₂ at −i·R^{1/2}: M̃⁻¹ = [e₂, iR·o₁; o₂, iR·e₁], of determinant iR·(e₁e₂ − o₁o₂) = iR (Lemma W). So M̃ = [e₁, −o₁; i·o₂/R, −i·e₂/R] and M̃·(1, i)ᵀ = (e₁ − i·o₁, (e₂ + i·o₂)/R)ᵀ. Term by term e₁ − i·o₁ = A₀(R) and e₂ + i·o₂ = A₁(R). Hence Π·M̃(α + 1)·(1, i)ᵀ = V(R)/R.

*Step 5: the constants.* ν(τ) = i·b\*·𝔮^{1/48}·𝔭^{−1/24} and e^{πi(α+1)} = −i·𝔮^{−1/4} give c₁ = −i·√2·x·𝔮^{−1/16}; the formula of v30 for δ at a = (3 − x)/2 gives δ = −i·𝔮^{−1/48}·𝔭^{7/6}/(2b\*). So c₁·δ = −(b\*/√2)·𝔮^{−1/12}·𝔭^{7/6}, and with steps 3, 4: M·V(R̃) = (1 − i)·c₁·δ·R⁻¹·V(R), where (1 − i)·c₁·δ/R = e^{3πi/4}·b\*·𝔮^{−1/12}·𝔭^{1/6} = ρ. This is (i). (ii) det M = (c₁δ)²·det Π·det M̃·det 𝐡·det σ = (c₁δ)²·(−1)·(iR)⁻¹·(−2i/R̃)·(−1) = −x·R^{4/3}·R̃^{−4/3}. (iii) Under τ → −1/τ, x becomes −1/x and R, R̃ are exchanged. So det E = (−x)·(1/x) = −1. Below the axis τ^{1/2}·(−1/τ)^{1/2} = −i, so ρ·ρ′ = e^{3πi/2}·i = 1, and E·V(R) = M·ρ′·V(R̃) = V(R). An eigenvalue +1 and determinant −1 give the eigenvalues ±1. ∎

**Observation T (verified here, 20 digits, three τ with Im τ < 0; proved, given Theorem 45 of v61: see the proof below).** (1 + E)(N + M·N′) = 0, and w_c = ¾N + ¼E·N + ½M·N′ satisfies the continued law (to 4·10⁻²⁰). This is a statement about the kernel integrals, for which the route through the modulus 1/τ gives nothing: there is no frame below the axis.

*Proof (added 4 Dec 2026).* The first statement is Theorem 45 (iii) of `addendum-v61.md` (proved, given Theorems 20, 37, 38). The second follows from the first by a computation that uses only E = M·M′ and E′ = M′·M, hence M·E′ = E·M: with w_c = ¾N + ¼E·N + ½M·N′, N + M·w_c′ − w_c = ¼(1 + E)(N + M·N′).

By Proposition H the solutions of the continued law are therefore

  G = w_c + s·V(R),  s(τ) = ρ(τ)·s(−1/τ),

a one-function family. (V was first found from the structure used in the proof, and ρ by a fit of three parameters to three points.)

**No selection by the law.** For the mock pair the continued law has one solution, and that solution is the false theta pair (v38). Here it has many. An exploratory fit (`s2_fit.py`) shows that solutions which are power series in R exist: with polynomials of degree 4, 6, 8 the residual of the law at 14 points is 2·10⁻⁶, 8·10⁻⁹, 2·10⁻¹¹, the size of the truncation; and one singular value of the system goes to zero at the same rate, so such solutions are not unique. What would select one is a condition at the other cusps, as in the minimal-growth normalisations of Costin–Dunne–Saraeb inside the disc. I did not find it here. v57 describes the solutions below the axis (added 30 Nov 2026; all of it verified numerically, not proved): the rigid component is ½t(R)·V₋(R) with an explicit series t, and the free component is ½[s₀(R) + R^{1/8}(−R;R²)∞·Y]·V(R) with Y any mock modular form whose shadow is the weight-3/2 theta function of the character (−2/·); the false theta function behind it is the leading term of μ₋ (v41). Observation T follows from this description.

---

## 5. Numerical checks (`psi_star/v39/run_log.txt`, `fit_log.txt`)

| check | result |
|---|---|
| the law w = N + M·w(r̃) at τ = 0.3 + 0.8i, −0.4 + 0.6i, 0.9 + 0.5i | ≤ 3.4·10⁻²⁰ |
| above: trace E, det E + 1 | ≤ 1.5·10⁻²⁰ |
| above: D₊ − M·D₊′ (entries of D₊ up to 15) | ≤ 1.9·10⁻¹⁹ |
| above: (1 − E)w − (N + M·N′); (1 + E)(N + M·N′); w_c − N − M·w_c′ | ≤ 7·10⁻²⁰ |
| above: f from the first and from the second component; f at −1/τ | 13 digits shown agree, at all three points |
| below (τ = 0.6 − 0.7i, 1.1 − 0.5i, −0.3 − 0.9i): trace E, det E + 1 | ≤ 4·10⁻²⁰ |
| below: (1 + E)(N + M·N′); w_c − N − M·w_c′ | ≤ 4·10⁻²⁰ |
| below: M·V(R̃) − ρ·V(R) | ≤ 4.3·10⁻²¹ |
| proof of Proposition T, steps 3 and 4: the two series identities, 30 digits, three x (`proof_log.txt`) | ≤ 2·10⁻²⁹ |
| proof, steps 1, 2 and 5: the factorisation of M below the axis; the closed forms of c₁δ and ρ; det M | ≤ 9·10⁻²⁰ (entries of M up to 19) |
| fit of power series in R below the axis, degrees 4, 6, 8 (16-digit data, double-precision least squares) | residuals 2.2·10⁻⁶, 7.5·10⁻⁹, 1.6·10⁻¹¹; smallest singular value 4·10⁻⁴, 1.4·10⁻⁶, 5·10⁻⁹ |

---

## 6. Open

1. **A normalisation below the axis.** Which solution w_c + s·V has the right behaviour at the cusps (finite radial limits at roots of unity, as ψ₁\* has above)? The homogeneous solutions are known explicitly, so this is a question about the growth of w_c and of s·V at rational points. v57 describes the solutions below the axis (verified numerically, not proved; see the end of §4).
2. **The scalar f.** It is S-invariant and has an explicit inhomogeneous law under τ → τ + 2. Is it a known function? Its values are in the log.
3. **A proof of Observation T** (the solvability condition below the axis). The eigenvalue statements are proved; this part concerns the kernel integrals and has no frame to lean on.
4. **Other fixed points.** The same analysis applies at any point of the family that some element of the group fixes. The mock points and the origin are the first two cases.
5. Unchanged: the items of v38 §7.

**Later remark (v40).** Item 2 is answered in part in `docs/addendum-v40.md`: f = ½[g(τ) + g(−1/τ)] with g = ½·r^{1/12}·σ(r) for one explicit integer q-series σ, and w = ½(N + M·N′) + g·D₊. The series σ itself is not identified.

---

## 7. Scripts (`psi_star/v39/`)

- `s1_twist.py [a b] [digits]`: the checks above and below the axis (about 3 minutes); output in `run_log.txt`.
- `s2_fit.py`: the exploratory fit; output in `fit_log.txt` (about 1 minute).
- `p1_proof.py [a b]`: the steps of the proof of Proposition T; output in `proof_log.txt` (about 1 minute).
- `twist.py`: the series u, v; N and M at a modulus in either half-plane; the Nahm-type sums; D₊ and V.
- `other.py` (v38), `common.py`, `a1_formula.py` (v30): unchanged. `README.md`.
