module

public import MockTheta.N77BJL7
public import MockTheta.N77BJL25
public import MockTheta.G3Radial
public import MockTheta.G3BoundaryThm
public import MockTheta.M1G3Modular

/-!
# The g₃ paper without the cited hypotheses `g3_JL7`, `g3_JL25`

With `n77_g3_JL7` (identity (7) of Jang–Löbrich, `MockTheta/N77BJL7.lean`) and `n77_g3_JL25`
(their Theorem 2.5, `MockTheta/N77BJL25.lean`) the hypothesis `hJL : g3_JL7` of v238
Lemma P319 (a), Theorem 251 and v242 Theorem 260, and the hypotheses `hJL`, `hJL25 : g3_JL25`
of v238 Corollary 103 and v242 Corollary 104, are discharged.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.G3 MockTheta.M1

/-- **v238 Lemma P319 (a)**, the exact decomposition (4.3), `lemmaP319_a_decomp` without the
hypothesis `g3_JL7`: for every `t > 0`, `g₃(X, Q) − M^ε(q) = −X⁻¹ + X⁻² g̃_t(X, Q) + AL_ε(X, Q)`.

Scope: as in `lemmaP319_a_decomp` (`‖α‖ < 1/6`, `X = ζ_b^a q^A`, `Q = q^B`,
`q = ζ_k^h e^{−t}`), with the identity of Jang–Löbrich proved (`n77_g3_JL7`).

[formalises: v238 Lemma P319 (a, (4.3))] -/
theorem n77_lemmaP319_a_decomp : type_of% (@lemmaP319_a_decomp n77_g3_JL7) :=
  @lemmaP319_a_decomp n77_g3_JL7

/-- **v238 Lemma P319 (a)**: the decomposition (4.3) (`n77_lemmaP319_a_decomp`) and the decay
(4.5) (`lemmaP319_a_decay`).

Scope: as in the parts; no cited hypothesis.

[formalises: v238 Lemma P319 (a)] -/
theorem n77_lemmaP319_a : type_of% @n77_lemmaP319_a_decomp ∧ type_of% @lemmaP319_a_decay :=
  ⟨@n77_lemmaP319_a_decomp, @lemmaP319_a_decay⟩

/-- **v238 Lemma P319**, both parts: (a) (`n77_lemmaP319_a`) and (b) (`lemmaP319_b`).

Scope: as in the parts; no cited hypothesis.

[formalises: v238 Lemma P319] -/
theorem n77_lemmaP319 : type_of% @n77_lemmaP319_a ∧ type_of% @lemmaP319_b :=
  ⟨@n77_lemmaP319_a, @lemmaP319_b⟩

/-- **v238 Theorem 251**, whole, without the hypothesis `g3_JL7`: the radial limit (4.8)
(`theorem251_main`) and its identification for `3 ∣ k′` (`theorem251_3k`), with the identity
of Jang–Löbrich proved (`n77_g3_JL7`).

Scope: assumptions as in `theorem251_main` and `theorem251_3k`; no cited hypothesis.

[formalises: v238 Theorem 251] -/
theorem n77_theorem251 :
    type_of% (@theorem251_main n77_g3_JL7) ∧ type_of% (@theorem251_3k n77_g3_JL7) :=
  ⟨@theorem251_main n77_g3_JL7, @theorem251_3k n77_g3_JL7⟩

/-- **v242 Theorem 260**, the limit, without the hypothesis `g3_JL7` (`theorem260` with the
identity of Jang–Löbrich proved, `n77_g3_JL7`).

Scope: assumptions as in `theorem260`; no cited hypothesis.

[formalises: v242 Theorem 260] -/
theorem n77_theorem260 : type_of% (@theorem260 n77_g3_JL7) :=
  @theorem260 n77_g3_JL7

/-- **v238 Corollary 103**, the limits (`corollary103`), without the hypotheses `g3_JL7` and
`g3_JL25`.

Scope: as in `corollary103`; identity (7) and Theorem 2.5 of Jang–Löbrich are proved
(`n77_g3_JL7`, `n77_g3_JL25`), so no cited hypothesis remains. The modularity of `M^±` is in
`n77_corollary103_modular`; the remark on Rhoades' Question 1.2 is not formalised.

[formalises: v238 Corollary 103 (limits)] -/
theorem n77_corollary103 :
    type_of% (@g3_corollary103 n77_g3_JL7 n77_g3_JL25) ∧
      type_of% (@g3_corollary103_G n77_g3_JL7 n77_g3_JL25) :=
  ⟨@g3_corollary103 n77_g3_JL7 n77_g3_JL25, @g3_corollary103_G n77_g3_JL7 n77_g3_JL25⟩

/-- **v238 Corollary 103**, the limits (`n77_corollary103`) with the modularity of `M^±`
(`m1_Mpm_eq`, `m1_M_eq_H`, `m1_modular_half`, `m1_M_eq`, `m1_modular`), as in
`corollary103_modular`, without the hypotheses `g3_JL7` and `g3_JL25`.

Scope: as in `corollary103_modular`, with no cited hypothesis.

[formalises: v238 Corollary 103] -/
theorem n77_corollary103_modular :
    type_of% @n77_corollary103 ∧ type_of% @m1_Mpm_eq ∧ type_of% @m1_M_eq_H ∧
      type_of% @m1_modular_half ∧ type_of% @m1_M_eq ∧ type_of% @m1_modular :=
  ⟨n77_corollary103, @m1_Mpm_eq, @m1_M_eq_H, @m1_modular_half, @m1_M_eq, @m1_modular⟩

/-- **v242 Corollary 104**, the limits (`corollary104`), without the hypotheses `g3_JL7` and
`g3_JL25`.

Scope: as in `corollary104`; identity (7) and Theorem 2.5 of Jang–Löbrich are proved
(`n77_g3_JL7`, `n77_g3_JL25`), so no cited hypothesis remains.

[formalises: v242 Corollary 104 (limits)] -/
theorem n77_corollary104 : type_of% (@corollary104 n77_g3_JL7 n77_g3_JL25) :=
  @corollary104 n77_g3_JL7 n77_g3_JL25

/-- **v242 Corollary 104**, the limits (`n77_corollary104`) with the modularity of `M^±`, as in
`corollary104_modular`, without the hypotheses `g3_JL7` and `g3_JL25`.

Scope: as in `corollary104_modular`, with no cited hypothesis.

[formalises: v242 Corollary 104] -/
theorem n77_corollary104_modular :
    type_of% @n77_corollary104 ∧ type_of% @m1_Mpm_eq ∧ type_of% @m1_M_eq_H ∧
      type_of% @m1_modular_half ∧ type_of% @m1_M_eq ∧ type_of% @m1_modular :=
  ⟨@n77_corollary104, @m1_Mpm_eq, @m1_M_eq_H, @m1_modular_half, @m1_M_eq, @m1_modular⟩

end MockTheta.N77
