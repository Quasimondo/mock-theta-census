module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import RogersRamanujan.NumberTheory.QTheory.Bailey

/-!
# Foundations

The q-series foundations come from `AxiomMath/RogersRamanujan` (arXiv:2607.01544):
`qPochhammer a q n` = (a;q)ₙ, `qPochhammerInf a q` = (a;q)_∞ (notation `(a; q)_n`, `(a; q)_∞`
in `open scoped QTheory`), `qChoose q n k` (Gaussian binomial), the q-binomial theorem
(`qPochhammerInf_neg_eq_tsum`, …) and Bailey's lemma (`Bailey.qBaileyLemma`).

Statements of the project are tagged in their docstrings with the addendum and label they
formalise, e.g. `/-- v42, Theorem 32 (a) -/`.
-/

open scoped QTheory

/-- Sanity check that the dependency is wired in: the q-binomial coefficients times the
q-factorials give the q-factorial (from `AxiomMath/RogersRamanujan`). -/
example {R : Type*} [CommRing R] (q : R) : qChoose q 4 2 * (q; q)_2 * (q; q)_2 = (q; q)_4 :=
  qChoose_mul_qPochhammer_mul_qPochhammer (by norm_num)
