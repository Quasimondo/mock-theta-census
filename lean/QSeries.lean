module

public import QSeries.Irrationality.Basic
public import QSeries.Irrationality.Pade
public import QSeries.Irrationality.Eisenstein
public import QSeries.Ball.Basic
public import QSeries.Ball.Series
public import QSeries.Identities.RogersSzego
public import QSeries.Identities.Mehler
public import QSeries.Identities.RogersFine
public import QSeries.Identities.Pade
public import QSeries.Cyclotomic.Window
public import QSeries.Cyclotomic.Factors
public import QSeries.Cyclotomic.QPochhammer
public import QSeries.Cyclotomic.Product
public import QSeries.Cyclotomic.Divisor
public import QSeries.Cyclotomic.Totient
public import QSeries.Cyclotomic.Degree
public import QSeries.Cyclotomic.LogBound
public import QSeries.Cyclotomic.Pade
public import QSeries.Analytic.QPochhammerInf
public import QSeries.Analytic.RealBounds
public import QSeries.Analytic.RootOfUnity
public import QSeries.Analytic.FormalToAnalytic
public import QSeries.Identities.QGauss
public import QSeries.Identities.QPochhammerSplit
public import QSeries.Identities.Theta
public import QSeries.Identities.Expand
public import QSeries.Identities.LaurentLeading
public import QSeries.Identities.FalseTheta
public import QSeries.Identities.SeriesInT
public import QSeries.Identities.JacobiTheta
public import QSeries.Analytic.PeriodicAnnulus
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Identities.QuintupleProduct
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.QPochhammerZeros
public import QSeries.Identities.MacdonaldCn
public import QSeries.Identities.MacdonaldDim
public import QSeries.Identities.MacdonaldWeyl
public import QSeries.Identities.MacdonaldRoots
public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Identities.MacdonaldEval
public import QSeries.Identities.MacdonaldBase
public import QSeries.Identities.BaileyInversion
public import QSeries.Analytic.LaurentUnique
public import QSeries.Analytic.BlochWigner
public import QSeries.Cyclotomic.Transfer
public import QSeries.Identities.ThetaPartialFractions
public import QSeries.Analytic.TsumHolo
public import QSeries.WeightFiltration
public import QSeries.Analytic.LaurentEval
public import QSeries.Modular.ThetaChar
public import QSeries.Modular.ThetaTransform
public import QSeries.Modular.ThetaProduct
public import QSeries.Modular.ThetaQuotient
public import QSeries.Modular.ThetaBounds
public import QSeries.Modular.ThetaCusp
public import QSeries.Modular.EtaTransform
public import QSeries.Analytic.Recurrence
public import QSeries.Analytic.LaurentEvalInv
public import QSeries.Modular.ThetaMixed
public import QSeries.Identities.QHermiteConnection
public import QSeries.Modular.ThetaGauss
public import QSeries.Modular.ThetaCongruence
public import QSeries.Modular.Valence
public import QSeries.Arithmetic.GoldenInt
public import QSeries.Analytic.Hankel
public import QSeries.Modular.ThetaResidue
public import QSeries.Modular.ThetaPairForm
public import QSeries.Modular.ValenceIndex
public import QSeries.Modular.Index840
public import QSeries.Modular.ThetaCount
public import QSeries.Modular.ThetaKron
public import QSeries.Analytic.MidpointCauchy
public import QSeries.Analytic.HankelPath
public import QSeries.Analytic.QuadCauchy
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.RectSum
public import QSeries.Analytic.HankelLift
public import QSeries.Modular.CycloCheck
public import QSeries.Modular.ThetaSign
public import QSeries.Analytic.LaurentEvalExpand
public import QSeries.Analytic.OneSubExp
public import QSeries.Analytic.LaurentEvalZ
public import QSeries.LinearAlgebra.TriangularRank
public import QSeries.LinearAlgebra.SingularMinMax
public import QSeries.LinearAlgebra.GramCert
public import QSeries.Analytic.SqEval
public import QSeries.Analytic.UniformBound
public import QSeries.Analytic.LaplaceQuad
public import QSeries.Analytic.OddRootRadial
public import QSeries.Analytic.ThetaOddRoot
public import QSeries.Analytic.RogersRamanujanEval
public import QSeries.Analytic.RootOfUnityLower
public import QSeries.Analytic.EulerSwap
public import QSeries.Identities.MultisetSeries

/-!
# QSeries

General-purpose Lean 4 results on q-series, irrationality exponents and certified numerics,
extracted from the mock theta census formalisation (`MockTheta`) and cleaned up for reuse.
Depends only on Mathlib and RogersRamanujan. See `QSeries/README.md`.
-/
