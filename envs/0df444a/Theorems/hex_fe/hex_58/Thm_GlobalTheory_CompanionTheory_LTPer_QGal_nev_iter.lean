-- Prove2me | Theorems.hex_fe.hex_58.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_nev_iter
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.nev_iter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:18.264531+00:00
-- url     : https://prove2.me/theorems/fe5891bf-37c4-5b69-9075-13f04f263331
-- title:
--   QGal: nev iter
-- statement:
--   The QGal construction uses the nev iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L105-L113

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.QGal
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]

theorem GlobalTheory.CompanionTheory.LTPer.QGal.nev_iter {y : C} (hy : IsNilpotent y) (π : R) (q : ℕ) (hq : q ≠ 0) {φ : PowerSeries R}
    (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R)
      = PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ) (n : ℕ) :
    nev (ltIter (algebraMap R C π) q n y) φ = ltIter (algebraMap R C π) q n (nev y φ) := by sorry
