-- Prove2me | Theorems.hex_ec.hex_76.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_subst_lt
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.subst_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:48.080413+00:00
-- url     : https://prove2.me/theorems/ec76c34f-4c19-4daf-b4c3-832861943d7e
-- title:
--   QGal: subst lt
-- statement:
--   The QGal construction uses the subst lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L55-L60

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

theorem GlobalTheory.CompanionTheory.LTPer.QGal.subst_lt {a : PowerSeries C} (ha : PowerSeries.HasSubst a) (π : R) (q : ℕ) :
    (PowerSeries.subst a (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) : PowerSeries C)
      = PowerSeries.C (algebraMap R C π) * a + a ^ q := by sorry
