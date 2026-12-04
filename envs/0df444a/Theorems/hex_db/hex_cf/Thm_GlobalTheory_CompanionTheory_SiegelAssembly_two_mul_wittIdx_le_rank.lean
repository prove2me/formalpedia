-- Prove2me | Theorems.hex_db.hex_cf.Thm_GlobalTheory_CompanionTheory_SiegelAssembly_two_mul_wittIdx_le_rank
-- name    : GlobalTheory.CompanionTheory.SiegelAssembly.two_mul_wittIdx_le_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:15:26.194262+00:00
-- url     : https://prove2.me/theorems/dbcf11dd-0fd4-5594-a2ad-96b1783f300f
-- title:
--   Siegel Assembly: two mul witt Idx le rank
-- statement:
--   The Siegel Assembly construction uses the two mul witt Idx le rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsThetaIntLtTopOfEqZero.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsThetaIntLtTopOfEqZero.lean#L41-L46

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Definitions.hex_ed.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelAssembly

theorem GlobalTheory.CompanionTheory.SiegelAssembly.two_mul_wittIdx_le_rank {E : Type} [Field E] [NumberField E] [StarRing E] (B : HSpace E) :
    2 * Formalism.MainNotions.SchurIrreducible.wittIdx B ≤ B.rank := by sorry
