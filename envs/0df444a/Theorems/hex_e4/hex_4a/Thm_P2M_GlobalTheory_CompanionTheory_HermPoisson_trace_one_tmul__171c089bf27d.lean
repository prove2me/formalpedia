-- Prove2me | Theorems.hex_e4.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_HermPoisson_trace_one_tmul__171c089bf27d
-- name    : P2M_GlobalTheory_CompanionTheory_HermPoisson_trace_one_tmul__171c089bf27d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:48:11.788166+00:00
-- url     : https://prove2.me/theorems/e44ad692-431e-5fc1-8958-a5bf2a3008b1
-- title:
--   P2 M Global Theory Companion Theory Herm Poisson trace one tmul  171c089bf27d: P2 M Global Theory Companion Theory Herm Poisson trace one tmul  171c089bf27d
-- statement:
--   The P2 M Global Theory Companion Theory Herm Poisson trace one tmul  171c089bf27d construction uses the P2 M Global Theory Companion Theory Herm Poisson trace one tmul  171c089bf27d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousHalfTr.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousHalfTr.lean#L27-L29

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {r : ℕ}
variable {F E A : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [CommRing A] [Algebra F A]

theorem P2M_GlobalTheory_CompanionTheory_HermPoisson_trace_one_tmul__171c089bf27d (e : E) :
    Algebra.trace A (A ⊗[F] E) ((1 : A) ⊗ₜ[F] e) = algebraMap F A (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«CompanionTheory».«HermPoisson».«trace_one_tmul'» := P2M_GlobalTheory_CompanionTheory_HermPoisson_trace_one_tmul__171c089bf27d
