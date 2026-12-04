-- Prove2me | Theorems.hex_e3.hex_e9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PseudoCoefficientSeparation_exists_data_rank_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.exists_data_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:18.146491+00:00
-- url     : https://prove2.me/theorems/e3e99e94-ef92-5544-85af-4e999f5ed02e
-- title:
--   Pseudo Coefficient Separation: exists data rank one
-- statement:
--   The Pseudo Coefficient Separation construction uses the exists data rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PseudoCoefficientSeparation.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PseudoCoefficientSeparation.lean#L48-L60

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (UJ)
open Formalism.MainNotions.S (IsURepOn UJset allPos)
open GlobalTheory.Dec (HasInfChar IsSqIntIrr UEquiv)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open GlobalTheory.OpTrace (HasTrace repOp)
open GlobalTheory.RealInd (IsIrrAdm groupRep)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation

theorem GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.exists_data_rank_one (μ : Measure (UJ (allPos 1))) [μ.IsHaarMeasure] :
    HasWideGaps (fun _ : Fin 1 => (0 : ℤ)) ∧
      ∃ hD : IsDiscreteWithInfChar (allPos 1) (fun _ => 0) fun _ => ContinuousLinearMap.id ℂ ℂ,
        ∃ f, IsPseudoCoeff (ujMat (allPos 1)) μ (ujRep hD.1.2.2.1) f ∧
          ∃ hπ : IsIrrAdm (allPos 1) fun _ => ContinuousLinearMap.id ℂ ℂ,
            HasTrace (repOp (groupRep (allPos 1) hπ.2.1.1) μ f) 1 := by sorry
