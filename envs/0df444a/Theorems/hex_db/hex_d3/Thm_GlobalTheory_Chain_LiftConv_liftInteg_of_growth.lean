-- Prove2me | Theorems.hex_db.hex_d3.Thm_GlobalTheory_Chain_LiftConv_liftInteg_of_growth
-- name    : GlobalTheory.Chain.LiftConv.liftInteg_of_growth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:19:56.762077+00:00
-- url     : https://prove2.me/theorems/dbd3e7d9-dc3e-58a1-b1cd-8a2d701bcc42
-- title:
--   Lift Conv: lift Integ of growth
-- statement:
--   The Lift Conv construction uses the lift Integ of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOnOfRapidDec.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOnOfRapidDec.lean#L55-L60

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftConv
variable {D : D7} {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f : WO V W → ℂ}

theorem GlobalTheory.Chain.LiftConv.liftInteg_of_growth (hP : GlobalTheory.Published.CuspRapidDecay) (D : D7) (hG : GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth.ThetaGrowth D) :
    LiftInteg D := by sorry
