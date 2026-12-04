-- Prove2me | Theorems.hex_e1.hex_26.Thm_PositivityTheory_jumpWindows_AveragingProjection_P_rt
-- name    : PositivityTheory.jumpWindows.AveragingProjection.P_rt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:24:40.822415+00:00
-- url     : https://prove2.me/theorems/e126c6cd-ecb4-55c0-8c95-74d0df0a9a17
-- title:
--   Averaging Projection: P rt
-- statement:
--   The Averaging Projection construction uses the P rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L91-L96

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_97.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.AveragingProjection
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.jumpWindows.AveragingProjection.P_rt (k : GA E a) {φ : XB E a} (h : P ψ φ) : P ψ (Rt E a k φ) := by sorry
