-- Prove2me | Theorems.hex_e2.hex_d7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ContractionTensorModels_contrTensorModels_of
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels.contrTensorModels_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:36.630667+00:00
-- url     : https://prove2.me/theorems/e2d7daa4-af43-59bc-9952-5d0f350e08c4
-- title:
--   Contraction Tensor Models: contr Tensor Models of
-- statement:
--   The Contraction Tensor Models construction uses the contr Tensor Models of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ContractionTensorModels.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ContractionTensorModels.lean#L107-L109

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels.contrTensorModels_of (h : ContrTensor) : ContrTensorModels := by sorry
