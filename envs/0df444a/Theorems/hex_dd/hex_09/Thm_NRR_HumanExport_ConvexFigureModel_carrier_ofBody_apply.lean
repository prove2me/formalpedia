-- Prove2me | Theorems.hex_dd.hex_09.Thm_NRR_HumanExport_ConvexFigureModel_carrier_ofBody_apply
-- name    : NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:16:57.1886+00:00
-- url     : https://prove2.me/theorems/dd0986b8-48cd-5ea2-bf0f-7f8d550f8e41
-- title:
--   Convex Figure Model: carrier of Body apply
-- statement:
--   The Convex Figure Model construction uses the carrier of Body apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/InternalModel.lean#L46-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/InternalModel.lean#L46-L50

import Mathlib
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
set_option autoImplicit true
open Set MeasureTheory
noncomputable section
open NRR NRR.HumanExport
open NRR.HumanExport.ConvexFigureModel
variable {α : Type} [ConvexFigureModel α]

theorem NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
    (K : NRR.Geometry.ConvexBody Plane) :
    ConvexFigureModel.carrier (α := α) (ConvexFigureModel.ofBody K) =
      (K : Set Plane) := by sorry
