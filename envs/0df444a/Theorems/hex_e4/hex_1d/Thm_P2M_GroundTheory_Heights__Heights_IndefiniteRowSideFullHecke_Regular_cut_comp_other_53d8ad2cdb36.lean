-- Prove2me | Theorems.hex_e4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_cut_comp_other_53d8ad2cdb36
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_cut_comp_other_53d8ad2cdb36
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:15.351856+00:00
-- url     : https://prove2.me/theorems/e41d1721-1361-5fbd-8eb6-e56b2b8b51e8
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular cut comp other 53d8ad2cdb36: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular cut comp other 53d8ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular cut comp other 53d8ad2cdb36 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Regular cut comp other 53d8ad2cdb36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/IsOpenKappaOpenNeighbourhood.lean#L491-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/IsOpenKappaOpenNeighbourhood.lean#L491-L494

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular
open MeasureTheory Metric Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (polyMax Mollifier molli regMax coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot IsCompatChart maMeasure)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
open ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_cut_comp_other_53d8ad2cdb36 (j k : Fin 2) (hjk : j ≠ k) :
    projLineCutoff j ∘ (p1.chart k).symm = fun y => cutG ((‖y 0‖ ^ 2)⁻¹) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Regular».«cut_comp_other» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_cut_comp_other_53d8ad2cdb36
