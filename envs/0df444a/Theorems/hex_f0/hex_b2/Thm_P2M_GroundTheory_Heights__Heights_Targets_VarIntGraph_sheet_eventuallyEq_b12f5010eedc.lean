-- Prove2me | Theorems.hex_f0.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_sheet_eventuallyEq_b12f5010eedc
-- name    : P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_sheet_eventuallyEq_b12f5010eedc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:42.002679+00:00
-- url     : https://prove2.me/theorems/f0b22c67-d201-56e6-88a0-57453f3074c1
-- title:
--   P2 M Ground Theory Heights  Heights Targets Var Int Graph sheet eventually Eq b12f5010eedc: P2 M Ground Theory Heights  Heights Targets Var Int Graph sheet eventually Eq b12f5010eedc
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Var Int Graph sheet eventually Eq b12f5010eedc construction uses the P2 M Ground Theory Heights  Heights Targets Var Int Graph sheet eventually Eq b12f5010eedc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L130-L140

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Theorems.hex_20.hex_11.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_sheet_eventuallyEq_f5b44630f2f2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Matrix Filter Topology
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartInt chartDens chartAbsDens sheetSum IsSheetAt)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet fibre IsFiniteProjection projHom pullback linPoly)
open GroundTheory.Heights₂.Heights.Targets.VarIntGraph
variable {n e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_sheet_eventuallyEq_b12f5010eedc {m : ℕ} {K : Ideal (MvPolynomial (Fin m) ℂ)} {B : Matrix (Fin e) (Fin m) ℂ}
    {z : Fin m → ℂ} {s t : (Fin e → ℂ) → Fin m → ℂ} (hs : IsSheetAt K B z s) (ht : IsSheetAt K B z t) :
    s =ᶠ[𝓝 (B *ᵥ z)] t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«VarIntGraph».«sheet_eventuallyEq» := P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_sheet_eventuallyEq_b12f5010eedc
