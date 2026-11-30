-- Prove2me | Theorems.hex_e4.hex_4b.Thm_LateralTheory_E_CurveKrullDim_curveNotPoint
-- name    : LateralTheory.E.CurveKrullDim.curveNotPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:54.369001+00:00
-- url     : https://prove2.me/theorems/e44bc1c4-8a15-5569-a562-ef6dd215174f
-- title:
--   Curve Krull Dim: curve Not Point
-- statement:
--   The Curve Krull Dim construction uses the curve Not Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDim.lean#L54-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDim.lean#L54-L81

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_bb.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDimTopology
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_8c.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 Set Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.CurveKrullDim

theorem LateralTheory.E.CurveKrullDim.curveNotPoint : LeafCurveNotPoint := by sorry
