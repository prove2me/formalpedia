-- Prove2me | Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:39:01.01984+00:00
-- url     : https://prove2.me/theorems/ea7e98fe-eeb6-4cc2-b2d6-c147158be1a7
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR res res  b0a8af1c3378: P2 M Reciprocity Theory Chart Restriction G DVR res res  b0a8af1c3378
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR res res  b0a8af1c3378 construction uses the P2 M Reciprocity Theory Chart Restriction G DVR res res  b0a8af1c3378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/LBLocal.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/LBLocal.lean#L13-L18

import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378 {X : Scheme.{0}} {U W Z : X.Opens} (h : W ≤ U) (h' : Z ≤ W) (x : Γ(X, U)ˣ) :
    res h' (res h x) = res (h'.trans h) x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«res_res'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
