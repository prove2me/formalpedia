-- Prove2me | Theorems.hex_e5.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coord_hyperplane_d3133bb66bdc
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coord_hyperplane_d3133bb66bdc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:06.609183+00:00
-- url     : https://prove2.me/theorems/e5f30b70-1f3e-5ed8-ad85-cd53eb7f8b81
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free volume coord hyperplane d3133bb66bdc: P2 M Ground Theory Heights  Heights Lower Bound Free volume coord hyperplane d3133bb66bdc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free volume coord hyperplane d3133bb66bdc construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free volume coord hyperplane d3133bb66bdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L16-L18

import Mathlib
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coord_hyperplane_d3133bb66bdc {m : ℕ} (i : Fin m) : volume {t : Fin m → ℂ | t i = 0} = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«volume_coord_hyperplane» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coord_hyperplane_d3133bb66bdc
