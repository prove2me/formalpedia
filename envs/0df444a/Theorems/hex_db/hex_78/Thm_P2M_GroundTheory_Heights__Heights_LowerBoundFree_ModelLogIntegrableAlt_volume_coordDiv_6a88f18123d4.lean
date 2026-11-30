-- Prove2me | Theorems.hex_db.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_volume_coordDiv_6a88f18123d4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_volume_coordDiv_6a88f18123d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:44.222406+00:00
-- url     : https://prove2.me/theorems/db789c0f-6437-5ec7-bcda-2e026b3aeee8
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt volume coord Div 6a88f18123d4: P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt volume coord
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt volume coord Div 6a88f18123d4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt volume coord Div 6a88f18123d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelLogIntegrable.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelLogIntegrable.lean#L16-L23

import Mathlib
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_c6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogIntPoly
import Definitions.hex_d0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelLogIntegrable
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelLogIntegrableAlt

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_volume_coordDiv_6a88f18123d4 {D : ℕ} (S : Finset (Fin D)) : volume (coordDiv S) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelLogIntegrableAlt».«volume_coordDiv» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_volume_coordDiv_6a88f18123d4
