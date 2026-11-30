-- Prove2me | Theorems.hex_dc.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:21.901758+00:00
-- url     : https://prove2.me/theorems/dcfe51a5-d08c-59d0-a8e7-879adb45aa5a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend is Open blocks Ne 4bc4fdf13d8c: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend is Open blocks Ne 4bc4fdf13d8c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend is Open blocks Ne 4bc4fdf13d8c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend is Open blocks Ne 4bc4fdf13d8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L98-L103

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c : IsOpen (blocksNe ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«isOpen_blocksNe» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c
