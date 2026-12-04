-- Prove2me | Theorems.hex_fc.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:52.812743+00:00
-- url     : https://prove2.me/theorems/fc61e816-3470-40bd-b27f-4dd15679bb00
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg w indep 74da15ab0088: P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg w indep 74da15ab0088
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg w indep 74da15ab0088 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg w indep 74da15ab0088 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L274-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L274-L284

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088 : AlgebraicIndependent F (w F Ψ h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HodgeFlagMinorTrdeg».«w_indep» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088
