-- Prove2me | Theorems.hex_f4.hex_71.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuMeasureLimit_proof_c1421adbcccc
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuMeasureLimit_proof_c1421adbcccc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:32.799623+00:00
-- url     : https://prove2.me/theorems/f4718da7-ba72-4ca9-b8ab-51ddd2e039e5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Measure Limit proof c1421adbcccc: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Measure Limit proof c1421adbcccc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Measure Limit proof c1421adbcccc construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Measure Limit proof c1421adbcccc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuMeasureLimit.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuMeasureLimit.lean#L44-L65

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_06.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
import Definitions.hex_8b.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTruncLimit
import Definitions.hex_6c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
import Definitions.hex_07.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
import Definitions.hex_fd.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomMeanMass
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuMeasureLimit_proof_c1421adbcccc (hM : MuRegMass.Statement) (hT : MuRegTruncLimit.Statement)
    (hR : MuRegTail.Statement) (hH : MuHomTail.Statement) (hN : MuHomMeanMass.Statement) :
    MuMeasureLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuMeasureLimit».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuMeasureLimit_proof_c1421adbcccc
