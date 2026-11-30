-- Prove2me | Theorems.hex_fc.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_proof_4843a8b92914
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_proof_4843a8b92914
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:06:51.001718+00:00
-- url     : https://prove2.me/theorems/fcd9f329-e609-58f7-95f3-040300dd52ae
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo proof 4843a8b92914: P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo proof 4843a8b92914
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo proof 4843a8b92914 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo proof 4843a8b92914 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L100-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L100-L202

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_proof_4843a8b92914 : SheetChartHolo.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«SheetChartHolo».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_proof_4843a8b92914
