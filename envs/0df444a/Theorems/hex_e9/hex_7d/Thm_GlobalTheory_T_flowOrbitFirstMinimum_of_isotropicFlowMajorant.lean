-- Prove2me | Theorems.hex_e9.hex_7d.Thm_GlobalTheory_T_flowOrbitFirstMinimum_of_isotropicFlowMajorant
-- name    : GlobalTheory.T.flowOrbitFirstMinimum_of_isotropicFlowMajorant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:41:43.06704+00:00
-- url     : https://prove2.me/theorems/e97da06d-28e7-5af5-930e-cb82ea035ad1
-- title:
--   T: flow Orbit First Minimum of isotropic Flow Majorant
-- statement:
--   The T construction uses the flow Orbit First Minimum of isotropic Flow Majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_88.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flowOrbitFirstMinimum_of_isotropicFlowMajorant : FlowMajSt → OrbitThickSt := by sorry
