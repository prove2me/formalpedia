-- Prove2me | Theorems.hex_ed.hex_e7.Thm_GlobalTheory_MomOne_UW_flow_off
-- name    : GlobalTheory.MomOne.UW.flow_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:50.683998+00:00
-- url     : https://prove2.me/theorems/ede73cd6-1222-5b95-a07a-829e75cd734f
-- title:
--   UW: flow off
-- statement:
--   The UW construction uses the flow off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L161-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L161-L191

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)

theorem GlobalTheory.MomOne.UW.flow_off (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) (hy : M.y z ≠ 0) :
    M.w z = M.u z ^ 3 + M.ι.symm M.W.a₁ * M.u z * M.w z + M.ι.symm M.W.a₂ * M.u z ^ 2 * M.w z +
      M.ι.symm M.W.a₃ * M.w z ^ 2 + M.ι.symm M.W.a₄ * M.u z * M.w z ^ 2 +
      M.ι.symm M.W.a₆ * M.w z ^ 3 ∧
    deriv M.u z = M.c * (1 - M.ι.symm M.W.a₁ * M.u z - M.ι.symm M.W.a₂ * M.u z ^ 2 -
      2 * M.ι.symm M.W.a₃ * M.w z - 2 * M.ι.symm M.W.a₄ * M.u z * M.w z -
      3 * M.ι.symm M.W.a₆ * M.w z ^ 2) ∧
    deriv M.w z = M.c * (3 * M.u z ^ 2 + M.ι.symm M.W.a₁ * M.w z +
      2 * M.ι.symm M.W.a₂ * M.u z * M.w z + M.ι.symm M.W.a₄ * M.w z ^ 2) := by sorry
