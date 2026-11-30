-- Prove2me | Theorems.hex_fd.hex_57.Thm_GlobalTheory_ZeroCells_ne_one_of_primitive
-- name    : GlobalTheory.ZeroCells.ne_one_of_primitive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:28.994185+00:00
-- url     : https://prove2.me/theorems/fd5740fa-6f31-4200-bcfb-9793599a0f69
-- title:
--   Zero Cells: ne one of primitive
-- statement:
--   The Zero Cells construction uses the ne one of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLe.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLe.lean#L29-L33

import Mathlib
import Definitions.hex_fe.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardSpacedDetectedLe
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaZeroDetect
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroCells

theorem GlobalTheory.ZeroCells.ne_one_of_primitive {N : ℕ} (hN : N ≠ 0) {χ : DirichletCharacter ℂ (N + 1)}
    (h : χ.IsPrimitive) : χ ≠ 1 := by sorry
