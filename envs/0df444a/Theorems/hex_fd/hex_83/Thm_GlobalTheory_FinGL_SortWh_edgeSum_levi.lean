-- Prove2me | Theorems.hex_fd.hex_83.Thm_GlobalTheory_FinGL_SortWh_edgeSum_levi
-- name    : GlobalTheory.FinGL.SortWh.edgeSum_levi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:25.32154+00:00
-- url     : https://prove2.me/theorems/fd83b2a5-2e29-59e5-bf92-e7504e16bfbb
-- title:
--   Sort Wh: edge Sum levi
-- statement:
--   The Sort Wh construction uses the edge Sum levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenSortingPermEqLeviWhittaker.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoindEigenSortingPermEqLeviWhittaker.lean#L80-L86

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.SortWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.SortWh.edgeSum_levi (b : Fin r → ℕ) (p : blockTri (κ := F) b) :
    edgeSum (blkEdge b) (levi b p : GL (Fin r) F) = edgeSum (blkEdge b) (p : GL (Fin r) F) := by sorry
