-- Prove2me | Theorems.hex_eb.hex_fc.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ball_iff
-- name    : GlobalTheory.PrinTwo.DiffTr.mem_ball_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:48.215034+00:00
-- url     : https://prove2.me/theorems/ebfce072-094f-4058-bfc2-d6d684652c8c
-- title:
--   Diff Tr: mem ball iff
-- statement:
--   The Diff Tr construction uses the mem ball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L34-L38

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffTr.mem_ball_iff (r : kˣ) (x c : k) :
    x ∈ ball c r ↔ (QuotientAddGroup.mk x : k ⧸ ballSub r) = QuotientAddGroup.mk c := by sorry
