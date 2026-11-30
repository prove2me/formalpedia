-- Prove2me | Theorems.hex_ee.hex_42.Thm_GlobalTheory_PrinTwo_Dilation_ball_disjoint_of_ne
-- name    : GlobalTheory.PrinTwo.Dilation.ball_disjoint_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:13.737719+00:00
-- url     : https://prove2.me/theorems/ee42d7d4-49e4-52a7-b3a6-1a0422e976a3
-- title:
--   Dilation: ball disjoint of ne
-- statement:
--   The Dilation construction uses the ball disjoint of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L51-L54

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.ball_disjoint_of_ne {c c' : k} {r : kˣ} (h : ball c r ≠ ball c' r) : Disjoint (ball c r) (ball c' r) := by sorry
