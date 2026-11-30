-- Prove2me | Theorems.hex_f9.hex_26.Thm_GlobalTheory_PrinTwo_DiffTr_isOpen_le
-- name    : GlobalTheory.PrinTwo.DiffTr.isOpen_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:53.792803+00:00
-- url     : https://prove2.me/theorems/f926c27b-8797-462e-9af6-4809f33a688c
-- title:
--   Diff Tr: is Open le
-- statement:
--   The Diff Tr construction uses the is Open le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L12-L21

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

theorem GlobalTheory.PrinTwo.DiffTr.isOpen_le (γ : ValueGroupWithZero k) (hγ : γ ≠ 0) :
    IsOpen {x : k | valuation k x ≤ γ} := by sorry
