-- Prove2me | Theorems.hex_ec.hex_79.Thm_GlobalTheory_NormalCore_Normalize_val_single_le_one
-- name    : GlobalTheory.NormalCore.Normalize.val_single_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:58:43.18483+00:00
-- url     : https://prove2.me/theorems/ec7940e9-2aed-5ed8-8d6a-3f4619898d58
-- title:
--   Normalize: val single le one
-- statement:
--   The Normalize construction uses the val single le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L36-L40

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.Normalize.val_single_le_one {A : Type} [DecidableEq A] (a : A) (j : A) :
    valuation k ((Pi.single a (1 : k) : A → k) j) ≤ 1 := by sorry
