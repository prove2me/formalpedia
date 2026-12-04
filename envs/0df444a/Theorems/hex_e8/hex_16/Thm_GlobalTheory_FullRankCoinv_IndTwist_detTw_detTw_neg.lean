-- Prove2me | Theorems.hex_e8.hex_16.Thm_GlobalTheory_FullRankCoinv_IndTwist_detTw_detTw_neg
-- name    : GlobalTheory.FullRankCoinv.IndTwist.detTw_detTw_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:08:08.805512+00:00
-- url     : https://prove2.me/theorems/e8164e45-dc67-5fc9-bb1a-b81ed379fa1e
-- title:
--   Ind Twist: det Tw det Tw neg
-- statement:
--   The Ind Twist construction uses the det Tw det Tw neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L100-L101

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducible
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedFullRankIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip
open scoped Matrix
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.IndTwist.detTw_detTw_neg (d : ℕ) (s : ℂ) (f : GL (Fin d) k → ℂ) : detTw d s (detTw d (-s) f) = f := by sorry
