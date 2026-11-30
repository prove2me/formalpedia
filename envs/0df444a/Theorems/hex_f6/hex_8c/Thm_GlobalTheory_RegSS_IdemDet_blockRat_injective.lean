-- Prove2me | Theorems.hex_f6.hex_8c.Thm_GlobalTheory_RegSS_IdemDet_blockRat_injective
-- name    : GlobalTheory.RegSS.IdemDet.blockRat_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:04:38.281444+00:00
-- url     : https://prove2.me/theorems/f68c0683-1e31-5af1-be4d-597b7e81c6b0
-- title:
--   Idem Det: block Rat injective
-- statement:
--   The Idem Det construction uses the block Rat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetRestrictRangeIdempotentMatrix.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetRestrictRangeIdempotentMatrix.lean#L86-L92

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetRestrictRangeIdempotentMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
noncomputable section
open Matrix Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemDet
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.IdemDet.blockRat_injective (b : Module.Basis ι F E) :
    Function.Injective (blockRat (n := n) b) := by sorry
