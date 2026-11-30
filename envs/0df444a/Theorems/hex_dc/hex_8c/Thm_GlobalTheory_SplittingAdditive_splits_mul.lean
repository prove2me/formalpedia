-- Prove2me | Theorems.hex_dc.hex_8c.Thm_GlobalTheory_SplittingAdditive_splits_mul
-- name    : GlobalTheory.SplittingAdditive.splits_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:28.009586+00:00
-- url     : https://prove2.me/theorems/dc8ca28a-2454-4331-9eb4-bef50859319b
-- title:
--   Splitting Additive: splits mul
-- statement:
--   The Splitting Additive construction uses the splits mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L24-L40

import Mathlib
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplittingAdditive
open BigOperators

theorem GlobalTheory.SplittingAdditive.splits_mul {G : Type} [Mul G] (A : Subalgebra ℂ (G → ℂ)) {p q : G → ℂ}
    (hp : Splits A p) (hq : Splits A q) : Splits A (p * q) := by sorry
