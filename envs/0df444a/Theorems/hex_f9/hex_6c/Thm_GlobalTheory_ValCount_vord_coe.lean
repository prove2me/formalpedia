-- Prove2me | Theorems.hex_f9.hex_6c.Thm_GlobalTheory_ValCount_vord_coe
-- name    : GlobalTheory.ValCount.vord_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:24.497872+00:00
-- url     : https://prove2.me/theorems/f96ca364-e33d-4ce6-a927-4510f9f72b62
-- title:
--   Val Count: vord coe
-- statement:
--   The Val Count construction uses the vord coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L92-L101

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.ValCount.vord_coe (V : ValuationSubring L) [IsDiscreteValuationRing V] {a : V} (ha : a ≠ 0) :
    vord V (a : L) = (IsDiscreteValuationRing.addVal V a).toNat := by sorry
