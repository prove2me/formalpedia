-- Prove2me | Theorems.hex_fe.hex_ac.Thm_GroundTheory_PAdicHodge_saturation_eq_self_iff
-- name    : GroundTheory.PAdicHodge.saturation_eq_self_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:22.934684+00:00
-- url     : https://prove2.me/theorems/feaca2ab-c89a-4013-959d-1547fc2ffe97
-- title:
--   PAdic Hodge: saturation eq self iff
-- statement:
--   The PAdic Hodge construction uses the saturation eq self iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L234-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L234-L246

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}

theorem GroundTheory.PAdicHodge.saturation_eq_self_iff : saturation N = N ↔ IsTorsionFree R (M ⧸ N) := by sorry
