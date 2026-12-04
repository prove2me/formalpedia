-- Prove2me | Theorems.hex_e0.hex_36.Thm_GroundTheory_PAdicHodge_ACris_eq_map_of_map_eq_pow_mul
-- name    : GroundTheory.PAdicHodge.ACris.eq_map_of_map_eq_pow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:14:14.756378+00:00
-- url     : https://prove2.me/theorems/e03685d7-92f9-5417-ab53-c30a4b726310
-- title:
--   ACris: eq map of map eq pow mul
-- statement:
--   The ACris construction uses the eq map of map eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L22-L24

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]

theorem GroundTheory.PAdicHodge.ACris.eq_map_of_map_eq_pow_mul (g : S →+* R) {y a t₀ : S} {x : R} {n : ℕ}
    (ht : IsUnit (g t₀)) (hy : g y = g t₀ ^ n * x) (hq : y = a * t₀ ^ n) : x = g a := by sorry
