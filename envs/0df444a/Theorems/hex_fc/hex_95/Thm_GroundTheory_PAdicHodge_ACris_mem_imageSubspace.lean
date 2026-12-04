-- Prove2me | Theorems.hex_fc.hex_95.Thm_GroundTheory_PAdicHodge_ACris_mem_imageSubspace
-- name    : GroundTheory.PAdicHodge.ACris.mem_imageSubspace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:22:09.449168+00:00
-- url     : https://prove2.me/theorems/fc95d9d7-c769-52f2-91a6-cf371c25967c
-- title:
--   ACris: mem image Subspace
-- statement:
--   The ACris construction uses the mem image Subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L38-L40

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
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
variable (k : Type*) {B : Type*} (D E : Type*) [Field k] [CommRing B] [Algebra k B] [CommRing D]
  [CommRing E] [Algebra k D] [Algebra D E] [Algebra k E] [IsScalarTower k D E]
variable {k D E}

theorem GroundTheory.PAdicHodge.ACris.mem_imageSubspace {z : E} : z ∈ imageSubspace k D E ↔ z ∈ (algebraMap D E).range := by sorry
