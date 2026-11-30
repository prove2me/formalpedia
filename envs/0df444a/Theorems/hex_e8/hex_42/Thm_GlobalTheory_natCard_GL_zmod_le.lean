-- Prove2me | Theorems.hex_e8.hex_42.Thm_GlobalTheory_natCard_GL_zmod_le
-- name    : GlobalTheory.natCard_GL_zmod_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:52.015951+00:00
-- url     : https://prove2.me/theorems/e8423b49-2a8e-578c-8d90-207652e5699e
-- title:
--   Global Theory: nat Card GL zmod le
-- statement:
--   The Global Theory construction uses the nat Card GL zmod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogLevelGroupLeAndLevelLarge.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogLevelGroupLeAndLevelLarge.lean#L9-L17

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_0a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RpowLeExpRpowEventually
import Definitions.hex_ba.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogLevelGroupLeAndLevelLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.natCard_GL_zmod_le (r g : ℕ) (hg : 0 < g) :
    Nat.card (GL (Fin r) (ZMod g)) ≤ g ^ (r * r) := by sorry
