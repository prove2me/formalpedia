-- Prove2me | Theorems.hex_e6.hex_32.Thm_UpperTheory_Reformulated_B_LocallyConstantOfOpenSet_lc_of_open
-- name    : UpperTheory.Reformulated.B.LocallyConstantOfOpenSet.lc_of_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:35.429461+00:00
-- url     : https://prove2.me/theorems/e6328ca6-5124-4bfb-9265-9a9d1f3eba25
-- title:
--   Locally Constant Of Open Set: lc of open
-- statement:
--   The Locally Constant Of Open Set construction uses the lc of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfOpenSet.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfOpenSet.lean#L3-L16

import Mathlib
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantOfOpenSet.lc_of_open :
    ∀ {G H : Type} [inst : Group G] [inst_1 : TopologicalSpace G]
    [IsTopologicalGroup G] [inst_3 : Group H] (f : G →* H), IsOpen (↑f.ker : Set G) → IsLocallyConstant (⇑f : G → H) := by sorry
