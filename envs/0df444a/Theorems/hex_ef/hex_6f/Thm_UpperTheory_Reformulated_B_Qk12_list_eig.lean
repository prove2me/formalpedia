-- Prove2me | Theorems.hex_ef.hex_6f.Thm_UpperTheory_Reformulated_B_Qk12_list_eig
-- name    : UpperTheory.Reformulated.B.Qk12.list_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:46.016492+00:00
-- url     : https://prove2.me/theorems/ef6f5840-1e02-5433-97f1-7a04563427cc
-- title:
--   Qk12: list eig
-- statement:
--   The Qk12 construction uses the list eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ListEig.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ListEig.lean#L3-L15

import Mathlib
import Definitions.hex_88.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ListEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk12.list_eig :
    ∀ {M ι : Type} [inst : AddCommGroup M]
    [inst_1 : _root_.Module ℂ M] (L : ι → Module.End ℂ M) (c : ι → ℂ) (x : M) (l : List ι),
    (∀ i ∈ l, (L i : M → M) x = c i • x) → ((List.map L l).prod : M → M) x = (List.map c l).prod • x := by sorry
