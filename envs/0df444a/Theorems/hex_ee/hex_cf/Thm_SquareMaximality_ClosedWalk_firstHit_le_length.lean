-- Prove2me | Theorems.hex_ee.hex_cf.Thm_SquareMaximality_ClosedWalk_firstHit_le_length
-- name    : SquareMaximality.ClosedWalk.firstHit_le_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:50.542365+00:00
-- url     : https://prove2.me/theorems/eecf9734-2b1c-51b3-8293-f8886eb7d50a
-- title:
--   Closed Walk: first Hit le length
-- statement:
--   The Closed Walk construction uses the first Hit le length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L78-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L78-L80

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_le_length {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) : firstHit γ k hk ≤ n := by sorry
