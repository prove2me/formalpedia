-- Prove2me | Theorems.hex_f4.hex_8b.Thm_SquareMaximality_ClosedWalk_bridges_visited_sum
-- name    : SquareMaximality.ClosedWalk.bridges_visited_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:29:58.336753+00:00
-- url     : https://prove2.me/theorems/f48be889-63d7-55cd-a7e5-b80e77c18644
-- title:
--   Closed Walk: bridges visited sum
-- statement:
--   Finset form of the exact reflection/visited-level identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L124-L136
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L124-L136

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.bridges_visited_sum (a : ℕ) :
    ∑ γ ∈ bridges (2 * a), (oneVisited γ).card = 2 ^ (2 * a) := by sorry
