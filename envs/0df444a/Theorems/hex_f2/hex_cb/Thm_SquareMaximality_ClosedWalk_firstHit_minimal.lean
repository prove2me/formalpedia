-- Prove2me | Theorems.hex_f2.hex_cb.Thm_SquareMaximality_ClosedWalk_firstHit_minimal
-- name    : SquareMaximality.ClosedWalk.firstHit_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:46.939788+00:00
-- url     : https://prove2.me/theorems/f2cb9c70-7f3f-59cb-bad9-ba684178d65f
-- title:
--   Closed Walk: first Hit minimal
-- statement:
--   The Closed Walk construction uses the first Hit minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L86-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L86-L89

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_minimal {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) {t : ℕ} (ht : t ≤ n)
    (hpos : onePosition γ t = k) : firstHit γ k hk ≤ t := by sorry
