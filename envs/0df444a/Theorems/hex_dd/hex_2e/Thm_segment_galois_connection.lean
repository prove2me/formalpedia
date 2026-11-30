-- Prove2me | Theorems.hex_dd.hex_2e.Thm_segment_galois_connection
-- name    : segment_galois_connection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T04:22:57.099158+00:00
-- url     : https://prove2.me/theorems/dd2e29fe-236c-4f26-bd64-03285a46505b
-- title:
--   segment galois connection: segment galois connection
-- statement:
--   The segment galois connection construction uses the segment galois connection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Sequences/Segments.lean#L131-L144
-- source:
--   https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Sequences/Segments.lean#L131-L144

import Definitions.hex_b3.hex_d9.Def_AutomataTheory_Sequences_Basic
import Definitions.hex_7a.hex_c4.Def_AutomataTheory_Sequences_Segments
set_option autoImplicit true
open Function Set
open Classical
variable {φ : ℕ → ℕ}

theorem segment_galois_connection (hm : StrictMono φ) (h0 : φ 0 = 0) :
    GaloisConnection φ (Segment φ) := by sorry
