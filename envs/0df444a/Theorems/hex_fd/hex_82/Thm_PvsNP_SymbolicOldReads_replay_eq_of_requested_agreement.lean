-- Prove2me | Theorems.hex_fd.hex_82.Thm_PvsNP_SymbolicOldReads_replay_eq_of_requested_agreement
-- name    : PvsNP.SymbolicOldReads.replay_eq_of_requested_agreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T03:11:03.707934+00:00
-- url     : https://prove2.me/theorems/fd82c887-630a-49e2-aa2e-73c8f58c20e1
-- title:
--   Requested cut cells determine the symbolic replay
-- statement:
--   For a fixed number of replay transitions, consider the addresses whose initial symbols were requested in one run. Another initial tape that agrees on those addresses induces exactly the same symbolic replay from the same start record.
-- source:
--   Requested-cell certificate for the work-tape simulation.

import Definitions.hex_cf.hex_1c.Def_SymbolicOldWorkReplay

set_option autoImplicit false

open PvsNP.SymbolicOldReads

theorem PvsNP.SymbolicOldReads.replay_eq_of_requested_agreement {Symbol State : Type} [Inhabited Symbol]
    (machine : Transition Symbol State) (initial other : ℤ → Symbol)
    (record : Replay Symbol State) (steps : ℕ)
    (same : ∀ p ∈ ((symbolic machine initial)^[steps] record).requested,
      initial p = other p) :
    (symbolic machine initial)^[steps] record = (symbolic machine other)^[steps] record := by sorry
