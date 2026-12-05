-- Prove2me | Theorems.hex_ea.hex_49.Thm_PvsNP_closed_replay_record_and_state_capacity
-- name    : PvsNP.closed_replay_record_and_state_capacity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:20:55.548837+00:00
-- url     : https://prove2.me/theorems/ea49ef5c-e8e2-5778-a2f2-cec1a1bf9e9d
-- title:
--   Distinct record and checkpoint lower bounds for bounded replay before first halt
-- statement:
--   In a deterministic run before or through its first halt, split a prefix of length T into chronologically ordered segments of length at most B. Give each segment a record with its fixed concrete starting state, and give each cut a name that decodes to the exact state there. Then T is at most B times the number of available records and at most B times one less than the number of available checkpoint names.
-- source:
--   Deterministic iteration and disjoint bounded replay intervals.

import Mathlib

theorem PvsNP.closed_replay_record_and_state_capacity {Config Record StateId : Type}
    [Fintype Record] [Fintype StateId]
    (step : Config → Config) (initial : Config) (halted : Config → Prop)
    (haltTime horizon count limit : ℕ)
    (halts : halted (step^[haltTime] initial))
    (first : ∀ t < haltTime, ¬ halted (step^[t] initial))
    (horizonBound : horizon ≤ haltTime)
    (cuts : Fin (count + 1) → ℕ) (ordered : StrictMono cuts)
    (start : cuts 0 = 0) (finish : cuts (Fin.last count) = horizon)
    (span : ∀ i : Fin count, cuts i.succ ≤ cuts i.castSucc + limit)
    (record : Fin count → Record) (recordStart : Record → Config)
    (recordCorrect : ∀ i, recordStart (record i) = step^[cuts i.castSucc] initial)
    (stateId : Fin (count + 1) → StateId) (decode : StateId → Config)
    (stateCorrect : ∀ i, decode (stateId i) = step^[cuts i] initial) :
    horizon ≤ Fintype.card Record * limit ∧
    horizon ≤ (Fintype.card StateId - 1) * limit := by sorry
