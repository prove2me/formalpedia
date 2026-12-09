-- Prove2me | Theorems.hex_fe.hex_11.Thm_DynApproxIdx_Main_native_fifo_regular_operation_bounds
-- name    : DynApproxIdx.Main.native_fifo_regular_operation_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:03:45.500836+00:00
-- url     : https://prove2.me/theorems/fe11789e-b651-5aa7-90cc-bccdaac4ad63
-- title:
--   Regular external rounds satisfy the native FIFO time and resident-cell bounds
-- statement:
--   For every external edit or query after the initial read, the native machine reaches its next blocking input within the retirement-aware instruction budget and stays within the native resident-memory bound. The source time is charged to the current live or background script. Each suspended source bank contributes its own cell budget once, and the retired bank contributes its remaining occupied cells after prior sweeps. The resource constants and the word-width factor are uniform over all operation sequences and prefixes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Ongoing phases of the retirement-aware deamortization.

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO
theorem native_fifo_regular_operation_bounds (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap)
    (linked : LinkedProgramSpec) (refines : LaneRefinement c e cap) (jobs : StreamingJobRunSpec)
    (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) :
    InstructionChargeOn c e cap (fun j=>0<j) ∧ ResidentChargeOn c e cap (fun j=>0<j) := by sorry
end DynApproxIdx.Main
