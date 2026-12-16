-- Prove2me | Theorems.hex_e2.hex_cc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_reconciliation_scan_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_reconciliation_scan_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:11:38.137424+00:00
-- url     : https://prove2.me/theorems/e2ccb6a8-2755-5ebc-ac4b-8688c035ba43
-- title:
--   Setup and log scanning in scheduler reconciliation
-- statement:
--   The reconciliation code bounds the height scan, advances over log entries that need no replacement, and reaches the indexed-row worker when it decodes an affected row.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_43.hex_6b.Def_AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing
open private smallDivisor from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private relocateKernel readIndexedRow reconcileRowInit reconcileRowSelect reconcileRowPointer readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_reconciliation_scan_specifications :
  (∀ (pre post : List ArithmeticInstruction) (dispatch childPC : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let t := f^[12*s.nr 2+33] s
    t.pc = pre.length+42 ∧ t.halted = false ∧
    t.nr 36 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0 ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 36 → j ≠ 45 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+42) (live : s.halted = false),
    let ticks := if s.nr 36 ≤ s.nr 37 then 7 else 6
    let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
    t = {s with
      pc := pre.length+51
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 8 0) 51 0) 35 (s.nr 38)) 52 (min (s.nr 36) (s.nr 37))) 39 (max (s.nr 36) (s.nr 37))}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+51) (live : s.halted = false) (zero : s.nr 8 = 0),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    if s.nr 39 ≤ s.nr 52 then f s = {s with pc := pre.length+54}
    else f^[3] s = {s with pc := pre.length+108,nr := Function.update s.nr 34 (s.nr 52)}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+321) (live : s.halted = false),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let zero := Function.update s.nr 8 0
    if s.nr 51 = 0 then f^[5] s =
        {s with pc := pre.length+51,nr := Function.update (Function.update zero 9 1) 52 (s.nr 52+1)}
    else f^[2] s = {s with pc := pre.length+54,nr := zero}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false) (finished : s.nr 40 ≤ s.nr 35),
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[5] s =
      {s with pc := dispatch,nr := Function.update (Function.update (Function.update s.nr 8 0) 12 (s.nr 61)) 1 1}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40),
    let word := s.nm (s.nr 35)
    let fits := word ≤ 6*s.nr 39
    let nr := Function.update (Function.update (Function.update s.nr 31 word) 35 (s.nr 35+s.nr 41)) 0 (6*s.nr 39)
    let prepare := Function.update (Function.update (Function.update (Function.update nr 9 1) 0 4) 32 (s.nr 2+4)) 33 0
    let ticks := if fits then 11 else 7
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s =
      {s with pc := if fits then pre.length+65 else pre.length+54,nr := if fits then prepare else nr}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (pc : s.pc = pre.length+(if three then 88 else 65)) (live : s.halted = false)
    (left : s.nr 32 = bits) (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (initial : s.nr 33 = 0)
    (bound : s.nr 31 < smallDivisor three * 2^bits),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      t.pc = pre.length+(if three then 102 else 79) ∧ t.halted = false ∧
      t.nr 33 = s.nr 31/smallDivisor three ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+79) (live : s.halted = false) (zero : s.nr 8 = 0),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let half := s.nr 33
    let regs := Function.update s.nr 0 (2*half)
    if s.nr 31 ≤ 2*half then
      if half = 0 then f^[3] s = {s with pc := pre.length+54,nr := regs}
      else f^[9] s = {s with
        pc := pre.length+88
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          regs 9 1) 31 (half-1)) 0 4) 32 (s.nr 2+4)) 33 0}
    else f^[2] s = {s with pc := pre.length+105,nr := regs}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (realBank : Bool) (pc : s.pc = pre.length+(if realBank then 105 else 102))
    (live : s.halted = false) (zero : s.nr 8 = 0),
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[3] s =
      {s with
        pc := if s.nr 39 ≤ s.nr 33 then pre.length+54 else pre.length+108
        nr := Function.update (Function.update s.nr 51 1) 34 (s.nr 33)}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40) (zero : s.nr 8 = 0) (height : s.nr 39 ≤ 2^s.nr 2),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let decoded := reconcileLogRow (s.nr 39) (s.nm (s.nr 35))
    let bound := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    ∃ ticks ≤ 23+2*bound,
      let t := f^[ticks] s
      t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 35 = s.nr 35+s.nr 41 ∧
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) ∧
      match decoded with
      | none => t.pc = pre.length+54
      | some i => t.pc = pre.length+108 ∧ t.nr 34 = i ∧ t.nr 51 = 1) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch height : ℕ)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge) (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm → t.halted = s.halted →
      (∀ j, j ≠ 34 → t.nr j = s.nr j) → valid rows t)
    (replace : ∀ rows i (s : ArithmeticState), valid rows s →
      s.halted = false → s.pc = pre.length+108 → s.nr 34 = i → s.nr 39 = height → s.nr 52 = i → s.nr 51 = 0 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ t.halted = false ∧ t.pc = pre.length+51 ∧
        t.nr 39 = height ∧ t.nr 52 = i+1 ∧ t.nr 51 = 0 ∧ t.nr 8 = 0)
    (rows : ℕ → Option Edge) (first remaining : ℕ) (s : ArithmeticState)
    (ready : valid rows s) (live : s.halted = false) (pc : s.pc = pre.length+51)
    (cursor : s.nr 52 = first) (high : s.nr 39 = height) (range : first+remaining = height)
    (phase : s.nr 51 = 0) (zero : s.nr 8 = 0),
    ∃ ticks ≤ remaining*(3+rowCost)+1,
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((List.range' first remaining).foldl (fun table i => Function.update table i (target i)) rows) t ∧
      t.halted = false ∧ t.pc = pre.length+54 ∧ t.nr 39 = height ∧ t.nr 51 = 0 ∧ t.nr 8 = 0) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch bits height stride : ℕ)
    (fits : height ≤ 2^bits) (positive : 0 < stride) (alignedStride : stride = 8*2^bits)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge)
    (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm →
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) →
      valid rows t)
    (replace : ∀ rows words (s : ArithmeticState) i, valid rows s →
      ReconcileLogCursor bits height stride words s → s.pc = pre.length+108 → s.nr 34 = i → s.nr 51 = 1 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ ReconcileLogCursor bits height stride words t ∧
        t.pc = pre.length+54)
    (rows : ℕ → Option Edge) (words : List ℕ) (s : ArithmeticState)
    (ready : valid rows s) (log : ReconcileLogCursor bits height stride words s) (pc : s.pc = pre.length+54),
    let quotient := 1+(bits+4)*(11+4*(bits+4))
    ∃ ticks ≤ words.length*(23+2*quotient+rowCost),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((words.filterMap (reconcileLogRow height)).foldl
        (fun table i => Function.update table i (target i)) rows) t ∧
      ReconcileLogCursor bits height stride [] t ∧ t.pc = pre.length+54) := by sorry

end AdaptiveRefresh.Main.Reduction
