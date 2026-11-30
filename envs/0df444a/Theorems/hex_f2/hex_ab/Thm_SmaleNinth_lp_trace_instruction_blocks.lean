-- Prove2me | Theorems.hex_f2.hex_ab.Thm_SmaleNinth_lp_trace_instruction_blocks
-- name    : SmaleNinth.lp_trace_instruction_blocks
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T09:15:03.711741+00:00
-- url     : https://prove2.me/theorems/f2abe23d-cbf8-4068-a387-7606e77dff18
-- title:
--   Compile one source RAM instruction with a linear bound in the address values
-- statement:
--   Fix a finite scalar/address RAM program. There is a finite pointer-machine program extending the eight-instruction dimension prelude, an entry location for each source program counter, and a constant $C$. Suppose a source state takes one successful step, the target is at the corresponding entry, its memory represents the source banks, and every source address is at most $B$. Within $C(B+1)$ target instructions, the target either reaches the next entry with memory representing the updated source banks, or reaches accept or reject as specified by the terminating source tag. The source program counter $0$ uses the entry immediately following the prelude. The result separates the implementation of individual instructions from the analysis of entire traces.
-- source:
--   https://prove2.me/theorems/7736c9b6-0e97-4f50-906c-6713de8274a0

import Definitions.hex_d8.hex_eb.Def_SmaleNinth_LPTraceMemory

open OAI.Optimization.LinearProgramming SmaleNinth

theorem SmaleNinth.lp_trace_instruction_blocks (p : RAM.Program) :
    ∃ (suffix : RAMProgram) (entry : ℕ → ℕ) (C : ℕ),
      let Q := lpTracePrelude ++ suffix
      entry 0 = lpTracePrelude.length ∧
      ∀ (s s' : RAM.State ℝ) (u : RAMConfig) (B : ℕ),
        RAM.step p s = some s' → u.pc = entry s.pc → LPTraceMemory s u →
        (∀ j, s.index j ≤ B) →
        ∃ h ≤ C * (B + 1),
          let v := (RAMStep Q)^[h] u
          (s'.output = none → v.pc = entry s'.pc ∧ LPTraceMemory s' v) ∧
          (∀ tag, s'.output = some tag → RAMHaltedWith Q v (decide (tag = 0))) := by sorry
