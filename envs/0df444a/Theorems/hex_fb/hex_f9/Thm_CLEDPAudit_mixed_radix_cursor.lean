-- Prove2me | Theorems.hex_fb.hex_f9.Thm_CLEDPAudit_mixed_radix_cursor
-- name    : CLEDPAudit.mixed_radix_cursor
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:11:40.824349+00:00
-- url     : https://prove2.me/theorems/fbf9a49a-0ade-5c5a-8e41-23de6e6bf28b
-- title:
--   An executable mixed-radix successor for deadline-DP states
-- statement:
--   A single relocatable sixteen-instruction block increments a row-major mixed-radix digit array in the logarithmic-cost RAM. At entry, registers 0 and 1 contain the one-past-the-end addresses, register 2 contains the initial carry one, register 6 contains the number of digits, register 7 contains one, and register 8 contains zero. The arrays are disjoint and start at addresses at least nine. Each digit lies below its radix. A common ceiling bounds the pointers, radices and block exit address.
--
--   After exactly thirteen steps per coordinate and one final step, the block transfers control to its suffix. All digits remain valid. The new rank is the old rank plus one modulo the radix product, and the final carry records wraparound. Registers 0 and 1 hold the array bases, and register 6 is zero. Every address at least seven outside the digit array is unchanged. The cost is at most the exact step count times one plus six times the logarithmic length of the ceiling.
-- source:
--   The row-major address count follows Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.4 and equation (6), manuscript SHA-256 39412ca809373354a3204902e557fcbbf0ccc309475c4497e8c25ee9ef151825. This is a supporting RAM implementation lemma. Alexander Richard Towell directed the campaign. OpenAI Codex developed and checked the implementation and proof, reusing previously checked StateIndex and RAM composition lemmas.

import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM

namespace CLEDPAudit

theorem mixed_radix_cursor :
    ∃ block : Nat → List MinrankTW.Instr,
      (∀ entry, (block entry).length = 16) ∧
      ∀ (head suffix : List MinrankTW.Instr) (memory : Nat → Nat)
        (size digitBase radixBase ceiling : Nat),
        memory 0 = digitBase + size → memory 1 = radixBase + size →
        memory 2 = 1 → memory 6 = size → memory 7 = 1 → memory 8 = 0 →
        9 ≤ digitBase → 9 ≤ radixBase →
        (digitBase + size ≤ radixBase ∨ radixBase + size ≤ digitBase) →
        head.length + 16 ≤ ceiling →
        digitBase + size ≤ ceiling → radixBase + size ≤ ceiling →
        (∀ i < size, memory (digitBase + i) < memory (radixBase + i) ∧
          memory (radixBase + i) ≤ ceiling) →
        let code := (head ++ block head.length) ++ suffix
        let steps := 13 * size + 1
        let finish := MinrankTW.run code ⟨head.length, memory⟩ steps
        let capacity := ((List.range size).map (fun i => memory (radixBase + i))).prod
        let rank := fun (m : Nat → Nat) =>
          (List.range size).foldl (fun k i => k * m (radixBase + i) + m (digitBase + i)) 0
        finish.pc = head.length + 16 ∧
          (∀ i < size, finish.mem (digitBase + i) < finish.mem (radixBase + i)) ∧
          rank finish.mem = (rank memory + 1) % capacity ∧
          rank finish.mem + capacity * finish.mem 2 = rank memory + 1 ∧
          finish.mem 0 = digitBase ∧ finish.mem 1 = radixBase ∧ finish.mem 6 = 0 ∧
          (∀ addr, 7 ≤ addr → (addr < digitBase ∨ digitBase + size ≤ addr) →
            finish.mem addr = memory addr) ∧
          MinrankTW.runCost code ⟨head.length, memory⟩ steps ≤
            steps * (1 + 6 * MinrankTW.logLen ceiling) := by sorry

end CLEDPAudit
