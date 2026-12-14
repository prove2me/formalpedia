-- Prove2me | Theorems.hex_df.hex_78.Thm_CatalyticNC2_wordMatrix_entry
-- name    : CatalyticNC2.wordMatrix_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:43:41.416+00:00
-- url     : https://prove2.me/theorems/df7822c5-4a37-5d5d-962f-f986bcd3b262
-- title:
--   Entries of the matrix word of a gate, computed on state numbers
-- statement:
--   This expresses each entry of the matrix word of a gate by arithmetic on state numbers.
--
--   Let $C$ be a circuit, $x$ an input, $b\ge1$ the slab depth, $v$ a gate, $h$ a vector of gate bits, $i$ a position of the word (there are $2^{b+1}-1$ positions) and $q,q'$ two stack states with numbers $u,u'$. Then the entry of the matrix at position $i$ is
--
--   $$M_i(h)_{q,q'}=\begin{cases}1&\text{if } i<2^b \text{ and the numeric transition of leaf } i \text{ sends } u \text{ to } u',\\ 1&\text{if } i\ge 2^b \text{ and } q=q',\\ 0&\text{otherwise,}\end{cases}$$
--
--   where the numeric transition uses the node operations of the depth-$b$ unfolding of $v$ and the bit that $h$ gives to the gate read by leaf $i$.
--
--   This is the specification of the program fragment that computes one matrix entry.
--
--   **Formalization Note** The hypothesis $b\ge1$ is needed: for $b=0$ there is a single state and the numeric transition can leave the range of state numbers.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (transition matrices $M_i(h)$)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum

namespace CatalyticNC2

theorem wordMatrix_entry (C : Circuit) (x : List Bool) (b v : ℕ) (hb : 1 ≤ b)
    (h : Fin C.length → ZMod 2) (i : Fin (2 ^ (b + 1) - 1)) (q q' : Fin (2 ^ b)) :
    wordMatrix C x b v h i q q' =
      if i.val < 2 ^ b then
        (if stepNum (slabOp C x b v) i.val (vecBit h (slabGate C b v i.val)) (stateNum b q) =
          stateNum b q' then 1 else 0)
      else (if q = q' then 1 else 0) := by sorry

end CatalyticNC2
