-- Prove2me | Theorems.hex_e8.hex_51.Thm_CatalyticNC2_setCode_characterization
-- name    : CatalyticNC2.setCode_characterization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:44:33.096453+00:00
-- url     : https://prove2.me/theorems/e8515cf6-fc7d-5c9c-b82f-4773b5e8f323
-- title:
--   Which numbers are codes of sets of the family $F_j$
-- statement:
--   This characterises the codes of the sets of a level family by a condition on digits.
--
--   Let $w\ge1$ and write a number $e$ in base $w+1$, with digit list $l$ (least significant digit first). There is a set $X$ of positions in $\{0,\dots,w-1\}$ of size $2^j-1$ that is a union of at most $64$ physical intervals and whose end cuts, read as digits in base $w+1$, give $e$, if and only if
--
--   1. $l$ has even length, at most $128$;
--   2. $l$ is strictly increasing;
--   3. the number of positions $c<w$ for which an odd number of entries of $l$ are at most $c$ equals $2^j-1$.
--
--   So a program can enumerate the sets of $F_j$ by running through all numbers $e$ and testing these three conditions on the digits.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4 ("We index each set canonically by its sorted interval endpoints (at most $2K$ integers)")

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

namespace CatalyticNC2

theorem setCode_characterization (w j e : ℕ) (hw : 1 ≤ w) :
    (∃ X : Finset (Fin w), InLevel j X ∧ Nat.ofDigits (w + 1) (endCuts X) = e) ↔
      ((Nat.digits (w + 1) e).length % 2 = 0 ∧ (Nat.digits (w + 1) e).length ≤ 128 ∧
        (Nat.digits (w + 1) e).Pairwise (· < ·) ∧
        (∑ c ∈ Finset.range (w + 1),
          if (((Nat.digits (w + 1) e).filter (· ≤ c)).length % 2 = 1 ∧ c < w) then 1 else 0)
          = 2 ^ j - 1) := by sorry

end CatalyticNC2
