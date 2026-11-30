-- Prove2me | Theorems.hex_e5.hex_4e.Thm_OpenProblems_QEDE050_claim
-- name    : OpenProblems.QEDE050.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:21.730141+00:00
-- url     : https://prove2.me/theorems/e54e8a1a-e3bb-43f3-8226-79c7efc620c4
-- title:
--   Does Antihydra halt?
-- statement:
--   Let $a_0=8$ and $a_{n+1}=\lfloor 3a_n/2\rfloor$. For $n\ge1$ let $E_n=\#\{i<n:a_i\text{ even}\}$ and $O_n=\#\{i<n:a_i\text{ odd}\}$. Does there exist $n$ with $O_n>2E_n$? Equivalently (bbchallenge), does the 6-state 2-symbol Turing machine 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA halt from a blank tape? The conjecture is that it never halts.
-- source:
--   QED open problem QED-E050, https://floration.github.io/QED/#QED-E050

import Mathlib
import Definitions.hex_16.hex_f3.Def_QED_E050

namespace OpenProblems.QEDE050
theorem claim : Claim := by sorry
end OpenProblems.QEDE050
