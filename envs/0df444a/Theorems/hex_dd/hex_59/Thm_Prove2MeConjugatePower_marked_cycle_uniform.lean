-- Prove2me | Theorems.hex_dd.hex_59.Thm_Prove2MeConjugatePower_marked_cycle_uniform
-- name    : Prove2MeConjugatePower.marked_cycle_uniform
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:04:11.721957+00:00
-- url     : https://prove2.me/theorems/dd599d05-1b94-5464-965e-2b97136f3bd2
-- title:
--   Conjecture 1 — The normalized marked cycle converges to uniform
-- statement:
--   The CDF of the length of the cycle containing the first label, divided by the number of letters, converges at every real x to the uniform [0,1] CDF. [Original source](https://ems.press/content/serial-article-files/53596?nt=1#page=66) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/feray-conjugate-power-word/PROOF.md)
-- source:
--   Valentin Féray, Words in random permutations, Oberwolfach Report 2/2026, Problem 5, pp. 146–147, https://ems.press/content/serial-article-files/53596?nt=1#page=66

import Definitions.hex_a0.hex_75.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower
open scoped BigOperators

theorem Prove2MeConjugatePower.marked_cycle_uniform (x : ℝ) :
    Filter.Tendsto (fun n => markedCycleCDF n x) Filter.atTop (nhds (min 1 (max 0 x))) := by sorry
