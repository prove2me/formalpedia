-- Prove2me | Theorems.hex_f2.hex_1b.Thm_Prove2MeConjugatePower_total_variation_mixing
-- name    : Prove2MeConjugatePower.total_variation_mixing
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:03:39.277204+00:00
-- url     : https://prove2.me/theorems/f21bdbd9-4fe2-5809-8f5a-443567f89df0
-- title:
--   Total variation tends to zero for the specified word
-- statement:
--   The total-variation distance between the law of σ τ σ² τ², with σ and τ independent uniform permutations on n letters, and the uniform law on the symmetric group tends to zero as n tends to infinity. [Original source](https://ems.press/content/serial-article-files/53596?nt=1#page=66) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/feray-conjugate-power-word/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/feray-conjugate-power-word/AUDIT.md)
-- source:
--   Valentin Féray, Words in random permutations, Oberwolfach Report 2/2026, Problem 5, pp. 146–147, https://ems.press/content/serial-article-files/53596?nt=1#page=66

import Definitions.hex_a0.hex_75.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower

open scoped BigOperators

theorem Prove2MeConjugatePower.total_variation_mixing :
    Filter.Tendsto wordTV Filter.atTop (nhds 0) := by sorry
