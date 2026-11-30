-- Prove2me | Theorems.hex_fb.hex_80.Thm_GM_mckay_decomposition_low
-- name    : GM.mckay_decomposition_low
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T20:25:06.828803+00:00
-- url     : https://prove2.me/theorems/fb801e91-1b2a-4ec6-b296-b4b078b70f60
-- title:
--   The first McKay decompositions: 196884 = 1 + 196883 and 21493760 = 1 + 196883 + 21296876
-- statement:
--   The first two McKay decompositions: the q coefficient and the q^2 coefficient of the J-invariant decompose into the first irreducible dimensions of the monster: 196884 = 1 + 196883 (= r1 + r2) and 21493760 = 1 + 196883 + 21296876 (= r1 + r2 + r3). This is McKay's observation that 'the coefficient of q (namely 196884) was precisely one more than the degree of the smallest faithful complex representation of the monster group', formalized as the decomposition '196884=r1+r2', '21493760=r1+r2+r3'.
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file) ('196884=r1+r2', '21493760=r1+r2+r3', 'the coefficient of q (namely 196884) was precisely one more than the degree of the smallest faithful complex representation of the monster group')

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

/-!
McKay's observation at the first two coefficients: the q-expansion of the J-invariant
"J(τ)=1q+744+196884q+21493760q2+…" has "196884=r1+r2" and "21493760=r1+r2+r3", the
decompositions into the dimensions "rₙ = 1, 196883, 21296876, …" of the irreducible
representations of the monster group.
-/

namespace GM

theorem mckay_decomposition_low :
    GM.jCoeff 1 = 1 + 196883 ∧ GM.jCoeff 2 = 1 + 196883 + 21296876 := by sorry

end GM
