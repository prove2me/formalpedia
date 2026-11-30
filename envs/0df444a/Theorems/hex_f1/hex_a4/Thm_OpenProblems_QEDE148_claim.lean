-- Prove2me | Theorems.hex_f1.hex_a4.Thm_OpenProblems_QEDE148_claim
-- name    : OpenProblems.QEDE148.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:47.99065+00:00
-- url     : https://prove2.me/theorems/f1a49693-c5d3-5ee0-b666-cb8599b18a39
-- title:
--   Largest lattice 4-polytope with one interior lattice point
-- statement:
--   Let $P=\operatorname{conv}(V)\subset\mathbb{R}^4$ with $V\subset\mathbb{Z}^4$ finite and $|\operatorname{int}(P)\cap\mathbb{Z}^4|=1$. Prove that $\operatorname{vol}_4(P)\le 147=\tfrac{2(s_4-1)^2}{4!}$, where $s_1=2,s_2=3,s_3=7,s_4=43$ are the Sylvester numbers. Equality holds for $\operatorname{conv}(0,2e_1,3e_2,7e_3,84e_4)$. (Here vol is Euclidean volume, so normalized volume is $3528$. The same bound $2(s_d-1)^2/d!$ is conjectured for every $d\ge4$.)
-- source:
--   QED open problem QED-E148, https://floration.github.io/QED/#QED-E148

import Mathlib
import Definitions.hex_90.hex_0d.Def_QED_E148

namespace OpenProblems.QEDE148
theorem claim : Claim := by sorry
end OpenProblems.QEDE148
