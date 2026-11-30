-- Prove2me | Theorems.hex_fe.hex_45.Thm_OpenProblems_QEDM134_claim
-- name    : OpenProblems.QEDM134.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:16.046154+00:00
-- url     : https://prove2.me/theorems/fe45f9a6-7899-5921-bcc4-1f29eb72069c
-- title:
--   Binary codes near distance 1/2: remove the logarithm
-- statement:
--   Let $A_2(n,d)=\max\{|C|:C\subseteq\{0,1\}^n,\ d_H(x,y)\ge d\ \forall x\ne y\in C\}$. Prove that there is an absolute constant $K$ such that for every $\varepsilon\in(0,1/4]$, $\limsup_{n\to\infty}\frac1n\log_2A_2\!\left(n,\lceil(\tfrac12-\varepsilon)n\rceil\right)\le K\varepsilon^2$.
-- source:
--   QED open problem QED-M134, https://floration.github.io/QED/#QED-M134

import Mathlib
import Definitions.hex_ec.hex_c5.Def_QED_M134

namespace OpenProblems.QEDM134
theorem claim : Claim := by sorry
end OpenProblems.QEDM134
