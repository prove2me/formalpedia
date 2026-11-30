-- Prove2me | Theorems.hex_ee.hex_6a.Thm_OpenProblems_QEDM108_claim
-- name    : OpenProblems.QEDM108.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:03.927044+00:00
-- url     : https://prove2.me/theorems/ee6ad299-6dfe-4c7c-8be7-60438f40fee3
-- title:
--   Does the variance of the LCS of two random binary strings tend to infinity?
-- statement:
--   For independent uniform $X,Y\in\{0,1\}^n$ let $L_n=\mathrm{LCS}(X,Y)$. Prove that $\lim_{n\to\infty}\mathrm{Var}(L_n)=\infty$. (Known: $\mathrm{Var}(L_n)\le n/4$; the stronger $\mathrm{Var}(L_n)\ge cn$ is the uniform case of Waterman's conjecture.)
-- source:
--   QED open problem QED-M108, https://floration.github.io/QED/#QED-M108

import Mathlib
import Definitions.hex_19.hex_ce.Def_QED_M108

namespace OpenProblems.QEDM108
theorem claim : Claim := by sorry
end OpenProblems.QEDM108
