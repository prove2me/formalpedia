-- Prove2me | Theorems.hex_ff.hex_50.Thm_OpenProblems_QEDE070_claim
-- name    : OpenProblems.QEDE070.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:00.620438+00:00
-- url     : https://prove2.me/theorems/ff50b4ce-fdc6-5a31-8f84-b0cec457061c
-- title:
--   Fibonacci-modulated growing Jacobi matrix
-- statement:
--   Let $f=f_1f_2f_3\cdots=0100101001001\cdots\in\{0,1\}^{\mathbb N}$ be the Fibonacci word, the fixed point of $0\mapsto01,\ 1\mapsto0$. Let $J$ be the Jacobi operator on $\ell^2(\mathbb N)$ with $(Ju)_n=a_{n-1}u_{n-1}+a_nu_{n+1}$, where $a_n=\sqrt n\,(1+f_n)$ and $a_0u_0:=0$. Since $\sum 1/a_n=\infty$, $J$ is self-adjoint (Carleman). Determine the spectral type of $J$. In particular: is $\sigma_{ac}(J)\neq\emptyset$? Is $\sigma_{ac}(J)=\mathbb R$? Is the spectrum on some interval pure point or singular continuous?
-- source:
--   QED open problem QED-E070, https://floration.github.io/QED/#QED-E070

import Mathlib
import Definitions.hex_bd.hex_4c.Def_QED_E070

namespace OpenProblems.QEDE070
theorem claim : Claim := by sorry
end OpenProblems.QEDE070
