-- Prove2me | Theorems.hex_e5.hex_5c.Thm_OpenProblems_QEDE113_claim
-- name    : OpenProblems.QEDE113.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:51:13.951408+00:00
-- url     : https://prove2.me/theorems/e55c9109-e57d-40b4-a720-06ea8b8de066
-- title:
--   Does the self-avoiding-walk growth ratio converge on the square lattice?
-- statement:
--   Let $c_n=\#\{(\omega_0,\dots,\omega_n)\in(\mathbb Z^2)^{n+1}:\omega_0=0,\ \|\omega_{i+1}-\omega_i\|_1=1,\ \omega_i\neq\omega_j\ (i\neq j)\}$ and $\mu=\lim_n c_n^{1/n}$. Prove that $\lim_{n\to\infty} c_{n+1}/c_n$ exists. (Given Kesten's theorem $c_{n+2}/c_n\to\mu^2$, this is equivalent to $c_{n+1}/c_n\to\mu$, i.e. to the even and odd subsequences of $c_{n+1}/c_n$ having the same limit.)
-- source:
--   QED open problem QED-E113, https://floration.github.io/QED/#QED-E113

import Mathlib
import Definitions.hex_f6.hex_d0.Def_QED_E113

namespace OpenProblems.QEDE113
theorem claim : Claim := by sorry
end OpenProblems.QEDE113
