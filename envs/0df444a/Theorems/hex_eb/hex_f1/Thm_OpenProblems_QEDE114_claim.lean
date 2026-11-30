-- Prove2me | Theorems.hex_eb.hex_f1.Thm_OpenProblems_QEDE114_claim
-- name    : OpenProblems.QEDE114.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:56.80492+00:00
-- url     : https://prove2.me/theorems/ebf16a1f-949f-5112-89a1-7d72524b3f59
-- title:
--   Planar self-avoiding walk spreads at least diffusively
-- statement:
--   Let $\mathrm{SAW}_n$ be the set of $n$-step self-avoiding walks on $\mathbb Z^2$ starting at $0$ and $\langle|\omega(n)|^2\rangle_n=|\mathrm{SAW}_n|^{-1}\sum_{\omega\in\mathrm{SAW}_n}\|\omega_n\|_2^2$. Prove $\liminf_{n\to\infty}\langle|\omega(n)|^2\rangle_n/n>0$, equivalently: there is $c>0$ with $\langle|\omega(n)|^2\rangle_n\ge c\,n$ for all $n\ge1$.
-- source:
--   QED open problem QED-E114, https://floration.github.io/QED/#QED-E114

import Mathlib
import Definitions.hex_f6.hex_af.Def_QED_E114

namespace OpenProblems.QEDE114
theorem claim : Claim := by sorry
end OpenProblems.QEDE114
