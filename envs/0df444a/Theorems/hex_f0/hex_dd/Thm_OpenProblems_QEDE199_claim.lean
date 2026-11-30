-- Prove2me | Theorems.hex_f0.hex_dd.Thm_OpenProblems_QEDE199_claim
-- name    : OpenProblems.QEDE199.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:15:50.441603+00:00
-- url     : https://prove2.me/theorems/f0dd1262-bf1e-57b6-a781-68678e47d79a
-- title:
--   Are VT codes optimal single-deletion-correcting codes for every length?
-- statement:
--   Let $D(n)=\max\{|C|: C\subseteq\{0,1\}^n,\ \mathcal D_1(x)\cap\mathcal D_1(y)=\emptyset\ \forall x\ne y\in C\}$, where $\mathcal D_1(x)$ is the set of length-$(n-1)$ subsequences of $x$. Let $VT_0(n)=\{x\in\{0,1\}^n:\sum_{i=1}^n i x_i\equiv0\pmod{n+1}\}$, so $|VT_0(n)|=\frac{1}{2(n+1)}\sum_{d\mid n+1,\ d\text{ odd}}\varphi(d)\,2^{(n+1)/d}$. Decide whether $D(n)=|VT_0(n)|$ for all $n\ge1$.
-- source:
--   QED open problem QED-E199, https://floration.github.io/QED/#QED-E199

import Mathlib
import Definitions.hex_85.hex_ca.Def_QED_E199

namespace OpenProblems.QEDE199
theorem claim : Claim := by sorry
end OpenProblems.QEDE199
