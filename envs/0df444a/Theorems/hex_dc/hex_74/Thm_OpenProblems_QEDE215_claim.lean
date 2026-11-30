-- Prove2me | Theorems.hex_dc.hex_74.Thm_OpenProblems_QEDE215_claim
-- name    : OpenProblems.QEDE215.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:51:47.827598+00:00
-- url     : https://prove2.me/theorems/dc7431d9-82b8-475e-a988-6f82b05bd3b5
-- title:
--   Ovoids of the parabolic quadric Q(6,q) when q is not a power of 3
-- statement:
--   Let $q=p^h$ with $p\ge5$ prime and $h\ge2$. Put $Q(x)=x_0x_1+x_2x_3+x_4x_5+x_6^2$ on $\mathbb F_q^7$ and $B(x,y)=Q(x+y)-Q(x)-Q(y)$. Decide whether there is a set $S\subseteq\mathbb F_q^7\setminus\{0\}$ with $|S|=q^3+1$, $Q(v)=0$ for all $v\in S$, and $B(v,w)\ne0$ for all distinct $v,w\in S$ (i.e. whether $Q(6,q)$ has an ovoid). The smallest open case is $q=25$; it is widely expected that no such $S$ exists.
-- source:
--   QED open problem QED-E215, https://floration.github.io/QED/#QED-E215

import Mathlib
import Definitions.hex_06.hex_a9.Def_QED_E215

namespace OpenProblems.QEDE215
theorem claim : Claim := by sorry
end OpenProblems.QEDE215
