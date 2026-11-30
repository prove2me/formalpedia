-- Prove2me | Theorems.hex_e0.hex_6c.Thm_OpenProblems_QEDE201_claim
-- name    : OpenProblems.QEDE201.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:47:01.749288+00:00
-- url     : https://prove2.me/theorems/e06cdd1f-ce06-433b-8d38-881996afdb79
-- title:
--   3-query locally decodable codes: beat the cubic lower bound
-- statement:
--   A map $E:\{0,1\}^k\to\{0,1\}^n$ is a $(3,\delta,\varepsilon)$-LDC if for each $i\in[k]$ there is a probability distribution $\mu_i$ on pairs $(S,f)$ with $S\in[n]^3$ and $f:\{0,1\}^3\to\{0,1\}$ such that for all $x\in\{0,1\}^k$ and all $y\in\{0,1\}^n$ with $d_H(y,E(x))\le\delta n$: $\Pr_{(S,f)\sim\mu_i}[f(y_S)=x_i]\ge\tfrac12+\varepsilon$. Prove: for all fixed $\delta,\varepsilon\in(0,1/2)$ there exist $c=c(\delta,\varepsilon)>0$ and $K$ such that every $(3,\delta,\varepsilon)$-LDC with $k\ge K$ has $n\ge k^{3+c}$. (Strengthening: $c$ independent of $\delta,\varepsilon$.)
-- source:
--   QED open problem QED-E201, https://floration.github.io/QED/#QED-E201

import Mathlib
import Definitions.hex_04.hex_a8.Def_QED_E201

namespace OpenProblems.QEDE201
theorem claim : Claim := by sorry
end OpenProblems.QEDE201
