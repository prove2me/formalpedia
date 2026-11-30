-- Prove2me | Theorems.hex_f9.hex_8a.Thm_OpenProblems_QEDM114_claim
-- name    : OpenProblems.QEDM114.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:55:13.261688+00:00
-- url     : https://prove2.me/theorems/f98a3a6d-3755-4d7d-94b5-5cf40d0d81d3
-- title:
--   Is there an aperiodic polyomino?
-- statement:
--   A polyomino is a finite $P\subset\mathbb Z^2$ such that the union of the closed unit squares $c+[0,1]^2$, $c\in P$, is a closed topological disk. A tiling by $P$ is a set $\mathcal T$ of tiles $g(P)$, with $g(x)=Ax+b$, $A\in D_4\subset GL_2(\mathbb Z)$ and $b\in\mathbb Z^2$, that partition $\mathbb Z^2$. $P$ is aperiodic if some tiling exists but no tiling satisfies $\mathcal T+v=\mathcal T$ for any $v\in\mathbb Z^2\setminus\{0\}$. Problem: does an aperiodic polyomino exist? Board Claim: yes. A proof that every polyomino that tiles also has a periodic tiling settles the problem negatively. (Variant: allow holes, i.e. require only that $P$ is edge-connected.)
-- source:
--   QED open problem QED-M114, https://floration.github.io/QED/#QED-M114

import Mathlib
import Definitions.hex_0a.hex_fb.Def_QED_M114

namespace OpenProblems.QEDM114
theorem claim : Claim := by sorry
end OpenProblems.QEDM114
