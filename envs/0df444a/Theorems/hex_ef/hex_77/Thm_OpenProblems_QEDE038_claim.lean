-- Prove2me | Theorems.hex_ef.hex_77.Thm_OpenProblems_QEDE038_claim
-- name    : OpenProblems.QEDE038.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:56.824801+00:00
-- url     : https://prove2.me/theorems/ef77d7b2-eb85-5dc6-9c77-abc7b228a2c6
-- title:
--   The first decimal digit of the square-lattice site percolation threshold
-- statement:
--   Let $p_c=p_c^{\mathrm{site}}(\mathbb Z^2)=\sup\{p:\theta(p)=0\}$, where $\theta(p)$ is the probability under product Bernoulli($p$) site percolation on $\mathbb Z^2$ (nearest-neighbour adjacency) that the origin lies in an infinite open cluster. Prove, by a deterministic argument (computer assistance with exact or interval arithmetic allowed, statistical sampling not), that $p_c<3/5$. With the known $p_c>0.556$, this gives $p_c\in(0.5,0.6)$.
-- source:
--   QED open problem QED-E038, https://floration.github.io/QED/#QED-E038

import Mathlib
import Definitions.hex_da.hex_4f.Def_QED_E038

namespace OpenProblems.QEDE038
theorem claim : Claim := by sorry
end OpenProblems.QEDE038
