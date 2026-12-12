-- Prove2me | Theorems.hex_f2.hex_1e.Thm_Figure8_chenciner_montgomery
-- name    : Figure8.chenciner_montgomery
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-11T22:46:30.832483+00:00
-- url     : https://prove2.me/theorems/f21e8a10-6346-53d3-a2e3-a429546ef84a
-- title:
--   Chenciner–Montgomery: the figure-eight exists
-- statement:
--   **Theorem (Chenciner–Montgomery 2000).** There exist a curve $x : \mathbb{R} \to \mathbb{C}$ and a period $T$ such that `IsFigureEight 3 x T`: three unit masses following $x$, a third of a period apart, form a collision-free $C^2$ solution of Newton's equations, and $x$ is a $T$-periodic figure-eight centred at the origin, with $x(-t) = -x(t)$, $x(t+T/2) = -\overline{x(t)}$, and a simple right lobe in the open right half-plane for $0 < t < T/2$.
--
--   This is the main theorem of Chenciner–Montgomery, proved by minimizing the Lagrangian action among loops with the eight's symmetries and ruling out collisions by an action comparison.
-- source:
--   Chenciner, Montgomery, A remarkable periodic solution of the three-body problem in the case of equal masses, Ann. of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268, main theorem (Section 1)

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate

namespace Figure8

/-- **Chenciner–Montgomery (2000).** There is a figure-eight choreography for three equal
masses. -/
theorem chenciner_montgomery : ∃ x T, IsFigureEight 3 x T := by sorry

end Figure8
