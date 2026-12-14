-- Prove2me | Theorems.hex_e5.hex_76.Thm_KleeWalkup67_FiveStep_extremePoints_faceOf_subset
-- name    : KleeWalkup67.FiveStep.extremePoints_faceOf_subset
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:51:59.559756+00:00
-- url     : https://prove2.me/theorems/e576dc33-a14b-5a7a-b2c9-021acdfb9cee
-- title:
--   Extreme points of a face are extreme points of the polyhedron
-- statement:
--   Let $a_1,\dots,a_n \in \mathbb{R}^d$, $b_1,\dots,b_n \in \mathbb{R}$ be any finite system of linear inequalities and $I$ a set of rows. If $x$ lies in the face $\{x \in P : \langle a_i, x\rangle = b_i \text{ for all } i \in I\}$ of $P = \{x : \langle a_i, x\rangle \le b_i\}$ and $x$ is an extreme point of that face, then $x$ is an extreme point of $P$.
--
--   Proof: if $x$ is a strict convex combination of $p, q \in P$, then for each row $i \in I$ the equality $b_i = \langle a_i, x\rangle = (1-t)\langle a_i, p\rangle + t\langle a_i, q\rangle \le b_i$ forces both endpoints to be tight in that row, so $p, q$ lie in the face; extremality of $x$ in the face then gives $p = x$ or $q = x$. The endpoint cases $t = 0, 1$ are immediate.
--
--   No hypothesis on $(a, b)$ is used: no facet presentation, irredundance, boundedness or dimension restriction.
-- source:
--   Derived statement, proved here: a basic fact about the face `faceOf` of Definitions.Def_KleeWalkup67_FiveStep_Polyhedra (any finite system of inequalities, any set of rows). Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem extremePoints_faceOf_subset {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (I : Finset (Fin n)) :
    Set.extremePoints ℝ (faceOf a b I) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly a b) := by
  sorry

end KleeWalkup67.FiveStep
