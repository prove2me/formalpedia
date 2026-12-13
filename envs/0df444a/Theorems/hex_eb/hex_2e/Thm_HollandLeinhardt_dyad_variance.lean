-- Prove2me | Theorems.hex_eb.hex_2e.Thm_HollandLeinhardt_dyad_variance
-- name    : HollandLeinhardt.dyad_variance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:31:48.325672+00:00
-- url     : https://prove2.me/theorems/eb2e1854-39a7-5bce-b07b-aa13b09652fe
-- title:
--   The variance of a dyad count
-- statement:
--   Let $X$ be a random digraph on $g$ nodes (arc indicators $X(\omega)_{ij}$, each measurable) under a probability measure $\mu$, and classify each induced subgraph on a set $K$ of nodes by its isomorphism class (`subgraphClass`). Write $H_u$ for the number of subgraphs of the given size in class $u$, $\bar p(u)$ for the average probability of class $u$, and $\bar p_j(u,v)$ for the average joint probability over pairs of node sets sharing $j$ nodes, as in Wasserman–Faust (14.16). For every dyad type $u$,
--   $$\operatorname{Var}(H_u) = \binom g2\Big\{\bar p(u)\big(1 - \bar p(u)\big) + \binom{g-2}{2}\big[\bar p_0(u,u) - \bar p(u)^2\big] + 2(g-2)\big[\bar p_1(u,u) - \bar p(u)^2\big]\Big\}.$$
--
--   _Role:_ formula (14.17) for $k = 2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L105-L118

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.dyad_variance (u : IsoClass 2) :
    Var[H 2 (subgraphClass 2 X) u; μ] = g.choose 2 *
      (pbar μ 2 (subgraphClass 2 X) u * (1 - pbar μ 2 (subgraphClass 2 X) u) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2)) := by sorry
