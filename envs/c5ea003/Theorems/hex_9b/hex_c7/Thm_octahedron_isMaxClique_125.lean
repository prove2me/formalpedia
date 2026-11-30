-- Prove2me | Theorems.hex_9b.hex_c7.Thm_octahedron_isMaxClique_125
-- name    : octahedron_isMaxClique_125
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T20:02:23.507569+00:00
-- url     : https://prove2.me/theorems/9bc789b3-bf20-4ea1-90bb-169183f34507
-- title:
--   `{1, 2, 5}` is a maximal clique (parts `0`, `1`, `2`).
-- statement:
--   `{1, 2, 5}` is a maximal clique (parts `0`, `1`, `2`).
--
--   ```lean
--   theorem octahedron_isMaxClique_125: IsMaxClique octahedron {1, 2, 5} := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/RamseyTheory/OctahedronNotCliqueHelly.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/RamseyTheory/OctahedronNotCliqueHelly.lean#L90

-- Thm stub generated from MachineLearning/RamseyTheory/OctahedronNotCliqueHelly.lean
import Mathlib
import Definitions.hex_69.hex_b1.Def_MachineLearning_RamseyTheory_OctahedronNotCliqueHelly

/-!
# The octahedron graph `K_{2,2,2}` is not clique-Helly

This file gives a self-contained, minimal formalization of the fact that the
octahedron graph (the complete tripartite graph `K_{2,2,2}`) is **not**
clique-Helly.

The vertex set is `Fin 6`, split into three parts of size two according to
`i / 2`:

* part `0` = `{0, 1}`,
* part `1` = `{2, 3}`,
* part `2` = `{4, 5}`.

Two vertices are adjacent iff they are distinct and lie in different parts.

A graph is *clique-Helly* if every family of maximal cliques that pairwise
intersect has a common vertex.  We exhibit three maximal cliques
`{0,2,4}`, `{0,3,5}`, `{1,2,5}` that pairwise intersect but have empty total
intersection, witnessing the failure of the Helly property.
-/

open SimpleGraph

theorem octahedron_isMaxClique_125: IsMaxClique octahedron {1, 2, 5} := by sorry
