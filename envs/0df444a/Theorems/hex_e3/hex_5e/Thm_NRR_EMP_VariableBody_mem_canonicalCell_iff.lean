-- Prove2me | Theorems.hex_e3.hex_5e.Thm_NRR_EMP_VariableBody_mem_canonicalCell_iff
-- name    : NRR.EMP.VariableBody.mem_canonicalCell_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:44:00.433201+00:00
-- url     : https://prove2.me/theorems/e35e1c54-c50f-5c9d-a3c1-e2c609d1b5a7
-- title:
--   Variable Body: mem canonical Cell iff
-- statement:
--   **Halfspace membership characterization of the canonical cell.** A point lies in the canonical
--   power cell iff it lies in the parent body and satisfies every off-diagonal power-halfspace
--   inequality.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellGraph.lean#L46-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellGraph.lean#L46-L55

import Definitions.hex_b9.hex_b9.Def_NRR_EMP_VariableBody_CanonicalCell
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.mem_canonicalCell_iff
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) (i : Fin n) (y : Plane) :
    y ∈ ((canonicalCell sites hA hn z i).body : Set Plane) ↔
      y ∈ (z.1.body : Set Plane) ∧
      ∀ j : {j : Fin n // j ≠ i},
        ⟪sepNormal (sites z.2) i j.1, y⟫ ≤
          sepOffset (sites z.2) (normalizedWeight hA hn z.1 (sites z.2)) i j.1 := by sorry
