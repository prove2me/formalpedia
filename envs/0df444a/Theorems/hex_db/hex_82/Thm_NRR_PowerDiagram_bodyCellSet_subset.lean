-- Prove2me | Theorems.hex_db.hex_82.Thm_NRR_PowerDiagram_bodyCellSet_subset
-- name    : NRR.PowerDiagram.bodyCellSet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:48:43.991188+00:00
-- url     : https://prove2.me/theorems/db828737-6264-4734-96df-90f645d10d67
-- title:
--   Power Diagram: body Cell Set subset
-- statement:
--   A restricted power cell is contained in the body `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L36-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L36-L39

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellSet_subset (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    bodyCellSet K s w i ⊆ (K : Set Plane) := by sorry
