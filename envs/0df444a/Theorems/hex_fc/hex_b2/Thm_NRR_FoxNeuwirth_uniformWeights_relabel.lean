-- Prove2me | Theorems.hex_fc.hex_b2.Thm_NRR_FoxNeuwirth_uniformWeights_relabel
-- name    : NRR.FoxNeuwirth.uniformWeights_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:20:47.940456+00:00
-- url     : https://prove2.me/theorems/fcb234cc-00e9-5374-a237-45cad57b5cc6
-- title:
--   Fox Neuwirth: uniform Weights relabel
-- statement:
--   Uniform weights are fixed by every relabeling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L43-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L43-L49

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.uniformWeights_relabel
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) :
    FoxNeuwirthWeights.relabel sigma (uniformWeights hp) =
      uniformWeights hp := by sorry
