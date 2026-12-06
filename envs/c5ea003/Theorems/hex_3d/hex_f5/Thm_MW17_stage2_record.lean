-- Prove2me | Theorems.hex_3d.hex_f5.Thm_MW17_stage2_record
-- name    : MW17.stage2_record
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:34:57.150359+00:00
-- url     : https://prove2.me/theorems/3df51f5c-5a95-4531-895b-1b73807be1d2
-- title:
--   Section 5: complete records for successful paths
-- statement:
--   Every successful path has a side, index and branch satisfying all eight native record fields, including full visibility and seed clearance at every abscissa in the closed interval. Full-branch and dropLast placements are preserved.
-- source:
--   Meunier and Woods (2017), Section 5: complete records for successful paths. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft

namespace MW17
theorem stage2_record.{v} :
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ P : List (PTile Label), HSuccessful S m P →
      ∃ (s : Side) (k : ℕ) (D : List (PTile Label)), RecordFields S m P s k D := by sorry
end MW17
