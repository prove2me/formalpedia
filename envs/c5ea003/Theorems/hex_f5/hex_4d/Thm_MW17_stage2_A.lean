-- Prove2me | Theorems.hex_f5.hex_4d.Thm_MW17_stage2_A
-- name    : MW17.stage2_A
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:31:33.272534+00:00
-- url     : https://prove2.me/theorems/f54d921f-b69b-4440-9c73-09873b96a580
-- title:
--   Section 6: shape, finite paths, windows and seed clearance
-- statement:
--   Equivalent productions yields the native zone, seed-cage and terminal-top conditions. Those conditions imply seed-below, finite successful paths, both pumping windows for every supplied successful path and visible side, and seed clearance for every eligible abscissa. The target and simulator label universes remain independent.
-- source:
--   Meunier and Woods (2017), Section 6: shape, finite paths, windows and seed clearance. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft

namespace MW17
theorem stage2_A.{u, v} :
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))),
    Tile.Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) →
    ZoneField S N m ∧ CageField S m ∧ TerminalTopField S N m) ∧
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ q, S.seed q ≠ none → q 1 < hHeight m) ∧
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    {P : List (PTile Label) | HSuccessful S m P}.Finite ∧
    (∀ (P : List (PTile Label)), HSuccessful S m P →
      ∀ s : Side, VisibleOnEllIn S m P s →
        ∃ i j, Lemma58Pair S m P s i j ∧ Window S m P s i ∧ Window S m P s j) ∧
    (∀ x2 : ℤ, 4 * (m : ℤ) + 1 ≤ x2 → SeedClear S x2)) := by sorry
end MW17
