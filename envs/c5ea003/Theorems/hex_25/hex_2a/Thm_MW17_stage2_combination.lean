-- Prove2me | Theorems.hex_25.hex_2a.Thm_MW17_stage2_combination
-- name    : MW17.stage2_combination
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:37:15.188244+00:00
-- url     : https://prove2.me/theorems/252a5fe3-a82e-4ec6-9e4c-4eefe801780b
-- title:
--   Section 6: finite-record combination into a universal blocker
-- statement:
--   For an arbitrary simulator at temperature one, a seed below the height, finiteness of successful paths and a complete record for every successful path imply a producible assembly strictly below the height that conflicts with every successful path.
-- source:
--   Meunier and Woods (2017), Section 6: finite-record combination into a universal blocker. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft

namespace MW17
theorem stage2_combination.{v} :
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+),
    (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
    {P : List (PTile Label) | HSuccessful S m P}.Finite →
    (∀ P : List (PTile Label), HSuccessful S m P →
      ∃ (s : Side) (k : ℕ) (D : List (PTile Label)), RecordFields S m P s k D) →
    ∃ a : S.State, S.Producible a ∧
      (∀ p ∈ a.1.support, p 1 < hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P a.1 := by sorry
end MW17
