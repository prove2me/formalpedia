-- Prove2me | Theorems.hex_b2.hex_c8.Thm_MW17_stage2_fullvis
-- name    : MW17.stage2_fullvis
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:33:23.761414+00:00
-- url     : https://prove2.me/theorems/b2c812a6-ece9-4cb5-914a-4e268258f9a1
-- title:
--   Lemma 5.10: full-visibility enclosing-branch alternative
-- statement:
--   For every successful path, supplied visible side and eligible pumping pair, either a producible path leaves the simulation zone or an enclosing branch satisfies the full native conclusion, including endpoint full visibility and TurnsFrom against the full reference branch.
-- source:
--   Meunier and Woods (2017), Lemma 5.10: full-visibility enclosing-branch alternative. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft

namespace MW17
theorem stage2_fullvis.{v} :
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ (P : List (PTile Label)), HSuccessful S m P →
    ∀ (s : Side), VisibleOnEllIn S m P s →
    ∀ (i j : ℕ), Lemma58Pair S m P s i j →
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (k + 1) ++ D) k := by sorry
end MW17
