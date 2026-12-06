-- Prove2me | Theorems.hex_0b.hex_f9.Thm_MW17_stage2_T
-- name    : MW17.stage2_T
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:36:49.945581+00:00
-- url     : https://prove2.me/theorems/0bf91f03-82d9-487f-a173-3ef63ff784a1
-- title:
--   Lemma T: conflict for a competing successful path
-- statement:
--   Given a seed below the height and a complete native record, every competing successful path satisfying the prefix, successor, visibility and profile-height hypotheses conflicts with the assembly of the recorded prefix followed by the branch with its last tile removed.
-- source:
--   Meunier and Woods (2017), Lemma T: conflict for a competing successful path. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft

namespace MW17
theorem stage2_T.{v} :
  ∀ {Label : Type v} [DecidableEq Label] {S : System 2 Label} {m : ℕ+},
    (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
    ∀ {P : List (PTile Label)} (s : Side) (k : ℕ) (D : List (PTile Label)),
    RecordFields S m P s k D →
    ∀ {X : List (PTile Label)}, HSuccessful S m X →
    (∀ i, i ≤ k → tl X i = tl P i) →
    ps X (k + 1) = ps D 0 → Visible X k →
    MW17.Profile.y (ell2 S m) X 1 = MW17.Profile.y (ell2 S m) P 1 →
    ConflictsWith X (Tile.ATAM.Paths.TypedWord.asm (P.take (k + 1) ++ D.dropLast)) := by sorry
end MW17
