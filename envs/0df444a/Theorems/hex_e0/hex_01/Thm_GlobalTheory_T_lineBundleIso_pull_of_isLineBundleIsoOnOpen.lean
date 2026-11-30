-- Prove2me | Theorems.hex_e0.hex_01.Thm_GlobalTheory_T_lineBundleIso_pull_of_isLineBundleIsoOnOpen
-- name    : GlobalTheory.T.lineBundleIso_pull_of_isLineBundleIsoOnOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:21:16.041731+00:00
-- url     : https://prove2.me/theorems/e001a786-a8ad-471a-b87e-4091630dea6a
-- title:
--   T: line Bundle Iso pull of is Line Bundle Iso On Open
-- statement:
--   The T construction uses the line Bundle Iso pull of is Line Bundle Iso On Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullOfIsLineBundleIsoOnOpenStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullOfIsLineBundleIsoOnOpenStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpen
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_97.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lineBundleIso_pull_of_isLineBundleIsoOnOpen : ∀ (X Z : Scheme.{0}) (W : X.Opens) (L M : LB X) (w : Cmp W L M) (r : Z ⟶ X), IsoOn W L M w → (∀ z, r z ∈ W) → LBIso (L.pull r) (M.pull r) := by sorry
