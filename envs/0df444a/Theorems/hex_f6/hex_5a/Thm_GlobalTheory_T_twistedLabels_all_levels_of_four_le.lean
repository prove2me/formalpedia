-- Prove2me | Theorems.hex_f6.hex_5a.Thm_GlobalTheory_T_twistedLabels_all_levels_of_four_le
-- name    : GlobalTheory.T.twistedLabels_all_levels_of_four_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:31:09.457301+00:00
-- url     : https://prove2.me/theorems/f65a64c5-49c1-5fc7-a608-1ff27b7a1fad
-- title:
--   T: twisted Labels all levels of four le
-- statement:
--   The T construction uses the twisted Labels all levels of four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistedLabelsAllLevelsOfFourLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistedLabelsAllLevelsOfFourLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLe
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_fa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedLabels_all_levels_of_four_le : GlobalTheory.UT.LL → BrGtSt → AllS fun {_} _ _ _ {_} {_} {_} {_} {_} _ {_} {_} _ _ {_} _ {_} _ _ A u r {_} M _ {_} ν' J => M.P.TorsionIso → (∀ k, 4 ≤ k → Labels A u r M ν' J k) → ∀ k, 0 < k → Labels A u r M ν' J k := by sorry
