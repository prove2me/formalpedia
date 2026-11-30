-- Prove2me | Theorems.hex_fc.hex_f4.Thm_PositivityTheory_HtPt_Mh_toPull_ofPull
-- name    : PositivityTheory.HtPt.Mh.toPull_ofPull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:11.298066+00:00
-- url     : https://prove2.me/theorems/fcf41f0c-b58e-5e03-b0b4-914babdabf30
-- title:
--   Mh: to Pull of Pull
-- statement:
--   The Mh construction uses the to Pull of Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MhTorusA.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MhTorusA.lean#L54-L57

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_75.hex_70.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhTorusA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mh
open scoped CategoryTheory.Obj
variable {S' S : Scheme.{0}} (x : S' ⟶ S) (G : Over S)

theorem PositivityTheory.HtPt.Mh.toPull_ofPull {Y : Over S'} (y : Y ⟶ (Over.pullback x).obj G) : toPull x G (ofPull x G y) = y := by sorry
