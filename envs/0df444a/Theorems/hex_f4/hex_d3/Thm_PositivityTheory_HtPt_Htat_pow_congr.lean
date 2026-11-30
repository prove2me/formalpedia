-- Prove2me | Theorems.hex_f4.hex_d3.Thm_PositivityTheory_HtPt_Htat_pow_congr
-- name    : PositivityTheory.HtPt.Htat.pow_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:55.032754+00:00
-- url     : https://prove2.me/theorems/f4d3df4d-3281-5dca-aac1-521210134863
-- title:
--   Htat: pow congr
-- statement:
--   The Htat construction uses the pow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatBcTors.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatBcTors.lean#L16-L19

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_3b.hex_93.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHt
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
variable {S Y : Scheme.{0}} {G : Over S} [GrpObj G]

theorem PositivityTheory.HtPt.Htat.pow_congr {a b : Y ⟶ S} (h : a = b) (g : Over.mk a ⟶ G) (g' : Over.mk b ⟶ G) (e : g.left = g'.left) (N : ℕ) :
    g ^ N = 1 ↔ g' ^ N = 1 := by sorry
