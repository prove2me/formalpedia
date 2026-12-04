-- Prove2me | Theorems.hex_e2.hex_f0.Thm_P2M_ChowFormHeightComparison__CF_V_pushStalk_smul_c326e647fc07
-- name    : P2M_ChowFormHeightComparison__CF_V_pushStalk_smul_c326e647fc07
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:08.369633+00:00
-- url     : https://prove2.me/theorems/e2f0ba52-964a-5b29-8263-72ad1e078da7
-- title:
--   P2 M Chow Form Height Comparison  CF V push Stalk smul c326e647fc07: P2 M Chow Form Height Comparison  CF V push Stalk smul c326e647fc07
-- statement:
--   The P2 M Chow Form Height Comparison  CF V push Stalk smul c326e647fc07 construction uses the P2 M Chow Form Height Comparison  CF V push Stalk smul c326e647fc07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L35-L42

import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.VB
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (G : Y.Modules)
omit [IsClosedImmersion i]

theorem P2M_ChowFormHeightComparison__CF_V_pushStalk_smul_c326e647fc07 (y : Y) (r : X.presheaf.stalk (i y))
    (t : (((Scheme.Modules.pushforward i).obj G).presheaf.stalk (i y) :)) :
    pushStalk i G y (r • t) = i.stalkMap y r • pushStalk i G y t := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«pushStalk_smul» := P2M_ChowFormHeightComparison__CF_V_pushStalk_smul_c326e647fc07
