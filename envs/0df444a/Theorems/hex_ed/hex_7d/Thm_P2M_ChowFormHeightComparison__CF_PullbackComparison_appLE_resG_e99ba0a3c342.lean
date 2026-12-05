-- Prove2me | Theorems.hex_ed.hex_7d.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342
-- name    : P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:37.566701+00:00
-- url     : https://prove2.me/theorems/ed7d1bfa-851f-57c7-9364-88bcd38c5bfb
-- title:
--   P2 M Chow Form Height Comparison  CF Pullback Comparison app LE res G e99ba0a3c342: P2 M Chow Form Height Comparison  CF Pullback Comparison app LE res G e99ba0a3c342
-- statement:
--   The P2 M Chow Form Height Comparison  CF Pullback Comparison app LE res G e99ba0a3c342 construction uses the P2 M Chow Form Height Comparison  CF Pullback Comparison app LE res G e99ba0a3c342 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L24-L27

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)

theorem P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342 {U U' : Z.Opens} {V : Y.Opens} (e : V ≤ i ⁻¹ᵁ U') (h : U' ≤ U) (e' : V ≤ i ⁻¹ᵁ U) (a : Γ(Z, U)) :
    (i.appLE U' V e).hom (resG Z h a) = (i.appLE U V e').hom a := by sorry

alias «ChowFormHeightComparison₂».«CF».«PullbackComparison».«appLE_resG» := P2M_ChowFormHeightComparison__CF_PullbackComparison_appLE_resG_e99ba0a3c342
