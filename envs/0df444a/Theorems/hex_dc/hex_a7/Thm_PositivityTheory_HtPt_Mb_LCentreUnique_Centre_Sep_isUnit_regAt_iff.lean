-- Prove2me | Theorems.hex_dc.hex_a7.Thm_PositivityTheory_HtPt_Mb_LCentreUnique_Centre_Sep_isUnit_regAt_iff
-- name    : PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep.isUnit_regAt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:59:37.766068+00:00
-- url     : https://prove2.me/theorems/dca79c8e-9d54-4ca6-a973-1fb1caaafbfd
-- title:
--   Sep: is Unit reg At iff
-- statement:
--   The Sep construction uses the is Unit reg At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLCentreUnique.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLCentreUnique.lean#L20-L31

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_16.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentreUnique
import Theorems.hex_f6.hex_08.Thm_PositivityTheory_HtPt_Mb_LCentre_Centre_isUnit_regAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LCentreUnique PositivityTheory.HtPt.Mb.LCentreUnique.Centre PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField

theorem PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep.isUnit_regAt_iff {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (p : Cpt ξ)
    (a : regAt ξ p) : IsUnit a ↔ unitAt ξ p (a : Ω) := by sorry
