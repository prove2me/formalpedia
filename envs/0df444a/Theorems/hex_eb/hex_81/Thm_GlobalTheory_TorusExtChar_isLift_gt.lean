-- Prove2me | Theorems.hex_eb.hex_81.Thm_GlobalTheory_TorusExtChar_isLift_gt
-- name    : GlobalTheory.TorusExtChar.isLift_gt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:52:42.934438+00:00
-- url     : https://prove2.me/theorems/eb81cf86-c650-469f-8716-ad7515902acc
-- title:
--   Torus Ext Char: is Lift gt
-- statement:
--   The Torus Ext Char construction uses the is Lift gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtensionComplexPointsEqCharacters.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtensionComplexPointsEqCharacters.lean#L144-L154

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {D : Out.DegPre ℂ} {g : ℕ} (u : HolUnif D.P.A D.P.L g)
variable {u} {ct : D.X →+ (Fin g → ℂ)}

theorem GlobalTheory.TorusExtChar.isLift_gt (hc : ∀ x, u.ex (ct x) = D.c x) (z : Fin g → ℂ) (x : D.X) :
    IsLift u (Y := Sp ℂ) (Out.DegPre.gtφ D ℂ (pt u z) x) (𝟙 _) ![ct x + z, ct x, z, 0] := by sorry
