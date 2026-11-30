-- Prove2me | Theorems.hex_e7.hex_32.Thm_GlobalTheory_SqLift_liftObj_step
-- name    : GlobalTheory.SqLift.liftObj_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:27.352805+00:00
-- url     : https://prove2.me/theorems/e7320b41-0c46-5ef6-a258-c85a1716d49a
-- title:
--   Sq Lift: lift Obj step
-- statement:
--   The Sq Lift construction uses the lift Obj step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAbelianSchemeAlongSquareZeroFactorization.lean#L44-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAbelianSchemeAlongSquareZeroFactorization.lean#L44-L111

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReductionStatement
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeDividedPowerLiftTowerStatement
import Definitions.hex_be.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntermediateGrpPullbackAbelianSchemeStatement
import Definitions.hex_c7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCrystalTwoReductionsAgreeFiltrationStatement
import Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAbelianSchemeAlongSquareZeroFactorization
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqLift

theorem GlobalTheory.SqLift.liftObj_step : AbelianDeRham → AbelianUnobstructed → ∀ (R R₁ R₀ : Type) [CommRing R] [CommRing R₁]
    [CommRing R₀] (I J : Ideal R) (I₁ : Ideal R₁) (κ : DividedPowers I) (π : R →+* R₀)
    (hJ : J ^ 2 = 0) (ρ : R →+* R₁) (κ₁ : DividedPowers I₁) (π₁ : R₁ →+* R₀), IsStep κ π hJ ρ κ₁ π₁ →
    LiftObj (divided₂ hJ) ρ → LiftObj κ₁ π₁ → LiftObj κ π := by sorry
