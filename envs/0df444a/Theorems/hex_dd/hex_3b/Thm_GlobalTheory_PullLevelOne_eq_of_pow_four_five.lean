-- Prove2me | Theorems.hex_dd.hex_3b.Thm_GlobalTheory_PullLevelOne_eq_of_pow_four_five
-- name    : GlobalTheory.PullLevelOne.eq_of_pow_four_five
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:11:14.448827+00:00
-- url     : https://prove2.me/theorems/dd3bb9cf-02d8-5b59-92ed-f487b4c9ec5e
-- title:
--   Pull Level One: eq of pow four five
-- statement:
--   The Pull Level One construction uses the eq of pow four five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpansionPullbackSourceLevelOne.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpansionPullbackSourceLevelOne.lean#L23-L30

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_5e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEInst
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedCrossIdentityGenericFibreStatement
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLeStatement
import Definitions.hex_80.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionPullbackSourceLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullLevelOne
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.PullLevelOne.eq_of_pow_four_five {R : Type*} [CommRing R] [IsDomain R] {x y : R} (h₄ : x ^ 4 = y ^ 4)
    (h₅ : x ^ 5 = y ^ 5) : x = y := by sorry
