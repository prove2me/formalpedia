-- Prove2me | Theorems.hex_de.hex_bc.Thm_GlobalTheory_SqLift_abelianLifting_of_schemeLifts
-- name    : GlobalTheory.SqLift.abelianLifting_of_schemeLifts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:58:54.346514+00:00
-- url     : https://prove2.me/theorems/debc4162-e6cd-5cf3-90ab-9570c831e3eb
-- title:
--   Sq Lift: abelian Lifting of scheme Lifts
-- statement:
--   The Sq Lift construction uses the abelian Lifting of scheme Lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianLiftingOfDeRhamUnobstructed.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianLiftingOfDeRhamUnobstructed.lean#L72-L78

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_3f.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianLifting_02f7672a419648e7
import Definitions.hex_bd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
import Definitions.hex_1f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCaseStatement
import Definitions.hex_cb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftAbelianSchemeOfSquareZeroStatement
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftHomomorphismOfSquareZeroStatement
import Definitions.hex_cd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfIsStep
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAbelianSchemeAlongSquareZeroFactorizationStatement
import Definitions.hex_34.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLiftingOfDeRhamUnobstructed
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

theorem GlobalTheory.SqLift.abelianLifting_of_schemeLifts :
    AbelianDeRham → AbelianSchemeLifts → AbelianUnobstructed → AbelianLifting := by sorry
