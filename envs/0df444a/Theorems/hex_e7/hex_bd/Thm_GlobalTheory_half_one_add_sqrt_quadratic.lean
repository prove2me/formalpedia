-- Prove2me | Theorems.hex_e7.hex_bd.Thm_GlobalTheory_half_one_add_sqrt_quadratic
-- name    : GlobalTheory.half_one_add_sqrt_quadratic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:01.097685+00:00
-- url     : https://prove2.me/theorems/e7bd61e0-1e64-514b-9e5d-bf4a94cceb5d
-- title:
--   Global Theory: half one add sqrt quadratic
-- statement:
--   The Global Theory construction uses the half one add sqrt quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEllipticCurveExistsOfUniformisation.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEllipticCurveExistsOfUniformisation.lean#L22-L30

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEllipticCurvePolarisedLatticeFamilyStatement
import Definitions.hex_5c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStableStatement
import Definitions.hex_cc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieNormSqIffEqPiDivCovolume
import Definitions.hex_2e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeUnifFibreEqOfPeriod
import Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_QuadraticEquationOfDerivative
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_e4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHomsStatement
import Definitions.hex_cf.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogLieNormSqEqMeanLogEtaStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersSqrtNegThreeModFour
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEllipticCurveExistsOfUniformisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory

theorem GlobalTheory.half_one_add_sqrt_quadratic {K : Type} [Field K] [CharZero K] {d : ℕ} (h4 : d % 4 = 3) {r w : K}
    (hr : r ^ 2 = -(d : K)) (hw : 2 * w = 1 + r) : w * w + (((1 + d) / 4 : ℕ) : K) = w := by sorry
