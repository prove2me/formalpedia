-- Prove2me | Theorems.hex_ee.hex_97.Thm_GlobalTheory_UMin_thetaInt_hasDiv
-- name    : GlobalTheory.UMin.thetaInt_hasDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:56:59.976324+00:00
-- url     : https://prove2.me/theorems/ee976136-c4a2-5e26-a207-600a039706bb
-- title:
--   UMin: theta Int has Div
-- statement:
--   The UMin construction uses the theta Int has Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsProjectivelyIntegralNormalModels.lean#L82-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsProjectivelyIntegralNormalModels.lean#L82-L192

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_fa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTripleFibrePrincipallyPolarisedDimensio
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsSameScaleAtTraitStatement
import Definitions.hex_79.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHasDivOfGenericPointProjectiveCoordsStatement
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapCoordsOfSymmetricThetaIsomorphicFibreStatement
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullbackStatement
import Definitions.hex_53.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFamiliesThetaSymmetricMinMemberCompareStatement
import Definitions.hex_c9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSymmetricFunctionValuesInGroundFieldStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_07.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaConstantsTwoLevelsMoveCartesianStatement
import Definitions.hex_f1.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListRealisedSystemUpToRootsOfUnityStatement
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedThetaSystemSectionGeneratesFieldFibresStatement
import Definitions.hex_b6.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivisorOfForallCompleteDvrPointsStatement
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreExistsGeneratorStableStatement
import Definitions.hex_1c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsProjectivelyIntegralNormalModels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UMin
open GlobalTheory.UMin.ThInt

theorem GlobalTheory.UMin.thetaInt_hasDiv : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (o : Type) [CommRing o] (m n : ℕ) (f : Xo.XF c ⟶ PSpace o n), Odd m → 3 ≤ m → IsUnit (m : o) → n + 1 = m ^ (4 * (Module.finrank ℚ E / 2 * (Dw.p + Dw.q))) → ThMap Xo.univ.t.G Xo.univ.t.PP.L Xo.univ.t.PP.rig m (pullback.fst _ _ : Xo.XF c ⟶ Xo.X) f → ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (S : ThetaSys o' Ω) (ρ : S.Real) (u : Sp (ratHull S.R) ⟶ Xo.XF c), UOver Xo c ρ.P (toRat S.R) u → ∀ (M : RatModel o' Ω) (g : M.Z ⟶ PSpace o n), Geo.Tor.IsNormalScheme M.Z → M.pt ≫ g = spMap (ratHull S.R).val.toRingHom ≫ u ≫ f → M.HasDiv S.th := by sorry
