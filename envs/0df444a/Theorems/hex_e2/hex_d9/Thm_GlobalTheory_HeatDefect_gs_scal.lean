-- Prove2me | Theorems.hex_e2.hex_d9.Thm_GlobalTheory_HeatDefect_gs_scal
-- name    : GlobalTheory.HeatDefect.gs_scal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:13:56.295572+00:00
-- url     : https://prove2.me/theorems/e2d9252a-3908-51d5-9600-a03461349693
-- title:
--   Heat Defect: gs scal
-- statement:
--   The Heat Defect construction uses the gs scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorPeriodDefectIsCocycle.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorPeriodDefectIsCocycle.lean#L52-L63

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_a1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorActsOnFourierTermsStatement
import Definitions.hex_84.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionsThetaShiftTripleStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorPeriodDefectIsCocycle
import Theorems.hex_71.hex_ee.Thm_GlobalTheory_AddCoeff_gs_scal
import Theorems.hex_a2.hex_56.Thm_GlobalTheory_Algebraise_gs_scal
import Theorems.hex_80.hex_41.Thm_GlobalTheory_BoxFamScalar_gs_scal
import Theorems.hex_1b.hex_88.Thm_GlobalTheory_ConvFE_gs_scal
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_ExpansionSingleValued_gs_scal
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_9a.hex_05.Thm_GlobalTheory_PsiInt_gs_scal
import Theorems.hex_39.hex_db.Thm_GlobalTheory_QBox_gs_scal
import Theorems.hex_a0.hex_ab.Thm_GlobalTheory_RatioVal_gs_scal
import Theorems.hex_84.hex_bc.Thm_GlobalTheory_UU_ExpExt_gs_scal
import Theorems.hex_42.hex_0e.Thm_GlobalTheory_UU_ExpFrac_gs_scal
import Theorems.hex_88.hex_27.Thm_GlobalTheory_UU_ExpTotal_gs_scal
import Theorems.hex_41.hex_09.Thm_GlobalTheory_UU_ShiftExp_gs_scal
import Theorems.hex_28.hex_ac.Thm_GlobalTheory_UU_TorMul_gs_scal
import Theorems.hex_92.hex_6d.Thm_GlobalTheory_UU_Transl_gs_scal
import Theorems.hex_17.hex_14.Thm_GlobalTheory_UU_Weight_gs_scal
import Theorems.hex_56.hex_2f.Thm_GlobalTheory_ZH_IntegralSum_gs_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.HeatDefect
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R}

theorem GlobalTheory.HeatDefect.gs_scal (m : DegPre.BF Q (FractionRing R) ⟶ DegPre.BF Q (FractionRing R)) (z : (DegPre.BF Q (FractionRing R)).left)
    (c : R) : (m.left.stalkMap z).hom (gs (𝟙 _) (m.left z) ⊤ (scal (DegPre.BF Q (FractionRing R)).hom c)) =
      gs (𝟙 _) z ⊤ (scal (DegPre.BF Q (FractionRing R)).hom c) := by sorry
