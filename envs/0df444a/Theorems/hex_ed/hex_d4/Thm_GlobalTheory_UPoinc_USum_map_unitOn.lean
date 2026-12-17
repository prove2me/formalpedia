-- Prove2me | Theorems.hex_ed.hex_d4.Thm_GlobalTheory_UPoinc_USum_map_unitOn
-- name    : GlobalTheory.UPoinc.USum.map_unitOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:01:33.547286+00:00
-- url     : https://prove2.me/theorems/edd4605d-4d91-5182-97d0-d26d78ce0615
-- title:
--   USum: map unit On
-- statement:
--   The USum construction uses the map unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInverseNatCast.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInverseNatCast.lean#L48-L50

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutomorphismActsOnDeeperLevelLabels
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_b0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjectOfGenericFibreDvr
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValueUniqueStatement
import Definitions.hex_c1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedThetaValueSubsingletonBaseStatement
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValuePullbackBaseChangeStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValueTranslateOrthogonalTorsionStatement
import Definitions.hex_d0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValueStatement
import Definitions.hex_52.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInverseNatCast
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_71.Thm_GlobalTheory_Ex_Specialise_map_unitOn
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_ad.hex_cf.Thm_GlobalTheory_ZH_TorusPerp_map_unitOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {o Ω o' Ω' : Type} [CommRing o] [Field Ω] [Algebra o Ω] [CommRing o'] [Field Ω'] [Algebra o' Ω']
  {S : ThetaSys o Ω} {S' : ThetaSys o' Ω'} {ρ : S.Real} {ρ' : S'.Real} {lab : S.Gam → S'.Gam} {φ : Ω →+* Ω'}

theorem GlobalTheory.UPoinc.USum.map_unitOn {R K : Type} [CommRing R] [CommRing K] (y : R →+* K) (c : Rˣ) :
    Units.map (spMap y).appTop.hom.toMonoidHom (unitOn c) = unitOn (Units.map y.toMonoidHom c) := by sorry
