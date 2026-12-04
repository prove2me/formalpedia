-- Prove2me | Theorems.hex_e1.hex_31.Thm_UpperTheory_V_Af_CuspFin_isZFinite_toArch
-- name    : UpperTheory.V.Af.CuspFin.isZFinite_toArch
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:04.386278+00:00
-- url     : https://prove2.me/theorems/e1314d7a-2a0c-58ce-9a63-23327816e6e8
-- title:
--   Cusp Fin: is ZFinite to Arch
-- statement:
--   The Cusp Fin construction uses the is ZFinite to Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/ExistsZalgOfCenterU.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/ExistsZalgOfCenterU.lean#L105-L112

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}

theorem UpperTheory.V.Af.CuspFin.isZFinite_toArch {φ : TR.Sm F a}
    (h : FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (TR.Sm F a) => z φ) '' TR.Zalg F a))) :
    IsZFinite (toArch F a φ) := by sorry
