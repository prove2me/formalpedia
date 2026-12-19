-- Prove2me | Theorems.hex_dc.hex_12.Thm_UpperTheory_V_Z_J_D_infDim
-- name    : UpperTheory.V.Z.J.D.infDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:00:35.176918+00:00
-- url     : https://prove2.me/theorems/dc127f74-e76c-59c6-94b0-5af5a1b430fd
-- title:
--   D: inf Dim
-- statement:
--   The D construction uses the inf Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/InfDim.lean#L331-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/InfDim.lean#L331-L366

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_4e.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PlaceBetween
import Definitions.hex_07.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsTensorDualEmbeddingOfHasWeightAt
import Definitions.hex_0d.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PlaceEmbeddingsBijectiveInfinitePlaces
import Definitions.hex_32.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInfinitePlacesWeightRepresentationEqTop
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroWeightTensorIntertwiningAutRep
import Definitions.hex_31.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_InfDim
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting)
open UpperTheory.V.HV (Coef)
open UpperTheory.V.Z.J.D
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000

theorem UpperTheory.V.Z.J.D.infDim :
    InfDim := by sorry
