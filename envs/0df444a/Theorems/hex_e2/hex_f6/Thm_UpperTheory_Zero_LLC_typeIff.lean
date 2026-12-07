-- Prove2me | Theorems.hex_e2.hex_f6.Thm_UpperTheory_Zero_LLC_typeIff
-- name    : UpperTheory.Zero.LLC.typeIff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:14.397317+00:00
-- url     : https://prove2.me/theorems/e2f679ff-c2de-5e2a-9fe7-492e3b994443
-- title:
--   LLC: type Iff
-- statement:
--   The LLC construction uses the type Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/TypeIff.lean#L30-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/TypeIff.lean#L30-L57

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_a0.hex_77.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
import Definitions.hex_2f.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeIff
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Zero.LLC.typeIff :
    UpperTheory.Zero.LLC.TypeIff := by sorry
