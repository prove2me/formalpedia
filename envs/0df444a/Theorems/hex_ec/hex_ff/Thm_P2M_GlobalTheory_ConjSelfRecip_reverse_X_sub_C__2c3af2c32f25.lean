-- Prove2me | Theorems.hex_ec.hex_ff.Thm_P2M_GlobalTheory_ConjSelfRecip_reverse_X_sub_C__2c3af2c32f25
-- name    : P2M_GlobalTheory_ConjSelfRecip_reverse_X_sub_C__2c3af2c32f25
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:02.627312+00:00
-- url     : https://prove2.me/theorems/ecff8469-947c-51d2-9fb4-d31f87e4a167
-- title:
--   P2 M Global Theory Conj Self Recip reverse X sub C  2c3af2c32f25: P2 M Global Theory Conj Self Recip reverse X sub C  2c3af2c32f25
-- statement:
--   The P2 M Global Theory Conj Self Recip reverse X sub C  2c3af2c32f25 construction uses the P2 M Global Theory Conj Self Recip reverse X sub C  2c3af2c32f25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCharpolySelfReciprocal.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCharpolySelfReciprocal.lean#L12-L15

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCharpolySelfReciprocal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjSelfRecip
open ComplexConjugate

theorem P2M_GlobalTheory_ConjSelfRecip_reverse_X_sub_C__2c3af2c32f25 (μ : ℂ) : (X - C μ : ℂ[X]).reverse = 1 - C μ * X := by sorry

alias «GlobalTheory».«ConjSelfRecip».«reverse_X_sub_C'» := P2M_GlobalTheory_ConjSelfRecip_reverse_X_sub_C__2c3af2c32f25
