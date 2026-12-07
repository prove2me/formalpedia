-- Prove2me | Theorems.hex_e7.hex_ec.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_det_conj__deded801ad15
-- name    : P2M_GlobalTheory_BCT_SplitCtMatch_det_conj__deded801ad15
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:39.111356+00:00
-- url     : https://prove2.me/theorems/e7ec1db7-5077-51bb-8918-9a76b685c696
-- title:
--   P2 M Global Theory BCT Split Ct Match det conj  deded801ad15: P2 M Global Theory BCT Split Ct Match det conj  deded801ad15
-- statement:
--   The P2 M Global Theory BCT Split Ct Match det conj  deded801ad15 construction uses the P2 M Global Theory BCT Split Ct Match det conj  deded801ad15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L283-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L283-L285

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch

theorem P2M_GlobalTheory_BCT_SplitCtMatch_det_conj__deded801ad15 {k : Type} [Field k] {a : ℕ} (u v : GL (Fin a) k) :
    GeneralLinearGroup.det (u⁻¹ * v * u) = GeneralLinearGroup.det v := by sorry

alias «GlobalTheory».«BCT».«SplitCtMatch».«det_conj'» := P2M_GlobalTheory_BCT_SplitCtMatch_det_conj__deded801ad15
