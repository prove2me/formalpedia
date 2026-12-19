-- Prove2me | Theorems.hex_ef.hex_f9.Thm_UpperTheory_V_Z_Inf_sideOf
-- name    : UpperTheory.V.Z.Inf.sideOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:26:00.733657+00:00
-- url     : https://prove2.me/theorems/eff9aece-3bc0-5911-a735-a813cc0f39fb
-- title:
--   Inf: side Of
-- statement:
--   The Inf construction uses the side Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/SideOf.lean#L48-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/SideOf.lean#L48-L94

import Definitions.hex_69.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_NormChar
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_9c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdelicAbsValueCpowCharacter
import Definitions.hex_a9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterCentralExponentProperties
import Definitions.hex_bf.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_SideOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V
open UpperTheory.V.Z.Inf

theorem UpperTheory.V.Z.Inf.sideOf :
    UpperTheory.V.Z.Inf.SideOf := by sorry
