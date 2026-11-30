-- Prove2me | Theorems.hex_f4.hex_9c.Thm_P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7
-- name    : P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:59.611081+00:00
-- url     : https://prove2.me/theorems/f49cc9b8-3f2c-5aa2-ae53-9850de4bcebc
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  E alg 74cdad4e54d7: P2 M Formalism Main Notions Bridge Lemma  E alg 74cdad4e54d7
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  E alg 74cdad4e54d7 construction uses the P2 M Formalism Main Notions Bridge Lemma  E alg 74cdad4e54d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L210-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L210-L210

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7 (a : F) : A.ιE (algebraMap F E a) = algebraMap A.Fp A.Ep (A.ιF a) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«ιE_alg» := P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7
