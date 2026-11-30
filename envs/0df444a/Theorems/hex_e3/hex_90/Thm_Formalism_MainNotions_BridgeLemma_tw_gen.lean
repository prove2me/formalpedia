-- Prove2me | Theorems.hex_e3.hex_90.Thm_Formalism_MainNotions_BridgeLemma_tw_gen
-- name    : Formalism.MainNotions.BridgeLemma.tw_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:13:01.664147+00:00
-- url     : https://prove2.me/theorems/e3902677-ba2a-51cf-beac-08b35c68e850
-- title:
--   Bridge Lemma: tw gen
-- statement:
--   The Bridge Lemma construction uses the tw gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L305-L309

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

theorem Formalism.MainNotions.BridgeLemma.tw_gen (b : A.Fp) (s : ℕ) (t : E) :
    algebraMap A.Fp A.Ep b * A.ιE (t - (-1) ^ s * sig t) =
      algebraMap A.Fp A.Ep b * A.ιE t - (-1) ^ s * A.cj (algebraMap A.Fp A.Ep b * A.ιE t) := by sorry
