-- Prove2me | Theorems.hex_fd.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_mem
-- name    : Formalism.MainNotions.BridgeLemma.memLocalization_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:06:52.890186+00:00
-- url     : https://prove2.me/theorems/fdfdac69-b608-42c4-9621-783d6c005785
-- title:
--   Bridge Lemma: mem Localization of mem
-- statement:
--   The Bridge Lemma construction uses the mem Localization of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L321-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L321-L324

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
  {p : HeightOneSpectrum (𝓞 F)}

theorem Formalism.MainNotions.BridgeLemma.memLocalization_of_mem {I : FractionalIdeal (𝓞 E)⁰ E} {t : E} (h : t ∈ I) : atP p I t := by sorry
