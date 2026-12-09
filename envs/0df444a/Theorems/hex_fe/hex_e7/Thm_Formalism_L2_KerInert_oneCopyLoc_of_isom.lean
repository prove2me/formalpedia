-- Prove2me | Theorems.hex_fe.hex_e7.Thm_Formalism_L2_KerInert_oneCopyLoc_of_isom
-- name    : Formalism.L2.KerInert.oneCopyLoc_of_isom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:06:27.445496+00:00
-- url     : https://prove2.me/theorems/fee7480d-47af-5c88-b9f6-e85cc9c842e4
-- title:
--   Ker Inert: one Copy Loc of isom
-- statement:
--   The Ker Inert construction uses the one Copy Loc of isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/OneCopyTh1SOfIsom.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/OneCopyTh1SOfIsom.lean#L15-L16

import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Definitions.hex_9c.hex_8d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
import Definitions.hex_b0.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMCoord
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.KerInert.oneCopyLoc_of_isom (hI : IsomONB) (hz : AlgZero) : OneCopyLoc := by sorry
