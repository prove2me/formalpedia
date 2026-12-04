-- Prove2me | Theorems.hex_dd.hex_20.Thm_Formalism_L2_KerInert_orthBasisExists_of
-- name    : Formalism.L2.KerInert.orthBasisExists_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:29.363361+00:00
-- url     : https://prove2.me/theorems/dd20eafa-1b20-5358-a107-c41728a59c30
-- title:
--   Ker Inert: orth Basis Exists of
-- statement:
--   The Ker Inert construction uses the orth Basis Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsOrth.lean#L58-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsOrth.lean#L58-L79

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker OrthonormalJets

theorem Formalism.L2.KerInert.orthBasisExists_of (hG : GlobONB) (hW : WeakApprox) : OrthBasisExists := by sorry
