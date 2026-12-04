-- Prove2me | Theorems.hex_f5.hex_cc.Thm_Formalism_L2_KerInert_RepRec_intOff_natCast
-- name    : Formalism.L2.KerInert.RepRec.intOff_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:19.923433+00:00
-- url     : https://prove2.me/theorems/f5ccd255-849c-5b0e-8a34-859251e0c72a
-- title:
--   Rep Rec: int Off nat Cast
-- statement:
--   The Rep Rec construction uses the int Off nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L13-L16

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker

theorem Formalism.L2.KerInert.RepRec.intOff_natCast (S : Finset ℕ) (n : ℕ) : IntOff S (n : ℂ) := by sorry
