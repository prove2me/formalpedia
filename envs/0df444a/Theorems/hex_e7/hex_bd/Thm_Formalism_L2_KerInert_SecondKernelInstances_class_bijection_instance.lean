-- Prove2me | Theorems.hex_e7.hex_bd.Thm_Formalism_L2_KerInert_SecondKernelInstances_class_bijection_instance
-- name    : Formalism.L2.KerInert.SecondKernelInstances.class_bijection_instance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:47.06293+00:00
-- url     : https://prove2.me/theorems/e7bdacc5-40f6-52f0-9b25-90a080489850
-- title:
--   Second Kernel Instances: class bijection instance
-- statement:
--   The Second Kernel Instances construction uses the class bijection instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L123-L126

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2

theorem Formalism.L2.KerInert.SecondKernelInstances.class_bijection_instance : ClsBijInst := by sorry
