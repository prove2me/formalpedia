-- Prove2me | Theorems.hex_fa.hex_18.Thm_Formalism_IndefR_Fin_VacEx_infinite_part_dyadic_idempotent
-- name    : Formalism.IndefR.Fin.VacEx.infinite_part_dyadic_idempotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:50.077479+00:00
-- url     : https://prove2.me/theorems/fa186e00-c794-5481-a327-95926d17234e
-- title:
--   Vac Ex: infinite part dyadic idempotent
-- statement:
--   The Vac Ex construction uses the infinite part dyadic idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L128-L129

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.VacEx.infinite_part_dyadic_idempotent (hdy : DyadIdem D) : infPart D (e2 D) = 0 := by sorry
