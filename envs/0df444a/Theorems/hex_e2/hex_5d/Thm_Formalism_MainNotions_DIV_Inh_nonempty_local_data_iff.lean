-- Prove2me | Theorems.hex_e2.hex_5d.Thm_Formalism_MainNotions_DIV_Inh_nonempty_local_data_iff
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_local_data_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:56.724992+00:00
-- url     : https://prove2.me/theorems/e25d8819-6036-56d8-9cf7-97e6f54493e2
-- title:
--   Inh: nonempty local data iff
-- statement:
--   The Inh construction uses the nonempty local data iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L169-L172

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.nonempty_local_data_iff (D : D7) (nch : NChoice D)
    (h66 : ∀ (N : ℕ) (i : Fin 2), Nonempty (ModuliIntegralCharts.Loc D N N (D.host.g i))) :
    Nonempty (LiftErrorLocal.Loc D nch) ↔ CoreHyp D nch := by sorry
