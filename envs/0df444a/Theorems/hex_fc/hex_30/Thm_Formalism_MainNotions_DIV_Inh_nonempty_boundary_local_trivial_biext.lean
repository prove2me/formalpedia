-- Prove2me | Theorems.hex_fc.hex_30.Thm_Formalism_MainNotions_DIV_Inh_nonempty_boundary_local_trivial_biext
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_boundary_local_trivial_biext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:47.258592+00:00
-- url     : https://prove2.me/theorems/fc3000a3-8571-550e-aefa-7e30819215d9
-- title:
--   Inh: nonempty boundary local trivial biext
-- statement:
--   The Inh construction uses the nonempty boundary local trivial biext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L164-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L164-L269

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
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
open Formalism.BasicNotions NumberField Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.nonempty_boundary_local_trivial_biext (D : D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) (H : LocBHyp D L) :
    Nonempty (BoundaryLocalData.LocB D L) := by sorry
