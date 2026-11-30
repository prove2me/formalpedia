-- Prove2me | Theorems.hex_fd.hex_a8.Thm_Formalism_IndefR_Eqv_minfDensity_ne_top
-- name    : Formalism.IndefR.Eqv.minfDensity_ne_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:15.980559+00:00
-- url     : https://prove2.me/theorems/fda8519a-ce50-58f8-98f2-bda63665102a
-- title:
--   Eqv: minf Density ne top
-- statement:
--   The Eqv construction uses the minf Density ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MinfLev.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MinfLev.lean#L14-L16

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_53.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUnique
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Eqv

theorem Formalism.IndefR.Eqv.minfDensity_ne_top (N : ℕ) : Formalism.L2.Theta.minfDensity N ≠ ⊤ := by sorry
