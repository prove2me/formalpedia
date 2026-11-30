-- Prove2me | Theorems.hex_e5.hex_ef.Thm_Formalism_MainNotions_raise_lower_endpoint
-- name    : Formalism.MainNotions.raise_lower_endpoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:22:43.310431+00:00
-- url     : https://prove2.me/theorems/e5ef43e1-a02e-40ee-aee7-8d5d55e3a42a
-- title:
--   Main Notions: raise lower endpoint
-- statement:
--   The Main Notions construction uses the raise lower endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FamRaise.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FamRaise.lean#L43-L43

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_2b.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FamRaise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions

theorem Formalism.MainNotions.raise_lower_endpoint {eps : ℝ} (Fm : FamP eps) (y : ℝ) : (Fm.raise y).x1 = max Fm.x1 y := by sorry

attribute [defeq] Formalism.MainNotions.raise_lower_endpoint
