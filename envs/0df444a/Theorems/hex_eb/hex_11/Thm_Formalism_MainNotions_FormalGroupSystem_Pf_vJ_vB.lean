-- Prove2me | Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vJ_vB
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vJ_vB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:27.826246+00:00
-- url     : https://prove2.me/theorems/eb1194f1-35c7-4a16-8e84-656dc804cd66
-- title:
--   Pf: v J v B
-- statement:
--   The Pf construction uses the v J v B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L89-L90

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vJ_vB (J : ℕ) (v' : Fin (X.Pj J).nV) : X.vJ J (X.vB J v') = v' := by sorry
