-- Prove2me | Theorems.hex_ea.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Eqv_smul
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Eqv_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:49:20.808178+00:00
-- url     : https://prove2.me/theorems/eae32ed0-c124-53b4-a846-dd3ff069974c
-- title:
--   Pf: Eqv smul
-- statement:
--   The Pf construction uses the Eqv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L26-L30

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Eqv_smul {j : ℕ} {F : X.Fm j} (a : X.G.Kf) (h : Eqv X j F) : Eqv X j (a • F) := by sorry
