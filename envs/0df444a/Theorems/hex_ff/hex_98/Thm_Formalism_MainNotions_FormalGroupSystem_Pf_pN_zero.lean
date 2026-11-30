-- Prove2me | Theorems.hex_ff.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pN_zero
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.pN_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:25:33.718708+00:00
-- url     : https://prove2.me/theorems/ff9898ca-f20b-5bfa-b175-a99776107681
-- title:
--   Pf: p N zero
-- statement:
--   The Pf construction uses the p N zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L83-L84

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.pN_zero (J : ℕ) (i0 : X.Pl → ℕ) (v : X.Pl) (h : i0 v = 0) : pN X J i0 v = 1 := by sorry
