-- Prove2me | Theorems.hex_ea.hex_1c.Thm_Formalism_L2_NTheta_lamAt_lt
-- name    : Formalism.L2.NTheta.lamAt_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:12.728608+00:00
-- url     : https://prove2.me/theorems/ea1c3657-5554-5415-8154-5d723bb7e795
-- title:
--   NTheta: lam At lt
-- statement:
--   The NTheta construction uses the lam At lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L57-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L57-L87

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.NTheta.lamAt_lt {R : Ranks} (h : HCParam R) (n : ℕ) (hn : n + 1 < R.r) : lamAt h (n + 1) < lamAt h n := by sorry
