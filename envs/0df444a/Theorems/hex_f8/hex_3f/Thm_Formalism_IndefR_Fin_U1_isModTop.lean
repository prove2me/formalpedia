-- Prove2me | Theorems.hex_f8.hex_3f.Thm_Formalism_IndefR_Fin_U1_isModTop
-- name    : Formalism.IndefR.Fin.U1.isModTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:31.83196+00:00
-- url     : https://prove2.me/theorems/f83ffcae-1ae7-58d3-826c-8e5342d088c0
-- title:
--   U1: is Mod Top
-- statement:
--   The U1 construction uses the is Mod Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ContinuousCoB.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ContinuousCoB.lean#L28-L28

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}

theorem Formalism.IndefR.Fin.U1.isModTop (D : D7) : IsModuleTopology (AF D.host.F) (AE D) := by sorry
