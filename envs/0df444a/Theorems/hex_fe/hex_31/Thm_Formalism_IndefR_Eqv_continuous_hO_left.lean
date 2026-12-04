-- Prove2me | Theorems.hex_fe.hex_31.Thm_Formalism_IndefR_Eqv_continuous_hO_left
-- name    : Formalism.IndefR.Eqv.continuous_hO_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:45.605105+00:00
-- url     : https://prove2.me/theorems/fe31626c-3e0d-50b2-afa0-22b2bca2387b
-- title:
--   Eqv: continuous h O left
-- statement:
--   The Eqv construction uses the continuous h O left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobSympl.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobSympl.lean#L56-L58

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.Eqv.continuous_hO_left (y : WO S T) : Continuous fun x : WO S T => hO S T x y := by sorry
