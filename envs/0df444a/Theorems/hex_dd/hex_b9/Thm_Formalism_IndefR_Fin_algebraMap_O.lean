-- Prove2me | Theorems.hex_dd.hex_b9.Thm_Formalism_IndefR_Fin_algebraMap_O
-- name    : Formalism.IndefR.Fin.algebraMap_O
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:55:49.895724+00:00
-- url     : https://prove2.me/theorems/ddb95640-d4df-5716-8fd4-1fb19e49deb9
-- title:
--   Fin: algebra Map O
-- statement:
--   The Fin construction uses the algebra Map O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L43-L44

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.algebraMap_O (f : 𝓞 D.host.F) :
    ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) f : 𝓞 D.host.E) : D.host.E) = algebraMap D.host.F D.host.E (f : D.host.F) := by sorry
