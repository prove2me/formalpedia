-- Prove2me | Theorems.hex_fe.hex_04.Thm_Formalism_IndefR_Fin_tmul_eq
-- name    : Formalism.IndefR.Fin.tmul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:09:28.1775+00:00
-- url     : https://prove2.me/theorems/fe042aa4-f33a-5820-a921-aff180233e9f
-- title:
--   Fin: tmul eq
-- statement:
--   The Fin construction uses the tmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L29-L33

import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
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

theorem Formalism.IndefR.Fin.tmul_eq (a : AF D.host.F) (w : D.host.E) :
    a ⊗ₜ[D.host.F] w = algebraMap (AF D.host.F) (AE D) a * incA D w := by sorry
