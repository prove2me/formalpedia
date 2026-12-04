-- Prove2me | Theorems.hex_eb.hex_83.Thm_Formalism_IndefR_Fin_mul_pairA
-- name    : Formalism.IndefR.Fin.mul_pairA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:06.316077+00:00
-- url     : https://prove2.me/theorems/eb83b403-a154-5da0-a8cb-edcead6f21ed
-- title:
--   Fin: mul pair A
-- statement:
--   The Fin construction uses the mul pair A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatMod.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatMod.lean#L23-L25

import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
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
open Formalism.IndefR.Datum
variable {D : D7}

theorem Formalism.IndefR.Fin.mul_pairA (x : AF D.host.F) (α : Af D.host.F) :
    x * pairA D.host.F 0 α = pairA D.host.F 0 (sndA D.host.F x * α) := by sorry
