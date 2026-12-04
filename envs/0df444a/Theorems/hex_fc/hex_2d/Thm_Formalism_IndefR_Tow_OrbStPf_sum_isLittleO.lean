-- Prove2me | Theorems.hex_fc.hex_2d.Thm_Formalism_IndefR_Tow_OrbStPf_sum_isLittleO
-- name    : Formalism.IndefR.Tow.OrbStPf.sum_isLittleO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:02:00.571153+00:00
-- url     : https://prove2.me/theorems/fc2de34d-e0cd-5300-a7fa-3e612de3f8fd
-- title:
--   Orb St Pf: sum is Little O
-- statement:
--   The Orb St Pf construction uses the sum is Little O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L125-L135

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.Tow.OrbStPf.sum_isLittleO {ι F : Type*} [NormedAddCommGroup F] (L : List ι) (g : ι → ℝ → F)
    (h : ∀ l ∈ L, g l =o[𝓝 0] (fun t : ℝ => t - 0)) :
    (fun t => (L.map fun l => ‖g l t‖).sum) =o[𝓝 0] (fun t : ℝ => t - 0) := by sorry
