-- Prove2me | Theorems.hex_ff.hex_d2.Thm_Formalism_IndefR_Fin_SelfDualLatticeFinitePlaces_coe_self_dual_lattice_set
-- name    : Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.coe_self_dual_lattice_set
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:56.696938+00:00
-- url     : https://prove2.me/theorems/ffd2932c-8d54-508e-a2e9-a7b2f10bd057
-- title:
--   Self Dual Lattice Finite Places: coe self dual lattice set
-- statement:
--   The Self Dual Lattice Finite Places construction uses the coe self dual lattice set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean#L21-L22

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.coe_self_dual_lattice_set (V : HSp D) : (l0s V : Set (Fin V.rank → D.host.E)) = L0c D V := by sorry
