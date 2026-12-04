-- Prove2me | Theorems.hex_f4.hex_ed.Thm_Formalism_L2_SG_Pf_LocCP_psiE_of_norm
-- name    : Formalism.L2.SG.Pf.LocCP.psiE_of_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:49.990155+00:00
-- url     : https://prove2.me/theorems/f4ed9be2-81c3-5f89-a71a-08e6c61258ac
-- title:
--   Loc CP: psi E of norm
-- statement:
--   The Loc CP construction uses the psi E of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L563-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L563-L573

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory Topology
attribute [local instance] factRes
variable {D : D7} (p : PlF D)

theorem Formalism.L2.SG.Pf.LocCP.psiE_of_norm (z : (D.s.atP p).Ep) (hz : ‖trQ p z‖ ≤ 1) : (D.s.atP p).psiE z = 1 := by sorry
