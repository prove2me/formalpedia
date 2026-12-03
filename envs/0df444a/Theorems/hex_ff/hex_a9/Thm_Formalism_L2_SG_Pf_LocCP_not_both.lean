-- Prove2me | Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
-- name    : Formalism.L2.SG.Pf.LocCP.not_both
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:03:01.586633+00:00
-- url     : https://prove2.me/theorems/ffa9c83a-5dbd-5da7-8f21-477f15652c7d
-- title:
--   Loc CP: not both
-- statement:
--   The Loc CP construction uses the not both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L523-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalAdditiveCharContinuous.lean#L523-L525

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory
attribute [local instance] factRes

theorem Formalism.L2.SG.Pf.LocCP.not_both (D : D7) (p : PlF D) (h0 : ((D.host.g 0 : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal)
    (h1 : ((D.host.g 1 : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal) : False := by sorry
