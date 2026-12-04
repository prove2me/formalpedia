-- Prove2me | Theorems.hex_e1.hex_60.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_cT
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_cT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:25:43.689899+00:00
-- url     : https://prove2.me/theorems/e16090cf-00a5-55af-8e73-15f2924a9841
-- title:
--   Levi Elt Pf: Mk c T
-- statement:
--   The Levi Elt Pf construction uses the Mk c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L90-L95

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable (I : AutInst) {k : ℕ}
variable {I}

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_cT (b d : Fin k → VA I) (X Y : Matrix (Fin k) (Fin k) (I.E ⊗[I.F] Af I.F)) :
    Formalism.UG.cT (sigA I) (Mk I b d X Y) * Jf I =
      Jf I * Mk I b d (Formalism.UG.cT (sigA I) Y) (Formalism.UG.cT (sigA I) X) := by sorry
