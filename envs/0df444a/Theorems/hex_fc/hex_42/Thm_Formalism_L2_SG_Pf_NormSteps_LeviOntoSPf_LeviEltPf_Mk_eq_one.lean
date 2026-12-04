-- Prove2me | Theorems.hex_fc.hex_42.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_eq_one
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:25:49.749226+00:00
-- url     : https://prove2.me/theorems/fc42bd1d-9541-5c29-9942-fdf610a2f42d
-- title:
--   Levi Elt Pf: Mk eq one
-- statement:
--   The Levi Elt Pf construction uses the Mk eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L86-L88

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

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_eq_one (b d : Fin k → VA I) (X Y : Matrix (Fin k) (Fin k) (I.E ⊗[I.F] Af I.F))
    (hX : colM I b * X = 0) (hY : colM I d * Y = 0) : Mk I b d X Y = 1 := by sorry
