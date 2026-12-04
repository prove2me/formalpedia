-- Prove2me | Theorems.hex_fe.hex_75.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_NHLoc_holds
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NHLoc_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:21:18.690031+00:00
-- url     : https://prove2.me/theorems/fe756545-5927-5189-9a75-10b9f2e88c7b
-- title:
--   NH: NHLoc holds
-- statement:
--   The NH construction uses the NHLoc holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NHLocHolds.lean#L14-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NHLocHolds.lean#L14-L85

import Mathlib
import Definitions.hex_bd.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ConjHSymmApply
import Definitions.hex_38.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_GramEqOfHyp
import Definitions.hex_a5.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NHLocHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ComplexConjugate ENNReal NNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NHLoc_holds : JacobianCoordinates.NHLoc := by sorry
