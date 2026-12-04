-- Prove2me | Theorems.hex_fe.hex_09.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_conjH_symm_apply
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.conjH_symm_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:08:41.671211+00:00
-- url     : https://prove2.me/theorems/fe095d64-584f-5e51-adc2-6975013720c4
-- title:
--   NH: conj H symm apply
-- statement:
--   The NH construction uses the conj H symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ConjHSymmApply.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ConjHSymmApply.lean#L41-L42

import Mathlib
import Definitions.hex_6f.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FrMIsIsom
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_bd.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ConjHSymmApply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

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
open scoped ComplexConjugate ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
variable {n r k : ℕ} {ε : Fin n → Bool} {e p : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {T : ℝ}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.conjH_symm_apply (h x : UJ ε) : (conjH h).symm x = h⁻¹ * x * h := by sorry
