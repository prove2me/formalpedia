-- Prove2me | Theorems.hex_dc.hex_12.Thm_Formalism_L2_SG_Pf_BH_ball_eq_iUnion
-- name    : Formalism.L2.SG.Pf.BH.ball_eq_iUnion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:25:13.849652+00:00
-- url     : https://prove2.me/theorems/dc12e814-ff39-5261-8912-fd4596946f3a
-- title:
--   BH: ball eq i Union
-- statement:
--   The BH construction uses the ball eq i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHGlue.lean#L154-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHGlue.lean#L154-L171

import Mathlib
import Definitions.hex_bc.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHIter
import Definitions.hex_b9.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGEB
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Definitions.hex_b9.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGE
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.BH.ball_eq_iUnion {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) (hρ : 0 < ρ) :
    Metric.ball (0 : E) ρ = ⋃ n : ℕ, Metric.closedBall (0 : E) (ρ - ρ / (n + 2)) := by sorry
