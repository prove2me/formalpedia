-- Prove2me | Theorems.hex_e0.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_wt_cs
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.wt_cs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:09:47.757158+00:00
-- url     : https://prove2.me/theorems/e09d5a8b-4f39-5fac-b7eb-4c40d1281690
-- title:
--   Coordinate Scaling Products: wt cs
-- statement:
--   The Coordinate Scaling Products construction uses the wt cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L73-L88

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.wt_cs {r k : ℕ} (hk : 1 ≤ k) (T T' sc : ℝ) (q : (Fin r → ℂ) × ℂ) :
    wtLoc k T T' (coordSc r sc q) = lamW r k sc *
      ((∏ a : Fin r, ‖q.1 a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2))) * (Complex.normSq q.2 - T * T') ^ (k - 1)) := by sorry
