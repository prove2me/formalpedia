-- Prove2me | Theorems.hex_fb.hex_fe.Thm_Formalism_L2_SG_Pf_BH_Sw_approx
-- name    : Formalism.L2.SG.Pf.BH.Sw.approx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:48:11.835915+00:00
-- url     : https://prove2.me/theorems/fbfed45a-b85c-5d55-91cc-3acea6501097
-- title:
--   Sw: approx
-- statement:
--   The Sw construction uses the approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHSwA.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHSwA.lean#L43-L60

import Mathlib
import Definitions.hex_ef.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwB
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.BH.Sw.approx {ι : Type*} (P : ι → Prop) (nm : ι → ℝ≥0) (R T : ℝ≥0∞)
    (h : (⨅ i, ⨅ (_ : P i), (nm i : ℝ≥0∞)) ^ 2 + R < T) : ∃ i, P i ∧ (nm i : ℝ≥0∞) ^ 2 + R < T := by sorry
