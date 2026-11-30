-- Prove2me | Theorems.hex_fc.hex_07.Thm_Formalism_FourierDecayAlt_P_PBH_fderiv_consC
-- name    : Formalism.FourierDecayAlt.P.PBH.fderiv_consC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:11:50.30213+00:00
-- url     : https://prove2.me/theorems/fc07892a-57c5-59b2-b92b-c58c0827e61b
-- title:
--   PBH: fderiv cons C
-- statement:
--   The PBH construction uses the fderiv cons C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L226-L230

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBH.fderiv_consC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : ℂ) (f : (Fin (1 + ρ) → ℂ) → E)
    (c : Fin ρ → ℂ) (hf : DifferentiableAt ℝ f (consC t c)) (l : Fin ρ) (x : ℂ) :
    fderiv ℝ (fun c' => f (consC t c')) c (Pi.single l x) = fderiv ℝ f (consC t c) (Pi.single (shS l) x) := by sorry
