-- Prove2me | Theorems.hex_e3.hex_59.Thm_Formalism_FourierDecayAlt_P_PBH_opL_consC
-- name    : Formalism.FourierDecayAlt.P.PBH.opL_consC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:15:01.104128+00:00
-- url     : https://prove2.me/theorems/e3596d14-a439-519b-ba0e-59c2b0c37ec4
-- title:
--   PBH: op L cons C
-- statement:
--   The PBH construction uses the op L cons C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L232-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L232-L260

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

theorem Formalism.FourierDecayAlt.P.PBH.opL_consC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℂ} (ht : t ≠ 0)
    (f : (Fin (1 + ρ) → ℂ) → E) (c : Fin ρ → ℂ) (hf : consC t c ∈ OmX (1 + ρ) → DifferentiableAt ℝ f (consC t c))
    (l : Fin ρ) (i : Fin 6) :
    opL l i (fun c' => f (consC t c')) c = opL (shS l) i f (consC t c) := by sorry
