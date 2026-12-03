-- Prove2me | Theorems.hex_f2.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_Tss
-- name    : Formalism.FourierDecayAlt.P.Qx6.int_Tss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:19:47.788732+00:00
-- url     : https://prove2.me/theorems/f23fbf6c-f001-48ef-a220-c5fcef9e2ada
-- title:
--   Qx6: int Tss
-- statement:
--   The Qx6 construction uses the int Tss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1450-L1455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1450-L1455

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.int_Tss (hW : WeylLevelElementFacts) (hEP : EabPres) (hT : RuleTorus) (hD : IsDom k r z z' l.castSucc D) (u : ℂ) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) (Tm (E0 E l.castSucc hD.1) u (es0 k l) (es0 k l))
      (bTss E l hD.1 u) := by sorry
