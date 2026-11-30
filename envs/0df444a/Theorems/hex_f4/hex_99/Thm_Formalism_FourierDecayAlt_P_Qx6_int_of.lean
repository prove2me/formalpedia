-- Prove2me | Theorems.hex_f4.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx6_int_of
-- name    : Formalism.FourierDecayAlt.P.Qx6.int_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:18:35.719162+00:00
-- url     : https://prove2.me/theorems/f4999fab-4b92-4c7d-92e9-c7c24c2adc73
-- title:
--   Qx6: int of
-- statement:
--   The Qx6 construction uses the int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1103-L1112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1103-L1112

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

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

theorem Formalism.FourierDecayAlt.P.Qx6.int_of (hW : WeylLevelElementFacts) (hD : IsDom k r z z' l.castSucc D)
    {T : Module.End ℂ (levData E l.castSucc hD.1).V} {T' : Module.End ℂ (sfData E l.succ (ho1 l hD.1)).V}
    (h1 : T ∈ keepAlg (VLeft z l.castSucc hD.1))
    (h2 : ∀ F ∈ VLeft z l.castSucc hD.1, ∀ c ∈ OmX r, ∀ x ∈ Glev k r l.succ, x ∈ Dc1 l D c →
      ((T F : (levData E l.castSucc hD.1).V) : Mx k r → E) (w1 k r l (c l) * x) =
        ((T' (rho E hW l hD.1 F) : (sfData E l.succ (ho1 l hD.1)).V) : Fn k r E) c x) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) T T' := by sorry
